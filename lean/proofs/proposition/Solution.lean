import Target
import Pain.Choice

open Pain Finset

private theorem pain_midpoint (s c m d : ℤ) (hneg : ∀ x : ℤ, x < 0 → F s c x ≤ 0) :
    2 * F s c m ≤ max 0 (F s c (m+d)) + max 0 (F s c (m-d)) := by
  rcases lt_or_ge m 0 with hm | hm
  · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hneg m hm)).trans
      (add_nonneg (le_max_left _ _) (le_max_left _ _))
  have h : F s c (m+d) + F s c (m-d) =
      2 * F s c m + 10*m*d^2*(2*m^2+d^2) := by unfold F; ring
  apply le_trans _ (add_le_add (le_max_right _ _) (le_max_right _ _))
  rw [h]
  exact le_add_of_nonneg_right (by positivity)

private def shift {n : ℕ} (s : ℕ) (i : Fin n) : Fin n :=
  ⟨if i.val < n-s then i.val+s else n-1-i.val, by split <;> omega⟩

private theorem shift_inj {n s : ℕ} : Function.Injective (shift (n := n) s) := by
  intro i j h
  have hv := congrArg Fin.val h
  simp only [shift] at hv
  apply Fin.ext
  split_ifs at hv <;> omega

private theorem sum_identity {n : ℕ} (s c : ℤ) (p : Equiv.Perm (Fin n)) :
    ∑ i : Fin n, 2 * F s c ((i.val : ℤ) - (p i).val) =
      2 * (∑ i : Fin n, ((i.val : ℤ) - (p i).val)^5) +
      ∑ _i : Fin n, 2 * (s^5 - c*s) := by
  have h : (∑ i : Fin n, ((i.val : ℤ) - (p i).val)) = 0 := by
    rw [sum_sub_distrib, Equiv.sum_comp p (fun j => (j.val : ℤ)), sub_self]
  calc
    _ = ∑ i : Fin n, (2 * ((i.val : ℤ) - (p i).val)^5 +
        2 * (s^5 - c*s) - 2*c*((i.val : ℤ) - (p i).val)) := by
          apply sum_congr rfl
          intro i _
          unfold F
          ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum _ _ (2*c), h, mul_zero, sub_zero]

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n hn
  obtain ⟨s, hs, hs', c, low, high⟩ := Pain.choose n hn
  let q : Equiv.Perm (Fin n) :=
    Equiv.ofBijective (shift s) (Finite.injective_iff_bijective.mp shift_inj)
  have hq (i : Fin n) : (q i).val =
      if i.val < n-s then i.val+s else n-1-i.val := rfl
  refine ⟨s, hs, hs', q, hq, ?_⟩
  intro p
  let u (i : Fin n) := max 0 (F s c (2*(i.val : ℤ) - n + 1))
  let v (j : Fin n) := max 0 (F s c ((n : ℤ) - 1 - 2*j.val))
  have upper (i j : Fin n) :
      2 * F s c ((i.val : ℤ) - j.val) ≤ u i + v j := by
    have h := pain_midpoint s c ((i.val : ℤ) - j.val)
      ((i.val : ℤ) + j.val - n + 1) (fun x hx => low x (by omega))
    rw [show (i.val : ℤ) - j.val + (i.val + (j.val : ℤ) - n + 1) =
          2*(i.val : ℤ) - n + 1 by ring,
        show (i.val : ℤ) - j.val - (i.val + (j.val : ℤ) - n + 1) =
          (n : ℤ) - 1 - 2*j.val by ring] at h
    exact h
  have tight (i : Fin n) :
      2 * F s c ((i.val : ℤ) - (q i).val) = u i + v (q i) := by
    have hi := hq i
    dsimp only [u, v]
    split at hi
    · rw [max_eq_left (low _ (by omega)), max_eq_left (low _ (by omega)),
          show (i.val : ℤ) - (q i).val = -(s : ℤ) by omega]
      unfold F
      ring
    · have hx : (i.val : ℤ) - (q i).val = 2*(i.val : ℤ) - n + 1 := by omega
      have hy : (n : ℤ) - 1 - 2*(q i).val = 2*(i.val : ℤ) - n + 1 := by omega
      rw [hx, hy, max_eq_right (high _ (by omega)), two_mul]
  have bound : (∑ i : Fin n, 2 * F s c ((i.val : ℤ) - (p i).val)) ≤
      ∑ i : Fin n, 2 * F s c ((i.val : ℤ) - (q i).val) := by
    calc
      _ ≤ ∑ i : Fin n, (u i + v (p i)) := sum_le_sum fun i _ => upper i (p i)
      _ = ∑ i : Fin n, (u i + v (q i)) := by
        rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp p v, Equiv.sum_comp q v]
      _ = _ := sum_congr rfl fun i _ => (tight i).symm
  rw [sum_identity, sum_identity] at bound
  dsimp only
  omega
