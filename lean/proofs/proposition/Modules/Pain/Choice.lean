import Mathlib

namespace Pain

def F (s c x : ℤ) : ℤ := x^5 + s^5 - c*(x+s)

private def secant (a b : ℤ) : ℤ :=
  a^4 + a^3*b + a^2*b^2 + a*b^3 + b^4

private lemma secant_mono (s : ℤ) (hs : 0 ≤ s) {a b : ℤ} (ha : 0 ≤ a)
    (hab : a ≤ b) : secant s a ≤ secant s b := by
  unfold secant
  gcongr

private lemma low_side {s c : ℤ} (hs : 1 ≤ s)
    (hl : secant s (s - 1) ≤ c) (hu : c ≤ secant s (s + 1))
    (x : ℤ) (hx : x ≤ 0) : F s c x ≤ 0 := by
  have h : F s c x = (s + x) * (secant s (-x) - c) := by
    unfold F secant
    ring
  rw [h]
  obtain hlt | heq | hgt := lt_trichotomy (-x) s
  · apply mul_nonpos_of_nonneg_of_nonpos (by omega)
    exact sub_nonpos.mpr ((secant_mono s (by omega) (by omega) (by omega)).trans hl)
  · rw [show s + x = 0 by omega, zero_mul]
  · apply mul_nonpos_of_nonpos_of_nonneg (by omega)
    exact sub_nonneg.mpr (hu.trans (secant_mono s (by omega) (by omega) (by omega)))

private lemma cross {s c a b : ℤ} (hzero : F s c 0 ≤ 0) (ha : 0 < a)
    (hb : a < b) (hfa : 0 ≤ F s c a) : 0 < F s c b := by
  have ha' : 0 ≤ a * (a^4 - c) := by
    unfold F at hzero hfa
    linarith
  have hca := nonneg_of_mul_nonneg_right ha' ha
  have hpow : a^4 < b^4 := by gcongr
  have hh : a * (a^4 - c) < b * (b^4 - c) := by
    calc
      _ < a * (b^4 - c) := mul_lt_mul_of_pos_left (by omega) ha
      _ ≤ _ := mul_le_mul_of_nonneg_right hb.le (by omega)
  unfold F at *
  linarith

private lemma thresholds {s c v : ℤ} (hs : 1 ≤ s)
    (hl : secant s (s - 1) ≤ c) (hu : c ≤ secant s (s + 1))
    (hv : F s c v ≤ 0) (hw : 0 ≤ F s c (v + 2)) (hw' : 0 < v + 2) :
    (∀ x : ℤ, x ≤ v → F s c x ≤ 0) ∧ (∀ x : ℤ, v + 2 ≤ x → 0 ≤ F s c x) := by
  have hz := low_side hs hl hu 0 le_rfl
  constructor
  · intro x hx
    by_cases hx0 : x ≤ 0
    · exact low_side hs hl hu x hx0
    obtain he | he := hx.eq_or_lt
    · exact he.symm ▸ hv
    by_contra! hn
    exact (cross hz (by omega) he hn.le).not_ge hv
  · intro x hx
    obtain he | he := hx.eq_or_lt
    · exact he ▸ hw
    exact (cross hz hw' he hw).le

private lemma pick_slope (s v : ℤ) (hs : 1 ≤ s) (hw : 0 < v + 2)
    (hleft : 0 ≤ F s (secant s (s-1)) (v+2))
    (hright : F s (secant s (s+1)) v ≤ 0) :
    ∃ c : ℤ, (∀ x : ℤ, x ≤ v → F s c x ≤ 0) ∧
      (∀ x : ℤ, v+2 ≤ x → 0 ≤ F s c x) := by
  have hh : secant s (s-1) ≤ secant s (s+1) :=
    secant_mono s (by omega) (by omega) (by omega)
  by_cases h : F s (secant s (s-1)) v ≤ 0
  · exact ⟨_, thresholds hs le_rfl hh h hleft hw⟩
  have hv : 0 < v := by
    by_contra! hv
    exact h (low_side hs le_rfl hh v hv)
  let c := v^4 - v^3*s + v^2*s^2 - v*s^3 + s^4
  have heq : F s c v = 0 := by unfold F c; ring
  have hp : 0 < v + s := by omega
  have hl : secant s (s-1) ≤ c := by
    apply le_of_mul_le_mul_right _ hp
    unfold F at h heq
    linarith
  have hu : c ≤ secant s (s+1) := by
    apply le_of_mul_le_mul_right _ hp
    unfold F at hright heq
    linarith
  have hwc : 0 ≤ F s c (v+2) :=
    (cross (low_side hs hl hu 0 le_rfl) hv (by omega) heq.ge).le
  exact ⟨c, thresholds hs hl hu heq.le hwc hw⟩

theorem choose (n : ℕ) (hn : 2 ≤ n) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ n / 2 ∧ ∃ c : ℤ,
      (∀ x : ℤ, x ≤ (n : ℤ) - 1 - 2 * (s : ℤ) → F s c x ≤ 0) ∧
      (∀ x : ℤ, (n : ℤ) + 1 - 2 * (s : ℤ) ≤ x → 0 ≤ F s c x) := by
  classical
  let P (i : ℕ) := 1 ≤ i ∧ F i (secant i (i+1)) ((n : ℤ) - 1 - 2 * i) ≤ 0
  have hend : P (n/2) := by
    have hs : 1 ≤ ((n/2 : ℕ) : ℤ) := by omega
    exact ⟨by omega, low_side hs (secant_mono _ (by omega) (by omega) (by omega))
      le_rfl _ (by omega)⟩
  have hex : ∃ i, P i := ⟨_, hend⟩
  let s := Nat.find hex
  obtain ⟨hs, hr⟩ : P s := Nat.find_spec hex
  have hs' : s ≤ n/2 := Nat.find_min' hex hend
  refine ⟨s, hs, hs', ?_⟩
  rw [show (n : ℤ) + 1 - 2 * s = ((n : ℤ) - 1 - 2 * s) + 2 by omega]
  apply pick_slope _ _ (by omega) (by omega) _ hr
  by_cases h1 : s = 1
  · rw [h1]
    have hpow : 1 ≤ ((n : ℤ) - 1)^4 := one_le_pow₀ (by omega)
    have hh := mul_nonneg (show (0 : ℤ) ≤ n - (1 : ℤ) by omega) (sub_nonneg.mpr hpow)
    norm_num [F, secant]
    linarith only [hh]
  have hmin : ¬ P (s-1) := Nat.find_min hex (show s - 1 < s by omega)
  have hh : 0 < F ((s-1 : ℕ) : ℤ) (secant ((s-1 : ℕ) : ℤ) (((s-1 : ℕ) : ℤ)+1))
      ((n : ℤ) - 1 - 2 * ((s-1 : ℕ) : ℤ)) :=
    lt_of_not_ge (fun h => hmin ⟨by omega, h⟩)
  rw [Int.ofNat_sub hs] at hh
  norm_num only [Nat.cast_one] at hh
  unfold F secant at hh ⊢
  linarith

end Pain
