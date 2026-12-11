import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let score : Equiv.Perm (Fin n) → ℤ := fun permutation =>
      Finset.sum Finset.univ (fun i : Fin n => ((i.val : ℤ) - ((permutation i).val : ℤ)) ^ 5)
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ n / 2 ∧
      ∃ candidate : Equiv.Perm (Fin n),
        (∀ i : Fin n,
          (candidate i).val = if i.val < n - s then i.val + s else n - 1 - i.val) ∧
        ∀ permutation : Equiv.Perm (Fin n), score permutation ≤ score candidate
