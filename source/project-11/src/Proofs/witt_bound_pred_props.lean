import Proofs.witt_vector_valuation_filtration

section

noncomputable section

namespace multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors

open Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S] [Algebra K S]
  {x : η → WittVector p S}

theorem witt_coefficient_membership_valuation_filtration_witt_vectors.mono {c c' : ℝ} {a : WittVector p S} (h : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a) (hc : c ≤ c') :
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c' a :=
  fun j hj => valuation_monotone_witt_vector_valuation_filtration_2 p K n x (by gcongr) (h j hj)

variable (K n x) in
theorem witt_bound_zero (c : ℝ) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c 0 := by
  intro j _
  rw [WittVector.zero_coeff]
  exact zero_mem _

theorem witt_coefficient_membership_valuation_filtration_witt_vectors.witt_bound_teichmuller_valuation_filtration_witt_vectors {c : ℝ} {a : WittVector p S} (h : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a) :
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (WittVector.teichmuller p (a.coeff 0)) := by
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [WittVector.teichmuller_coeff_zero]
    exact h 0 hj
  · rw [WittVector.teichmuller_coeff_pos _ _ _ hj0]
    exact zero_mem _

variable [CharP K p]

theorem predicate_additive_on_finset_sum {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (f i)) : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c) (fun _ _ => witt_coefficient_membership_valuation_filtration_witt_vectors.add) (witt_bound_zero K n x _) h

theorem witt_coefficient_membership_valuation_filtration_witt_vectors.pow {c : ℕ} {a : WittVector p S} (ha : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c a) (m : ℕ) :
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using zero_in_finite_support_ideal K n x 1
  | succ m ih =>
    rw [pow_succ, add_one_mul]
    exact ih.mul ha

theorem witt_coefficient_membership_valuation_filtration_witt_vectors.eval {c D : ℕ} (q : (WittVector p S)[X]) {θ : WittVector p S}
    (hq : ∀ m, witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c (q.coeff m)) (hθ : witt_coefficient_membership_valuation_filtration_witt_vectors p K n x c θ)
    (hD : q.natDegree ≤ D) :
    witt_coefficient_membership_valuation_filtration_witt_vectors p K n x ((D + 1) * c : ℕ) (q.eval θ) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hD)]
  refine predicate_additive_on_finset_sum _ _ fun m hm => ((hq m).mul (hθ.pow m)).mono (Nat.cast_le.2 ?_)
  calc c + m * c = (m + 1) * c := by ring
    _ ≤ (D + 1) * c := Nat.mul_le_mul_right _ (Finset.mem_range.1 hm)

end multivariate_polynomial_homogeneous.valuation_filtration_witt_vectors
