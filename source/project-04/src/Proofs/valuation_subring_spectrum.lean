import Proofs.schanuel_height_dichotomy
import Proofs.kahler_differential_main

noncomputable section

namespace bounded_height_framework.algebraic_independence_derivations

open transcendence_height_bounds V.extended_scheme_height_properties

section special_inverse_set

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def sequence_term (A : Subalgebra k K) (O : ValuationSubring K) (hA : ∀ a : A, (a : K) ∈ O) :
    PrimeSpectrum A :=
  ⟨(IsLocalRing.maximalIdeal O).comap (((A.val : A →+* K)).codRestrict O hA), inferInstance⟩

theorem valuation_subring_contains_localized_subalgebra (A : Subalgebra k K) (O : ValuationSubring K)
    (hA : ∀ a : A, (a : K) ∈ O) :
    subalgebra_localization_denominators A (sequence_term A O hA) ⊆ O := by
  rintro y ⟨s, hs, hsy⟩
  have hs1 : O.valuation (s : K) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (hA s)) (not_lt.1 fun hlt => hs ?_)
    exact Ideal.mem_comap.2 ((O.valuation_lt_one_iff _).2 hlt)
  have h_val_le_one_2 := (O.valuation_le_one_iff _).2 (hA ⟨_, hsy⟩)
  rw [map_mul, hs1, one_mul] at h_val_le_one_2
  exact (O.valuation_le_one_iff _).1 h_val_le_one_2

end special_inverse_set

variable {M : ℕ} (X : transcendence_data_transcendence_height_bounds_2 M)

open Classical in
def unit_adjusted_generator : presentation_data_descent_data_frobenius_lifting ℚ X.K where
  M := M
  x b := if X.x b = 0 then 1 else X.x b
  x_zero := by simp [X.one]
  x_ne b := by
    by_cases h : X.x b = 0
    · simp [h]
    · simp [h]
  adjoin_eq_top_3 := by
    rw [eq_top_iff, ← X.top]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨b, rfl⟩
    by_cases h : X.x b = 0
    · rw [h]
      exact zero_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨b, by simp [h]⟩

theorem main_implication_chain_instance_algebraic_independence_derivations_3 : main_implication_chain_to_schanuel := by
  intro h_prop_4 field_ext_intro intro_hypothesis_2 M X subordinate_pair_2
  have hT : has_transcendence_basis ℚ X.K X.n := ⟨X.x ∘ X.T, X.basis⟩
  refine intro_hypothesis_2.1 ℚ X.K X.n hT fun _ => ?_
  obtain ⟨-, m, ω, h_ae_linear, hω⟩ := subordinate_pair_2
  obtain ⟨J, A, hA, hcov⟩ := h_prop_4 ℚ X.K X.n hT ⟨unit_adjusted_generator X⟩
  refine ⟨hT, m, ω, h_ae_linear, fun i O hO => ?_⟩
  obtain ⟨j, hj⟩ := hcov O hO
  exact condition_monotone_in_set (valuation_subring_contains_localized_subalgebra (A j) O fun a => hj a a.2)
    (field_ext_intro ℚ X.K X.n m (A j) (hA j) hT (ω i) (hω i) _)

end bounded_height_framework.algebraic_independence_derivations
