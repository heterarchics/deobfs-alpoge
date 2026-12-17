import Proofs.integral_finite_reps
import Proofs.bounded_coeff_dependence

noncomputable section

open MvPolynomial

namespace derivation_frame_existence.primcodable_structure

def compatible_shift_sequences : Prop := ∀ (n d : ℕ) (L : Type) [Field L] (O : ValuationSubring L) (F : MvPolynomial (Fin n) L)
  (g : GL (Fin n) L), 3 ≤ d → F.IsHomogeneous d → ramification_condition_ramification_uniformization O F → ramification_condition_ramification_uniformization O (subst g.val F) →
    ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O

structure k_data_bundle_prop : Prop where
  eval_subst_valuation : subst_operational_identities → compatible_shift_sequences
  gl_lift_valuation_cover : closure_under_arithmetic → subst_operational_identities → compatible_shift_sequences → bounded_height_finite_set_computable_height_bounds_4 → computable_height_bound_exists_computable_height_bounds_4 → integral_finite_representative_set
  fourier_series_properties : subst_operational_identities → valuation_theoretic_facts → valuation_substitution_properties → finite_generation_integral_matrices → filtered_submodule_main_theorem → hypothesis_bundle_A

end derivation_frame_existence.primcodable_structure
