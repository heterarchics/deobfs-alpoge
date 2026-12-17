module
public import Proofs.ultrafilter_height_axioms
public import Proofs.derivation_valuation_extension

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain
open NumberField Filter main_implication_framework finite_places_bijection

def bounded_log_summation_property : Prop := ∀ (𝒮 : setup_data) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.fiber_data_structure Φ → X.vertical_independent v → ∃ C : ℝ, ∀ᶠ i in 𝒮.U,
    (∀ w, 0 < X.max_det_norm Φ (X.log_derivatives v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 ∧
        X.max_det_norm Φ (X.log_derivatives v) i w = weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)) →
        weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 v f))) ≤ X.max_det_norm Φ (X.log_derivatives v) i w) ∧
    (Function.support fun w => Real.log (X.max_det_norm Φ (X.log_derivatives v) i w)).Finite ∧
    |∑ᶠ w, Real.log (X.max_det_norm Φ (X.log_derivatives v) i w)| ≤ C * 𝒮.J i

def product_formula_property_main_assembly_and_implication_chain : Prop := ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (weighted_norm_adelic_transcendence_setup w x)).Finite ∧
  ∑ᶠ w, Real.log (weighted_norm_adelic_transcendence_setup w x) = 0 ∧ ∑ᶠ w, |Real.log (weighted_norm_adelic_transcendence_setup w x)| ≤ 2 * diophantine_approximation_height_bounds.ht x

def wronskian_algebraic_independence : Prop := ∀ (𝒮 : setup_data) (X : structure_submodule_embedding_data 𝒮),
  (∀ ξ : Fin X.s → X.K, wronskian_determinant_diophantine_approximation_framework_2_2 X.D ξ ≠ 0 → IsTranscendenceBasis X.κ ξ ∧ ∃ E, dual_derivations_property X.κ E ξ) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), AlgebraicIndependent X.κ t → ∃ D, derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t

def discriminant_factorization_property_main_assembly_and_implication_chain : Prop := ∀ (𝒮 : setup_data) (X : structure_submodule_embedding_data 𝒮) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), b + r = X.s → derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t →
  X.vertical_independent v → (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ ∀ (ξ : Fin X.s → X.K) (E : Fin X.s → Derivation ℚ X.K X.K),
    dual_derivations_property X.κ E ξ → ∀ B : Fin b → Fin X.s, Function.Injective B → ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K,
      (∀ a, τ a ∈ adjoin_with_base X.κ t) →
      (wronskian_determinant_diophantine_approximation_framework_2_2 D τ * wronskian_determinant_diophantine_approximation_framework_2_2 v (ξ ∘ B')) ^ 2 = (Δ * wronskian_determinant_diophantine_approximation_framework_2_2 X.D ξ * wronskian_determinant_diophantine_approximation_framework_2_2 (E ∘ B) τ) ^ 2

open Classical in
def log_sum_bound_property_main_assembly_and_implication_chain : Prop := ∀ (𝒮 : setup_data) (X : structure_submodule_embedding_data 𝒮) (b : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K),
  AlgebraicIndependent X.κ t → derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t → ∀ 𝒯 : Finset (Fin b → X.K),
  (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_with_base X.κ t) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ τ : Option Nat.Primes → Fin b → X.K,
    (∀ w, τ w ∈ 𝒯 ∧ wronskian_determinant_diophantine_approximation_framework_2_2 D (τ w) ≠ 0) →
    ∑ᶠ w, (Real.log (weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 D (τ w))))) -
      w.elim 0 fun q => if ∃ k, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (τ w k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

open Classical in
def main_log_inequality_property : Prop := ∀ (𝒮 : setup_data) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (b r : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K), X.fiber_data_structure Φ → b + r = X.s →
  AlgebraicIndependent X.κ t → derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t → X.vertical_independent v → (∀ a k, v a (t k) = 0) →
  ∃ (Δ : X.K) (𝒯 : Finset (Fin b → X.K)) (P : Finset (Option Nat.Primes)) (C : ℝ), Δ ≠ 0 ∧
    (∀ τ ∈ 𝒯, ∀ a, τ a ∈ adjoin_with_base X.κ t) ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ τ ∈ 𝒯, wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 ∧
      Real.log (X.max_det_norm Φ (X.log_derivatives X.D) i w) + Real.log (weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι Δ))) ≤
        Real.log (X.max_det_norm Φ (X.log_derivatives v) i w) + (Real.log (weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (wronskian_determinant_diophantine_approximation_framework_2_2 D τ)))) -
          w.elim 0 fun q => if ∃ k, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (τ k))) ≠ 1 then Real.log (q : ℕ) else 0) +
        (w.elim 0 fun q => if q ∈ 𝒮.E i then Real.log (q : ℕ) else 0) + if w ∈ P then C else 0

def volume_implication : Prop := ultrafilter_limit_field_axioms → derivation_span_by_transcendence_basis → product_formula_property_main_assembly_and_implication_chain → bounded_log_summation_property
def transcendence_implication : Prop := derivation_logarithmic_matrix.existence_dual_derivations → wronskian_algebraic_independence
def expansion_implication : Prop := derivation_span_by_transcendence_basis → discriminant_factorization_property_main_assembly_and_implication_chain
def sub_implication : Prop := dual_derivations_exist_diophantine_approximation_framework_2 → derivation_compatibility_under_embedding_ultrafilter_height_main_assembly → log_sum_bounded_by_epsilon → log_sum_bound_property_main_assembly_and_implication_chain
def localization_implication : Prop :=
  ultrafilter_limit_field_axioms → ultrafilter_approximation_by_number_fields → bounded_log_summation_property → wronskian_algebraic_independence → discriminant_factorization_property_main_assembly_and_implication_chain → transcendence_basis_size_bound → main_log_inequality_property
def representable_as_sum : Prop := ultrafilter_limit_field_axioms → bounded_log_summation_property → product_formula_property_main_assembly_and_implication_chain → wronskian_algebraic_independence → log_sum_bound_property_main_assembly_and_implication_chain → main_log_inequality_property → main_assembly_and_implication_chain

theorem main_theorem_main_assembly_and_implication_chain (dual : derivation_logarithmic_matrix.existence_dual_derivations) (rational_independence_exponentiation : dual_derivations_exist_diophantine_approximation_framework_2) (values : ultrafilter_limit_field_axioms) (points : ultrafilter_approximation_by_number_fields)
    (expansion : derivation_span_by_transcendence_basis) (deriv_compat : derivation_compatibility_under_embedding_ultrafilter_height_main_assembly) (integral_operator : transcendence_basis_size_bound) (gate : log_sum_bounded_by_epsilon)
    (product : product_formula_property_main_assembly_and_implication_chain) (volume : volume_implication) (pm_map_sigma_mul_G_identity : transcendence_implication) (split : expansion_implication)
    (sub : sub_implication) (loc : localization_implication) (sum : representable_as_sum) : main_assembly_and_implication_chain :=
  sum values (volume values expansion product) product (pm_map_sigma_mul_G_identity dual) (sub rational_independence_exponentiation deriv_compat gate)
    (loc values points (volume values expansion product) (pm_map_sigma_mul_G_identity dual) (split expansion) integral_operator)

end bounded_height_framework.V.adelic_transcendence_setup.main_assembly_and_implication_chain
