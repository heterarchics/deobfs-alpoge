module
public import Proofs.derivation_approximation_main

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
open Module diophantine_approximation_height_bounds Filter bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois

section
variable {K : Type} [Field K] [CharZero K]
def product_eval {m : ℕ} (u : Fin m → Derivation ℚ K K) : Module.End ℚ K := (List.ofFn fun j => (u j : K →ₗ[ℚ] K)).prod
def span_of_composed_derivations {r : ℕ} (v : Fin r → Derivation ℚ K K) (m : ℕ) : Submodule K (K →ₗ[ℚ] K) :=
  Submodule.span K {φ | ∃ j < m, ∃ a : Fin j → Fin r, φ = product_eval (v ∘ a)}
def omega_tprod {n k : ℕ} (t : Fin n → K) (a : Fin n → Fin k) : K := ∏ j, t j ^ (a j : ℕ)
def independent_under_derivations {r : ℕ} {τ : Type} [Fintype τ] (v : Fin r → Derivation ℚ K K) (x : τ → K) : Prop :=
  ∀ c : τ → K, (∀ l a, v a (c l) = 0) → ∑ l, c l * x l = 0 → c = 0
end

def exists_commuting_basis : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.lie_closed v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ ∀ a b, ⁅v' a, v' b⁆ = 0

def diophantine_invariance : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v v' : Fin r → Derivation ℚ X.K X.K) (μ : ℝ), X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v →
  Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.invertible_bounded Φ v μ → X.invertible_bounded Φ v' μ

def leibniz_compatibility : Prop := ∀ (K : Type) [Field K] [CharZero K] (r m : ℕ) (v : Fin r → Derivation ℚ K K)
  (c : Fin m → Fin r → K) (g : K), (product_eval fun j => ∑ a, c j a • v a) ∘ₗ LinearMap.mulLeft ℚ g -
    g • ∑ a : Fin m → Fin r, (∏ j, c j (a j)) • (product_eval (v ∘ a) : K →ₗ[ℚ] K) ∈ span_of_composed_derivations v m

def jacobian_nonsingular : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), independent_under_derivations v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (Matrix.of fun b l => product_eval (v ∘ a b) (x l)).det ≠ 0

def nondegenerate_monomials : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → ¬ X.completable_to_basis v →
    ∃ t : Fin (r + 1) → X.K, (∀ j, t j ≠ 0) ∧ ∀ k, independent_under_derivations v (omega_tprod (k := k) t)

def polynomial_bound_monomials : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (r n : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K),
  X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → ∃ (N C : ℕ) (G : Fin N → X.K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
    ∃ P : MvPolynomial (Fin N) X.κ, P.totalDegree ≤ C * (k + m) ∧ MvPolynomial.aeval G P = product_eval (v ∘ a) (omega_tprod t b)

def diophantine_vanishing : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (t : Fin (r + 1) → X.K) (A : ℕ), X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ (k : ℕ) (y : (Fin (r + 1) → Fin k) → 𝒮.𝔸.L), y ≠ 0 ∧
      (∀ᶠ i in 𝒮.U, ∀ w b, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) ∧
      ∀ m < A * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.ι (product_eval (v ∘ a) (omega_tprod t b)) = 0

def determinant_height_bound : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.fiber_data_structure Φ → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → (∀ Φ', X.fiber_data_structure Φ' → Φ ⊆ Φ' → X.invertible_bounded Φ' v μ) → ∀ η > (0 : ℝ),
    ∃ Φ₁, X.fiber_data_structure Φ₁ ∧ Φ ⊆ Φ₁ ∧ ∀ Φ', X.fiber_data_structure Φ' → Φ₁ ⊆ Φ' → X.atom_2 Φ' (X.log_derivatives v) ≤ X.atom_2 Φ₁ (X.log_derivatives v) + η

def derivation_matrix_invertibility : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (Φ S : Finset X.K) (r m : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.fiber_data_structure Φ → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → ∃ (Φ' : Finset X.K) (c : (Fin r → X.K) → Matrix (Fin r) (Fin r) X.K),
    X.fiber_data_structure Φ' ∧ Φ ⊆ Φ' ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition i w (f k)) ∧
      c f * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧ ∀ x ∈ S, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι x)) ≤ 1 →
        ∀ a : Fin m → Fin r, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (X.ι (product_eval (fun j => ∑ b, c f (a j) b • v b) x))) *
          height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ (derivation_log_map X v) i w) ^ 2 ^ m ≤ height_correction_term_height_correction_bilinear_congruence (var_selector w) (row_at_label X Φ' (derivation_log_map X v) i w) ^ 2 ^ m

def schmidt_subspace_theorem_commuting_basis_and_diophantine_invariance : Prop := ∀ (𝒮 : number_field_setup) (X : structure_submodule_embedding_data 𝒮) (n : ℕ) (t : Fin n → X.K), (∀ j, t j ≠ 0) → ∃ H : ℝ,
  ∀ (Φ : Finset X.K) (r k m : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ) (y : (Fin n → Fin k) → 𝒮.𝔸.L),
    X.fiber_data_structure Φ → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds v → (∀ Φ', X.fiber_data_structure Φ' → Φ ⊆ Φ' → X.invertible_bounded Φ' v (-lam)) →
    (∀ᶠ i in 𝒮.U, ∀ w b, weighted_norm_adelic_transcendence_setup w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-k) i w) →
    (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (product_eval (v ∘ a) (omega_tprod t b)) = 0) →
    (∃ a : Fin m → Fin r, ∑ b, y b * X.ι (product_eval (v ∘ a) (omega_tprod t b)) ≠ 0) → m * lam ≤ k * H

def lift_preserves_property_derivation_lift_properties : Prop := derivation_span_by_transcendence_basis → exists_commuting_basis
def implies_nondegenerate_monomials : Prop := derivation_span_by_transcendence_basis → nondegenerate_monomials
def implication_transfer_to_number_field : Prop := evaluation_at_maximal_ideal → good_curve_structure → polynomial_bound_monomials → diophantine_vanishing
def stationary_condition_implication : Prop := evaluation_at_maximal_ideal → main_hypotheses_bundle_main_approximation_theorem → derivation_height_limit_existence → bound_log_inequality → determinant_height_bound
def auxiliary_condition_implication : Prop := evaluation_at_maximal_ideal → main_hypotheses_bundle_main_approximation_theorem → derivation_height_limit_existence → derivation_matrix_invertibility
def order_condition_proposition : Prop := evaluation_at_maximal_ideal → main_hypotheses_bundle_main_approximation_theorem → derivation_height_limit_existence → bound_log_inequality → leibniz_compatibility → determinant_height_bound → derivation_matrix_invertibility →
  schmidt_subspace_theorem_commuting_basis_and_diophantine_invariance
def wronskian_dependence_condition_proposition : Prop := exists_commuting_basis → diophantine_invariance → jacobian_nonsingular → nondegenerate_monomials →
  diophantine_vanishing → schmidt_subspace_theorem_commuting_basis_and_diophantine_invariance → germ_existence_condition

theorem main_combining_theorem_commuting_basis_and_diophantine_invariance (values : evaluation_at_maximal_ideal) (filtration_shift_parameters : good_curve_structure) (expansion : derivation_span_by_transcendence_basis)
    (nonempty_extension_existence_valuation_ideal_multiplicative_properties : main_hypotheses_bundle_main_approximation_theorem) (prop_lift_pres_b : derivation_height_limit_existence) (sum : bound_log_inequality) (span : diophantine_invariance) (leading : leibniz_compatibility)
    (wronskian : jacobian_nonsingular) (degree : polynomial_bound_monomials) (commuting : lift_preserves_property_derivation_lift_properties)
    (independent : implies_nondegenerate_monomials) (small : implication_transfer_to_number_field) (stationary : stationary_condition_implication)
    (norm_bound_term : auxiliary_condition_implication) (order : order_condition_proposition) (recursive_finset : wronskian_dependence_condition_proposition) : germ_existence_condition :=
  recursive_finset (commuting expansion) span wronskian (independent expansion) (small values filtration_shift_parameters degree)
    (order values nonempty_extension_existence_valuation_ideal_multiplicative_properties prop_lift_pres_b sum leading (stationary values nonempty_extension_existence_valuation_ideal_multiplicative_properties prop_lift_pres_b sum) (norm_bound_term values nonempty_extension_existence_valuation_ideal_multiplicative_properties prop_lift_pres_b))

end bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance
