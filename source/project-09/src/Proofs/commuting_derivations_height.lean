module
public import Proofs.matrix_block_valuation_bounds
public import Proofs.height_bound_descent
public import Proofs.derivation_extension_bounds
public import Proofs.derivation_span_jacobian

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois bounded_height_framework.V.main_implication_framework
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (product_formula_axiom)
open bounded_height_framework.V.adelic_transcendence_setup.commuting_basis_and_diophantine_invariance (product_eval curried_module independent_under_derivations leibniz_compatibility jacobian_nonsingular)
open Fintype (card)
variable (G : ℕ → ℕ)

def exists_commuting_basis : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (r g e : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), g ≤ e →
  X.valuation_compatibility_state_machine_expansion g (G e) J → X.lie_closed g v → ∃ v' : Fin r → Derivation ℚ X.K X.K, X.vertical_independent (G g) v' ∧
    Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) ∧ (∀ a b, ⁅v' a, v' b⁆ = 0) ∧
    ∀ E Φ Λ, X.fiber_data_structure e Φ → X.invertible_bounded E Φ v Λ → X.invertible_bounded E Φ v' Λ

def nonvanishing_minor_existence : Prop := ∀ (K : Type) [Field K] [CharZero K] (r : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ]
  (v : Fin r → Derivation ℚ K K) (x : τ → K), independent_under_derivations v x →
    ∃ (m : τ → ℕ) (a : ∀ b, Fin (m b) → Fin r), (∀ b, m b < card τ) ∧
      (Matrix.of fun b l => product_eval (v ∘ a b) (x l)).det ≠ 0

def derivation_valuation_bound_derivation_lift_properties : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g m : ℕ) (u : Fin m → Derivation ℚ X.K X.K) (x : X.K), X.bounded_complexity_framework g → m ≤ g →
  (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, bounded_dependence_with_constant g X.y (u a (X.T i))) → bounded_dependence_with_constant g X.y x →
    bounded_dependence_with_constant (G g) X.y (product_eval u x)

def derivation_dependence_or_nondegeneracy : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (r g k : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.bounded_complexity_framework g →
  X.vertical_independent g v → k ≤ g → X.completable_to_basis (G g) v ∨
    ∃ i : Fin (r + 1) → Fin X.s, independent_under_derivations v (curried_module (k := k) (X.T ∘ i))

def polynomial_bound_monomials : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.bounded_complexity_framework g → X.vertical_independent g v →
  ∃ (N : ℕ) (u : Fin N → X.K), N ≤ G g ∧ (∀ l, bounded_dependence_with_constant (G g) X.y (u l)) ∧
    ∀ (n k m : ℕ) (i : Fin n → Fin X.s) (a : Fin m → Fin r) (b : Fin n → Fin k), ∃ P : MvPolynomial (Fin N) ℤ,
      P.totalDegree ≤ n * k + G g * m ∧ main_estimates_and_descent (G (g + n + k + m)) P ∧
        MvPolynomial.aeval u P = product_eval (v ∘ a) (curried_module (X.T ∘ i) b)

def diophantine_vanishing : Prop := ∀ g : ℕ, ∃ k ≤ G g, 0 < k ∧ ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (i : Fin (r + 1) → Fin X.s) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.vertical_independent g v → (∀ a b, ⁅v a, v b⁆ = 0) →
    ∃ y : (Fin (r + 1) → Fin k) → ℚ, y ≠ 0 ∧ (∀ w b, weighted_norm_adelic_transcendence_setup w (y b) ≤ bound (k * J) w) ∧
      ∀ m < g * k, ∀ a : Fin m → Fin r, ∑ b, y b * X.z.val (product_eval (v ∘ a) (curried_module (X.T ∘ i) b)) = 0

def height_bound_for_derivations : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (r g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (Λ J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.vertical_independent g v →
    X.invertible_bounded E Φ v Λ → X.atom_2 E Φ v ≤ r * Λ + G r

def derivation_matrix_invertibility : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ S : Finset X.K) (r m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.vertical_independent g v → bounded_family_operations g X.y S → m ≤ g →
    ∃ Φ' : Finset X.K, X.fiber_data_structure (G g) Φ' ∧ Φ ⊆ Φ' ∧ ∀ w, ∃ (f : Fin r → X.K) (c : Matrix (Fin r) (Fin r) X.K),
      (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k)) ∧ c * (Matrix.of fun a k => v a (f k) / f k) = 1 ∧
      ∀ x ∈ S, weighted_norm_adelic_transcendence_setup w (X.z.val x) ≤ 1 → ∀ a : Fin m → Fin r,
        weighted_norm_adelic_transcendence_setup w (X.z.val (product_eval (fun j => ∑ b, c (a j) b • v b) x)) * X.max_det_norm E Φ v w ^ 2 ^ m ≤
          X.max_det_norm E Φ' v w ^ 2 ^ m

def derivation_product_expansion_identity_derivation_lift_properties : Prop := ∀ (K τ : Type) [Field K] [CharZero K] [Fintype τ] (z : valuation_data_diophantine_approximation_framework_2 K ℚ) (r m : ℕ)
  (v : Fin r → Derivation ℚ K K) (c : Fin m → Fin r → K) (h : K) (x : τ → K) (y : τ → ℚ),
  (∀ n ≤ m, ∀ a : Fin n → Fin r, product_eval (v ∘ a) h ∈ z.A ∧ (∀ j b, product_eval (v ∘ a) (c j b) ∈ z.A) ∧
    ∀ l, product_eval (v ∘ a) (x l) ∈ z.A) →
  (∀ n < m, ∀ a : Fin n → Fin r, ∑ l, y l * z.val (product_eval (v ∘ a) (x l)) = 0) →
    ∑ l, y l * z.val (product_eval (fun j => ∑ b, c j b • v b) (h * x l)) =
      z.val h * ∑ a : Fin m → Fin r, (∏ j, z.val (c j (a j))) * ∑ l, y l * z.val (product_eval (v ∘ a) (x l))

def schwarz_lemma_with_derivations_derivation_lift_properties : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (r n k m g : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (i : Fin n → Fin X.s) (y : (Fin n → Fin k) → ℚ) (Λ h J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J →
  X.fiber_data_structure g Φ → X.vertical_independent g v → n + k + m ≤ g → (∀ j, ht (X.z.val (X.T j)) ≤ h * J) → X.invertible_bounded E Φ v (-Λ) →
  (∀ w b, weighted_norm_adelic_transcendence_setup w (y b) ≤ bound (k * J) w) →
  (∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.z.val (product_eval (v ∘ a) (curried_module (X.T ∘ i) b)) = 0) →
  (∃ a : Fin m → Fin r, ∑ b, y b * X.z.val (product_eval (v ∘ a) (curried_module (X.T ∘ i) b)) ≠ 0) →
    ∃ Φ', X.fiber_data_structure (G g) Φ' ∧ Φ ⊆ Φ' ∧ m * Λ ≤ k * (1 + n * h) * J + 2 ^ m * (X.atom_2 E Φ' v - X.atom_2 E Φ v) + G g

def wronskian_algebraic_independence : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (g : ℕ), X.bounded_complexity_framework g →
  (∀ ξ : Fin X.s → X.K, (∀ i, bounded_dependence_with_constant g X.y (ξ i)) → wronskian_determinant_diophantine_approximation_framework_2_2 X.D ξ ≠ 0 → ∃ D, dual_derivations_property X.κ D ξ ∧ X.vertical_independent (G g) D) ∧
    ∀ (b : ℕ) (t : Fin b → X.K), (∀ k, bounded_dependence_with_constant g X.y (t k)) → AlgebraicIndependent X.κ t →
      ∃ D, derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t ∧ X.vertical_independent (G g) D

def discriminant_nonvanishing_under_derivations : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (b r g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K)
  (v : Fin r → Derivation ℚ X.K X.K), X.bounded_complexity_framework g → b + r = X.s → derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t → X.vertical_independent g D → X.vertical_independent g v →
  (∀ a k, v a (t k) = 0) → ∃ Δ : X.K, Δ ≠ 0 ∧ bounded_dependence_with_constant (G g) X.y Δ ∧ ∀ (ξ : Fin X.s → X.K)
    (D' : Fin X.s → Derivation ℚ X.K X.K), dual_derivations_property X.κ D' ξ → ∀ B : Fin b → Fin X.s, Function.Injective B →
      ∃ B' : Fin r → Fin X.s, ∀ τ : Fin b → X.K, (∀ a, τ a ∈ adjoin_with_base X.κ t) →
        (wronskian_determinant_diophantine_approximation_framework_2_2 D τ * wronskian_determinant_diophantine_approximation_framework_2_2 v (ξ ∘ B')) ^ 2 = (Δ * wronskian_determinant_diophantine_approximation_framework_2_2 X.D ξ * wronskian_determinant_diophantine_approximation_framework_2_2 (D' ∘ B) τ) ^ 2

open Classical in
def local_height_correction_term (X : filtration_data_structure_submodule_filtration_floor_decomposition) {b : ℕ} (D : Fin b → Derivation ℚ X.K X.K) (τ : Fin b → X.K) (w : Option Nat.Primes) : ℝ :=
  Real.log (weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 D τ))) -
    w.elim 0 fun q => if ∃ k, weighted_norm_adelic_transcendence_setup w (X.z.val (τ k)) ≠ 1 then Real.log (q : ℕ) else 0

def finite_support_height_bound : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (b g : ℕ) (t : Fin b → X.K) (D : Fin b → Derivation ℚ X.K X.K) (J : ℝ)
  (τ : Option Nat.Primes → Fin b → X.K), X.existence_condition_embedding_conditions_and_enumeration G g J → AlgebraicIndependent X.κ t → (∀ k, bounded_dependence_with_constant g X.y (t k)) →
  derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t → (∀ w, wronskian_determinant_diophantine_approximation_framework_2_2 D (τ w) ≠ 0 ∧ ∀ k, τ w k ∈ adjoin_with_base X.κ t ∧ bounded_dependence_with_constant g X.y (τ w k)) →
    (Function.support fun w => local_height_correction_term X D (τ w) w).Finite ∧ ∑ᶠ w, local_height_correction_term X D (τ w) w ≤ J / (g + 1)

def main_log_inequality_property : Prop := ∀ (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) (b r g : ℕ) (t : Fin b → X.K)
  (D : Fin b → Derivation ℚ X.K X.K) (v : Fin r → Derivation ℚ X.K X.K) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ →
  b + r = X.s → AlgebraicIndependent X.κ t → (∀ k, bounded_dependence_with_constant g X.y (t k)) → derivation_logarithmic_matrix.dual_derivations_to_transcendence_basis X.κ D t → X.vertical_independent g D →
  X.vertical_independent g v → (∀ a k, v a (t k) = 0) → ∃ Δ : ℚ, Δ ≠ 0 ∧ ∀ w, ∃ τ : Fin b → X.K, wronskian_determinant_diophantine_approximation_framework_2_2 D τ ≠ 0 ∧
    (∀ k, τ k ∈ adjoin_with_base X.κ t ∧ bounded_dependence_with_constant (G g) X.y (τ k)) ∧
      Real.log (X.max_det_norm E Φ X.D w) + Real.log (weighted_norm_adelic_transcendence_setup w Δ) ≤ Real.log (X.max_det_norm E Φ v w) + local_height_correction_term X D τ w +
        w.elim (G g : ℝ) fun q => (if q ∈ E then Real.log (q : ℕ) else 0) + if (q : ℕ) ≤ G g then (G g : ℝ) else 0

def lift_preserves_property_derivation_lift_properties : Prop := derivation_span_by_transcendence_basis → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → ultrafilter_limit_field_axioms G → derivation_extension_and_span_characterization G →
  exists_commuting_basis G'
def jacobian_nonsingular_implies_nonvanishing_minor_derivation_lift_properties : Prop := jacobian_nonsingular → nonvanishing_minor_existence
def level_one_lift_preserves : Prop := ∀ G G', level_relation 1 G G' → bounded_complexity_framework.entropy_admissibility G → derivation_valuation_bound_derivation_lift_properties G'
def lift_preserves_derivation_lift_properties_2 : Prop := derivation_span_by_transcendence_basis → nonvanishing_minor_existence → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G →
  derivation_valuation_bound_derivation_lift_properties G → derivation_dependence_or_nondegeneracy G'
def lift_preserves_derivation_lift_properties_3 : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → derivation_extension_and_span_characterization G → polynomial_bound_monomials G'
def lift_preserves_derivation_lift_properties_4 : Prop := ∀ G G', Lift G G' → ultrafilter_limit_field_axioms G → derivation_extension_and_span_characterization G → polynomial_bound_monomials G → diophantine_vanishing G'
def lift_preserves_derivation_lift_properties_5 : Prop := product_formula_axiom → bound_log_inequality → ∀ G G', Lift G G' → valuation_optimality_and_invariance G → height_bound_for_derivations G'
def auxiliary_condition_implication : Prop := product_formula_axiom → finite_set_extension_to_large_set → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → ultrafilter_limit_field_axioms G → derivation_extension_and_span_characterization G →
  valuation_optimality_and_invariance G → derivation_valuation_bound_derivation_lift_properties G → derivation_matrix_invertibility G'
def lift_preserves_derivation_lift_properties_7 : Prop := product_formula_axiom → derivation_product_expansion_identity_derivation_lift_properties → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → ultrafilter_limit_field_axioms G → derivation_extension_and_span_characterization G →
  valuation_optimality_and_invariance G → derivation_valuation_bound_derivation_lift_properties G → derivation_matrix_invertibility G → schwarz_lemma_with_derivations_derivation_lift_properties G'
def wronskian_dependence_condition_proposition : Prop := nonvanishing_minor_existence → ∀ G G', level_relation 1 G G' → bounded_complexity_framework.entropy_admissibility G → ultrafilter_limit_field_axioms G → valuation_optimality_and_invariance G →
  derivation_valuation_bound_derivation_lift_properties G → exists_commuting_basis G → derivation_dependence_or_nondegeneracy G → diophantine_vanishing G → height_bound_for_derivations G → schwarz_lemma_with_derivations_derivation_lift_properties G →
  vanishing_implication_height_bound_framework_3 G'
def transcendence_implication : Prop := derivation_logarithmic_matrix.existence_dual_derivations → derivation_span_by_transcendence_basis → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → wronskian_algebraic_independence G'
def expansion_implication : Prop := derivation_span_by_transcendence_basis → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → discriminant_nonvanishing_under_derivations G'
def sub_implication : Prop := bound_transfer_lemma → dual_exists → derivation_compatibility_under_embedding_ultrafilter_height_main_assembly → finite_places_bijection_primes → ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G →
  ultrafilter_limit_field_axioms G → transcendence_height_bounds.finite_coefficients_bound G → recursive_height_bound_chain.valuation_height_transfer G → field_diophantine_bound G → finite_support_height_bound G'
def localization_implication : Prop := ∀ G G', Lift G G' → bounded_complexity_framework.entropy_admissibility G → ultrafilter_limit_field_axioms G → derivation_extension_and_span_characterization G → valuation_optimality_and_invariance G →
  wronskian_algebraic_independence G → discriminant_nonvanishing_under_derivations G → transcendence_height_bounds.valuation_approximation G → main_log_inequality_property G'
def valuation_weight_and_derivation_bounds : Prop := bound_transfer_lemma → product_formula_axiom → ∀ G G', Lift G G' → ultrafilter_limit_field_axioms G → valuation_optimality_and_invariance G → wronskian_algebraic_independence G →
  finite_support_height_bound G → main_log_inequality_property G → main_assembly_and_implication_chain G'

end bounded_height_framework.V.height_bound_framework_2.commuting_basis_and_diophantine_invariance
