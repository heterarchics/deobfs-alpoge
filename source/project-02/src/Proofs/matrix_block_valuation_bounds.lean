module
public import Proofs.valuation_height_framework_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (var_selector main_hypotheses_bundle_main_approximation_theorem)
open Fintype (card)
variable (G : ℕ → ℕ)

def matrix_block_decomposition_bound : Prop := ∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
  (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F), 0 < height_correction_term_height_correction_bilinear_congruence w A →
    ∃ (P : Matrix κ κ F) (Q : Matrix κ μ F) (R : Matrix μ μ F) (c : Matrix μ ι F),
      (∀ α a, w ((Matrix.of A * Matrix.fromBlocks P Q 0 R) α a) ≤ 1) ∧
      (∀ b α, w (c b α) ≤ defect_quantity w (G (card ι + card κ + card μ))) ∧
      c * (Matrix.of A * Matrix.fromBlocks P Q 0 R) = Matrix.fromCols 0 1 ∧
      1 ≤ height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) * w P.det ∧ 1 ≤ height_correction_term_height_correction_bilinear_congruence w A * (w P.det * w R.det)

def linear_combination_determinant_bound : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : μ → τ → F)
    (l : τ → ι), 0 < height_correction_term_height_correction_bilinear_congruence w A → (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
    w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ≤
      defect_quantity w (G (card ι + card κ + card μ + card τ)) * height_correction_term_height_correction_bilinear_congruence w A

def bilinear_combination_determinant_bound : Prop := ∀ (ι κ μ τ : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype τ] [DecidableEq κ]
  [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ) (A : ι → κ ⊕ μ → F) (c : τ → F)
    (l r : τ → ι), 0 < height_correction_term_height_correction_bilinear_congruence w A → (∀ t, w (c t) ≤ 1) →
    (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
    w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det * height_correction_term_height_correction_bilinear_congruence w (fun α => A α ∘ .inl) ^ 2 ≤
      defect_quantity w (G (card ι + card κ + card μ + card τ)) * height_correction_term_height_correction_bilinear_congruence w A ^ 2

def matrix_column_extension_bound : Prop := ∀ (ι ι' κ κ' μ : Type) [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]
  [DecidableEq κ] [DecidableEq κ'] [DecidableEq μ] (F : Type) [Field F] (w : AbsoluteValue F ℝ)
    (A : ι → κ ⊕ μ → F) (A' : ι' → κ' ⊕ μ → F) (j : ι → ι') (m : κ → κ' → F), 0 < height_correction_term_height_correction_bilinear_congruence w A → 0 < height_correction_term_height_correction_bilinear_congruence w A' →
    (∀ α a', A' (j α) (.inl a') = ∑ a, A α (.inl a) * m a a') → (∀ α b, A' (j α) (.inr b) = A α (.inr b)) →
    height_correction_term_height_correction_bilinear_congruence w A * height_correction_term_height_correction_bilinear_congruence w (fun α => A' α ∘ .inl) ≤
      defect_quantity w (G (card ι + card ι' + card κ + card κ' + card μ)) * (height_correction_term_height_correction_bilinear_congruence w A' * height_correction_term_height_correction_bilinear_congruence w fun α => A α ∘ .inl)

def bound_log_inequality : Prop := ∀ (a a' : Option Nat.Primes → ℝ) (Λ N : ℝ) (n : ℕ) (y : ℚ), y ≠ 0 →
  (Function.support fun w => Real.log (a w)).Finite → (Function.support fun w => Real.log (a' w)).Finite →
  (∀ w, 0 < a w ∧ 0 < a' w ∧ weighted_norm_adelic_transcendence_setup w y * a w ≤ defect_quantity (var_selector w) N * bound Λ w ^ n * a' w) →
    ∑ᶠ w, Real.log (a w) ≤ ∑ᶠ w, Real.log (a' w) + n * Λ + N

def axiom_jacobian_criterion : Prop := ∀ (X : reduction_problem_data) (g : ℕ) (κ : Type) [Fintype κ] (v : κ → Derivation ℚ X.K X.K), X.has_nat_size g →
  X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v → card κ ≤ X.s ∧ (∀ a f, bounded_dependence_with_constant g X.y f → bounded_dependence_with_constant (G g) X.y (v a f)) ∧
    (∀ c : κ → X.K, (∀ i, bounded_dependence_with_constant g X.y ((∑ a, c a • v a) (X.T i))) → ∀ a, bounded_dependence_with_constant (G g) X.y (c a)) ∧
    ∀ (μ : Type) (A : μ → Fin X.s → X.K), (∀ m i, bounded_dependence_with_constant g X.y (A m i)) → (∀ m a, ∑ i, A m i * v a (X.T i) = 0) →
      ∃ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K), X.admissible_data_condition_linear_recurrence_and_polynomial_bounds (G g) (Sum.elim v u) ∧ ∀ d : Derivation ℚ X.K X.K,
        d ∈ Submodule.span X.K (Set.range (Sum.elim v u)) ↔ (∀ x ∈ X.κ, d x = 0) ∧ ∀ m, ∑ i, A m i * d (X.T i) = 0

def valuation_optimality_and_invariance : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (κ : Type) [Fintype κ]
  [DecidableEq κ] (v : κ → Derivation ℚ X.K X.K) (J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J → X.fiber_data_structure g Φ → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v →
    (∀ w, 0 < X.max_det_norm E Φ v w ∧ (∃ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k)) ∧ wronskian_determinant_diophantine_approximation_framework_2_2 v f ≠ 0 ∧
        X.max_det_norm E Φ v w = weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v f))) ∧
      ∀ f : κ → X.K, (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k)) → weighted_norm_adelic_transcendence_setup w (X.z.val (wronskian_determinant_diophantine_approximation_framework_2_2 v f)) ≤ X.max_det_norm E Φ v w) ∧
    (Function.support fun w => Real.log (X.max_det_norm E Φ v w)).Finite ∧ |X.atom_2 E Φ v| ≤ G g * J ∧
    ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (v' : κ' → Derivation ℚ X.K X.K), X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v' →
      Submodule.span X.K (Set.range v') = Submodule.span X.K (Set.range v) → X.atom_2 E Φ v' = X.atom_2 E Φ v

def derivation_submodule_compatibility {X X' : reduction_problem_data} (ε : reduction_problem_data.structure_embedding X X') {r r' : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (v' : Fin r' → Derivation ℚ X'.K X'.K) : Prop := ∀ u, u ∈ Submodule.span X'.K (Set.range v') ↔
  (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)

def derivation_algebra : Prop := ∀ (X X' : reduction_problem_data) (ε : reduction_problem_data.structure_embedding X X') (r g : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v → ∃ (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K), X'.admissible_data_condition_linear_recurrence_and_polynomial_bounds (g + 1) v' ∧ derivation_submodule_compatibility ε v v' ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ Submodule.span X'.K (Set.range v'), ∀ x, u (ε.j x) = ∑ a, c a * ε.j (v a x)) ∧
    (X.lie_closed g v → lie_subalgebra_adelic_transcendence_setup (Submodule.span X'.K (Set.range v')))

def valuation_bound_across_morphism : Prop := ∀ (X X' : reduction_problem_data) (ε : reduction_problem_data.structure_embedding X X') (E : Finset Nat.Primes) (Φ : Finset X.K)
  (Φ' : Finset X'.K) (r r' g g' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K) (J : ℝ),
  g ≤ g' → X.valuation_compatibility_state_machine_expansion g (G g) J → X'.valuation_compatibility_state_machine_expansion g' (G g') J → X.fiber_data_structure g Φ → X'.fiber_data_structure g' Φ' → (∀ f ∈ Φ, ε.j f ∈ Φ') →
  X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v → X'.admissible_data_condition_linear_recurrence_and_polynomial_bounds g' v' → derivation_submodule_compatibility ε v v' → X.defect_at_b E Φ v ≤ X'.defect_at_b E Φ' v' + G g'

def derivation_decomposition_with_bracket_conditions : Prop := ∀ (X : reduction_problem_data) (g n r' : ℕ) (v : Fin r' → Derivation ℚ X.K X.K)
  (f γ : Fin n → X.K), X.has_nat_size g → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g v → n ≤ g → (∀ i, bounded_dependence_with_constant g X.y (f i) ∧ bounded_dependence_with_constant g X.y (γ i)) →
  lie_subalgebra_adelic_transcendence_setup (Submodule.span X.K (Set.range v)) → (∃ i, γ i = 1) →
  (∀ y : Fin n → X.K, ∃ u ∈ Submodule.span X.K (Set.range v), ∀ i, u (f i) / f i = y i) →
  (∀ u ∈ Submodule.span X.K (Set.range v), (∀ i, u (f i) / f i = 0 ∧ u (γ i) = 0) → u = 0) →
  ∃ (r c : ℕ) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K), r < n ∧ c + 2 ≤ 2 * n ∧ X.admissible_data_condition_linear_recurrence_and_polynomial_bounds (G g) b ∧
    Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) ∧
    lie_subalgebra_adelic_transcendence_setup (Submodule.span X.K (Set.range fun a => b (.inl (.inl a)))) ∧ (∀ x, log_deriv_pairing f γ (b (.inl x)) = 0) ∧
    log_deriv_pairing f γ (b (.inr ())) ≠ 0 ∧ (∀ a x, log_deriv_pairing f γ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) ∧
    (Matrix.of fun a a' => log_deriv_pairing f γ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0

def bracket_height_bound : Prop := ∀ (X : reduction_problem_data) (E : Finset Nat.Primes) (Φ : Finset X.K) (g n r c : ℕ)
  (f₀ γ₀ : Fin n → X.K) (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (t : ℚ) (Λ J : ℝ), X.valuation_compatibility_state_machine_expansion g (G g) J →
  X.fiber_data_structure g Φ → X.admissible_data_condition_linear_recurrence_and_polynomial_bounds g b → n ≤ g → (∀ i, bounded_dependence_with_constant g X.y (f₀ i) ∧ bounded_dependence_with_constant g X.y (γ₀ i)) → t ≠ 0 →
  lie_subalgebra_adelic_transcendence_setup (Submodule.span X.K (Set.range b)) → (∀ x, log_deriv_pairing f₀ γ₀ (b (.inl x)) = 0) →
  log_deriv_pairing f₀ γ₀ (b (.inr ())) ≠ 0 → (∀ a x, log_deriv_pairing f₀ γ₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => log_deriv_pairing f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ w, ∃ f γ : Fin n → X.K, (∀ x, log_deriv_pairing f γ (b x) = log_deriv_pairing f₀ γ₀ (b x)) ∧
    (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
    ∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k) ∧ bounded_dependence_with_constant g X.y (γ k) ∧ weighted_norm_adelic_transcendence_setup w (t * X.z.val (γ k)) ≤ bound (-Λ) w) →
  2 * X.atom_2 E Φ (fun a => b (.inl (.inl a))) + (c + 2) * Λ ≤ 2 * X.atom_2 E Φ b + G g

def height_bound_via_rational_combination : Prop := ∀ (τ : Type) [Fintype τ] (r : ℕ) (x : τ → ℚ) (θ : ℚ) (Λ : ℝ), 0 ≤ Λ →
  (∀ w, ∃ (l : Fin r → τ) (c : Fin r → ℚ), (∀ k, weighted_norm_adelic_transcendence_setup w (c k) ≤ bound Λ w) ∧ θ = ∑ k, c k * x (l k)) →
    ht θ ≤ Λ + r + ∑ t, ht (x t)

def finite_set_extension_to_large_set : Prop := ∀ (X : reduction_problem_data) (g : ℕ) (S : Finset X.K), X.has_nat_size g → uniform_measure_bound g X.y S →
  ∃ Φ, X.fiber_data_structure (4 * g + 2) Φ ∧ ∀ f ∈ S, f ≠ 0 → f ∈ Φ

def lift_implies_matrix_decomposition_property : Prop := ∀ G G', Lift G G' → matrix_block_decomposition_bound G'
def lift_implies_determinant_bounds : Prop := ∀ G G', Lift G G' → matrix_block_decomposition_bound G →
  linear_combination_determinant_bound G' ∧ bilinear_combination_determinant_bound G' ∧ matrix_column_extension_bound G'
def product_formula_implies_finite_support_log_bound : Prop := main_hypotheses_bundle_main_approximation_theorem → bound_log_inequality
def lift_preserves_derivation_span_characterization : Prop := derivation_span_by_transcendence_basis → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → has_nat_size.cramer_rule_determinant G → axiom_jacobian_criterion G'
def prop_lift_preservation_b : Prop := main_hypotheses_bundle_main_approximation_theorem → derivation_span_by_transcendence_basis → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → evaluation_at_maximal_ideal G →
  axiom_jacobian_criterion G → valuation_optimality_and_invariance G'
def derivation_lie_algebra : Prop := derivation_span_by_transcendence_basis → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → derivation_algebra
def prop_lift_preservation_c : Prop := derivation_span_by_transcendence_basis → derivation_logarithmic_matrix.derivation_uniqueness_from_basis_derivation_logarithmic_matrix_3 → bound_log_inequality → ∀ G G', Lift G G' →
  has_nat_size.entropy_admissibility G → axiom_jacobian_criterion G → valuation_optimality_and_invariance G → matrix_column_extension_bound G → valuation_bound_across_morphism G'
def prop_lift_preservation_d : Prop := derivation_span_by_transcendence_basis → commutator_log_deriv_identity → lie_algebra_decomposition_property_adelic_transcendence_setup → ∀ G G', Lift G G' →
  has_nat_size.entropy_admissibility G → axiom_jacobian_criterion G → derivation_decomposition_with_bracket_conditions G'
def weight_valuation_wronskian : Prop := main_hypotheses_bundle_main_approximation_theorem → bound_log_inequality → commutator_log_deriv_identity → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G →
  evaluation_at_maximal_ideal G → axiom_jacobian_criterion G → valuation_optimality_and_invariance G → linear_combination_determinant_bound G → bilinear_combination_determinant_bound G → bracket_height_bound G'
def prop_implication_c_nullstellensatz_lift_framework : Prop := main_hypotheses_bundle_main_approximation_theorem → height_bound_via_rational_combination
def prop_universal_implication : Prop := ∀ G, valuation_bound_across_morphism G → log_sum_monotonicity G
def prop_lift_preservation_f : Prop := main_hypotheses_bundle_main_approximation_theorem → simultaneous_approximation_property_adelic_transcendence_setup → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → axiom_jacobian_criterion G →
  valuation_optimality_and_invariance G → main_alternative G'
def prop_complex_lift_statement : Prop := bound_transfer_lemma → derivation_algebra → height_bound_via_rational_combination → finite_set_extension_to_large_set → ∀ G G₁ H G',
  lift_chain G G₁ H G' → has_nat_size.entropy_admissibility G → height_bound_from_witness G → evaluation_at_maximal_ideal G → axiom_jacobian_criterion G → valuation_optimality_and_invariance G →
  derivation_decomposition_with_bracket_conditions G → valuation_bound_across_morphism G → bracket_height_bound G → rational_point_bound_property G₁ H → descent_property_height_bound_framework_3 G G'

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
