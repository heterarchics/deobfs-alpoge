module
public import Proofs.height_bound_valuation_framework
public import Proofs.dual_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift Real

def good_configuration_height_bound_valuation_framework (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  pair_good_condition g P T ∧ constructible_set_conclusion_bundle.pair_orthogonality_condition P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) ∧
    bounded_dependence_with_constant g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, n_residue_valuation_subring ℚ P.n O → rationals_and_elements_in_valuation_subring O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.determinant_ratio u ^ e)

def base_change_fiber_data (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, bounded_dependence_with_constant g (P.x ∘ T) (u l)) ∧ P.determinant_ratio u ≠ 0

open Classical in
def place_weight_height_bound_valuation_framework (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : valuation_subring_data_reduced_basis_valuation F) : ℝ :=
  if ∃ v, w = .inr v ∧ chart_data_matrix_quadratic_forms.bad_finite_place_condition P y v then w.cone_height else 0

variable (G : ℕ → ℕ)

def inductive_step_valuation : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), good_configuration_height_bound_valuation_framework g P T e t b → rationals_and_elements_in_valuation_subring O t → base_change_fiber_data g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.determinant_ratio u ^ e) ∨ ∃ u', base_change_fiber_data (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.determinant_ratio u) < O.valuation (P.determinant_ratio u')

def satisfiable_by_interleave : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → exponent_bound_membership (G g) E.y z → valuation_subring_data_reduced_basis_valuation.bound (.inr w) (nat_factorial (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, bounded_dependence_with_constant g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def local_unit_adjustment (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → good_configuration_height_bound_valuation_framework g P T e t b → base_change_fiber_data g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : FinitePlace F), exponent_bound_membership (G g) (P.x ∘ T) z →
    valuation_subring_data_reduced_basis_valuation.bound (.inr w) (nat_factorial (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', base_change_fiber_data (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.determinant_ratio u')) ^ e ∨
          exp (L * valuation_subring_data_reduced_basis_valuation.cone_height (.inr w)) * w (z.val (P.determinant_ratio u)) ≤ w (z.val (P.determinant_ratio u')))

def local_log_inequality : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  good_configuration_height_bound_valuation_framework g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : valuation_subring_data_reduced_basis_valuation F),
    exponent_bound_membership (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, base_change_fiber_data (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.determinant_ratio u))) - cone_relative_height w (z.val ∘ u)) +
        log (w.bound (nat_factorial (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def sup_norm_log_inequality : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  good_index_and_degree_bound g P T m k f → constructible_set_conclusion_bundle.pair_orthogonality_condition P T → (∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : valuation_subring_data_reduced_basis_valuation F), exponent_bound_membership (G g) (P.x ∘ T) z →
    ∃ u, base_change_fiber_data (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.determinant_ratio u))) - cone_relative_height w (z.val ∘ u) + place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w) +
        log (w.bound (nat_factorial (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def approximation_or_embedding : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), pair_good_condition g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y → bounded_algebraic_dependence (G g) (y ∘ T) ∨
    ∃ z : pointed_stalk_hom P.K F, exponent_bound_membership g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def global_sum_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  good_index_and_degree_bound g P T m k f → constructible_set_conclusion_bundle.pair_orthogonality_condition P T → (∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), exponent_bound_membership (G g) (P.x ∘ T) z →
      let c := fun w : valuation_subring_data_reduced_basis_valuation F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def main_height_inequality_height_bound_valuation_framework : Prop := ∀ e err, schmidt_subspace_theorem_scheme e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), good_index_and_degree_bound g P T m k f → constructible_set_conclusion_bundle.pair_orthogonality_condition P T → (∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), exponent_bound_membership (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    bounded_algebraic_dependence (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.height_from_valuations (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def prop_chain_with_one_hypothesis : Prop := jacobian_factorization_lift_preservation_main_theorems → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → matroid_extension G → filter_structure_shift_lift_convexity G → inductive_step_valuation G'
def valuation_basic_properties : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → finite_solution_bound G → ghost_map_span_estimate G → satisfiable_by_interleave G'
def valuation_monomial_integrality : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → satisfiable_by_interleave G → inductive_step_valuation G → local_unit_adjustment G' (· = 1)
def trivial_unit_group_transfer : Prop := main_hypotheses_bundle_main_approximation_theorem → ∀ G G', level_relation 1 G G' → local_unit_adjustment G (· = 1) → local_unit_adjustment G' fun _ => True
def implication_from_and : Prop := main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → geometric_height_bound_statements.pair_height_bound_statement_geometric_height_bound_statements G →
  local_unit_adjustment G (fun _ => True) → local_log_inequality G'
def conditional_transfer_to_prime : Prop := main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → global_sum_bound G → geometric_height_bound_statements.pair_height_bound_statement_geometric_height_bound_statements G →
  local_log_inequality G → sup_norm_log_inequality G'
def lift_preserves_field_property_height_bound_valuation_framework_3 : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → finite_solution_bound G → Field.field_nonvanishing_polynomial G →
  approximation_or_embedding G'
def pair_height_bounds : Prop := main_hypotheses_bundle_main_approximation_theorem → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → height_bound_from_witness G → global_sum_bound G'
def finsupp_height_abc : Prop := main_hypotheses_bundle_main_approximation_theorem → chart_data_matrix_quadratic_forms.bad_place_height_formula → ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → global_sum_bound G →
  sup_norm_log_inequality G → main_height_inequality_height_bound_valuation_framework G'
def error_bound_with_log_factor : Prop := ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → global_sum_bound G → approximation_or_embedding G → main_height_inequality_height_bound_valuation_framework G →
  (schmidt_subspace_theorem_instance_2 G → height_bound_G_variant G') ∧ (schmidt_subspace_theorem_instance_1 G → height_bound_mL_over_d_variant G')
def lift_preserves_counting_bounds_height_bound_counting_lift_3 : Prop := ∀ G G', Lift G G' → parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G →
  (height_bound_G_variant G → counting_bound_product_form G') ∧ (height_bound_mL_over_d_variant G → counting_bound_ratio_form G')
def derivation_wronskian_height : Prop := property_v_rational_descent → property_v_derivations_basis_kahler_differential_scheme_theory_2 → property_v_evaluation_determinant → geometric_height_bound_statements.number_field_valuation_subring_maps →
  ∀ G G', Lift G G' → has_nat_size.entropy_admissibility G → counting_bound_product_form G → extended_scheme_height_properties.counting_bound_zero_growth G'

end bounded_height_framework.height_bound_valuation_framework
