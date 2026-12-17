module
public import Proofs.height_bound_valuation_framework
public import Proofs.dual_derivations_valuation

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness bounded_height_framework.height_bound_counting_lift Real

def good_configuration_height_bound_valuation_framework (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e : ℕ) {s : ℕ} (t : Fin s → P.K) (b : P.K) : Prop :=
  pair_good_condition g P T ∧ height_bound_implication_chain.pair_orthogonality_condition P T ∧ s ≤ g ∧ e ≤ g ∧ (∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) ∧
    bounded_dependence_with_constant g (P.x ∘ T) b ∧ b ≠ 0 ∧ ∀ O : ValuationSubring P.K, is_special_valuation_subring ℚ P.n O → rationals_and_elements_in_valuation_subring O t →
      ∃ u : Fin P.n → P.K, (∀ l, O.valuation (u l) = 1) ∧ 1 ≤ O.valuation (b * P.determinant_ratio u ^ e)

def matrix_submodule_retraction (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (u : Fin P.n → P.K) : Prop :=
  (∀ l, bounded_dependence_with_constant g (P.x ∘ T) (u l)) ∧ P.determinant_ratio u ≠ 0

open Classical in
def place_weight_height_bound_valuation_framework (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : theory_with_continuous_lub F) : ℝ :=
  if ∃ v, w = .inr v ∧ chart_data_matrix_quadratic_forms.bad_finite_place_condition P y v then w.place_weight_place_norm_weight_bound else 0

variable (G : ℕ → ℕ)

def inductive_step_valuation : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K)
  (O : ValuationSubring P.K) (u : Fin P.n → P.K), good_configuration_height_bound_valuation_framework g P T e t b → rationals_and_elements_in_valuation_subring O t → matrix_submodule_retraction g P T u →
  (∀ l, O.valuation (u l) = 1) → 1 ≤ O.valuation (b * P.determinant_ratio u ^ e) ∨ ∃ u', matrix_submodule_retraction (G g) P T u' ∧
    (∀ l, O.valuation (u' l) = 1) ∧ O.valuation (P.determinant_ratio u) < O.valuation (P.determinant_ratio u')

def valuation_subring_existence_height_bound_valuation_framework : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom E.K F) (w : FinitePlace F),
  Fintype.card E.τ ≤ g → exponent_bound_membership (G g) E.y z → theory_with_continuous_lub.bound (.inr w) (bound_factorial (G g)) = 1 →
    ∃ O : ValuationSubring E.K, (∀ q : ℚ, (q : E.K) ∈ O) ∧ ∀ x, bounded_dependence_with_constant g E.y x →
      (x ∈ O ↔ w (z.val x) ≤ 1) ∧ (O.valuation x < 1 ↔ w (z.val x) < 1)

def inductive_step_finite_place (Q : ℕ → Prop) : Prop := ∀ (g L : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K)
  (b : P.K) (u : Fin P.n → P.K), Q L → L ≤ g → good_configuration_height_bound_valuation_framework g P T e t b → matrix_submodule_retraction g P T u →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : FinitePlace F), exponent_bound_membership (G g) (P.x ∘ T) z →
    theory_with_continuous_lub.bound (.inr w) (bound_factorial (G g)) = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', matrix_submodule_retraction (G g) P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧
        (1 ≤ w (z.val b) * w (z.val (P.determinant_ratio u')) ^ e ∨
          exp (L * theory_with_continuous_lub.place_weight_place_norm_weight_bound (.inr w)) * w (z.val (P.determinant_ratio u)) ≤ w (z.val (P.determinant_ratio u')))

def log_inequality_all_places : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e s : ℕ) (t : Fin s → P.K) (b : P.K),
  good_configuration_height_bound_valuation_framework g P T e t b → ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : theory_with_continuous_lub F),
    exponent_bound_membership (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u, matrix_submodule_retraction (G g) P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u)) +
        log (w.bound (bound_factorial (G g))) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def sup_norm_log_inequality : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  good_index_and_degree_bound g P T m k f → height_bound_implication_chain.pair_orthogonality_condition P T → (∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : theory_with_continuous_lub F), exponent_bound_membership (G g) (P.x ∘ T) z →
    ∃ u, matrix_submodule_retraction (G g) P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) + place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w) +
        log (w.bound (bound_factorial (G g))) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (g + 1)

def approximation_or_embedding : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), pair_good_condition g P T →
  ∀ (F : Type) [Field F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y → bounded_algebraic_dependence (G g) (y ∘ T) ∨
    ∃ z : pointed_stalk_hom P.K F, exponent_bound_membership g (P.x ∘ T) z ∧ z.val ∘ P.x = y

def height_sum_bound_height_bound_valuation_framework : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  good_index_and_degree_bound g P T m k f → height_bound_implication_chain.pair_orthogonality_condition P T → (∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), exponent_bound_membership (G g) (P.x ∘ T) z →
      let c := fun w : theory_with_continuous_lub F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def main_height_inequality_height_bound_valuation_framework : Prop := ∀ e err, schmidt_subspace_theorem_scheme e err → ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ)
  (f : Fin N → P.K), good_index_and_degree_bound g P T m k f → height_bound_implication_chain.pair_orthogonality_condition P T → (∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) → f ≠ 0 →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), exponent_bound_membership (e (G g) (finrank ℚ F) + G g) (P.x ∘ T) z →
    bounded_algebraic_dependence (e (G g) (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨ logHeight (z.val ∘ f) / finrank ℚ F ≤
      m * P.defect_sum (z.val ∘ P.x) + (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
        (m * err (G g) (finrank ℚ F) (log |(discr F : ℝ)|) / finrank ℚ F + G g)

def resultant_integrality_valuation : Prop := wronskian_algebraic_independence → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → matroid_extension G → filter_structure_shift_lift_convexity G → inductive_step_valuation G'
def valuation_basic_properties : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G → ghost_map_span_estimate G → valuation_subring_existence_height_bound_valuation_framework G'
def valuation_monomial_integrality : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → valuation_subring_existence_height_bound_valuation_framework G → inductive_step_valuation G → inductive_step_finite_place G' (· = 1)
def trivial_unit_group_transfer : Prop := product_formula_axiom → ∀ G G', level_relation 1 G G' → inductive_step_finite_place G (· = 1) → inductive_step_finite_place G' fun _ => True
def lift_preserves_trivial_unit_group_height_bound_valuation_framework_3 : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → geometric_height_bound_statements.pair_height_bound_statement_geometric_height_bound_statements G →
  inductive_step_finite_place G (fun _ => True) → log_inequality_all_places G'
def valuation_preservation_and_aeval_scaling : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → height_sum_bound_height_bound_valuation_framework G → geometric_height_bound_statements.pair_height_bound_statement_geometric_height_bound_statements G →
  log_inequality_all_places G → sup_norm_log_inequality G'
def lift_preserves_field_property_height_bound_valuation_framework_3 : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G → Field.field_nonvanishing_polynomial G →
  approximation_or_embedding G'
def pair_height_bounds : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → height_bound_from_witness G → height_sum_bound_height_bound_valuation_framework G'
def finsupp_height_abc : Prop := product_formula_axiom → chart_data_matrix_quadratic_forms.bad_place_height_formula → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → height_sum_bound_height_bound_valuation_framework G →
  sup_norm_log_inequality G → main_height_inequality_height_bound_valuation_framework G'
def height_bound_growth_estimates : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → height_sum_bound_height_bound_valuation_framework G → approximation_or_embedding G → main_height_inequality_height_bound_valuation_framework G →
  (schmidt_subspace_theorem_instance_2 G → height_bound_G_variant G') ∧ (schmidt_subspace_theorem_instance_1 G → height_bound_mL_over_d_variant G')
def lift_preserves_counting_bounds_height_bound_counting_lift_3 : Prop := ∀ G G', Lift G G' → parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G →
  (height_bound_G_variant G → counting_bound_product_form G') ∧ (height_bound_mL_over_d_variant G → counting_bound_ratio_form G')
def derivation_wronskian_height : Prop := property_v_rational_descent → property_v_derivations_basis_kahler_differential_scheme_theory_2 → property_v_evaluation_determinant → geometric_height_bound_statements.number_field_valuation_subring_maps →
  ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → counting_bound_product_form G → extended_scheme_height_properties.counting_bound_zero_growth G'

end bounded_height_framework.height_bound_valuation_framework
