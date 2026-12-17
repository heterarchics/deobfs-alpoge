module
public import Proofs.strong_growth_ackermann_bound
public import Proofs.diophantine_height_conjecture

@[expose] public section

namespace bounded_height_framework.height_bound_counting_lift
def bound_function_1 : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition V.height_bound_framework_2.iterated_triple_composition_a
def bound_function_2 : ℕ → ℕ := V.algebraic_independence_bounding.iterated_99_composition V.height_bound_framework_2.iterated_ackermann_composition
end bounded_height_framework.height_bound_counting_lift

noncomputable section
namespace bounded_height_framework.height_bound_counting_lift
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2

def valuation_subring_divisibility_condition (P : Pair) (m k : ℕ) {t N : ℕ} (u : Fin t → P.K) (f : Fin N → P.K) : Prop :=
  ∀ (O : ValuationSubring P.K) (b : Fin (P.M + 1)), (∀ q : ℚ, (q : P.K) ∈ O) → (∀ i, P.x i / P.x b ∈ O) →
    ∃ I : Fin P.n → Fin t, P.determinant_ratio (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.determinant_ratio (u ∘ I) ^ m) ∈ O) ∧
      ((∃ j, O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) → ∀ l, O.valuation (u (I l)) = 1)

def good_index_and_degree_bound (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  pair_good_condition g P T ∧ m + k + N ≤ g ∧ ∀ i, bounded_rational_expression g P.x (f i / P.determinant_ratio (P.x ∘ T) ^ m)

def gaussian_space_structure (g : ℕ) (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop :=
  ∃ t ≤ g, ∃ u : Fin t → P.K, (∀ l, bounded_rational_expression g P.x (u l)) ∧ valuation_subring_divisibility_condition P m k u f

def height_bound_with_error_term_height_bound_counting_lift (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), good_index_and_degree_bound g P T m k f → gaussian_space_structure g P m k f →
    (∀ i, bounded_height_number_field_structure g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y →
      bounded_algebraic_dependence (e g (finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.defect_sum y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + err g m (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def height_bound_with_linear_coefficient (Q : ℕ → ∀ (P : Pair) (_ : ℕ), (Fin (P.n + 1) → P.K) → Prop) (A : ℕ → ℕ) (e : ℕ → ℕ → ℕ)
    (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), good_index_and_degree_bound g P T m 0 f →
    Q g P m f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), structure_equivalence_under_substitution P.x y →
      bounded_algebraic_dependence (e g (finrank ℚ F)) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤ A g * P.defect_sum y + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def place_matrix_nonsingular (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) : Prop := (∃ j, P.g j = 1) ∧ ∀ i, P.decomposition_property m k (f i)

variable (G : ℕ → ℕ)

def height_bound_G_variant : Prop := height_bound_with_error_term_height_bound_counting_lift (fun g _ => G g) fun g _ d L => G (g + d) * (1 + L)
def height_bound_mL_over_d_variant : Prop := height_bound_with_error_term_height_bound_counting_lift (shifted_bound_function_algebraic_independence_bounding G) fun g m d L => m * (L / d) + G (g + d)
def counting_bound_product_form : Prop :=
  height_bound_with_linear_coefficient (fun g P m f => gaussian_space_structure g P m 0 f) G (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def counting_bound_ratio_form : Prop :=
  height_bound_with_linear_coefficient (fun g P m f => gaussian_space_structure g P m 0 f) G (shifted_bound_function_algebraic_independence_bounding G) fun g d L => G g * (L / d) + G (g + d)
def counting_bound_zero_growth : Prop :=
  height_bound_with_linear_coefficient (fun _ P m f => place_matrix_nonsingular P m 0 f) (fun _ => 0) (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def bounded_discriminant_encard_bound : Prop :=
  ∀ (g b : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K), good_index_and_degree_bound g P T m 0 f →
    gaussian_space_structure g P m 0 f ∨ place_matrix_nonsingular P m 0 f → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ b → |discr F| ≤ b →
      {y : Fin (P.M + 1) → F | structure_equivalence_under_substitution P.x y ∧ ¬ bounded_algebraic_dependence (G g) (y ∘ T) ∧ P.defect_sum y ≤ b}.encard ≤ G (g + b)

def place_valuation_counting_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K),
  f ≠ 0 → height_bound_implication_chain.pair_orthogonality_condition P T → good_index_and_degree_bound g P T m k f → gaussian_space_structure g P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧ Field.bounded_family_operations (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧
    0 < R ∧ (∀ a i, bounded_rational_expression g P.x (u a i)) ∧ (∀ a, P.determinant_ratio (u a) ≠ 0) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.determinant_ratio (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (indicator_threshold_function : Fin m → InfinitePlace F → Fin n) (hb_result : Fin m → FinitePlace F → Fin n),
        chart_data_matrix_quadratic_forms.height_bound_property_height_bound_specialization k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.determinant_ratio (u a)))
          (fun a i => z.val (u a i)) (chart_data_matrix_quadratic_forms.bad_finite_place_condition P fun b => z.val (P.x b)) indicator_threshold_function hb_result

def bounded_log_height_encard : Prop := ∀ (g M : ℕ) (F : Type) [Field F] [NumberField F], M + finrank ℚ F ≤ g →
  {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g}.encard ≤ G g

def resultant_valuation_derivations : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), place_matrix_nonsingular P m k f →
  gaussian_space_structure (2 * (P.M + 1) ^ 2) P m k f
def existence_of_type_and_map : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.decomposition_property m k (f i)) →
  ∃ g T, good_index_and_degree_bound g P T m k f ∧ gaussian_space_structure g P m k f
def lift_preserves_main_bound : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → transcendence_height_bounds.finite_coefficients_bound G → transcendence_height_bounds.valuation_lower_bound_approximation_derivation_extension G →
  place_valuation_counting_bound G'
def height_bound_growth_estimates : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → Field.field_nonvanishing_polynomial G → place_valuation_counting_bound G →
  (height_bound_implication_chain.valuation_derivation_height_inequality G → height_bound_G_variant G') ∧ (weighted_family.pair_height_bound_height_bounds_transfer G → height_bound_mL_over_d_variant G')
def lift_preserves_counting_bounds_height_bound_counting_lift_3 : Prop := ∀ G G', Lift G G' → parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G →
  (height_bound_G_variant G → counting_bound_product_form G') ∧ (height_bound_mL_over_d_variant G → counting_bound_ratio_form G')
def derivation_wronskian_height : Prop := resultant_valuation_derivations → ∀ G G', Lift G G' → counting_bound_product_form G → counting_bound_zero_growth G'
def bounded_polynomial_height : Prop := ∀ G G', Lift G G' → bounded_log_height_encard G'
def lift_combines_bounds_to_main : Prop := ∀ G G', Lift G G' → bounded_log_height_encard G → counting_bound_product_form G → counting_bound_zero_growth G → bounded_discriminant_encard_bound G'
def polynomial_height_finiteness : Prop := existence_of_type_and_map → ∀ G, (height_bound_G_variant G → pointwise_linear_growth_bound) ∧ (good_function_structure_probabilistic_independence_bounds G → height_bound_mL_over_d_variant G → affine_slope_growth_bound_diophantine_approximation_height_bounds) ∧
  (counting_bound_product_form G → height_bound_conjecture_diophantine_approximation_height_bounds)

def height_upper_bound_property_with_derivation_valuation : Prop := Computable bound_function_1 ∧ height_bound_G_variant bound_function_1 ∧ counting_bound_product_form bound_function_1 ∧
  counting_bound_zero_growth bound_function_1 ∧ bounded_discriminant_encard_bound bound_function_1
def adelic_transcendence_setup : Prop := Computable bound_function_2 ∧ height_bound_mL_over_d_variant bound_function_2 ∧ counting_bound_ratio_form bound_function_2
def field_structure_main_convergence : Prop := transcendence_height_bounds.lift_preserves_property_a_approximation_derivation_extension → transcendence_height_bounds.lift_preserves_property_h_approximation_derivation_extension → parametrized_height_bounds.valuation_homomorphism_properties → computability_preservation_algebraic_independence_bounding →
  resultant_valuation_derivations → lift_preserves_main_bound → height_bound_growth_estimates → lift_preserves_counting_bounds_height_bound_counting_lift_3 → derivation_wronskian_height → bounded_polynomial_height → lift_combines_bounds_to_main →
    (def_convergent_sequence_a → height_upper_bound_property_with_derivation_valuation) ∧ (def_convergent_sequence_b → adelic_transcendence_setup)

end bounded_height_framework.height_bound_counting_lift
