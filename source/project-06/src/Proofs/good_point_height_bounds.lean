module
public import Proofs.transcendence_error_bounds_2
public import Proofs.transcendence_degree_height_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.transcendence_degree_height_bounds
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.extended_scheme_height_properties bounded_height_framework.distance_completeness
open bounded_height_framework.height_bound_counting_lift bounded_height_framework.height_bound_valuation_framework Real

structure good_point_structure_transcendence_degree_height_bounds (s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) {F : Type} [Field F] [NumberField F]
    (z : pointed_stalk_hom P.K F) : Prop where
  lifted_polynomial : exponent_bound_membership s (P.x ∘ T) z
  transfer : ∀ A B : Set P.K, (∀ x ∈ A ∪ B, bounded_dependence_with_constant s (P.x ∘ T) x) →
    (∀ O : ValuationSubring P.K, rationals_and_elements_in_valuation_subring O (fun x : A => (x : P.K)) → ∃ b ∈ B, 1 ≤ O.valuation b) →
    ∀ w : theory_with_continuous_lub F, (∀ x ∈ A, w.norm (z.val x) ≤ 1) → ∃ b ∈ B, 1 ≤ w.bound N * w.norm (z.val b)
  frames : ∀ (N' : ℕ+) (ℓ : theory_with_continuous_lub F → ℝ), ℓ.support.Finite → (∀ w, ∃ u, matrix_submodule_retraction s P T u ∧
    ℓ w ≤ log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) + log (w.bound N')) →
      ∑ᶠ w, ℓ w ≤ 1 / (s + 1) * logHeight (z.val ∘ P.x) + E + 2 * finrank ℚ F * log (N' : ℕ)

variable (a : ℕ) (G : ℕ → ℕ)

def local_unit_adjustment : Prop := ∀ (g L s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K) (u : Fin P.n → P.K), pair_transcendence_condition a P T → good_configuration_height_bound_valuation_framework g P T e t b → matrix_submodule_retraction g P T u →
  G^[L] g ≤ s → ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : FinitePlace F), good_point_structure_transcendence_degree_height_bounds s N E P T z →
    theory_with_continuous_lub.bound (.inr w) N = 1 → (∀ j, w (z.val (t j)) ≤ 1) → (∀ l, w (z.val (u l)) = 1) →
      ∃ u', matrix_submodule_retraction s P T u' ∧ (∀ l, w (z.val (u' l)) = 1) ∧ (1 ≤ w (z.val b) * w (z.val (P.determinant_ratio u')) ^ e ∨
        exp (L * theory_with_continuous_lub.local_height_weight (.inr w)) * w (z.val (P.determinant_ratio u)) ≤ w (z.val (P.determinant_ratio u')))

def local_nonvanishing_bound_transcendence_degree_height_bounds : Prop := ∀ (g s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r n : ℕ)
  (t : Fin r → P.K) (b : Fin n → P.K), pair_transcendence_condition a P T → pair_valuation_witness_property g P T e t b → G g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : theory_with_continuous_lub F), good_point_structure_transcendence_degree_height_bounds s N E P T z →
    (∀ j, w.norm (z.val (t j)) ≤ 1) → ∃ u i, matrix_submodule_retraction s P T u ∧ z.val (b i) ≠ 0 ∧ z.val (P.determinant_ratio u) ≠ 0 ∧
      1 ≤ w.bound N * (w.norm (z.val (b i)) * w.norm (z.val (P.determinant_ratio u)) ^ e)

def local_log_inequality : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (e r : ℕ)
  (t : Fin r → P.K) (b : P.K), pair_transcendence_condition a P T → good_configuration_height_bound_valuation_framework g P T e t b → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : theory_with_continuous_lub F), good_point_structure_transcendence_degree_height_bounds s N E P T z →
    (∀ i, w.norm (z.val (t i)) ≤ 1) → ∃ u, matrix_submodule_retraction s P T u ∧
      -log (w.norm (z.val b)) ≤ e * (log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u)) +
        (e + 1) * log (w.bound N) +
          (log⁺ (w.norm (z.val b))⁻¹ + 2 * e * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def sup_norm_log_inequality : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), pair_transcendence_condition a P T → good_index_and_degree_bound g P T m k f → height_bound_implication_chain.pair_orthogonality_condition P T →
  (∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) → f ≠ 0 → G^[j + 1] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : theory_with_continuous_lub F), good_point_structure_transcendence_degree_height_bounds s N E P T z →
    ∃ u, matrix_submodule_retraction s P T u ∧ log (⨆ i, w.norm (z.val (f i))) - k * log (⨆ b, w.norm (z.val (P.x b))) ≤
      m * (log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) + place_weight_height_bound_valuation_framework P (z.val ∘ P.x) w) +
        (m + 1) * log (w.bound N) +
          (∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))) / (j + 1)

def global_sum_bound : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ) (f : Fin r → P.K),
  pair_transcendence_condition a P T → good_index_and_degree_bound g P T m k f → height_bound_implication_chain.pair_orthogonality_condition P T → (∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (f i)) ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), exponent_bound_membership (G g) (P.x ∘ T) z →
      let c := fun w : theory_with_continuous_lub F =>
        ∑ i, log⁺ (w.norm (z.val (f i))) + 2 * m * ∑ l, log⁺ (w.norm (z.val (P.x (T l))))
      c.support.Finite ∧ ∑ᶠ w, c w ≤ G g * (finrank ℚ F + logHeight (z.val ∘ P.x))

def height_upper_bound_transcendence_degree_height_bounds : Prop := ∀ (g j s : ℕ) (N : ℕ+) (E : ℝ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k r : ℕ)
  (f : Fin r → P.K), pair_transcendence_condition a P T → good_index_and_degree_bound g P T m k f → height_bound_implication_chain.pair_orthogonality_condition P T →
  (∀ i, valuation_ring_condition_height_bound_valuation_framework P m k (f i)) → f ≠ 0 → G^[(j + 1) * G g] g ≤ s →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), good_point_structure_transcendence_degree_height_bounds s N E P T z → logHeight (z.val ∘ f) / finrank ℚ F ≤
    m * P.height_from_valuations (z.val ∘ P.x) + (k + 1 / (j + 1) : ℝ) * (logHeight (z.val ∘ P.x) / finrank ℚ F) +
      (m * E / finrank ℚ F + (4 * m + 2) * log (N : ℕ) + 1)

def weighted_potential_structure : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K), pair_transcendence_condition a P T →
  pair_good_condition g P T → (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), exponent_bound_membership (G g) (P.x ∘ T) z →
    logHeight (z.val ∘ P.x) ≤ G g * (finrank ℚ F + logHeight (z.val ∘ f))

def Core (g s : ℕ) : Prop := ∃ G, admissible_growth (g + 1) G ∧ global_sum_bound (g + 1) G ∧ height_upper_bound_transcendence_degree_height_bounds (g + 1) G ∧ weighted_potential_structure (g + 1) G ∧
  G^[(2 * G (G g) + 1) * G g] g ≤ s

def main_approximation_property_transcendence_degree_height_bounds (s : ℕ → ℕ) (N : ℕ → ℕ+) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)), pair_transcendence_condition (g + 1) P T → pair_good_condition g P T → height_bound_implication_chain.pair_orthogonality_condition P T →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), zero_preserving_map P.x y →
      has_small_degree_annihilator (e g (finrank ℚ F)) (y ∘ T) ∨ ∃ z : pointed_stalk_hom P.K F, z.val ∘ P.x = y ∧
        good_point_structure_transcendence_degree_height_bounds (s g) (N g) (err g (finrank ℚ F) (log |(discr F : ℝ)|)) P T z

def trivial_unit_group_transfer : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → inductive_step_valuation a G → local_unit_adjustment a G'
def norm_valuation_power_rules : Prop := product_formula_axiom → ∀ a G G', field_lifting_and_implicit_function a G G' → pair_valuation_transfer a G → local_nonvanishing_bound_transcendence_degree_height_bounds a G'
def implication_from_and : Prop := product_formula_axiom → ∀ a G G', field_lifting_and_implicit_function a G G' → local_nonvanishing_bound_transcendence_degree_height_bounds a G → local_unit_adjustment a G → local_log_inequality a G'
def conditional_transfer_to_prime : Prop := product_formula_axiom → ∀ a G G', field_lifting_and_implicit_function a G G' → global_sum_bound a G → local_nonvanishing_bound_transcendence_degree_height_bounds a G → local_log_inequality a G →
  sup_norm_log_inequality a G'
def pair_height_bounds : Prop := product_formula_axiom → ∀ a G G', field_lifting_and_implicit_function a G G' → global_sum_bound a G'
def iterate_bound_nonvanishing : Prop := product_formula_axiom → height_bound_specialization.bad_place_height_formula → ∀ a G G', field_lifting_and_implicit_function a G G' → global_sum_bound a G →
  sup_norm_log_inequality a G → height_upper_bound_transcendence_degree_height_bounds a G'
def aeval_evaluation_and_growth_bounds : Prop := ∀ a G G', field_lifting_and_implicit_function a G G' → weighted_potential_structure a G'
def error_bound_with_log_factor : Prop := approximation_condition_weighted_triple_approximation → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  main_approximation_property_transcendence_degree_height_bounds s N e err → approximation_teichmuller e fun g m d L => m * err g d L / d + (4 * g + 2) * log (N g : ℕ) + 1
def lift_preserves_counting_bounds_height_bound_counting_lift_3 : Prop := approximation_condition_weighted_triple_approximation → ∀ s N e err, (∀ g, Core g (s g)) → (∀ g d L, 0 ≤ L → 0 ≤ err g d L) →
  main_approximation_property_transcendence_degree_height_bounds s N e err → height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) s e
    fun g d L => s g * (err g d L / d + log (N g : ℕ) + 1)
def shifted_error_bound : Prop := property_v_rational_descent → property_v_derivations_basis_kahler_differential_scheme_theory_2 → property_v_evaluation_determinant → geometric_height_bound_statements.number_field_valuation_subring_maps →
  ∀ A e err, height_bound_with_linear_coefficient (fun _ P m f => ∀ i, valuation_ring_condition_height_bound_valuation_framework P m 0 (f i)) A e err →
    main_error_bound_statement_transcendence_degree_height_bounds (fun g => e ((g + 2) ^ 2)) fun g => err ((g + 2) ^ 2)

end bounded_height_framework.transcendence_degree_height_bounds
