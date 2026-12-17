module
public import Proofs.divisor_valuation_covering_data
public import Proofs.wronskian_valuation_extension_2
public import Proofs.dual_derivations_transcendence_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

def product_formula_axiom : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : theory_with_continuous_lub F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : theory_with_continuous_lub F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.place_weight_place_norm_weight_bound ∧
    (w.bound N ≠ 1 → w.place_weight_place_norm_weight_bound ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : theory_with_continuous_lub F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : theory_with_continuous_lub F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : theory_with_continuous_lub F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : theory_with_continuous_lub F, Real.log (⨆ i, w.norm (x i))

open Classical in
def archimedean_correction_term {F ι : Type} [Field F] [NumberField F] (w : theory_with_continuous_lub F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.place_weight_place_norm_weight_bound else 0

def derivation_wronskian_valuation_condition {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (shift_deriv : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, rationals_and_elements_in_valuation_subring O t →
  ∃ u : Fin n → K, (∀ i, bounded_dependence_with_constant g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => shift_deriv j (u i) / u i).det)

def schmidt_subspace_theorem_scheme (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  pair_good_condition g P T → height_bound_implication_chain.pair_orthogonality_condition P T → ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F),
    exponent_bound_membership (e g (finrank ℚ F)) (P.x ∘ T) z → bounded_algebraic_dependence (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : theory_with_continuous_lub F → ℝ, ℓ.support.Finite → (∀ w : theory_with_continuous_lub F, ∃ u : Fin P.n → P.K, (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (u i)) ∧
      P.determinant_ratio u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) +
        Real.log (w.bound (bound_factorial g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def schmidt_subspace_theorem_instance_1 : Prop := schmidt_subspace_theorem_scheme (shifted_bound_function_algebraic_independence_bounding G) fun g d L => L + G (g + d)
def schmidt_subspace_theorem_instance_2 : Prop := schmidt_subspace_theorem_scheme (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def ghost_map_span_estimate : Prop := ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.good_tuple_structure_truncated_gauge_approximation g a → E.good_tuple_structure_truncated_gauge_approximation g b → (∀ O : ValuationSubring E.K, rationals_and_elements_in_valuation_subring O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom E.K F) (w : theory_with_continuous_lub F), exponent_bound_membership (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (bound_factorial g)) → ∃ j, 1 ≤ w.bound (bound_factorial (G g)) * w.norm (z.val (b j))

def lower_bound_on_determinant_valuation : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  pair_good_condition g P T → height_bound_implication_chain.pair_orthogonality_condition P T → s ≤ g → (∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) → bounded_dependence_with_constant g (P.x ∘ T) b →
  derivation_wronskian_valuation_condition g (P.x ∘ T) P.shift_deriv t b → ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : theory_with_continuous_lub F),
    exponent_bound_membership (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (bound_factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, bounded_dependence_with_constant g (P.x ∘ T) (u i)) ∧ P.determinant_ratio u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.determinant_ratio u))) + Real.log (w.bound (bound_factorial (G g)))

def lower_bound_with_archimedean_correction : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  pair_good_condition g P T → height_bound_implication_chain.pair_orthogonality_condition P T → s ≤ g → (∀ j, bounded_dependence_with_constant g (P.x ∘ T) (t j)) → bounded_dependence_with_constant g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, rationals_and_elements_in_valuation_subring O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * wronskian_bracket P.shift_deriv (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F) (w : theory_with_continuous_lub F),
    exponent_bound_membership (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (bound_factorial g)) →
      ∃ u : Fin P.n → P.K, (∀ i, bounded_dependence_with_constant (G g) (P.x ∘ T) (u i)) ∧ P.determinant_ratio u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.determinant_ratio u))) - archimedean_correction_term w (z.val ∘ u) + Real.log (w.bound (bound_factorial (G g)))

def height_bound_via_algebraic_independence_valuation_wronskian_derivation_main : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), pair_good_condition g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, bounded_dependence_with_constant g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ bounded_dependence_with_constant g (P.x ∘ T) (a i)) →
  (∀ l, bounded_dependence_with_constant g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), rationals_and_elements_in_valuation_subring O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : pointed_stalk_hom P.K F), exponent_bound_membership (G g) (P.x ∘ T) z →
    bounded_algebraic_dependence (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : theory_with_continuous_lub F → Fin q,
      (∀ (w : theory_with_continuous_lub F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (bound_factorial g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : theory_with_continuous_lub F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)

def ranked_field_data : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∈ (𝒜.U 0).1 → ∃ z : pointed_stalk_hom V.K F,
    z.val = P.gen_element_of_index_schanuel_main_existence ∧ ∀ g, 𝒜.size_bound_class g → bounded_algebraic_dependence (G g) (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) ∨ exponent_bound_membership g 𝒜.τ z

def derivation_wronskian_in_arrangement : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s)
  (shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.divisor_data) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.size_bound_class g →
  (∀ a b, shift_deriv b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.good_kahler_form (φ • max_minors_matrix 𝒜.τ) →
  K.ratio_regular_on_affine (𝒜.U i) κ → D.stalk_condition_at_closed_points → 𝒜.divisor_condition_divisor_valuation_covering_data g D i h → derivation_wronskian_valuation_condition (G g) 𝒜.τ shift_deriv (𝒜.t i) (κ / φ * h)

def dual_basis_prop : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, bounded_dependence_with_constant g τ f) ∧
    ∃ shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, shift_deriv b (τ a) = if a = b then 1 else 0

def nonarchimedean_root_bounds : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → valuation_lower_bound_approximation_derivation_extension G → ghost_map_span_estimate G'
def frames_log_sum_bounds : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G →
  (weighted_family.pair_height_bound_height_bounds_transfer G → schmidt_subspace_theorem_instance_1 G') ∧ (height_bound_implication_chain.valuation_derivation_height_inequality G → schmidt_subspace_theorem_instance_2 G')
def bound_function_properties : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → finite_coefficients_bound G → ghost_map_span_estimate G → lower_bound_on_determinant_valuation G'
def lift_preserves_property_6 : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → ghost_map_span_estimate G → lower_bound_with_archimedean_correction G'
def lift_preserves_property_5 : Prop := product_formula_axiom → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → ghost_map_span_estimate G → parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G →
  height_bound_via_algebraic_independence_valuation_wronskian_derivation_main G'
def valuation_stalk_construction : Prop := ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → ranked_field_data G'
def relation_1_preserves_property : Prop := derivation_basis_and_valuation_bound → module_rank_equals_dimension → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 →
  ∀ G G', level_relation 1 G G' → size_bound_class.entropy_admissibility G → derivation_wronskian_in_arrangement G'
def transcendence_basis_derivation : Prop := module_rank_equals_dimension → derivations_basis_exists → derivation_logarithmic_matrix.existence_dual_derivations → dual_basis_prop
def lift_preserves_property_3 : Prop := product_formula_axiom → valuation_subring_point_existence → ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → ghost_map_span_estimate G →
  ranked_field_data G → simplified_dichotomy G'
def schwarz_lemma_height_bounds : Prop := product_formula_axiom → dual_basis_prop → module_rank_equals_dimension → derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2 → form_wedge_decomposition →
  ∀ G G', Lift G G' → size_bound_class.entropy_admissibility G → ranked_field_data G → simplified_dichotomy G → derivation_wronskian_in_arrangement G → lower_bound_on_determinant_valuation G →
    lower_bound_with_archimedean_correction G → height_bound_via_algebraic_independence_valuation_wronskian_derivation_main G →
      (schmidt_subspace_theorem_instance_1 G → estimate_with_error_G G') ∧ (schmidt_subspace_theorem_instance_2 G → estimate_multiplicative_error G')

end bounded_height_framework.distance_completeness
