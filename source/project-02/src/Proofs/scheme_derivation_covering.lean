import Proofs.extended_scheme_height_props
import Proofs.hermite_norm_curve_props
import Proofs.scheme_valuation_cover
import Proofs.minkowski_extension_data

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory smooth_proper_integral_curve
open Scheme (is_wth_power_form)
open scoped ENNReal NNReal TensorProduct
set_option linter.unusedVariables false

structure main_prop_structure : Prop extends Scheme.scheme_data_bundle where
  def_X : reduced_basis_valuation.conjecture_bundle_reduced_basis_valuation
  base_change_compatibility_condition_holds : base_change_compatibility_condition
  nonempty_extension_existence_valuation_ideal_multiplicative_properties : valuation_transfer_main
  tensor_product_is_integral_domain_scheme_height_bounds : geometric_structure_bundle
  branch : smooth_proper_integral_curve.tower_solution
  analytic_solution_set : root_continuation_monodromy
  transcendental_adjoin_pres : transcendental_adjoin_preservation
  measurability_integral_bound_2 : derivation_interpolation_data.measurability_integral_bound
  embed : derivation_interpolation_data.witt_vector_coeff_bounds
  local_smoothness : derivation_interpolation_data.local_smoothness_from_nonzero_derivation
  jacobian_presentation : jacobian_presentation_property
  function_field_stalk_valuation : derivation_interpolation_data.valuation_ring_axioms_integral_scheme
  main_result_279 : derivation_interpolation_data.evaluation_at_maximal_ideal
  quasi_theta_properties : derivation_interpolation_data.affine_open_valuation_axioms
  restrict : derivation_interpolation_data.iterative_approximation_estimates
  eval_mv_poly_at_z : derivation_interpolation_data.curve_over_field_axiom
  affine_open_finite_gen_2 : derivation_interpolation_data.affine_open_subalgebra_finite_gen

theorem main_prop_structure.theorem_placeholder (k : main_prop_structure) : large_curve_properties_bundle := { k, k.toscheme_data_bundle with }

section
variable {E K : Type} [Field E] [Field K] [Algebra E K] (d : Derivation E K K)

structure good_pair_for_derivation {A : Type} [CommRing A] [Algebra A K] (B : Subalgebra A K) (θ : K) : Prop where
  ne : θ ≠ 0
  fin : Algebra.FiniteType A B
  fraction_ring_representation : IsFractionRing B K
  red : ∀ (k : Type) [Field k] [Algebra A k], _root_.IsReduced (k ⊗[A] B)
  upper_range_set_is_closed : ∀ a ∈ B, d a / θ ∈ B
  log : ∀ W : ValuationSubring K, (B : Set K) ⊆ W → ∃ c ∈ W, ∃ u, θ = c * (d u / u)
  normal : ∀ h, (∀ W : ValuationSubring K, smooth_proper_integral_curve.Over E W → (B : Set K) ⊆ W → h ∈ W) → ∃ c : A, c ≠ 0 ∧ c • h ∈ B
  loc : ∀ W : ValuationSubring K, smooth_proper_integral_curve.Over E W → (B : Set K) ⊆ W → ∀ z ∈ W, d z / θ ∈ W
  gen : ∀ W : ValuationSubring K, smooth_proper_integral_curve.Over E W → (B : Set K) ⊆ W → ∃ z ∈ B, d z ≠ 0 ∧ θ / d z ∈ W

def cone_bound_implication_chain (O : ValuationSubring E) (m : ℕ) (φ : K) : Prop :=
  ∀ W, Scheme.weighted_homogeneous_support_condition O W → ∃ c ∈ W, ∃ u, φ = c * (d u / u) ^ m

def kahler_span (m : ℕ) : Set K := {φ | is_wth_power_form d m φ ∧ ∀ O ≠ ⊤, cone_bound_implication_chain d O m φ}

def dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 (m : ℕ) {n : ℕ} (s : Fin n → K) : Prop :=
  LinearIndependent E s ∧ ∀ φ, is_wth_power_form d m φ ↔ φ ∈ Submodule.span E (.range s)

variable [NumberField E]

def atlas_condition {n : ℕ} (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K) : Prop := (∀ i, good_pair_for_derivation d (B i) (θ i)) ∧
  ∀ W : ValuationSubring K, smooth_proper_integral_curve.Over (𝓞 E) W → ∃ i, (B i : Set K) ⊆ W

def existence_of_covering_family_extended_scheme_height_properties : Prop := ∃ (n : ℕ) (B : Fin n → Subalgebra (𝓞 E) K) (θ : Fin n → K), atlas_condition d B θ

def scaled_difference_membership (t : K) (m : ℕ) (h : ℝ) : Prop := ∀ (n : ℕ) (s : Fin n → K) (γ : InfinitePlace E → Matrix (Fin n) (Fin n) E)
  (γ' : FinitePlace E → Matrix (Fin n) (Fin n) E), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s →
  (∀ v, (γ v).det ≠ 0 ∧ ∀ i σ, InfinitePlace.mk σ = v → lindelof_integral σ m (∑ j, γ v i j • s j) t ≤ 1) →
  (∀ v, (γ' v).det ≠ 0 ∧ ∀ i, cone_bound_implication_chain d (bounded_degree_set v) m (∑ j, γ' v i j • s j)) → {v : FinitePlace E | v (γ' v).det ≠ 1}.Finite →
    ∑ v : InfinitePlace E, v.mult * Real.log (v (γ v).det) + ∑ᶠ v : FinitePlace E, Real.log (v (γ' v).det) ≤ h

end

def log_index_minus_sum {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K] (M : Submodule (𝓞 E) K) (m : ℕ) {n : ℕ}
    (s : Fin n → K) (t : K) : ℝ :=
  Real.log (index M s) - ∑ σ : E →+* ℂ, Real.log (hermite_minimum_norm m (character_integral_power_mean σ m s t)).toReal

def affine_cover_pair : Prop := scheme_property_wrapper fun {E A} _ _ _ _ C _ _ f i => ∀ d : Derivation E C.field C.field, d ≠ 0 → ∀ U δ h,
  good_parametrization_structure f U δ → ∃ (B : Subalgebra A C.field) (θ : C.field), (B : Set C.field) = .range (restrict_embedding_to_smaller_subalgebra C i U h) ∧
    good_pair_for_derivation d B θ ∧ ∀ a, d (restrict_embedding_to_smaller_subalgebra C i U h a) = restrict_embedding_to_smaller_subalgebra C i U h (δ a) * θ

def transcendental_module_characterization : Prop := dvr_smooth_pullback_predicate fun {E} _ _ C _ f i m => ∀ (d : Derivation E C.field C.field) t,
  Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) →
    existence_of_covering_family_extended_scheme_height_properties d ∧ ∀ φ, φ • omega_tprod E m (D E _ t) ∈ differential_submodule C f i m ↔ φ ∈ kahler_span d m

def rank_formula : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : smooth_proper_integral_curve E), 2 ≤ C.genus_2 →
  finrank E (C.submodule_infimum_outside_set ∅ 1) = C.genus_2 ∧ ∀ m ≥ 2, finrank E (C.submodule_infimum_outside_set ∅ m) = (2 * m - 1) * (C.genus_2 - 1)

def height_equivalence : Prop := ∀ (E : Type) [Field E] [NumberField E] (C : smooth_proper_integral_curve E) (d : Derivation E C.field C.field) t
  (m : ℕ) (h : ℝ), Transcendental E t → d t = 1 → (∀ u, D E _ u = d u • D E _ t) → 0 < m → (mordell_weil_height_bound C m h ↔ scaled_difference_membership d t m h)

def base_change_mth_power : Prop := two_field_property_wrapper fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => ∀ (B : Subalgebra (𝓞 E) K) θ, good_pair_for_derivation d B θ →
  ∀ O : ValuationSubring L, O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' B),
    cone_bound_implication_chain d' O m (φ * algebraMap K K' θ ^ m) → φ ∈ Submodule.span O (algebraMap K K' '' B)

def divisor_class_properties : Prop := single_field_property_wrapper fun {E K} _ _ _ _ d _ m => ∀ φ,
  (∀ (n : ℕ) (B : Fin n → _) θ, atlas_condition d B θ → (∀ i, φ / θ i ^ m ∈ B i) → φ ∈ kahler_span d m) ∧
    ∀ (B : Subalgebra (𝓞 E) K) θ, good_pair_for_derivation d B θ → φ ∈ kahler_span d m → φ / θ ^ m ∈ B

def existence_of_basis_for_mth_power : Prop := single_field_property_wrapper fun {E K} _ _ _ _ d _ m => ∃ (n : ℕ) (s : Fin n → K), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s

def padic_integrality : Prop := single_field_property_wrapper fun {E K} _ _ _ _ d _ m => existence_of_covering_family_extended_scheme_height_properties d → ∃ M : Submodule (𝓞 E) K,
  (M : Set K) = kahler_span d m ∧ M.FG ∧ ∀ φ, is_wth_power_form d m φ ↔ φ ∈ Submodule.span E (M : Set K)

def span_transfer_to_valuation_subring : Prop := two_field_property_wrapper fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' _ m => existence_of_covering_family_extended_scheme_height_properties d → ∀ O : ValuationSubring L,
  O ≠ ⊤ → ∀ φ ∈ Submodule.span L (algebraMap K K' '' kahler_span d m),
    cone_bound_implication_chain d' O m φ ↔ φ ∈ Submodule.span O (algebraMap K K' '' kahler_span d m)

def subadditive_monotone_functional : Prop := single_field_property_wrapper fun {E K} _ _ _ _ d t m => ∀ (σ : E →+* ℂ) (n : ℕ) (s : Fin n → K),
  (∀ c : Fin n → E, character_integral_power_mean σ m s t (fun j => σ (c j)) = lindelof_integral σ m (∑ j, c j • s j) t) ∧
  (∀ c, character_integral_power_mean (ComplexEmbedding.conjugate σ) m s t (star c) = character_integral_power_mean σ m s t c) ∧
    (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s → norm_structure_extended_scheme_height_properties m (character_integral_power_mean σ m s t))

def le_pow_two : Prop := two_field_property_wrapper fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m =>
  (purely_transcendental L K' ∧ Transcendental L (algebraMap K K' t)) ∧
  (∀ (O : ValuationSubring L) φ, cone_bound_implication_chain d (O.comap (algebraMap E L)) m φ → cone_bound_implication_chain d' O m (algebraMap K K' φ)) ∧
    ∀ (n : ℕ) (s : Fin n → K), (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d' m fun j => algebraMap K K' (s j)) ∧ ∀ τ : L →+* ℂ,
      character_integral_power_mean τ m (fun j => algebraMap K K' (s j)) (algebraMap K K' t) = character_integral_power_mean (τ.comp (algebraMap E L)) m s t

def height_degree_bound_extended_scheme_height_properties : Prop := two_field_property_wrapper fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => ∀ h : ℝ,
  scaled_difference_membership d' (algebraMap K K' t) m (finrank E L * h) → scaled_difference_membership d t m h

def module_height_optimality : Prop := two_field_property_wrapper fun {E K L K'} _ _ _ _ _ _ _ _ _ _ d d' t m => existence_of_covering_family_extended_scheme_height_properties d → ∀ (M : Submodule (𝓞 E) K)
  (n : ℕ) (s : Fin n → K), (M : Set K) = kahler_span d m → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_3 d m s → (∀ j, s j ∈ M) →
    scaled_difference_membership d' (algebraMap K K' t) m (finrank E L * log_index_minus_sum M m s t) ∧
      ((∃ i : L, i ^ 2 = -1) → ∀ h, scaled_difference_membership d' (algebraMap K K' t) m h → finrank E L * log_index_minus_sum M m s t ≤ h)

def statement_triple_implies_integral : Prop := main_prop_structure → Integral
def computable_witness_evaluation : Prop := main_prop_structure → Integral → affine_cover_pair
def splitting_field_implication : Prop := main_prop_structure → Integral → abelian_data
def five_hypotheses_chain_to_opaque_conclusion : Prop := main_prop_structure → Integral → affine_cover_pair → abelian_data → divisor_class_properties → transcendental_module_characterization
def seven_hypotheses_chain_to_opaque_conclusion : Prop := main_prop_structure → Integral → affine_cover_pair → abelian_data → divisor_class_properties → padic_integrality → transcendental_module_characterization → good_section_axioms
def hypothesis_implies_rank_formula_result : Prop := main_prop_structure → rank_formula
def two_hypotheses_implies_height_equivalence_result : Prop := main_prop_structure → valuation_subring_classification_extended_scheme_height_properties → height_equivalence
def hypothesis_to_opaque_result_2 : Prop := main_prop_structure → base_change_mth_power
def three_hypotheses_dual_height_result : Prop := main_prop_structure → valuation_subring_classification_extended_scheme_height_properties → base_change_mth_power → divisor_class_properties
def hypothesis_implies_basis_existence_result : Prop := main_prop_structure → existence_of_basis_for_mth_power
def prop_a1_implication_chain : Prop := main_prop_structure → divisor_class_properties → existence_of_basis_for_mth_power → bounded_height_number_field_structure → padic_integrality
def order_prop_single : Prop := main_prop_structure → boundedness_property → norm_axiomatization_property → subadditive_monotone_functional
def prop_a3_implication_chain : Prop := main_prop_structure → base_change_mth_power → span_intersection_property → divisor_class_properties → span_transfer_to_valuation_subring
def prop_a4_implication_chain : Prop := main_prop_structure → le_pow_two
def prop_a5_implication_chain : Prop := valuation_subring_classification_extended_scheme_height_properties → subadditive_monotone_functional → le_pow_two → height_degree_bound_extended_scheme_height_properties
def prop_a6_implication_chain : Prop := valuation_subring_classification_extended_scheme_height_properties → padic_integrality → span_transfer_to_valuation_subring → index_type_resolution_approximation_system → subadditive_monotone_functional → hermitian_invariant_properties → le_pow_two → module_height_optimality
def prop_a7_single_proposition : Prop := derivation_ideal_divisibility
def prop_a8_implication_chain : Prop := main_prop_structure → wit_polynomial_condition
def trace_to_commutator_formula_implication : Prop := main_prop_structure → graded_commutator_formula
def derivation_ideal_divisibility_via_scheme_structure : Prop := main_prop_structure → derivation_ideal_divisibility → scheme_point_ideal_equivalence → valuation_order_characterization_extended_scheme_height_properties
def integrality_cardinality_implies_formal_smoothness : Prop := main_prop_structure → Integral → affine_cover_pair → derivation_existence_conjecture → injective_nonzero_galois_stable → integrality_cardinality_equivalence
def full_chain_implies_entropy_axioms : Prop := main_prop_structure → Integral → affine_cover_pair → derivation_existence_conjecture → injective_nonzero_galois_stable → graded_commutator_formula → valuation_order_characterization_extended_scheme_height_properties → integrality_cardinality_equivalence → height_one_spectrum_properties
def valuation_order_implies_height_bound : Prop := derivation_existence_conjecture → height_one_spectrum_properties → height_one_localization_lift → height_lower_bound_via_morphism

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
