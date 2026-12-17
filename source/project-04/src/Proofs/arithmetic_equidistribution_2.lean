module
public import Proofs.valuation_wronskian_properties
public import Proofs.height_bound_conjecture_3
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing TopologicalSpace bounded_height_framework.V.extended_scheme_height_properties smooth_proper_scheme_over_field

def arithmetic_equidistribution_implies_bound : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (q s : ℕ) (𝒜 : V.covering_data_divisor_valuation_covering_data q s)
  (D : V.divisor_data) (f : Fin (q + 1) → V.K) (l : V.real_valued_invariant), (∀ i, D.ratio_regular_on_affine (𝒜.U i) (f i)) →
  (∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : surjective_valuation_structure F),
    ∃ i, 𝒜.norm_dominance P w i ∧ l F P w = -Real.log (w.norm (P.extend_eval_to_K (f i)))) → D.bounded_height_function l

def rep_mod_p_satisfies_condition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (D : V.divisor_data),
  ∃ l, D.bounded_height_function l

def arithmetic_setup_with_special_divisors : Prop := ∀ (k : Type) [Field k] (V : smooth_proper_scheme_over_field k),
  (∀ ω, ω ≠ 0 → ∃ K : V.divisor_data, K.good_kahler_form ω) ∧ ∃ K : V.divisor_data, K.weight_function_structure

def frame_height_bound_property : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (ι : Type) [Fintype ι]
  (D : ι → V.divisor_data) (l : ι → V.real_valued_invariant) (n : ι → ℤ) (f : V.K), (∀ i, (D i).bounded_height_function (l i)) → f ≠ 0 →
  (∀ x, is_function_field_element x (f * ∏ i, (D i).eqn x ^ n i)) → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F) (w : surjective_valuation_structure F), P.pt ∉ Z →
      Real.log (w.norm (P.extend_eval_to_K f)) ≤ ∑ i, n i * l i F P w + Real.log (w.bound N)

def height_approximation_main_valuation_wronskian_derivation_main : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (A : V.divisor_data)
  (l : V.real_valued_invariant) (M : ℕ) (σ : Fin M → V.K), A.bounded_height_function l → (∀ i, A.bounded_degree_polynomial_family 1 (σ i)) →
  (∀ x, ∃ i, regular_and_invertible x (σ i * A.eqn x)) → ∃ (Z : Closeds V.X) (N : ℕ+) (C : ℝ), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.pointed_stalk_hom F), P.pt ∉ Z →
      (∀ w, |l F P w - Real.log (⨆ i, w.norm (P.extend_eval_to_K (σ i)))| ≤ Real.log (w.bound N)) ∧
        |l.log_height_with_one P - Height.logHeight (P.extend_eval_to_K ∘ σ) / finrank k F| ≤ C

def divisor_section_implication : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : smooth_proper_scheme_over_field k) (A : V.divisor_data) (m : ℕ)
  (σ : Fin (V.dim + 1) → V.K), A.auxiliary_sequence_condition m σ → A.polynomial_growth_condition_kahler_form_growth_conditions

def cotangent_minimal_generators : Prop := ∀ (A : Type) [CommRing A] [IsRegularLocalRing A] (h : A) (n : ℕ)
  (y : Fin n → AdicCompletion (maximalIdeal A) A) (J : Finset (Fin n)), (n : WithBot ℕ∞) = ringKrullDim A →
  Ideal.span (Set.range y) = maximalIdeal _ → Associated (algebraMap A _ h) (∏ i ∈ J, y i) → formally_smooth_adic_condition h

def etale_divisor_pullback : Prop := ∀ (k : Type) [Field k] (V : smooth_proper_scheme_over_field k) (D : V.divisor_data) (Y : Scheme.{0}) (π : Y ⟶ V.X)
  [Etale π] (I : Y.IdealSheafData), Function.Surjective π → is_regular_embedding I →
  (∀ y : Y, ∃ (h : V.X.presheaf.stalk (π y)) (W : Y.affineOpens) (hy : y ∈ W.1), algebraMap _ V.K h = D.eqn (π y) ∧
    (I.ideal W).map (Y.presheaf.germ W.1 y hy).hom = Ideal.span {π.stalkMap y h}) → D.stalk_condition_at_closed_points

def valuation_subring_stalk_existence : Prop := ∀ (k : Type) [Field k] (V : smooth_proper_scheme_over_field k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, is_function_field_element x f) → f ∈ O) →
    ∃ x ∈ U.1, valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk x) V.K)

def stalk_valuation_morphisms : Prop := ∀ (k : Type) [Field k] (V : smooth_proper_scheme_over_field k) (O : ValuationSubring V.K) (x y : V.X),
  valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk x) V.K) → valuation_dominance_condition_main_multivariable_approximation O (algebraMap (V.X.presheaf.stalk y) V.K) → x = y

def norm_bounds_and_valuation_specialization : Prop := norm_axioms → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → valuation_subring_stalk_existence → stalk_valuation_morphisms → arithmetic_equidistribution_implies_bound
def taylor_coefficient_norm_bounds : Prop := property_existence → arithmetic_equidistribution_implies_bound → rep_mod_p_satisfies_condition
def top_forms_and_divisors : Prop := affine_open_ring_hom_2 → germ_units → kaehler_differential_span_on_affine_open → module_rank_equals_dimension →
  exterior_power_kahler_relation → arithmetic_setup_with_special_divisors
def norm_log_bound_positivity : Prop := norm_axioms → property_existence → derivations_existence_statement → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → log_bounded_on_divisor_complement →
  proper_closed_generic_point_regularity → ∀ G, simplified_dichotomy G → frame_height_bound_property
def valuation_approximation_partition_unity : Prop := norm_axioms → property_existence → derivations_existence_statement → adjoin_element_norm_bound_valuation_wronskian_derivation_main_2 → log_bounded_on_divisor_complement →
  proper_closed_generic_point_regularity → ∀ G, simplified_dichotomy G → height_approximation_main_valuation_wronskian_derivation_main
def power_product_linear_independence : Prop := linear_independence_bound_valuation_wronskian_derivation_main → property_existence → derivations_existence_statement → valuation_subring_point_existence → divisor_section_implication

end bounded_height_framework.distance_completeness
