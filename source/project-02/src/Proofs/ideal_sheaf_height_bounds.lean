module
public import Proofs.arithmetic_equidistribution_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness
open AlgebraicGeometry NumberField Module MvPolynomial TopologicalSpace bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

abbrev vector_space_to_module {k : Type} [Field k] (V : V_structure k) : proper_integral_group_object_etale_derivations_galois_spectrum k where
  X := V.X
  toBase := V.toBase
  dim := V.dim
  algebraMap_eq := V.algebraMap_eq

def ideal_sheaf_divisibility_condition {k : Type} [Field k] {V : proper_integral_group_object_etale_derivations_galois_spectrum k} (D' : V.divisor_data) (D : V.X.IdealSheafData) : Prop :=
  ∀ (U : V.X.affineOpens) (h : Γ(V.X, U.1)) (x : V.X) (hx : x ∈ U.1), D.ideal U = Ideal.span {h} →
    regular_and_invertible x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hx h) / D'.eqn x)

def coordinate_ratio_condition_valuation_wronskian_derivation_main {k : Type} [Field k] (V : V_structure k) (A : (vector_space_to_module V).divisor_data) : Prop :=
  ∀ b, A.ratio_regular_on_affine (V.local_deriv_bound b) (V.coord 0 / V.coord b)

def ideal_sheaf_decomposition_exists : Prop := ∀ (k : Type) [Field k] (V : proper_integral_group_object_etale_derivations_galois_spectrum k) (D : V.X.IdealSheafData), is_regular_embedding D →
  ∃ D' : V.divisor_data, ideal_sheaf_divisibility_condition D' D ∧ D'.stalk_condition_at_closed_points ∧ D'.singular_locus = D.support

def coordinate_condition_exists : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k),
  ∃ A, coordinate_ratio_condition_valuation_wronskian_derivation_main V A ∧ A.adjoin_is_algebraic_valuation_implication_chain_2

def local_hom_valuation_divisibility : Prop := ∀ (k : Type) [Field k] (V : V_structure k) (F : Type) [Field F]
  [Algebra k F] (P : V.pointed_stalk_hom F), ∃ P' : (vector_space_to_module V).pointed_stalk_hom F, P'.pt = P.pt ∧
    ∀ (ι E : Type) [AddCommGroup E] [Module V.K E] (e : E) (f : ι → V.K) (z : ι → F), e ≠ 0 →
      (∀ i, f i = 0 ∨ regular_and_invertible (V := vector_space_to_module V) P.pt (f i)) →
      V_structure.projective_coordinate_condition P (fun i => f i • e) z → ∃ c : F, c ≠ 0 ∧ z = c • (P'.gen_element_of_index_schanuel_main_existence ∘ f)

def kaehler_form_field_rewrites : Prop := ∀ (k : Type) [Field k] (V : V_structure k) (D : V.X.IdealSheafData)
  (K D' A : (vector_space_to_module V).divisor_data) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (a : ℕ) (f : V.K), K.good_kahler_form ω →
  ideal_sheaf_divisibility_condition D' D → coordinate_ratio_condition_valuation_wronskian_derivation_main V A → V.ideal_sheaf_vanishing_condition D a (f • ω) →
    ∀ x, formally_rational_at_point x (f * (K.eqn x * D'.eqn x * A.eqn x ^ a))

def height_bound_outside_closed_set : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : V_structure k)
  (D : V.X.IdealSheafData) (D' : (vector_space_to_module V).divisor_data) (l : (vector_space_to_module V).real_valued_invariant), is_regular_embedding D →
  ideal_sheaf_divisibility_condition D' D → D'.bounded_height_function l → ∃ (Z : Closeds V.X) (N : ℕ+), Z ≠ ⊤ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : (vector_space_to_module V).pointed_stalk_hom F) (c : F), P.pt ∉ Z → c ≠ 0 →
      {w | V.valuation_polynomial_condition D (c • fun i => P.gen_element_of_index_schanuel_main_existence (V.coord i / V.coord 0)) w}.Finite ∧ ∀ w : FinitePlace F,
        ¬ V.valuation_polynomial_condition D (c • fun i => P.gen_element_of_index_schanuel_main_existence (V.coord i / V.coord 0)) w.maximalIdeal →
          l F P (.inr w) ≤ Real.log (valuation_subring_data_reduced_basis_valuation.bound (.inr w) N)

def divisor_ideal_sheaf_germs : Prop := etale_divisor_pullback → ideal_sheaf_decomposition_exists
def coord_ratio_local_equation : Prop := germ_units → property_existence → dual_basis_prop → divisor_section_implication → coordinate_condition_exists
def eight_hypothesis_chain_to_conclusion : Prop := main_hypotheses_bundle_main_approximation_theorem → homogeneous_polynomial_local_unit_factorization → gauss_sum_weil_representation → coordinate_condition_exists → logarithmic_inequality_on_complement_of_closed_set →
  height_approximation_main_valuation_wronskian_derivation_main → proper_closed_generic_point_regularity → height_bound_outside_closed_set
def log_bound_finite_support_2 : Prop := main_hypotheses_bundle_main_approximation_theorem → gauss_sum_weil_representation → support_finiteness_on_divisor_complement → arithmetic_setup_with_special_divisors → logarithmic_inequality_on_complement_of_closed_set → height_approximation_main_valuation_wronskian_derivation_main →
  proper_closed_generic_point_regularity → module_rank_equals_dimension → ideal_sheaf_decomposition_exists → coordinate_condition_exists → local_hom_valuation_divisibility → kaehler_form_field_rewrites →
    height_bound_outside_closed_set → height_bound_with_degree_valuation_wronskian_derivation_main_2 → height_bound_conjecture_kahler_differential_scheme_theory

end bounded_height_framework.distance_completeness
