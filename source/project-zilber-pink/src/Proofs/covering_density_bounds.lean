import Proofs.fast_growing_bounds_algebraic_2
import Proofs.automorphic_forms_approximation
import Proofs.lie_slice_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic Matrix
open matrix_quadratic_form_bounds (is_algebraically_dependent matrix_eq_entrywise)
open matrix_quadratic_form_bounds.F (theta_specialization)
open approximation_growth_bounds (definable_set_via_polynomials bounded_rank_condition_approximation_growth_bounds)

section
variable (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ)
def neighborhood_set_def (y : vec_2 D.n ℝ) : Set (vec_2 D.n ℝ) := jet_universe_contains_special_set (D.tag_of M) (D.shifted_set (D.minimal_sub_object y) y)
def standard_set_property (S : Set (vec_2 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.good_sequence_properties U y ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U N ∧ S = jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)
abbrev specific_abbreviation := schneider_transcendence_height D.L D.y₀ (D.tag_of M)
def uniform_bounded_approximation (PP : Finset (gl_int D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.tag_of M, ∃ P ∈ PP, D.approximable_by_witness P c (multiplicative_action_instance γ y)
def lie_lattice_approximation_property (P : gl_int D.n) (c C : ℝ) : Prop := ∀ U y N, D.approximable_by_witness P c y → D.compatible_tau_lie U y → D.valuation_divisibility_property_bounded_integer_matrix_constructions U N →
  ∃ v : sq_matrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, cast_vec_int_to_rat (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat (v *ᵥ a)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0
def subalgebra_existence_property (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, matrix_quadratic_form_bounds.F.bounded_field_degree ⊥ d (θ p) → ∃ N ≤ b * d ^ b, standard_set_property D M (neighborhood_set_def D M p) N
def dense_point_existence (𝔉 : vec_2 D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → definable_set_via_polynomials D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (vec_2 D.n ℝ)) (v : vec_2 D.n ℝ → sq_matrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
      D.is_good_embedding_p_adic_galois_framework y ∧ matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (matrix_eq_entrywise w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)
def quaternion_structure (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ uniform_bounded_approximation D M PP c ∧
  ∀ P ∈ PP, lie_lattice_approximation_property D P c b ∧ dense_point_existence D θ (D.approximable_by_witness P c) C
def field_covering_bound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.tag_of M ≤ Γ → Γ ≤ D.tag_of 1 → ∀ V, ring_like_structure_on_relation D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), graded_finite_generation d K ∧ ζ ∈ K ∧ definable_set_via_polynomials D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → graded_finite_generation d K → ζ ∈ K → definable_set_via_polynomials D.X θ K δ V →
    {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, is_maximal_irreducible_in D.L D.y₀ Γ V W → (∃ Z, definable_set_via_polynomials D.X θ K ω Z ∧ supported_on_finset D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ lattice_invariant_set D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def structure_equiv_lift {r : ℕ} (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (polynomially_defined_subset D.L D.y₀ θ' K δ V → definable_set_via_polynomials D.X θ K (a * δ) V) ∧ (definable_set_via_polynomials D.X θ K δ V → polynomially_defined_subset D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def minimal_set_structure : Prop := def_inductive_property_over_bases fun D M _ _ θ => (∀ S, specific_abbreviation D M S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | specific_abbreviation D M S ∧ p ∈ S} (neighborhood_set_def D M p) ∧ matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) (neighborhood_set_def D M p) = D.sd p ∧
    ∀ N, standard_set_property D M (neighborhood_set_def D M p) N ↔ ∃ U, D.good_sequence_properties U p ∧ D.product_height U p = D.sd p ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U N
def analytic_extension_property_covering_density_bounds : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ V U N v (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) V → D.is_good_embedding_p_adic_galois_framework y → matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise w) → is_algebraically_dependent 1 (matrix_eq_entrywise w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.projection_structure_step_filtration_projection U N v → D.good_sequence_properties U (y 0) → D.product_height U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)) → matrix_quadratic_form_bounds.F.level_relation D.X θ (neighborhood_set_def D M) V (y 0)
def existence_positive_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) M, 0 < M → ∃ c PP, 0 < c ∧ uniform_bounded_approximation D M PP c
def spec_condition_for_adjoined : Prop := ∀ (S : zeta_measure_structure) (D : data_bundle_almost_complex_lattice_automorphic) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  matrix_quadratic_form_bounds.F.Spec D.X ((S.C D).θ M) (specific_abbreviation D M) (neighborhood_set_def D M) (standard_set_property D M) ζ
def function_property : Prop := ∀ S, trivial_spectrum S → ∀ (D : data_bundle_almost_complex_lattice_automorphic) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, subalgebra_existence_property D M ((S.C D).θ M) b
def density_bound_existence : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, dense_point_existence D θ (D.approximable_by_witness P c) C
def iterative_bound_property_covering_density_bounds : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ b C δ n, quaternion_structure D M θ b C → 0 < n →
  bounded_rank_condition_approximation_growth_bounds D.X θ (neighborhood_set_def D M) (standard_set_property D M) δ n (b * C δ (2 * n) * b)
def reduction_exists : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → matrix_quadratic_form_bounds.F.Spec D.X θ (specific_abbreviation D M) (neighborhood_set_def D M) (standard_set_property D M) ζ →
  quaternion_structure D M θ b C → subalgebra_existence_property D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    field_covering_bound D M θ ζ (fun δ e => (iterated_power_tower_bounded_height_finiteness 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def auxiliary_field_reduction : Prop := def_inductive_property_over_bases fun D M _ _ θ => matrix_quadratic_form_bounds.F.homogeneous_span_condition θ matrix_quadratic_form_bounds.F.algebraic_closure_Q_in_C D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → period_domain_seminorm_axiom_bundle D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ presentation_data_descent_data_frobenius_lifting D.L D.y₀ θ' M R ζ' ∧ structure_equiv_lift D θ θ' ζ' a

end fast_growing_bounds_algebraic.F
