import Proofs.fast_growing_bounds_algebraic_2
import Proofs.automorphic_forms_approximation
import Proofs.lie_slice_approximation

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.F
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.flatness_data Matrix
open matrix_quadratic_form_bounds (is_algebraically_dependent zero_adjoined_range)
open matrix_quadratic_form_bounds.F (G_composition)
open approximation_growth_bounds (definable_set_via_polynomials bounded_rank_condition_approximation_growth_bounds)

section
variable (D : flatness_data) (M : ℕ) {κ : Type} (θ : vec_2 D.n ℝ → κ → ℂ)
def neighborhood_set_def (y : vec_2 D.n ℝ) : Set (vec_2 D.n ℝ) := orbit_action (D.tag_of M) (D.shifted_set (D.minimal_sub_object y) y)
def standard_set_property (S : Set (vec_2 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.good_sequence_properties U y ∧ D.is_dense_orbit_condition U N ∧ S = orbit_action (D.tag_of M) (D.shifted_set U y)
abbrev specific_abbreviation := schneider_transcendence_height D.L D.y₀ (D.tag_of M)
def uniform_bounded_approximation (PP : Finset (gl_int D.n)) (c : ℝ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.tag_of M, ∃ P ∈ PP, D.GoodValuationFamily P c (H_det_one γ y)
def lie_lattice_approximation_property (P : gl_int D.n) (c C : ℝ) : Prop := ∀ U y N, D.GoodValuationFamily P c y → D.compatible_tau_lie U y → D.is_dense_orbit_condition U N →
  ∃ v : sq_matrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, mv_poly_zero_coeff (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • mv_poly_zero_coeff a - mv_poly_zero_coeff (v *ᵥ a)) ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ x = 0
def subalgebra_existence_property (b : ℕ) : Prop := ∀ d, ∀ p ∈ D.X, matrix_quadratic_form_bounds.F.bounded_degree_ultraproduct_valuation_measure ⊥ d (θ p) → ∃ N ≤ b * d ^ b, standard_set_property D M (neighborhood_set_def D M p) N
def dense_point_existence (𝔉 : vec_2 D.n ℝ → Prop) (C : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e → definable_set_via_polynomials D.X θ Set.univ δ V →
  ∀ (T : ℝ) (S : Finset (vec_2 D.n ℝ)) (v : vec_2 D.n ℝ → sq_matrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
      D.germ_structure_main_theorem y ∧ matrix_quadratic_form_bounds.structure_differentiable_at_zero (zero_adjoined_range w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (zero_adjoined_range w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)
def enriched_data (b : ℕ) (C : ℕ → ℕ → ℕ) : Prop := 0 < b ∧ ∃ PP c, PP.card ≤ b ∧ uniform_bounded_approximation D M PP c ∧
  ∀ P ∈ PP, lie_lattice_approximation_property D P c b ∧ dense_point_existence D θ (D.GoodValuationFamily P c) C
def field_covering_bound (ζ : ℂ) (C : ℕ → ℕ → ℕ) (k : ℕ) : Prop := ∀ Γ, D.tag_of M ≤ Γ → Γ ≤ D.tag_of 1 → ∀ V, ring_like_structure_on_relation D.L D.y₀ Γ V →
  (∃ (δ d : ℕ) (K : IntermediateField ℚ ℂ), graded_finite_generation d K ∧ ζ ∈ K ∧ definable_set_via_polynomials D.X θ K δ V) ∧
  ∀ (δ d e : ℕ) (K : IntermediateField ℚ ℂ), 0 < e → graded_finite_generation d K → ζ ∈ K → definable_set_via_polynomials D.X θ K δ V →
    {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}.Finite ∧ ∃ ω : ℕ, (ω : ℝ) ≤ C δ e * (d : ℝ) ^ (1 / (e : ℝ)) ∧
      {W | is_maximal_irreducible_in D.L D.y₀ Γ V W}.ncard ≤ ω ∧ ∀ W, is_maximal_irreducible_in D.L D.y₀ Γ V W → (∃ Z, definable_set_via_polynomials D.X θ K ω Z ∧ supported_on_finset D.L D.y₀ Γ W Z) ∧
        ∃ S, IsLeast {S | schneider_transcendence_height D.L D.y₀ Γ S ∧ W ⊆ S} S ∧ lattice_invariant_set D.L D.y₀ Γ ((C δ 1 * d : ℝ) ^ k) S
def compatible_norm_map_structure {r : ℕ} (θ' : Fin r → dual_basis_structure_galois_valuation_descent D.L D.y₀ → ℂ) (ζ : ℂ) (a : ℕ) : Prop := ∀ K : IntermediateField ℚ ℂ, ζ ∈ K → ∀ (δ : ℕ) V,
  (polynomially_defined_subset D.L D.y₀ θ' K δ V → definable_set_via_polynomials D.X θ K (a * δ) V) ∧ (definable_set_via_polynomials D.X θ K δ V → polynomially_defined_subset D.L D.y₀ θ' K (a * δ : ℕ) V)
end

def minimal_set_structure : Prop := def_inductive_property_over_bases fun D M _ _ θ => (∀ S, specific_abbreviation D M S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = orbit_action (D.tag_of M) (D.shifted_set U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | specific_abbreviation D M S ∧ p ∈ S} (neighborhood_set_def D M p) ∧ matrix_quadratic_form_bounds.F.dim D.X (G_composition θ) (neighborhood_set_def D M p) = D.sd p ∧
    ∀ N, standard_set_property D M (neighborhood_set_def D M p) N ↔ ∃ U, D.good_sequence_properties U p ∧ D.ex_mem_degree_sum U p = D.sd p ∧ D.is_dense_orbit_condition U N
def analytic_extension_property_covering_density_bounds : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ V U N v (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (G_composition θ) V → D.germ_structure_main_theorem y → matrix_quadratic_form_bounds.structure_differentiable_at_zero (zero_adjoined_range w) → is_algebraically_dependent 1 (zero_adjoined_range w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.projection_structure_step_filtration_projection U N v → D.good_sequence_properties U (y 0) → D.ex_mem_degree_sum U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)) → matrix_quadratic_form_bounds.F.level_relation D.X θ (neighborhood_set_def D M) V (y 0)
def existence_positive_bound : Prop := ∀ (D : flatness_data) M, 0 < M → ∃ c PP, 0 < c ∧ uniform_bounded_approximation D M PP c
def spec_condition_for_adjoined : Prop := ∀ (S : graded_system) (D : flatness_data) M, 0 < M → 3 ∣ M → ∀ ζ, (S.C D).ζ M ∈ IntermediateField.adjoin ℚ {ζ} →
  matrix_quadratic_form_bounds.F.Spec D.X ((S.C D).θ M) (specific_abbreviation D M) (neighborhood_set_def D M) (standard_set_property D M) ζ
def function_property : Prop := ∀ S, trivial_spectrum S → ∀ (D : flatness_data) M, 0 < M → 3 ∣ M → ∃ b₀, ∀ b ≥ b₀, subalgebra_existence_property D M ((S.C D).θ M) b
def density_bound_existence : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ P c, 0 < c → ∃ C, dense_point_existence D θ (D.GoodValuationFamily P c) C
def iterative_bound_property_covering_density_bounds : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ b C δ n, enriched_data D M θ b C → 0 < n →
  bounded_rank_condition_approximation_growth_bounds D.X θ (neighborhood_set_def D M) (standard_set_property D M) δ n (b * C δ (2 * n) * b)
def reduction_exists : Prop := def_inductive_property_over_bases fun D M κ _ θ => ∀ ζ b C, IsAlgebraic ℚ ζ → matrix_quadratic_form_bounds.F.Spec D.X θ (specific_abbreviation D M) (neighborhood_set_def D M) (standard_set_property D M) ζ →
  enriched_data D M θ b C → subalgebra_existence_property D M θ b → 16 ≤ b → Fintype.card κ ≤ b →
    field_covering_bound D M θ ζ (fun δ e => (iterated_power_tower_bounded_height_finiteness 3 b * (C (δ + 1) (16 * b * e) + 1)) ^ 8) (8 * b)
def base_iteration_existence : Prop := def_inductive_property_over_bases fun D M _ _ θ => matrix_quadratic_form_bounds.F.homogeneous_span_condition θ matrix_quadratic_form_bounds.F.algebraic_closure_Q_galois_stabilizer_arithmetic D.X → ∀ ζ, IsAlgebraic ℚ ζ →
  ∃ (R r a : ℕ) (θ' : Fin r → dual_basis_structure_galois_valuation_descent D.L D.y₀ → ℂ) (ζ' : ℂ), ζ ∈ IntermediateField.adjoin ℚ {ζ'} ∧ cone_data_transcendence_cone_existence D.L D.y₀ θ' M R ζ' ∧ compatible_norm_map_structure D θ θ' ζ' a

end fast_growing_bounds_algebraic.F
