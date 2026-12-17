import Proofs.almost_complex_lattice_data
import Proofs.quadratic_form_bounds_8

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (sieve_parameter_conditions chain_threshold_structure is_algebraically_dependent zero_adjoined_range ex)
open flatness_data

namespace flatness_data
variable (D : flatness_data)
def GoodValuationFamily (P : gl_int D.n) (c : ℝ) (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧
  ∃ χ, matrix_quadratic_form_bounds.weight_data c ((P.1.map (Int.cast : ℤ → ℝ))ᵀ * D.real_quadratic_operator y * P.1.map (Int.cast : ℤ → ℝ)) χ
def neighborhood_set_construction (y : vec_2 D.n ℝ) : Set (vec_2 D.n ℝ) := orbit_action (D.tag_of 3) (D.shifted_set (D.minimal_sub_object y) y)
def def_is_adelic_cover (S : Set (vec_2 D.n ℝ)) (N : ℕ) : Prop := ∃ U y, D.good_sequence_properties U y ∧ D.is_dense_orbit_condition U N ∧ S = orbit_action (D.tag_of 3) (D.shifted_set U y)
def low_rank_decomposition_circuit_complexity_encoding_3 (y : vec_2 D.n ℝ) (N : ℕ) : Prop :=
  ∃ U, D.good_sequence_properties U y ∧ (∀ x ∈ U, ∀ x' ∈ U, ad D.L ℚ x *ᵥ x' ∈ D.minimal_sub_object y) ∧ D.is_dense_orbit_condition U N
abbrev is_toric_image_set := schneider_transcendence_height D.L D.y₀ (D.tag_of 3)
variable {D} (C : D.galois_descent_data_approximation_admissibility)
def galois_descent_data_approximation_admissibility.closure_under_ops_analytic_closure_operations (k : IntermediateField ℚ ℂ) (y : vec_2 D.n ℝ) : Prop :=
  y ∈ D.X ∧ FiniteDimensional ℚ k ∧ C.ζ 3 ∈ k ∧ ∀ i j, C.θ 3 y i / C.θ 3 y j ∈ k
def galois_descent_data_approximation_admissibility.bounded_growth_embeddings (k : IntermediateField ℚ ℂ) (y : vec_2 D.n ℝ) (η : ℝ) : Prop := 0 ≤ η ∧ ∃ s : ℂ, s ≠ 0 ∧ ∀ i,
  s * C.θ 3 y i ∈ k ∧ IsIntegral ℤ (s * C.θ 3 y i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * C.θ 3 y i)‖ ≤ Real.exp η
end flatness_data
def def_inductive_property_over_bases (P : ∀ (D : flatness_data) (_ : ℕ) (κ : Type) [Fintype κ], (vec_2 D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ∀ (D : flatness_data) (M : ℕ) (κ : Type) [Fintype κ] θ 𝒯, 0 < M → 3 ∣ M → D.Base M θ 𝒯 → P D M κ θ

def torus_shift_covering : Prop := ∀ D : flatness_data, ∃ (c : ℝ) (PP : Finset (gl_int D.n)), 0 < c ∧
  ∀ y ∈ D.X, ∃ γ ∈ D.tag_of 3, ∃ P ∈ PP, D.GoodValuationFamily P c (H_det_one γ y)
def def_finite_stratification : Prop := ∀ (D : flatness_data) P (c : ℝ), 0 < c → ∃ 𝒞 : Set D.cone_data_approximation_admissibility, 𝒞.Finite ∧ ∀ y, D.GoodValuationFamily P c y → ∃ a ∈ 𝒞, y ∈ a.set
def def_integral_approximation_bound : Prop := ∀ (D : flatness_data) P (c : ℝ), 0 < c → ∃ C : ℝ, ∀ U y N, D.GoodValuationFamily P c y → D.compatible_tau_lie U y → D.is_dense_orbit_condition U N →
  ∃ v : sq_matrix D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ C * N ^ 2) ∧ ∀ a, mv_poly_zero_coeff (v *ᵥ a) ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • mv_poly_zero_coeff a - mv_poly_zero_coeff (v *ᵥ a)) ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ x = 0
def base_transfer_along_lift : Prop := ∀ (D : flatness_data) (M : ℕ), 0 < M → 3 ∣ M → ∃ (r : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base M θ 𝒯
def zero_set_volume_bound : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.G_composition θ) W ↔
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X D.tempered_analytic_functions W ∧ orbit_action (D.tag_of M) W = W
def good_uniformization_hypotheses : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ y c₀, D.germ_structure_main_theorem y → (∀ t ∈ Metric.ball (0 : ℂ) 1, θ (y t) c₀ ≠ 0) →
  ∃ U, D.compatible_tau_lie U (y 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.shifted_set U (y 0)) ∧ ∀ a b,
    is_algebraically_dependent a (fun t => D.co D.y₀ (y t)) → is_algebraically_dependent b (fun t => matrix_quadratic_form_bounds.F.ratio_in_field θ c₀ (y t)) → D.ex_mem_degree_sum U (y 0) + 1 ≤ a + b
def proper_valuation_subring : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ W, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.G_composition θ) W →
  ∃ (B : Set (vec_2 D.n ℝ)) (h : vec_2 D.n ℝ → ℂ) (U : rational_submodule D.n), B ⊆ W ∧ h ∈ matrix_quadratic_form_bounds.F.G_composition θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ orbit_action (D.tag_of M) B) ∧
    (∀ f f', D.structure_differentiable_at_zero f → D.structure_differentiable_at_zero f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0) ∧
    (∀ y ∈ B, D.stewart_theorem_identity U y ∧ B ⊆ D.shifted_set U y) ∧ ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → gl_int D.n),
      (∀ i, γ i ∈ D.tag_of M ∧ ∀ y ∈ B, H_det_one (γ i) y ∈ B) ∧
        ad D.L ℚ x = ∑ i, c i • ((γ i).1.map (Int.cast : ℤ → ℚ) - 1)
def countable_fields : Prop := def_inductive_property_over_bases fun D _ _ _ θ => ∀ (a : D.cone_data_approximation_admissibility) V (ε : ℝ), matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.G_composition θ) V → 0 < ε →
  ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (vec_2 D.n ℝ)) (v : vec_2 D.n ℝ → sq_matrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ p ∈ a.set ∧ D.good_matrix_predicate ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
      D.germ_structure_main_theorem y ∧ matrix_quadratic_form_bounds.structure_differentiable_at_zero (zero_adjoined_range w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ is_algebraically_dependent 1 (zero_adjoined_range w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)
def master_axioms : Prop := def_inductive_property_over_bases fun D M _ _ θ => ∀ U y, D.compatible_tau_lie U y →
  matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D.X (matrix_quadratic_form_bounds.F.G_composition θ) (orbit_action (D.tag_of M) (D.shifted_set U y)) ∧
    matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.G_composition θ) (orbit_action (D.tag_of M) (D.shifted_set U y)) = D.ex_mem_degree_sum U y
def lie_lattice_transfer_property_matrix_quadratic_form_bounds : Prop := ∀ (S : graded_system) (D : flatness_data) σ y y' u, (S.C D).is_Galois_equivariant_pair σ y y' u → D.sd y' = D.sd y ∧
  permutation_agreement_data u (D.minimal_sub_object y) (D.minimal_sub_object y') ∧ ∀ U, D.stewart_theorem_identity U y → ∃ U', D.stewart_theorem_identity U' y' ∧ permutation_agreement_data u U U' ∧
    Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.ex_mem_degree_sum U' y' = D.ex_mem_degree_sum U y ∧
    ∀ x ∈ D.shifted_set U y, ∃ x' ∈ D.shifted_set U' y', ∃ v, (S.C D).is_Galois_equivariant_pair σ x x' v ∧ ∀ N, 0 < N → ∃ γ ∈ D.tag_of 3,
      H_det_one γ '' D.shifted_set U' y' = D.shifted_set U' y' ∧ analytic_group_data N (v N) (γ.1 * u N)
def homomorphism_compatibility : Prop := ∀ (D D' : flatness_data) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) σ α y y' y'' u u'', D.Hom D' α → C.is_Galois_equivariant_pair σ y y' u →
  C'.is_Galois_equivariant_pair σ (α.map (Rat.cast : ℚ → ℝ) *ᵥ y) y'' u'' →
    ∃ β, D.Hom D' β ∧ shift_invariant_data u u'' α β ∧ y'' = β.map (Rat.cast : ℚ → ℝ) *ᵥ y'
def Real (D : flatness_data) {g : ℕ} (U : rational_submodule D.n) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.real_matrix g ℚ) (y : vec_2 D.n ℝ) (τ : matrix_quadratic_form_bounds.valuation_ring_structure g) : Prop :=
  D.stewart_theorem_identity U y ∧ τ ∈ matrix_quadratic_form_bounds.symm_implies g ∧ Set.InjOn ρ U ∧ (∀ x ∈ U, matrix_quadratic_form_bounds.subring_second_projection_condition (ρ x) ∧ ∀ x' ∈ U,
    ρ (ad D.L ℚ x *ᵥ x') = ρ x * ρ x' - ρ x' * ρ x) ∧ ∃ r : vec_2 D.n ℝ →ₗ[ℝ] matrix_quadratic_form_bounds.real_matrix g ℝ, (∀ x, r (int_to_rat_coe x) = matrix_quadratic_form_bounds.toR (ρ x)) ∧
      ∀ x ∈ real_span_lie U, matrix_quadratic_form_bounds.cast_to_complex τ * r x - r x * matrix_quadratic_form_bounds.cast_to_complex τ = (2 : ℝ) • r (ad D.L ℝ y *ᵥ x)
def real_transfer_property : Prop := ∀ (S : graded_system) (D : flatness_data) (g : ℕ) U ρ σ y y' u (τ τ' : matrix_quadratic_form_bounds.valuation_ring_structure g) v, Real D U ρ y τ →
  (S.C D).is_Galois_equivariant_pair σ y y' u → matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v → matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 → ∃ U' ρ', Real D U' ρ' y' τ' ∧ permutation_agreement_data u U U' ∧
    ∃ d : ℕ, 0 < d ∧ ∀ N : ℕ, 0 < N → ∀ a b (A B : matrix_quadratic_form_bounds.real_matrix g ℤ), mv_poly_zero_coeff a ∈ U → mv_poly_zero_coeff b ∈ U' →
      (∀ i, ((d * N : ℕ) : ℤ) ∣ (u (d * N) *ᵥ a - b) i) → matrix_quadratic_form_bounds.int_to_rat_matrix A = (d : ℚ) • ρ (mv_poly_zero_coeff a) → matrix_quadratic_form_bounds.int_to_rat_matrix B = (d : ℚ) • ρ' (mv_poly_zero_coeff b) →
        matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)
def ring_homomorphism_properties : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y u, C.is_Galois_equivariant_pair σ y y u → ∀ a, ad D.L ℝ y *ᵥ int_to_rat_coe (mv_poly_zero_coeff a) = 0 →
  ∀ (N : ℕ) i, 0 < N → (N : ℤ) ∣ (u N *ᵥ a - a) i
def galois_characterization : Prop := ∀ (S : graded_system) (D : flatness_data), matrix_quadratic_form_bounds.F.Spec D.X ((S.C D).θ 3) D.is_toric_image_set D.neighborhood_set_construction D.def_is_adelic_cover ((S.C D).ζ 3)
def spectral_data_statement : Prop := ∀ (D : flatness_data) (κ : Type) [Fintype κ] (θ : vec_2 D.n ℝ → κ → ℂ) 𝒯, D.Base 3 θ 𝒯 →
  matrix_quadratic_form_bounds.F.auxiliary_data_bundle D.X θ D.neighborhood_set_construction D.def_is_adelic_cover
def siegel_parabolic_covering : Prop := (∀ D : flatness_data, ∃ (r : ℕ) (θ : vec_2 D.n ℝ → Fin r → ℂ), ∃ 𝒯, D.Base 3 θ 𝒯 ∧
  matrix_quadratic_form_bounds.F.finite_witness_set D.X (matrix_quadratic_form_bounds.F.G_composition θ) D.is_toric_image_set) → main_subgroup_property
def bounded_N_property (S : graded_system) : Prop := ∀ D : flatness_data, ∃ c : ℕ, ∀ y k η, (S.C D).closure_under_ops_analytic_closure_operations k y → (S.C D).bounded_growth_embeddings k y η →
  ∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def number_theoretic_transfer (S : graded_system) : Prop := ∀ D : flatness_data, ∃ c : ℕ, ∀ y k N, (S.C D).closure_under_ops_analytic_closure_operations k y → D.low_rank_decomposition_circuit_complexity_encoding_3 y N →
  (S.C D).bounded_growth_embeddings k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : rational_submodule D.n) (X : ℕ), U ≠ ⊥ ∧
    D.stewart_theorem_identity U y ∧ U ≤ D.minimal_sub_object y ∧ D.is_dense_orbit_condition U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def subspace_reduction (S : graded_system) : Prop := ∀ D : flatness_data, ∃ c : ℕ, ∀ y k U X, (S.C D).closure_under_ops_analytic_closure_operations k y → D.stewart_theorem_identity U y → U ≤ D.minimal_sub_object y → U ≠ ⊥ →
  D.is_dense_orbit_condition U X → ∃ y₁ k₁, (S.C D).closure_under_ops_analytic_closure_operations k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.minimal_sub_object y₁) < Module.finrank ℚ (D.minimal_sub_object y) ∧ ∀ N₁, D.low_rank_decomposition_circuit_complexity_encoding_3 y₁ N₁ → ∃ N, D.low_rank_decomposition_circuit_complexity_encoding_3 y N ∧ N ≤ (X + N₁ + 2) ^ c
def trivial_spectrum (S : graded_system) : Prop := ∀ D : flatness_data, matrix_quadratic_form_bounds.F.polynomial_bounded_degree_condition D.X ((S.C D).θ 3) D.neighborhood_set_construction D.def_is_adelic_cover ⊥
def second_main_implication_statement : Prop := ∀ S, bounded_N_property S → number_theoretic_transfer S → subspace_reduction S → trivial_spectrum S
def dedekind_zeta_nonvanishing_strip : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ (K : Type) [Field K] [NumberField K], ∃ f : ℂ → ℂ,
  DifferentiableOn ℂ f {s | 1 - δ < s.re} ∧ (∀ s, 1 < s.re → f s = (s - 1) * NumberField.dedekindZeta K s) ∧
    ∀ s, 1 - δ < s.re → f s ≠ 0

theorem top (W : graded_system → Prop) (t : matrix_quadratic_form_bounds.F.axiom_main_conclusion) (sys : ∃ S, W S) (spec : galois_characterization) (orbit_action : spectral_data_statement) (st : siegel_parabolic_covering)
    (monoid_inequality_bound : ∀ S, W S → bounded_N_property S) (ht : ∀ S, W S → bounded_N_property S → number_theoretic_transfer S) (lt : ∀ S, subspace_reduction S) (cast_to_complex : second_main_implication_statement) : main_subgroup_property := by
  obtain ⟨S, w⟩ := sys
  refine st fun D => ?_
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  exact ⟨_, _, _, b, t _ _ _ _ _ _ _ _ _ b.model (spec S D) (cast_to_complex S (monoid_inequality_bound S w) (ht S w (monoid_inequality_bound S w)) (lt S) D) (orbit_action D _ _ _ b)⟩

end almost_complex_lattice_automorphic
