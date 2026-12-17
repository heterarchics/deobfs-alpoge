import Proofs.adelic_cover_integral_basis
import Proofs.diophantine_lie_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (sieve_parameter_conditions chain_threshold_structure is_algebraically_dependent zero_adjoined_range ex)
open flatness_data

def int_vec_to_rat {n : ℕ} (γ : gl_int n) : sq_matrix n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def cons_bit {n : ℕ} (U : rational_submodule n) : Submodule ℂ (vec_2 n ℂ) := Submodule.span ℂ ((fun x => aeval_comp_C_eq_algebraMap (int_to_rat_coe x)) '' (U : Set (vec_2 n ℚ)))
def rational_to_real_matrix {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace flatness_data
variable (D : flatness_data)
def center_submodule (U : rational_submodule D.n) : rational_submodule D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def shift_deriv (U : rational_submodule D.n) : rational_submodule D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : rational_submodule D.n) (y : vec_2 D.n ℝ) : Submodule ℂ (vec_2 D.n ℂ) := cons_bit U ⊓ LinearMap.range (D.pm y).mulVecLin
def projection_structure_step_filtration_projection (U : rational_submodule D.n) (N : ℕ) (v : sq_matrix D.n ℤ) : Prop := 0 < N ∧ ∀ a, mv_poly_zero_coeff (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • mv_poly_zero_coeff a - mv_poly_zero_coeff (v *ᵥ a)) ⬝ᵥ kernel_span_preserved D.L ℚ *ᵥ x = 0
def trivial_ad_span_condition (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.shift_deriv (D.minimal_sub_object y) = ⊥
def orbit_intersect_set (S K : Set (vec_2 D.n ℝ)) : Set (Set (vec_2 D.n ℝ)) :=
  {Y | (∃ γ, preserves_structure D.L D.y₀ γ ∧ Y = H_det_one γ '' S) ∧ (Y ∩ K).Nonempty}
def field_data (S : Set (vec_2 D.n ℝ)) (x : vec_2 D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.tag_of 3, H_det_one γ x ∈ S → H_det_one γ '' S = S
def prime_set (B : Set (vec_2 D.n ℝ)) : Prop :=
  ∀ f f', D.structure_differentiable_at_zero f → D.structure_differentiable_at_zero f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def subadditive_monotone_function_weight_system_pairing_2 (B : Set (vec_2 D.n ℝ)) (U : rational_submodule D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → gl_int D.n),
  (∀ i, γ i ∈ D.tag_of 3 ∧ ∀ y ∈ B, H_det_one (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (int_vec_to_rat (γ i) - 1)
variable {D} (C : D.galois_descent_data_approximation_admissibility)
def galois_descent_data_approximation_admissibility.transfer_relation_at_N (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (N : ℕ) (x x' : vec_2 D.n ℝ) : Prop := ∃ v, C.is_Galois_equivariant_pair σ x x' v ∧ analytic_group_data N (v N) (u N)
def galois_descent_data_approximation_admissibility.transfer_set_map (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (B S : Set (vec_2 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.transfer_relation_at_N σ u N x x'
end flatness_data
namespace F
def theta_abelian_variety_heights : Prop := ∀ (D : flatness_data) (M : ℕ), (∀ γ, γ ∈ D.tag_of M ↔ preserves_structure D.L D.y₀ γ ∧ analytic_group_data M γ.1 1) ∧
  ∀ γ, preserves_structure D.L D.y₀ γ → D.structure_sigma_decomposition_and_lattice D (int_vec_to_rat γ)
def gram_matrix_determinant : Prop := ∀ (D : flatness_data) U y, D.compatible_tau_lie U y → (∃ N, D.is_dense_orbit_condition U N) ∧ (∀ N, D.is_dense_orbit_condition U N ↔ ∃ v, D.projection_structure_step_filtration_projection U N v) ∧
  (∃ a ∈ real_span_lie U, y - a ∈ real_span_lie (D.center_submodule U)) ∧ D.compatible_tau_lie (D.center_submodule U) y ∧ D.good_sequence_properties (D.minimal_sub_object y) y ∧
  (∀ x ∈ D.X, x ∈ D.shifted_set U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.ex_mem_degree_sum U y ∧ D.prime_set (D.shifted_set U y) ∧
  ∀ N v, D.projection_structure_step_filtration_projection U N v → ∀ x ∈ D.X, D.good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) x ↔ D.compatible_tau_lie U x
def galois_gl_finite_fiber : Prop := ∀ (D : flatness_data) U y, D.compatible_tau_lie U y → (∀ x ∈ D.shifted_set U y, D.compatible_tau_lie U x ∧ D.ex_mem_degree_sum U x = D.ex_mem_degree_sum U y) ∧
  (∀ U', D.compatible_tau_lie U' y → D.shifted_set U y ⊆ D.shifted_set U' y → D.ex_mem_degree_sum U y ≤ D.ex_mem_degree_sum U' y ∧ (D.ex_mem_degree_sum U' y ≤ D.ex_mem_degree_sum U y → D.shifted_set U y = D.shifted_set U' y)) ∧
  ∀ (O : Set (vec_2 D.n ℝ)) (𝒳 : Set (Set (vec_2 D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.compatible_tau_lie U' y' ∧ S = D.shifted_set U' y') → O ∩ D.shifted_set U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.shifted_set U y ⊆ S
def field_descent_valuation : Prop := ∀ (D : flatness_data) U y, (D.compatible_tau_lie U y → ∃ U₀ ≤ U, D.stewart_theorem_identity U₀ y ∧ D.shifted_set U₀ y = D.shifted_set U y) ∧
  (D.stewart_theorem_identity U y → (∀ x ∈ D.shifted_set U y, D.stewart_theorem_identity U x) ∧ D.shift_deriv U = U ∧
    ∀ U' y', D.compatible_tau_lie U' y' → D.shifted_set U y ⊆ D.shifted_set U' y' → U ≤ U')
def axiom_dimension_formula : Prop := ∀ (D : flatness_data) U y, (D.good_sequence_properties U y → (∀ x, x ∈ D.shifted_set U y → D.good_sequence_properties U x) ∧ D.sd y ≤ D.ex_mem_degree_sum U y ∧
    ∀ x, D.compatible_tau_lie U x → D.ex_mem_degree_sum U x = D.ex_mem_degree_sum U y → x ∈ D.shifted_set U y) ∧
  (D.compatible_tau_lie U y → D.good_sequence_properties (U ⊔ D.minimal_sub_object y) y ∧
    D.ex_mem_degree_sum (U ⊔ D.minimal_sub_object y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.minimal_sub_object y) y) = D.sd y + D.ex_mem_degree_sum U y)
def axiom_equivariance : Prop := ∀ (D D' : flatness_data) α U y, D.structure_sigma_decomposition_and_lattice D' α → D.compatible_tau_lie U y → D'.compatible_tau_lie (U.map α.mulVecLin) (rational_to_real_matrix α *ᵥ y) ∧
  (rational_to_real_matrix α).mulVec '' D.shifted_set U y = D'.shifted_set (U.map α.mulVecLin) (rational_to_real_matrix α *ᵥ y) ∧
  D'.ex_mem_degree_sum (U.map α.mulVecLin) (rational_to_real_matrix α *ᵥ y) = D.ex_mem_degree_sum U y ∧ D'.minimal_sub_object (rational_to_real_matrix α *ᵥ y) = (D.minimal_sub_object y).map α.mulVecLin ∧
  (D.stewart_theorem_identity U y → D'.stewart_theorem_identity (U.map α.mulVecLin) (rational_to_real_matrix α *ᵥ y))
def special_element_in_closure : Prop := ∀ D : flatness_data, {y | D.trivial_ad_span_condition y}.Countable ∧ (∀ y ∈ D.X, D.trivial_ad_span_condition y ↔ D.sd y = 0) ∧
  ∀ U y, D.good_sequence_properties U y → y ∈ closure {x ∈ D.shifted_set U y | D.trivial_ad_span_condition x}
def axiom_finite_centers_finite : Prop := ∀ (D : flatness_data) P (c : ℝ) N, 0 < c → {U | D.is_dense_orbit_condition U N ∧ ∃ y, D.GoodValuationFamily P c y ∧ D.compatible_tau_lie U y}.Finite
def axiom_finite_level_set : Prop := ∀ (D : flatness_data) P (c : ℝ) U y, 0 < c → D.compatible_tau_lie U y → (D.orbit_intersect_set (D.shifted_set U y) {x | D.GoodValuationFamily P c x}).Finite
def axiom_compact_finiteness : Prop := ∀ (D : flatness_data) U y, D.compatible_tau_lie U y → (∀ K ⊆ D.X, IsCompact K → (D.orbit_intersect_set (D.shifted_set U y) K).Finite) ∧
  ∀ M U' y', D.compatible_tau_lie U' y' → D.shifted_set U' y' ⊆ orbit_action (D.tag_of M) (D.shifted_set U y) → ∃ γ ∈ D.tag_of M, D.shifted_set U' y' ⊆ H_det_one γ '' D.shifted_set U y
def local_orbit_stability : Prop := ∀ (D : flatness_data) U y (O : Set (vec_2 D.n ℝ)), D.compatible_tau_lie U y → IsOpen O → (O ∩ D.shifted_set U y).Nonempty →
  ∃ x ∈ O, D.field_data (D.shifted_set U y) x
def valuation_etale_compatibility : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y y' u, C.is_Galois_equivariant_pair σ y y' u → ∀ γ ∈ D.tag_of 3, ∀ y'' u'',
  C.is_Galois_equivariant_pair σ (H_det_one γ y) y'' u'' → ∃ β ∈ D.tag_of 3, y'' = H_det_one β y' ∧ ∀ N, 0 < N → analytic_group_data N (u'' N * γ.1) (β.1 * u N)
def zero_sum_existence : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y y' u M, C.is_Galois_equivariant_pair σ y y' u → 0 < M → 3 ∣ M →
  matrix_quadratic_form_bounds.F.relation_structure D.X (matrix_quadratic_form_bounds.F.G_composition (C.θ M)) (C.transfer_relation_at_N σ u M)
def main_rank_bound : Prop := ∀ (D : flatness_data) U y, ∀ β ∈ D.tag_of 3, D.stewart_theorem_identity U y → H_det_one β '' D.shifted_set U y = D.shifted_set U y →
  U.map (int_vec_to_rat β).mulVecLin = U ∧ ∀ z ∈ D.center_submodule U, int_vec_to_rat β *ᵥ z = z
def ring_hom_commutes : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y y' u U U', C.is_Galois_equivariant_pair σ y y' u → permutation_agreement_data u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ u_sub, permutation_agreement_data u U u_sub → permutation_agreement_data u U (U' ⊓ u_sub)) ∧
  permutation_agreement_data u (D.shift_deriv U) (D.shift_deriv U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → permutation_agreement_data u (D.center_submodule U) (D.center_submodule U'))
def small_height_null_vector : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ x' x u U y B, C.is_Galois_equivariant_pair σ x' x u → D.compatible_tau_lie U y → x' ∈ B → B ⊆ D.X → D.prime_set B →
  (∀ b ∈ B, ∃ z ∈ orbit_action (D.tag_of 3) (D.shifted_set U y), C.transfer_relation_at_N σ u 3 b z) →
    ∃ γ ∈ D.tag_of 3, x ∈ H_det_one γ '' D.shifted_set U y ∧ C.transfer_set_map σ u B (H_det_one γ '' D.shifted_set U y)
def pigeonhole_height_bound_height_comparison_framework : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ x' x u U U' B, C.is_Galois_equivariant_pair σ x' x u → D.stewart_theorem_identity U x → D.field_data (D.shifted_set U x) x →
  x' ∈ B → C.transfer_set_map σ u B (D.shifted_set U x) → D.stewart_theorem_identity U' x' → D.subadditive_monotone_function_weight_system_pairing_2 B U' → permutation_agreement_data u U' U
def rank_preserving_extension : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y y' u U, C.is_Galois_equivariant_pair σ y y' u → D.stewart_theorem_identity U y → ∃ U', D.stewart_theorem_identity U' y' ∧
  permutation_agreement_data u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.ex_mem_degree_sum U' y' = D.ex_mem_degree_sum U y ∧ C.transfer_set_map σ u (D.shifted_set U y) (D.shifted_set U' y')
def block_diagonal_combination : Prop := ∀ (D D' : flatness_data), ∃ (E : flatness_data) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility), ∃ P : E.galois_descent_data_approximation_admissibility,
    ∀ σ x y u x' y' u', C.is_Galois_equivariant_pair σ x y u → C'.is_Galois_equivariant_pair σ x' y' u' → P.is_Galois_equivariant_pair σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def tensor_extension_with_matrix_compatibility : Prop := ∀ (D D' : flatness_data) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) σ α y y' y'' u u'', D.structure_sigma_decomposition_and_lattice D' α → C.is_Galois_equivariant_pair σ y y' u →
  C'.is_Galois_equivariant_pair σ (rational_to_real_matrix α *ᵥ y) y'' u'' → ∃ β, D.structure_sigma_decomposition_and_lattice D' β ∧ shift_invariant_data u u'' α β ∧ y'' = rational_to_real_matrix β *ᵥ y'
def algebraic_integer_fixed_vector : Prop := ∀ (D : flatness_data) y, D.trivial_ad_span_condition y → ∃ α, D.structure_sigma_decomposition_and_lattice D α ∧ rational_to_real_matrix α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.center_submodule (D.minimal_sub_object y)) ∧ ∃ P : Polynomial ℂ, D.complex_adjoint_map y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def analytic_sym_deriv_in_lie : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ α β y y' u, D.structure_sigma_decomposition_and_lattice D α → D.structure_sigma_decomposition_and_lattice D β → rational_to_real_matrix α *ᵥ y = y → rational_to_real_matrix β *ᵥ y' = y' →
  C.is_Galois_equivariant_pair σ y y' u → shift_invariant_data u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.prime_subgroup y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.prime_subgroup y').charpoly
def product_ideal_membership_ideal_membership_bounds : Prop := ∀ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) σ y y' u, C.is_Galois_equivariant_pair σ y y' u → D.trivial_ad_span_condition y → D.trivial_ad_span_condition y' ∧ permutation_agreement_data u (D.minimal_sub_object y) (D.minimal_sub_object y')
def universal_representation_property : Prop := ∀ g, ∃ (D : flatness_data) (C : D.galois_descent_data_approximation_admissibility) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.real_matrix g ℚ) (π : matrix_quadratic_form_bounds.valuation_ring_structure g → vec_2 D.n ℝ),
  (∀ A, matrix_quadratic_form_bounds.subring_second_projection_condition A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = mv_poly_zero_coeff b) ↔ ∃ B, ρ a = matrix_quadratic_form_bounds.int_to_rat_matrix B) ∧
  (∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v → matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 →
    ∃ u, C.is_Galois_equivariant_pair σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, matrix_quadratic_form_bounds.int_to_rat_matrix A = ρ (mv_poly_zero_coeff a) → matrix_quadratic_form_bounds.int_to_rat_matrix B = ρ (mv_poly_zero_coeff (u N *ᵥ a)) →
      matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)
def spec_condition_b : Prop := def_inductive_property_over_bases fun D M _ _ θ => M = 3 → (∀ S, D.is_toric_image_set S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = orbit_action (D.tag_of 3) (D.shifted_set U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.is_toric_image_set S ∧ p ∈ S} (D.neighborhood_set_construction p) ∧ matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.G_composition θ) (D.neighborhood_set_construction p) = D.sd p ∧
    ∀ N, D.def_is_adelic_cover (D.neighborhood_set_construction p) N ↔ ∃ U, D.good_sequence_properties U p ∧ D.ex_mem_degree_sum U p = D.sd p ∧ D.is_dense_orbit_condition U N
def analytic_diophantine_approximation : Prop := ∀ (D : flatness_data) U U' N v (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ), D.germ_structure_main_theorem y → matrix_quadratic_form_bounds.structure_differentiable_at_zero (zero_adjoined_range w) → is_algebraically_dependent 1 (zero_adjoined_range w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.projection_structure_step_filtration_projection U N v → D.good_sequence_properties U (y 0) → D.compatible_tau_lie U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.shifted_set U' (y 0) ∧ D.good_matrix_predicate (w t) (y t)) →
    is_algebraically_dependent (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def iterated_tower_bounds : Prop := def_inductive_property_over_bases fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.G_composition θ) V → D.germ_structure_main_theorem y → matrix_quadratic_form_bounds.structure_differentiable_at_zero (zero_adjoined_range w) → is_algebraically_dependent 1 (zero_adjoined_range w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.projection_structure_step_filtration_projection U N v → D.good_sequence_properties U (y 0) → D.ex_mem_degree_sum U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)) → matrix_quadratic_form_bounds.F.level_relation D.X θ D.neighborhood_set_construction V (y 0)
end F

end almost_complex_lattice_automorphic
