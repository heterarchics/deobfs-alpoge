import Proofs.adelic_cover_integral_basis
import Proofs.diophantine_lie_approximation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic
open Matrix Complex MvPolynomial
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds chain_threshold_structure is_algebraically_dependent matrix_eq_entrywise ex)
open data_bundle_almost_complex_lattice_automorphic

def int_vec_to_rat {n : ℕ} (γ : gl_int n) : sq_matrix n ℚ := γ.1.map (Int.cast : ℤ → ℚ)
def cons_bit {n : ℕ} (U : nat_le_mul_class n) : Submodule ℂ (vec_2 n ℂ) := Submodule.span ℂ ((fun x => unit_conjugate (int_to_rat_coe x)) '' (U : Set (vec_2 n ℚ)))
def map_to_real_x {n n' : ℕ} (α : Matrix (Fin n') (Fin n) ℚ) : Matrix (Fin n') (Fin n) ℝ := α.map (Rat.cast : ℚ → ℝ)
namespace data_bundle_almost_complex_lattice_automorphic
variable (D : data_bundle_almost_complex_lattice_automorphic)
def exists_commute (U : nat_le_mul_class D.n) : nat_le_mul_class D.n := ⨅ x ∈ U, LinearMap.ker (ad D.L ℚ x).mulVecLin
def shift_deriv (U : nat_le_mul_class D.n) : nat_le_mul_class D.n := Submodule.span ℚ {z | ∃ x ∈ U, ∃ x' ∈ U, z = ad D.L ℚ x *ᵥ x'}
def slice (U : nat_le_mul_class D.n) (y : vec_2 D.n ℝ) : Submodule ℂ (vec_2 D.n ℂ) := cons_bit U ⊓ LinearMap.range (D.pm y).mulVecLin
def projection_structure_step_filtration_projection (U : nat_le_mul_class D.n) (N : ℕ) (v : sq_matrix D.n ℤ) : Prop := 0 < N ∧ ∀ a, cast_vec_int_to_rat (v *ᵥ a) ∈ U ∧
  ∀ x ∈ U, ((N : ℚ) • cast_vec_int_to_rat a - cast_vec_int_to_rat (v *ᵥ a)) ⬝ᵥ transpose_relation D.L ℚ *ᵥ x = 0
def matrix_entrywise_bounded_analytic (y : vec_2 D.n ℝ) : Prop := y ∈ D.X ∧ D.shift_deriv (D.minimal_sub_object y) = ⊥
def orbit_intersect_set (S K : Set (vec_2 D.n ℝ)) : Set (Set (vec_2 D.n ℝ)) :=
  {Y | (∃ γ, preserves_structure D.L D.y₀ γ ∧ Y = multiplicative_action_instance γ '' S) ∧ (Y ∩ K).Nonempty}
def field_data (S : Set (vec_2 D.n ℝ)) (x : vec_2 D.n ℝ) : Prop := x ∈ S ∧ ∀ γ ∈ D.tag_of 3, multiplicative_action_instance γ x ∈ S → multiplicative_action_instance γ '' S = S
def irreducible_set_property (B : Set (vec_2 D.n ℝ)) : Prop :=
  ∀ f f', D.smooth_decay_condition f → D.smooth_decay_condition f' → (∀ y ∈ B, f y * f' y = 0) → (∀ y ∈ B, f y = 0) ∨ ∀ y ∈ B, f' y = 0
def subadditive_monotone_function_weight_system_pairing_3 (B : Set (vec_2 D.n ℝ)) (U : nat_le_mul_class D.n) : Prop := ∀ x ∈ U, ∃ (m : ℕ) (c : Fin m → ℚ) (γ : Fin m → gl_int D.n),
  (∀ i, γ i ∈ D.tag_of 3 ∧ ∀ y ∈ B, multiplicative_action_instance (γ i) y ∈ B) ∧ ad D.L ℚ x = ∑ i, c i • (int_vec_to_rat (γ i) - 1)
variable {D} (C : D.galois_descent_data_approximation_admissibility)
def galois_descent_data_approximation_admissibility.transfer_relation_at_N (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (N : ℕ) (x x' : vec_2 D.n ℝ) : Prop := ∃ v, C.is_Galois_equivariant_pair σ x x' v ∧ congruent_mod_n N (v N) (u N)
def galois_descent_data_approximation_admissibility.transfer_set_map (σ : ℂ ≃+* ℂ) (u : ℕ → sq_matrix D.n ℤ) (B S : Set (vec_2 D.n ℝ)) : Prop :=
  ∀ N, 0 < N → ∀ x ∈ B, ∃ x' ∈ S, C.transfer_relation_at_N σ u N x x'
end data_bundle_almost_complex_lattice_automorphic
namespace F
def theta_abelian_variety_heights : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (M : ℕ), (∀ γ, γ ∈ D.tag_of M ↔ preserves_structure D.L D.y₀ γ ∧ congruent_mod_n M γ.1 1) ∧
  ∀ γ, preserves_structure D.L D.y₀ γ → D.matroid_isomorphism D (int_vec_to_rat γ)
def gram_matrix_determinant : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.compatible_tau_lie U y → (∃ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) ∧ (∀ N, D.valuation_divisibility_property_bounded_integer_matrix_constructions U N ↔ ∃ v, D.projection_structure_step_filtration_projection U N v) ∧
  (∃ a ∈ real_span_lie U, y - a ∈ real_span_lie (D.exists_commute U)) ∧ D.compatible_tau_lie (D.exists_commute U) y ∧ D.good_sequence_properties (D.minimal_sub_object y) y ∧
  (∀ x ∈ D.X, x ∈ D.shifted_set U y ↔ D.co y x ∈ D.slice U y) ∧ Module.finrank ℂ (D.slice U y) = D.product_height U y ∧ D.irreducible_set_property (D.shifted_set U y) ∧
  ∀ N v, D.projection_structure_step_filtration_projection U N v → ∀ x ∈ D.X, D.good_matrix_predicate (v.map (Int.cast : ℤ → ℂ)) x ↔ D.compatible_tau_lie U x
def galois_gl_finite_fiber : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.compatible_tau_lie U y → (∀ x ∈ D.shifted_set U y, D.compatible_tau_lie U x ∧ D.product_height U x = D.product_height U y) ∧
  (∀ U', D.compatible_tau_lie U' y → D.shifted_set U y ⊆ D.shifted_set U' y → D.product_height U y ≤ D.product_height U' y ∧ (D.product_height U' y ≤ D.product_height U y → D.shifted_set U y = D.shifted_set U' y)) ∧
  ∀ (O : Set (vec_2 D.n ℝ)) (𝒳 : Set (Set (vec_2 D.n ℝ))), IsOpen O → y ∈ O → 𝒳.Finite →
    (∀ S ∈ 𝒳, ∃ U' y', D.compatible_tau_lie U' y' ∧ S = D.shifted_set U' y') → O ∩ D.shifted_set U y ⊆ ⋃₀ 𝒳 → ∃ S ∈ 𝒳, D.shifted_set U y ⊆ S
def field_descent_valuation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, (D.compatible_tau_lie U y → ∃ U₀ ≤ U, D.stewart_theorem_identity U₀ y ∧ D.shifted_set U₀ y = D.shifted_set U y) ∧
  (D.stewart_theorem_identity U y → (∀ x ∈ D.shifted_set U y, D.stewart_theorem_identity U x) ∧ D.shift_deriv U = U ∧
    ∀ U' y', D.compatible_tau_lie U' y' → D.shifted_set U y ⊆ D.shifted_set U' y' → U ≤ U')
def axiom_dimension_formula : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, (D.good_sequence_properties U y → (∀ x, x ∈ D.shifted_set U y → D.good_sequence_properties U x) ∧ D.sd y ≤ D.product_height U y ∧
    ∀ x, D.compatible_tau_lie U x → D.product_height U x = D.product_height U y → x ∈ D.shifted_set U y) ∧
  (D.compatible_tau_lie U y → D.good_sequence_properties (U ⊔ D.minimal_sub_object y) y ∧
    D.product_height (U ⊔ D.minimal_sub_object y) y + Module.finrank ℂ ↥(D.slice U y ⊓ D.slice (D.minimal_sub_object y) y) = D.sd y + D.product_height U y)
def axiom_equivariance : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) α U y, D.matroid_isomorphism D' α → D.compatible_tau_lie U y → D'.compatible_tau_lie (U.map α.mulVecLin) (map_to_real_x α *ᵥ y) ∧
  (map_to_real_x α).mulVec '' D.shifted_set U y = D'.shifted_set (U.map α.mulVecLin) (map_to_real_x α *ᵥ y) ∧
  D'.product_height (U.map α.mulVecLin) (map_to_real_x α *ᵥ y) = D.product_height U y ∧ D'.minimal_sub_object (map_to_real_x α *ᵥ y) = (D.minimal_sub_object y).map α.mulVecLin ∧
  (D.stewart_theorem_identity U y → D'.stewart_theorem_identity (U.map α.mulVecLin) (map_to_real_x α *ᵥ y))
def special_element_in_closure : Prop := ∀ D : data_bundle_almost_complex_lattice_automorphic, {y | D.matrix_entrywise_bounded_analytic y}.Countable ∧ (∀ y ∈ D.X, D.matrix_entrywise_bounded_analytic y ↔ D.sd y = 0) ∧
  ∀ U y, D.good_sequence_properties U y → y ∈ closure {x ∈ D.shifted_set U y | D.matrix_entrywise_bounded_analytic x}
def axiom_finite_centers_finite : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P (c : ℝ) N, 0 < c → {U | D.valuation_divisibility_property_bounded_integer_matrix_constructions U N ∧ ∃ y, D.approximable_by_witness P c y ∧ D.compatible_tau_lie U y}.Finite
def axiom_finite_level_set : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) P (c : ℝ) U y, 0 < c → D.compatible_tau_lie U y → (D.orbit_intersect_set (D.shifted_set U y) {x | D.approximable_by_witness P c x}).Finite
def axiom_compact_finiteness : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, D.compatible_tau_lie U y → (∀ K ⊆ D.X, IsCompact K → (D.orbit_intersect_set (D.shifted_set U y) K).Finite) ∧
  ∀ M U' y', D.compatible_tau_lie U' y' → D.shifted_set U' y' ⊆ jet_universe_contains_special_set (D.tag_of M) (D.shifted_set U y) → ∃ γ ∈ D.tag_of M, D.shifted_set U' y' ⊆ multiplicative_action_instance γ '' D.shifted_set U y
def local_orbit_stability : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y (O : Set (vec_2 D.n ℝ)), D.compatible_tau_lie U y → IsOpen O → (O ∩ D.shifted_set U y).Nonempty →
  ∃ x ∈ O, D.field_data (D.shifted_set U y) x
def eigenvalue_bound_set : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u, C.is_Galois_equivariant_pair σ y y' u → ∀ γ ∈ D.tag_of 3, ∀ y'' u'',
  C.is_Galois_equivariant_pair σ (multiplicative_action_instance γ y) y'' u'' → ∃ β ∈ D.tag_of 3, y'' = multiplicative_action_instance β y' ∧ ∀ N, 0 < N → congruent_mod_n N (u'' N * γ.1) (β.1 * u N)
def zero_sum_existence : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u M, C.is_Galois_equivariant_pair σ y y' u → 0 < M → 3 ∣ M →
  matrix_quadratic_form_bounds.F.relation_structure D.X (matrix_quadratic_form_bounds.F.theta_specialization (C.θ M)) (C.transfer_relation_at_N σ u M)
def main_rank_bound : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U y, ∀ β ∈ D.tag_of 3, D.stewart_theorem_identity U y → multiplicative_action_instance β '' D.shifted_set U y = D.shifted_set U y →
  U.map (int_vec_to_rat β).mulVecLin = U ∧ ∀ z ∈ D.exists_commute U, int_vec_to_rat β *ᵥ z = z
def ring_hom_commutes : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u U U', C.is_Galois_equivariant_pair σ y y' u → perm_agreeing_below u U U' →
  Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧ (∀ u_sub, perm_agreeing_below u U u_sub → perm_agreeing_below u U (U' ⊓ u_sub)) ∧
  perm_agreeing_below u (D.shift_deriv U) (D.shift_deriv U') ∧ (Module.finrank ℚ U' ≤ Module.finrank ℚ U → perm_agreeing_below u (D.exists_commute U) (D.exists_commute U'))
def m_def_11 : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ x' x u U y B, C.is_Galois_equivariant_pair σ x' x u → D.compatible_tau_lie U y → x' ∈ B → B ⊆ D.X → D.irreducible_set_property B →
  (∀ b ∈ B, ∃ z ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y), C.transfer_relation_at_N σ u 3 b z) →
    ∃ γ ∈ D.tag_of 3, x ∈ multiplicative_action_instance γ '' D.shifted_set U y ∧ C.transfer_set_map σ u B (multiplicative_action_instance γ '' D.shifted_set U y)
def functor_preserves_fn : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ x' x u U U' B, C.is_Galois_equivariant_pair σ x' x u → D.stewart_theorem_identity U x → D.field_data (D.shifted_set U x) x →
  x' ∈ B → C.transfer_set_map σ u B (D.shifted_set U x) → D.stewart_theorem_identity U' x' → D.subadditive_monotone_function_weight_system_pairing_3 B U' → perm_agreeing_below u U' U
def pair_zmod_function_space : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u U, C.is_Galois_equivariant_pair σ y y' u → D.stewart_theorem_identity U y → ∃ U', D.stewart_theorem_identity U' y' ∧
  perm_agreeing_below u U U' ∧ Module.finrank ℚ U' = Module.finrank ℚ U ∧ D.product_height U' y' = D.product_height U y ∧ C.transfer_set_map σ u (D.shifted_set U y) (D.shifted_set U' y')
def block_diagonal_combination : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic), ∃ (E : data_bundle_almost_complex_lattice_automorphic) (e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n),
  (∀ (R : Type) [CommRing R] x x', ad E.L R (Sum.elim x x' ∘ e.symm) =
    reindex e e (fromBlocks (ad D.L R x) 0 0 (ad D'.L R x'))) ∧
  (∀ x x', Sum.elim x x' ∘ e.symm ∈ E.X ↔ x ∈ D.X ∧ x' ∈ D'.X) ∧ ∀ (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility), ∃ P : E.galois_descent_data_approximation_admissibility,
    ∀ σ x y u x' y' u', C.is_Galois_equivariant_pair σ x y u → C'.is_Galois_equivariant_pair σ x' y' u' → P.is_Galois_equivariant_pair σ (Sum.elim x x' ∘ e.symm)
      (Sum.elim y y' ∘ e.symm) fun N => reindex e e (fromBlocks (u N) 0 0 (u' N))
def tensor_extension_with_matrix_compatibility : Prop := ∀ (D D' : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (C' : D'.galois_descent_data_approximation_admissibility) σ α y y' y'' u u'', D.matroid_isomorphism D' α → C.is_Galois_equivariant_pair σ y y' u →
  C'.is_Galois_equivariant_pair σ (map_to_real_x α *ᵥ y) y'' u'' → ∃ β, D.matroid_isomorphism D' β ∧ canonical_submodule_pair u u'' α β ∧ y'' = map_to_real_x β *ᵥ y'
def algebraic_integer_fixed_vector : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) y, D.matrix_entrywise_bounded_analytic y → ∃ α, D.matroid_isomorphism D α ∧ map_to_real_x α *ᵥ y = y ∧
  (∀ x, α *ᵥ x = x ↔ x ∈ D.exists_commute (D.minimal_sub_object y)) ∧ ∃ P : Polynomial ℂ, D.embed_right_real y = Polynomial.aeval (α.map (Rat.cast : ℚ → ℂ)) P
def auxiliary_condition_b : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ α β y y' u, D.matroid_isomorphism D α → D.matroid_isomorphism D β → map_to_real_x α *ᵥ y = y → map_to_real_x β *ᵥ y' = y' →
  C.is_Galois_equivariant_pair σ y y' u → canonical_submodule_pair u u α β →
    (α.map (Rat.cast : ℚ → ℂ) * D.filter_add_step y).charpoly.map (σ : ℂ →+* ℂ) = (β.map (Rat.cast : ℚ → ℂ) * D.filter_add_step y').charpoly
def product_ideal_membership_ideal_membership_bounds : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) σ y y' u, C.is_Galois_equivariant_pair σ y y' u → D.matrix_entrywise_bounded_analytic y → D.matrix_entrywise_bounded_analytic y' ∧ perm_agreeing_below u (D.minimal_sub_object y) (D.minimal_sub_object y')
def congruence_entry_bound : Prop := ∀ g, ∃ (D : data_bundle_almost_complex_lattice_automorphic) (C : D.galois_descent_data_approximation_admissibility) (ρ : vec_2 D.n ℚ →ₗ[ℚ] matrix_quadratic_form_bounds.matrix_over g ℚ) (π : matrix_quadratic_form_bounds.triplet_structure g → vec_2 D.n ℝ),
  (∀ A, matrix_quadratic_form_bounds.anti_commutes_with_J A ↔ A ∈ LinearMap.range ρ) ∧ (∀ a, (∃ b, a = cast_vec_int_to_rat b) ↔ ∃ B, ρ a = matrix_quadratic_form_bounds.omega_is_good B) ∧
  (∀ τ ∈ matrix_quadratic_form_bounds.symm_implies g, Real D ⊤ ρ (π τ) τ) ∧ ∀ σ τ τ' v, matrix_quadratic_form_bounds.is_Galois_equivariant_pair σ τ τ' v → matrix_quadratic_form_bounds.approx_mod_integer 3 (v 3) 1 →
    ∃ u, C.is_Galois_equivariant_pair σ (π τ) (π τ') u ∧ ∀ N, 0 < N → ∀ a A B, matrix_quadratic_form_bounds.omega_is_good A = ρ (cast_vec_int_to_rat a) → matrix_quadratic_form_bounds.omega_is_good B = ρ (cast_vec_int_to_rat (u N *ᵥ a)) →
      matrix_quadratic_form_bounds.approx_mod_integer N (v N * A) (B * v N)
def spec_condition_b : Prop := def_inductive_property_over_bases fun D M _ _ θ => M = 3 → (∀ S, D.is_toric_image_set S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y)) ∧
  ∀ p ∈ D.X, IsLeast {S | D.is_toric_image_set S ∧ p ∈ S} (D.neighborhood_set_construction p) ∧ matrix_quadratic_form_bounds.F.dim D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) (D.neighborhood_set_construction p) = D.sd p ∧
    ∀ N, D.def_is_adelic_cover (D.neighborhood_set_construction p) N ↔ ∃ U, D.good_sequence_properties U p ∧ D.product_height U p = D.sd p ∧ D.valuation_divisibility_property_bounded_integer_matrix_constructions U N
def analytic_diophantine_approximation : Prop := ∀ (D : data_bundle_almost_complex_lattice_automorphic) U U' N v (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ), D.is_good_embedding_p_adic_galois_framework y → matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise w) → is_algebraically_dependent 1 (matrix_eq_entrywise w) →
  w 0 = v.map (Int.cast : ℤ → ℂ) → D.projection_structure_step_filtration_projection U N v → D.good_sequence_properties U (y 0) → D.compatible_tau_lie U' (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ D.shifted_set U' (y 0) ∧ D.good_matrix_predicate (w t) (y t)) →
    is_algebraically_dependent (1 + Module.finrank ℂ ↥(D.slice U' (y 0) ⊓ D.slice U (y 0))) fun t => D.co D.y₀ (y t)
def iterated_tower_bounds : Prop := def_inductive_property_over_bases fun D M _ _ θ => M = 3 → ∀ V U N v (y : ℂ → vec_2 D.n ℝ) (w : ℂ → sq_matrix D.n ℂ),
  matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (matrix_quadratic_form_bounds.F.theta_specialization θ) V → D.is_good_embedding_p_adic_galois_framework y → matrix_quadratic_form_bounds.smooth_decay_condition (matrix_eq_entrywise w) → is_algebraically_dependent 1 (matrix_eq_entrywise w) → w 0 = v.map (Int.cast : ℤ → ℂ) →
  D.projection_structure_step_filtration_projection U N v → D.good_sequence_properties U (y 0) → D.product_height U (y 0) = D.sd (y 0) →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.good_matrix_predicate (w t) (y t)) → matrix_quadratic_form_bounds.F.level_relation D.X θ D.neighborhood_set_construction V (y 0)
end F

end almost_complex_lattice_automorphic
