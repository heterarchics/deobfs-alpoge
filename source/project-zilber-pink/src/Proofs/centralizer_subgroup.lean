import Proofs.quadratic_form_bounded_approx
import Proofs.connectedness_defect
import Proofs.subgroup_span_decomposition
import Proofs.iterated_power_tower
set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.B.separating_model_data
open almost_complex_lattice_automorphic Set approximation_growth_bounds

@[reducible] def admissible_from_relation (n : ℕ) : MulAction (gl_int n) (vec_2 n ℝ) where
  smul := multiplicative_action_instance
  one_smul := good_tuple_structure_polynomial_representation_and_determinant_solvers.gl_rep_one
  mul_smul := good_tuple_structure_polynomial_representation_and_determinant_solvers.action_composition_group_action_height_bounds_2
attribute [local instance] admissible_from_relation
variable {D : data_bundle_almost_complex_lattice_automorphic} {Γ N : Subgroup (gl_int D.n)} {i R : ℕ}
theorem arithmetic_condition_from_level_orbit_closure_and_subspace_codimension (h : witt_eval2_map_commute D.L D.y₀ Γ i) : galois_scheme_definitions D.L D.y₀ Γ := ⟨h.1, h.2.elim fun T k => ⟨T, T.finite_toSet, k.2⟩⟩
variable (lv : F.theta_abelian_variety_heights) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) (subgroup_finiteness_property_base : efficient_domain_existence)
include lv theta_specialization
theorem definable_x (h : witt_eval2_map_commute D.L D.y₀ Γ i) : ring_like_structure_on_relation D.L D.y₀ Γ = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_form D Γ) :=
  funext fun W => propext (theta_specialization D Γ (fun γ g => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (h.1 γ g)) W)
theorem action_preserves_membership (h : witt_eval2_map_commute D.L D.y₀ Γ i) {V} (c : ring_like_structure_on_relation D.L D.y₀ Γ V) : jet_universe_contains_special_set Γ V ⊆ V := by
  rw [definable_x lv theta_specialization h] at c
  obtain ⟨T, t, rfl⟩ := c
  rintro _ ⟨γ, g, y, ⟨a, b⟩, rfl⟩
  exact ⟨(h.1 γ g).2.subset ⟨y, a, rfl⟩, fun f m => (t m).elim fun k z => (z.2.1 γ g y a).trans (mul_eq_zero_of_right _ (b f m))⟩
include subgroup_finiteness_property_base
theorem matrix_entry_bound_conjTranspose (h : witt_eval2_map_commute D.L D.y₀ Γ i) : partition_data (ring_like_structure_on_relation D.L D.y₀ Γ) (involutive_structure D.L D.y₀ Γ) := by
  have derivation_vanishes_on_k0 : ∀ {δ V}, involutive_structure D.L D.y₀ Γ δ V → ring_like_structure_on_relation D.L D.y₀ Γ V := fun ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ => And.right, e⟩
  refine ⟨derivation_vanishes_on_k0, ?_, fun l ⟨T, t, e⟩ => ⟨T, fun f m => (t f m).imp fun _ z => ⟨z.1.trans l, z.2⟩, e⟩⟩
  rintro _ ⟨T, t, rfl⟩
  obtain ⟨_, ⟨δ, rfl⟩, m⟩ := (subgroup_finiteness_property_base D Γ (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h)).1.wf (range fun δ : ℕ => {J ∈ affine_set D.L D.y₀ | ∀ f ∈ {f ∈ T | ∃ k ≤ δ, modular_form_structure D.L D.y₀ Γ k f},
    ∀ B, matrix_factorization_of_submodule D.L D.y₀ J B → f B = 0}) (range_nonempty _) (by
      rintro _ ⟨δ, rfl⟩
      rw [← definable_x lv theta_specialization h]
      exact derivation_vanishes_on_k0 (δ := δ) ⟨_, fun _ => And.right, rfl⟩)
  refine ⟨δ, _, fun _ => And.right, Subset.antisymm (fun J a => ⟨a.1, fun f b => a.2 f b.1⟩) fun J a => ⟨a.1, fun f b => ?_⟩⟩
  obtain ⟨k, z⟩ := t f b
  exact (m ⟨max δ k, rfl⟩ (fun J a => ⟨a.1, fun f b => a.2 f ⟨b.1, b.2.imp fun _ z => ⟨z.1.trans (le_max_left _ _), z.2⟩⟩⟩) a).2 f
    ⟨b, k, le_max_right _ _, z⟩
theorem finite_tiling_existence (fiber_norm_scaling : normal_subgroup_invariance) (h : witt_eval2_map_commute D.L D.y₀ N i) (h' : witt_eval2_map_commute D.L D.y₀ Γ R) (l : N ≤ Γ) (n : ∀ γ ∈ D.tag_of 1, ∀ β ∈ N, γ * β * γ⁻¹ ∈ N) :
    ∃ T : Finset (gl_int D.n), T.card ≤ i ∧ equivariance_data Γ T (i ^ 2) (ring_like_structure_on_relation D.L D.y₀ N) (ring_like_structure_on_relation D.L D.y₀ Γ) (schneider_transcendence_height D.L D.y₀ N) (schneider_transcendence_height D.L D.y₀ Γ)
      (involutive_structure D.L D.y₀ N) (involutive_structure D.L D.y₀ Γ) := by
  classical
  obtain ⟨T, t1, t2⟩ := h.2
  have le : Γ ≤ D.tag_of 1 := fun γ g => good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv (h'.1 γ g)
  obtain ⟨⟨a, b, c, -⟩, s⟩ := subgroup_finiteness_property_base D N (arithmetic_condition_from_level_orbit_closure_and_subspace_codimension h)
  rw [← definable_x lv theta_specialization h] at a b c
  refine ⟨T.filter (· ∈ Γ), (Finset.card_filter_le _ _).trans t1, matrix_entry_bound_conjTranspose lv theta_specialization subgroup_finiteness_property_base h, matrix_entry_bound_conjTranspose lv theta_specialization subgroup_finiteness_property_base h', a, b, c, fun t m => (Finset.mem_filter.1 m).2,
    fun γ g => ?_, fun ⟨S, z, e⟩ => ⟨S, fun f m => (z f m).imp fun _ z => ⟨z.1, z.2.holo, z.2.wt, fun γ g => z.2.inv γ (l g), z.2.bdd⟩, e⟩,
    fun {δ 𝒱} ⟨V, v⟩ k => ?_, fun k => fiber_norm_scaling D N Γ i _ _ h l le (fun γ g => n γ (le g)) k, action_preserves_membership lv theta_specialization h', good_tuple_structure_polynomial_representation_and_determinant_solvers.dense_set_propagation l, fun z => ⟨(s.2.1 _ z).1, ?_⟩⟩
  · obtain ⟨t, m, u⟩ := t2 γ (h'.1 γ g)
    exact ⟨t, Finset.mem_filter.2 ⟨m, by simpa using mul_mem g (inv_mem (l u))⟩, fun Y y => sub_smul_eq_map_diag (action_preserves_membership lv theta_specialization h y) u⟩
  · choose! S s1 s2 using k
    refine ⟨⋃ V ∈ 𝒱, S V, fun f m => ?_, Set.ext fun J => ⟨fun a => ⟨((s2 V v).subset (a V v)).1, fun f m => ?_⟩,
      fun a W w => (s2 W w).superset ⟨a.1, fun f m => a.2 f (mem_biUnion w m)⟩⟩⟩ <;> obtain ⟨W, w, m⟩ := mem_iUnion₂.1 m
    exacts [s1 W w f m, ((s2 W w).subset (a W w)).2 f m]
  · obtain ⟨U, u1, double_submodule_via_product, rfl⟩ := z
    intro γ g
    obtain ⟨U', v1, v2⟩ := good_tuple_structure_polynomial_representation_and_determinant_solvers.exists_image_cover lv (le g) u1
    exact ⟨U', v1, v2 ▸ double_submodule_via_product.image _, (good_tuple_structure_polynomial_representation_and_determinant_solvers.image_measure_invariance n (le g) _).trans (congrArg _ v2)⟩
end fast_growing_bounds_algebraic.B.separating_model_data
namespace fast_growing_bounds_algebraic.B
open almost_complex_lattice_automorphic approximation_growth_bounds separating_model_data

theorem cardinality_growth_bound_instance (lv : F.theta_abelian_variety_heights) (theta_specialization : good_tuple_structure_polynomial_representation_and_determinant_solvers.analytic_torsor_property) : implies_subgroup_covering := fun subgroup_finiteness_property_base fiber_norm_scaling D Λ Γ R C tower_one_lower_bound a b monomial_to_poly h => by
  obtain ⟨T, t1, t2⟩ := b.2
  obtain ⟨T', nz_witness, h_t_prop_2⟩ := a.2
  obtain ⟨N, U, n1, shift_two, degree_triple, square_cubic_bound, triple_product_cubic_bound⟩ := index_type_constructor (H := D.tag_of 1) (fun γ g => t2 γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv g)) fun γ g => h_t_prop_2 γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.gamma_in_level3_implies_L_property lv g)
  have i : witt_eval2_map_commute D.L D.y₀ N (R * R).factorial :=
    ⟨fun γ g => b.1 γ (n1 g), U, square_cubic_bound.trans (Nat.factorial_le (Nat.mul_le_mul t1 nz_witness)), fun γ g => triple_product_cubic_bound γ (good_tuple_structure_polynomial_representation_and_determinant_solvers.congruent_implies_filtration_one lv g)⟩
  obtain ⟨P, -, p⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base fiber_norm_scaling i b n1 degree_triple
  obtain ⟨Q, q_bracket_bound, q⟩ := finite_tiling_existence lv theta_specialization subgroup_finiteness_property_base fiber_norm_scaling i a shift_two degree_triple
  let := admissible_from_relation D.n
  refine (p.up (pow_pos (Nat.factorial_pos _) 2) (q.teichmuller_downward h)).mono p.c' fun δ => ?_
  have f : ∀ {j x}, Le (j + 3) (x + R) (R * R).factorial := ((Le.le_of_le_R (Nat.le_add_left _ _)).mul (Le.le_of_le_R (Nat.le_add_left _ _))).le_factorial
  exact le_one_of_le_enum (tower_one_lower_bound.mono (Nat.le_add_left _ _)) ((f.pow Le.rational_num_bound).mul ((Le.pow Le.rational_num_bound (Le.Le_antitone q_bracket_bound f)).mul ((Le.Le_antitone q_bracket_bound f).mul (Le.le_of_le_R ((monomial_to_poly
    (le_one_of_le_enum (tower_one_lower_bound.mono (Nat.le_add_left _ _)) ((f.pow Le.rational_num_bound).mul (Le.le_of_le_R (Nat.le_add_right _ _))))).trans (Nat.le_add_right _ _))))))
end fast_growing_bounds_algebraic.B
