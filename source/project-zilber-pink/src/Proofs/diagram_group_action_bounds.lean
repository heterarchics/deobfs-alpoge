import Proofs.minimal_hull_decomposition
import Proofs.lattice_covering_property

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.derivation_basis_structure
open Matrix Set almost_complex_lattice_automorphic.good_tuple_structure_polynomial_representation_and_determinant_solvers almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure
open automorphic_forms.complex_factorization (filter_set_subset_of_base)
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {Γ : Subgroup (gl_int D.n)} {𝓕 : Set (vec_2 D.n ℝ → ℂ)} (v : p_adic_data_structure)
include v

theorem OpSubgroupStructure.sd_decreases_under_group_action (h : OpSubgroupStructure D Γ 𝓕) {γ p} (g : γ ∈ Γ) (u : p ∈ D.X) : D.sd (multiplicative_action_instance γ p) ≤ D.sd p :=
  have k := h.p_lifts_to_ring _ p (L.strong_implies_weak_condition (L.projection_satisfies_relation u))
  (h.sd_bounded_by_dim v (h.orbit_is_least_element v u).1.1 (h.action_preserves_membership k.1.1 g (h.orbit_is_least_element v u).1.2)).trans k.2.le
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : vec_2 D.n ℝ} (h : is_product_embedding e) (u : x ∈ D.X)
include h u
theorem neighborhood_invariant_sum {K y z} (k : D'.compatible_tau_lie K y) (m : z ∈ D'.shifted_set K y) : E.sd (vec_concat e x z) ≤ E.sd (vec_concat e x y) + D'.product_height K y := by
  have r : real_span_lie (K.map ((matrix_sum_linear_map ℚ e).comp (LinearMap.inr ℚ _ _))) = (real_span_lie K).map ((matrix_sum_linear_map ℝ e).comp (LinearMap.inr ℝ _ _)) := by
    simp only [real_span_lie, Submodule.map_span, Submodule.map_coe, image_image]
    exact congrArg _ (image_congr fun a _ => (block_diag_rat_cast 0 a).trans (congrArg (vec_concat e · _) (funext fun _ => Rat.cast_zero)))
  have n : E.compatible_tau_lie (K.map ((matrix_sum_linear_map ℚ e).comp (LinearMap.inr ℚ _ _))) (vec_concat e x y) := ⟨(product_domain_iff h x y).2 ⟨u, k.1⟩, by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, k.2.1 a i b j, ((product_adjoint_mul_compat h 0 0 a b).trans (congrArg (vec_concat e · _) (mulVec_zero _))).symm⟩, fun a i => by
    obtain ⟨b, j, o⟩ := r.le (L.coe_mem_real_span i)
    exact r.ge ⟨_, L.ad_real_span_closure k.2.2 b j, o ▸ ((product_adjoint_mul_compat h x 0 y b).trans (congrArg (vec_concat e · _) (mulVec_zero _))).symm⟩⟩
  obtain ⟨a, b⟩ := (v.lie_algebra_decomp E _ _).2 n
  have w : vec_concat e x z ∈ E.shifted_set _ (vec_concat e x y) := ⟨(product_domain_iff h x z).2 ⟨u, m.1⟩, L.real_span_mono.2 (le_sup_left (b := E.minimal_sub_object (vec_concat e x y)))
    (r.ge ⟨_, m.2, ((sum_embedding_sub _ _ _ _).trans (congrArg (vec_concat e · _) (sub_self x))).symm⟩)⟩
  have c := (dimension_monotone_in_submodule (point_stabilizer_le_submodule (((v.lie_algebra_decomp E _ _).1 a).1 _ w))).trans ((v.galois_gl_finite_fiber_3 E _ _ (L.strong_implies_weak_condition a)).1 _ w).2.le
  have d : E.product_height (K.map ((matrix_sum_linear_map ℚ e).comp (LinearMap.inr ℚ _ _))) (vec_concat e x y) ≤ D'.product_height K y := by
    refine Nat.div_le_div_right (le_trans (Submodule.finrank_mono fun t s => ?_)
      (Submodule.finrank_map_le ((matrix_sum_linear_map ℝ e).comp (LinearMap.inr ℝ _ _)) (real_span_lie K ⊓ D'.pp y)))
    obtain ⟨p, i, rfl⟩ := r.le s.1
    exact ⟨p, ⟨i, ((pp_pair_iff_mem_prod h (a := 0)).1 s.2).2⟩, rfl⟩
  change E.sd _ ≤ _ at c
  omega
theorem rel_zero_explicit_form (zp : main_subgroup_property) {Γ' Δ 𝓕' 𝓖} (g : subgroup_pairing_condition e Γ Γ' Δ) (a : OpSubgroupStructure D Γ 𝓕) (a' : OpSubgroupStructure D' Γ' 𝓕') (b : OpSubgroupStructure E Δ 𝓖) {V S}
    (w : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 D'.X 𝓕' V) (l : ∀ U y, D'.compatible_tau_lie U y → V ⊆ jet_universe_contains_special_set Γ' (D'.shifted_set U y) → S ⊆ jet_universe_contains_special_set Γ' (D'.shifted_set U y)) :
    ∃ W, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D'.X 𝓕' W ∧ ¬ V ⊆ W ∧ ∀ T, (∃ U y, D'.compatible_tau_lie U y ∧ T = jet_universe_contains_special_set Γ' (D'.shifted_set U y)) →
      (T ∩ algebraic_hull_set D'.L D.L x).Nonempty → matrix_quadratic_form_bounds.F.dim D'.X 𝓕' V + matrix_quadratic_form_bounds.F.dim D'.X 𝓕' T < matrix_quadratic_form_bounds.F.dim D'.X 𝓕' S → V ∩ T ⊆ W := by
  obtain ⟨s, s1, s2⟩ := tangent_space_properties v h g a a' b u w
  obtain ⟨Z, integer_matrix_one, total_scale, power_p_minus_one_in_closure⟩ := b.identity_lift_in_equivalence_class v zp s
  refine ⟨_, filter_transfer_to_component h v g a' b integer_matrix_one u, fun l => total_scale (s2 Z integer_matrix_one l), ?_⟩
  rintro _ ⟨K, y, k, rfl⟩ ⟨_, ⟨β, i, p, j, rfl⟩, f⟩ d _ ⟨y2, γ, i', q, j', rfl⟩
  by_contra h_zero_set_cover
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, vec_concat e x y ∈ pair_set_bounded_dependence_structure e (jet_universe_contains_special_set Γ {x}) V := fun y m => mem_pair_set_iff.2 ⟨subset_of_saturation _ _ rfl, m⟩
  have kappa_injective := power_p_minus_one_in_closure _ (o _ y2) h_zero_set_cover
  rw [codim_relative_least_subspace v.n1 b.n t] at kappa_injective
  obtain ⟨G, m, rfl, c⟩ := mem_open_map_mul h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.p_lifts_to_ring _ _ (L.strong_implies_weak_condition m)).2, discrete_spectrum_product_decomposition h m] at kappa_injective
  rw [(a'.p_lifts_to_ring _ _ k).2] at d
  have matrix_right_inverse : D.sd x ≤ _ := dimension_monotone_in_submodule (point_stabilizer_le_submodule (first_component_preserves_property h m))
  have matrix_left_inverse := (dim_monotone_in_subspace v.n1 a'.n (l _ _ (second_component_preserves_property h m).1 c)).trans (a'.p_lifts_to_ring _ _ (second_component_preserves_property h m).1).2.le
  have mv : ∀ γ ∈ Γ', ∀ y ∈ D'.X, E.sd (vec_concat e x (multiplicative_action_instance γ y)) ≤ E.sd (vec_concat e x y) := fun γ i y j => by
    have := b.sd_decreases_under_group_action v ((g _).2 ⟨1, one_mem _, γ, i, rfl⟩) ((product_domain_iff h x y).2 ⟨u, j⟩)
    rwa [action_pair_decompose, gl_rep_one] at this
  have unit_shift_lemma := mv γ i' q j'.1
  have pair_four_eq_neg_2 := mv _ (inv_mem i) _ (group_action_preserves_subset v.lv (a'.g1 i) j.1)
  have K_difference_in_span := sd_bound_under_equiv h u (group_action_preserves_subset v.lv (a'.g1 i) j.1) f
  obtain ⟨n, bounded_isotropic_set_cardinality⟩ := (v.galois_gl_finite_fiber_3 D' K y k).1 p j
  have ackermann_7_realization := neighborhood_invariant_sum v h u n (z := q) ⟨j'.1, by simpa using sub_mem j'.2 j.2⟩
  rw [action_inv_right] at pair_four_eq_neg_2
  omega
omit h u in
theorem L_is_y0_condition (zp : main_subgroup_property) (h : OpSubgroupStructure D Γ 𝓕) : intersection_extension_property D.L D.y₀ Γ := fun m L' P p V S w s => by
  obtain ⟨E, e, perm_cond_apply⟩ := prime_span_is_prime ⟨m, L', P, p⟩ D
  have a := arithmetic_condition_from_level_orbit_closure_and_subspace_codimension v.lv ((v.fintype_index ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := product_extension_exists perm_cond_apply v a h.ar
  unfold is_irreducible_component_irreducible_component_dimension_3 at w
  unfold structured_set_def at s ⊢
  unfold dim irreducible_chain_indices is_irreducible_component_irreducible_component_dimension_3
  rw [h.e] at w ⊢
  rw [y0_map_eq_fun_comp] at s ⊢
  exact rel_zero_explicit_form v perm_cond_apply (lift_to_extended_index _) zp g (compatible_structure_canonical_family v a) h (compatible_structure_canonical_family v b) w fun U y k l => s.2 ⟨⟨U, y, k, rfl⟩, l⟩

end almost_complex_lattice_automorphic.derivation_basis_structure
