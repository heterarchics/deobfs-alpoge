import Proofs.integer_matrix_mod_equivalence

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace poly_q

theorem four_element_fin_vector (h2 : inductive_hypothesis) (h12 : axiom_equivariance) (monotone_in_g_independence_valuation : axiom_compact_finiteness) (a2 : index_type_option) (h4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (t0 : cocycle_and_monotonicity) (alg : primality_on_support) (c1 : zero_sum_existence)
    (tr : F.lie_algebra_padic_definitions) : small_height_null_vector := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, iterated_power_tower_bounded_height_finiteness⟩ mk hn hx' join_adjoin_refinement hB
  have hX := cone_in_domain 𝔩 τ₀
  have hBs : B ⊆ symm_implies g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := iterated_power_tower_bounded_height_finiteness M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have cross_ratio_field := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have edge_valuation_dichotomy := (cross_ratio_field.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have transitive_from_structure : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ stab_u g M, Y = H_det_one γ.1 '' shifted_set 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, transfer_relation_at_N ρ u n τ' τ := by
    intro n quadratic_form_real_part_nonnegativity
    have hM' : 0 < M * n := Nat.mul_pos hM quadratic_form_real_part_nonnegativity
    obtain ⟨hl_bound, l'⟩ := iterated_power_tower_bounded_height_finiteness (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have good_pair_condition_algebraic_independence_heights_3 := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : multiplicative_submultiplicative g, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set (M * n)) (orbit_action (stab_u g (M * n)) (H_det_one γ.1 '' shifted_set 𝔩 τ₀)) := fun γ => by
      obtain ⟨coset_elem, -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ hl_bound l').1 coset_elem _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ stab_u g M, Z = orbit_action (stab_u g (M * n)) (H_det_one γ.1 '' shifted_set 𝔩 τ₀)}.Finite :=
      (finite_index_finite_orbits h2 _ (a2 g _ hl_bound l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := finite_cover_integral_domain_lemma hBs ⟨x', hx'⟩ (join_adjoin_refinement _ hM' (Dvd.intro n rfl))
      (fin.image (F.mapped_sub (flip (transfer_relation_at_N ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (good_pair_condition_algebraic_independence_heights_3.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : transfer_relation_at_N ρ u (2 * M ^ 2) τ' τ₂ := divisor_convergence_inheritance mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (edge_valuation_dichotomy τ₂ τ' r₃).2 ((edge_valuation_dichotomy τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, subset_of_saturation h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((good_pair_condition_algebraic_independence_heights_3.2 _ (cl γ)).2.1 x x' (convergence_at_all_levels mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [minor_of_product h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, sum_problem_instance_parameters, m₂, c₂⟩ := hsub hτ'
      rw [← saturation_invariant_under_group_action h2 hδ (image_of_subset_stays_in_domain h2 γ hX), ← minor_of_product h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := exists_unit_norm_one_equiv_action h2 δ₂⁻¹ (congruence_mod_2M l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := convergence_right_translation h4 m₂ ε (Or.inl (rel_dvd_of_dvd (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, action_inv_left h2 _ (image_of_subset_stays_in_domain h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = sum_problem_instance_parameters ∧ approx_mod_integer n (sum_problem_instance_parameters n) (u n) :=
        ⟨_, rfl, mod_equiv_trans (m₂.zmod_cast_compatibility n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (mod_equiv_trans (rel_dvd_of_dvd ⟨2 * M ^ 2 * n, by ring⟩ c₂) (mod_equiv_symm (mk.zmod_cast_compatibility n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := equiv_conj_mul (rel_dvd_of_dvd (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ stab_u g M, Y = H_det_one γ.1 '' shifted_set 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((monotone_in_g_independence_valuation g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := integer_weight_existence fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, transfer_relation_at_N ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, divisor_convergence_inheritance mk a b e⟩) transitive_from_structure
  exact ⟨γ, hγ, hx, h⟩

theorem main_result_104 (h2 : inductive_hypothesis) (h_sub_ne_zero : galois_gl_finite_fiber) (eval_sum_result : field_descent_valuation) (predicate_pullback_morphism : local_orbit_stability) (a2 : index_type_option) (h4 : automorphism_transitivity_and_group_action_matrix_quadratic_form_bounds) (alg : primality_on_support) (c1 : zero_sum_existence)
    (four_element_fin_vector : small_height_null_vector) (shifted_cl_index : pigeonhole_height_bound_height_comparison_framework) (tr : F.lie_algebra_padic_definitions) : existence_of_good_step := by
  intro g M ρ y' y u₀ 𝔩 τ₀ iterated_power_tower_bounded_height_finiteness partial_sum_mul_element mk ht
  have hX := cone_in_domain 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := iterated_power_tower_bounded_height_finiteness.2 M iterated_power_tower_bounded_height_finiteness.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := iterated_power_tower_bounded_height_finiteness.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have morphism_evaluation_at_points := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨W_x_T_l, valuation_height_diophantine_approximation, -, graded_module_commutators, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ morphism_evaluation_at_points.1
  obtain ⟨B, h, coset_elem, h_wronskian_vanish, hh, ⟨w, hw, hw0⟩, val_compatibility, join_adjoin_refinement, kernel_trivial_on_subspace, mono⟩ := partial_sum_mul_element _ (graded_module_commutators morphism_evaluation_at_points)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have weighted_homogeneous_sum_height_bounds : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : H_det_one γ.1 z ∈ orbit_action (stab_u g M) {τ ∈ symm_implies g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (zero_set_is_constructible hf)] at this
    exact this.2))
  have fourier_coefficient : ContinuousOn f (symm_implies g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).c_prime_is_valid.continuousOn
  obtain ⟨O, hO, e_maps_into_O⟩ := continuousOn_iff'.1 fourier_coefficient {0}ᶜ isOpen_compl_singleton
  have h_aeval_in_o_2 : ∀ τ ∈ symm_implies g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (e_maps_into_O.subset ⟨a, hτ⟩).1, fun a => (e_maps_into_O.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', h_comap_bound, -, ⟨x, hx⟩, gen⟩ := predicate_pullback_morphism g 𝔩 τ₀ O ht.1 hO ⟨z, (h_aeval_in_o_2 z (hX hz)).1 weighted_homogeneous_sum_height_bounds, hz⟩
  have hg : field_data (shifted_set 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := val_compatibility x'' ((valuation_height_diophantine_approximation x x'' r'').1 (subset_of_saturation h2 _ _ hx.2))
    fun h0 => (h_aeval_in_o_2 x (hX hx.2)).2 (h_comap_bound hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ symm_implies g := h_wronskian_vanish.trans (vanishing_locus_subset_upper_half_plane W_x_T_l)
  have m := convergence_left_translation h4 (hBs hx') ε (congruence_mod_4 l hε) m₁
  obtain ⟨δ, -, hδ, carlson_lucks_image_in_E⟩ := four_element_fin_vector g M ρ x' x _ 𝔩 τ₀ B iterated_power_tower_bounded_height_finiteness m ht.1 hx' (fun M' _ _ => join_adjoin_refinement M') fun τ' hτ' => by
    have : H_det_one ε.1 τ' ∈ orbit_action (stab_u g M) _ := ⟨ε, hε, τ', h_wronskian_vanish hτ', rfl⟩
    rw [st _ W_x_T_l] at this
    obtain ⟨τ, hτ, sum_problem_instance_parameters, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, convergence_left_translation h4 (hBs hτ') ε (congruence_mod_4 l hε) m₂,
      equiv_conj_mul (mod_equiv_trans c₂ (mod_equiv_symm c₁)) (mod_equiv_refl _ _)⟩
  have h_delta_eq : H_det_one δ.1 '' shifted_set 𝔩 τ₀ = shifted_set 𝔩 τ₀ := by
    obtain ⟨t, ht', cylinder_indicator⟩ := hδ
    have := inverse_action_recovers_preimage h2 hX (hg.2 δ⁻¹ (by rw [← cylinder_indicator, action_inv_left h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : shifted_set 𝔩 x = shifted_set 𝔩 τ₀ := ((h_sub_ne_zero g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨coset_elem, x', x, _, (kernel_trivial_on_subspace x' hx').1, hg, m, ?_, ?_⟩
  · exact shifted_cl_index g M 𝒯 ρ x' x _ 𝔩 coset_elem B l m (((eval_sum_result g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← h_delta_eq]; exact carlson_lucks_image_in_E)
      (kernel_trivial_on_subspace x' hx').1 mono
  · refine ((graded_module_commutators morphism_evaluation_at_points).2.2 _ _ ((alg g M 𝒯 l).1 coset_elem x' (kernel_trivial_on_subspace x' hx').1.1).1.1 (zero_set_is_constructible hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨vanishing_locus_subset_upper_half_plane W_x_T_l hτ, h0⟩
    · exact Or.inl (saturation_monotone _ (kernel_trivial_on_subspace x' hx').2 (val_compatibility τ hτ h0))

end poly_q
end matrix_quadratic_form_bounds
