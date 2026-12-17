module
public import Proofs.admissible_family
public import Proofs.frame_polynomial_bounds
public import Proofs.trace_frame_map_poly

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

namespace admissible_family_structure

variable {s : graph_data_with_weight_condition} {d : ℕ} {Ω : Type} (V : admissible_family_structure s d Ω)

abbrev fiber_subring (c : s.σ.Γ) : Subring (∀ o, (V.X o).K) :=
  localized_ring_of_ratios (fun o => (V.X o).F) V.J (fun o => (V.C o).eval_at_gamma c) fun o => (V.C o).eval2_at_gamma c

theorem good_polynomial_lifting (c : s.σ.Γ) (o : Ω) : ∃ G, (V.X o).good_polynomial_condition_diophantine_approximation_bounds_5 (V.e o) (V.clamped_quantized_step c) G :=
  ⟨_, (V.C o).affine_open_contains_evaluation_range c⟩

theorem fiber_property_J (o : Ω) : (V.X o).bounded_generation_structure (V.J o) (V.e o) :=
  (V.admissible o).tobounded_generation_structure

theorem implies_integral_eq (c : s.σ.Γ) : ∃ G : V.admissible_family_coefficient_space[X][Y], G.Monic ∧
    ∀ o, (V.C o).G c = G.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) := by
  obtain ⟨G, hm, -, hG⟩ := existence_monic_polynomial_family s.σ.two_le V.fiber_property_J (V.good_polynomial_lifting c)
  exact ⟨G, hm, fun o => ((V.C o).affine_open_contains_evaluation_range c).poly_c_g_satisfies_condition.unique_2 (hG o).poly_c_g_satisfies_condition⟩

theorem fiber_subring_monotone (c c' : s.σ.Γ) : V.fiber_subring c ≤ V.fiber_subring c' := by
  obtain ⟨hx, hy⟩ := evaluation_pair_membership s.σ.two_le V.fiber_property_J (V.good_polynomial_lifting c') (V.clamped_quantized_step c)
  exact localized_ring_of_ratios.ring_le_generated_ring hx hy

theorem aeval_fin_bot_in_adjoin {x y w : ∀ o, (V.X o).K} (hw : w ∈ localized_ring_of_ratios (fun o => (V.X o).F) V.J x y)
    (Q : V.admissible_family_coefficient_space[X]) :
    (fun o => aeval (w o) (Q.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) ∈ localized_ring_of_ratios (fun o => (V.X o).F) V.J x y := by
  convert localized_ring_of_ratios.eval_two_var_in_ring hw hw (Polynomial.C Q) using 1
  funext o
  rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, Polynomial.map_C, aevalAeval_C]
  rfl

theorem ghost_is_polynomial_aeval : ∃ Q : V.admissible_family_coefficient_space[X], Q.natDegree ≤ s.β.d ∧ ∀ o, Q.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o) = (V.C o).π :=
  bounded_subring_linear_recurrence_and_polynomial_bounds.exists_polynomial_lift _ _ (fun o => (V.C o).monic.2) V.aeval_mem_iff_coeff_mem

theorem fiber_element_in_subring (c : s.σ.Γ) : (fun o => (V.C o).jensen_bihomomorphism c) ∈ V.fiber_subring c := by
  obtain ⟨G, -, hG⟩ := V.implies_integral_eq c
  convert localized_ring_of_ratios.eval_poly_in_ring (F := fun o => (V.X o).F) (H := V.J) (x := fun o => (V.C o).eval_at_gamma c)
    (y := fun o => (V.C o).eval2_at_gamma c) (derivative G) using 1
  funext o
  rw [eval_ring_hom_formula_linear_recurrence_and_polynomial_bounds, global_covering_structure.jensen_bihomomorphism, hG o, derivative_map]

theorem c_map_eta_in_module (η : s.extended_vertex_type) : (fun o => (V.C o).eta_map η) ∈ V.fiber_subring s.σ.base_point_of_sigma := by
  rcases η with c | v
  · exact (evaluation_pair_membership s.σ.two_le V.fiber_property_J (V.good_polynomial_lifting s.σ.base_point_of_sigma) (V.clamped_quantized_step c)).1
  · obtain ⟨Q, -, hQ⟩ := V.ghost_is_polynomial_aeval
    have hπ := V.aeval_fin_bot_in_adjoin (localized_ring_of_ratios.x_in_ring (F := fun o => (V.X o).F) (H := V.J)
      (x := fun o => (V.C o).eval_at_gamma s.σ.base_point_of_sigma) (y := fun o => (V.C o).eval2_at_gamma s.σ.base_point_of_sigma)) Q
    have ha : ∀ i, (fun o => algebraMap (V.X o).F (V.X o).K ((V.C o).a i)) ∈ V.fiber_subring s.σ.base_point_of_sigma :=
      fun i => localized_ring_of_ratios.constant_function_in_set (⟨_, V.scaled_element_in_ring i⟩ : V.admissible_family_coefficient_space)
    convert localized_ring_of_ratios.division_in_ring (sub_mem hπ (ha v.1.2.1)) (sub_mem (ha v.1.2.2) (ha v.1.2.1)) using 1
    funext o
    simp [global_covering_structure.eta_map, hQ]

theorem c_map_eta_alt_in_module (η : s.extended_vertex_type) : (fun o => (V.C o).zeta_map η) ∈ V.fiber_subring s.σ.base_point_of_sigma := by
  rcases η with c | v
  · exact pow_mem (V.fiber_subring_monotone c _ (V.fiber_element_in_subring c)) _
  · let r : gowers_sphere_energy_bounds (Fin s.β.r) → V.admissible_family_coefficient_space := fun q => ⟨fun o => tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple (V.C o).a q, by
      have ha := V.scaled_element_in_ring
      convert mul_mem (sub_mem (ha q.1) (ha q.2.1)) (bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R (sub_mem (ha q.2.2.1) (ha q.2.2.2)))
        using 1
      funext o
      simp [tree_data_witt_verschiebung_filtration_2.cross_ratio_quadruple, div_eq_mul_inv]⟩
    convert V.aeval_fin_bot_in_adjoin (V.c_map_eta_in_module (.inr v)) (pair_polynomial_construction r v) using 1
    funext o
    rw [← pair_polynomial_map_ring_hom]
    rfl

theorem triv_power_in_module (η : s.extended_vertex_type) {k : ℕ} {f : ∀ o, (V.X o).K}
    (hf : bounded_section_structure V.X V.J V.e (V.clamped_quantized_step s.σ.base_point_of_sigma) k f) :
    (fun o => ((V.C o).build_frame η).triv k (f o)) ∈ V.fiber_subring s.σ.base_point_of_sigma := by
  obtain ⟨G, -, hG⟩ := V.implies_integral_eq s.σ.base_point_of_sigma
  have hr := localized_ring_of_ratios.kernel_closed_under_derivation_quotient (G := G) (fun o => by
    rw [← hG o]; exact ((V.C o).affine_open_contains_evaluation_range _).poly_c_g_satisfies_condition) (fun o => dual_derivation (V.X o).F (V.X o).x) (V.c_map_eta_in_module η)
  have := mul_mem (mul_mem hf.bounded (pow_mem (V.c_map_eta_alt_in_module η) k)) (pow_mem (localized_ring_of_ratios.inverse_in_R hr) k)
  convert this using 1
  funext o
  obtain ⟨h1, h2⟩ := (V.C o).frame_valuation_at_x η
  have h0 := ((V.C o).affine_open_contains_evaluation_range s.σ.base_point_of_sigma).map_ne_zero_2.2.2
  have hq := right_ne_zero_of_mul_eq_one h2
  have ht := eq_inv_of_mul_eq_one_left h2
  simp only [Frame.triv_apply, global_covering_structure.build_frame, Pi.mul_apply, Pi.pow_apply]
  rw [ht]
  field_simp
  ring

theorem frame_product_coeff_in_span (hT : combined_properties_bundle_structure) (η : s.extended_vertex_type) {k m : ℕ} {b : Fin m → ∀ o, (V.X o).K}
    (hb : ∀ a, bounded_section_structure V.X V.J V.e (V.clamped_quantized_step s.σ.base_point_of_sigma) k (b a)) (γ : Fin m → ℕ) (i : ℕ) :
    (fun o => ((((V.C o).build_covering_data hT).frame η).trace_polynomial
      (∏ a, (((V.C o).build_covering_data hT).frame η).triv k (b a o) ^ γ a)).coeff i) ∈
        bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (V.X o).F) V.J := by
  rcases isEmpty_or_nonempty Ω with sym_implies | ⟨⟨orthogonal_pair_l⟩⟩
  · convert zero_mem (bounded_subring_linear_recurrence_and_polynomial_bounds (fun o => (V.X o).F) V.J)
  have hu : (fun o => ∏ a, ((V.C o).build_frame η).triv k (b a o) ^ γ a) ∈ V.fiber_subring (s.vertex_projection η) := by
    refine V.fiber_subring_monotone s.σ.base_point_of_sigma _ ?_
    convert prod_mem fun a (_ : a ∈ Finset.univ) => pow_mem (V.triv_power_in_module η (hb a)) (γ a) using 1
    funext o
    simp [Finset.prod_apply]
  have hreg : ∀ o, ((V.C o).build_frame η).is_integral_over_adjoin (∏ a, ((V.C o).build_frame η).triv k (b a o) ^ γ a) := fun o =>
    IsIntegral.prod _ fun a _ => (((V.C o).filtration_bound hT k).isBounded η (b a o) ((hb a).mem o)).1.pow _
  obtain ⟨G, measurable_g, hG⟩ := V.implies_integral_eq (s.vertex_projection η)
  have total_coeff_degree : G.natDegree = s.σ.degree_param_map_ring_hom_group := by
    rw [← measurable_g.natDegree_map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence orthogonal_pair_l)), ← hG orthogonal_pair_l,
      ((V.C orthogonal_pair_l).affine_open_contains_evaluation_range _).nat_degree_equals_A_degree s.σ.two_le]
    rfl
  have bound_result_2 : coeff_one_and_degree_le s.σ.degree_param_map_ring_hom_group G := ⟨by rw [← total_coeff_degree]; exact measurable_g.coeff_natDegree, total_coeff_degree.le⟩
  have hn : 0 < s.σ.degree_param_map_ring_hom_group := by
    have := s.σ.two_le
    unfold hyperbolic_graph_data.degree_param_map_ring_hom_group
    omega
  have hxy : ∀ o, transcendental_pair_structure ((V.C o).eval_at_gamma (s.vertex_projection η)) ((V.C o).eval2_at_gamma (s.vertex_projection η))
      (G.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) := fun o => by
    rw [← hG o]
    exact ((V.C o).affine_open_contains_evaluation_range _).poly_c_g_satisfies_condition
  rcases η with c | v
  · let L : hilbert_iancu_data Empty V.admissible_family_coefficient_space := ⟨G, Polynomial.X, 0, 1, 1, 1, Empty.elim, Empty.elim⟩
    exact coeff_of_frame_map_is_integral (L := L) hn one_pos ⟨bound_result_2, ⟨coeff_X_one, natDegree_X_le⟩, mul_one 1⟩
      hxy (fun o => by simp [L, hilbert_iancu_data.pair_data_map, hilbert_iancu_data.mv_polynomial_var_image, hilbert_iancu_data.shifted_branch_polynomial, global_covering_structure.build_frame,
        global_covering_structure.eta_map, graph_data_with_weight_condition.vertex_projection]) hu hreg i
  · obtain ⟨Q, hq_exists, hQ⟩ := V.ghost_is_polynomial_aeval
    have ha := V.scaled_element_in_ring
    have kernel_nonzero : ∀ o, (V.C o).a v.1.2.2 - (V.C o).a v.1.2.1 ≠ 0 := fun o =>
      sub_ne_zero.2 ((V.C o).injective.ne (Ne.symm v.2.1))
    let L : hilbert_iancu_data Empty V.admissible_family_coefficient_space := ⟨G, Q, ⟨_, ha v.1.2.1⟩, ⟨_, sub_mem (ha v.1.2.2) (ha v.1.2.1)⟩,
      ⟨_, bounded_subring_linear_recurrence_and_polynomial_bounds.inverse_in_R (sub_mem (ha v.1.2.2) (ha v.1.2.1))⟩, 1, Empty.elim, Empty.elim⟩
    have lattice_eq_2 : coeff_one_and_degree_le s.β.d Q := ⟨Subtype.ext <| funext fun o => by
      simpa [coeff_map, (V.C o).monic.1] using congrArg (fun P => P.coeff s.β.d) (hQ o), hq_exists⟩
    have hunit : L.ρ * L.ring_component = 1 := Subtype.ext <| funext fun o => by
      simp [L, kernel_nonzero o]
    exact coeff_of_frame_map_is_integral (L := L) hn s.β.d_pos ⟨bound_result_2, lattice_eq_2, hunit⟩
      hxy (fun o => by simp [L, hilbert_iancu_data.pair_data_map, hilbert_iancu_data.mv_polynomial_var_image, hilbert_iancu_data.shifted_branch_polynomial, global_covering_structure.build_frame,
        global_covering_structure.eta_map, graph_data_with_weight_condition.vertex_projection, hQ, div_eq_inv_mul]) hu hreg i

end admissible_family_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
