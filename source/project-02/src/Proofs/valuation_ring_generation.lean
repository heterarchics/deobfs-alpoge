import Proofs.valuation_subring_lift_4

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V Polynomial IntermediateField IsLocalRing Module valuation_filtration_transcendence

theorem implies_valuation_ring_axioms_2 (h : has_lift_property_structure) : finite_generation_condition := by
  intro K L _ _ _ _ _ _ W hW f hf
  classical
  have pair_zero_eq_encode_decode_state : f ≠ 0 := fun e => hf (e ▸ isAlgebraic_zero)
  obtain ⟨-, -, -, h_closure_prop, h_fifth_component_2, h_closure, -, -⟩ := h.closure K L W hW f hf
  obtain ⟨-, -, -, cumulative_implication, -, valuation_power_ratio_2, -, -⟩ := h.closure K L ⊤ (fun _ => trivial) f⁻¹ (valuation_derivation_degree.V.transcendental_valuation_approximation.transcendental_extension_transcendental_valuation_approximation_2.mk hf).one_inv_x.tr
  have trace_rep_by_poly : ∀ x ∈ integral_closure_gen_valuation_ring_axioms (⊤ : Subring K) f⁻¹, ∃ q : K[X], trace_represented_by_polynomial f⁻¹ x q := fun x hx =>
    (valuation_power_ratio_2 x hx).imp fun _ hp => hp.1
  obtain ⟨-, -, β, p, i, hβ, hp, hunit, -⟩ := h.frame K L W hW f hf
  have hb := h.basic K L W hW
  have hfc : ∀ V ∈ relevant_valuations_set W f, f ∈ V.V := fun V hV => hV.1
  have h_main_bound_4 : ∀ V ∈ relevant_valuations_set W f, Transcendental (ResidueField W) (V.subgroup_map f) := fun V hV =>
    ((hb.2.2.1 V).2.2.1 f).1 hV
  have scaled_bounded_in_adjoint : ∀ m, ∀ x ∈ filtered_submodule_def_valuation_filtration_transcendence W f m, x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := fun m x hx => by
    refine (h_fifth_component_2 x).2 ⟨(h_closure_prop x).2 fun Q hQ => ?_, hx.2⟩
    have e := valuation_exp_eq_max pair_zero_eq_encode_decode_state Q
    rw [max_eq_left hQ, WithZero.exp_eq_one] at e
    have := (mem_bounded_iff_valuation_bound.1 hx.1) Q
    rwa [Finsupp.smul_apply, e, smul_zero, WithZero.exp_zero] at this
  have torus_statement : ∀ x ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∀ a, ∃ P : W[X], trace_represented_by_polynomial f (x * β a) (P.map (algebraMap W K)) :=
    fun x hx a => by
      obtain ⟨q, hq, hqW⟩ := h_closure _ (mul_mem hx (hβ a))
      obtain ⟨P, rfl⟩ := polynomial_coefficients_in_valuation_ring_lift hqW
      exact ⟨P, hq⟩
  have exists_integer_poly_lift_polynomial_evaluation_and_height : ∀ a a', ∃ P : W[X], P.map (algebraMap W K) = p a a' := fun a a' => by
    obtain ⟨q, hq, hqW⟩ := h_closure _ (mul_mem (hβ a) (hβ a'))
    obtain ⟨P, rfl⟩ := polynomial_coefficients_in_valuation_ring_lift hqW
    exact ⟨P, approximation_uniqueness_valuation_filtration_transcendence f hf hq (hp a a')⟩
  choose p' hp' using exists_integer_poly_lift_polynomial_evaluation_and_height
  have pm_intertwining : ∀ a a', trace_represented_by_polynomial f (β a * β a') ((p' a a').map (algebraMap W K)) := fun a a' => (hp' a a').symm ▸ hp a a'
  have det_bound_divisibility : (Matrix.of p').det.map (algebraMap W K) = p.det := by
    have := RingHom.map_det (mapRingHom (algebraMap W K)) (Matrix.of p')
    rw [coe_mapRingHom] at this
    rw [this]; congr 1; exact Matrix.ext fun a a' => hp' a a'
  have hD : (Matrix.of p').det.map (residue W) ≠ 0 := by
    obtain ⟨c0, -, phi_galois_inverse⟩ := hunit
    intro e
    have e1 := congrArg (fun q => q.coeff i) e
    simp only [coeff_map, coeff_zero] at e1
    have e2 : (((Matrix.of p').det.coeff i : W) : K) = p.det.coeff i := by
      rw [← det_bound_divisibility, coeff_map]; rfl
    have hu : IsUnit ((Matrix.of p').det.coeff i) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨_, phi_galois_inverse⟩, Subtype.ext ?_⟩
      change ((Matrix.of p').det.coeff i : K) * (p.det.coeff i)⁻¹ = 1
      rw [e2, mul_inv_cancel₀ c0]
    exact (IsLocalRing.notMem_maximalIdeal.2 hu) ((IsLocalRing.residue_eq_zero_iff _).1 e1)
  have h_eval_sum_2 : ∀ a, ∃ c : ℕ, β a ∈ bounded_element_submodule (c • (monomial_weight K f)⁻) := fun a =>
    integral_dependence_from_valuation_bound pair_zero_eq_encode_decode_state ((h_closure_prop _).1 ((h_fifth_component_2 _).1 (hβ a)).1)
  choose c hc using h_eval_sum_2
  set C := Finset.univ.sup c
  have hC : ∀ a, β a ∈ bounded_element_submodule (C • (monomial_weight K f)⁻) := fun a => frame_rank_monotone (fun P => by
    have h0 := (valuation_nonzero_inverse (k := K) pair_zero_eq_encode_decode_state).nonneg_order_subring P
    have h1 : c a ≤ C := Finset.le_sup (Finset.mem_univ a)
    simp only [Finsupp.coe_zero, Pi.zero_apply] at h0
    simp only [Finsupp.smul_apply, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h0) (hc a)
  obtain ⟨n₀, hn₀⟩ := adjusted_value (C := C) (T W f β) (fun n v frame_derivative_formula a => T_degree_bound W f β hf cumulative_implication trace_rep_by_poly hC frame_derivative_formula a)
    (fun n => T_monotone_valuation_filtration_transcendence W f β pair_zero_eq_encode_decode_state) (fun n v frame_derivative_formula => X_smul_advances_T W f β pair_zero_eq_encode_decode_state hfc frame_derivative_formula)
  have energy_vector : ∀ n : ℕ, ∃ (r : ℕ) (e : Fin r → L),
      LinearIndependent (ResidueField W) (fun i (V : relevant_valuations_set W f) => V.1.subgroup_map (e i)) ∧
        ∀ x, span_over_subring W.toSubring e x ↔ x ∈ filtered_submodule_def_valuation_filtration_transcendence W f n := fun n => by
    obtain ⟨e, -, -, h1, h2⟩ := h.lattice K L W hW f hf (bounded_element_submodule (n • (monomial_weight K f)⁻)) inferInstance
    exact ⟨_, e, h1, fun x => (h2 x).trans (filtered_submodule_mem_iff_valuation_filtration_transcendence W f).symm⟩
  have step : ∀ n, n₀ ≤ n → filtered_submodule_def_valuation_filtration_transcendence W f (n + 1) ≤ filtered_submodule_def_valuation_filtration_transcendence W f n ⊔ (filtered_submodule_def_valuation_filtration_transcendence W f n).map (mul_linear_map_over_valuation_subring W f) := fun n hn => by
    obtain ⟨r, e, h1, h2⟩ := energy_vector (n + 1)
    refine submodule_inclusion_via_valuation_approximation h2 (fun x hx => ((filtered_submodule_mem_iff_valuation_filtration_transcendence W f).1 hx).2) h1 fun x hx => ?_
    refine approx β pair_zero_eq_encode_decode_state hfc (fun w hw q hq zero_character_bounded_denominator V hV => ?_) (hn₀ n hn) hx (torus_statement x (scaled_bounded_in_adjoint _ x hx))
    exact valuation_vanishing_via_basis β (Matrix.of p') pm_intertwining V (hfc V hV) (h_main_bound_4 V hV) hD
      (fun a => ((h_fifth_component_2 _).1 (hβ a)).2 V hV) (hw V hV) q hq zero_character_bounded_denominator
  obtain ⟨r, e₀, -, he₀⟩ := energy_vector n₀
  refine ⟨Finset.univ.image e₀, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨j, -, fin_two_basis_pair⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
    rw [← fin_two_basis_pair]
    exact scaled_bounded_in_adjoint n₀ _ ((he₀ (e₀ j)).1 (span_member_is_in_span W e₀ j))
  · obtain ⟨m, hm⟩ := integral_dependence_from_valuation_bound pair_zero_eq_encode_decode_state ((h_closure_prop x).1 ((h_fifth_component_2 x).1 hx).1)
    refine submodule_inductive_containment (filtered_submodule_def_valuation_filtration_transcendence W f) (fun n => filtration_monotone_valuation_filtration_transcendence W f pair_zero_eq_encode_decode_state) step (fun x hx => (he₀ x).2 hx) _ (fun j => ?_) m x
      ((filtered_submodule_mem_iff_valuation_filtration_transcendence W f).2 ⟨hm, ((h_fifth_component_2 x).1 hx).2⟩)
    exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem e₀ (Finset.mem_univ j)))

end bounded_height_framework.filter_structure_shift_lift_convexity
