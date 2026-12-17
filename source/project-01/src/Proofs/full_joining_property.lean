import Proofs.relation_power_laws
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (dimension_type upper_triangle_function sym main_result_3_2 transcendence_flatness_framework extend_action upper_to_real_block gamma_matrix_over_ring conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds product_formula_admissible fiber_action_on_point good_set_conditions upper_half_plane_abc_analytic_foundation sum_lo_sq_times sub_equiv_mapped_inductive)
open MvPolynomial (eval)

theorem full_joining_chain_holds : full_joining_chain := by
  intro h_main_implication covering_map_on_nonzero_locus_lemma main_implication_transfer nonvanishing_dense_2 joining_from_preconds g d e _ _ h D S Γ b o hc hH hS hD ho q q' hq hq'
  have embed_real_vector : iteration_data h S := ⟨fun p hp => (hc.mem p hp).1, covering_map_on_nonzero_locus_lemma g d e h S Γ hc⟩
  have hb : eval b h ≠ 0 := embed_real_vector.1 (b, q) hq
  have hD0 : D ≠ 0 := by rintro rfl; simp at ho
  have sec : ∀ p ∈ S, ∃ r > 0, ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e, ContinuousOn σ (ball p.1 r) ∧
      (∀ x ∈ ball p.1 r, (x, σ x) ∈ S) ∧ σ p.1 = p.2 ∧ Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) ∧
      ∀ᶠ p' in 𝓝[S] p, σ p'.1 = p'.2 := by
    intro p hp
    obtain ⟨r, hr, H⟩ := local_analytic_section_number_theoretic_transfer h_main_implication hc hH (embed_real_vector.1 p hp)
    obtain ⟨σ, h1, h2, h3⟩ := H p hp (mem_ball_self hr)
    have ht : Tendsto (fun x => (x, σ x)) (𝓝 p.1) (𝓝[S] p) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [ball_mem_nhds _ hr] using h2⟩
      have := (continuousAt_id.prodMk (h1 _ (mem_ball_self hr)).continuousAt).tendsto
      simpa [h3] using this
    refine ⟨r, hr, σ, h1.continuousOn, h2, h3, ht, ?_⟩
    obtain ⟨W, hW, hinj⟩ := hc.inj p hp
    have hW' : S ∩ W ∈ 𝓝[S] p := inter_mem_nhdsWithin S hW
    have h5 : Tendsto Prod.fst (𝓝[S] p) (𝓝 p.1) := continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hW', (ht.comp h5) hW'] with p' a1 a2
    exact congrArg Prod.snd (hinj a2 a1 rfl)
  let approximation_class_valuation_derivation_core : product_formula_admissible g d e → approximation_structure_probabilistic_independence_bounds g e → Prop := fun p field_extension_valuation_closure =>
    ∀ᶠ p' in 𝓝[S] p, JoinedIn (fiber_over_set S b (p'.1 - b) Set.univ) (1, p'.2) (0, field_extension_valuation_closure)
  have A1 : ∀ p ∈ S, ∃ field_extension_valuation_closure, approximation_class_valuation_derivation_core p field_extension_valuation_closure := by
    intro p hp
    obtain ⟨r, hr, σ, h1, h2, -, -, h5⟩ := sec p hp
    obtain ⟨field_extension_valuation_closure, reduction_coordinate_height_dichotomy⟩ := joining_from_preconds d _ h S b p.1 r σ embed_real_vector hb hr h1 h2
    refine ⟨field_extension_valuation_closure, ?_⟩
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually reduction_coordinate_height_dichotomy] with p' a1 a2
    rwa [a1] at a2
  have coeff_map_ideal_image : ∀ p ∈ S, ∀ field_extension_valuation_closure existence_of_t_and_pi, approximation_class_valuation_derivation_core p field_extension_valuation_closure → approximation_class_valuation_derivation_core p existence_of_t_and_pi → JoinedIn (fiber_over_set S b o Set.univ) (0, field_extension_valuation_closure) (0, existence_of_t_and_pi) := by
    intro p hp field_extension_valuation_closure existence_of_t_and_pi a1 a2
    obtain ⟨r, hr, σ, -, -, -, h4, -⟩ := sec p hp
    obtain ⟨x, hx, hx'⟩ := mem_closure_iff_nhds.1 ((nonvanishing_dense_2 d D b b 1 hD0).2 p.1) _ (h4.eventually (a1.and a2))
    exact main_implication_transfer d _ h D S b field_extension_valuation_closure existence_of_t_and_pi embed_real_vector hb hD _ _ hx' ho (hx.1.symm.trans hx.2)
  have rational_or_closure_prop : ∀ q, (b, q) ∈ S → approximation_class_valuation_derivation_core (b, q) q := by
    intro q hq
    obtain ⟨r, hr, σ, h1, h2, h3, -, h5⟩ := sec _ hq
    filter_upwards [h5, (continuousAt_fst.tendsto.mono_left nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)]
      with p' a1 a2
    have hs : ∀ t : support_interval, b + ((t : ℝ) : ℂ) • (p'.1 - b) ∈ ball b r := fun t =>
      (convex_ball b r).add_smul_sub_mem (mem_ball_self hr) a2 t.2
    refine JoinedIn.symm ⟨⟨⟨fun t => (((t : ℝ) : ℂ), σ (b + ((t : ℝ) : ℂ) • (p'.1 - b))), ?_⟩, ?_, ?_⟩,
      fun t => ⟨trivial, h2 _ (hs t)⟩⟩
    · exact Continuous.prodMk (by fun_prop) (h1.comp_continuous (by fun_prop) hs)
    · simpa using h3
    · simpa using a1
  refine hS.induction₂ (fun p p' => ∀ field_extension_valuation_closure existence_of_t_and_pi, approximation_class_valuation_derivation_core p field_extension_valuation_closure → approximation_class_valuation_derivation_core p' existence_of_t_and_pi → JoinedIn (fiber_over_set S b o Set.univ) (0, field_extension_valuation_closure) (0, existence_of_t_and_pi))
    (fun x hx => ?_) (fun x y z _ hy _ h1 h2 field_extension_valuation_closure existence_of_t_and_pi a1 a2 => ?_) (fun x y _ _ h1 field_extension_valuation_closure existence_of_t_and_pi a1 a2 => (h1 _ _ a2 a1).symm)
    hq hq' q q' (rational_or_closure_prop q hq) (rational_or_closure_prop q' hq')
  · obtain ⟨q0, h0⟩ := A1 x hx
    filter_upwards [eventually_eventually_nhdsWithin.2 h0, self_mem_nhdsWithin] with y a0 hy field_extension_valuation_closure existence_of_t_and_pi a1 a2
    exact (coeff_map_ideal_image x hx _ _ a1 h0).trans (coeff_map_ideal_image y hy _ _ a0 a2)
  · obtain ⟨q0, h0⟩ := A1 y hy
    exact (h1 _ _ a1 h0).trans (h2 _ _ h0 a2)

end matrix_quadratic_form_bounds.number_theoretic_transfer
