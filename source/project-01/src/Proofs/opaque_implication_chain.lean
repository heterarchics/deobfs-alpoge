import Proofs.covering_structure_spectral
import Proofs.inner_product_projection
set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology Set
open Matrix hiding vec
open scoped ContDiff ComplexOrder
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic

open inner_product_projection_analysis in
theorem implication_chain_9 : base_hypotheses_spectral_sl2_analytic_2 → local_chart_extension_property := by
  intro o n N k d a b J _ U G Z ε fg_implies_finite_span pj s hs
  have fl := o.zero_not_in_domain_I
  have ge := o.valuation_shifted_count
  have gc := o.place_wise_height_bound
  have r_log_bound := o.growth_bounds_and_analytic_tools
  have nb := o.affine_map_intertwining
  classical
  have key := lifted_data fl ge gc r_log_bound fg_implies_finite_span pj hs
  have base_u_squared := fg_implies_finite_span.isOpen.mem_nhds hs
  obtain ⟨δ, δ0, ev⟩ := nb (Fin N → Fin N → ℂ) (E k) (fun t => range (ε t)) (root_coefficient_relations (G s)) s
    (isCompact_range (pj s hs).lines.1.continuous) (fun A h_a_b_prop h => by
      filter_upwards [base_u_squared, projection_image_open_perturbation fg_implies_finite_span hs A h_a_b_prop fun x m => h ((pj s hs).lines.2.ge ⟨x, m, rfl⟩)] with t trans_basis_subset ht z m
      obtain ⟨x, m', rfl⟩ := (pj t trans_basis_subset).lines.2.le m
      exact ht x m') (by rintro _ ⟨x, rfl⟩; exact (key x).1)
  choose D O c₀ c φ P h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 using fun x => (key x).2 δ δ0
  have galois_topology_filter : ∀ x₀ x t, x ∈ (c₀ x₀).source → (c₀ x₀ x, t) ∈ D x₀ →
      ∀ᶠ q : E k × (Z s).M in 𝓝 (t, x), q.2 ∈ (c₀ x₀).source ∧ (c₀ x₀ q.2, q.1) ∈ D x₀ := fun x₀ x t m m' =>
    (continuousAt_snd.eventually ((c₀ x₀).open_source.eventually_mem m)).and
      (((((c₀ x₀).continuousAt m).comp_of_eq (continuousAt_snd (p := (t, x))) rfl).prodMk continuousAt_fst).eventually
        ((h1 x₀).eventually_mem m'))
  obtain ⟨W, hW, h_theta_product_2, sigma_mem_W_iff⟩ := mem_nhds_iff.1 (ev.and (((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually
    (P := fun t x => ∃ x₀, x ∈ (c₀ x₀).source ∧ (c₀ x₀ x, t) ∈ D x₀)
      fun x _ => (galois_topology_filter x x s (h2 x) (h3 x)).mono fun _ m => ⟨x, m⟩).and base_u_squared))
  choose e he using fun t : W => inner_product_projection_analysis.lift_equiv_unique _ (inner_product_projection_analysis.pull (pj t (hW t.2).2.2).lines.1.injective (hW t.2).1.1)
    (inner_product_projection_analysis.pull (ρ := fun z x => dist (α := Fin N → Fin N → ℂ) x z < δ ∧ root_coefficient_relations (G s) x z) (pj s hs).lines.1.injective (hW t.2).1.2)
  have bound_card_product_function_space : ∀ t, Continuous (e t) := fun t => continuous_iff_continuousAt.2 fun x => by
    obtain ⟨x₀, m, m'⟩ := (hW t.2).2.1 x trivial
    obtain ⟨ht, q, -⟩ := h7 x₀ _ _ m'
    have c1 : ContinuousAt (fun x => φ x₀ (c₀ x₀ x, t.1)) x := ((reduction_coordinate_height_dichotomy x₀).continuousOn.continuousAt ((h1 x₀).mem_nhds m')).comp
      (f := fun x => (c₀ x₀ x, t.1)) (((c₀ x₀).continuousAt m).prodMk continuousAt_const)
    refine (((c x₀ t ht).continuousAt_symm q.2.1).comp (f := fun x => φ x₀ (c₀ x₀ x, t.1)) c1).congr
      (((Continuous.prodMk_right t.1).continuousAt.eventually (galois_topology_filter x₀ x t m m')).mono fun x' r => ?_)
    obtain ⟨_, -, q, -⟩ := h7 x₀ _ _ r.2
    exact (he t _ _ q).symm.trans (congrArg (e t) ((c₀ x₀).left_inv r.1))
  have zeta_norm_bounds : (bound_card_product_function_space ⟨s, sigma_mem_W_iff⟩).homeoOfEquivCompactToT2 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun x => he ⟨s, sigma_mem_W_iff⟩ x x ⟨(dist_self (α := Fin N → Fin N → ℂ) (ε s x)).trans_lt δ0, ?_⟩
    obtain ⟨z, m, r⟩ := (pj s hs).lines.2.le ⟨x, rfl⟩
    show root_coefficient_relations (G s) (ε s x) (ε s x)
    rw [← r]
    refine (kernel_orthogonality_iff (pj s hs).form m.1 m.1).2 fun w _ => ?_
    have := dot_product_self_nonzero m.1
    rw [fisher_metric_coefficient]
    field_simp
    ring
  refine ⟨W, sigma_mem_W_iff, h_theta_product_2, fun t m => (hW m).2.2, fun t => (bound_card_product_function_space t).homeoOfEquivCompactToT2, zeta_norm_bounds, fun x t scaled_product_as_nonneg_real => ?_⟩
  obtain ⟨x₀, m, m'⟩ := (hW scaled_product_as_nonneg_real).2.1 x trivial
  refine ⟨D x₀ ∩ univ ×ˢ W, c₀ x₀, fun t => if h : t.1 ∈ O x₀ then c x₀ t h else chartAt (E n) (e t x), φ x₀, P x₀,
    ⟨(h1 x₀).inter (isOpen_univ.prod h_theta_product_2), fun q r => (h7 x₀ _ _ r.1).elim fun _ v => ⟨v.1.1, r.2.2⟩, h4 x₀, fun t => ?_,
      (reduction_coordinate_height_dichotomy x₀).mono inter_subset_left, fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.1,
      fun q r => (h7 x₀ _ _ r.1).elim fun _ v => v.1.2.2.2, fun t y r => ?_⟩, m, m', trivial, scaled_product_as_nonneg_real⟩
  · split_ifs with h
    exacts [h5 x₀ t h, (Z t).c_prime_is_valid _]
  · obtain ⟨ht, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := h7 x₀ _ _ r.1
    have q : (bound_card_product_function_space t).homeoOfEquivCompactToT2 ((c₀ x₀).symm y) = _ := he t _ _ existence_of_t_and_pi
    simp only [dif_pos ht, q]
    exact ⟨(c x₀ t ht).right_inv field_extension_valuation_closure.2.1, ev_negation_identity⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
