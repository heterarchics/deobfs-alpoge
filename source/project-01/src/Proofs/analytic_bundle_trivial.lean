import Mathlib
import Proofs.analytic_ode_continuation
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem main_implication_chain_two_trivial : main_implication_chain_two_group_action_analytic_solution := by
  intro c1 connected_component main_hypotheses_a_2 main_hypotheses_chain_one_2 box_power box_scalar_multiple hypothesis_for_derivative_vanishing_2 norm_slice_decomp_2 t1 g m d1 d2 _ _ _ _ _ U v1 C α ρ a hP X
  obtain ⟨han, det_bound_divisibility, house_one_le_one_house_function_and_theta_polynomials, det_bound_2, h_dual_result⟩ := main_hypotheses_chain_one_2 g m d1 d2 U v1 C α ρ a X
  have reduction_coordinate_height_dichotomy := main_hypotheses_a_2 g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨primrec_snd_unpair, hu2, hsum, homogeneous_submodule, hmem⟩ := box_power (d1 ⊕ d2) (dimension_type g) X.c a X.Δ X.D X.restrict_analytic_to_real_segment han det_bound_divisibility house_one_le_one_house_function_and_theta_polynomials det_bound_2
  have hw0 : a primrec_snd_unpair ∈ X.D := X.restrict_analytic_to_real_segment.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a primrec_snd_unpair), w ∈ X.D := X.restrict_analytic_to_real_segment.h_domain_open.mem_nhds hw0
  have h_def_eq := box_scalar_multiple (d1 ⊕ d2) (dimension_type g) X.c X.D _ X.restrict_analytic_to_real_segment.h_domain_open X.restrict_analytic_to_real_segment.conv han det_bound_divisibility hmem ⟨a primrec_snd_unpair, hw0, house_one_le_one_house_function_and_theta_polynomials primrec_snd_unpair hu2⟩
  let σ : (d1 ⊕ d2 → ℂ) → approximation_structure_probabilistic_independence_bounds g (dimension_type g × dimension_type g) := fun w => (X.s w, fun e => X.block_map w e.1 e.2)
  have hσ : ∀ w ∈ X.D, AnalyticAt ℂ σ w := fun w hw =>
    (X.integer_nullstellensatz_bound w hw).prod (analyticAt_pi_iff.2 fun e => X.uniform_circle_measure e.1 e.2 w hw)
  have h_solution_exists : ∀ w ∈ X.D, relation_system_structure U X.Q w (σ w) := fun w hw =>
    ⟨(X.homogeneous_ideal_generation w hw).1, C.sub (X.eventually_finite_set_in_reduction w hw).1, fun j => by
      have := (X.homogeneous_ideal_generation w hw).2 j
      rw [← (reduction_coordinate_height_dichotomy w hw).1] at this
      exact this⟩
  have h_approx_cond_2 : ∀ w ∈ X.D, (w, σ w) ∈ analytic_solution_set U X.Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (X.restrict_analytic_to_real_segment.h_domain_open.mem_nhds hw) h_solution_exists⟩
  obtain ⟨Γ, hΓ, hcov⟩ := connected_component g _ _ X.Q.h _ U.Γ (c1 g m _ _ U X.Q) (a primrec_snd_unpair, σ (a primrec_snd_unpair)) (h_approx_cond_2 _ hw0)
  have hgr : ∀ w ∈ X.D, (w, σ w) ∈ connectedComponentIn (analytic_solution_set U X.Q) (a primrec_snd_unpair, σ (a primrec_snd_unpair)) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' X.D) := X.restrict_analytic_to_real_segment.conv.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a primrec_snd_unpair, σ (a primrec_snd_unpair))) ⟨_, hw0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_2 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have sym_implies : ∀ p ∈ connectedComponentIn (analytic_solution_set U X.Q) (a primrec_snd_unpair, σ (a primrec_snd_unpair)), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_approx_cond_2 _ hw0)
  have hg0 : matrix_analytic_on ℂ X.block_map {a primrec_snd_unpair} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.uniform_circle_measure i j _ hw0
  have ratio_le_sum_cross : ∀ i : d2, ev (sym (α primrec_snd_unpair)) (sigma_ratio X.c (.inr i) (a primrec_snd_unpair)) = 0 := fun i => by
    have hz := (reduction_coordinate_height_dichotomy _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_dual_result _ hw0 _ hz.2, ← (X.val primrec_snd_unpair hu2).1]
    exact hypothesis_for_derivative_vanishing_2 g _ X.block_map X.σ _ _ hg0 (X.analytic_on_domain_2 _ hw0) (hD.mono fun w hw => (reduction_coordinate_height_dichotomy w hw).2.1) (X.eventually_finite_set_in_reduction _ hw0).2.1 hz.1
  obtain ⟨E, hE, aeval_homogeneous_scaling_independence_valuation⟩ := norm_slice_decomp_2 g d1 d2 (sym (α primrec_snd_unpair)) (fun i => sigma_ratio X.c i (a primrec_snd_unpair))
    (fun i => deriv (fun t => a t i) primrec_snd_unpair) ratio_le_sum_cross hsum (X.eval_sum_elim_poly primrec_snd_unpair hu2)
  refine ⟨primrec_snd_unpair, hu2, _, Γ, _, E, hΓ, hcov, hconn, sym_implies, fun w hw => ⟨hgr w hw, hmem w hw⟩, rfl, homogeneous_submodule, ?_, hE, aeval_homogeneous_scaling_independence_valuation⟩
  exact t1 g m _ U v1 C X.Q.h _ Γ _ X.s X.block_map (a primrec_snd_unpair) hcov hconn.isPreconnected hΓ sym_implies (X.integer_nullstellensatz_bound _ hw0).continuousAt hg0
    (by rw [X.exponential_weight_set primrec_snd_unpair hu2]; exact (X.val primrec_snd_unpair hu2).2.2)
    (hD.mono fun w hw => ⟨hgr w hw, (X.eventually_finite_set_in_reduction w hw).1, h_def_eq w hw⟩)

def equivariant_projection.analytic_bundle_construction_instance {g : ℕ} {d e : Type} [Fintype d] [Fintype e] (S : Set (product_formula_admissible g d e)) (Γ : Subgroup (multiplicative_submultiplicative g))
    (h : ∀ p ∈ S, p.2.1 ∈ transcendence_flatness_framework g) : equivariant_projection S Γ g where
  pr := id
  π := Γ.subtype
  and_of_pred := fun p hp => ⟨analyticAt_id, h p hp⟩
  r_equivariance_under_sl2z := fun _ _ _ => rfl

theorem main_composite_hypothesis_bundle_trivial : main_composite_hypothesis_bundle := by
  intro aeval_ring_hom_transcendence_composite_result core mon lie_subalg_existence nilpotency_transfer a3 dim_bound_implication_2 t2 g m d1 d2 _ _ _ U v1 C α ρ a hU hP X
  classical
  obtain ⟨primrec_snd_unpair, hu2, S, Γ, 𝔥, E, -, hcov, hconn, sym_implies, hgr, -, homogeneous_submodule, row_op_closed, hE, aeval_homogeneous_scaling_independence_valuation⟩ :=
    core g m d1 d2 U v1 C α ρ a hP X
  obtain ⟨𝔫, hn⟩ := mon g _ _ _ S Γ hcov hconn g (equivariant_projection.analytic_bundle_construction_instance S Γ fun p hp => hU (sym_implies p hp))
  have opaque_X_property_from_group_data : ∀ u ∈ X.Δ, α u ∈ (fun p : product_formula_admissible g (d1 ⊕ d2) (dimension_type g × dimension_type g) =>
      (equivariant_projection.analytic_bundle_construction_instance S Γ fun p hp => hU (sym_implies p hp)).pr p.2.1) '' S := fun u hu =>
    ⟨_, (hgr _ (X.restrict_analytic_to_real_segment.maps hu)).1, X.exponential_weight_set u hu⟩
  have hH : sym (α primrec_snd_unpair) ∈ symm_implies g := hU (C.sub (hP.mem (X.sub hu2)))
  refine ⟨primrec_snd_unpair, X.sub hu2, 𝔫, hn.sp, hn.normal _ (opaque_X_property_from_group_data _ hu2), ?_, ?_⟩
  · exact Filter.mem_of_superset (X.restrict_analytic_to_real_segment.isOpen.mem_nhds hu2) fun u hu => hn.diff _ (opaque_X_property_from_group_data u hu) _ (opaque_X_property_from_group_data _ hu2)
  · have hr : (equivariant_projection.analytic_bundle_construction_instance S Γ fun p hp => hU (sym_implies p hp)).π.range = Γ := Subgroup.range_subtype Γ
    have h2 := t2 g Γ 𝔥 (𝔫 : Set (real_matrix g ℚ)) homogeneous_submodule
      (fun γ hγ b hb => row_op_closed γ hγ 𝔥 b homogeneous_submodule fun c hc => by
        have := 𝔥.neg_mem (hb c hc)
        rwa [neg_sub] at this)
      (fun c hc => ((lie_subalg_existence g Γ).2 c (hr ▸ hn.span c hc)).2)
    have h3 := a3 g (upper_to_real_block (α primrec_snd_unpair)) _ (aeval_ring_hom_transcendence_composite_result g _ hH).2.1 ((nilpotency_transfer g 𝔫).2 hn.sp) (nilpotency_transfer g 𝔫).1 (hn.normal _ (opaque_X_property_from_group_data _ hu2))
    have h4 := dim_bound_implication_2 g _ hH (real_span_of_rational_set (𝔫 : Set (real_matrix g ℚ)) ⊓ pp (upper_to_real_block (α primrec_snd_unpair))) E inf_le_right
      (fun c hc => aeval_homogeneous_scaling_independence_valuation _ (h2 c (h3 hc)))
    omega

theorem alternative_composite_hypothesis_bundle_trivial : alternative_composite_hypothesis_bundle := by
  intro nilpotency_transfer triple_product_cubic_bound blowup_nonempty base_hypotheses_2 bound_on_bind_one_pow_height_bound_parameters symplectic_action_implies_matrix_en g m _ U α C hU hα hnc
  obtain ⟨s, t, ρ, a, hP, hind⟩ := triple_product_cubic_bound g m U α C hα hnc
  obtain ⟨R⟩ := blowup_nonempty g m s t U _ C α ρ a hP
  obtain ⟨X⟩ := base_hypotheses_2 g m s t U _ C α ρ a hP R
  obtain ⟨primrec_snd_unpair, hu2, 𝔫, homogeneous_submodule_as_span, h_dom, aeval_homogeneous_scaling_independence_valuation, hdim⟩ := symplectic_action_implies_matrix_en g m s t U _ C α ρ a hU hP X
  have h := bound_on_bind_one_pow_height_bound_parameters g α (ball 0 ρ) _ (convex_ball 0 ρ).isPreconnected hP.analytic_on_ball (fun u hu => hU (C.sub (hP.mem hu)))
    primrec_snd_unpair hu2 h_dom (nilpotency_transfer g 𝔫).1 aeval_homogeneous_scaling_independence_valuation
  have h0 := h 0 (mem_ball_self hP.pos)
  refine ⟨𝔫, homogeneous_submodule_as_span, h0.1, ?_, s, hind, ?_⟩
  · refine Filter.mem_of_superset (ball_mem_nhds 0 hP.pos) fun u hu => ?_
    have := Submodule.sub_mem _ (h u hu).2.1 h0.2.1
    rwa [sub_sub_sub_cancel_right] at this
  · rw [h0.2.2]
    simpa using hdim

theorem analytic_continuation_implies_property_trivial : analytic_continuation_implies_height_additivity := by
  intro aeval_ring_hom_transcendence_composite_result h_main_implication pair_five_eq_inv nonvanishing_bound_abc preserves_structure_2 lie_subalg_existence g d e _ _ h S Γ hcov hconn g' X
  set T := (fun p : product_formula_admissible g d e => X.pr p.2.1) '' S with hT
  let A : Set (real_matrix g' ℚ) := {b | ∃ v ∈ T, ∃ v' ∈ T, ∃ l : ℝ →ₗ[ℚ] ℚ, b = (upper_to_real_block v - upper_to_real_block v').map l}
  obtain ⟨⟨L, hL⟩, group_morphism_eq_of_hom_eq⟩ := lie_subalg_existence g' X.π.range
  have hle : LieSubalgebra.lieSpan ℚ (real_matrix g' ℚ) A ≤ L := by
    rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨_, ⟨q, hq, rfl⟩, _, ⟨q', hq', rfl⟩, l, rfl⟩
    refine (hL _).2 ⟨(preserves_structure_2 g' X.π.range _ l).2 ?_, (preserves_structure_2 g' X.π.range _ l).1 (pair_five_eq_inv g d e h S Γ hcov hconn g' X q hq q' hq')⟩
    have h1 : anti_commuting_with_J (upper_to_real_block (X.pr q.2.1)) := (aeval_ring_hom_transcendence_composite_result g' _ (X.and_of_pred q hq).2).2.1.2.1
    have h2 : anti_commuting_with_J (upper_to_real_block (X.pr q'.2.1)) := (aeval_ring_hom_transcendence_composite_result g' _ (X.and_of_pred q' hq').2).2.1.2.1
    unfold anti_commuting_with_J at h1 h2 ⊢
    rw [transpose_sub, sub_mul, mul_sub, sub_add_sub_comm, h1, h2, sub_zero]
  have hdiff : ∀ v ∈ T, ∀ v' ∈ T,
      upper_to_real_block v - upper_to_real_block v' ∈ real_span_of_rational_set (LieSubalgebra.lieSpan ℚ (real_matrix g' ℚ) A : Set (real_matrix g' ℚ)) := fun v ratio_le_sum_cross v' hv' =>
    (nonvanishing_bound_abc g' _ _).2 fun l => Submodule.subset_span (LieSubalgebra.subset_lieSpan ⟨v, ratio_le_sum_cross, v', hv', l, rfl⟩)
  refine ⟨LieSubalgebra.lieSpan ℚ (real_matrix g' ℚ) A, fun b hb => ((hL b).1 (hle hb)).1, hdiff, fun 𝔪 hm => ?_, ?_,
    fun b hb => ((hL b).1 (hle hb)).2⟩
  · rw [LieSubalgebra.lieSpan_le]
    rintro _ ⟨v, ratio_le_sum_cross, v', hv', l, rfl⟩
    have := (nonvanishing_bound_abc g' _ _).1 (hm v ratio_le_sum_cross v' hv') l
    exact (Submodule.span_le (p := 𝔪.toSubmodule)).2 (fun _ hx => hx) this
  · rintro _ ⟨q, hq, rfl⟩ b hb
    induction hb using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      obtain ⟨s, k, hs, hk⟩ := (group_morphism_eq_of_hom_eq c ((hL c).1 (hle hc)).2).1
      have := hk (upper_to_real_block (X.pr q.2.1))
      rw [← neg_sub, this]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun γ hγ => Submodule.smul_mem _ _ ?_)
      obtain ⟨δ, rfl⟩ := hs γ hγ
      rw [← ((h_main_implication g').2.2 _).2 _ (X.and_of_pred q hq).2, ← X.r_equivariance_under_sl2z δ q hq]
      exact hdiff _ ⟨_, hcov.E_element_sum_zero δ.1 δ.2 q hq, rfl⟩ _ ⟨q, hq, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ hx hy
    | smul t x _ hx =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
      exact Submodule.smul_mem _ _ hx

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
