import Mathlib
import Proofs.reindex_finset_card_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem trivial_theorem_symmetric_matrix_foundation : main_chain_implication_symmetric_matrix_foundation := by
  intro finite_algebraic_independence_extraction_symmetric_matrix_founda common_multiple_exists c1 connected_component main_implies_analytic f1 l_fixes_vector_c bracket_mul_vec_commute_phi g m _ U P hP one_point_weighted_sum_probabilistic_independence_bounds
  set Z := MvPolynomial.zeroLocus ℂ P with z_def_3
  have h_homogeneous_in_set : MvPolynomial.vanishingIdeal ℂ Z = P := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus P
  have kernel_nonzero : Z.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    rw [h, MvPolynomial.vanishingIdeal_empty] at h_homogeneous_in_set
    exact hP.ne_top h_homogeneous_in_set.symm
  obtain ⟨s, hind, halg⟩ := (finite_algebraic_independence_extraction_symmetric_matrix_founda _ m Z id).1 kernel_nonzero
  let e := s.equivFin.symm
  let i : Fin s.card → m := fun k => (e k).1
  have aeval_injective : algebraically_independent_symmetric_matrix_foundation Z fun z => z ∘ i := hind.zmod_linear_equiv_from_u e.injective
  have h_algebraic_independence : ∀ j, algebraic_dependence_symmetric_matrix_foundation Z (fun z => z ∘ i) fun z => z j := fun j =>
    algebraic_dependence_symmetric_matrix_foundation.reindex_pullback_property e.symm.injective (by simpa [i] using halg j)
  choose R hR r_nonneg using h_algebraic_independence
  obtain ⟨Q, hQ⟩ := common_multiple_exists (Fin s.card) (m ⊕ Empty) (Sum.elim R Empty.elim) (by
    rintro (j | j)
    exacts [hR j, j.elim])
  have heq : ∀ z ∈ Z, ∀ j, eval_mod_p (Q.P (.inl j)) (z ∘ i) (z j) = 0 := fun z hz j => by
    obtain ⟨n, hn, c, hc⟩ := hQ (.inl j)
    have h1 := congrArg (fun A => eval_mod_p A (z ∘ i) (z j)) hc
    have h2 := r_nonneg j z hz
    simp only [eval_mod_p, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul,
      Sum.elim_inl] at h1 h2 ⊢
    rw [h2, zero_mul] at h1
    exact pow_eq_zero_iff hn.ne' |>.1 h1
  have hdom := f1 m _ Z i ⟨fun j => Q.P (.inl j), Q.h, Q.ne, fun j => Q.lc _, fun j => Q.sep _⟩ aeval_injective heq
  rw [h_homogeneous_in_set] at hdom
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [z_def_3, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨w_is_grade_zero, σ, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := l_fixes_vector_c g m _ U Q Z i nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation one_point_weighted_sum_probabilistic_independence_bounds heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and homogeneous_form_eval_diophantine_approximation_main_2.eventually_nhds)
  have h_approx_cond_3 : ∀ w ∈ ball w_is_grade_zero r, (w, σ w) ∈ analytic_solution_set U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := w_is_grade_zero) hr
  obtain ⟨Γ, hΓ, hcov⟩ := connected_component g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (w_is_grade_zero, σ w_is_grade_zero) (h_approx_cond_3 _ h0)
  have hgr : ∀ᶠ w in 𝓝 w_is_grade_zero, (w, σ w) ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball w_is_grade_zero r) := (convex_ball w_is_grade_zero r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (w_is_grade_zero, σ w_is_grade_zero)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_3 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have sym_implies : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_approx_cond_3 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero), ∀ j,
      AnalyticAt ℂ (fun q : full_point g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : full_point g (Fin s.card) Empty => q.2.1) (U.analytic _ (sym_implies p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (w_is_grade_zero, σ w_is_grade_zero),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨sym_implies p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨w_is_grade_zero, σ, hσ.continuousAt, (hgr.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨w_is_grade_zero, σ, hσ.continuousAt, (hgr.and homogeneous_form_eval_diophantine_approximation_main_2).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    bracket_mul_vec_commute_phi g m U _ P i Q.h _ Γ hP aeval_injective (fun j => ⟨R j, hR j, r_nonneg j⟩) hΓ hcov hconn.nonempty hS⟩

theorem main_implication_chain_trivially_holds : alternative_conclusion := by
  intro compatible_structure_canonical_family delta_eq_difference prove_group_action_analyticity rational_modular_growth double_poly_map bracket_c_a_zero G_property_6 main_chain_impl symmetric_matrix_foundation_2 mon exists_intermediate_set g
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := compatible_structure_canonical_family g
  refine ⟨M₀, omega1_relation, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_pos_zero_two M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ symm_implies g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have sym_index_var : ∀ τ ∈ W, sym (restrict_upper τ) = τ ∧ restrict_upper τ ∈ transcendence_flatness_framework g := fun τ h => by
    have := (delta_eq_difference g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ symm_implies g; rw [this]; exact hWs τ h⟩
  obtain ⟨sc_inv_lam_pow_le_one, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.Z_F_family sc_inv_lam_pow_le_one (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, sym_implies, hx⟩ := double_poly_map g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, one_point_weighted_sum_probabilistic_independence_bounds, hiff⟩ := G_property_6 g M 𝒯 hL c₀ T hT W hW ⟨restrict_upper sc_inv_lam_pow_le_one, ⟨(sym_index_var _ hτ1).2, by
    rw [(sym_index_var _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(sym_index_var _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, h_morphism_eval_4⟩ := main_chain_impl g _ U P hP (by rw [sym_implies, hx]; exact one_point_weighted_sum_probabilistic_independence_bounds)
  rw [sym_implies, hx] at hS
  rw [hx] at h_morphism_eval_4
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ transcendence_flatness_framework g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (equivariant_projection.analytic_bundle_construction_instance S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (bracket_c_a_zero g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have h_wronskian_vanish : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_wronskian_vanish p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_wronskian_vanish p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := sym_index_var τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := h_morphism_eval_4 _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have reduction_coordinate_height_dichotomy := h3.2.1
    rw [h1] at reduction_coordinate_height_dichotomy
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨rational_theta_series M τ c₀ / rational_theta_series M (sym p.2.1) c₀, div_ne_zero reduction_coordinate_height_dichotomy h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [coordinate_function_symmetric_matrix_foundation, Option.elim, growth_factor_growth_sequence_moments, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ reduction_coordinate_height_dichotomy]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (separating_model_data g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : full_point g (Fin n) Empty => MvPolynomial.eval (rational_theta_series M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : full_point g (Fin n) Empty => q.2.1)
        ((rational_modular_growth g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (symmetric_matrix_foundation_2 g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => exists_intermediate_set g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [basis_composition_equals_pp_of_projection] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.u_range_countable _ hγ p hp, ((prove_group_action_analyticity g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
