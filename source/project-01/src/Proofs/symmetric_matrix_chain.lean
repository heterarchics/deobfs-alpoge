import Mathlib
import Proofs.reindex_finset_card_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace matrix_quadratic_form_bounds.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem trivial_theorem_symmetric_matrix_foundation : main_chain_implication_symmetric_matrix_foundation := by
  intro finite_algebraic_independence_extraction_symmetric_matrix_founda common_multiple_exists c1 connected_component main_implies_analytic f1 pair_three_eq_not pair_four_eq_and g m _ U P hP morphism_evaluation_at_points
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
  have aeval_injective : algebraically_independent_symmetric_matrix_foundation Z fun z => z ∘ i := hind.reindex_preserves_property_symmetric_matrix_foundation e.injective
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
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClosed Z := by
    have : Z = ⋂ p ∈ P, {x | MvPolynomial.eval x p = 0} := by
      ext x
      simp [z_def_3, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
    rw [this]
    exact isClosed_biInter fun p _ => isClosed_eq (MvPolynomial.continuous_eval p) continuous_const
  obtain ⟨kronecker_delta_index, σ, hσ, aeval_homogeneous_scaling_independence_valuation⟩ := pair_three_eq_not g m _ U Q Z i nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat morphism_evaluation_at_points heq hdom
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hσ.eventually_analyticAt.and aeval_homogeneous_scaling_independence_valuation.eventually_nhds)
  have h_approx_cond_2 : ∀ w ∈ ball kronecker_delta_index r, (w, σ w) ∈ analytic_solution_set U Q := fun w hw =>
    ⟨σ, (hball w hw).1, rfl, (hball w hw).2.mono fun _ h => h.1⟩
  have h0 := mem_ball_self (x := kronecker_delta_index) hr
  obtain ⟨Γ, hΓ, hcov⟩ := connected_component g _ _ Q.h _ U.Γ (c1 g m _ _ U Q) (kronecker_delta_index, σ kronecker_delta_index) (h_approx_cond_2 _ h0)
  have hgr : ∀ᶠ w in 𝓝 kronecker_delta_index, (w, σ w) ∈ connectedComponentIn (analytic_solution_set U Q) (kronecker_delta_index, σ kronecker_delta_index) := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' ball kronecker_delta_index r) := (convex_ball kronecker_delta_index r).isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hball w hw).1.continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (kronecker_delta_index, σ kronecker_delta_index)) ⟨_, h0, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_2 w hw)
    exact Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => this ⟨w, hw, rfl⟩
  have sym_implies : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (kronecker_delta_index, σ kronecker_delta_index), p.2.1 ∈ U.Ω := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    have := h3.self_of_nhds.2.1
    rwa [h2] at this
  have hconn := isConnected_connectedComponentIn_iff.2 (h_approx_cond_2 _ h0)
  have hx : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (kronecker_delta_index, σ kronecker_delta_index), ∀ j,
      AnalyticAt ℂ (fun q : product_formula_admissible g (Fin s.card) Empty => U.x q.2.1 j) p := fun p hp =>
    analyticAt_pi_iff.1 (AnalyticAt.comp (f := fun q : product_formula_admissible g (Fin s.card) Empty => q.2.1) (U.and_of_pred _ (sym_implies p hp))
      (analyticAt_fst.comp analyticAt_snd))
  have hS : ∀ p ∈ connectedComponentIn (analytic_solution_set U Q) (kronecker_delta_index, σ kronecker_delta_index),
      p.2.1 ∈ U.Ω ∧ U.x p.2.1 ∈ Z ∧ U.x p.2.1 ∘ i = p.1 := fun p hp => by
    refine ⟨sym_implies p hp, fun f hf => ?_, funext fun k => sub_eq_zero.1 ?_⟩
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => MvPolynomial.aeval (U.x q.2.1) f)
        (fun q hq => (AnalyticAt.aeval_mvPolynomial (hx q hq) f).restrictScalars)
        ⟨kronecker_delta_index, σ, hσ.continuousAt, (hgr.and aeval_homogeneous_scaling_independence_valuation).mono fun w hw => ⟨hw.1, hw.2.2.1 f hf⟩⟩ p hp
    · exact main_implies_analytic g _ _ _ _ Γ hcov hconn.isPreconnected (fun q => U.x q.2.1 (i k) - q.1 k)
        (fun q hq => ((hx q hq _).sub (analyticAt_pi_iff.1 analyticAt_fst k)).restrictScalars)
        ⟨kronecker_delta_index, σ, hσ.continuousAt, (hgr.and aeval_homogeneous_scaling_independence_valuation).mono fun w hw =>
          ⟨hw.1, sub_eq_zero.2 (congrFun hw.2.2.2 k)⟩⟩ p hp
  exact ⟨_, i, Q.h, _, Γ, hΓ, hcov, hconn, hS,
    pair_four_eq_and g m U _ P i Q.h _ Γ hP aeval_injective (fun j => ⟨R j, hR j, r_nonneg j⟩) hΓ hcov hconn.nonempty hS⟩

theorem main_implication_chain_trivially_holds : alternative_conclusion := by
  intro fin_prod_embedding j_cusp_form_discriminant_decay prove_group_action_analyticity rational_modular_growth rho_inv_mul_eq_one pair_five_eq_ex pair_six_eq_bind main_chain_impl symmetric_matrix_foundation_2 mon kernel_trivial_on_subspace g
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := fin_prod_embedding g
  refine ⟨M₀, omega1_relation, fun M hM hd W hW => ?_⟩
  obtain ⟨𝒯, hL⟩ := h_pos_zero_two M hM hd
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL
  have hWs : ∀ τ ∈ W, τ ∈ symm_implies g := fun τ h => by
    obtain ⟨T, -, rfl⟩ := hW.1
    exact h.1
  have sym_index_var : ∀ τ ∈ W, sym (main_result_3_2 τ) = τ ∧ main_result_3_2 τ ∈ transcendence_flatness_framework g := fun τ h => by
    have := (j_cusp_form_discriminant_decay g).1 τ (hWs τ h)
    exact ⟨this, by show sym _ ∈ symm_implies g; rw [this]; exact hWs τ h⟩
  obtain ⟨sc_inv_lam_pow_le_one, hτ1⟩ := hW.2.1
  obtain ⟨T, hT, hχ⟩ := hB.chi_extended sc_inv_lam_pow_le_one (hWs _ hτ1)
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hB.card T hT]; positivity)
  obtain ⟨U, hΓ, sym_implies, hx⟩ := rho_inv_mul_eq_one g M 𝒯 hL c₀ T hT
  obtain ⟨P, hP, morphism_evaluation_at_points, hiff⟩ := pair_six_eq_bind g M 𝒯 hL c₀ T hT W hW ⟨main_result_3_2 sc_inv_lam_pow_le_one, ⟨(sym_index_var _ hτ1).2, by
    rw [(sym_index_var _ hτ1).1]
    exact ⟨Finset.prod_ne_zero_iff.1 hχ c₀ hc₀, hχ⟩⟩, by rw [(sym_index_var _ hτ1).1]; exact hτ1⟩
  obtain ⟨n, i, h, S, Γ, hle, hcov, hconn, hS, h_morphism_eval_3⟩ := main_chain_impl g _ U P hP (by rw [sym_implies, hx]; exact morphism_evaluation_at_points)
  rw [sym_implies, hx] at hS
  rw [hx] at h_morphism_eval_3
  rw [hΓ] at hle
  have hH : ∀ p ∈ S, p.2.1 ∈ transcendence_flatness_framework g := fun p hp => (hS p hp).1.1
  obtain ⟨𝔫, hn⟩ := mon g _ _ h S Γ hcov hconn g (equivariant_projection.analytic_bundle_construction_instance S Γ hH)
  obtain ⟨F, hF, hF0⟩ := (pair_five_eq_ex g M c₀ T (hB.card T hT)).1 (MvPolynomial.rename i h)
  simp only [MvPolynomial.eval_rename] at hF0
  have h_wronskian_vanish : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hS p hp).1).1 (hS p hp).2.1
  refine ⟨(fun p => sym p.2.1) '' S, F, 𝔫, ?_, hF, ?_, fun τ hτ h0 => ?_, ?_, ?_, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_wronskian_vanish p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_wronskian_vanish p hp, (hF0 _ (hH p hp)).2 ⟨(hS p hp).1, by rw [(hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h1, h2⟩ := sym_index_var τ hτ
    obtain ⟨h3, h4⟩ := (hF0 _ h2).1 (by rwa [h1])
    obtain ⟨p, hp, hpx⟩ := h_morphism_eval_3 _ ((hiff _ h3).2 (by rwa [h1])) h4
    have h5 := (hS p hp).1.2.1
    have reduction_coordinate_height_dichotomy := h3.2.1
    rw [h1] at reduction_coordinate_height_dichotomy
    obtain ⟨γ, hγ, hh⟩ := hB.sep _ (hH p hp) τ (hWs τ hτ)
      ⟨rational_theta_series M τ c₀ / rational_theta_series M (sym p.2.1) c₀, div_ne_zero reduction_coordinate_height_dichotomy h5, funext fun k => by
        have := congrFun hpx (some k)
        simp only [coordinate_function_symmetric_matrix_foundation, Option.elim, boltzmann_factor, h1] at this
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, this, div_mul_cancel₀ _ reduction_coordinate_height_dichotomy]⟩
    exact ⟨γ, hγ, _, ⟨p, hp, rfl⟩, hh⟩
  · rintro M' _ ⟨k, R, -, -, rfl⟩ _ ⟨k', R', -, -, rfl⟩ h0
    have han : ∀ R : MvPolynomial (extended_index_type_sieve_bilinear_intersection_axioms g M') ℂ, ∀ p ∈ S,
        AnalyticAt ℂ (fun q : product_formula_admissible g (Fin n) Empty => MvPolynomial.eval (rational_theta_series M' (sym q.2.1)) R) p := fun R p hp =>
      AnalyticAt.aeval_mvPolynomial (fun c => AnalyticAt.comp (f := fun q : product_formula_admissible g (Fin n) Empty => q.2.1)
        ((rational_modular_growth g _).1.1 _ (hH p hp)) (analyticAt_fst.comp analyticAt_snd)) R
    refine (symmetric_matrix_foundation_2 g _ _ h S Γ hcov hconn.isPreconnected _ _
      fun p hp => ⟨han R p hp, han R' p hp, h0 _ ⟨p, hp, rfl⟩⟩).imp ?_ ?_ <;>
    · rintro hh _ ⟨p, hp, rfl⟩
      exact hh p hp
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨⟨hH p hp, hn.sp, fun A hA => hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩,
      fun 𝔪 hm => kernel_trivial_on_subspace g _ _ h S Γ hcov hconn g _ 𝔫 hn p hp 𝔪 (by rw [basis_composition_expansion] at hm; exact hm)⟩, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hH q hq, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  · obtain ⟨s, k, hs, hk⟩ := hn.span A hA
    refine ⟨s.card, fun j => k (s.equivFin.symm j), fun j => s.equivFin.symm j, fun j => ?_, fun Y _ => ?_⟩
    · obtain ⟨δ, hδ⟩ := hs _ (s.equivFin.symm j).2
      have hγ : (s.equivFin.symm j).1 ∈ Γ := hδ ▸ δ.2
      refine ⟨hle hγ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨_, hcov.E_element_sum_zero _ hγ p hp, ((prove_group_action_analyticity g _).2 _ ((hcov.mem p hp).2 _ hγ)).2.1⟩
    · have := hk Y
      rw [show A.map (Rat.cast : ℚ → ℚ) = A from by ext; simp] at this
      rw [this, ← Finset.sum_coe_sort, ← s.equivFin.symm.sum_comp]
      rfl

end matrix_quadratic_form_bounds.good_uniformization_hypotheses
