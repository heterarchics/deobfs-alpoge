import Mathlib
import Proofs.main_transcendence_result
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem main_theorem_hypothesis_chain_conclusion_good_uniformization_hypotheses : main_theorem_hypothesis_chain_good_uniformization_hypotheses := by
  intro choice_q_H_pi_bound action_preserves_subspace_and_rank statement_bounded_integer_lifts_and_rational_submodules hypothesis_9 h_submodule_prop h_q_times_h1_exp_le_h1_pi h_truncation_sub cons_vector good graded_alg_hom_iterated _ germ tan least atlas fin noetherian_implies_factorization_opaque h_param_5 finite_gen_alg_trivial noetherian_implies_matrix_connection_opaque matrix_eval_at_one analytic_span_implication_opaque chain_rule_transfer derivation_aeval_chain_rule_adjoin_transcendence_transfer g
  classical
  obtain ⟨M₀, omega1_relation, h_pos_zero_two⟩ := atlas g
  obtain ⟨M₁, hM1, tag_bound⟩ := good g
  refine ⟨M₀ * M₁, Nat.mul_pos omega1_relation hM1, fun M hM hd r => ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := tag_bound M hM ((dvd_mul_left _ _).trans hd)
  have hB := graded_alg_hom_iterated g r M c 𝒯 hG
  choose L _ _ 𝒞 hfin hcov using h_pos_zero_two M hM ((dvd_mul_right _ _).trans hd) r
  suffices key : ∀ c₀ (X : chart_data_structure g r M (L c₀) c₀), ∃ 𝒥 : local_chart_data_theta_series_lie_algebra g r M, 𝒥.good_uniformization_hypotheses ∧ 𝒥.Ω = sym '' X.U.Ω by
    choose 𝒥 h1 h2 using key
    refine ⟨⋃ c₀, 𝒥 c₀ '' 𝒞 c₀, Set.finite_iUnion fun c₀ => (hfin c₀).image _, ?_, fun T hT => ?_⟩
    · rintro _ ⟨_, ⟨c₀, rfl⟩, X, -, rfl⟩
      exact h1 _ _
    · obtain ⟨k, hk⟩ := (hB.off T hT).2 none
      obtain ⟨X, hX, boolean_component_weight⟩ := hcov (none, k) (restrict_upper T) (by show sym _ ∈ extended_siegel_domain g r; rwa [sym_is_symm_inv hT.1])
        (by rwa [sym_is_symm_inv hT.1])
      exact ⟨_, Set.mem_iUnion.2 ⟨_, X, hX, rfl⟩, h2 _ _ ▸ ⟨_, boolean_component_weight, sym_is_symm_inv hT.1⟩⟩
  intro c₀ X
  have hW : ∀ u ∈ X.U.Ω, u ∈ X.C.W := fun u hu => X.full.all.1 ▸ hu
  obtain ⟨𝒢, h𝒢⟩ := (isNoetherianRing_iff_ideal_fg _).1 inferInstance X.P
  choose R hR r_nonneg using X.C.etale_nonvanishing_coefficient
  choose β hβ using X.full.restrict_upper
  obtain ⟨k₀, from_membership, transfer_prop_a, k_at_least_three⟩ := countable_set_in_subfield
    ((⋃ P ∈ 𝒢, Set.range fun m => P.coeff m) ∪ Set.range fun x : Fin X.n × ℕ × _ => ((R x.1).coeff x.2.1).coeff x.2.2)
    ((𝒢.countable_toSet.biUnion fun _ _ => Set.countable_range _).union (Set.countable_range _))
  have ho : ∀ P ∈ 𝒢, Over k₀ P := fun P hP m => k_at_least_three (Or.inl (Set.mem_biUnion hP ⟨m, rfl⟩))
  let e := Fintype.equivFin (Fin X.n ⊕ (topologically_generates (g + r) × topologically_generates (g + r)) ⊕ Unit)
  let Φ : upper_triangle_function (g + r) → Fin X.n ⊕ (topologically_generates (g + r) × topologically_generates (g + r)) ⊕ Unit → ℂ := fun v =>
    Sum.elim (X.U.x v) (Sum.elim (fun q => X.C.tower_fixed_subgroup v q.1 q.2) fun _ => (X.C.tower_fixed_subgroup v).det⁻¹)
  have hΦ : ∀ v ∈ X.U.Ω, ∀ q, AnalyticAt ℂ (fun u => Φ u q) v := by
    rintro v boolean_component_weight (j | q | _)
    exacts [analyticAt_pi_iff.1 (X.U.analytic v boolean_component_weight) j, X.C.matrix_analytic _ _ v boolean_component_weight,
      (analytic_at_matrix_det fun i j => X.C.matrix_analytic i j v boolean_component_weight).inv (X.C.ne _ (hW v boolean_component_weight)).2]
  let 𝒥 : local_chart_data_theta_series_lie_algebra g r M := ⟨_, c₀, sym '' X.U.Ω, fun T => Φ (restrict_upper T) ∘ e.symm, k₀, ⟨from_membership, transfer_prop_a⟩, by
    rintro _ ⟨v, boolean_component_weight, rfl⟩
    have hc : AnalyticAt ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => restrict_upper (of T)) (sym v) :=
      analyticAt_pi_iff.2 fun p => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p.1.2).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => Fin (g + r) → ℂ) p.1.1)).analyticAt _
    refine ⟨X.mu.mem v boolean_component_weight, (X.rat v boolean_component_weight).1, ?_, fun T => Φ (restrict_upper (of T)) ∘ e.symm, analyticAt_pi_iff.2 fun q =>
      AnalyticAt.comp_of_eq (g := fun u => Φ u (e.symm q)) (hΦ v boolean_component_weight _) hc (sym_inv_x v), Eventually.of_forall fun _ => rfl⟩
    have h1 : ∀ᶠ T : triplet_structure (g + r) in 𝓝 (sym v), restrict_upper T ∈ X.U.Ω :=
      hc.continuousAt.eventually (X.U.isOpen.mem_nhds (by show restrict_upper (sym v) ∈ _; rwa [sym_inv_x]))
    exact eventually_nhdsWithin_iff.2 (h1.mono fun T h hT => ⟨_, h, sym_is_symm_inv hT.1⟩)⟩
  refine ⟨𝒥, fun z ξ D K hK hk hz hrel hind => ?_, rfl⟩
  let ν : Fin X.n ⊕ (topologically_generates (g + r) × topologically_generates (g + r)) ⊕ Unit → grid_pair (g + r) ⊕ coefficient_sum_type g r M ⊕ Fin 𝒥.n := fun q => .inr (.inr (e q))
  have hη : ∀ v q, 𝒥.η (sym v) (ν q) = Φ v q := fun v q => by
    show Φ (restrict_upper (sym v)) (e.symm (e q)) = _
    rw [sym_inv_x, e.symm_apply_apply]
  have hdir : ∀ v ∈ X.U.Ω, ∀ Δ q, one_point_from_gamma 𝒥.η (sym v) Δ (ν q) = fderiv ℂ (fun u => Φ u q) v (restrict_upper Δ) := fun v boolean_component_weight Δ q => by
    rw [← directional_deriv_as_complex_deriv (hΦ v boolean_component_weight q).differentiableAt]
    show deriv (fun t : ℂ => Φ (restrict_upper (sym v + t • Δ)) (e.symm (e q))) 0 = _
    rw [e.symm_apply_apply]
  have rel : ∀ P₁ P₂ : MvPolynomial (_ ⊕ _) ℤ, (∀ v ∈ X.U.Ω, ∀ Δ,
      MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (one_point_from_gamma 𝒥.η (sym v) Δ)) P₁ =
        MvPolynomial.aeval (Sum.elim (𝒥.η (sym v)) (one_point_from_gamma 𝒥.η (sym v) Δ)) P₂) → ∀ j,
      MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₁ = MvPolynomial.aeval (Sum.elim ξ fun k => D j (ξ k)) P₂ :=
    fun P₁ P₂ h j => by
      have := hrel (MvPolynomial.map (algebraMap ℤ ℂ) (P₁ - P₂))
        (fun m => by rw [MvPolynomial.coeff_map]; exact intCast_mem _ _) (by
          rintro _ ⟨v, boolean_component_weight, rfl⟩ Δ -
          rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, h v boolean_component_weight Δ, sub_self]) j
      rwa [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, map_sub, sub_eq_zero] at this
  obtain ⟨v, boolean_component_weight, hxv⟩ : (fun j => ξ (ν (.inl j))) ∈ X.U.x '' X.U.Ω := by
    rw [← X.zero_set_periodic_point_existence.2, ← h𝒢, MvPolynomial.zeroLocus_span]
    intro P hP
    have := hrel (MvPolynomial.rename (fun j => Sum.inl (ν (.inl j))) P) (over_preserved_by_rename (ho P hP) fun i j h => by
      simpa [ν] using h) (by
        rintro _ ⟨u, hu, rfl⟩ Δ -
        rw [MvPolynomial.eval_rename]
        have h1 : X.U.x u ∈ MvPolynomial.zeroLocus ℂ X.P := X.zero_set_periodic_point_existence.2 ▸ ⟨u, hu, rfl⟩
        have h2 := h1 P (h𝒢 ▸ Ideal.subset_span hP)
        rw [show X.U.x u = fun j => 𝒥.η (sym u) (ν (.inl j)) from funext fun j => (hη u (.inl j)).symm] at h2
        exact h2) ⟨0, hz⟩
    rw [MvPolynomial.eval_rename] at this
    exact this
  have hx : ∀ j, ξ (ν (.inl j)) = X.U.x v j := fun j => (congrFun hxv j).symm
  have r2 : ∀ k, ξ (.inr (.inl k)) = X.U.x v (X.ι k) := fun k => by
    have := rel (MvPolynomial.X (.inl (.inr (.inl k)))) (MvPolynomial.X (.inl (ν (.inl (X.ι k))))) (fun u hu Δ => by
      simp only [MvPolynomial.aeval_X, Sum.elim_inl, hη]
      exact ((X.rat u hu).2 k).symm) ⟨0, hz⟩
    simpa only [MvPolynomial.aeval_X, Sum.elim_inl, hx] using this
  let y : matrix_over (g + r) ℂ := of fun i j => ξ (ν (.inr (.inl (i, j))))
  have minimum_exponential_sum_implies_zero_derivative : y.det ≠ 0 := by
    have hd : ∀ F : _ ⊕ _ → ℂ, MvPolynomial.aeval F (of fun i j => (MvPolynomial.X (.inl (ν (.inr (.inl (i, j))))) :
        MvPolynomial (_ ⊕ (grid_pair (g + r) ⊕ coefficient_sum_type g r M ⊕ Fin 𝒥.n)) ℤ)).det =
        (of fun i j => F (.inl (ν (.inr (.inl (i, j)))))).det := fun F => by
      rw [AlgHom.map_det]
      congr 1
      ext i j
      simp
    have := rel ((of fun i j => MvPolynomial.X (.inl (ν (.inr (.inl (i, j)))))).det *
      MvPolynomial.X (.inl (ν (.inr (.inr ()))))) 1 (fun u hu Δ => by
        simp only [map_mul, map_one, hd, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        exact mul_inv_cancel₀ (X.C.ne _ (hW u hu)).2) ⟨0, hz⟩
    simp only [map_mul, map_one, hd, Sum.elim_inl] at this
    exact left_ne_zero_of_mul_eq_one this
  have fin24_to_fin4_integer_table : y.toBlocks₁₂ = sym (fun p => ξ (.inl p.1)) * y.toBlocks₂₂ := by
    ext i j
    have := rel (MvPolynomial.X (.inl (ν (.inr (.inl (.inl i, .inr j))))))
      (∑ k, MvPolynomial.X (.inl (.inl (property_R_monotone_with_params i k).1)) * MvPolynomial.X (.inl (ν (.inr (.inl (.inr k, .inr j))))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, hη]
        refine (congrFun (congrFun (X.C.flag u hu) i) j).trans
          (Matrix.mul_apply.trans (Finset.sum_congr rfl fun k _ => ?_))
        rw [sym_apply_via_unordered_pair, ← congrFun (sym_inv_x u) (property_R_monotone_with_params i k)]
        rfl) ⟨0, hz⟩
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl] at this
    simp only [Matrix.mul_apply, sym_apply_via_unordered_pair]
    exact this
  have etale_lifting_2 : ∀ j, y.map (D j) = y * ∑ k, D j (X.U.x v (X.C.f k)) • X.C.B k v := fun j => by
    ext a b
    have := rel (MvPolynomial.X (.inr (ν (.inr (.inl (a, b))))))
      (∑ l, MvPolynomial.X (.inl (ν (.inr (.inl (a, l))))) *
        ∑ k, MvPolynomial.X (.inr (ν (.inl (X.C.f k)))) * MvPolynomial.X (.inl (ν (.inl (β k l b)))))
      (fun u hu Δ => by
        simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hη, hdir u hu]
        have h1 := congrFun (congrFun (X.C.conn u (hW u hu) (restrict_upper Δ)) a) b
        simp only [X.full.all.2, Pi.one_apply, inv_one, one_smul, Matrix.mul_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, hβ _ _ _ u hu] at h1
        exact h1) j
    simp only [map_sum, map_mul, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, hx] at this
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hβ _ _ _ v boolean_component_weight]
    exact this
  obtain ⟨K', hK', nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation, -⟩ := cons_vector.2 z D
  obtain rfl : K' = K := Subfield.ext fun t => (hK' t).trans (hK t).symm
  simp only [r2] at hind ⊢
  exact ⟨_, ⟨v, boolean_component_weight, rfl⟩, funext fun k => ((X.rat v boolean_component_weight).2 k).symm,
    main_result_12 choice_q_H_pi_bound action_preserves_subspace_and_rank statement_bounded_integer_lifts_and_rational_submodules hypothesis_9 h_submodule_prop h_q_times_h1_exp_le_h1_pi h_truncation_sub germ tan least fin noetherian_implies_factorization_opaque h_param_5 finite_gen_alg_trivial noetherian_implies_matrix_connection_opaque matrix_eval_at_one analytic_span_implication_opaque chain_rule_transfer derivation_aeval_chain_rule_adjoin_transcendence_transfer X
      (fun γ hγ => ((hB.mem γ).1 hγ).1) nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation 𝒢.finite_toSet (fun P hP m => hk (ho P hP m)) h𝒢
      (fun j => ⟨R j, hR j, fun n m => hk (k_at_least_three (Or.inr ⟨(j, n, m), rfl⟩)), fun u hu => r_nonneg j u (hW u hu)⟩) D hK
      (fun p => ξ (.inl p)) boolean_component_weight minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table etale_lifting_2 hind⟩

end theta_series_lie_algebra.good_uniformization_hypotheses
