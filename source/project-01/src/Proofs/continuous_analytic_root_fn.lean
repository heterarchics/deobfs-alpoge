import Proofs.covering_structure_spectral

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic
namespace ideal_saturation_main_theorems.spectral_sl2_analytic
namespace second_derivative_analysis
variable {n N k d : ℕ} {X : Type} [TopologicalSpace X] {D : Set X} {τ : X → E k}

theorem homogeneous_poly_eval_continuous {U : Set (E k)} {F : E k → hermitian_complex_structure N} (h : coefficients_analytic_on U F) (g : ∀ t ∈ U, (F t).IsHomogeneous d) {p : X → E N}
    (hp : ContinuousOn p D) (hτ : ContinuousOn τ D) (m : ∀ q ∈ D, τ q ∈ U) : ContinuousOn (fun q => eval (p q) (F (τ q))) D := by
  have f := Finsupp.finite_of_degree_le (σ := Fin N) d
  have c : ContinuousOn (fun q => ∑ α ∈ f.toFinset, (F (τ q)).coeff α * ∏ i, p q i ^ α i) D :=
    continuousOn_finset_sum _ fun α _ => ((h α).continuousOn.comp hτ m).mul
      (continuousOn_finset_prod _ fun i _ => ((continuous_apply i).comp_continuousOn hp).pow (α i))
  refine c.congr fun q hq => (eval_eq' _ _).trans (Finset.sum_subset (fun α a => f.mem_toFinset.2 (le_of_eq (by_contra fun e =>
    mem_support_iff.1 a ((g _ (m q hq)).coeff_eq_zero e)))) fun α _ e => ?_)
  rw [notMem_support_iff.1 e, zero_mul]

theorem continuous_fin_cons_of_analytic {P : E n × E k → E N} {φ : X → E n} (hφ : ContinuousOn φ D) (hτ : ContinuousOn τ D) (a : ∀ q ∈ D, AnalyticAt ℂ P (φ q, τ q)) (i : Fin (n + 1)) :
    ContinuousOn (fun q => (Fin.cons (P (φ q, τ q)) (primrec_encode_pair_iff (fun y => P (y, τ q)) (φ q)) : Fin (n + 1) → E N) i) D := by
  refine i.cases (fun q m => (a q m).continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)) fun j => ?_
  have c : ContinuousOn (fun q => fderiv ℂ P (φ q, τ q) (Pi.single j 1, 0)) D := fun q m =>
    ((a q m).fderiv.continuousAt.comp_continuousWithinAt (f := fun q => (φ q, τ q)) (hφ.prodMk hτ q m)).clm_apply continuousWithinAt_const
  refine c.congr fun q m => ?_
  have : HasFDerivAt (fun y => P (y, τ q)) _ (φ q) := (a q m).differentiableAt.hasFDerivAt.comp (φ q) (hasFDerivAt_prodMk_left (𝕜 := ℂ) (φ q) (τ q))
  exact DFunLike.congr_fun this.fderiv (Pi.single j 1)
end second_derivative_analysis

theorem root_function_covering_operator_main : base_hypotheses_spectral_sl2_analytic_2 → root_function_construction_from_ideal → local_chart_extension_property → operator_approximation_property → root_function_equivalence_preservation → hensel_lemma_root_existence → covering_functoriality → root_equivalence_local_extension := by
  intro _ perm_cond_apply mem_iterated_kernel_iff equiv_fin_to_finsupp range_x_subset_elim_x_y fin_n_vector term_mul n N k d a b J _ U G Z ε fg_implies_finite_span pj index_three Γ hΓ s hs
  subst index_three
  obtain ⟨e, γ, ho, mv_poly_add_coeff⟩ := fg_implies_finite_span.canonical
  have : ∀ t, ∃ Γ' : (Z t).M → ℂ, t ∈ U → nonvanishing_det_condition a (Z t) Γ' ∧ evaluation_determinant_identity a e (G t) (γ t) (ε t) Γ' := fun t => by
    by_cases h : t ∈ U
    · exact (perm_cond_apply n N d a e J _ _ _ _ (hΓ s hs).1 (pj t h) (mv_poly_add_coeff t h)).imp fun _ x _ => x
    · exact ⟨0, fun x => (h x).elim⟩
  choose Γ' h' using this
  obtain ⟨O, group_span_via_action, nhds_eventually, coeff_map_sum, Φ, zeta_norm_bounds, mv⟩ := mem_iterated_kernel_iff n N k d a 0 J U G Z ε fg_implies_finite_span pj s hs
  obtain ⟨μ, mt, tuple_x⟩ := equiv_fin_to_finsupp n N k d a 0 J U G Z ε fg_implies_finite_span pj s O Φ nhds_eventually group_span_via_action coeff_map_sum mv
  have galois_topology_filter := fin_n_vector n a (E k) O Z ⟨s, group_span_via_action⟩ Φ Γ' zeta_norm_bounds (fun t h => (h' t (coeff_map_sum h)).1) fun x => by
    obtain ⟨D, c₀, c, φ, P, m, xs, scaled_witt_vector_evaluation⟩ := mv x s group_span_via_action
    have q := fun (t : O) y (h : (y, t.1) ∈ D) => (h' t (coeff_map_sum t.2)).2 (c t) _ _ (m.c_prime_is_valid t) (m.eq t y h).2.1
    obtain ⟨l, S, ne⟩ := (q ⟨s, group_span_via_action⟩ _ scaled_witt_vector_evaluation).1
    rw [(m.eq ⟨s, group_span_via_action⟩ _ scaled_witt_vector_evaluation).1] at ne
    have cd := second_derivative_analysis.continuous_fin_cons_of_analytic m.smooth.continuousOn continuousOn_snd fun r h => (m.eq ⟨r.2, (m.sub h).2⟩ r.1 h).2.2.2.1
    have ce := second_derivative_analysis.homogeneous_poly_eval_continuous (ho l S) (fun t h => (mv_poly_add_coeff t h).1 l S) (p := fun r => P (φ r, r.2)) (cd 0) continuousOn_snd fun r h => coeff_map_sum (m.sub h).2
    refine ⟨_, c₀, c, φ, fun r => P (φ r, r.2) l ^ e * (∏ t, (Matrix.of fun i j =>
        (Fin.cons (P (φ r, r.2)) (primrec_encode_pair_iff (fun y => P (y, r.2)) (φ r)) : Fin (n + 1) → E N) i (S t j)).det) / eval (P (φ r, r.2)) (γ r.2 l S),
      ce.isOpen_inter_preimage m.isOpen (isOpen_compl_singleton (x := 0)), Set.inter_subset_left.trans m.sub, m.h_diff_chart, m.c_prime_is_valid, m.smooth.mono Set.inter_subset_left,
      ((ContinuousOn.mul (((continuous_apply l).comp_continuousOn (cd 0)).pow e) (continuousOn_finset_prod _ fun t _ => ?_)).mono Set.inter_subset_left).div
        (ce.mono Set.inter_subset_left) fun r h => h.2, xs, ⟨scaled_witt_vector_evaluation, ne⟩, fun t y h => ⟨(m.eq t y h.1).2.1.1, (m.eq t y h.1).1, ?_⟩⟩
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn (continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => (continuous_apply (S t j)).comp_continuousOn (cd i))
    · have := (q t y h.1).2 l S
      rw [(m.eq t y h.1).1] at this
      exact eq_div_of_mul_eq h.2 this
  obtain ⟨O', le, o', s'⟩ := eventually_nhds_iff.1 (galois_topology_filter.and (nhds_eventually.mem_nhds group_span_via_action))
  have h_witness_117 : O' ⊆ O := fun t h => (le t h).2
  exact ⟨O', s', h_witness_117.trans coeff_map_sum, _, μ, (term_mul n _ (E k) O Z Φ μ mt).1 O' h_witness_117 o', fun t h => tuple_x t (h_witness_117 h), fun t =>
    (range_x_subset_elim_x_y n a _ _ _ _ _ (hΓ s hs) (hΓ t (coeff_map_sum (h_witness_117 t.2)))).2 _ _ (h' s hs).1 (h' t (coeff_map_sum (h_witness_117 t.2))).1 ((le t t.2).1 _)⟩

end ideal_saturation_main_theorems.spectral_sl2_analytic
