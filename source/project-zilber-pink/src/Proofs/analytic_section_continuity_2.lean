import Proofs.group_action_analytic_solution

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

private lemma mv_poly_eval_continuous {d : Type} [Fintype d] (P : Polynomial (MvPolynomial d ℂ)) :
    Continuous fun p : (d → ℂ) × ℂ => eval_mod_p P p.1 p.2 := by
  have h : (fun p : (d → ℂ) × ℂ => eval_mod_p P p.1 p.2) = fun p =>
      ∑ i ∈ Finset.range (P.natDegree + 1), MvPolynomial.eval p.1 (P.coeff i) * p.2 ^ i := by
    funext p
    unfold eval_mod_p
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le))]
    simp [Polynomial.coeff_map]
  rw [h]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma coordinate_map_continuous_at {g : main_structure_unitary_approximation_setup} {m e : Type} [Fintype m] [Fintype e] (U : proper_analytic_action_data g m)
    {q : approximation_structure_probabilistic_independence_bounds g e} (hq : q.1 ∈ U.Ω) (j : m ⊕ e) :
    ContinuousAt (fun q' : approximation_structure_probabilistic_independence_bounds g e => Sum.elim (U.x q'.1) q'.2 j) q := by
  cases j with
  | inl i => exact (continuous_apply i).continuousAt.comp ((U.analytic _ hq).continuousAt.comp continuousAt_fst)
  | inr k => exact (continuous_apply k).continuousAt.comp continuousAt_snd

private lemma analytic_section_local_uniqueness {g : main_structure_unitary_approximation_setup} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]
    (hA : field_ring_hom_injective_nonsingular_lift) (U : proper_analytic_action_data g m) (Q : bezout_coprime_data d (m ⊕ e)) (w_is_grade_zero : d → ℂ)
    (hw0 : MvPolynomial.eval w_is_grade_zero Q.h ≠ 0) (q : approximation_structure_probabilistic_independence_bounds g e) (hq : q.1 ∈ U.Ω) :
    ∃ N ∈ 𝓝 w_is_grade_zero, ∃ O : Set (approximation_structure_probabilistic_independence_bounds g e), IsOpen O ∧ q ∈ O ∧ ∃ σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e,
      AnalyticOnNhd ℂ σ N ∧ ∀ w ∈ N, (σ w).1 ∈ U.Ω ∧ ∀ q' ∈ O, sub_equiv_inductive U Q w q' → q' = σ w := by
  by_cases hs : sub_equiv_inductive U Q w_is_grade_zero q
  · obtain ⟨σ, hσ, h_sigma_exists_2, hloc⟩ := hA g m d e U Q w_is_grade_zero q hs
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hloc
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := hloc
    obtain ⟨O, hO, hOo, h_ratio_in_o_2⟩ := _root_.eventually_nhds_iff.1 hpb
    have sym_implies : ∀ᶠ w in 𝓝 w_is_grade_zero, (σ w).1 ∈ U.Ω := by
      have hc : ContinuousAt (fun w => (σ w).1) w_is_grade_zero := continuousAt_fst.comp hσ.continuousAt
      exact hc.preimage_mem_nhds (by rw [h_sigma_exists_2]; exact U.isOpen.mem_nhds hq)
    exact ⟨{w | pa w ∧ AnalyticAt ℂ σ w ∧ (σ w).1 ∈ U.Ω}, hpa.and (hσ.eventually_analyticAt.and sym_implies),
      O, hOo, h_ratio_in_o_2, σ, fun w hw => hw.2.1,
      fun w hw => ⟨hw.2.2, fun q' hq' h_solution_exists => hp hw.1 (hO q' hq') h_solution_exists⟩⟩
  · obtain ⟨j, hj⟩ : ∃ j, eval_mod_p (Q.P j) w_is_grade_zero (Sum.elim (U.x q.1) q.2 j) ≠ 0 := by
      by_contra h
      push Not at h
      exact hs ⟨hw0, hq, h⟩
    have co_intertwining : ContinuousAt (fun p : (d → ℂ) × approximation_structure_probabilistic_independence_bounds g e => Sum.elim (U.x p.2.1) p.2.2 j) (w_is_grade_zero, q) :=
      ContinuousAt.comp (g := fun q' : approximation_structure_probabilistic_independence_bounds g e => Sum.elim (U.x q'.1) q'.2 j) (f := Prod.snd)
        (coordinate_map_continuous_at U hq j) continuousAt_snd
    have hc : ContinuousAt
        (fun p : (d → ℂ) × approximation_structure_probabilistic_independence_bounds g e => eval_mod_p (Q.P j) p.1 (Sum.elim (U.x p.2.1) p.2.2 j)) (w_is_grade_zero, q) :=
      (mv_poly_eval_continuous (Q.P j)).continuousAt.comp (f := fun p : (d → ℂ) × approximation_structure_probabilistic_independence_bounds g e =>
        (p.1, Sum.elim (U.x p.2.1) p.2.2 j))
        (continuousAt_fst.prodMk co_intertwining)
    have kernel_nonzero := hc.eventually_ne hj
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at kernel_nonzero
    obtain ⟨pa, hpa, pb, hpb, hp⟩ := kernel_nonzero
    obtain ⟨O, hO, hOo, h_ratio_in_o_2⟩ := _root_.eventually_nhds_iff.1 hpb
    exact ⟨{w | pa w}, hpa, O, hOo, h_ratio_in_o_2, fun _ => q, fun _ _ => analyticAt_const,
      fun w hw => ⟨hq, fun q' hq' h_solution_exists => (hp hw (hO q' hq') (h_solution_exists.2.2 j)).elim⟩⟩

theorem main_theorem_symmetric_matrix_foundation_5 : branch_covering_from_local_solution := by
  intro hA hB g m d e _ _ _ U Q w_is_grade_zero hw0
  obtain ⟨K, hK, tsupport_subset_x, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hB g m d e U Q w_is_grade_zero hw0
  choose N hN O hO h_ratio_in_o_2 σ hσ h_sigma_property_2 using
    fun q : K => analytic_section_local_uniqueness hA U Q w_is_grade_zero hw0 q.1 (tsupport_subset_x q.1 q.2)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun i : K => O i) (fun i => hO i)
    (fun q hq => Set.mem_iUnion.2 ⟨⟨q, hq⟩, h_ratio_in_o_2 ⟨q, hq⟩⟩)
  have cubic_diophantine_bound_for_helper_fn : ∀ᶠ w in 𝓝 w_is_grade_zero, MvPolynomial.eval w Q.h ≠ 0 ∧
      (∀ q, sub_equiv_inductive U Q w q → ∃ γ ∈ U.Γ, fiber_action_on_point γ q ∈ K) ∧ ∀ i ∈ t, w ∈ N i :=
    ((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne hw0).and
      (homogeneous_form_eval_diophantine_approximation_main_2.and ((Filter.eventually_all_finset t).2 fun i _ => hN i))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 cubic_diophantine_bound_for_helper_fn
  refine ⟨r, hr, (fun i : K => (σ i, O i)) '' (t : Set K), t.finite_toSet.image _,
    fun w hw => (hball w hw).1, ?_, ?_⟩
  · rintro b ⟨i, hi, rfl⟩
    have hsub : ball w_is_grade_zero r ⊆ N i := fun w hw => (hball w hw).2.2 i hi
    exact ⟨(hσ i).mono hsub, hO i, fun w hw => h_sigma_property_2 i w (hsub hw)⟩
  · intro w hw q hq
    obtain ⟨γ, hγ, h_intro_5⟩ := (hball w hw).2.1 q hq
    obtain ⟨i, hi, mem_iunion_witness⟩ := Set.mem_iUnion₂.1 (ht h_intro_5)
    exact ⟨γ, hγ, (σ i, O i), ⟨i, hi, rfl⟩, mem_iunion_witness⟩

end almost_complex_lattice_automorphic.group_action_analytic_solution
