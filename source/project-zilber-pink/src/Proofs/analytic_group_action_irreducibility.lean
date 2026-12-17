import Proofs.group_action_analytic_solution
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace almost_complex_lattice_automorphic.group_action_analytic_solution
open matrix_quadratic_form_bounds.good_uniformization_hypotheses theta_series_lie_algebra.good_uniformization_hypotheses

section
variable {g : main_structure_unitary_approximation_setup} {m d e : Type} [Fintype m] [Fintype d] [Fintype e]

private lemma analytic_composition_polynomial_symmetric_matrix_foundation {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Polynomial (MvPolynomial d ℂ)) {f : E → d → ℂ} {k : E → ℂ} {z : E}
    (hf : AnalyticAt ℂ f z) (hk : AnalyticAt ℂ k z) :
    AnalyticAt ℂ (fun x => eval_mod_p P (f x) (k x)) z := by
  have hcoeff : ∀ a : MvPolynomial d ℂ, AnalyticAt ℂ (fun x => MvPolynomial.eval (f x) a) z := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
    | add p q hp hq =>
      simp only [map_add]
      exact hp.add hq
    | mul_X p i hp =>
      simp only [map_mul, MvPolynomial.eval_X]
      exact hp.mul ((analyticAt_pi_iff.mp hf) i)
  have hsum : (fun x => eval_mod_p P (f x) (k x)) =
      fun x => ∑ n ∈ P.support, MvPolynomial.eval (f x) (P.coeff n) * k x ^ n := by
    funext x
    simp [eval_mod_p, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  rw [hsum]
  have := Finset.analyticAt_sum (𝕜 := ℂ) (c := z) P.support
    (f := fun n x => MvPolynomial.eval (f x) (P.coeff n) * k x ^ n)
    (fun n _ => (hcoeff _).mul (hk.pow n))
  rwa [Finset.sum_fn] at this

private lemma analytic_inverse_map (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) {γ : multiplicative_submultiplicative g} {q : approximation_structure_probabilistic_independence_bounds g e}
    (hd : integral_at_top γ q.1) : AnalyticAt ℂ (fiber_action_on_point (e := e) γ) q :=
  (((left_kernel_of_one_minus_eps g q.1).2 γ hd).1.comp analyticAt_fst).prod analyticAt_snd

omit [Fintype e] in
private lemma inverse_map_left_inverse_symmetric_matrix_foundation (left_kernel_of_one_minus_eps : group_action_analytic_cocycle) {γ : multiplicative_submultiplicative g} {q : approximation_structure_probabilistic_independence_bounds g e}
    (hd : integral_at_top γ q.1) : fiber_action_on_point γ⁻¹ (fiber_action_on_point γ q) = q := by
  have h := (((left_kernel_of_one_minus_eps g q.1).2 γ hd).2.2.2 γ⁻¹).2
  rw [inv_mul_cancel, (left_kernel_of_one_minus_eps g q.1).1] at h
  exact Prod.ext h.symm rfl

private lemma membership_implies_relation_symmetric_matrix_foundation {U : proper_analytic_action_data g m} {Q : bezout_coprime_data d (m ⊕ e)} {p : full_point g d e}
    (hp : p ∈ analytic_solution_set U Q) : sub_equiv_inductive U Q p.1 p.2 := by
  obtain ⟨σ, -, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp
  simpa [hσ] using homogeneous_form_eval_diophantine_approximation_main_2.self_of_nhds

omit [Fintype d] [Fintype e] in
private lemma relation_invariance_under_gamma {U : proper_analytic_action_data g m} {Q : bezout_coprime_data d (m ⊕ e)} {w : d → ℂ} {q : approximation_structure_probabilistic_independence_bounds g e} {γ : multiplicative_submultiplicative g}
    (hγ : γ ∈ U.Γ) (hs : sub_equiv_inductive U Q w q) : sub_equiv_inductive U Q w (fiber_action_on_point γ q) := by
  obtain ⟨hh, sym_implies, hP⟩ := hs
  obtain ⟨h_is_symm_3, hx⟩ := U.u_range_countable γ hγ q.1 sym_implies
  exact ⟨hh, h_is_symm_3, fun j => by simpa [fiber_action_on_point, hx] using hP j⟩

private lemma analytic_relation_propagation {U : proper_analytic_action_data g m} {Q : bezout_coprime_data d (m ⊕ e)} {w_is_grade_zero w_of_EE_identity : d → ℂ} {r : ℝ}
    {σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds g e} (hσ : AnalyticOnNhd ℂ σ (ball w_is_grade_zero r))
    (sym_implies : ∀ w ∈ ball w_is_grade_zero r, (σ w).1 ∈ U.Ω) (hh : ∀ w ∈ ball w_is_grade_zero r, MvPolynomial.eval w Q.h ≠ 0)
    (hw1 : w_of_EE_identity ∈ ball w_is_grade_zero r) (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ w in 𝓝 w_of_EE_identity, sub_equiv_inductive U Q w (σ w)) :
    ∀ w ∈ ball w_is_grade_zero r, sub_equiv_inductive U Q w (σ w) := by
  intro w hw
  refine ⟨hh w hw, sym_implies w hw, fun j => ?_⟩
  have han : AnalyticOnNhd ℂ (fun w => eval_mod_p (Q.P j) w (Sum.elim (U.x (σ w).1) (σ w).2 j))
      (ball w_is_grade_zero r) := by
    intro w' hw'
    have hfst : AnalyticAt ℂ (fun w => (σ w).1) w' :=
      (analyticAt_fst (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    have hx : AnalyticAt ℂ (fun w => U.x (σ w).1) w' := 
      (U.analytic _ (sym_implies w' hw')).comp (f := fun w => (σ w).1) hfst
    have hsnd : AnalyticAt ℂ (fun w => (σ w).2) w' :=
      (analyticAt_snd (𝕜 := ℂ) (p := σ w')).comp (hσ w' hw')
    refine analytic_composition_polynomial_symmetric_matrix_foundation (Q.P j) analyticAt_id ?_
    cases j with
    | inl i => simpa using (analyticAt_pi_iff.mp hx) i
    | inr i => simpa using (analyticAt_pi_iff.mp hsnd) i
  have house_zero_eq_zero_house_function_and_theta_polynomials := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball w_is_grade_zero r).isPreconnected
    hw1 (homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw => hw.2.2 j)
  simpa using house_zero_eq_zero_house_function_and_theta_polynomials hw

end

theorem main_result_52 : irreducibility_from_hypotheses_group_action_analytic_solution_2 := by
  intro left_kernel_of_one_minus_eps _ hC g m d e _ _ _ U Q
  refine ⟨Q.ne, fun p hp => ?_, fun γ hγ p hp => ?_, fun w_is_grade_zero hw0 => ?_, fun p hp => ?_⟩
  · have hs := membership_implies_relation_symmetric_matrix_foundation hp
    exact ⟨hs.1, fun γ hγ => U.unit_sum_preservation_hypothesis_r3 γ hγ _ hs.2.1⟩
  · have hs := membership_implies_relation_symmetric_matrix_foundation hp
    obtain ⟨σ, sigma_a_def, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp
    have hd : integral_at_top γ (σ p.1).1 := by
      rw [hσ]; exact U.unit_sum_preservation_hypothesis_r3 γ hγ _ hs.2.1
    exact ⟨fun w => fiber_action_on_point γ (σ w), (analytic_inverse_map left_kernel_of_one_minus_eps hd).comp sigma_a_def, by simp [hσ],
      homogeneous_form_eval_diophantine_approximation_main_2.mono fun w hw => relation_invariance_under_gamma hγ hw⟩
  · obtain ⟨r, hr, 𝓑, hfin, hball, hb, hcov⟩ := hC g m d e U Q w_is_grade_zero hw0
    refine ⟨r, hr, (fun b => b.1) '' {b ∈ 𝓑 | ∀ w ∈ ball w_is_grade_zero r, sub_equiv_inductive U Q w (b.1 w)},
      (hfin.subset (Set.sep_subset _ _)).image _, ?_, ?_⟩
    · rintro _ ⟨b, ⟨h_b_witness, h_solution_exists⟩, rfl⟩
      refine ⟨(hb b h_b_witness).1, fun w hw => ⟨b.1, (hb b h_b_witness).1 w hw, rfl, ?_⟩⟩
      filter_upwards [isOpen_ball.mem_nhds hw] with w' hw' using h_solution_exists w' hw'
    · intro p hp hp1
      have hs := membership_implies_relation_symmetric_matrix_foundation hp
      obtain ⟨γ, hγ, b, h_b_witness, hmem⟩ := hcov p.1 hp1 p.2 hs
      have h_bound_110 := (hb b h_b_witness).2.1
      have hb_second := fun w hw => ((hb b h_b_witness).2.2 w hw).2
      obtain ⟨σ, sigma_a_def, hσ, homogeneous_form_eval_diophantine_approximation_main_2⟩ := hp
      have hd : integral_at_top γ (σ p.1).1 := by
        rw [hσ]; exact U.unit_sum_preservation_hypothesis_r3 γ hγ _ hs.2.1
      have hcont : ContinuousAt (fun w => fiber_action_on_point γ (σ w)) p.1 :=
        ((analytic_inverse_map left_kernel_of_one_minus_eps hd).comp sigma_a_def).continuousAt
      have box_extension_bound : ∀ᶠ w in 𝓝 p.1, fiber_action_on_point γ (σ w) ∈ b.2 :=
        hcont.preimage_mem_nhds (h_bound_110.mem_nhds (by simpa [hσ] using hmem))
      have eval_diophantine_fn : ∀ᶠ w in 𝓝 p.1, sub_equiv_inductive U Q w (b.1 w) := by
        filter_upwards [box_extension_bound, homogeneous_form_eval_diophantine_approximation_main_2, isOpen_ball.mem_nhds hp1] with w hwb hws hw
        have hsa := relation_invariance_under_gamma hγ hws
        rwa [← hb_second w hw _ hwb hsa]
      have relation_propagation_result := analytic_relation_propagation (hb b h_b_witness).1 (fun w hw => ((hb b h_b_witness).2.2 w hw).1) hball hp1 eval_diophantine_fn
      refine ⟨γ⁻¹, inv_mem hγ, b.1, ⟨b, ⟨h_b_witness, relation_propagation_result⟩, rfl⟩, ?_⟩
      rw [← hb_second p.1 hp1 _ hmem (relation_invariance_under_gamma hγ hs), inverse_map_left_inverse_symmetric_matrix_foundation left_kernel_of_one_minus_eps (U.unit_sum_preservation_hypothesis_r3 γ hγ _ hs.2.1)]
  · have hs := membership_implies_relation_symmetric_matrix_foundation hp
    obtain ⟨r, hr, 𝓑, -, -, hb, hcov⟩ := hC g m d e U Q p.1 hs.1
    obtain ⟨γ, hγ, b, h_b_witness, hmem⟩ := hcov p.1 (mem_ball_self hr) p.2 hs
    have hcont : ContinuousAt (fiber_action_on_point γ) p.2 :=
      (analytic_inverse_map left_kernel_of_one_minus_eps (U.unit_sum_preservation_hypothesis_r3 γ hγ _ hs.2.1)).continuousAt
    refine ⟨ball p.1 r ×ˢ (fiber_action_on_point γ ⁻¹' b.2),
      prod_mem_nhds (ball_mem_nhds _ hr) (hcont.preimage_mem_nhds ((hb b h_b_witness).2.1.mem_nhds hmem)),
      ?_⟩
    rintro ⟨w, q⟩ ⟨hq, hw, hqb⟩ ⟨w', q'⟩ ⟨hq', -, h_rename_ring_hom⟩ hww
    simp only at hww
    subst hww
    have hs1 := membership_implies_relation_symmetric_matrix_foundation hq
    have pfaffian_as_determinant_of_submatrix := membership_implies_relation_symmetric_matrix_foundation hq'
    have e1 := ((hb b h_b_witness).2.2 w hw).2 _ hqb (relation_invariance_under_gamma hγ hs1)
    have e2 := ((hb b h_b_witness).2.2 w hw).2 _ h_rename_ring_hom (relation_invariance_under_gamma hγ pfaffian_as_determinant_of_submatrix)
    have h_eq_q : q = q' :=
      calc q = fiber_action_on_point γ⁻¹ (fiber_action_on_point γ q) := (inverse_map_left_inverse_symmetric_matrix_foundation left_kernel_of_one_minus_eps (U.unit_sum_preservation_hypothesis_r3 γ hγ _ hs1.2.1)).symm
        _ = fiber_action_on_point γ⁻¹ (fiber_action_on_point γ q') := by rw [e1, e2]
        _ = q' := inverse_map_left_inverse_symmetric_matrix_foundation left_kernel_of_one_minus_eps (U.unit_sum_preservation_hypothesis_r3 γ hγ _ pfaffian_as_determinant_of_submatrix.2.1)
    rw [h_eq_q]

end almost_complex_lattice_automorphic.group_action_analytic_solution
