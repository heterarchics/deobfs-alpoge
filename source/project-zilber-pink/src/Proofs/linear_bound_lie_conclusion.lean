import Mathlib
import Proofs.lie_theoretic_analytic_solution
import Proofs.symmetric_matrix_foundation_2
import Proofs.reindex_finset_card_bound
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem finite_linear_combination_preserves_property {κ : Type} [Fintype κ] (t : κ → ℂ) (F : κ → ℂ → ℂ) (h : ∀ k, has_exponential_bound (F k)) :
    has_exponential_bound fun u => ∑ k, t k * F k u := by
  choose C hC using h
  refine ⟨∑ k, (‖t k‖ + 1) * |C k|, fun u h1 h2 => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have h3 : |C k| ≤ ∑ k, (‖t k‖ + 1) * |C k| :=
    (le_mul_of_one_le_left (abs_nonneg _) (by simp)).trans
      (Finset.single_le_sum (f := fun k => (‖t k‖ + 1) * |C k|) (fun k _ => by positivity) (Finset.mem_univ k))
  rw [norm_mul, mul_assoc]
  refine mul_le_mul (by simp) ((hC k u h1 h2).trans ?_) (norm_nonneg _) (by positivity)
  exact mul_le_mul (le_abs_self _) (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right ((le_abs_self _).trans h3) (by linarith))) (Real.exp_pos _).le (abs_nonneg _)

theorem is_good_uniformization.lift {g r : ℕ} {m : Type} [Fintype m] {U : proper_analytic_action_data (g + r) m} (hU : is_good_uniformization U) {β : ℂ → upper_triangle_function (g + r)}
    (hβ : is_admissible_parametrization U β) : ∃ C : ℝ, ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ∀ i j, |(at_5 (sym (β u)) i j).im| ≤ C * (1 + u.im) := by
  obtain ⟨C, hC⟩ := hU.grow_function
  obtain ⟨-, hm, C', hC'⟩ := hβ
  refine ⟨|C| * (2 + |C'|), fun u hu i j => (hC _ (hm hu) i j).trans ?_⟩
  have hy : 0 < u.im := hu
  have h0 := norm_nonneg (U.x (β u))
  have ha := abs_nonneg C'
  have he : 1 ≤ Real.exp (|C'| * u.im) := Real.one_le_exp (by positivity)
  have h1 : 2 + ‖U.x (β u)‖ ≤ (2 + |C'|) * Real.exp (|C'| * u.im) := by
    have : C' * Real.exp (C' * u.im) ≤ |C'| * Real.exp (|C'| * u.im) :=
      mul_le_mul (le_abs_self _) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) hy.le))
        (Real.exp_pos _).le ha
    nlinarith [hC' u hu]
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at h2
  have h3 := Real.log_le_self (show 0 ≤ 2 + |C'| by positivity)
  rw [mul_assoc]
  exact mul_le_mul (le_abs_self _) (by nlinarith) (Real.log_nonneg (by linarith)) (abs_nonneg _)

def matrix_product_in_E {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    (n × n → ℂ) ≃L[ℂ] (n × n → ℂ) := LinearEquiv.toContinuousLinearEquiv
  { toFun := fun y x => (A * of fun i j => y (i, j)) x.1 x.2
    map_add' := fun y y' => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun c y => by
      funext x
      simp only [Matrix.mul_apply, of_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
        mul_left_comm]
    invFun := fun y x => (A⁻¹ * of fun i j => y (i, j)) x.1 x.2
    left_inv := fun y => by
      funext x
      exact congrFun (congrFun (nonsing_inv_mul_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2
    right_inv := fun y => by
      funext x
      exact congrFun (congrFun (mul_nonsing_inv_cancel_left A (of fun i j => y (i, j)) hA) x.1) x.2 }

theorem hypothesis_chain_yields_main_conclusion : conditional_core_propagation := by
  intro _ c1 connected_component k_leq_R_bound t1 h_root_2 root h_root_3 fix exponential_decay_bound_on_set tower_step_of_pair existence_of_lattice_and_compatible_predicate top g r m d _ _ _ U v1 C Q D a s gl_int_to_matrix_R A hU hF hS c H hdn homogeneous_submodule hom
  obtain ⟨⟨d_def_2, hdc_2, ha⟩, ⟨hs, hg⟩, h_solution_exists, house_one_le_one_house_function_and_theta_polynomials⟩ := hS
  have hD : ∀ᶠ w in 𝓝 a, w ∈ D := d_def_2.mem_nhds ha
  have hW : ∀ w ∈ D, s w ∈ C.W := fun w hw => hF.all.1 ▸ (h_solution_exists w hw).1.2.1
  have h_log_height_bound_11 : ∀ w ∈ D, (C.tower_fixed_subgroup (s w)).det ≠ 0 := fun w hw => (C.ne _ (hW w hw)).2
  have hA : A.det ≠ 0 := fun h0 => h_log_height_bound_11 a ha (by rw [← house_one_le_one_house_function_and_theta_polynomials, det_mul, h0, zero_mul])
  have hG : C.G = C.tower_fixed_subgroup := funext fun v => by simp [analytic_connection_data.G, hF.all.2]
  have g_analytic_at : matrix_analytic_on ℂ (fun w => A * gl_int_to_matrix_R w) D := fun i j w hw =>
    analytic_at_matrix_product (f := fun _ => A) (fun _ _ => analyticAt_const) (fun i j => hg i j w hw) i j
  have hc : matrix_analytic_on ℂ c D := fun i j w hw => analytic_at_matrix_product (fun i j => g_analytic_at i j w hw)
    (analytic_inverse_matrix_entries (fun i j => AnalyticAt.comp (g := fun v => C.tower_fixed_subgroup v i j) (C.matrix_analytic i j _ (C.sub (hW w hw))) (hs w hw))
      (h_log_height_bound_11 w hw)) i j
  have hcd : ∀ w ∈ D, (c w).det ≠ 0 := fun w hw => by
    simp only [c, det_mul, det_nonsing_inv, Ring.inverse_eq_inv]
    exact mul_ne_zero (mul_ne_zero hA (h_solution_exists w hw).2) (inv_ne_zero (h_log_height_bound_11 w hw))
  have hc1 : c a = 1 := by
    simp only [c, house_one_le_one_house_function_and_theta_polynomials]
    exact mul_nonsing_inv _ (h_log_height_bound_11 a ha).isUnit
  have h_def_eq_2 := k_leq_R_bound d _ c D H d_def_2 hdc_2 hc hcd hom ⟨a, ha, hc1⟩
  let σ : (d → ℂ) → approximation_structure_probabilistic_independence_bounds (g + r) (topologically_generates (g + r) × topologically_generates (g + r)) := fun w => (s w, fun e => gl_int_to_matrix_R w e.1 e.2)
  have hσ : ∀ w ∈ D, AnalyticAt ℂ σ w := fun w hw => (hs w hw).prod (analyticAt_pi_iff.2 fun e => hg e.1 e.2 w hw)
  have h_approx_cond_3 : ∀ w ∈ D, (w, σ w) ∈ analytic_solution_set U Q := fun w hw =>
    ⟨σ, hσ w hw, rfl, Filter.mem_of_superset (d_def_2.mem_nhds hw) fun y hy => (h_solution_exists y hy).1⟩
  obtain ⟨Γ, hΓ, busemann_retraction⟩ := connected_component _ _ _ Q.h _ U.Γ (c1 _ m _ _ U Q) (a, σ a) (h_approx_cond_3 _ ha)
  set S0 := connectedComponentIn (analytic_solution_set U Q) (a, σ a) with hS0
  have hgr : ∀ w ∈ D, (w, σ w) ∈ S0 := by
    have hc : IsPreconnected ((fun w => (w, σ w)) '' D) := hdc_2.isPreconnected.image _
      (fun w hw => (continuousAt_id.prodMk (hσ w hw).continuousAt).continuousWithinAt)
    have := hc.subset_connectedComponentIn (x := (a, σ a)) ⟨_, ha, rfl⟩
      (by rintro _ ⟨w, hw, rfl⟩; exact h_approx_cond_3 w hw)
    exact fun w hw => this ⟨w, hw, rfl⟩
  have sub_equiv_inductive_2 : ∀ p ∈ S0, sub_equiv_inductive U Q p.1 p.2 := fun p hp => by
    obtain ⟨s, -, h2, h3⟩ := connectedComponentIn_subset _ _ hp
    exact h2 ▸ h3.self_of_nhds
  set L := matrix_product_in_E A hA.isUnit with hL
  have hcov := h_root_2 _ _ _ Q.h S0 Γ L busemann_retraction
  set S := (fun p : full_point (g + r) d (topologically_generates (g + r) × topologically_generates (g + r)) => (p.1, p.2.1, L p.2.2)) '' S0 with hSd
  have hconn : IsConnected S := (isConnected_connectedComponentIn_iff.2 (h_approx_cond_3 _ ha)).image _ (by fun_prop)
  have sym_implies : ∀ p ∈ S, p.2.1 ∈ U.Ω := by
    rintro _ ⟨p, hp, rfl⟩
    exact (sub_equiv_inductive_2 p hp).2.1
  have cone_witt_cond : ∀ w ∈ D, (w, s w, fun x : topologically_generates (g + r) × topologically_generates (g + r) => (A * gl_int_to_matrix_R w) x.1 x.2) ∈ S := fun w hw =>
    ⟨_, hgr w hw, rfl⟩
  have hlift : ∀ β, Lift Q.h S β → is_admissible_parametrization U (fun u => (β u).2.1) ∧ ∀ x, has_exponential_bound fun u => (β u).2.2 x := fun β hβ => by
    have h0 := root _ m d _ U Q S0 (fun u => ((β u).1, (β u).2.1, L.symm (β u).2.2)) sub_equiv_inductive_2
      ⟨fun u hu => (analyticAt_fst.comp (hβ.analytic u hu)).prod
        ((analyticAt_fst.comp (analyticAt_snd.comp (hβ.analytic u hu))).prod
          ((L.symm.analyticAt _).comp (analyticAt_snd.comp (analyticAt_snd.comp (hβ.analytic u hu))))), fun u hu => by
        obtain ⟨p, hp, h⟩ := hβ.mem u hu
        simpa only [← h, ContinuousLinearEquiv.symm_apply_apply] using hp, hβ.to_witness⟩
    refine ⟨h0.1, fun x => ?_⟩
    have := finite_linear_combination_preserves_property (fun k => A x.1 k) _ fun k => h0.2 (k, x.2)
    convert this using 2 with u
    exact congrFun (L.apply_symm_apply (β u).2.2).symm x
  have hM : lifted_set_structure Q.h S Γ := ⟨hcov, hconn, fun γ hγ => (hU.h_fixes_low_vectors γ (hΓ hγ)).1, fun p hp => hU.mem _ (sym_implies p hp),
    fun β hβ => hU.lift (hlift β hβ).1⟩
  obtain ⟨𝔩, 𝔫, hn⟩ := h_root_3 g r d _ Q.h S Γ hM
  have hT : sym (s a) ∈ (fun p : full_point (g + r) d (topologically_generates (g + r) × topologically_generates (g + r)) => sym p.2.1) '' S := ⟨_, cone_witt_cond a ha, rfl⟩
  have h_extra_22 : ∀ {F : (d → ℂ) → matrix_over (g + r) ℂ}, matrix_analytic_on ℂ F D → matrix_analytic_on ℂ F {a} := fun h i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact h i j a ha
  have row_op_closed := t1 _ m d U v1 C Q.h S Γ H s (fun w => A * gl_int_to_matrix_R w) a hcov hconn.isPreconnected hΓ sym_implies
    (hs a ha).continuousAt (h_extra_22 g_analytic_at) (by rw [hG]; exact house_one_le_one_house_function_and_theta_polynomials)
    (hD.mono fun w hw => ⟨cone_witt_cond w hw, hW w hw, by rw [hG]; exact h_def_eq_2 w hw⟩)
  have hcst := exponential_decay_bound_on_set _ d Q.h S Γ C.tower_fixed_subgroup s (fun w => A * gl_int_to_matrix_R w) a hcov hconn.isPreconnected
    (fun p hp => ⟨fun i j w hw => by rw [Set.mem_singleton_iff.1 hw]; exact C.matrix_analytic i j _ (sym_implies p hp), fun γ hγ =>
      (hF.sign γ (hΓ hγ)).imp fun ε h => ⟨h.1, h.2 _ (sym_implies p hp)⟩⟩)
    (fun β hβ i j => ⟨hF.to_witness i j _ (hlift β hβ).1, (hlift β hβ).2 _⟩) (hs a ha) (h_extra_22 g_analytic_at) house_one_le_one_house_function_and_theta_polynomials
    (by rw [house_one_le_one_house_function_and_theta_polynomials]; exact h_log_height_bound_11 a ha) (hD.mono cone_witt_cond) hdn
  have bound_monotone_exponent := existence_of_lattice_and_compatible_predicate g r d 𝔫 c a (h_extra_22 hc) hc1 (hD.mono fun w hw => by
    have := tower_step_of_pair g r Γ _ 𝔫 _ hcst (hn.top_divides_y0 _ hT).2.2.1.1
      (fun γ hγ => ⟨hM.h_fixes_low_vectors γ hγ, fix g r _ Γ 𝔩 𝔫 hn ⟨_, hT⟩ γ hγ (hU.h_fixes_low_vectors γ (hΓ hγ)).2⟩) _ ⟨_, cone_witt_cond w hw, rfl⟩ (h_log_height_bound_11 w hw)
    convert this using 1
    simp only [c, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.mul_smul]
    rfl)
  refine ⟨S, Γ, 𝔩, 𝔫, hM, hn, cone_witt_cond, fun E hE => Submodule.finrank_mono (Submodule.span_le.2 ?_)⟩
  rintro _ ⟨B, hB, rfl⟩
  obtain ⟨x, hx, h⟩ := top g r _ Γ 𝔩 𝔫 H hn homogeneous_submodule row_op_closed bound_monotone_exponent _ hT B hB
  exact (show ev _ (theta_series_lie_algebra.toC B) ∈ E from h ▸ hE x hx)

end theta_series_lie_algebra.good_uniformization_hypotheses
