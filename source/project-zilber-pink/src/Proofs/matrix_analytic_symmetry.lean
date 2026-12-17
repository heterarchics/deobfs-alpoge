import Mathlib
import Proofs.sym_matrix_analyticity
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
variable {G g r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def analytic_matrix_symplectic (f : E → Matrix m n ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem analytic_matrix_symplectic.mul [Fintype m] {f : E → Matrix l m ℂ} {k : E → Matrix m n ℂ} (h : analytic_matrix_symplectic f x) (h' : analytic_matrix_symplectic k x) :
    analytic_matrix_symplectic (fun y => f y * k y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ => (h i a).mul (h' a j)
variable [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ}
theorem analytic_matrix_symplectic.det (h : analytic_matrix_symplectic f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem analytic_matrix_symplectic.action_preserves_membership (h : analytic_matrix_symplectic f x) (h0 : (f x).det ≠ 0) : analytic_matrix_symplectic (fun y => (f y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine (h.det.inv h0).mul (analytic_matrix_symplectic.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]
theorem analytic_matrix_symplectic.linear_combination_of_evaluations (h : analytic_matrix_symplectic f x) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (c : Matrix n n ℂ) : AnalyticAt ℝ (fun y => φ (f y - c)) x :=
  (((LinearMap.toContinuousLinearMap (φ ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).restrictScalars ℝ).analyticAt _).comp
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (h i j).sub (analyticAt_const (v := c i j)))
end

theorem analytic_at_sym_composition_matrix_analyticity_and_symmetric_bounds (x : upper_triangle_function G) : analytic_matrix_symplectic (fun y => extract_row_from_torus (sym y)) x := by
  rintro (i | i) j
  · simp only [extract_row_from_torus, fromRows_apply_inl, sym_eval_eq]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : finset_inr_univ G => ℂ) _).analyticAt x
  · exact analyticAt_const (v := (1 : triplet_structure G) i j)
theorem analytic_at_sym_composition_g_r (galois_division_valuation : complex_conjugation_axioms) {x : upper_triangle_function (g + r)} (hx : sym x ∈ extended_siegel_domain g r) : analytic_matrix_symplectic (fun y => to_onnf_abbrev (sym y)) x := by
  have h : analytic_matrix_symplectic (fun y : upper_triangle_function (g + r) => lifted_char_poly_eval (sym y)) x := by
    rintro i (j | j)
    · exact analytic_at_sym_composition_matrix_analyticity_and_symmetric_bounds x i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [lifted_char_poly_eval, fromCols_apply_inr, of_apply, Fin.addCases_left, Fin.addCases_right]
      · exact AnalyticAt.comp (g := conjCLE) (conjCLE.analyticAt _) (analytic_at_sym_composition_matrix_analyticity_and_symmetric_bounds x i (Fin.castAdd r j))
      · exact analyticAt_const
  have h' : analytic_matrix_symplectic (fun _ : upper_triangle_function (g + r) => (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ)) x := fun _ _ => analyticAt_const
  unfold to_onnf_abbrev
  exact analytic_matrix_symplectic.mul (analytic_matrix_symplectic.mul h h') (analytic_matrix_symplectic.action_preserves_membership h (galois_division_valuation g r _ hx).1)

theorem hypothesis_chain_a_matrix_analyticity_and_symmetric_bounds : hypothesis_chain_a_to_period_map_consequence := by
  intro _ c2 galois_division_valuation _ g r 𝔩 T
  have k := Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (theta_series_lie_algebra.cons_bit 𝔩)
  refine ⟨fun d e _ _ h S Γ H ⟨w_is_grade_zero, σ, h1, h2⟩ q hq => ⟨H.mem q hq, (k _).1 fun φ hφ => ?_⟩,
    fun α Δ h1 h2 h3 u hu h4 t ht => ⟨h3 t ht, (k _).1 fun φ hφ => ?_⟩⟩
  · exact c2 _ d e h S Γ H.block_to_move_alt H.conn.2 (fun p => φ (to_onnf_abbrev (sym p.2.1) - to_onnf_abbrev T)) (fun p hp =>
      AnalyticAt.comp (f := fun p : full_point (g + r) d e => p.2.1) ((analytic_at_sym_composition_g_r galois_division_valuation (H.mem p hp)).linear_combination_of_evaluations φ _)
        (analyticAt_fst.comp analyticAt_snd)) ⟨w_is_grade_zero, σ, h1, h2.mono fun w hw => ⟨hw.1, (k _).2 hw.2.2 φ hφ⟩⟩ q hq
  · exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (to_onnf_abbrev (sym (α t)) - to_onnf_abbrev T))
      (fun s hs => ((analytic_at_sym_composition_g_r galois_division_valuation (h3 s hs)).linear_combination_of_evaluations φ _).comp (h2 s hs).restrictScalars) h1 hu
      (h4.mono fun s hs => (k _).2 hs.2 φ hφ) ht

theorem alternating_bilinear_form_siegel_parabolic_covering (T T' : triplet_structure G) : tau_matrix T * extract_row_from_torus T' = T' - T := by
  rw [tau_matrix, extract_row_from_torus, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
theorem operator_det_relation {T : triplet_structure (g + r)} (h : (lifted_char_poly_eval T).det ≠ 0) : tau_matrix T * to_onnf_abbrev T = -I • tau_matrix T := by
  have e : tau_matrix T * lifted_char_poly_eval T * (fromBlocks (I • 1) 0 0 (-I • 1) : matrix_over (g + r) ℂ) = -I • (tau_matrix T * lifted_char_poly_eval T) := by
    rw [lifted_char_poly_eval, mul_fromCols, alternating_bilinear_form_siegel_parabolic_covering, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [to_onnf_abbrev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ h.isUnit]

theorem hypothesis_chain_b_matrix_analyticity_and_symmetric_bounds : hypothesis_chain_b_to_charpoly_equality := by
  intro _ galois_division_valuation _ g r 𝔩 α hα h
  have h0 := h.self_of_nhds.1
  have hs : Continuous (sym : upper_triangle_function (g + r) → _) := continuous_matrix fun i j => by
    simp only [sym_eval_eq]; exact continuous_apply _
  have t1 := (hs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hα.differentiableAt.hasDerivAt)
  have t2 : Tendsto (fun t => to_onnf_abbrev (sym (α t))) (𝓝[≠] 0) (𝓝 (to_onnf_abbrev (sym (α 0)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (analytic_at_sym_composition_g_r galois_division_valuation h0 i j).continuousAt.tendsto.comp hα.continuousAt)
  have hc : Continuous fun p : matrix_over (g + r) ℂ × triplet_structure (g + r) => (2 * I) • p.2 -
      tau_matrix (sym (α 0)) * (p.1 - to_onnf_abbrev (sym (α 0))) * (fromRows (1 : triplet_structure (g + r)) (0 : triplet_structure (g + r)) * p.2) := by
    have c1 : Continuous fun p : matrix_over (g + r) ℂ × triplet_structure (g + r) => (2 * I) • p.2 := continuous_snd.const_smul (2 * I)
    have c2 : Continuous fun p : matrix_over (g + r) ℂ × triplet_structure (g + r) => p.1 - to_onnf_abbrev (sym (α 0)) := continuous_fst.sub continuous_const
    exact c1.sub (((continuous_const (y := tau_matrix (sym (α 0)))).matrix_mul c2).matrix_mul
      ((continuous_const (y := fromRows (1 : triplet_structure (g + r)) (0 : triplet_structure (g + r)))).matrix_mul continuous_snd))
  have := (idempotent_trace_decomposition 𝔩 (sym (α 0))).closed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp (t2.prodMk_nhds t1)) (by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    have a1 : tau_matrix (sym (α 0)) * (to_onnf_abbrev (sym (α t)) - to_onnf_abbrev (sym (α 0))) * extract_row_from_torus (sym (α 0)) ∈ idempotent_trace_decomposition 𝔩 (sym (α 0)) := by
      refine Submodule.span_induction (p := fun A _ => tau_matrix (sym (α 0)) * A * extract_row_from_torus (sym (α 0)) ∈ idempotent_trace_decomposition 𝔩 (sym (α 0)))
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht.2
      · rintro _ ⟨A, hA, rfl⟩; exact Submodule.subset_span ⟨A, hA, rfl⟩
      · rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ha hb
      · rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    have a2 : to_onnf_abbrev (sym (α t)) * extract_row_from_torus (sym (α t)) = I • extract_row_from_torus (sym (α t)) := (((galois_division_valuation g r _ ht.1).2.1 _).2 rfl).1
    have a3 : sym (t⁻¹ • (α (0 + t) - α 0)) = t⁻¹ • (sym (α t) - sym (α 0)) := by ext i j; simp [sym_eval_eq]
    have a_le_t_minus_invR_times_J_with_Q : fromRows (1 : triplet_structure (g + r)) (0 : triplet_structure (g + r)) * (sym (α t) - sym (α 0)) = extract_row_from_torus (sym (α t)) - extract_row_from_torus (sym (α 0)) := by
      rw [fromRows_mul]; ext (i | i) j <;> simp [extract_row_from_torus]
    have ackermann_bound_by_A : tau_matrix (sym (α 0)) * (to_onnf_abbrev (sym (α t)) - to_onnf_abbrev (sym (α 0))) * extract_row_from_torus (sym (α t)) = (2 * I) • (sym (α t) - sym (α 0)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, operator_det_relation (galois_division_valuation g r _ h0).1, Matrix.mul_smul, Matrix.smul_mul, alternating_bilinear_form_siegel_parabolic_covering]
      module
    simp only [Function.comp_apply]
    rw [a3, Matrix.mul_smul, Matrix.mul_smul, a_le_t_minus_invR_times_J_with_Q, Matrix.mul_sub _ (extract_row_from_torus _), ackermann_bound_by_A, smul_comm (2 * I), ← smul_sub, sub_sub_cancel]
    exact Submodule.smul_mem _ _ a1)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)).1 this

end theta_series_lie_algebra.good_uniformization_hypotheses.compatible_embedding_structure
