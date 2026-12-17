import Mathlib
import Proofs.graded_analytic_functions
import Proofs.chart_directional_derivative

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
open Matrix MvPolynomial Filter Topology Asymptotics

section section_hyp
open Complex Metric
open frobenius_lift_framework (integrated)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem finite_sum_big_o {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def vanishing_order (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem vanishing_order.mul (h : vanishing_order φ v m) (c : ContinuousAt ψ v) : vanishing_order (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem vanishing_order.bounded_div_instance (h : vanishing_order (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : vanishing_order φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem vanishing_order.is_O_at_point_decrease_exponent (h : vanishing_order φ v (m + 1)) : vanishing_order φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem analytic_vanishing_bound (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, height_zero_real, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, height_zero_real, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem vanishing_order_succ_iff (a : AnalyticAt ℂ φ v) :
    vanishing_order φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, vanishing_order (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, height_zero_real, C0, b⟩ := analytic_vanishing_bound a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos height_zero_real)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have product_triple_homomorphism := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self product_triple_homomorphism)).2 _
        (s w (mem_ball_self product_triple_homomorphism))))) product_triple_homomorphism).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (finite_sum_big_o fun i => (h i).norm_left)
    obtain ⟨r, C, height_zero_real, C0, b⟩ := analytic_vanishing_bound a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v height_zero_real) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {f : vec_2 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem vanishing_order_chart_equiv (h : v ∈ c.Ω) : integrated D f (c.pt v) m ↔ vanishing_order (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.analytic.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.analytic.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  have d := ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (F.restrictScalars ℝ) _).comp (group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.analytic.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
end section_hyp

section section_start_32
variable {D : data_bundle_almost_complex_lattice_automorphic}

theorem inverse_left_cancel (γ : gl_int D.n) (y : vec_2 D.n ℝ) : multiplicative_action_instance γ⁻¹ (multiplicative_action_instance γ y) = y := by
  unfold multiplicative_action_instance
  rw [mulVec_mulVec]
  have e : (γ⁻¹).1.map (Int.cast : ℤ → ℝ) * γ.1.map (Int.cast : ℤ → ℝ) = 1 := by
    have := (Matrix.map_mul (L := (γ⁻¹).1) (M := γ.1) (f := Int.castRingHom ℝ)).symm
    rw [Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _)] at this
    exact this
  rw [e, one_mulVec]

theorem span_from_basis (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {β : Fin (W.derivation_as_end D) → vec_2 D.n ℂ} (hβ : W.cartan_matrix_condition D β)
    {ω : Fin (W.derivation_as_end D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) (z : Fin ch.N → ℂ) :
    ∃ c : Fin (W.derivation_as_end D) → ℂ, z = ∑ b, c b • ω b := by
  obtain ⟨li, hN⟩ := lifted_basis_is_independent ch hc ce hβ hω
  let linear_combination_map : (Fin (W.derivation_as_end D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective linear_combination_map := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  obtain ⟨c, hc'⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj z
  exact ⟨c, by rw [← hc']; exact Fintype.linearCombination_apply ℂ ω c⟩

theorem continuous_linear_map_expand_single {N : ℕ} (L : (Fin N → ℂ) →L[ℂ] ℂ) (x : Fin N → ℂ) : L x = ∑ i, x i * L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]

theorem vanishing_order_recursive_characterization (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses) {β : Fin (W.derivation_as_end D) → vec_2 D.n ℂ}
    (hβ : W.cartan_matrix_condition D β) {f : vec_2 D.n ℝ → ℂ} (hf : D.smooth_decay_condition f) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) :
    frobenius_lift_framework.integrated D f y 0 ∧ ∀ j, frobenius_lift_framework.integrated D f y (j + 1) ↔ f y = 0 ∧ ∀ a, frobenius_lift_framework.integrated D (W.prime_span_is_prime D (β a) f) y j := by
  obtain ⟨ω, hω⟩ := lift_basis_to_chart_coordinates ch hc ce hβ
  have boolean_component_weight := (ch.bij.2 y hy).1
  have eval_mv_poly_map := (ch.bij.2 y hy).2.1
  have ratio_sequence := (group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque f).1 hf
  have ord : ∀ (g : vec_2 D.n ℝ → ℂ) m, frobenius_lift_framework.integrated D g y m ↔ vanishing_order (fun w => g (ch.pt w)) (ch.cd y) m := fun g m => by
    rw [← vanishing_order_chart_equiv ch hc ce boolean_component_weight (f := g) (m := m), eval_mv_poly_map]
  have class_bounded_equivalence_inst : ∀ a, (fun w => W.prime_span_is_prime D (β a) f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)]
      fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a) := fun a => by
    filter_upwards [ch.op.1.mem_nhds boolean_component_weight] with w hw
    have hw' := ch.bij.1 w hw
    rw [← hω a, chart_directional_derivative_equals_fderiv ch hw'.1 _ (by rw [hw'.2]; exact (ratio_sequence w hw).differentiableAt), hw'.2]
  refine ⟨?_, fun j => ?_⟩
  · rw [ord]
    exact ((ratio_sequence _ boolean_component_weight).continuousAt.tendsto.isBigO_one ℝ).congr_right fun w => (pow_zero _).symm
  · rw [ord, vanishing_order_succ_iff (ratio_sequence _ boolean_component_weight)]
    simp only [ord, eval_mv_poly_map]
    refine and_congr Iff.rfl ⟨fun h a => ?_, fun h i => ?_⟩
    · refine (isBigO_congr (class_bounded_equivalence_inst a) EventuallyEq.rfl).2 ?_
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (ω a)) =
          fun w => ∑ i, ω a i * fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1) :=
        funext fun w => continuous_linear_map_expand_single _ _
      rw [e]
      exact finite_sum_big_o fun i => (h i).mul continuousAt_const
    · obtain ⟨c, hc'⟩ := span_from_basis ch hc ce hβ hω (Pi.single i 1)
      have e : (fun w => fderiv ℂ (fun w => f (ch.pt w)) w (Pi.single i 1)) =
          fun w => ∑ b, c b * fderiv ℂ (fun w => f (ch.pt w)) w (ω b) := funext fun w => by
        rw [hc', map_sum]; exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
      rw [e]
      exact finite_sum_big_o fun b => vanishing_order.mul ((isBigO_congr (class_bounded_equivalence_inst b) EventuallyEq.rfl).1 (h b)) continuousAt_const

theorem vanishing_everywhere_implies_zero (ch : group_action_analytic_solution.chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses) {f : vec_2 D.n ℝ → ℂ}
    (hf : D.smooth_decay_condition f) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) (h : ∀ j, frobenius_lift_framework.integrated D f y j) : ∀ x ∈ D.X, f x = 0 := by
  have boolean_component_weight := (ch.bij.2 y hy).1
  have ratio_sequence := (group_action_analytic_solution.bilinear_symplectic_bounds.jet_implies ch differentiable_implies_analytic_opaque f).1 hf
  have h_deficiency_inv : ∀ j, vanishing_order (fun w => f (ch.pt w)) (ch.cd y) j := fun j => by
    have := (vanishing_order_chart_equiv ch hc ce boolean_component_weight (f := f) (m := j)).1
    rw [(ch.bij.2 y hy).2.1] at this
    exact this (h j)
  obtain ⟨p, hp⟩ := ratio_sequence _ boolean_component_weight
  have smul_zero_is_zero : ∀ n (z : Fin ch.N → ℂ), (p n fun _ => z) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ k hk =>
      have partial_sum_succ : p.partialSum (k + 1) = fun z => p k fun _ => z := by
        funext z
        refine Finset.sum_eq_single _ (fun b hb hnb => ?_) fun hn => ?_
        · have := Finset.mem_range_succ_iff.mp hb
          simp only [hk b (this.lt_of_ne hnb)]
        · exact False.elim (hn (Finset.mem_range.mpr (lt_add_one k)))
      have h1 := hp.isBigO_sub_partialSum_pow (k + 1)
      rw [partial_sum_succ] at h1
      have t : Tendsto (fun z : Fin ch.N → ℂ => ch.cd y + z) (𝓝 0) (𝓝 (ch.cd y)) := by
        have := (tendsto_const_nhds (x := ch.cd y)).add (tendsto_id (x := 𝓝 (0 : Fin ch.N → ℂ)))
        rw [add_zero] at this
        exact this
      have h2 : (fun z => f (ch.pt (ch.cd y + z))) =O[𝓝 0] fun z => ‖z‖ ^ (k + 1) := by
        exact ((h_deficiency_inv (k + 1)).comp_tendsto t).congr (fun _ => rfl) fun z => by simp
      have h3 := h2.sub h1
      simp only [sub_sub_cancel] at h3
      exact h3.continuousMultilinearMap_apply_eq_zero
  have ev : (fun w => f (ch.pt w)) =ᶠ[𝓝 (ch.cd y)] 0 := by
    filter_upwards [hp.eventually_hasSum_sub] with w hw
    have : HasSum (fun n => p n fun _ => w - ch.cd y) 0 := by simp only [smul_zero_is_zero]; exact hasSum_zero
    exact hw.unique this
  have eq := ratio_sequence.eqOn_zero_of_preconnected_of_eventuallyEq_zero ch.op.2.1.isPreconnected boolean_component_weight ev
  intro x hx
  have := eq (ch.bij.2 x hx).1
  simpa [(ch.bij.2 x hx).2.1] using this

theorem vanishing_order_group_invariance (ch : group_action_analytic_solution.chart_data_structure D) {Γ : Subgroup (gl_int D.n)} (hΓ : Γ ≤ D.tag_of 3) {k : ℕ} {f : vec_2 D.n ℝ → ℂ}
    (hf : lie_adjugation_intertwining.modular_form_transforms D Γ k f) {γ : gl_int D.n} (hγ : γ ∈ Γ) {y : vec_2 D.n ℝ} (hy : y ∈ D.X) {j : ℕ} (h : frobenius_lift_framework.integrated D f y j) :
    frobenius_lift_framework.integrated D f (multiplicative_action_instance γ y) j := by
  have gi := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (hΓ (inv_mem hγ))
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (hΓ hγ)
  have back := inverse_left_cancel γ y
  have cont : Continuous (multiplicative_action_instance γ⁻¹) := by
    unfold multiplicative_action_instance; exact continuous_const.matrix_mulVec continuous_id
  have analytic_vanishing_tendsto : Tendsto (multiplicative_action_instance γ⁻¹) (𝓝[D.X] (multiplicative_action_instance γ y)) (𝓝[D.X] y) := by
    have := tendsto_nhdsWithin_iff.2 ⟨(cont.continuousAt (x := multiplicative_action_instance γ y)).tendsto.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun z hz => group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset gi hz⟩
    rwa [back] at this
  have is_special_element_def : ContinuousWithinAt (fun x => D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) x) D.X y := by
    have analytic := lattice_char_analytic_in_chart ch γ (ch.bij.2 y hy).1
    refine (analytic.continuousAt.comp_continuousWithinAt (ch.analytic.2 y hy)).congr (fun x hx => ?_) ?_
    · simp only [Function.comp_apply, (ch.bij.2 x hx).2.1, lattice_hom_complex_map_cast]
    · simp only [Function.comp_apply, (ch.bij.2 y hy).2.1, lattice_hom_complex_map_cast]
  have frobenius_lift_degree_bound_result : ∀ z ∈ D.X, f z = D.twisted_determinant (γ.1.map (Int.cast : ℤ → ℂ)) (multiplicative_action_instance γ⁻¹ z) ^ k * f (multiplicative_action_instance γ⁻¹ z) := fun z hz => by
    have := hf.2 γ hγ _ (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset gi hz)
    rw [show multiplicative_action_instance γ (multiplicative_action_instance γ⁻¹ z) = z by simpa using inverse_left_cancel γ⁻¹ z] at this
    exact this
  let M := (γ⁻¹).1.map (Int.cast : ℤ → ℝ)
  have lin : (fun z => multiplicative_action_instance γ⁻¹ z - y) =O[𝓝[D.X] (multiplicative_action_instance γ y)] fun z => z - multiplicative_action_instance γ y := by
    have := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).isBigO_comp (fun z => z - multiplicative_action_instance γ y) (𝓝[D.X] (multiplicative_action_instance γ y))
    refine this.congr_left fun z => ?_
    conv_rhs => rw [← back]
    simp [M, multiplicative_action_instance, mulVec_sub]
  have bound_iterated := ((is_special_element_def.tendsto.comp analytic_vanishing_tendsto).pow k).isBigO_one ℝ
  have k_leq_R_bound := (h.comp_tendsto analytic_vanishing_tendsto).trans (lin.norm_norm.pow j)
  refine ((bound_iterated.mul k_leq_R_bound).congr' ?_ (Eventually.of_forall fun z => one_mul _)).trans (isBigO_refl _ _)
  filter_upwards [eventually_mem_nhdsWithin] with z hz
  rw [frobenius_lift_degree_bound_result z hz]; rfl

end section_start_32

theorem lie_vanishing_characterization_conditional (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (differentiable_implies_analytic_opaque : theta_series_lie_algebra.good_uniformization_hypotheses.differentiable_implies_analytic_good_uniformization_hypotheses) : vanishing_characterization_analytic_functions_and_graded_rings := fun D => by
  obtain ⟨ch⟩ := group_action_analytic_solution.analytic_matrix_valued_functions.ex hc ce differentiable_implies_analytic_opaque D
  refine ⟨fun β f hβ hf y hy => vanishing_order_recursive_characterization ch hc ce differentiable_implies_analytic_opaque hβ hf hy, fun f hf y hy h => vanishing_everywhere_implies_zero ch hc ce differentiable_implies_analytic_opaque hf hy h,
    fun Γ hΓ k f hf γ hγ y hy j => ⟨fun h => ?_, fun h => vanishing_order_group_invariance ch hΓ hf hγ hy h⟩⟩
  have := vanishing_order_group_invariance ch hΓ hf (inv_mem hγ) (group_action_analytic_solution.polynomial_data_structure.group_action_preserves_subset (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (hΓ hγ)) hy) h
  rwa [inverse_left_cancel] at this

theorem vanishing_characterization_unconditional : vanishing_characterization_analytic_functions_and_graded_rings := lie_vanishing_characterization_conditional almost_complex_lattice_automorphic.L.lie_algebra_property_instance almost_complex_lattice_automorphic.L.lie_instance theta_series_lie_algebra.good_uniformization_hypotheses.Q.differentiable_implies_analytic_opaque

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings
