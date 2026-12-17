import Proofs.galois_vanishing_transfer
import Proofs.algebraic_closure_countability_3
import Proofs.vanishing_set_valuation
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Filter Topology Asymptotics Metric
open frobenius_lift_framework (integrated)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant relation_M_transitive relation_M_symmetric congruent_mod_N_refl approx_cong_mul)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def)
open transcendence_flatness_framework.P (wronskian_det_formula scalar_factor_pulls_from_vandermonde iterated_product_property componentwise_preserves_property exists_beta_commutation)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem finsum_is_O_of_each_is_O {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def is_O_at_point (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem is_O_at_point.mul (h : is_O_at_point φ v m) (c : ContinuousAt ψ v) : is_O_at_point (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem is_O_at_point.bounded_div_instance (h : is_O_at_point (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : is_O_at_point φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem is_O_at_point.is_O_at_point_decrease_exponent (h : is_O_at_point φ v (m + 1)) : is_O_at_point φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem analytic_at_big_O_coefficient_bound (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, height_zero_real, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, height_zero_real, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem is_O_at_succ_iff_vanishing_and_derivative_O (a : AnalyticAt ℂ φ v) :
    is_O_at_point φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, is_O_at_point (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, height_zero_real, C0, b⟩ := analytic_at_big_O_coefficient_bound a h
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
      (finsum_is_O_of_each_is_O fun i => (h i).norm_left)
    obtain ⟨r, C, height_zero_real, C0, b⟩ := analytic_at_big_O_coefficient_bound a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v height_zero_real) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : data_bundle_almost_complex_lattice_automorphic} (c : chart_data_structure D) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {f : vec_2 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem chart_transfer_is_O_at_point (h : v ∈ c.Ω) : integrated D f (c.pt v) m ↔ is_O_at_point (fun w => f (c.pt w)) v m := by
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
theorem analytic_vanishing_under_lie_hypotheses (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) : analytic_vanishing_characterization := ⟨fun _ c _ _ h _ => chart_transfer_is_O_at_point c hc ce h, fun _ _ _ _ => is_O_at_succ_iff_vanishing_and_derivative_O⟩

def b_jacobi_identity (f : vec_2 D.n ℝ → ℂ) (w : Fin c.N → ℂ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f (c.pt w)) fun p => fderiv ℂ (fun v => f (c.pt v)) w (Pi.single p 1)
variable {c} {G : Fin (c.N + 1) → vec_2 D.n ℝ → ℂ}
theorem cons_fderiv_continuous_at (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : Fin (c.N + 1)) : ContinuousAt (fun w => b_jacobi_identity c f w b) v :=
  Fin.cases a.continuousAt (fun _ => a.fderiv.continuousAt.clm_apply continuousAt_const) b
theorem jacobian_determinant_identity_quadratic_form_packing_bounds (h : v ∈ c.Ω) : taylor_determinant c G (c.pt v) = (of fun i => b_jacobi_identity c (G i) v).det := by
  rw [taylor_determinant, (c.bij.1 v h).2]; rfl
theorem update_cramer_rule (h : v ∈ c.Ω) (a : Fin (c.N + 1)) :
    taylor_determinant c (Function.update G a f) (c.pt v) = (of fun i => b_jacobi_identity c (G i) v)ᵀ.cramer (b_jacobi_identity c f v) a := by
  rw [jacobian_determinant_identity_quadratic_form_packing_bounds h, cramer_transpose_apply]
  exact congrArg det (Function.comp_update (b_jacobi_identity c · v) G a f)
variable (h : v ∈ c.Ω) (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : ∀ i, AnalyticAt ℂ (fun v => G i (c.pt v)) v)
include h a b
theorem vanishing_order_update_preserves (o : is_O_at_point (fun w => f (c.pt w)) v (m + 1)) (i : Fin (c.N + 1)) :
    is_O_at_point (fun w => taylor_determinant c (Function.update G i f) (c.pt w)) v m := by
  have k : ContinuousAt (fun w => (of fun i => b_jacobi_identity c (G i) w)ᵀ.adjugate) v := (continuous_id.matrix_adjugate).continuousAt.comp
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => cons_fderiv_continuous_at (b i) j)
  exact (finsum_is_O_of_each_is_O fun j => is_O_at_point.mul (φ := fun w => b_jacobi_identity c f w j) (Fin.cases o.is_O_at_point_decrease_exponent ((is_O_at_succ_iff_vanishing_and_derivative_O a).1 o).2 j)
    (continuousAt_pi.1 (continuousAt_pi.1 k i) j)).congr' ((c.op.1.eventually_mem h).mono fun w q =>
      ((update_cramer_rule q i).trans (congrFun (cramer_eq_adjugate_mulVec _ _) i)).symm) .rfl
theorem vanishing_order_from_cramer (z : f (c.pt v) = 0) (n : taylor_determinant c G (c.pt v) ≠ 0) (o : ∀ i, is_O_at_point (fun w => taylor_determinant c (Function.update G i f) (c.pt w)) v m) :
    is_O_at_point (fun w => f (c.pt w)) v (m + 1) := (is_O_at_succ_iff_vanishing_and_derivative_O a).2 ⟨z, fun p => is_O_at_point.bounded_div_instance (ψ := fun w => (of fun i => b_jacobi_identity c (G i) w)ᵀ.det)
  ((finsum_is_O_of_each_is_O fun i => (o i).mul (cons_fderiv_continuous_at (b i) p.succ)).congr' ((c.op.1.eventually_mem h).mono
    fun w q => (Finset.sum_congr rfl fun i _ => congrArg (b_jacobi_identity c (G i) w p.succ * ·) (update_cramer_rule q i)).trans
      (congrFun (mulVec_cramer (of fun i => b_jacobi_identity c (G i) w)ᵀ (b_jacobi_identity c f w)) p.succ)) .rfl)
  ((continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => cons_fderiv_continuous_at (b i) j))
  (((det_transpose _).trans (jacobian_determinant_identity_quadratic_form_packing_bounds h).symm).trans_ne n)⟩

omit h a b in
theorem main_composite_vanishing_transfer (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (product_height : group_action_analytic_solution.m_property) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : transfer_structure_congruence.nonvanishing_jacobian_condition)
    (disjoint_complement_and_subgroup : transfer_structure_congruence.determinant_cross_symmetry) : forall_D_t_T_o_m_x_R := by
  intro D C σ y y' u N m w ι F F' p d power_p_minus_one_in_closure mk
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨-, -, -, -, jet_implies⟩ := product_height D c
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, wt⟩ := B.full
  have list_to_fin_function : ∀ i, D.symplectic_change_of_basis N k fun x => C.θ 3 x i := fun i => ⟨B.jet_implies i, fun γ g => (componentwise_preserves_property wt i).2 γ (transfer_structure_congruence.set_antitone_in_M d g)⟩
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ mk
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  obtain ⟨v', h', rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y' := ⟨_, (c.bij.2 y' hy').1, (c.bij.2 y' hy').2.1⟩
  induction m generalizing w ι with
  | zero => exact fun theta_specialization _ _ i _ => (chart_transfer_is_O_at_point c hc ce h').2 ((((jet_implies _).1 (theta_specialization i).2.1.1 _ h').continuousAt.tendsto.isBigO_one
      ℝ).congr_right fun _ => (pow_zero _).symm)
  | succ m ih =>
    intro theta_specialization ne par i o
    let G : (ι → vec_2 D.n ℝ → ℂ) → ι × Fin (C.r 3) → vec_2 D.n ℝ → ℂ := fun F q x => F q.1 x * C.θ 3 x q.2
    have product_at_index_definition : ∀ q, D.symplectic_change_of_basis N (w + k) (G F q) ∧ D.symplectic_change_of_basis N (w + k) (G F' q) := fun q =>
      ⟨Z.OpSubgroupStructure.bounded_fn_mul (theta_specialization _).1 (list_to_fin_function _), Z.OpSubgroupStructure.bounded_fn_mul (theta_specialization _).2 (list_to_fin_function _)⟩
    have nz : ∀ F : ι → vec_2 D.n ℝ → ℂ, (∀ i, D.symplectic_change_of_basis N w (F i)) → ∀ x ∈ D.X, ∀ j, F j x ≠ 0 → ∃ J, taylor_determinant c (G F ∘ J) x ≠ 0 :=
      fun F a x hx j n => let ⟨I, e⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c x hx).2
        ⟨fun l => (j, I l), (scalar_factor_pulls_from_vandermonde c hc ce cn hx (a j).1.1 fun l => (B.jet_implies (I l)).1).trans_ne
          (mul_ne_zero (pow_ne_zero _ n) e)⟩
    have gp : ∀ x x', C.transfer_relation_at_N σ u N x x' → valid_params_probabilistic_independence_bounds (fun J => σ (taylor_determinant c (G F ∘ J) x)) fun J => taylor_determinant c (G F' ∘ J) x' := by
      rintro x x' ⟨u', q, g⟩
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ q
      obtain ⟨j, n⟩ := ne x hx
      obtain ⟨s, s0, e⟩ := par x x' ⟨u', q, g⟩
      obtain ⟨I, hI⟩ := nz F (fun i => (theta_specialization i).1) x hx j n
      obtain ⟨I', hI'⟩ := nz F' (fun i => (theta_specialization i).2) x' hx' j ((congrFun e j).trans_ne
        (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
      have := exists_beta_commutation (disjoint_complement_and_subgroup D C c σ x x' u' N _ _ _ _ p d q product_at_index_definition fun z z' ⟨t, a, b⟩ => by
        obtain ⟨s, s0, e⟩ := par z z' ⟨t, a, relation_M_transitive b g⟩
        obtain ⟨-, -, s', s1, e'⟩ := (C.ex 3 σ three_pos dvd_rfl power_p_minus_one_in_closure).2 z z' t a (C.wf _ _ _ _ a).2.2.1
        exact ⟨s * s', mul_ne_zero s0 s1, funext fun l => (congrArg₂ (· * ·) (congrFun e l.1) (congrFun e' l.2)).trans
          ((mul_mul_mul_comm _ _ _ _).trans (congrArg _ (map_mul σ _ _).symm))⟩) hI
        (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
      exact ⟨_, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), funext this⟩
    obtain ⟨s, s0, e⟩ := par _ _ ⟨u, mk, congruent_mod_N_refl⟩
    obtain ⟨j, n⟩ := ne _ hy
    obtain ⟨J, left_kernel_of_one_minus_eps⟩ := nz F' (fun i => (theta_specialization i).2) _ hy' j ((congrFun e j).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
    obtain ⟨l, coordinate_cell⟩ := Function.ne_iff.1 (B.model.ne _ hy')
    have t := fun l => (jet_implies _).1 (B.jet_implies l).1
    rw [chart_transfer_is_O_at_point c hc ce h] at o
    refine (chart_transfer_is_O_at_point c hc ce h').2 (is_O_at_point.bounded_div_instance (((vanishing_order_from_cramer (f := G F' (i, l)) (G := G F' ∘ J) h' ((jet_implies _).1 (product_at_index_definition _).2.1.1 _ h')
      (fun _ => (jet_implies _).1 (product_at_index_definition _).2.1.1 _ h') (mul_eq_zero_of_left ((congrFun e i).trans (mul_eq_zero_of_right s
        ((map_eq_zero σ).2 (o.eq_zero_imp.self_of_nhds (by simp))))) _) left_kernel_of_one_minus_eps fun a => ?_).congr_left
          fun _ => mul_comm _ _)) (t l _ h').continuousAt coordinate_cell)
    rw [← Function.comp_update, ← chart_transfer_is_O_at_point c hc ce h']
    refine ih _ _ (fun J => taylor_determinant c (G F ∘ J)) (fun J => taylor_determinant c (G F' ∘ J)) (fun J => ⟨iterated_product_property c wo fun _ => (product_at_index_definition _).1,
      iterated_product_property c wo fun _ => (product_at_index_definition _).2⟩) (fun x hx => (ne x hx).elim (nz F (fun i => (theta_specialization i).1) x hx)) gp _ ?_
    beta_reduce
    rw [chart_transfer_is_O_at_point c hc ce h, Function.comp_update]
    exact vanishing_order_update_preserves (G := G F ∘ J) h ((jet_implies _).1 (product_at_index_definition _).1.1.1 _ h) (fun _ => (jet_implies _).1 (product_at_index_definition _).1.1.1 _ h)
      ((o.mul (t l _ h).continuousAt).congr_left fun _ => mul_comm _ _) a

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
