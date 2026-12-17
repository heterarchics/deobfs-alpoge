import Proofs.multilinear_series_product
import Proofs.projector_transform_id
import Proofs.entrywise_matrix_regularity

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.level_k_data
open Matrix Filter Topology Metric
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (conjugate_matrix_is_idempotent uniform_ball)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V)
variable {D : data_bundle_almost_complex_lattice_automorphic} (K : matrix_inverse_data D) {y : vec_2 D.n ℝ} {f : function_fin_to_complex D} {k : ℕ}

abbrev power_inequality_bounds_2 (y : vec_2 D.n ℝ) (k : ℕ) := bracket_structure (fun x z : ℂ × vec_2 D.n ℂ => (0, ad D.L ℂ x.2 *ᵥ z.2))
  {x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.filter_add_step y * ad D.L ℂ x.2).trace} (1, 0) k
abbrev property_z_monotone_in_R (l : Fin D.n) : ℂ × vec_2 D.n ℂ := (0, Pi.single l 1)
abbrev restrict_last_coords (i : Fin K.N) : ℂ × vec_2 D.n ℂ := (0, K.B *ᵥ Pi.single i 1)
theorem tangent_coefficient_evaluation (minimal_bound_implies_main : structure_full_axioms) (hy : y ∈ D.X) {s : ℂ} (s0 : s ≠ 0) (h : analytic_at_point_galois_descent_framework D f y) :
    power_inequality_bounds_2 y k fun w => cons_vector_def K.V w (K.hat k f) (s, K.cd y) := by
  obtain ⟨analytic, li, cm, -, r⟩ := minimal_bound_implies_main D K
  obtain ⟨i, e⟩ := (r y hy).2 s
  have v := fun x => analytic x (s, K.cd y)
  have a := iterated_deriv_analytic v (((e k f).1 s0).1 h)
  have c : ∀ x w F, cons_vector_def K.V (x :: w) F = dvd_map K.V x (cons_vector_def K.V w F) := fun _ _ _ => rfl
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩
  · simp only [iterated_derivative_append]
    refine Eq.trans (congrArg (cons_vector_def K.V u · _) (funext fun q => ?_)) (multilinear_series_additive v (a (x :: w)) (a (z :: w)) u).eq_of_nhds
    rw [c, dvd_map, (li q).1.map_add, map_add]; rfl
  · simp only [iterated_derivative_append]
    refine Eq.trans (congrArg (cons_vector_def K.V u · _) (funext fun q => ?_)) (congrFun (hat_eval_smul_analytic t u) _)
    rw [c, dvd_map, (li q).1.map_smul, map_smul]; rfl
  · simp only [iterated_derivative_append]
    exact sub_eq_iff_eq_add'.2 (eq_add_neg_of_add_eq ((multilinear_series_additive v (a _) (a _) u).symm.trans (function_agreement_preserves_evaluation
      ((a w).eventually_analyticAt.mono fun q b => add_eq_of_eq_add_neg (sub_eq_iff_eq_add'.1 (cm x z q _ b))) u)).eq_of_nhds)
  · beta_reduce
    rw [c, dvd_map, show x = (x.1, 0) + (0, x.2) by simp, (li _).1.map_add, i _ m.1, ← (li _).1.map_add, m.2, Prod.mk_add_mk,
      add_neg_cancel, add_zero, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
  · rw [iterated_derivative_append]
    refine (function_agreement_preserves_evaluation ((e k f).2 h _) w).eq_of_nhds.trans
      (Eq.trans (congrArg (cons_vector_def K.V w · _) (funext fun q => ?_)) (congrFun (hat_eval_smul_analytic (k : ℂ) w) _))
    simp only [matrix_inverse_data.hat, matrix_inverse_data.seminorm_vanishes_on_j, dvd_map, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Prod.mk_zero_zero, (li _).1.map_zero, map_zero]
    ring
theorem phi_mul_vec_compat (σ : ℂ ≃+* ℂ) (G : sq_matrix D.n ℂ) (v : vec_2 D.n ℂ) : G.map σ *ᵥ (σ ∘ v) = σ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec (σ : ℂ →+* ℂ) G v j).symm
include K in
theorem analytic_transfer_via_equiv (over_matrix_identity : jet_bundle_axioms) (d : compatible_data D) {ν} (h : power_inequality_bounds_2 d.y' k ν) : power_inequality_bounds_2 d.y k fun w => d.σ.symm (ν (w.map d.τ)) := by
  refine ⟨fun u w => ⟨fun x z => ?_, fun t x => ?_⟩, fun u x z w => ?_, fun x m w => ?_, fun w => ?_⟩ <;>
    simp only [List.map_append, List.map_cons]
  · rw [show d.τ (x + z) = d.τ x + d.τ z from Prod.ext (map_add d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_add d.σ _ _)).trans (mulVec_add d.h (d.σ ∘ x.2) (d.σ ∘ z.2))), (h.lin _ _).map_add, map_add]
  · rw [show d.τ (t • x) = d.σ t • d.τ x from Prod.ext (map_mul d.σ _ _)
      ((congrArg d.h.mulVec (funext fun _ => map_mul d.σ _ _)).trans (mulVec_smul d.h (d.σ t) (d.σ ∘ x.2))), (h.lin _ _).map_smul, smul_eq_mul, map_mul, d.σ.symm_apply_apply, smul_eq_mul]
  · rw [← map_sub, h.swap_flag, map_neg]
    simp only [compatible_data.τ, map_zero]
    rw [mulVec_mulVec, ← d.ok.2.2.1.2, ← mulVec_mulVec, ← phi_mul_vec_compat, show ad D.L ℂ (d.σ ∘ x.2) = (ad D.L ℂ x.2).map d.σ by
      ext i j; simp [ad, Matrix.sum_apply]]
  · obtain ⟨a, b⟩ := (over_matrix_identity D K d).2.2.1 x.2
    rw [h.iso (d.τ x) ⟨a.1 m.1, (congrArg _ m.2).trans (b m.1)⟩, map_zero]
  · rw [show d.τ (1, 0) = (1, 0) from Prod.ext (map_one d.σ)
      ((congrArg d.h.mulVec (funext fun _ => map_zero d.σ)).trans (mulVec_zero _)), List.map_nil, h.exists_derivative_operator, map_mul, map_natCast]
theorem sum_smul_basis_eq_matrix_vec_mul (v : Fin K.N → ℂ) : ∑ i, v i • restrict_last_coords K i = (0, K.B *ᵥ v) := by
  conv_rhs => rw [pi_eq_sum_univ' v, mulVec_sum]
  simp only [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero, mulVec_smul, and_self]
theorem scaled_sum_in_span (ch : N.arc_relation_property) (hy : y ∈ D.X) (x : ℂ × vec_2 D.n ℂ) : x ∈ Submodule.span ℂ (insert (1, 0)
    ({x | D.pm y *ᵥ x.2 = 0 ∧ x.1 = (D.filter_add_step y * ad D.L ℂ x.2).trace} ∪ Set.range (restrict_last_coords K))) := by
  have d := (((ch D).1 _ zero_mem_V).2 y hy).2.2.1
  have q : D.pm y * D.pm y = D.pm y := conjugate_matrix_is_idempotent (uniform_ball hy)
  obtain ⟨η, e⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) x.2
  obtain ⟨z, hz⟩ : ∃ z, z = x.2 - K.B *ᵥ K.A *ᵥ η := ⟨_, rfl⟩
  rw [show x = (x.1 - (D.filter_add_step y * ad D.L ℂ z).trace) • (1, 0) + (((D.filter_add_step y * ad D.L ℂ z).trace, z) + ∑ i, (K.A *ᵥ η) i • restrict_last_coords K i) by
    rw [sum_smul_basis_eq_matrix_vec_mul]; simp [hz]]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))) (add_mem (Submodule.subset_span
    (.inr (.inl ⟨?_, rfl⟩))) (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (.inr (.inr ⟨i, rfl⟩)))))
  rw [hz, ← e, mulVec_mulVec, K.ad_orthogonality.2, ← sub_mulVec, mulVec_mulVec, mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_sub _ 1 (D.pm y), q,
    mul_one, sub_self, zero_mul, add_zero, sub_self, zero_mulVec]
variable (k f y) in
def co_y_x_fixed_by_l_and_pm (h : sq_matrix D.n ℂ) (σ : ℂ ≃+* ℂ) (w : List (Fin K.N)) : ℂ :=
  iterated_power_tower_bounded_height_finiteness (fun l i => (h⁻¹ * K.B) l i) w fun u => σ (cons_vector_def K.V (u.map property_z_monotone_in_R) (K.hat k f) (1, K.cd y))
theorem slice (minimal_bound_implies_main : structure_full_axioms) {F : ℂ × (Fin K.N → ℂ) → ℂ} {s v} (a : AnalyticAt ℂ F (s, v)) (w : List (Fin K.N)) :
    cons_vector_def compose_single w (fun v => F (s, v)) v = cons_vector_def K.V (w.map (restrict_last_coords K)) F (s, v) := (pull (W := compose_single) (β := restrict_last_coords K)
  (fun x => (minimal_bound_implies_main D K).1 x _) rfl _ (hasFDerivAt_prodMk_right s) (fun _ _ => (((minimal_bound_implies_main D K).2.1 _).2 _).symm) a w).eq_of_nhds
theorem scaled_vector_equals_b {h : sq_matrix D.n ℂ} (u : IsUnit h.det) (i : Fin K.N) :
    restrict_last_coords K i = ∑ l, (h⁻¹ * K.B) l i • ((0, h *ᵥ Pi.single l 1) : ℂ × vec_2 D.n ℂ) := by
  refine Prod.ext (by simp [Prod.fst_sum]) (funext fun j => ?_)
  have := congrFun (congrFun (mul_nonsing_inv_cancel_left h K.B u) j) i
  simpa [Prod.snd_sum, mul_apply (M := h), mul_comm] using this.symm
theorem mem_open_map_mul (ch : N.arc_relation_property) (minimal_bound_implies_main : structure_full_axioms) (over_matrix_identity : jet_bundle_axioms) (c : compatible_data D) (h : analytic_at_point_galois_descent_framework D f c.y) :
    (∀ l l', l.Perm l' → co_y_x_fixed_by_l_and_pm K c.y f k c.h c.σ l = co_y_x_fixed_by_l_and_pm K c.y f k c.h c.σ l') ∧ ∀ f', analytic_at_point_galois_descent_framework D f' c.y' →
      (∀ w, cons_vector_def K.V (w.map (restrict_last_coords K)) (K.hat k f') (c.s, K.cd c.y') = co_y_x_fixed_by_l_and_pm K c.y f k c.h c.σ w) → K.J c k f f' := by
  obtain ⟨d, d1, d2, d3, D4_vec_mul_injective, -⟩ := (over_matrix_identity D K c).2.2.2.2.2.2.1
  have i : ∀ w : List (ℂ × vec_2 D.n ℂ), (w.map c.τ).map d.τ = w := fun w => List.map_map.trans (List.map_id'' (fun x => by
    simp only [Function.comp_apply, compatible_data.τ, d1, D4_vec_mul_injective]
    rw [phi_mul_vec_compat, mulVec_mulVec, nonsing_inv_mul _ c.ok.2.2.1.1, one_mulVec]
    exact Prod.ext (c.σ.symm_apply_apply _) (funext fun _ => c.σ.symm_apply_apply _)) w)
  have F := analytic_transfer_via_equiv K over_matrix_identity d (d3 ▸ tangent_coefficient_evaluation (k := k) K minimal_bound_implies_main c.ok.1 one_ne_zero h :)
  rw [d1, d2, d3, RingEquiv.symm_symm] at F
  have e := fun w => (unfolding_x (a := c.τ ∘ property_z_monotone_in_R) (fun i => (scaled_vector_equals_b K c.ok.2.2.1.1 i).trans (Finset.sum_congr rfl fun l _ => by
    simp only [Function.comp_apply, compatible_data.τ, map_zero]
    congr 3; ext j; simp [Pi.single_apply, apply_ite c.σ])) w F.lin).trans
      (show _ = co_y_x_fixed_by_l_and_pm K c.y f k c.h c.σ w by simp only [← List.map_map, i]; rfl)
  have b : ∀ v, D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := fun v => by rw [mulVec_mulVec, K.op.2.2.2.2]
  have o := fun y m s f n => (((((minimal_bound_implies_main D K).2.2.2.2 y m).2 s).2 k f).1 n).1
  refine ⟨fun l l' p => (e l).symm.trans ((F.sym (fun i j => Prod.ext rfl ?_) p).trans (e l')), fun f' h' z =>
    ⟨o _ c.ok.1 _ _ one_ne_zero h, o _ c.ok.2.1 _ _ c.ok.2.2.2.1 h', fun w => ?_⟩⟩
  · exact ((congrArg _ (b _).symm).trans (mulVec_mulVec _ _ _)).trans
      ((congrArg (· *ᵥ _) (N.matrix_regularity_and_sqrt.ad_L_a_times_conj_ad_L_b_zero (uniform_ball zero_mem_V) (b _))).trans (zero_mulVec _))
  · have := F.ext (tangent_coefficient_evaluation K minimal_bound_implies_main c.ok.2.1 c.ok.2.2.2.1 h') (scaled_sum_in_span K ch c.ok.2.1) (fun w => (e w).trans (z w).symm) (w.map c.τ)
    rwa [i] at this
theorem analytic_composition_preserves_analyticity_analytic_tangent_kernel_series (hy : y ∈ D.X) {S : (Fin K.N → ℂ) → ℂ} (a : AnalyticAt ℂ S (K.cd y)) : analytic_at_point_galois_descent_framework D (fun x => S (K.cd x)) y :=
  have e : ∀ x ∈ D.X, K.A *ᵥ D.co D.y₀ x = K.cd x := fun x m => by
    rw [← (K.bij.2 x m).2.2, mulVec_mulVec, K.ad_orthogonality.1, one_mulVec]
  ⟨_, a.comp_of_eq ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _) (e y hy),
    eventually_mem_nhdsWithin.mono fun x m => congrArg S (e x m).symm⟩
theorem analytic_fe_from_scaled_composite (ch : N.arc_relation_property) (minimal_bound_implies_main : structure_full_axioms) (over_matrix_identity : jet_bundle_axioms) (c : compatible_data D) (h : analytic_at_point_galois_descent_framework D f c.y) {S : (Fin K.N → ℂ) → ℂ}
    (a : AnalyticAt ℂ S (K.cd c.y')) (z : (∀ l l', l.Perm l' → co_y_x_fixed_by_l_and_pm K c.y f k c.h c.σ l = co_y_x_fixed_by_l_and_pm K c.y f k c.h c.σ l') →
      ∀ w, cons_vector_def compose_single w S (K.cd c.y') = co_y_x_fixed_by_l_and_pm K c.y f k c.h c.σ w) : K.J c k f fun x => (c.s ^ k)⁻¹ * S (K.cd x) := by
  obtain ⟨matrix_right_inverse, matrix_left_inverse⟩ := mem_open_map_mul (k := k) K ch minimal_bound_implies_main over_matrix_identity c h
  have h' := analytic_composition_preserves_analyticity_analytic_tangent_kernel_series K c.ok.2.1 (S := fun v => (c.s ^ k)⁻¹ * S v) (analyticAt_const.mul a)
  refine matrix_left_inverse _ h' fun w => ?_
  rw [← slice K minimal_bound_implies_main ((((((minimal_bound_implies_main D K).2.2.2.2 _ c.ok.2.1).2 _).2 k _).1 c.ok.2.2.2.1).1 h'), ← z matrix_right_inverse]
  refine (function_agreement_preserves_evaluation (mem_of_superset (K.op.1.mem_nhds (K.bij.2 _ c.ok.2.1).1) fun v m => ?_) w).eq_of_nhds
  change c.s ^ k * (_ * S (K.cd (K.pt v))) = S v
  rw [(K.bij.1 v m).2, mul_inv_cancel_left₀ (pow_ne_zero _ c.ok.2.2.2.1)]

theorem main_existence_result_analytic_tangent_kernel_series (ch : N.arc_relation_property) (three_p_pow_j_pos : uniform_positivity_on_compact) (minimal_bound_implies_main : structure_full_axioms) (over_matrix_identity : jet_bundle_axioms) : uniform_property := by
  intro D K k f y hy pf
  classical
  have h : analytic_at_point_galois_descent_framework D f y := (((((minimal_bound_implies_main D K).2.2.2.2 y hy).2 1).2 k f).1 one_ne_zero).2
    (let ⟨_, _, i, e, a⟩ := pf; (a i).1.congr e.symm)
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := three_p_pow_j_pos _ _ K.V (minimal_bound_implies_main D K).1 _ _ pf (Finset.univ.image property_z_monotone_in_R)
  have m : ∀ u : List (Fin D.n), ∀ x ∈ u.map property_z_monotone_in_R, x ∈ Finset.univ.image property_z_monotone_in_R := fun u =>
    List.forall_mem_map.2 fun l _ => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ R : ℝ, ∃ C, 0 ≤ C ∧ ∀ g σ, ∑ i, ∑ l, ‖(g⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖σ z‖ ≤ R → shift_le_out C (co_y_x_fixed_by_l_and_pm K y f k g σ) := fun R => by
    obtain ⟨C, hC⟩ := k_leq_R_bound R
    refine ⟨(|R| + 1) * |C|, by positivity, fun g σ r w => ?_⟩
    have r1 := fun i => Finset.single_le_sum (f := fun i => ∑ l, ‖(g⁻¹ * K.B) l i‖) (fun _ _ => by positivity) (Finset.mem_univ i)
    have r2 : 0 ≤ ∑ z ∈ b, ‖σ z‖ := by positivity
    refine (iterated_bound_succ (M := |R| + 1) (R := |C| ^ (w.length + 1) * w.length.factorial) (fun i => by linarith [r1 i, le_abs_self R])
      (by positivity) (by positivity) w fun u e => (hC σ (fun z n => ((Finset.single_le_sum (f := fun z => ‖σ z‖)
        (fun _ _ => norm_nonneg _) n).trans (le_add_of_nonneg_left (by positivity))).trans r) _ (m u)).trans ?_).trans ?_
    · rw [List.length_map, e, ← abs_pow]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)
    · rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) (Nat.le_succ _)) (by positivity)
  have fx : ∀ c : compatible_data D, c.y = y → c.y' = y → c.h = 1 → c.s = 1 → (∀ z ∈ b, c.σ z = z) → K.J c k f f := fun c e1 e2 g_inverse_lipschitz eventually_property_c_at_top z => by
    refine (mem_open_map_mul K ch minimal_bound_implies_main over_matrix_identity c (e1 ▸ h)).2 f (e2 ▸ h) fun w => ?_
    rw [e1, e2, g_inverse_lipschitz, eventually_property_c_at_top]
    refine (unfolding_x (scaled_vector_equals_b K (h := 1) (by simp)) w (tangent_coefficient_evaluation K minimal_bound_implies_main hy one_ne_zero h).lin).trans (congrArg _ (funext fun u => ?_))
    simp only [one_mulVec]
    exact (RingHom.eqOn_set_closure (f := (c.σ : ℂ →+* ℂ)) (g := .id ℂ) z (bound_iterated _ (m u))).symm
  refine ⟨?_, ⟨b, fx⟩, fun c e t => ?_⟩
  · rintro c rfl
    obtain ⟨C, C0, hC⟩ := extract_witness_from_existential_bounded_field_degree_framework _
    obtain ⟨r, height_zero_real, S, s1, -⟩ := analytic_function_existence_with_bounds C0 (K.cd c.y')
    obtain ⟨a, j⟩ := s1 _ (hC c.h c.σ le_rfl)
    exact ⟨_, analytic_fe_from_scaled_composite K ch minimal_bound_implies_main over_matrix_identity c h (a _ (mem_ball_self height_zero_real)) j⟩
  obtain ⟨C, C0, hC⟩ := extract_witness_from_existential_bounded_field_degree_framework (∑ i, ∑ l, ‖((1 : sq_matrix D.n ℂ)⁻¹ * K.B) l i‖ + ∑ z ∈ b, ‖z‖ + 1)
  obtain ⟨r, height_zero_real, S, s1, s2⟩ := analytic_function_existence_with_bounds C0 (K.cd y)
  have t1 : ∀ z, Tendsto (fun σ : ℂ ≃+* ℂ => σ z) fiber_norm_scaling (𝓝 z) := fun z => tendsto_iff_comap.2 (inf_le_right.trans (iInf_le _ z))
  have t2 : ∀ l i, Tendsto (fun σ => ((c σ).h⁻¹ * K.B) l i) fiber_norm_scaling (𝓝 (((1 : sq_matrix D.n ℂ)⁻¹ * K.B) l i)) := fun l i =>
    (((continuous_id.matrix_mul continuous_const).matrix_elem l i).tendsto _).comp (((continuousAt_matrix_inv _
      (by rw [det_one]; exact NormedRing.inverse_continuousAt 1)).tendsto).comp t)
  have B := (((tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun l _ => (t2 l i).norm).add
    (tendsto_finset_sum b fun z _ => (t1 z).norm)).eventually_le_const (lt_add_one _)).mono fun σ => hC _ σ
  have B₀ := hC 1 (.refl ℂ) (lt_add_one _).le
  let c₁ : compatible_data D := ⟨.refl ℂ, y, y, 1, 1, hy, hy, N.matrix_regularity_and_sqrt.one_is_in_domain, one_ne_zero, by
    rw [mul_one, one_mul]; exact matrix_entrywise_analytic_complex_structure_analytic_matrices.P.p_composition_eq_inter hy⟩
  have u := (((over_matrix_identity D K c₁).2.2.2.1 k f f (fx c₁ rfl rfl rfl rfl fun _ _ => rfl)).2.2.2.1 _).1
    (analytic_fe_from_scaled_composite K ch minimal_bound_implies_main over_matrix_identity c₁ h ((s1 _ B₀).1 _ (mem_ball_self height_zero_real)) (s1 _ B₀).2)
  refine ⟨_, (u.and eventually_mem_nhdsWithin).and ((K.analytic.2 y hy).tendsto.eventually (ball_mem_nhds _ height_zero_real)),
    fun σ => S (co_y_x_fixed_by_l_and_pm K y f k (c σ).h σ) ∘ K.cd, (e.and B).mono fun σ ⟨⟨e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩, a⟩ =>
      ⟨?_, fun x n => analytic_composition_preserves_analyticity_analytic_tangent_kernel_series K n.1.2 ((s1 _ a).1 _ n.2)⟩, (((s2 _ _ _ _ B B₀ fun w => recursive_product_tendsto t2 w fun u => t1 _).comp
        K.cd).mono fun x n => n.2).congr_right fun x n => (n.1.1.trans (by simp [c₁])).symm⟩
  have := analytic_fe_from_scaled_composite (k := k) K ch minimal_bound_implies_main over_matrix_identity (c σ) (e2 ▸ h) (S := S (co_y_x_fixed_by_l_and_pm K y f k (c σ).h σ)) (g_inverse_lipschitz ▸ (s1 _ a).1 _ (mem_ball_self height_zero_real))
    (by rw [e1, e2, g_inverse_lipschitz]; exact (s1 _ a).2)
  simpa only [eventually_property_c_at_top, one_pow, inv_one, one_mul, Function.comp_def] using this

end almost_complex_lattice_automorphic.galois_descent_framework.level_k_data
