import Proofs.local_inversion_theorem
import Proofs.analytic_eval_euler
set_option autoImplicit false

namespace ideal_saturation_main_theorems.spectral_sl2_analytic
open Filter Topology Set MvPolynomial derivation_frame_existence valuation_shifted_count
open scoped ContDiff

theorem local_trivialization_existence_spectral_sl2_analytic_2 : local_trivialization_existence_spectral_sl2_analytic_3 := by
  intro n N k d a b J _ U G hf s hs x hx
  obtain ⟨ι, κ, sigma_fst_is_nat_fn, ev⟩ := hf.smooth s hs x hx
  have hN : N - (n + 1) + (n + 1) = N := by
    obtain ⟨e, γ, -, h⟩ := hf.canonical
    obtain ⟨w, -, li, -⟩ := (h s hs).2 ℂ (RingHom.id ℂ) x hx.1 fun f m =>
      (Ideal.span_le (I := RingHom.ker (eval x))).2 (by rintro _ ⟨j, rfl⟩; exact hx.2 j) m
    have := li.fintype_card_le_finrank
    simp at this
    omega
  obtain ⟨l, L, T, lx, hT⟩ := linear_map_preserves_reduction hN (Matrix.of fun i j => eval x (pderiv j (G s (ι i)))) κ
    (by rw [det_update_col_def, RingHom.map_det] at sigma_fst_is_nat_fn; exact sigma_fst_is_nat_fn) hx.1 (funext fun i => euler_relation_homogeneous (hf.form s hs _) (hx.2 _))
  let g : E N × E k → E (N - (n + 1)) × ℂ × E n := fun q => (fun i => eval q.1 (G q.2 (ι i)), f_zero_distance l q.1, L q.1)
  let f : E N × E k → E N × E k := fun q => (T.symm (g q), q.2)
  have component_2 : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ g q := fun q m =>
    (analyticAt_pi_iff.2 fun i => and_of_pred hf.isOpen (hf.holo _) (fun y h => hf.form y h _) q m).prod
      ((((f_zero_distance l).analyticAt _).comp analyticAt_fst).prod ((L.analyticAt _).comp analyticAt_fst))
  have rat_seq_from_element : ∀ q : E N × E k, q.2 ∈ U → AnalyticAt ℂ f q := fun q m =>
    ((T.symm.toContinuousLinearMap.analyticAt _).comp (component_2 q m)).prod analyticAt_snd
  have rel_iff_char_equiv : ∀ q : E N × E k, q.2 ∈ U → ∀ w, fderiv ℂ f q (w, 0) = (T.symm (fun i => polynomial_evaluation_pairing (G q.2) q.1 w (ι i), inner_product_def l w, L w), 0) := by
    intro q m w
    have h1 := HasFDerivAt.comp (f := fun z => (z, q.2)) q.1 (rat_seq_from_element q m).differentiableAt.hasFDerivAt (hasFDerivAt_prodMk_left q.1 q.2)
    have h2 := (T.symm.hasFDerivAt.comp q.1 ((hasFDerivAt_pi.2 fun i => (eval_differentiable_and_fderiv (G q.2 (ι i)) q.1).1.hasFDerivAt).prodMk
      ((f_zero_distance l).hasFDerivAt.prodMk L.hasFDerivAt))).prodMk (hasFDerivAt_const q.2 q.1)
    refine (DFunLike.congr_fun (h1.unique h2) w).trans (Prod.ext (congrArg T.symm (Prod.ext (funext fun i => ?_) rfl)) rfl)
    exact (eval_differentiable_and_fderiv _ _).2 w
  have nat_equiv_unit_finsupp : ∀ᶠ q : E N × E k in 𝓝 (x, s), q.2 ∈ U := (continuous_snd.tendsto _).eventually (hf.isOpen.mem_nhds hs)
  obtain ⟨nat_log_eval, e, integer_valued_index_function, e_operator_linear_combination, sum_is_type_fn⟩ := growth_bounds_and_analytic_tools.inv_2 (𝕜 := ℂ) (m := ω) le_top (f := f) (x := (x, s)) (nat_equiv_unit_finsupp.mono fun q m => (rat_seq_from_element q m).contDiffAt) (by
    refine (injective_iff_map_eq_zero _).2 fun ⟨w, v⟩ z => ?_
    have h1 := (hasFDerivAt_snd.comp (x, s) (rat_seq_from_element (x, s) hs).differentiableAt.hasFDerivAt).unique hasFDerivAt_snd
    obtain rfl : v = 0 := (DFunLike.congr_fun h1 (w, v)).symm.trans (congrArg Prod.snd z)
    rw [rel_iff_char_equiv _ hs] at z
    have : w = 0 := T.map_eq_zero_iff.1 ((hT w).trans (T.symm.map_eq_zero_iff.1 (congrArg Prod.fst z)))
    rw [this]; rfl)
  obtain ⟨W, h_valuation_subring_6, h_theta_product_2, threshold_max_approximation_framework, nhds_eventually, h_aeval_in_o_2, sub⟩ := mem_nhds_prod_iff'.1 (Eventually.and (e.open_source.mem_nhds e_operator_linear_combination)
    (nat_equiv_unit_finsupp.and (nat_log_eval.and ((continuous_swap.tendsto (x, s)).eventually ev))))
  let j : E n × E k → E N × E k := fun q => (T.symm (0, 1, q.1), q.2)
  have eval_multivariate_polynomial_galois_valuation_descent : ∀ q, AnalyticAt ℂ j q := fun q => ((T.symm.toContinuousLinearMap.analyticAt _).comp
    (analyticAt_const.prod (analyticAt_const.prod analyticAt_fst))).prod analyticAt_snd
  have twisted_determinant : ∀ t z, z ∈ span_set (G t) → inner_product_def l z = 1 → f (z, t) = j (L z, t) := fun t z m h =>
    Prod.ext (congrArg T.symm (Prod.ext (funext fun i => m.2 _) (Prod.ext h rfl))) rfl
  have coordinate_growth_bound : Tendsto j (𝓝 (L x, s)) (𝓝 (f (x, s))) := twisted_determinant s x hx lx ▸ (eval_multivariate_polynomial_galois_valuation_descent _).continuousAt.tendsto
  have s_component_2 : Tendsto e.symm (𝓝 (f (x, s))) (𝓝 (x, s)) := integer_valued_index_function ▸ e.tendsto_symm e_operator_linear_combination
  obtain ⟨D, O, h_gamma_bound_8, squared_base_times_linear_param, h_nhds_prod_component, h_mem_nhds_prod, sub'⟩ := mem_nhds_prod_iff'.1 (coordinate_growth_bound.eventually (sum_is_type_fn.and (Eventually.and
    (e.open_target.mem_nhds (integer_valued_index_function ▸ e.map_source e_operator_linear_combination)) (s_component_2.eventually ((h_theta_product_2.prod nhds_eventually).mem_nhds (mk_mem_prod threshold_max_approximation_framework h_aeval_in_o_2))))))
  let P : E n × E k → E N := fun q => (e.symm (j q)).1
  have coefficient_with_base : AnalyticOnNhd ℂ P (D ×ˢ O) := fun q m => analyticAt_fst.comp ((sub' m).1.analyticAt.comp (eval_multivariate_polynomial_galois_valuation_descent q))
  have nat_index_eq : ∀ y ∈ D, ∀ t ∈ O, (P (y, t), t) ∈ W ×ˢ h_valuation_subring_6 ∧ P (y, t) ∈ span_set (G t) ∧ inner_product_def l (P (y, t)) = 1 ∧ L (P (y, t)) = y := by
    intro y my t mt
    obtain ⟨-, h1, h2⟩ := sub' (mk_mem_prod my mt)
    have r := e.right_inv h1
    rw [integer_valued_index_function] at r
    have poly_f := congrArg Prod.snd r
    have r2 : e.symm (j (y, t)) = (P (y, t), t) := Prod.ext rfl poly_f
    rw [r2] at r
    have r1 : g (P (y, t), t) = (0, 1, y) := T.symm.injective (congrArg Prod.fst r)
    have h3 : (P (y, t), t) ∈ W ×ˢ h_valuation_subring_6 := r2 ▸ h2
    have l1 : inner_product_def l (P (y, t)) = 1 := congrArg (·.2.1) r1
    refine ⟨h3, ⟨fun z => ?_, (sub h3).2.2.2 (congrFun (congrArg Prod.fst r1))⟩, l1, congrArg (·.2.2) r1⟩
    rw [z, inner_product_def, dotProduct_zero] at l1
    exact zero_ne_one l1
  have over_spec : ∀ t ∈ O, t ∈ h_valuation_subring_6 := fun t m => (nat_index_eq _ squared_base_times_linear_param t m).1.2
  refine ⟨W ∩ L ⁻¹' D, D, O, l, L, P, ⟨⟨h_theta_product_2.inter (h_gamma_bound_8.preimage L.continuous), h_gamma_bound_8, h_nhds_prod_component⟩, coefficient_with_base, fun y my t mt => ?_,
    fun t mt z m h => ⟨m.2.2, ?_⟩⟩, ⟨threshold_max_approximation_framework, squared_base_times_linear_param⟩, h_mem_nhds_prod, fun t m => (sub (mk_mem_prod threshold_max_approximation_framework (over_spec t m))).2.1, lx⟩
  · obtain ⟨h0, h1, h2, h3⟩ := nat_index_eq y my t mt
    refine ⟨⟨h1, h0.1, by rw [mem_preimage, h3]; exact my⟩, h2, h3, fun w => ?_⟩
    have trans_basis_subset : t ∈ U := (sub h0).2.1
    have dp : DifferentiableAt ℂ (fun y' => P (y', t)) y :=
      DifferentiableAt.comp (g := P) (f := fun y' => (y', t)) y (coefficient_with_base _ (mk_mem_prod my mt)).differentiableAt (by fun_prop)
    have nb : ∀ᶠ y' in 𝓝 y, y' ∈ D := h_gamma_bound_8.mem_nhds my
    set A := fderiv ℂ (fun y' => P (y', t)) y
    have a1 : ∀ u, f_zero_distance l (A u) = 0 := fun u => DFunLike.congr_fun (((f_zero_distance l).hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (nat_index_eq y' m t mt).2.2.1))) u
    have a2 : ∀ u, L (A u) = u := fun u => DFunLike.congr_fun ((L.hasFDerivAt.comp y dp.hasFDerivAt).unique
      ((hasFDerivAt_id y).congr_of_eventuallyEq (nb.mono fun y' m => (nat_index_eq y' m t mt).2.2.2))) u
    have a3 : ∀ (c : ℂ) u i, fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (c • P (y, t) + A u) = 0 := fun c u i => by
      have z : fderiv ℂ (fun z : E N => eval z (G t i)) (P (y, t)) (A u) = 0 := DFunLike.congr_fun
        ((HasFDerivAt.comp (f := fun y' => P (y', t)) y (eval_differentiable_and_fderiv (G t i) _).1.hasFDerivAt dp.hasFDerivAt).unique
          ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (nb.mono fun y' m => (nat_index_eq y' m t mt).2.1.2 i))) u
      rw [map_add, map_smul, z, (eval_differentiable_and_fderiv _ _).2, euler_relation_homogeneous (hf.form t trans_basis_subset i) (h1.2 i), smul_zero, add_zero]
    refine ⟨fun z => ⟨inner_product_def l w, L w - inner_product_def l w • y, sub_eq_zero.1 ?_⟩, ?_⟩
    · refine congrArg Prod.fst ((injective_iff_map_eq_zero _).1 (sub h0).2.2.1 (_, 0) ?_)
      rw [rel_iff_char_equiv _ trans_basis_subset]
      refine Prod.ext (T.symm.map_eq_zero_iff.2 (Prod.ext (funext fun i => ?_) (Prod.ext ?_ ?_))) rfl
      · refine ((eval_differentiable_and_fderiv _ _).2 _).symm.trans ?_
        rw [map_sub, a3, (eval_differentiable_and_fderiv _ _).2, sub_zero]
        exact congrFun z _
      · change f_zero_distance l _ = 0
        rw [map_sub, map_add, map_smul, a1, show f_zero_distance l (P (y, t)) = 1 from h2, smul_eq_mul, mul_one, add_zero]
        exact sub_self _
      · change L _ = 0
        rw [map_sub, map_add, map_smul, a2, h3]
        abel
    · rintro ⟨c, u, rfl⟩
      exact funext fun i => ((eval_differentiable_and_fderiv _ _).2 _).symm.trans (a3 c u i)
  · have := e.left_inv (sub (mk_mem_prod m.2.1 (over_spec t mt))).1
    rw [integer_valued_index_function, twisted_determinant t z m.1 h] at this
    exact congrArg Prod.fst this

end ideal_saturation_main_theorems.spectral_sl2_analytic
