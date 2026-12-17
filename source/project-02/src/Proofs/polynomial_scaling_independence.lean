import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

open MvPolynomial in
private theorem eval_aeval_scaled_polynomial {ι : Type} (c z : ι → ℂ) (F : MvPolynomial ι ℂ) :
    eval z (aeval (fun i => C (c i) * X i) F) = eval (fun i => c i * z i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_C, eval_X]

open MvPolynomial in
private theorem aeval_coeff_formula_number_field_approximation_and_witt_vectors {ι : Type} [Fintype ι] (c : ι → ℂ) (F : MvPolynomial ι ℂ) (e : ι →₀ ℕ) :
    (aeval (fun i => C (c i) * X i) F).coeff e = (∏ i, c i ^ e i) * F.coeff e := by
  classical
  have h_nat_degree_bound_3 : ∀ (d : ι →₀ ℕ) (a : ℂ),
      aeval (fun i => C (c i) * X i) (monomial d a) = monomial d ((∏ i, c i ^ d i) * a) := by
    intro d a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), monomial_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq, map_mul]
    ring
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  simp only [h_nat_degree_bound_3, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

open MvPolynomial in
private theorem power_substitution_nonvanishing {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    {Q : MvPolynomial ι ℂ} (hQ : Q ≠ 0) : ∃ R : MvPolynomial ι ℂ, R ≠ 0 ∧
      ∀ z : ι → ℂ, MvPolynomial.eval z Q = 0 → MvPolynomial.eval (fun i => z i ^ m) R = 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let : Fintype (rootsOfUnity m ℂ) := Fintype.ofFinite _
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m := Complex.isPrimitiveRoot_exp m hm.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  let c : (ι → rootsOfUnity m ℂ) → ι → ℂ := fun g i => ((g i : ℂˣ) : ℂ)
  have hc : ∀ g h i, c (g * h) i = c g i * c h i := fun g h i => by simp [c]
  set P : MvPolynomial ι ℂ := ∏ g : ι → rootsOfUnity m ℂ, aeval (fun i => C (c g i) * X i) Q with h_p_def_4
  have eval_product_eq : ∀ z, eval z P = ∏ g : ι → rootsOfUnity m ℂ, eval (fun i => c g i * z i) Q := by
    intro z
    simp only [h_p_def_4, map_prod, eval_aeval_scaled_polynomial]
  have hP : P ≠ 0 := by
    rw [h_p_def_4, Finset.prod_ne_zero_iff]
    intro g _ hg
    apply hQ
    refine MvPolynomial.funext fun w => ?_
    have h0 := congrArg (eval fun i => (c g i)⁻¹ * w i) hg
    rw [eval_aeval_scaled_polynomial, map_zero] at h0
    have kernel_nonzero : ∀ i, c g i ≠ 0 := fun i => Units.ne_zero _
    simpa [mul_inv_cancel_left₀ (kernel_nonzero _)] using h0
  have hinv : ∀ h z, eval (fun i => c h i * z i) P = eval z P := by
    intro h z
    rw [eval_product_eq, eval_product_eq]
    exact Fintype.prod_equiv (Equiv.mulRight h) _ _ fun g => by simp only [Equiv.coe_mulRight, hc, mul_assoc]
  have hdvd : ∀ e, P.coeff e ≠ 0 → ∀ i, m ∣ e i := by
    intro e he i
    have hSP : aeval (fun j => C (c (Pi.mulSingle i hω.toRootsOfUnity) j) * X j) P = P :=
      MvPolynomial.funext fun z => by rw [eval_aeval_scaled_polynomial]; exact hinv _ z
    have h1 := congrArg (fun p : MvPolynomial ι ℂ => p.coeff e) hSP
    rw [aeval_coeff_formula_number_field_approximation_and_witt_vectors] at h1
    have H_product_rule : ∏ j, c (Pi.mulSingle i hω.toRootsOfUnity) j ^ e j = ω ^ e i := by
      rw [Finset.prod_eq_single i]
      · simp [c]
      · intro j _ hj
        simp [c, Pi.mulSingle_eq_of_ne hj]
      · simp
    rw [H_product_rule] at h1
    have omega_bound : ω ^ e i = 1 := mul_right_cancel₀ he (h1.trans (one_mul _).symm)
    exact (hω.pow_eq_one_iff_dvd _).mp omega_bound
  let pair_to_index : (ι →₀ ℕ) → (ι →₀ ℕ) := fun e => Finsupp.mapRange (fun k => k / m) (Nat.zero_div m) e
  have eval_at_x_zero : ∀ z, eval (fun i => z i ^ m) (∑ e ∈ P.support, monomial (pair_to_index e) (P.coeff e)) = eval z P := by
    intro z
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
    congr 1
    simpa [pair_to_index] using Nat.mul_div_cancel' (hdvd e (mem_support_iff.mp he) i)
  refine ⟨∑ e ∈ P.support, monomial (pair_to_index e) (P.coeff e), fun hR => hP (MvPolynomial.funext fun z => ?_),
    fun z hz => ?_⟩
  · rw [← eval_at_x_zero, hR, map_zero, map_zero]
  · rw [eval_at_x_zero, eval_product_eq]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa [c] using hz)

private theorem independence_under_power {X ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} (hm : 0 < m) (U : structure_with_polynomial_data X n)
    (f g : ι → X → ℂ) (hfg : ∀ i, ∀ x ∈ U.Ω, f i x ^ m = g i x) (hg : U.Indep g 1) : U.Indep f 1 := by
  intro Q hQ
  obtain ⟨R, hR, rational_submodule_ext⟩ := power_substitution_nonvanishing hm hQ
  obtain ⟨x, hx, -, h_config_exists⟩ := hg R hR
  refine ⟨x, hx, one_ne_zero, fun hQx => h_config_exists ?_⟩
  have h' : (fun i => (f i x / (1 : X → ℂ) x) ^ m) = fun i => g i x / (1 : X → ℂ) x := by
    funext i
    simp [hfg i x hx]
  rw [← h']
  exact rational_submodule_ext _ hQx

private theorem power_mean_inequality {κ : Type} [Fintype κ] {m : ℕ} (hm : 0 < m) (t : κ → ℝ)
    (ht : ∀ i, 0 ≤ t i) : (∑ i, t i) ^ m ≤ (Fintype.card κ : ℝ) ^ (m - 1) * ∑ i, t i ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => ht i) k

theorem prop_c_holds_valuation_dimension_and_covering_bounds : prop_c_dimension_bound_implication := by
  intro f_is_additive valuation_dim_implication mult_chart_invariance base_setup_properties_2 star n d μ m E X _ U y b L hE hU hy h_ae_linear hL hμ hm hroots η hη
  obtain ⟨coefficients_realizable_as_mvpolynomials, -, jacobian_eq, -⟩ := f_is_additive.weakly_differentiable_of_norm_bounded _ _ U hU.1
  have bounded_integral_power_and_root : ∀ j, ∃ r : X → ℂ, U.polynomial_growth_holomorphic r ∧ ∀ x ∈ U.Ω, r x ^ m = y x j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      refine ⟨0, jacobian_eq _ _ (coefficients_realizable_as_mvpolynomials 0) fun x _ => by simp, fun x _ => ?_⟩
      simp [(hy.2.1 x).2.1, hm.ne']
    · obtain ⟨r, hr, hrx⟩ := hroots j 0 hj
      exact ⟨r, hr, fun x hx => by rw [hrx x hx, (hy.2.1 x).2.1, sub_zero]⟩
  choose r h_root_witness neg_pow_three_inv using bounded_integral_power_and_root
  let W : Option (Fin (d + 2)) → X → ℂ := fun o => o.elim 1 r
  have poly_growth_holo : ∀ o, U.polynomial_growth_holomorphic (W o) := by
    rintro (_ | j)
    · exact jacobian_eq _ _ (coefficients_realizable_as_mvpolynomials 1) fun x _ => by simp [W]
    · exact h_root_witness j
  have indep_composed : U.Indep (W ∘ fun i => some (b i)) (W none) :=
    independence_under_power hm U (fun i => r (b i)) (fun i x => y x (b i)) (fun i x hx => neg_pow_three_inv (b i) x hx) h_ae_linear
  obtain ⟨V, J, h, C, hV, h_coverage, h_not_in_ideal_2⟩ :=
    f_is_additive.exact_transcendence_degree_integrality (n + 1) X U (Option (Fin (d + 2))) W none (fun i => some (b i)) hU poly_growth_holo indep_composed
  obtain ⟨h_witness_change, h_witness_124, -, h_witness_15⟩ := f_is_additive.change (n + 1) X U V J hU hV
  obtain ⟨hψ, -, -, h_measure, hcover, -⟩ := base_setup_properties_2 (n + 1) d X U y hU.1 hy
  obtain ⟨B, B', hB, hB', h_decomp_result_2⟩ := hL
  have hLU : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L := h_decomp_result_2 ▸ Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_lv_zero : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation L := h_decomp_result_2 ▸ Submodule.sub_mem _ (Submodule.subset_span (h_witness_124 B hB))
    (Submodule.subset_span (h_witness_124 B' hB'))
  have h_extension_6 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (eval_at_gen_hom y) := Submodule.subset_span hψ
  have h_intertwining_cond : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (eval_at_gen_hom y) := Submodule.subset_span (h_witness_124 _ hψ)
  have h_has_good_limit_8 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation V.α := Submodule.subset_span (f_is_additive.weakly_differentiable_of_norm_bounded _ _ V h_witness_change.1).2.2.2.2.2.2.1
  have h_primcodable_2 : V.algebraic_independence_bounding (eval_at_gen_hom y - (m : ℝ) • V.α) := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨h₀, -, h_extra_bound_11, -⟩ := hV.2.2.1
    have non_splitting_chain : V.monodromy_around_circle h := (hV.2.2.2.1 h h_coverage).1
    have hsub : V.Ω ⊆ U.Ω := fun x hx => by rw [h_extra_bound_11] at hx; exact hx.1
    refine ⟨1, one_pos, V.Ω.indicator fun x => h x ^ m, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _,
      2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1), fun x hx => ?_⟩, fun h0 => ?_⟩
    · refine ((non_splitting_chain O σ hσ).pow m).congr fun ξ hξ => ?_
      simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
    · obtain ⟨-, -, ideal_restriction_norm_bound⟩ := h_not_in_ideal_2 x hx
      have hxU := hsub hx
      have h_quotient_norm_sq : max_abs_value W x = ∑ o, ‖W o x‖ ^ 2 := rfl
      have h_norm_nonneg : 0 ≤ squared_norm_sum_main_multivariable_approximation (V.p x) := Finset.sum_nonneg fun _ _ => by positivity
      set D := 1 + squared_norm_sum_main_multivariable_approximation (V.p x) with hD
      have hD0 : 0 < D := by linarith
      set N := squared_norm_sum_main_multivariable_approximation (y x) with hN
      have h_norm_sq_sum : N = ∑ j, ‖y x j‖ ^ 2 := rfl
      have hN1 : 1 ≤ N := by
        have := Finset.single_le_sum (f := fun j => ‖y x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ 1)
        simpa [← h_norm_sq_sum, (hy.2.1 x).2.2] using this
      have hS0 : 0 ≤ max_abs_value W x := by rw [h_quotient_norm_sq]; exact Finset.sum_nonneg fun _ _ => by positivity
      have local_smoothness_2 : max_abs_value W x ^ m ≤ (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N) := by
        rw [h_quotient_norm_sq]
        refine (power_mean_inequality hm (fun o => ‖W o x‖ ^ 2) fun _ => by positivity).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Fintype.sum_option]
        have hr : ∑ j, (‖W (some j) x‖ ^ 2) ^ m = N := by
          rw [h_norm_sq_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm, pow_mul, ← norm_pow]
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (neg_pow_three_inv j x hxU)
        have implies_sum_bounds : (‖W none x‖ ^ 2) ^ m = 1 := by simp [W]
        rw [hr, implies_sum_bounds]
        linarith
      have exp_nilpotent_intertiner : Real.exp (eval_at_gen_hom y x - (m : ℝ) * V.α x) = N / D ^ m := by
        simp only [eval_at_gen_hom, structure_with_polynomial_data.α]
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log hD0]
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [exp_nilpotent_intertiner, indicator_of_mem hx, norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_div_assoc,
        le_div_iff₀ (pow_pos hD0 m)]
      calc (‖h x‖ ^ 2) ^ m * D ^ m = (‖h x‖ ^ 2 * D) ^ m := (mul_pow _ _ _).symm
        _ ≤ (|C| * max_abs_value W x) ^ m :=
          pow_le_pow_left₀ (by positivity) (ideal_restriction_norm_bound.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS0)) m
        _ = |C| ^ m * max_abs_value W x ^ m := mul_pow _ _ _
        _ ≤ |C| ^ m * ((Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N)) :=
          mul_le_mul_of_nonneg_left local_smoothness_2 (by positivity)
        _ = 2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * N := by ring
    · have := congrFun h0 x₀
      simp [indicator_of_mem hx₀, (h_not_in_ideal_2 x₀ hx₀).1] at this
  have h_good_limit_3 : V.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (L - (1 / 2 : ℝ) • eval_at_gen_hom y + (μ + 1 : ℝ) • V.α) :=
    Submodule.add_mem _ (Submodule.sub_mem _ h_lv_zero (Submodule.smul_mem _ _ h_intertwining_cond)) (Submodule.smul_mem _ _ h_has_good_limit_8)
  have h_has_good_limit_5 : U.finite_set_embedding_bound_hahn_series_laurent_diophantine_approximation (L - (1 / 2 - (μ + 1) / m : ℝ) • eval_at_gen_hom y) :=
    Submodule.sub_mem _ hLU (Submodule.smul_mem _ _ h_extension_6)
  have hvol : V.atom_2 (L - (1 / 2 : ℝ) • eval_at_gen_hom y + (μ + 1 : ℝ) • V.α) ≤ U.atom_2 (L - (1 / 2 - (μ + 1) / m : ℝ) • eval_at_gen_hom y) := by
    have hmono := (valuation_dim_implication n X V _ h_witness_change h_good_limit_3).2.2.2.1 _ (Submodule.sub_mem _ h_intertwining_cond (Submodule.smul_mem _ _ h_has_good_limit_8)) h_primcodable_2
      ((μ + 1) / m) (by positivity)
    rw [← (mult_chart_invariance n X U V J _ hU hV h_has_good_limit_5).1]
    convert hmono using 2
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h_nonzero_points_sum := star n d μ E X V y L hE h_witness_change (h_measure V J hV) ⟨B, B', h_witness_124 B hB, h_witness_124 B' hB', h_decomp_result_2⟩ hμ η hη
  filter_upwards [h_nonzero_points_sum] with j hj
  obtain ⟨h_quotient_eq_4, h_cover_result_6⟩ := hcover (E j)
  have continuous_on_proj_2 : ContinuousOn (L ∘ (E j).proj y) ((E j).proj y ⁻¹' U.Ω) :=
    ((f_is_additive.weakly_differentiable_of_norm_bounded _ _ U hU.1).2.2.2.2.2.2.2.2 L hLU).1.comp h_quotient_eq_4.continuousOn fun z hz => hz
  have hdim := ((h_witness_15 _ _ _ h_cover_result_6).2.2.2.2 _ continuous_on_proj_2).2.2.2
  rw [← hdim]
  refine hj.trans ?_
  gcongr

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
