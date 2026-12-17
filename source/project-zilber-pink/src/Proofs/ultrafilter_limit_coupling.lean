module

public import Proofs.ultrafilter_limit_bounds
public import Proofs.step_function_integral_3

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_structure
universe u
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

section One
variable {L : Type*} [valued_complete_lattice L]

theorem integral_via_coupling (x : step_function_structure_entropy_decomposition_determinant L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.measure_m_equals_opaque_constant = ∫ p, f p.1 ∂joint_step_measure x x := by
  rw [← step_function_structure_entropy_decomposition_determinant.joint_measure_fst_marginal_eq x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem identity_satisfies_ultrafilter_limit_structure_3 : chain_threshold_structure id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem tail_sum_scalar_mul (t : ℝ≥0) : chain_threshold_structure fun a => t * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem clamp_is_l1_map (A : ℝ≥0) : chain_threshold_structure fun a => max (-A) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

theorem dist_squared_via_coupling_ultrafilter_limit_structure_3_3 {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂joint_step_measure x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := step_function_structure_entropy_decomposition_determinant.joint_measure_map_under_composition φ id h identity_satisfies_ultrafilter_limit_structure_3 x y
  simp only [step_function_structure_entropy_decomposition_determinant.comp_identity, id_eq] at e
  rw [step_function_structure_entropy_decomposition_determinant.integral_distance_squared_formula, e, integral_map (by fun_prop) (by fun_prop)]

theorem lipschitz_bound_on_translation (x : step_function_structure_entropy_decomposition_determinant L) (c d : ℝ) :
    dist (x.translate_step c) (x.translate_step d) ≤ |c - d| * √(lift_sum_formula L) := by
  refine step_function_structure_entropy_decomposition_determinant.mutual_approx_bound (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem parallelogram_like_identity (x y : step_function_structure_entropy_decomposition_determinant L) : p_adic_norm_formula (x ⊞₂ y) ^ 2 = fin_sum_inclusion (x ⊞₂ y) x + fin_sum_inclusion (x ⊞₂ y) y := by
  have h1 := dist_sq_expansion_normed_cone_structure x (x ⊞₂ y)
  have h2 := dist_sq_expansion_normed_cone_structure y (y ⊞₂ x)
  rw [dist_op_right] at h1 h2
  rw [op_commutativity] at h2
  linarith [hermitian_trace_form_symmetric (x ⊞₂ y) x, hermitian_trace_form_symmetric (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  {U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N} {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} {z w : step_function_structure_entropy_decomposition_determinant N}

namespace limit_structure

theorem tendsto_integral_of_convergence (hx : limit_structure U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).measure_m_equals_opaque_constant) 𝒰 (𝓝 (∫ a, f a ∂z.measure_m_equals_opaque_constant)) := by
  simp only [integral_via_coupling _ hf]
  exact hx.tendsto_integral_under_convergence hx (f := fun p => f p.1) (hf.comp continuous_fst) (C := C) fun p => by
    nlinarith [hC p.1, (abs_nonneg _).trans (hC 0), sq_nonneg p.2]

theorem binary_op_continuous (hx : limit_structure U x z) (hy : limit_structure U y w) :
    Tendsto (fun i => fin_sum_inclusion (x i) (y i)) 𝒰 (𝓝 (fin_sum_inclusion z w)) := by
  simp only [step_function_structure_entropy_decomposition_determinant.invariant_2]
  exact hx.tendsto_integral_under_convergence hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem tendsto_norm_smul_seq (hx : limit_structure U x z) : Tendsto (fun i => p_adic_norm_formula (x i)) 𝒰 (𝓝 (p_adic_norm_formula z)) := by
  simpa only [norm_sq_eq_sq_norm, Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)] using (hx.binary_op_continuous hx).sqrt

theorem lift_distance_convergence (hx : limit_structure U x z) (hy : limit_structure U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← dist_sq_expansion_normed_cone_structure, Real.sqrt_sq dist_nonneg] using (((hx.tendsto_norm_smul_seq.pow 2).add
    (hy.tendsto_norm_smul_seq.pow 2)).sub ((hx.binary_op_continuous hy).const_mul 2)).sqrt

theorem tendsto_underlying_value (hx : limit_structure U x z) : Tendsto (fun i => (x i).step_mean) 𝒰 (𝓝 z.step_mean) := by
  simp only [step_function_structure_entropy_decomposition_determinant.step_mean]
  exact hx.tendsto_integral_of_convergence (f := fun a => a) continuous_id (C := 1) fun a => by
    nlinarith [abs_mul_abs_self a, sq_nonneg (|a| - 1)]

theorem congr (hx : limit_structure U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : limit_structure U y z := by
  have hc : step_bound_ultrafilter_limit_structure_3 U x = step_bound_ultrafilter_limit_structure_3 U y :=
    funext fun b => U.quotient_congruence (h.mono fun i hi => congrArg (·.step b) hi)
  exact ⟨hx.scaled_sequence_is_cauchy.congr h, fun a => by rw [hx.step a, continuous_step_bound, continuous_step_bound, hc]⟩

theorem of_step_eq (hx : ultrafilter_approximable 𝒰 x) (h : ∀ a, step_bound_ultrafilter_limit_structure_3 U x a = z.step a) : limit_structure U x z :=
  ⟨hx, fun a => by rw [z.left a, continuous_step_bound]; simp only [h]⟩

theorem perturbation (hx : limit_structure U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) :
    limit_structure U y z := by
  have hy : ultrafilter_approximable 𝒰 y := ultrafilter_approximable.bounded_of_approximable fun ε hε =>
    ⟨x, hx.scaled_sequence_is_cauchy, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩
  obtain ⟨v, boolean_component_weight⟩ := convergent_has_limit U hy
  have e : dist z v = 0 := tendsto_nhds_unique (hx.lift_distance_convergence boolean_component_weight) h
  rwa [dist_eq_zero.1 e]

theorem lift_equiv (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N) (S : ∀ i, L i) :
    limit_structure U (fun i => lift_equiv (S i)) (lift_equiv (U.cls S)) := by
  refine of_step_eq (ultrafilter_approximable.integer_step_implies_bounded (R := 1) (.of_forall fun i => ?_)) fun a => ?_
  · refine bounded_implies_ultrafilter_limit_structure_3 ?_ ?_ <;> intro a <;> simp only [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite, step_function_structure_entropy_decomposition_determinant.indicator_step_value] <;>
      split_ifs <;> simp <;> linarith
  simp only [step_bound_ultrafilter_limit_structure_3, step_function_structure_entropy_decomposition_determinant.indicator_step_value]
  split_ifs <;> first | exact U.ultraproduct_cls_top | exact U.ultraproduct_cls_bot | rfl

theorem const (U : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L N) (c : ℝ) : limit_structure U (fun _ => const c) (const c) := by
  refine of_step_eq (ultrafilter_approximable.integer_step_implies_bounded (R := |c|) (.of_forall fun i => ?_)) fun a => ?_
  · refine bounded_implies_ultrafilter_limit_structure_3 ?_ ?_ <;> intro a <;> simp only [step_function_structure_entropy_decomposition_determinant.const_step_eq_ite] <;> split_ifs <;>
      simp <;> linarith [neg_abs_le c, le_abs_self c]
  simp only [step_bound_ultrafilter_limit_structure_3, step_function_structure_entropy_decomposition_determinant.const_step_eq_ite]
  split_ifs <;> first | exact U.ultraproduct_cls_top | exact U.ultraproduct_cls_bot

theorem box (hx : limit_structure U x z) (hy : limit_structure U y w) : limit_structure U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, boolean_component_weight⟩ := convergent_has_limit U (hx.scaled_sequence_is_cauchy.box hy.scaled_sequence_is_cauchy)
  have e1 : p_adic_norm_formula v ^ 2 = p_adic_norm_formula (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (boolean_component_weight.tendsto_norm_smul_seq.pow 2) (by
    simpa only [norm_sq_expansion] using
      ((hx.tendsto_norm_smul_seq.pow 2).add (hy.tendsto_norm_smul_seq.pow 2)).add ((hx.binary_op_continuous hy).const_mul 2))
  have e2 : fin_sum_inclusion v z + fin_sum_inclusion v w = p_adic_norm_formula v ^ 2 :=
    tendsto_nhds_unique ((boolean_component_weight.binary_op_continuous hx).add (boolean_component_weight.binary_op_continuous hy))
      (Tendsto.congr (fun i => parallelogram_like_identity (x i) (y i)) (boolean_component_weight.tendsto_norm_smul_seq.pow 2))
  have hn := (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 v) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 e1
  exact (op_characterization hn.le (e1.symm.trans e2.symm).le) ▸ boolean_component_weight

theorem comp (hx : limit_structure U x z) {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (hc : Continuous φ) :
    limit_structure U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, boolean_component_weight⟩ := convergent_has_limit U (hx.scaled_sequence_is_cauchy.comp h)
  obtain ⟨K, hK⟩ := h.function_growth_bounds
  have hb : ∀ p : ℝ × ℝ, |(φ p.1 - p.2) ^ 2| ≤ (4 * K ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
      fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  have lim := hx.tendsto_integral_under_convergence boolean_component_weight (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) hb
  simp only [← dist_squared_via_coupling_ultrafilter_limit_structure_3_3 h, dist_self] at lim
  have e : dist (z.comp φ h) v ^ 2 = 0 ^ 2 := tendsto_nhds_unique lim tendsto_const_nhds
  rwa [dist_eq_zero.1 ((pow_left_inj₀ dist_nonneg le_rfl two_ne_zero).1 e)]

theorem is_rat_trunc (hx : limit_structure U x z) (A : ℝ≥0) : limit_structure U (fun i => (x i).is_rat_trunc A) (z.is_rat_trunc A) := by
  simp only [step_function_structure_entropy_decomposition_determinant.comp_clamp_eq A (clamp_is_l1_map A)]
  exact hx.comp (clamp_is_l1_map A) (by fun_prop)

theorem smul (hx : limit_structure U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    limit_structure U (fun i => t i • x i) (τ • z) := by
  have h1 : limit_structure U (fun i => τ • x i) (τ • z) := by
    simp only [step_function_structure_entropy_decomposition_determinant.scalar_mult_as_composition τ (tail_sum_scalar_mul τ)]
    exact hx.comp (tail_sum_scalar_mul τ) (by fun_prop)
  refine h1.perturbation ?_
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * p_adic_norm_formula (x i) :=
    fun i => normed_smul_metric_space.dist_smul_eq _ _ _
  simp only [e]
  simpa using
    ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.tendsto_norm_smul_seq

theorem translate_step (hx : limit_structure U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    limit_structure U (fun i => (x i).translate_step (c i)) (z.translate_step γ) := by
  have h1 : limit_structure U (fun i => (x i).translate_step γ) (z.translate_step γ) := by
    simpa only [step_function_structure_entropy_decomposition_determinant.convolution_with_constant] using hx.box (limit_structure.const U γ)
  refine h1.perturbation
    (squeeze_zero (fun i => dist_nonneg) (fun i => lipschitz_bound_on_translation (x i) γ (c i)) ?_)
  simpa using ((tendsto_const_nhds (x := γ)).sub hc).abs.mul U.ultraproduct_tendsto.sqrt

private theorem Le_antitone {M : I → Type u} [∀ i, valued_complete_lattice (M i)] {N' : Type u} [valued_complete_lattice N']
    {U' : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 M N'} {x' : ∀ i, step_function_structure_entropy_decomposition_determinant (M i)} {u v : step_function_structure_entropy_decomposition_determinant N'} (boolean_component_weight : limit_structure U' x' v)
    (hm : Tendsto (fun i => (x' i).step_mean) 𝒰 (𝓝 u.step_mean)) (hle : ∀ a, u.step a ≤ v.step a) :
    limit_structure U' x' u := by
  have analyticity_hyp_2 := equal_mass_from_step_and_reverse hle (tendsto_nhds_unique boolean_component_weight.tendsto_underlying_value hm).le
  exact step_function_structure_entropy_decomposition_determinant.ext (funext fun a => eq_of_le_of_not_lt (hle a) fun hlt =>
    (valued_lattice.strict hlt).ne (by rw [← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, ← step_function_structure_entropy_decomposition_determinant.real_icI_eq_val_step, analyticity_hyp_2])) ▸ boolean_component_weight

theorem map_step_function {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {N' : Type u} [valued_complete_lattice N']
    (U' : valued_complete_lattice.ultraproduct_module_structure_matroid_filtration_valuation 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (boolean_component_weight : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : limit_structure U x z) :
    limit_structure U' (fun i => map_step_function (f i) (boolean_component_weight i) (ht i) (x i)) (map_step_function F hV hT z) := by
  obtain ⟨v, v_eval_ratio_eq⟩ :=
    convergent_has_limit U' (hx.scaled_sequence_is_cauchy.ultraconvergent_congr (Eventually.of_forall fun i => step_function_structure_entropy_decomposition_determinant.map_preserves_measure _ _ _ _))
  refine v_eval_ratio_eq.Le_antitone (by simpa only [step_function_structure_entropy_decomposition_determinant.map_preserves_mean] using hx.tendsto_underlying_value) fun a => ?_
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, v_eval_ratio_eq.step a, hx.step a, continuous_step_bound]
  exact le_iInf₂ fun b hb => (F.monotone (le_when_reversed U x hb)).trans_eq (hF _)

theorem of_injective_map {L₀ : Type*} [valued_complete_lattice L₀] (f : ∀ i, L₀ →o L i) (boolean_component_weight : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : step_function_structure_entropy_decomposition_determinant L₀) :
    limit_structure U (fun i => step_function_structure_entropy_decomposition_determinant.map_step_function (f i) (boolean_component_weight i) (ht i) z) (step_function_structure_entropy_decomposition_determinant.map_step_function F hV hT z) := by
  obtain ⟨v, v_eval_ratio_eq⟩ := convergent_has_limit U (ultrafilter_approximable.bounded_of_constant_measure (μ := z.measure_m_equals_opaque_constant)
    (Eventually.of_forall fun i => step_function_structure_entropy_decomposition_determinant.map_preserves_measure (f i) (boolean_component_weight i) (ht i) z))
  refine v_eval_ratio_eq.Le_antitone (by simp only [step_function_structure_entropy_decomposition_determinant.map_preserves_mean]; exact tendsto_const_nhds) fun a => ?_
  rw [step_function_structure_entropy_decomposition_determinant.map_step_eq_apply, v_eval_ratio_eq.step a, continuous_step_bound]
  exact le_iInf₂ fun b hb => (F.monotone (z.anti (le_of_lt hb))).trans_eq (hF _)

end limit_structure
end entropy_decomposition_determinant.ultrafilter_limit_structure
