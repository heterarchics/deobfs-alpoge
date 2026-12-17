module

public import Proofs.norm_integral_step_bound
public import Proofs.path_step_valuation

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_structure
universe u
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

section One
variable {L : Type*} [valued_complete_lattice L]

theorem integral_projection_identity (x : step_function_structure_entropy_decomposition_determinant L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.C_measure_equals = ∫ p, f p.1 ∂joint_step_measure x x := by
  rw [← coupling_fst_map_eq x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem identity_satisfies_property_ultrafilter_limit_structure_3 : chain_threshold_structure id := ⟨monotone_id, 1, fun a => by simp⟩

theorem prefix_sum_scalar_mul (t : ℝ≥0) : chain_threshold_structure fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem clamp_function_measurable (A : ℝ≥0) : chain_threshold_structure fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem dist_squared_via_coupling_ultrafilter_limit_structure_3_2 {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x y : step_function_structure_entropy_decomposition_determinant L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂joint_step_measure x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← comp_id_eq_self_orthogonal_pair_lattice_steps identity_satisfies_property_ultrafilter_limit_structure_3 y]
  rw [rep_distance_squared, pair_map_composition, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_bound_by_lipschitz (x : step_function_structure_entropy_decomposition_determinant L) (c d : ℝ) : dist (x.is_unit_translation c) (x.is_unit_translation d) ≤ |c - d| * √(top_val L) :=
  dist_bound_via_shift (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem parallelogram_law_ultrafilter_limit_structure_3 (x y : step_function_structure_entropy_decomposition_determinant L) : norm_from_origin (x ⊞₂ y) ^ 2 = inner_product_form (x ⊞₂ y) x + inner_product_form (x ⊞₂ y) y := by
  have h₁ := dist_self_add_eq_norm x y
  have h₂ := dist_self_add_eq_norm y x
  rw [add2_comm y x] at h₂
  rw [inner_product_form, inner_product_form, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {N : Type u} [valued_complete_lattice N]
  {U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N} {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} {z w : step_function_structure_entropy_decomposition_determinant N}

namespace limit_structure

theorem tendsto_integral_continuous (hx : limit_structure U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).C_measure_equals) 𝒰 (𝓝 (∫ a, f a ∂z.C_measure_equals)) := by
  have valuation_compat_4 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_projection_identity _ hf]
  exact hx.tendsto_integral_filter hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) valuation_compat_4)

theorem inner_product_tendsto (hx : limit_structure U x z) (hy : limit_structure U y w) : Tendsto (fun i => inner_product_form (x i) (y i)) 𝒰 (𝓝 (inner_product_form z w)) := by
  simp only [up_n_eq_low_iff]
  refine hx.tendsto_integral_filter hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_evaluation_at_limit (hx : limit_structure U x z) : Tendsto (fun i => norm_from_origin (x i)) 𝒰 (𝓝 (norm_from_origin z)) := by
  simpa only [dist_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)] using (hx.inner_product_tendsto hx).sqrt

theorem distance_tendsto (hx : limit_structure U x z) (hy : limit_structure U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [dist_self_eq_norm_sq, ← dist_sq_formula_geodesic_square_embedding, Real.sqrt_sq dist_nonneg] using
    (((hx.inner_product_tendsto hx).add (hy.inner_product_tendsto hy)).sub ((hx.inner_product_tendsto hy).const_mul 2)).sqrt

theorem norm_tendsto (hx : limit_structure U x z) : Tendsto (fun i => (x i).step_mean) 𝒰 (𝓝 z.step_mean) :=
  hx.tendsto_integral_continuous continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : limit_structure U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : limit_structure U y z :=
  ⟨hx.membership_implies_cauchy.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.mk_word_eq_of_eq (h.mono fun i hi => by rw [hi])⟩

theorem step_convergence (hx : ultrafilter_approximable 𝒰 x) (h : ∀ a, step_bound_ultrafilter_limit_structure_3 U x a = z.step a) : limit_structure U x z :=
  ⟨hx, fun a => by simp only [continuous_step_bound, h, ← z.left]⟩

theorem convergence_via_distance (hx : limit_structure U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : limit_structure U y z := by
  obtain ⟨w, hy⟩ := exists_limit_point U (x := y) <| ultrafilter_approximable.approximable_implies_cauchy fun ε hε =>
    ⟨x, hx.membership_implies_cauchy, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.distance_tendsto hy) h)]

theorem is_unit_of_is_unit_submodule (U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N) (S : ∀ i, L i) : limit_structure U (fun i => is_unit_of_is_unit_submodule (S i)) (is_unit_of_is_unit_submodule (U.cls S)) := by
  refine step_convergence (ultrafilter_approximable.step_constant_implies_bounded (R := 1) (.of_forall fun i => ⟨fun a ha => scaling_step_eq_top_nonpos _ (by linarith),
    fun a ha => scaling_step_eq_bot_gt_one _ ha⟩)) fun a => ?_
  simp only [step_bound_ultrafilter_limit_structure_3, indicator_step_eq_ite]
  split_ifs
  exacts [U.cls_top_eq_top, rfl, U.cls_bot_eq_bot]

theorem const (U : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L N) (c : ℝ) : limit_structure U (fun _ => const c) (const c) := by
  refine step_convergence (ultrafilter_approximable.step_constant_implies_bounded (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => const_step_eq_top_le (ha.trans (neg_abs_le c)),
      fun a ha => const_step_eq_bot_gt ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [step_bound_ultrafilter_limit_structure_3, const_step_eq_ite]
  split_ifs
  exacts [U.cls_top_eq_top, U.cls_bot_eq_bot]

theorem box (hx : limit_structure U x z) (hy : limit_structure U y w) : limit_structure U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, frame_derivative_formula⟩ := exists_limit_point U (hx.membership_implies_cauchy.box hy.membership_implies_cauchy)
  have norm : norm_from_origin v ^ 2 = norm_from_origin (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (frame_derivative_formula.tendsto_evaluation_at_limit.pow 2) ?_
    simp only [norm_add_sq_x]
    exact ((hx.tendsto_evaluation_at_limit.pow 2).add (hy.tendsto_evaluation_at_limit.pow 2)).add ((hx.inner_product_tendsto hy).const_mul 2)
  have prod : norm_from_origin v ^ 2 = inner_product_form v z + inner_product_form v w := by
    refine tendsto_nhds_unique (frame_derivative_formula.tendsto_evaluation_at_limit.pow 2) ?_
    simp only [parallelogram_law_ultrafilter_limit_structure_3]
    exact (frame_derivative_formula.inner_product_tendsto hx).add (frame_derivative_formula.inner_product_tendsto hy)
  rwa [← midpoint_eq_of_diam_bound ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : limit_structure U x z) {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (hc : Continuous φ) :
    limit_structure U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, frame_derivative_formula⟩ := exists_limit_point U (hx.membership_implies_cauchy.comp h)
  obtain ⟨C, hC⟩ := h.function_growth_bounds
  have lim := hx.tendsto_integral_filter frame_derivative_formula (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← dist_squared_via_coupling_ultrafilter_limit_structure_3_2 h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem is_unit_dilation (hx : limit_structure U x z) (A : ℝ≥0) : limit_structure U (fun i => (x i).is_unit_dilation A) (z.is_unit_dilation A) := by
  simpa only [clamp_eq_comp A (clamp_function_measurable A)] using hx.comp (clamp_function_measurable A) (by fun_prop)

theorem smul (hx : limit_structure U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    limit_structure U (fun i => t i • x i) (τ • z) := by
  have fixed : limit_structure U (fun i => τ • x i) (τ • z) := by
    simpa only [scalar_mul_eq_comp τ (prefix_sum_scalar_mul τ)] using hx.comp (prefix_sum_scalar_mul τ) (by fun_prop)
  refine fixed.convergence_via_distance ?_
  simpa only [normed_smul_metric_space.dist_smul_eq, sub_self, abs_zero, zero_mul, norm_from_origin] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_evaluation_at_limit

theorem is_unit_translation (hx : limit_structure U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    limit_structure U (fun i => (x i).is_unit_translation (c i)) (z.is_unit_translation γ) := by
  have fixed : limit_structure U (fun i => (x i).is_unit_translation γ) (z.is_unit_translation γ) := by
    simpa only [join_const_eq_shift] using hx.box (const U γ)
  refine fixed.convergence_via_distance (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_bound_by_lipschitz _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.rank_tendsto_limit.sqrt

theorem ball_map {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {N' : Type u} [valued_complete_lattice N'] (U' : valued_complete_lattice.ultrafilter_limit_structure_matroid_filtration_valuation 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (frame_derivative_formula : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : limit_structure U x z) : limit_structure U' (fun i => ball_map (f i) (frame_derivative_formula i) (ht i) (x i)) (ball_map F hV hT z) := by
  refine ⟨hx.membership_implies_cauchy.bounded_respects (.of_forall fun i => map_measure_preserved _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => step_bound_ultrafilter_limit_structure_3 U x b :=
    Antitone.directed_ge fun _ _ h => step_bound_antitone U x h
  rw [map_step_eq_apply, hx.step, continuous_step_bound, continuous_step_bound, iInf_subtype', iInf_subtype',
    valued_complete_lattice.lipschitz_monotone_commutes_iInf_public F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem map_of_injective_2 {L₀ : Type*} [valued_complete_lattice L₀] (f : ∀ i, L₀ →o L i) (frame_derivative_formula : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : step_function_structure_entropy_decomposition_determinant L₀) :
    limit_structure U (fun i => step_function_structure_entropy_decomposition_determinant.ball_map (f i) (frame_derivative_formula i) (ht i) z) (step_function_structure_entropy_decomposition_determinant.ball_map F hV hT z) :=
  step_convergence (ultrafilter_approximable.constant_measure_implies_cauchy (.of_forall fun _ => map_measure_preserved _ _ _ _)) fun _ => (hF _).symm

end limit_structure
end entropy_decomposition_determinant.ultrafilter_limit_structure
