module

public import Proofs.monotone_map_step_bounds
public import Proofs.weak_measure_convergence

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_structure
universe u
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

section One
variable {L : Type*} [valued_complete_lattice L]

theorem norm_sq_integrable (x : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.ad_equiv_t_scalar_action := by
  simpa only [Real.norm_eq_abs, sq_abs] using (identity_memLp2 x).integrable_sq

theorem dist_to_truncation_sq_integral (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : dist x (x.is_unit_dilation A) ^ 2 = ∫ a, precompose_injective A a ∂x.ad_equiv_t_scalar_action := clamp_operator_dist_sq A x

theorem comp_measure_map_ultrafilter_limit_structure_3 {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : (comp φ h x).ad_equiv_t_scalar_action = x.ad_equiv_t_scalar_action.map φ := by
  have hm := h.mono.measurable
  rw [ad_equiv_t_scalar_action, pair_map_composition, ← coupling_fst_map_eq x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hm measurable_fst]
  rfl

theorem comp_truncation_distance_bound {φ : ℝ → ℝ} (h : chain_threshold_structure φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|)) (A : ℝ≥0)
    (x : step_function_structure_entropy_decomposition_determinant L) : dist (comp φ h x) ((comp φ h x).is_unit_dilation (K * (1 + A))) ≤ K * dist x (x.is_unit_dilation A) := by
  refine (sq_le_sq₀ dist_nonneg (by positivity)).1 ?_
  rw [mul_pow, dist_to_truncation_sq_integral, dist_to_truncation_sq_integral, comp_measure_map_ultrafilter_limit_structure_3,
    integral_map h.mono.measurable.aemeasurable (tail_distance_squared_continuous _).aestronglyMeasurable, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _)
    ((tail_distance_integrable (norm_sq_integrable x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [precompose_injective, ← mul_pow, Real.norm_eq_abs]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  have := mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg
  push_cast
  linarith [hK a]

theorem bounded_implies_ultrafilter_limit_structure_3 {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : bounded_support_step x R :=
  bounded_steps_iff_const_bound.2 ⟨h₁, h₂⟩

theorem add_support_bound {x y : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R') : bounded_support_step (x ⊞₂ y) (R + R') := by
  have sum : ∀ c d : ℝ, (const c : step_function_structure_entropy_decomposition_determinant L) ⊞₂ const d = const (c + d) := fun c d => by
    rw [join_const_eq_shift, ← zero_add_const_eq_const, shift_add_compose_orthogonal_pair_lattice_steps, zero_add_const_eq_const]
  refine bounded_implies_ultrafilter_limit_structure_3 ?_ ?_
  · rw [neg_add, ← sum]; exact box_superset (bounded_steps_iff_const_bound.1 hx).1 (bounded_steps_iff_const_bound.1 hy).1
  · rw [← sum]; exact box_superset (bounded_steps_iff_const_bound.1 hx).2 (bounded_steps_iff_const_bound.1 hy).2

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}

def ultrafilter_approximable (𝒰 : Ultrafilter I) (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_unit_dilation A) ≤ ε

namespace ultrafilter_approximable

theorem step_constant_implies_bounded {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), bounded_support_step (x i) R) : ultrafilter_approximable 𝒰 x :=
  fun _ hε => ⟨R.toNNReal, h.mono fun _ hi => by
    rw [(hi.mono (Real.le_coe_toNNReal R)).scale_by_idempotent, dist_self]; exact hε.le⟩

theorem approximable_implies_cauchy (h : ∀ ε > 0, ∃ y, ultrafilter_approximable 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) : ultrafilter_approximable 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, of_target⟩ := h (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 4) (by positivity)
  refine ⟨A, (of_target.and hA).mono fun i hi => ?_⟩
  linarith [dist_to_truncation_bound_orthogonal_pair_lattice_steps_2 (x := x i) (truncation_has_bounded_support (y i) A), dist_triangle (x i) (y i) ((y i).is_unit_dilation A),
    hi.1, hi.2]

theorem congr (hx : ultrafilter_approximable 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : ultrafilter_approximable 𝒰 y :=
  fun ε hε => (hx ε hε).imp fun _ hA => (hA.and h).mono fun _ hi => hi.2 ▸ hi.1

theorem bounded_respects {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {x' : ∀ i, step_function_structure_entropy_decomposition_determinant (L' i)} (hx : ultrafilter_approximable 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).ad_equiv_t_scalar_action = (x i).ad_equiv_t_scalar_action) : ultrafilter_approximable 𝒰 x' := fun ε hε =>
  (hx ε hε).imp fun A hA => (hA.and h).mono fun i hi => le_trans (le_of_eq <|
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [clamp_operator_dist_sq, clamp_operator_dist_sq, hi.2])) hi.1

theorem constant_measure_implies_cauchy {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).ad_equiv_t_scalar_action = μ) : ultrafilter_approximable 𝒰 x := by
  obtain ⟨j, hj⟩ := h.exists
  intro ε hε
  obtain ⟨A, hA⟩ := (Metric.tendsto_nhds.1 (truncation_tendsto_self (x j)) ε hε).exists
  refine ⟨A, h.mono fun i hi => le_trans (le_of_eq ?_) (dist_comm (x j) _ ▸ hA).le⟩
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [clamp_operator_dist_sq, clamp_operator_dist_sq, hi, hj])

theorem loc_finite_support {ι : Type*} (s : Finset ι) {z : ι → ∀ i, step_function_structure_entropy_decomposition_determinant (L i)} (h : ∀ k ∈ s, ultrafilter_approximable 𝒰 (z k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).is_unit_dilation A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_truncation_monotone (z k i) (Finset.le_sup (f := A) hk)]

theorem computable_pair_computable_function_closure_5_2 (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).is_unit_dilation A) ≤ ε ∧ dist (y i) ((y i).is_unit_dilation A) ≤ ε := by
  obtain ⟨A, hA⟩ := loc_finite_support Finset.univ (z := fun b : Bool => if b then x else y)
    (fun b _ => by cases b; exacts [hy, hx]) hε
  exact ⟨A, hA.mono fun i hi => ⟨hi true (Finset.mem_univ _), hi false (Finset.mem_univ _)⟩⟩

theorem comp (hx : ultrafilter_approximable 𝒰 x) {φ : ℝ → ℝ} (h : chain_threshold_structure φ) : ultrafilter_approximable 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.function_growth_bounds
  have hK : ∀ a, |φ a| ≤ C.toNNReal * (1 + |a|) := fun a =>
    (hC a).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (by positivity))
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (C.toNNReal + 1)) (by positivity)
  refine ⟨_, hA.mono fun i hi => (comp_truncation_distance_bound h hK A (x i)).trans ?_⟩
  rw [le_div_iff₀ (by positivity)] at hi
  nlinarith [dist_nonneg (x := x i) (y := (x i).is_unit_dilation A)]

theorem box (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) : ultrafilter_approximable 𝒰 fun i => x i ⊞₂ y i := by
  refine approximable_implies_cauchy fun ε hε => ?_
  obtain ⟨A, hA⟩ := hx.computable_pair_computable_function_closure_5_2 hy (half_pos hε)
  refine ⟨fun i => (x i).is_unit_dilation A ⊞₂ (y i).is_unit_dilation A, step_constant_implies_bounded (.of_forall fun i =>
    add_support_bound (truncation_has_bounded_support _ A) (truncation_has_bounded_support _ A)), hA.mono fun i hi => (shift_isometry _ _ _ _).trans ?_⟩
  linarith [hi.1, hi.2]

end ultrafilter_approximable
end entropy_decomposition_determinant.ultrafilter_limit_structure
