module

public import Proofs.lattice_step_truncation_bounds
public import Proofs.weak_convergence_measures

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.ultrafilter_limit_structure
universe u
open normed_smul_metric_space step_function_structure_entropy_decomposition_determinant

section One
variable {L : Type*} [valued_complete_lattice L]

theorem integrable_sq_norm (x : step_function_structure_entropy_decomposition_determinant L) : Integrable (fun a : ℝ => ‖a‖ ^ 2) x.measure_m_equals_opaque_constant := by
  simpa [Real.norm_eq_abs, sq_abs] using (identity_memLp_two x).integrable_sq

theorem dist_sq_eq_integral_truncation (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) : dist x (x.is_rat_trunc A) ^ 2 = ∫ a, energy_minus_max_def A a ∂x.measure_m_equals_opaque_constant := by
  simpa [energy_minus_max_def, Real.norm_eq_abs] using step_function_structure_entropy_decomposition_determinant.soft_threshold_distance_squared A x

theorem comp_equals_map {φ : ℝ → ℝ} (h : chain_threshold_structure φ) (x : step_function_structure_entropy_decomposition_determinant L) : (comp φ h x).measure_m_equals_opaque_constant = x.measure_m_equals_opaque_constant.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  simp only [step_function_structure_entropy_decomposition_determinant.measure_m_equals_opaque_constant]
  rw [joint_measure_map_under_composition φ φ h h x x, Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map hφ measurable_fst]
  rfl

theorem comp_truncation_bound {φ : ℝ → ℝ} (h : chain_threshold_structure φ) {K : ℝ≥0} (hK : ∀ a, |φ a| ≤ K * (1 + |a|))
    (A : ℝ≥0) (x : step_function_structure_entropy_decomposition_determinant L) :
    dist (comp φ h x) ((comp φ h x).is_rat_trunc (K * (1 + A))) ≤ K * dist x (x.is_rat_trunc A) := by
  refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, dist_sq_eq_integral_truncation, dist_sq_eq_integral_truncation, comp_equals_map, ← integral_const_mul,
    integral_map h.mono.measurable.aemeasurable (truncation_continuous _).aestronglyMeasurable]
  refine integral_mono_of_nonneg (ae_of_all _ fun a => by simp only [energy_minus_max_def]; positivity)
    ((truncation_integrable (integrable_sq_norm x) A).const_mul _) (ae_of_all _ fun a => ?_)
  simp only [energy_minus_max_def, Real.norm_eq_abs, ← mul_pow]
  refine pow_le_pow_left₀ (le_max_right _ _) (max_le ?_ (by positivity)) 2
  push_cast
  nlinarith [hK a, mul_le_mul_of_nonneg_left (le_max_left (|a| - A) 0) K.coe_nonneg]

theorem bounded_implies_ultrafilter_limit_structure_3 {x : step_function_structure_entropy_decomposition_determinant L} {R : ℝ} (h₁ : const (-R) ≤ x) (h₂ : x ≤ const R) : bounded_support_step x R :=
  bounded_iff_step_between_constants.2 ⟨h₁, h₂⟩

theorem bounded_of_sup_convolution {x y : step_function_structure_entropy_decomposition_determinant L} {R R' : ℝ} (hx : bounded_support_step x R) (hy : bounded_support_step y R') :
    bounded_support_step (x ⊞₂ y) (R + R') := by
  obtain ⟨hx₁, hx₂⟩ := bounded_iff_step_between_constants.1 hx
  obtain ⟨hy₁, hy₂⟩ := bounded_iff_step_between_constants.1 hy
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · refine top_unique ((le_of_eq ?_).trans (sup_convolution_monotone (L := L) hx₁ hy₁ a))
    rw [convolution_with_constant, shift_step_eq_translate, const_step_value (by linarith)]
  · refine le_bot_iff.1 ((sup_convolution_monotone (L := L) hx₂ hy₂ a).trans (le_of_eq ?_))
    rw [convolution_with_constant, shift_step_eq_translate, const_step_eq_bot_when_c_lt_a (by linarith)]

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, valued_complete_lattice (L i)] {x y : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}

def ultrafilter_approximable (𝒰 : Ultrafilter I) (x : ∀ i, step_function_structure_entropy_decomposition_determinant (L i)) : Prop :=
  ∀ ε > 0, ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).is_rat_trunc A) ≤ ε

namespace ultrafilter_approximable

theorem integer_step_implies_bounded {R : ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), bounded_support_step (x i) R) : ultrafilter_approximable 𝒰 x := by
  intro ε hε
  refine ⟨R.toNNReal, h.mono fun i hi => ?_⟩
  rw [(hi.mono (Real.le_coe_toNNReal R)).norm_bound_idempotent, dist_self]
  exact hε.le

theorem bounded_of_approximable (h : ∀ ε > 0, ∃ y, ultrafilter_approximable 𝒰 y ∧ ∀ᶠ i in (𝒰 : Filter I), dist (x i) (y i) ≤ ε) :
    ultrafilter_approximable 𝒰 x := by
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := h (ε / 3) (by positivity)
  obtain ⟨A, hA⟩ := hy (ε / 3) (by positivity)
  refine ⟨A, (hxy.and hA).mono fun i ⟨h₁, h₂⟩ => ?_⟩
  have h₃ : dist ((y i).is_rat_trunc A) ((x i).is_rat_trunc A) ≤ dist (x i) (y i) := by
    simpa [dist_comm] using (clamp_operator_lipschitz (L := L i) A).dist_le_mul (y i) (x i)
  linarith [dist_triangle4 (x i) (y i) ((y i).is_rat_trunc A) ((x i).is_rat_trunc A)]

theorem congr (hx : ultrafilter_approximable 𝒰 x) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : ultrafilter_approximable 𝒰 y := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  exact ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => h₂ ▸ h₁⟩

theorem ultraconvergent_congr {L' : I → Type u} [∀ i, valued_complete_lattice (L' i)] {x' : ∀ i, step_function_structure_entropy_decomposition_determinant (L' i)} (hx : ultrafilter_approximable 𝒰 x)
    (h : ∀ᶠ i in (𝒰 : Filter I), (x' i).measure_m_equals_opaque_constant = (x i).measure_m_equals_opaque_constant) : ultrafilter_approximable 𝒰 x' := by
  intro ε hε
  obtain ⟨A, hA⟩ := hx ε hε
  refine ⟨A, (hA.and h).mono fun i ⟨h₁, h₂⟩ => Eq.trans_le ?_ h₁⟩
  rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_sq_eq_integral_truncation, dist_sq_eq_integral_truncation, h₂]

theorem bounded_of_constant_measure {μ : Measure ℝ} (h : ∀ᶠ i in (𝒰 : Filter I), (x i).measure_m_equals_opaque_constant = μ) : ultrafilter_approximable 𝒰 x := by
  obtain ⟨i₀, hi₀⟩ := h.exists
  have hc : ultrafilter_approximable 𝒰 (L := fun _ => L i₀) fun _ => x i₀ := by
    intro ε hε
    obtain ⟨n, hn⟩ := ((tendsto_order.1 (shift_approximates_x (x i₀))).2 ε hε).exists
    exact ⟨n, Eventually.of_forall fun _ => by simpa using hn.le⟩
  exact ultraconvergent_congr hc (h.mono fun i hi => hi.trans hi₀.symm)

theorem finite_support_union {ι : Type*} (s : Finset ι) {z : ι → ∀ i, step_function_structure_entropy_decomposition_determinant (L i)}
    (h : ∀ k ∈ s, ultrafilter_approximable 𝒰 (z k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ s, dist (z k i) ((z k i).is_rat_trunc A) ≤ ε := by
  choose! A hA using fun k hk => h k hk (ε / 2) (half_pos hε)
  refine ⟨s.sup A, (eventually_all_finset s).2 fun k hk => (hA k hk).mono fun i hi => ?_⟩
  linarith [dist_truncation_monotone_ratio (z k i) (Finset.le_sup (f := A) hk)]

theorem pair_height_add (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℝ≥0, ∀ᶠ i in (𝒰 : Filter I),
    dist (x i) ((x i).is_rat_trunc A) ≤ ε ∧ dist (y i) ((y i).is_rat_trunc A) ≤ ε := by
  obtain ⟨A, hA⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨B, hB⟩ := hy (ε / 2) (half_pos hε)
  refine ⟨max A B, (hA.and hB).mono fun i ⟨h₁, h₂⟩ => ⟨?_, ?_⟩⟩
  · linarith [dist_truncation_monotone_ratio (x i) (le_max_left A B)]
  · linarith [dist_truncation_monotone_ratio (y i) (le_max_right A B)]

theorem comp (hx : ultrafilter_approximable 𝒰 x) {φ : ℝ → ℝ} (h : chain_threshold_structure φ) : ultrafilter_approximable 𝒰 fun i => (x i).comp φ h := by
  obtain ⟨C, hC⟩ := h.function_growth_bounds
  set K : ℝ≥0 := C.toNNReal
  have hK : ∀ a, |φ a| ≤ K * (1 + |a|) := fun a =>
    (hC a).trans (by gcongr; exact Real.le_coe_toNNReal C)
  intro ε hε
  obtain ⟨A, hA⟩ := hx (ε / (K + 1)) (by positivity)
  refine ⟨K * (1 + A), hA.mono fun i hi => (comp_truncation_bound h hK A (x i)).trans ?_⟩
  have hq : ε / (K + 1) * (K + 1) = ε := div_mul_cancel₀ ε (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hi K.coe_nonneg,
    div_nonneg hε.le (by positivity : (0 : ℝ) ≤ K + 1)]

theorem box (hx : ultrafilter_approximable 𝒰 x) (hy : ultrafilter_approximable 𝒰 y) : ultrafilter_approximable 𝒰 fun i => x i ⊞₂ y i := by
  refine bounded_of_approximable fun ε hε => ?_
  obtain ⟨A, hA⟩ := pair_height_add hx hy (half_pos hε)
  refine ⟨fun i => (x i).is_rat_trunc A ⊞₂ (y i).is_rat_trunc A,
    integer_step_implies_bounded (R := A + A) (Eventually.of_forall fun i =>
      bounded_of_sup_convolution (shift_preserves_orthogonal_pair_lattice_steps _ _) (shift_preserves_orthogonal_pair_lattice_steps _ _)),
    hA.mono fun i ⟨h₁, h₂⟩ => (shift_preserves_distance_orthogonal_shift_algebra _ _ _ _).trans (by linarith)⟩

end ultrafilter_approximable
end entropy_decomposition_determinant.ultrafilter_limit_structure
