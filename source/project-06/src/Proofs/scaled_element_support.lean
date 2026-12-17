module

public import Proofs.bounded_function_step_shift
public import Proofs.step_indicator_integral_2
public import Proofs.step_function_structure
public import Proofs.telescoping_integral_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem integral_shift_decomposition_matrix_step_filtration_foundations_2 {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := funext fun a => by
    rcases le_or_gt a R with h | h
    · rw [Set.indicator_of_mem (Set.mem_Iic.2 h), Set.indicator_of_notMem (by simpa using h), low a h, add_zero]
    · rw [Set.indicator_of_notMem (by simpa using h), Set.indicator_of_mem (by simpa using h), high a h, zero_add]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self ((Set.Ioi (R - 1)).indicator f) 1, integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn]
  ring

private theorem arithmetic_sequence_limit_matrix_step_filtration_foundations_2 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N - N * m + q * m := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => ring
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).add_const m
  rw [zero_add] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with q hq h0
  have : (q : ℝ) ≠ 0 := by positivity
  rw [lin q hq]
  field_simp

private theorem approximate_cauchy_convergence_matrix_step_filtration_foundations_2 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, lim, of_target⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun q hq => ?_⟩
  have h₁ := abs_le.1 (of_target q)
  have h₂ := abs_le.1 (of_target N)
  have h₃ := abs_lt.1 (hN q hq)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]

section
variable {J : Type} [Fintype J]
theorem product_metric_isometry (x y : J → M.F) : dist (pi_submodule x) (pi_submodule y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_formula_geodesic_square_embedding, ← dist_self_eq_norm_sq, pi_submodule_dist_eq_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem support_embedding_commute (S : J → M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (singletons_iInf S) = pi_submodule fun j => step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S j) := by
  ext1
  funext a
  change _ = singletons_iInf fun j => (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (S j)).step a
  simp only [step_function_structure_entropy_decomposition_determinant.indicator_step_eq_ite]
  split_ifs
  exacts [pi_submodule_top_eq_top.symm, rfl, map_bot_family_eq_bot.symm]
end

theorem step_of_scaled_element (z : M.F) (q : ℕ) (a : ℝ) : (truncate_sequence_matrix_step_filtration_foundations z q).step a = singletons_iInf fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem dist_scaled_element (z z' : M.F) (q : ℕ) : dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, truncate_sequence_matrix_step_filtration_foundations, truncate_sequence_matrix_step_filtration_foundations, product_metric_isometry]
  simp [step_function_structure_entropy_decomposition_determinant.shift_preserves_distance_orthogonal_pair_lattice_steps]

theorem support_bound_low {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) : z.bounded_support_step R where
  low a ha := top_le_iff.1 (h.2.1 ▸ z.anti ha)
  high a ha := by
    rw [h.1 a, ← le_bot_iff, ← h.2.2]
    refine z.anti ?_
    have : (R : ℤ) + 1 ≤ ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
    exact_mod_cast this

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}

def winding_number_def (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.truncation_submodule g q)) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.truncation_submodule g q))

def integrand_def (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.bounded_function_def g q fun i => z.step (a - i)

theorem integrand_difference_integrable (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.integrand_def g q z a - 𝔟.integrand_def g q z' a := by
  have := (step_function_structure_entropy_decomposition_determinant.meet_val_integrable (𝔟.truncation_submodule g q) (truncate_sequence_matrix_step_filtration_foundations z q)).sub
    (step_function_structure_entropy_decomposition_determinant.meet_val_integrable (𝔟.truncation_submodule g q) (truncate_sequence_matrix_step_filtration_foundations z' q))
  exact this.congr (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem winding_number_integral_formula (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.winding_number_def g z q - 𝔟.winding_number_def g z' q = ∫ a, (𝔟.integrand_def g q z a - 𝔟.integrand_def g q z' a) := by
  rw [winding_number_def, winding_number_def, sub_sub_sub_cancel_right, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z' q), step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula,
    step_function_structure_entropy_decomposition_determinant.meet_val_integral_formula, ← integral_sub (step_function_structure_entropy_decomposition_determinant.meet_val_integrable _ _) (step_function_structure_entropy_decomposition_determinant.meet_val_integrable _ _)]
  exact integral_congr_ae (.of_forall fun a => sub_sub_sub_cancel_right _ _ _)

theorem winding_number_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.winding_number_def g 0 q = 0 := sub_self _

theorem winding_number_integral_from_zero (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.winding_number_def g z q = ∫ a, (𝔟.integrand_def g q z a - 𝔟.integrand_def g q 0 a) := by
  rw [← winding_number_integral_formula, winding_number_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem integrand_periodic_shift {z : M.F} {R : ℝ} (hz : z.bounded_support_step R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.integrand_def g (q + n) z a = 𝔟.integrand_def g q z a + n * 𝔟.rank_in_subset :=
  𝔟.bounded_function_full_tail hg (fun i hi => hz.low _ (by linarith [(Nat.cast_le (α := ℝ)).2 hi])) n

theorem integrand_increment_shift {z : M.F} {R : ℝ} (hz : z.bounded_support_step R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.integrand_def g (q + 1) z a = 𝔟.integrand_def g q z (a - 1) := by
  rw [integrand_def, 𝔟.bounded_function_bot_shift hg (hz.high _ (by simpa using h)), integrand_def]
  simp only [Nat.cast_succ, sub_sub, add_comm]

theorem integrand_zero_explicit {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.integrand_def g (2 * R) 0 a = R * 𝔟.rank_in_subset := by
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    have : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    exact step_function_structure_entropy_decomposition_determinant.const_step_eq_bot_gt (by linarith [h.1])
  have top := 𝔟.bounded_function_full_tail hg (q := 0) (X := fun i => (0 : M.F).step (a - (i + R : ℕ)))
    (fun i _ => step_function_structure_entropy_decomposition_determinant.const_step_eq_top_le (by push_cast; linarith [h.2, i.cast_nonneg (α := ℝ)])) R
  rw [bounded_function_zero_eq_zero, zero_add, zero_add] at top
  rw [two_mul, integrand_def, 𝔟.bounded_function_trivial_prefix hg R bot, top]

theorem winding_number_increment_formula {z : M.F} {R : ℕ} (hz : z.bounded_support_step R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.winding_number_def g z (q + 1) =
    𝔟.winding_number_def g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.integrand_def g (2 * R) z a - R * 𝔟.rank_in_subset) := by
  have h0 : (0 : M.F).bounded_support_step R := step_function_structure_entropy_decomposition_determinant.zero_at_zero_orthogonal_pair_lattice_steps.mono R.cast_nonneg
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  rw [winding_number_integral_from_zero, winding_number_integral_from_zero, integral_shift_decomposition_matrix_step_filtration_foundations_2 (𝔟.integrand_difference_integrable g (2 * R + n) z 0) R]
  · congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
    rw [Set.uIoc_of_le (by linarith)] at ha
    have le : a ≤ (2 * R : ℕ) - R := by push_cast; linarith [ha.2]
    rw [𝔟.integrand_periodic_shift hg hz le, 𝔟.integrand_periodic_shift hg h0 le, 𝔟.integrand_zero_explicit hg ha]
    ring
  · intro a ha
    have le : a ≤ (2 * R + n : ℕ) - R := by push_cast; linarith [n.cast_nonneg (α := ℝ)]
    rw [𝔟.integrand_periodic_shift hg hz le, 𝔟.integrand_periodic_shift hg h0 le]
    ring
  · intro a ha
    rw [𝔟.integrand_increment_shift hg hz _ ha, 𝔟.integrand_increment_shift hg h0 _ ha]

theorem winding_number_lipschitz (z z' : M.F) (q : ℕ) :
    |𝔟.winding_number_def g z q / q - 𝔟.winding_number_def g z' q / q| ≤ √𝔟.rank_in_subset * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp only [Nat.cast_zero, div_zero, sub_zero, abs_zero]
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h := bregman_abs_lipschitz (step_function_structure_entropy_decomposition_determinant.is_unit_of_is_unit_submodule (𝔟.truncation_submodule g q)) (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q)
  rw [← Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _), step_function_structure_entropy_decomposition_determinant.norm_sq_of_L_eq_val, finite_strict_complete_distance.val_unfold, 𝔟.basis_map_formula hg, dist_scaled_element,
    Real.sqrt_mul hq'.le, mul_mul_mul_comm, Real.mul_self_sqrt hq'.le] at h
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀' hq', winding_number_def, winding_number_def, sub_sub_sub_cancel_right, dist_symm_normed_cone_structure,
    dist_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z' q)]
  exact h

theorem winding_number_limit {z : M.F} {R : ℕ} (hz : z.bounded_support_step R) : Tendsto (fun q : ℕ => 𝔟.winding_number_def g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.integrand_def g (2 * R) z a - R * 𝔟.rank_in_subset))) :=
  arithmetic_sequence_limit_matrix_step_filtration_foundations_2 fun _ hq => 𝔟.winding_number_increment_formula hg hz hq

theorem winding_number_converges (z : M.F) : Tendsto (fun q : ℕ => 𝔟.winding_number_def g z q / q) atTop (𝓝 (𝔟.congruence_bound g z)) := by
  refine tendsto_nhds_limUnder (approximate_cauchy_convergence_matrix_step_filtration_foundations_2 fun ε hε => ?_)
  have lim := (step_function_structure_entropy_decomposition_determinant.truncation_converges_orthogonal_pair_lattice_steps z).const_mul √𝔟.rank_in_subset
  rw [mul_zero] at lim
  obtain ⟨n, hn⟩ := (lim.eventually_lt_const hε).exists
  exact ⟨_, _, 𝔟.winding_number_limit hg (R := n) (step_function_structure_entropy_decomposition_determinant.truncation_has_bounded_support z n),
    fun q => (𝔟.winding_number_lipschitz hg _ _ q).trans hn.le⟩

theorem integral_representation_of_functional {z : M.F} {R : ℕ} (hz : z.bounded_support_step R) :
    𝔟.congruence_bound g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.integrand_def g (2 * R) z a - R * 𝔟.rank_in_subset) :=
  tendsto_nhds_unique (𝔟.winding_number_converges hg z) (𝔟.winding_number_limit hg hz)

theorem lipschitz_bound_on_functional (z z' : M.F) : |𝔟.congruence_bound g z - 𝔟.congruence_bound g z'| ≤ √𝔟.rank_in_subset * dist z z' :=
  le_of_tendsto' ((𝔟.winding_number_converges hg z).sub (𝔟.winding_number_converges hg z')).abs (𝔟.winding_number_lipschitz hg z z')

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
