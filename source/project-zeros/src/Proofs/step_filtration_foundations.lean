module
public import Proofs.basis_function_increment
public import Proofs.sign_function_integral
public import Proofs.lattice_step_functions
public import Proofs.riemann_sum_norm_bounds

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem integral_shift_decomposition_matrix_step_filtration_foundations_3 {f f' : ℝ → ℝ} (hf : Integrable f) (R : ℝ) (low : ∀ a ≤ R, f' a = f a)
    (high : ∀ a > R, f' a = f (a - 1)) : ∫ a, f' a = (∫ a, f a) + ∫ a in (R - 1)..R, f a := by
  have e : f' = fun a => (Set.Iic R).indicator f a + (Set.Ioi (R - 1)).indicator f (a - 1) := by
    funext a
    rcases le_or_gt a R with h | h
    · simp [h, h.not_gt, low a h]
    · simp [h, h.not_ge, high a h]
  rw [e, integral_add (hf.indicator measurableSet_Iic) ((hf.indicator measurableSet_Ioi).comp_sub_right 1),
    integral_sub_right_eq_self (fun a => (Set.Ioi (R - 1)).indicator f a), integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi, ← intervalIntegral.integral_Iic_sub_Iic hf.integrableOn hf.integrableOn,
    ← intervalIntegral.integral_Iic_add_Ioi (b := R - 1) hf.integrableOn hf.integrableOn]
  ring

private theorem arithmetic_sequence_limit_matrix_step_filtration_foundations_3 {c : ℕ → ℝ} {N : ℕ} {m : ℝ} (h : ∀ q ≥ N, c (q + 1) = c q + m) :
    Tendsto (fun q : ℕ => c q / q) atTop (𝓝 m) := by
  have lin : ∀ q ≥ N, c q = c N + (q - N) * m := by
    intro q hq
    induction q, hq using Nat.le_induction with
    | base => simp
    | succ q hq ih => rw [h q hq, ih]; push_cast; ring
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (c N - N * m)).const_add m
  refine (add_zero m ▸ lim).congr' ((eventually_gt_atTop N).mono fun q hq => ?_)
  have : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  dsimp only
  rw [lin q hq.le]
  field_simp
  ring

private theorem approximate_cauchy_convergence_matrix_step_filtration_foundations_3 {c : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ (c' : ℕ → ℝ) (m : ℝ), Tendsto c' atTop (𝓝 m) ∧ ∀ q, |c q - c' q| ≤ ε) :
    ∃ m, Tendsto c atTop (𝓝 m) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨c', m, hm, hc⟩ := h (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 hm.cauchySeq (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := abs_le.1 (hc n)
  have h2 := abs_le.1 (hc N)
  have h3 := abs_lt.1 (Real.dist_eq _ _ ▸ hN n hn)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

section
variable {J : Type} [Fintype J]
theorem pi_map_dist_sq_eq_sum (x y : J → M.F) : dist (pi_submodule x) (pi_submodule y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_sq_expansion_normed_cone_structure, ← norm_sq_eq_sq_norm, pi_map_norm_sq_eq_sum]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]

theorem subgroup_embedding_commutes (S : J → M.Sub Unit) : step_function_structure_entropy_decomposition_determinant.of_submodule (singletons_iInf S) = pi_submodule fun j => step_function_structure_entropy_decomposition_determinant.of_submodule (S j) := by
  ext1; funext a
  show _ = singletons_iInf fun j => (step_function_structure_entropy_decomposition_determinant.of_submodule (S j)).step a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [step_function_structure_entropy_decomposition_determinant.indicator_step_value, h0, h1, pi_map_top, pi_bot_x]
end

theorem step_shift (z : M.F) (q : ℕ) (a : ℝ) : (truncate_sequence_matrix_step_filtration_foundations z q).step a = singletons_iInf fun i : Fin q => z.step (a - (i : ℕ)) := by
  simp only [truncate_sequence_matrix_step_filtration_foundations, ← step_function_structure_entropy_decomposition_determinant.shift_step_eq_translate]
  rfl

theorem step_distance_scaling (z z' : M.F) (q : ℕ) : dist (truncate_sequence_matrix_step_filtration_foundations z q) (truncate_sequence_matrix_step_filtration_foundations z' q) = √q * dist z z' := by
  rw [← Real.sqrt_sq dist_nonneg, truncate_sequence_matrix_step_filtration_foundations, truncate_sequence_matrix_step_filtration_foundations, pi_map_dist_sq_eq_sum]
  simp only [step_function_structure_entropy_decomposition_determinant.dist_preserved_under_step_map, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.sqrt_mul q.cast_nonneg, Real.sqrt_sq dist_nonneg]

theorem bounded_implies_integral_scaling_and_lax_approximation {z : M.F} {R : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) : z.bounded_support_step R := by
  refine ⟨fun a ha => eq_top_iff.2 (h.2.1 ▸ z.anti ha), fun a ha => ?_⟩
  have c : (R : ℝ) + 1 ≤ ⌈a⌉ := by
    exact_mod_cast (Int.add_one_le_iff.2 (Int.lt_ceil.2 (by exact_mod_cast ha)) : (R : ℤ) + 1 ≤ ⌈a⌉)
  rw [h.1 a]
  exact eq_bot_iff.2 (h.2.2 ▸ z.anti c)

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K}

def winding_number_def (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) : ℝ :=
  inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q)) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q))

def integrand_def (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z : M.F) (a : ℝ) : ℝ := 𝔟.bounded_function_def g q fun i => z.step (a - i)

private theorem meet_value_identity (q : ℕ) (z : M.F) (a : ℝ) :
    valued_lattice.val (𝔟.truncation_submodule g q ⊓ (truncate_sequence_matrix_step_filtration_foundations z q).step a) = 𝔟.integrand_def g q z a := by
  rw [step_shift]
  rfl

theorem integrable_bezout_difference (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) (z z' : M.F) :
    Integrable fun a => 𝔟.integrand_def g q z a - 𝔟.integrand_def g q z' a := by
  refine ((step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable (𝔟.truncation_submodule g q) (truncate_sequence_matrix_step_filtration_foundations z q)).sub
    (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable (𝔟.truncation_submodule g q) (truncate_sequence_matrix_step_filtration_foundations z' q))).congr (.of_forall fun a => ?_)
  simp only [Pi.sub_apply, meet_value_identity, sub_sub_sub_cancel_right]

theorem bezout_diff_as_integral (g : Matrix (Fin 2) (Fin 2) K) (z z' : M.F) (q : ℕ) :
    𝔟.winding_number_def g z q - 𝔟.winding_number_def g z' q = ∫ a, (𝔟.integrand_def g q z a - 𝔟.integrand_def g q z' a) := by
  rw [winding_number_def, winding_number_def, sub_sub_sub_cancel_right, inner_symm_normed_cone_structure, inner_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z' q), step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set,
    step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, ← integral_sub (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable _ _) (step_function_structure_entropy_decomposition_determinant.lattice_meet_integrable _ _)]
  simp only [meet_value_identity, sub_sub_sub_cancel_right]

theorem winding_number_zero (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ) : 𝔟.winding_number_def g 0 q = 0 := sub_self _

theorem integral_difference_formula (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (q : ℕ) :
    𝔟.winding_number_def g z q = ∫ a, (𝔟.integrand_def g q z a - 𝔟.integrand_def g q 0 a) := by
  rw [← bezout_diff_as_integral, winding_number_zero, sub_zero]

variable (hg : g.det ≠ 0)
include hg

theorem bezout_add_n_shift {z : M.F} {R : ℝ} (hz : z.bounded_support_step R) {q : ℕ} {a : ℝ} (h : a ≤ q - R) (n : ℕ) :
    𝔟.integrand_def g (q + n) z a = 𝔟.integrand_def g q z a + n * 𝔟.rank_in_subset :=
  𝔟.basis_top_linear_increment hg (fun i hi => hz.low _ (by have : (q : ℝ) ≤ i := (by exact_mod_cast hi); linarith)) n

theorem bezout_succ_shift {z : M.F} {R : ℝ} (hz : z.bounded_support_step R) (q : ℕ) {a : ℝ} (h : R < a) :
    𝔟.integrand_def g (q + 1) z a = 𝔟.integrand_def g q z (a - 1) := by
  rw [integrand_def, 𝔟.basis_bot_shift hg (X := fun i : ℕ => z.step (a - i)) (by simpa using hz.high a h)]
  simp [integrand_def, sub_add_eq_sub_sub_swap]

theorem bezout_zero_at_2R {R : ℕ} {a : ℝ} (h : a ∈ Set.Ioc (R - 1 : ℝ) R) : 𝔟.integrand_def g (2 * R) 0 a = R * 𝔟.rank_in_subset := by
  have top : ∀ i ≥ R, (0 : M.F).step (a - i) = ⊤ := fun i hi => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, ite_eq_left (by linarith [h.2, show (R : ℝ) ≤ i by exact_mod_cast hi])]
  have bot : ∀ i < R, (0 : M.F).step (a - i) = ⊥ := fun i hi => by
    rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset, ite_eq_right (not_le.2 (by linarith [h.1, show (i : ℝ) + 1 ≤ R by exact_mod_cast hi]))]
  rw [integrand_def, two_mul, 𝔟.basis_bot_linear_shift hg R (X := fun i : ℕ => (0 : M.F).step (a - i)) bot]
  simpa [𝔟.basis_zero_index] using 𝔟.basis_top_linear_increment hg (q := 0)
    (X := fun i : ℕ => (0 : M.F).step (a - ↑(i + R))) (fun i _ => top _ (by omega)) R

theorem bezout_succ_integral_formula {z : M.F} {R : ℕ} (hz : z.bounded_support_step R) {q : ℕ} (hq : 2 * R ≤ q) : 𝔟.winding_number_def g z (q + 1) =
    𝔟.winding_number_def g z q + ∫ a in (R - 1 : ℝ)..R, (𝔟.integrand_def g (2 * R) z a - R * 𝔟.rank_in_subset) := by
  have h0 : (0 : M.F).bounded_support_step R := step_function_structure_entropy_decomposition_determinant.zero_orthogonal_pair_lattice_steps.mono (Nat.cast_nonneg R)
  have hq' : (R : ℝ) ≤ q - R := by linarith [show (2 * R : ℝ) ≤ q by exact_mod_cast hq]
  rw [integral_difference_formula, integral_difference_formula]
  refine (integral_shift_decomposition_matrix_step_filtration_foundations_3 (𝔟.integrable_bezout_difference g q z 0) R (fun a ha => ?_) (fun a ha => ?_)).trans
    (congrArg _ (intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)))
  · rw [𝔟.bezout_add_n_shift hg hz (ha.trans hq') 1, 𝔟.bezout_add_n_shift hg h0 (ha.trans hq') 1]
    ring
  · rw [𝔟.bezout_succ_shift hg hz q ha, 𝔟.bezout_succ_shift hg h0 q ha]
  rw [Set.uIoc_of_le (by linarith)] at ha
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hq
  have le : a ≤ ((2 * R : ℕ) : ℝ) - R := by push_cast; linarith [ha.2]
  rw [𝔟.bezout_add_n_shift hg hz le, 𝔟.bezout_add_n_shift hg h0 le, 𝔟.bezout_zero_at_2R hg ha]
  ring

theorem bezout_lipschitz_bound (z z' : M.F) (q : ℕ) :
    |𝔟.winding_number_def g z q / q - 𝔟.winding_number_def g z' q / q| ≤ √𝔟.rank_in_subset * dist z z' := by
  rcases q.eq_zero_or_pos with rfl | hq
  · simp
    positivity
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hn : norm_from_origin (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q)) = √q * √𝔟.rank_in_subset := by
    rw [← Real.sqrt_mul hq'.le, ← 𝔟.degree_of_group_action (g := g) hg q, ← Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.truncation_submodule g q))),
      step_function_structure_entropy_decomposition_determinant.step_second_moment_eq_val]
    rfl
  rw [← sub_div, abs_div, abs_of_pos hq', div_le_iff₀ hq', winding_number_def, winding_number_def, sub_sub_sub_cancel_right,
    inner_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z q), inner_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z' q)]
  refine (cross_inner_product_approx _ _ _).trans (le_of_eq ?_)
  rw [hn, step_distance_scaling]
  linear_combination (√𝔟.rank_in_subset * dist z z') * Real.mul_self_sqrt hq'.le

theorem winding_number_limit {z : M.F} {R : ℕ} (hz : z.bounded_support_step R) : Tendsto (fun q : ℕ => 𝔟.winding_number_def g z q / q)
    atTop (𝓝 (∫ a in (R - 1 : ℝ)..R, (𝔟.integrand_def g (2 * R) z a - R * 𝔟.rank_in_subset))) :=
  arithmetic_sequence_limit_matrix_step_filtration_foundations_3 fun _ hq => 𝔟.bezout_succ_integral_formula hg hz hq

theorem bezout_tendsto_limit (z : M.F) : Tendsto (fun q : ℕ => 𝔟.winding_number_def g z q / q) atTop (𝓝 (𝔟.lipschitz_extension g z)) := by
  refine tendsto_nhds_limUnder (approximate_cauchy_convergence_matrix_step_filtration_foundations_3 fun ε hε => ?_)
  obtain ⟨n, hn⟩ := (((step_function_structure_entropy_decomposition_determinant.scale_tendsto_identity z).comp tendsto_natCast_atTop_atTop).eventually
    (Metric.ball_mem_nhds z (by positivity : 0 < ε / (√𝔟.rank_in_subset + 1)))).exists
  refine ⟨_, _, 𝔟.winding_number_limit hg (R := n) (by simpa using step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps z n), fun q => ?_⟩
  refine (𝔟.bezout_lipschitz_bound hg z _ q).trans
    ((mul_le_mul_of_nonneg_left (Metric.mem_ball'.1 hn).le (Real.sqrt_nonneg _)).trans ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  linarith

theorem integral_representation_of_functional {z : M.F} {R : ℕ} (hz : z.bounded_support_step R) :
    𝔟.lipschitz_extension g z = ∫ a in (R - 1 : ℝ)..R, (𝔟.integrand_def g (2 * R) z a - R * 𝔟.rank_in_subset) :=
  tendsto_nhds_unique (𝔟.bezout_tendsto_limit hg z) (𝔟.winding_number_limit hg hz)

theorem bezout_limit_lipschitz (z z' : M.F) : |𝔟.lipschitz_extension g z - 𝔟.lipschitz_extension g z'| ≤ √𝔟.rank_in_subset * dist z z' :=
  le_of_tendsto ((𝔟.bezout_tendsto_limit hg z).sub (𝔟.bezout_tendsto_limit hg z')).abs
    (.of_forall fun q => 𝔟.bezout_lipschitz_bound hg z z' q)

end integral_element_structure
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
