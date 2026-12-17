module
public import Proofs.winding_number_monotonicity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

abbrev shifted_step (z : M.F) (θ : ℝ) : M.F := (z.translate_step θ).quantize_step 1 0 one_pos

theorem shifted_step_eval (z : M.F) (θ a : ℝ) : (shifted_step z θ).step a = z.step (⌈a⌉ - θ) := by
  simp [shifted_step]

theorem shift_preserves_matrix_step_filtration_foundations (z : M.F) (θ : ℝ) (n : ℕ) : is_step_function_matrix_step_filtration_foundations ((shifted_step z θ).is_rat_trunc n) n := by
  refine ⟨fun a => ?_, ?_, ?_⟩ <;> simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, shifted_step_eval, Int.ceil_intCast, NNReal.coe_natCast]
  · have e : ∀ k : ℤ, (a ≤ k) = (((⌈a⌉ : ℤ) : ℝ) ≤ k) := fun k => by rw [Int.cast_le, Int.ceil_le]
    simp only [← Int.cast_natCast (R := ℝ) n, ← Int.cast_neg, e]
  · simp
  · split_ifs <;> first | rfl | linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]

theorem shift_monotone_step {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.is_rat_trunc A).step a ≤ (z'.is_rat_trunc A).step a := by
  simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite]
  split_ifs <;> simp [h a]

theorem shift_norm_bound (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    norm_from_origin ((shifted_step z θ).is_rat_trunc n) ≤ √M.top_val + (norm_from_origin z + √M.top_val) := by
  have h₁ : dist ((shifted_step z θ).is_rat_trunc n) 0 ≤ dist (shifted_step z θ) 0 := by
    have := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz (L := M.Sub Unit) n).dist_le_mul (shifted_step z θ) 0
    rwa [(step_function_structure_entropy_decomposition_determinant.zero_orthogonal_pair_lattice_steps.mono (n : ℝ≥0).coe_nonneg).norm_bound_idempotent, NNReal.coe_one, one_mul] at this
  have h₂ : dist (shifted_step z θ) (z.translate_step θ) ≤ 1 * √M.top_val := (dist_comm _ _).trans_le (step_function_structure_entropy_decomposition_determinant.approx_point_within_delta one_pos _)
  have h₃ : dist (z.translate_step θ) z ≤ θ * √M.top_val :=
    step_function_structure_entropy_decomposition_determinant.mutual_approx_bound hθ.1.le le_rfl fun a => z.anti (by linarith [hθ.1])
  show dist _ 0 ≤ √M.top_val + (dist z 0 + √M.top_val)
  linarith [mul_le_of_le_one_left (Real.sqrt_nonneg M.top_val) hθ.2, dist_triangle (shifted_step z θ) (z.translate_step θ) 0,
    dist_triangle (z.translate_step θ) z 0]

namespace integral_element_structure
variable (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem b_eq_b_under {z : M.F} {R : ℕ} (hz : is_step_function_matrix_step_filtration_foundations z R) : 𝔟.lipschitz_extension g z = 𝔟.local_energy_density g z R := by
  rw [𝔟.integral_representation_of_functional hg (bounded_implies_integral_scaling_and_lax_approximation hz), local_energy_density, intervalIntegral.integral_congr_ae
    (g := fun _ => finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.truncation_submodule g (2 * R) ⊓ reverse_window_sequence z R) - R * 𝔟.rank_in_subset) (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have key : ∀ i : Fin (2 * R), z.step (a - (i : ℕ)) = z.step (R - (i : ℕ)) := fun i => by
    have c : ⌈a - ((i : ℕ) : ℝ)⌉ = (R : ℤ) - (i : ℕ) := by
      rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith [ha.1, ha.2]
    rw [hz.1, c]; push_cast; rfl
  simp only [integrand_def, bounded_function_def, reverse_window_sequence, key]

theorem measure_monotone_in_step {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.lipschitz_extension g z ≤ 𝔟.lipschitz_extension g z' :=
  le_of_tendsto_of_tendsto' (𝔟.bezout_tendsto_limit hg z) (𝔟.bezout_tendsto_limit hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.monotone_in_step_filtration_winding_number_lattice_3 h q) q.cast_nonneg

theorem b_zero : 𝔟.lipschitz_extension g 0 = 0 :=
  tendsto_nhds_unique (𝔟.bezout_tendsto_limit hg 0) (by simp [integral_element_structure.winding_number_zero])

theorem tendsto_truncation_limit (z : M.F) : Tendsto (fun n : ℕ => 𝔟.lipschitz_extension g (z.is_rat_trunc n)) atTop (𝓝 (𝔟.lipschitz_extension g z)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (by simpa only [mul_zero] using (step_function_structure_entropy_decomposition_determinant.shift_approximates_x z).const_mul √𝔟.rank_in_subset))
  rw [Real.dist_eq, dist_comm z]
  exact 𝔟.bezout_limit_lipschitz hg _ _

theorem approximation_integral_decomposition (z : M.F) (n : ℕ) :
    𝔟.lipschitz_extension g (z.is_rat_trunc n) = ∫ θ in (0 : ℝ)..1, 𝔟.lipschitz_extension g ((shifted_step z θ).is_rat_trunc n) := by
  have hw : (z.is_rat_trunc n).bounded_support_step ((n : ℕ) : ℝ) := NNReal.coe_natCast n ▸ step_function_structure_entropy_decomposition_determinant.shift_preserves_orthogonal_pair_lattice_steps z n
  have color_branch_selection : (∫ θ in (0 : ℝ)..1, (𝔟.integrand_def g (2 * n) (z.is_rat_trunc n) (n - θ) - n * 𝔟.rank_in_subset)) =
      ∫ a in (n - 1 : ℝ)..n, (𝔟.integrand_def g (2 * n) (z.is_rat_trunc n) a - n * 𝔟.rank_in_subset) := by
    simpa only [sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
        (fun a => 𝔟.integrand_def g (2 * n) (z.is_rat_trunc n) a - n * 𝔟.rank_in_subset) (n : ℝ)
  rw [𝔟.integral_representation_of_functional hg hw, ← color_branch_selection]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h₁ hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  obtain ⟨hθ₀, hθ₁⟩ := hθ
  have h_theta_2 : θ < 1 := lt_of_le_of_ne hθ₁ h₁
  have key : ∀ i : Fin (2 * n),
      (z.is_rat_trunc n).step (n - θ - (i : ℕ)) = ((shifted_step z θ).is_rat_trunc n).step (n - (i : ℕ)) := fun i => by
      have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
      have hi₀ : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have c : ⌈(n : ℝ) - ((i : ℕ) : ℝ)⌉ = (n : ℤ) - (i : ℕ) := by
        rw [Int.ceil_eq_iff]; push_cast; constructor <;> linarith
      simp only [step_function_structure_entropy_decomposition_determinant.restrict_step_eq_ite, shifted_step_eval, NNReal.coe_natCast, c]
      split_ifs <;> first | (exfalso; linarith) | (push_cast; congr 1; ring)
  rw [𝔟.b_eq_b_under hg (shift_preserves_matrix_step_filtration_foundations z θ n), local_energy_density]
  simp only [integrand_def, bounded_function_def, reverse_window_sequence, key]

theorem integral_path_average_formula (z : M.F) : 𝔟.lipschitz_extension g z = ∫ θ in (0 : ℝ)..1, 𝔟.lipschitz_extension g (shifted_step z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_truncation_limit hg z)
    ((tendsto_congr fun n => (𝔟.approximation_integral_decomposition hg z n).symm).1 ?_)
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.rank_in_subset * (√M.top_val + (norm_from_origin z + √M.top_val))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_truncation_limit hg _)
  · refine (Monotone.measurable fun θ θ' h =>
      𝔟.measure_monotone_in_step hg (shift_monotone_step (fun a => ?_) n)).aestronglyMeasurable
    rw [shifted_step_eval, shifted_step_eval]
    exact z.anti (by linarith)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.bezout_limit_lipschitz hg ((shifted_step z θ).is_rat_trunc n) 0
    rw [𝔟.b_zero hg, sub_zero, ← Real.norm_eq_abs] at this
    exact this.trans (mul_le_mul_of_nonneg_left (shift_norm_bound z hθ n) (Real.sqrt_nonneg _))

theorem integral_step_function_identity {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.lipschitz_extension g z = inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule (𝔟.support_pair (matrix_to_pair g))) z := by
  have hz : z.bounded_support_step ((1 : ℕ) : ℝ) :=
    ⟨fun a ha => h₀ a (by push_cast at ha; linarith), fun a ha => h₁ a (by exact_mod_cast ha)⟩
  have supp : Function.support (fun a => val (𝔟.support_pair (matrix_to_pair g) ⊓ z.step a) -
      if a ≤ 0 then val (𝔟.support_pair (matrix_to_pair g)) else 0) ⊆ Set.Ioc 0 1 := Function.support_subset_iff'.2 fun a hn => by
    rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hn
    rcases hn with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a h, inf_bot_eq, valued_complete_lattice.val_bot, ite_eq_right (by linarith), sub_zero]
  rw [𝔟.integral_representation_of_functional hg hz, step_function_structure_entropy_decomposition_determinant.inner_product_step_of_set, ← intervalIntegral.integral_eq_integral_of_support_subset supp]
  simp only [Nat.cast_one, sub_self, one_mul]
  refine intervalIntegral.integral_congr_ae (.of_forall fun a ha => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ha
  show 𝔟.bounded_function_def g (1 + 1) _ - _ = _
  rw [𝔟.basis_top_increment hg (q := 1) (by simp only [Nat.cast_one]; exact h₀ _ (by linarith [ha.2])),
    𝔟.basis_one_step hg, ite_eq_right (by linarith [ha.1]), finite_strict_complete_distance.val_unfold]
  simp

end integral_element_structure

theorem step_function_structure_matrix_step_filtration_foundations.integral_difference_formula (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) ∧
    inner_product_form (truncate_sequence_matrix_step_filtration_foundations z q) (c.truncation_submodule g hg q) - inner_product_form (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) (c.truncation_submodule g hg q) =
      ∫ a, ((c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) := by
  have hm : (truncate_sequence_matrix_step_filtration_foundations z q).step_mean - (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step_mean = z.step_mean * q := by
    have := integral_element_structure.constant_sub_formula hg ⊤ z q
    rwa [integral_element_structure.winding_number_def, integral_element_structure.const_theta_identity _ hg, pi_map_top, inner_symm_normed_cone_structure _ (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤), inner_symm_normed_cone_structure _ (step_function_structure_entropy_decomposition_determinant.of_submodule ⊤), step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm,
      step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm] at this
  have e : ∀ a, (c.step a).winding_number_def g z q - (if a ≤ 0 then z.step_mean * q else 0) =
      (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((c.truncation_submodule g hg q).step a)) (truncate_sequence_matrix_step_filtration_foundations z q) - if a ≤ 0 then (truncate_sequence_matrix_step_filtration_foundations z q).step_mean else 0) -
      (inner_product_form (step_function_structure_entropy_decomposition_determinant.of_submodule ((c.truncation_submodule g hg q).step a)) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q) - if a ≤ 0 then (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q).step_mean else 0) :=
    fun a => by
      rw [integral_element_structure.winding_number_def, step_function_structure_matrix_step_filtration_foundations.truncation_submodule, step_function_props.step_eval_eq, inner_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z q), inner_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q)]
      split_ifs <;> linarith
  have i₁ := step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable (c.truncation_submodule g hg q) (truncate_sequence_matrix_step_filtration_foundations z q)
  have i₂ := step_function_structure_entropy_decomposition_determinant.inner_product_step_integrable (c.truncation_submodule g hg q) (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q)
  simp only [e]
  refine ⟨i₁.sub i₂, ?_⟩
  rw [integral_sub i₁ i₂, ← step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps, ← step_function_structure_entropy_decomposition_determinant.pairing_integral_formula_orthogonal_pair_lattice_steps, inner_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations z q),
    inner_symm_normed_cone_structure (truncate_sequence_matrix_step_filtration_foundations (0 : M.F) q)]

theorem step_function_structure_matrix_step_filtration_foundations.tendsto_scaled_integral_convergence (c : step_function_structure_matrix_step_filtration_foundations M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).winding_number_def g z q - if a ≤ 0 then z.step_mean * q else 0) / q) atTop
      (𝓝 (c.lipschitz_extension g z)) := by
  obtain ⟨⟨lo, hlo⟩, hi, hhi⟩ := And.intro c.low c.high
  obtain ⟨R, hR, top, bot⟩ : ∃ R : ℝ, 0 < R ∧ (∀ a ≤ -R, c.step a = integral_element_structure.const ⊤) ∧
      ∀ a ≥ R, c.step a = integral_element_structure.const ⊥ := ⟨|lo| + |hi| + 1, by positivity,
    fun a ha => le_antisymm (integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_top_eval]; exact le_top)
      (by rw [← hlo]; exact c.anti (by linarith [neg_abs_le lo, abs_nonneg hi])),
    fun a ha => le_antisymm (by rw [← hhi]; exact c.anti (by linarith [le_abs_self hi, abs_nonneg lo]))
      (integral_element_structure.le_iff_forall_b_le.2 fun e => by rw [integral_element_structure.const_bot_eval_is_bot]; exact bot_le)⟩
  have out : ∀ (q : ℕ) a, a ∉ Set.Icc (-R) R →
      (c.step a).winding_number_def g z q - (if a ≤ 0 then z.step_mean * q else 0) = 0 := fun q a ha => by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ha
    rcases ha with ha | ha
    · rw [top a ha.le, integral_element_structure.constant_sub_formula hg, step_function_structure_entropy_decomposition_determinant.eval_top_equals_norm, ite_eq_left (by linarith), sub_self]
    · rw [bot a ha.le, integral_element_structure.constant_sub_formula hg, step_function_structure_entropy_decomposition_determinant.step_bot_eq_zero, zero_cone_shift_subtraction_properties, zero_mul, ite_eq_right (by linarith),
        sub_self]
  have counting_indicator_finite : ∀ (q : ℕ) a, |(c.step a).winding_number_def g z q / q| ≤ √M.top_val * norm_from_origin z := fun q a => by
    have := (c.step a).bezout_lipschitz_bound hg z 0 q
    rw [integral_element_structure.winding_number_zero, zero_div, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).b_bound_le_m_bound) dist_nonneg)
  have lim : c.lipschitz_extension g z = ∫ a, ((c.step a).lipschitz_extension g z - if a ≤ 0 then z.step_mean else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    rcases lt_or_gt_of_ne ha with h | h <;> simp [h, h.le, h.not_ge]
  rw [lim]
  refine tendsto_integral_of_dominated_convergence
    ((Set.Icc (-R) R).indicator fun _ => √M.top_val * norm_from_origin z + |z.step_mean|)
    (fun q => ((c.integral_difference_formula hg z q).1.div_const _).aestronglyMeasurable)
    ((integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc)
    (fun q => .of_forall fun a => ?_) (.of_forall fun a => ?_)
  · by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha, Real.norm_eq_abs, sub_div]
      refine (abs_sub _ _).trans (add_le_add (counting_indicator_finite q a) ?_)
      split_ifs <;> rcases eq_or_ne (q : ℝ) 0 with h | h <;> simp [h]
    · rw [Set.indicator_of_notMem ha, out q a ha, zero_div, norm_zero]
  · refine (((c.step a).bezout_tendsto_limit hg z).sub_const (if a ≤ 0 then z.step_mean else 0)).congr'
      ((eventually_ne_atTop 0).mono fun q hq => ?_)
    dsimp only
    split_ifs <;> simp [sub_div, hq]

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
