module

public import Proofs.shifted_lattice_integrability

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace entropy_decomposition_determinant.step_function_convergence
open valued_lattice step_function_structure_entropy_decomposition_determinant
variable {L : Type*} [valued_complete_lattice L]

theorem symmetric_distance_nonnegative (x y : step_function_structure_entropy_decomposition_determinant L) : 0 ≤ symmetric_distance_orthogonal_pair_lattice_steps x y := Real.sqrt_nonneg _

theorem distance_zero_under_step_bound {x y : step_function_structure_entropy_decomposition_determinant L} {r : ℝ} (h : ∀ a, x.step a ≤ y.step (a - r)) : cross_rel x y r = 0 := by
  simp only [cross_rel, fun a => rel_eq_zero_of_le_modular_lattice_metric (h a), integral_zero]

theorem distance_self_zero_step_function_convergence (x : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x x = 0 := by
  have zero : ∫ r in Ioi (0:ℝ), cross_rel x x r = 0 := setIntegral_eq_zero_of_forall_eq_zero fun r hr =>
    distance_zero_under_step_bound fun a => x.anti (sub_le_self a (le_of_lt hr))
  simpa [zero] using squared_distance_as_two_integrals x x

theorem distance_triangle_inequality_step_function_convergence (x y z : step_function_structure_entropy_decomposition_determinant L) (r r' : ℝ) : cross_rel x z (r + r') ≤ cross_rel x y r + cross_rel y z r' := by
  have shift : cross_rel y z r' = ∫ a, rel (y.step (a - r)) (z.step (a - r - r')) :=
    (integral_sub_right_eq_self (fun a => rel (y.step a) (z.step (a - r'))) r).symm
  have int : Integrable fun a => rel (y.step (a - r)) (z.step (a - r - r')) :=
    (rel_of_step_functions_integrable y z r').comp_sub_right r
  rw [shift, cross_rel, cross_rel, ← integral_add (rel_of_step_functions_integrable x y r) int]
  refine integral_mono (rel_of_step_functions_integrable x z _) ((rel_of_step_functions_integrable x y r).add int) fun a => ?_
  simp only [sub_add_eq_sub_sub]
  exact rel_triangle_inequality_modular_lattice_metric_3 _ _ _

theorem distance_integral_convexity (x y z : step_function_structure_entropy_decomposition_determinant L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    ∫ r in Ioi (0:ℝ), cross_rel x z r ≤ s⁻¹ * (∫ r in Ioi (0:ℝ), cross_rel x y r) + t⁻¹ * ∫ r in Ioi (0:ℝ), cross_rel y z r := by
  have int : ∀ (x y : step_function_structure_entropy_decomposition_determinant L) {s : ℝ}, 0 < s → IntegrableOn (fun r => cross_rel x y (s * r)) (Ioi 0) := fun x y s hs =>
    (integrableOn_Ioi_comp_mul_left_iff (cross_rel x y) 0 hs).2 (by simpa using integrable_on_positive_reals_of_pair_function x y)
  have scale : ∀ (x y : step_function_structure_entropy_decomposition_determinant L) {s : ℝ}, 0 < s →
      s⁻¹ * ∫ r in Ioi (0:ℝ), cross_rel x y r = ∫ r in Ioi (0:ℝ), cross_rel x y (s * r) := fun x y s hs => by
    rw [integral_comp_mul_left_Ioi (cross_rel x y) 0 hs, mul_zero, smul_eq_mul]
  rw [scale x y hs, scale y z ht, ← integral_add (int x y hs) (int y z ht)]
  refine integral_mono (integrable_on_positive_reals_of_pair_function x z) ((int x y hs).add (int y z ht)) fun r => ?_
  have := distance_triangle_inequality_step_function_convergence x y z (s * r) (t * r)
  rwa [← add_mul, h, one_mul] at this

theorem convexity_of_squared_distance_step_function_convergence (x y z : step_function_structure_entropy_decomposition_determinant L) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s + t = 1) :
    symmetric_distance_orthogonal_pair_lattice_steps x z ^ 2 ≤ s⁻¹ * symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 + t⁻¹ * symmetric_distance_orthogonal_pair_lattice_steps y z ^ 2 := by
  have h₁ := distance_integral_convexity x y z hs ht h
  have h₂ := distance_integral_convexity z y x ht hs (by linarith)
  simp only [squared_distance_as_two_integrals]
  linarith

theorem triangle_inequality_step_function_convergence (x y z : step_function_structure_entropy_decomposition_determinant L) : symmetric_distance_orthogonal_pair_lattice_steps x z ≤ symmetric_distance_orthogonal_pair_lattice_steps x y + symmetric_distance_orthogonal_pair_lattice_steps y z := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = symmetric_distance_orthogonal_pair_lattice_steps x y + ε / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = symmetric_distance_orthogonal_pair_lattice_steps y z + ε / 2 := ⟨_, rfl⟩
  have a₀ : 0 < a := by linarith [symmetric_distance_nonnegative x y]
  have b₀ : 0 < b := by linarith [symmetric_distance_nonnegative y z]
  have le : symmetric_distance_orthogonal_pair_lattice_steps x z ^ 2 ≤ (a + b) ^ 2 :=
    calc symmetric_distance_orthogonal_pair_lattice_steps x z ^ 2 ≤ (a / (a + b))⁻¹ * symmetric_distance_orthogonal_pair_lattice_steps x y ^ 2 + (b / (a + b))⁻¹ * symmetric_distance_orthogonal_pair_lattice_steps y z ^ 2 :=
          convexity_of_squared_distance_step_function_convergence x y z (by positivity) (by positivity) (by field_simp)
      _ ≤ (a / (a + b))⁻¹ * a ^ 2 + (b / (a + b))⁻¹ * b ^ 2 := by
          gcongr <;> first | exact symmetric_distance_nonnegative _ _ | linarith
      _ = (a + b) ^ 2 := by field_simp
  linarith [abs_le_of_sq_le_sq' le (by positivity)]

theorem measurable_distance_step (x y : step_function_structure_entropy_decomposition_determinant L) : Measurable fun a => join_meet_val_diff (x.step a) (y.step a) := by
  simpa only [symmetric_rel_decomposition, sub_zero] using (measurable_shifted_rel x y 0).fun_add (measurable_shifted_rel y x 0)

theorem lintegral_distance_eq_pushforward (x y : step_function_structure_entropy_decomposition_determinant L) :
    ∫⁻ a, ENNReal.ofReal (join_meet_val_diff (x.step a) (y.step a)) = ∫⁻ p, ENNReal.ofReal |p.1 - p.2| ∂joint_step_measure x y := by
  have h₁ := lintegral_shifted_rel_equals_product_measure x y 0
  have h₂ := lintegral_shifted_rel_equals_product_measure y x 0
  have m₁ := measurable_shifted_rel x y 0
  rw [pair_measure_swap x y, lintegral_map (by fun_prop) measurable_swap] at h₂
  simp only [sub_zero, Prod.fst_swap, Prod.snd_swap] at h₁ h₂ m₁
  simp only [symmetric_rel_decomposition, fun a b => ENNReal.ofReal_add (rel_nonneg_modular_lattice_metric_2 (L := L) a b) (rel_nonneg_modular_lattice_metric_2 b a)]
  rw [lintegral_add_left m₁.ennreal_ofReal, h₁, h₂, ← lintegral_add_left (by fun_prop)]
  refine lintegral_congr fun p => ?_
  rcases le_total p.1 p.2 with h | h
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), zero_add, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.2 h), add_zero, abs_of_nonneg (sub_nonneg.2 h)]

theorem integrable_distance_step (x y : step_function_structure_entropy_decomposition_determinant L) : Integrable fun a => join_meet_val_diff (x.step a) (y.step a) := by
  have int : Integrable fun a => rel (x.step a) (y.step (a - 0)) + rel (y.step a) (x.step (a - 0)) :=
    (rel_of_step_functions_integrable x y 0).add (rel_of_step_functions_integrable y x 0)
  simpa only [symmetric_rel_decomposition, sub_zero] using int

theorem integral_distance_eq_pushforward (x y : step_function_structure_entropy_decomposition_determinant L) : ∫ a, join_meet_val_diff (x.step a) (y.step a) = ∫ p, |p.1 - p.2| ∂joint_step_measure x y := by
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => symmetric_rel_nonneg _ _) (integrable_distance_step x y).1,
    integral_eq_lintegral_of_nonneg_ae (.of_forall fun a => abs_nonneg _) (by fun_prop), lintegral_distance_eq_pushforward]

theorem jensen_inequality_L2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : MemLp f 2 μ) : (∫ ω, f ω ∂μ) ^ 2 ≤ μ.real univ * ∫ ω, f ω ^ 2 ∂μ := by
  have int := hf.integrable one_le_two
  have product_upper_set : ∀ t : ℝ, 0 ≤ μ.real univ * (t * t) + (-2 * ∫ ω, f ω ∂μ) * t + ∫ ω, f ω ^ 2 ∂μ := fun t => by
    have expand : ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ =
        μ.real univ * (t * t) + (-2 * t) * (∫ ω, f ω ∂μ) + ∫ ω, f ω ^ 2 ∂μ := by
      have lin : Integrable (fun ω => t * t + (-2 * t) * f ω) μ := (integrable_const _).add (int.const_mul _)
      rw [integral_add lin hf.integrable_sq,
        integral_add (integrable_const _) (int.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have nonneg : 0 ≤ ∫ ω, (t * t + (-2 * t) * f ω + f ω ^ 2) ∂μ :=
      integral_nonneg fun ω => by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t - f ω)]
    linarith
  have := discrim_le_zero product_upper_set
  rw [discrim] at this
  linarith

theorem integral_distance_bound (x y : step_function_structure_entropy_decomposition_determinant L) : ∫ a, join_meet_val_diff (x.step a) (y.step a) ≤ √(top_val L) * symmetric_distance_orthogonal_pair_lattice_steps x y := by
  have cs := jensen_inequality_L2 (show MemLp (fun p : ℝ × ℝ => |p.1 - p.2|) 2 (joint_step_measure x y) from (difference_memLp_two x y).abs)
  simp only [sq_abs, ← squared_distance_integral_identity, coupling_real_univ_eq_total] at cs
  rw [integral_distance_eq_pushforward]
  refine (abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) (symmetric_distance_nonnegative x y))).2
  rwa [mul_pow, Real.sq_sqrt valued_complete_lattice.partial_sum_nonneg_truncated_pattern_sum_bounds_2]

theorem eq_of_dist_zero {x y : step_function_structure_entropy_decomposition_determinant L} (h : symmetric_distance_orthogonal_pair_lattice_steps x y = 0) : x = y := by
  have zero : ∫ a, join_meet_val_diff (x.step a) (y.step a) = 0 :=
    le_antisymm (by simpa [h] using integral_distance_bound x y) (integral_nonneg fun a => symmetric_rel_nonneg _ _)
  rw [integral_eq_zero_iff_of_nonneg (fun a => symmetric_rel_nonneg _ _) (integrable_distance_step x y)] at zero
  exact eq_of_step_eq_on_dense (Measure.dense_of_ae zero) fun a ha => eq_of_rel_sum_zero ha

end entropy_decomposition_determinant.step_function_convergence
