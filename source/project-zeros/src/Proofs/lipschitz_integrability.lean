module

public import Proofs.call_option_integrability

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal
noncomputable section
namespace entropy_decomposition_determinant

structure measurable_bounded_entropy_decomposition_determinant (F : ℝ → ℝ) : Prop where
  measurable_coe_x : Measurable F
  bdd : ∃ B, ∀ x, |F x| ≤ B

structure lipschitz_deriv_bdd (f f' : ℝ → ℝ) (L : ℝ) : Prop where
  shift_deriv : ∀ x, HasDerivAt f (f' x) x
  bdd : measurable_bounded_entropy_decomposition_determinant f
  measurable_bounded_deriv : measurable_bounded_entropy_decomposition_determinant f'
  minimizer_stability : ∀ x y, |f' x - f' y| ≤ L * |x - y|

section Test
variable {f f' F : ℝ → ℝ} {L : ℝ}

theorem measurable_bounded_entropy_decomposition_determinant.scaling (h : measurable_bounded_entropy_decomposition_determinant F) (a u : ℝ) : measurable_bounded_entropy_decomposition_determinant fun x => a * F (u * x) := by
  obtain ⟨B, hB⟩ := h.bdd
  refine ⟨measurable_const.mul (h.measurable_coe_x.comp (measurable_id'.const_mul u)), |a| * B, fun x => ?_⟩
  rw [abs_mul]
  gcongr
  exact hB _

theorem measurable_bounded_entropy_decomposition_determinant.mul_integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} (h : measurable_bounded_entropy_decomposition_determinant F)
    {X V : Ω → ℝ} (hX : Integrable X ν) (hV : Measurable V) :
    Integrable (fun ω => X ω * F (V ω)) ν := by
  obtain ⟨B, hB⟩ := h.bdd
  exact hX.mul_bdd (h.measurable_coe_x.comp hV).aestronglyMeasurable
    (.of_forall fun ω => by simpa using hB (V ω))

theorem measurable_bounded_entropy_decomposition_determinant.smooth_function_integrable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
    (h : measurable_bounded_entropy_decomposition_determinant F) {V : Ω → ℝ} (hV : Measurable V) : Integrable (fun ω => F (V ω)) ν := by
  simpa using h.mul_integrable (integrable_const (1 : ℝ)) hV

theorem lipschitz_deriv_bdd.s_nonneg (h : lipschitz_deriv_bdd f f' L) : 0 ≤ L := by
  simpa using (abs_nonneg _).trans (h.minimizer_stability 1 0)

theorem lipschitz_deriv_bdd.scaling (h : lipschitz_deriv_bdd f f' L) (u : ℝ) :
    lipschitz_deriv_bdd (fun x => f (u * x)) (fun x => u * f' (u * x)) (u ^ 2 * L) := by
  refine ⟨fun x => ?_, by simpa using h.bdd.scaling 1 u, h.measurable_bounded_deriv.scaling u u, fun x y => ?_⟩
  · simpa [Function.comp_def, mul_comm] using
      (h.shift_deriv (u * x)).comp x ((hasDerivAt_id' x).const_mul u)
  · rw [← mul_sub, abs_mul]
    calc _ ≤ |u| * (L * |u * x - u * y|) := by gcongr; exact h.minimizer_stability _ _
      _ = _ := by rw [← mul_sub, abs_mul, ← sq_abs u]; ring

theorem sin_smooth_approx : lipschitz_deriv_bdd Real.sin Real.cos 1 :=
  ⟨Real.hasDerivAt_sin, ⟨Real.continuous_sin.measurable, 1, Real.abs_sin_le_one⟩,
    ⟨Real.continuous_cos.measurable, 1, Real.abs_cos_le_one⟩,
    fun x y => by rw [one_mul]; exact Real.abs_cos_sub_cos_le x y⟩

theorem cos_smooth_approx : lipschitz_deriv_bdd Real.cos (fun x => -Real.sin x) 1 :=
  ⟨Real.hasDerivAt_cos, ⟨Real.continuous_cos.measurable, 1, Real.abs_cos_le_one⟩,
    ⟨Real.continuous_sin.neg.measurable, 1, fun x => by rw [abs_neg]; exact Real.abs_sin_le_one x⟩,
    fun x y => by rw [one_mul, neg_sub_neg, abs_sub_comm]; exact Real.abs_sin_sub_sin_le x y⟩

theorem lipschitz_deriv_bdd.truncated_binomial_matrix (h : lipschitz_deriv_bdd f f' L) (v x : ℝ) :
    |f (v + x) - f v - x * f' v| ≤ L * x ^ 2 := by
  have hL := h.s_nonneg
  have hd : ∀ t, HasDerivAt (fun t => f (v + t) - t * f' v) (f' (v + t) - f' v) t := fun t => by
    convert ((h.shift_deriv (v + t)).comp t ((hasDerivAt_id' t).const_add v)).sub
      ((hasDerivAt_id' t).mul_const (f' v)) using 1 <;> first | rfl | simp
  have hb : ∀ t ∈ uIcc 0 x, ‖f' (v + t) - f' v‖ ≤ L * |x| := fun t ht => by
    calc _ ≤ L * |v + t - v| := h.minimizer_stability _ _
      _ ≤ L * |x| := by gcongr L * ?_; simpa using abs_sub_left_of_mem_uIcc ht
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb (convex_uIcc 0 x) left_mem_uIcc right_mem_uIcc
  simpa [sub_right_comm, sq, mul_assoc] using key
end Test

section Sum
variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {f f' : ℝ → ℝ} {L : ℝ}

theorem lipschitz_deriv_bdd.dyadic_indicator_bound (h : lipschitz_deriv_bdd f f' L) {X V : Ω → ℝ} (hX : allMomentsIntegrable ν X) (hV : Measurable V)
    {c : ℝ} (hc : 0 ≤ c) (shifted_inclusion_map : ∫ ω, X ω * f (V ω) ∂ν = 0)
    (var : ∫ ω, X ω ^ 2 * f' (V ω) ∂ν = c * ∫ ω, f' (V ω) ∂ν) :
    |∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν| ≤
      L * (∫ ω, |X ω| ^ 3 ∂ν + c * ∫ ω, |X ω| ∂ν) := by
  have poly_inequality : Measurable fun ω => V ω + X ω := hV.add hX.measurable_coe_x
  have i_two_ge_one := h.bdd.mul_integrable hX.smooth_function_integrable poly_inequality
  have alpha_plus_three_le_two_pow_i_two := h.bdd.mul_integrable hX.smooth_function_integrable hV
  have e1 : ∫ ω, X ω * f (V ω + X ω) ∂ν - c * ∫ ω, f' (V ω + X ω) ∂ν =
      ∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * f' (V ω)) ∂ν -
        c * ∫ ω, (f' (V ω + X ω) - f' (V ω)) ∂ν := by
    simp_rw [mul_sub, ← mul_assoc, ← sq]
    rw [integral_sub ?_ (h.measurable_bounded_deriv.mul_integrable (hX.pow 2).smooth_function_integrable hV), integral_sub i_two_ge_one alpha_plus_three_le_two_pow_i_two,
      integral_sub (h.measurable_bounded_deriv.smooth_function_integrable poly_inequality) (h.measurable_bounded_deriv.smooth_function_integrable hV), shifted_inclusion_map, var]
    · ring
    · exact i_two_ge_one.sub alpha_plus_three_le_two_pow_i_two
  have choice_2_aI1_n1_le_k0_2T : |∫ ω, X ω * (f (V ω + X ω) - f (V ω) - X ω * f' (V ω)) ∂ν| ≤
      L * ∫ ω, |X ω| ^ 3 ∂ν := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hX.int 3).const_mul L) (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, pow_succ', sq_abs, mul_left_comm]
    gcongr
    exact h.truncated_binomial_matrix _ _
  have choice_a_n1_bound : |∫ ω, (f' (V ω + X ω) - f' (V ω)) ∂ν| ≤ L * ∫ ω, |X ω| ∂ν := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (by simpa using (hX.int 1).const_mul L)
      (.of_forall fun ω => ?_)
    simpa using h.minimizer_stability (V ω + X ω) (V ω)
  rw [e1, abs_le] at *
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left choice_a_n1_bound.1 hc, mul_le_mul_of_nonneg_left choice_a_n1_bound.2 hc]

theorem lipschitz_deriv_bdd.sum_beta_bound (h : lipschitz_deriv_bdd f f' L) {J : Type*} [Fintype J] {X : J → Ω → ℝ}
    (hX : ∀ j, allMomentsIntegrable ν (X j)) {c : J → ℝ} (hc : ∀ j, 0 ≤ c j)
    (shifted_inclusion_map : ∀ j, ∫ ω, X j ω * f (∑ i, X i ω - X j ω) ∂ν = 0)
    (var : ∀ j, ∫ ω, X j ω ^ 2 * f' (∑ i, X i ω - X j ω) ∂ν =
      c j * ∫ ω, f' (∑ i, X i ω - X j ω) ∂ν) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, c j) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ ω, |X j ω| ^ 3 ∂ν + c j * ∫ ω, |X j ω| ∂ν) := by
  have hS : Measurable fun ω => ∑ i, X i ω := Finset.measurable_sum _ fun i _ => (hX i).measurable_coe_x
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => h.bdd.mul_integrable (hX j).smooth_function_integrable hS,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have h_pullback_ideal : Measurable fun ω => ∑ i, X i ω - X j ω := hS.sub (hX j).measurable_coe_x
  simpa only [sub_add_cancel] using h.dyadic_indicator_bound (hX j) h_pullback_ideal (hc j) (shifted_inclusion_map j) (var j)
end Sum

section Char
open Complex
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℝ≥0}

omit [IsProbabilityMeasure μ] in
private theorem char_fun_integral_cos_sin_decomposition {g : ℝ → ℝ} (hg : Integrable g μ) (s : ℝ) :
    ∫ x, g x * exp (s * x * I) ∂μ =
      (∫ x, g x * Real.cos (s * x) ∂μ : ℝ) + (∫ x, g x * Real.sin (s * x) ∂μ : ℝ) * I := by
  rw [← integral_complex_ofReal, ← integral_complex_ofReal, ← integral_mul_const,
    ← integral_add ?_ ?_]
  · congr 1 with x
    push_cast
    rw [exp_mul_I]
    ring
  · exact (sin_smooth_approx.measurable_bounded_deriv.mul_integrable hg (measurable_id'.const_mul s)).ofReal
  · exact (sin_smooth_approx.bdd.mul_integrable hg (measurable_id'.const_mul s)).ofReal.mul_const I

private theorem char_fun_derivative_under_integral_sign_change (int : Integrable id μ)
    (lipschitz_integral_eq : ∀ f f' L, lipschitz_deriv_bdd f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) (s : ℝ) :
    HasDerivAt (charFun μ) (-(c * s) * charFun μ s) s := by
  have hnorm : ∀ t x : ℝ, ‖exp (t * x * I)‖ = 1 := fun t x => by
    rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := s)
    (F := fun t x : ℝ => exp (t * x * I)) (F' := fun t x : ℝ => exp (t * x * I) * (1 * x * I))
    (bound := fun x => |x|) Filter.univ_mem (.of_forall fun t => by fun_prop)
    (.of_bound (by fun_prop) 1 (.of_forall fun x => (hnorm s x).le)) (by fun_prop)
    (.of_forall fun x t _ => by simp [hnorm]) int.abs (.of_forall fun x t _ =>
      (((hasDerivAt_id' (t : ℂ)).mul_const (x : ℂ)).mul_const I).cexp.comp_ofReal)).2
  simp only [← charFun_apply_real] at hd
  refine hd.congr_deriv ?_
  have s_in_open_unit_ball := lipschitz_integral_eq _ _ _ (sin_smooth_approx.scaling s)
  have hcos := lipschitz_integral_eq _ _ _ (cos_smooth_approx.scaling s)
  simp only [mul_neg, integral_neg, integral_const_mul] at s_in_open_unit_ball hcos
  simp_rw [one_mul, ← mul_assoc, integral_mul_const, mul_comm (exp _)]
  have h0 := char_fun_integral_cos_sin_decomposition (μ := μ) int s
  have h1 := char_fun_integral_cos_sin_decomposition (μ := μ) (integrable_const (1 : ℝ)) s
  simp only [id, ofReal_one, one_mul] at h0 h1
  rw [h0, charFun_apply_real, h1, s_in_open_unit_ball, hcos]
  push_cast
  ring_nf
  rw [I_sq]
  ring

theorem measure_is_gaussian_characterization (int : Integrable id μ)
    (lipschitz_integral_eq : ∀ f f' L, lipschitz_deriv_bdd f f' L → ∫ x, x * f x ∂μ = c * ∫ x, f' x ∂μ) :
    μ = gaussianReal 0 c := by
  refine Measure.ext_of_charFun (funext fun s => ?_)
  rw [charFun_gaussianReal]
  have hψ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => charFun μ t * exp (((c : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2))
      0 t := fun t => by
    convert (char_fun_derivative_under_integral_sign_change int lipschitz_integral_eq t).mul
      (((hasDerivAt_pow 2 (t : ℂ)).const_mul ((c : ℝ) : ℂ)).div_const 2).cexp.comp_ofReal using 1
    push_cast
    ring
  have hk := is_const_of_deriv_eq_zero (fun t => (hψ t).differentiableAt) (fun t => (hψ t).deriv)
    s 0
  simp at hk
  rw [eq_inv_of_mul_eq_one_left hk, ← exp_neg]
  congr 1
  push_cast
  ring
end Char

end entropy_decomposition_determinant
