module

public import Proofs.factorization_triple_complex
public import Proofs.eta_product_ratio
public import Proofs.modular_polynomial_invariance
public import Proofs.qexp_modular_form
public import Proofs.modular_form_level_reduction
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Function.Periodic Metric

open scoped MatrixGroups Real Nat

noncomputable section

namespace modular_forms_q_expansion

private lemma exists_differentiable_function_for_qparam_relation : ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (ball 0 1) ∧ J 0 = 1 ∧
    ∀ τ : ℍ, qParam 1 τ * e4_cubed_over_discriminant τ = J (qParam 1 τ) := by
  obtain ⟨c, hc0, -, hc⟩ := j_function_integer_coefficients
  set p := FormalMultilinearSeries.ofScalars ℂ fun n ↦ (c n : ℂ) with hp
  have hr : 1 ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    rcases eq_or_ne r 0 with rfl | hr0
    · simp
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have finrank_pos_4 : (0 : ℝ) < r := by positivity
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = -Real.log r / (2 * π) := ⟨_, rfl⟩
    have hy0 : 0 < y := hy ▸ div_pos (neg_pos.2 (Real.log_neg finrank_pos_4 hr1)) (by positivity)
    let τ : ℍ := ⟨(y : ℂ) * Complex.I, by rw [Complex.mul_I_im, Complex.ofReal_re]; exact hy0⟩
    have hq : ‖qParam 1 (τ : ℂ)‖ = r := by
      have hasFDeriv_im_of_hasDerivAt : (τ : ℂ).im = y := by
        change ((y : ℂ) * Complex.I).im = y
        rw [Complex.mul_I_im, Complex.ofReal_re]
      rw [norm_qParam, hasFDeriv_im_of_hasDerivAt, hy]
      have : -2 * π * (-Real.log r / (2 * π)) / 1 = Real.log r := by
        field_simp
      rw [this, Real.exp_log finrank_pos_4]
    refine p.le_radius_of_tendsto (l := 0) ?_
    simpa [p, norm_mul, norm_pow, hq] using (hc τ).summable.tendsto_atTop_zero.norm
  have hsum : ∀ z, p.sum z = ∑' n, (c n : ℂ) * z ^ n := fun z ↦ by
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  refine ⟨p.sum, ?_, ?_, fun τ ↦ ?_⟩
  · have hball : ball (0 : ℂ) 1 = eball 0 1 := by
      simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := 1)).symm
    rw [hball]
    exact (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)).differentiableOn.mono
      (eball_subset_eball hr)
  · change FormalMultilinearSeries.ofScalarsSum _ 0 = 1
    simp [hc0]
  · rw [hsum, (hc τ).tsum_eq]

private def root_of_unity_triple (x : ℕ × ℕ × ℕ) : ℂ :=
  Complex.exp (((2 * π * x.2.1 / x.2.2 : ℝ) : ℂ) * Complex.I)

private lemma norm_of_root_of_unity_triple_eq_one (x : ℕ × ℕ × ℕ) : ‖root_of_unity_triple x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private def max_degree_exponent (m : ℕ) (x : ℕ × ℕ × ℕ) : ℕ := max m (x.1 ^ 2)

private def mirror_construction_equivalence_correlation_flat_eval_2 (J : ℂ → ℂ) (m : ℕ) (x : ℕ × ℕ × ℕ) (t : ℂ) : ℂ :=
  t ^ (max_degree_exponent m x - m) * J (t ^ m) -
    (root_of_unity_triple x)⁻¹ * t ^ (max_degree_exponent m x - x.1 ^ 2) * J (root_of_unity_triple x * t ^ (x.1 ^ 2))

private lemma qparam_frobenius {m : ℕ} (hm : 0 < m) (τ : ℍ) :
    qParam 1 (τ : ℂ) = qParam m τ ^ m := by
  rw [qParam, qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

private lemma qparam_transformed_identity {m : ℕ} {x : ℕ × ℕ × ℕ} (hx : x ∈ divisors_antidiagonal_triple_set m) (τ : ℍ) :
    qParam 1 (triple_to_upper_half_plane x τ : ℂ) = root_of_unity_triple x * qParam m τ ^ (x.1 ^ 2) := by
  obtain ⟨block_sign_matrix, hm0, -⟩ := mem_factorization_set_iff.1 hx
  have ha : (x.1 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← block_sign_matrix, Nat.cast_eq_zero.1 h, zero_mul])
  have hd : (x.2.2 : ℂ) ≠ 0 := by
    rintro h
    exact hm0 (by rw [← block_sign_matrix, Nat.cast_eq_zero.1 h, mul_zero])
  rw [factorization_triple_to_complex hx, root_of_unity_triple, qParam, qParam, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  rw [← block_sign_matrix]
  push_cast
  field_simp
  ring

private lemma auxiliary_expr_factorization {J : ℂ → ℂ} (left_kernel_of_one_minus_eps : ∀ τ : ℍ, qParam 1 τ * e4_cubed_over_discriminant τ = J (qParam 1 τ))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ divisors_antidiagonal_triple_set m) (τ : ℍ) :
    mirror_construction_equivalence_correlation_flat_eval_2 J m x (qParam m τ) =
      qParam m τ ^ max_degree_exponent m x * (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) := by
  have hw : root_of_unity_triple x ≠ 0 := Complex.exp_ne_zero _
  have h1 : qParam m τ ^ (max_degree_exponent m x - m) * qParam m τ ^ m = qParam m τ ^ max_degree_exponent m x :=
    pow_sub_mul_pow _ (le_max_left _ _)
  have h2 : qParam m τ ^ (max_degree_exponent m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2) =
      qParam m τ ^ max_degree_exponent m x :=
    pow_sub_mul_pow _ (le_max_right _ _)
  rw [mirror_construction_equivalence_correlation_flat_eval_2, ← qparam_frobenius hm τ, ← qparam_transformed_identity hx τ, ← left_kernel_of_one_minus_eps τ,
    ← left_kernel_of_one_minus_eps (triple_to_upper_half_plane x τ), qparam_frobenius hm τ, qparam_transformed_identity hx τ]
  calc _ = (qParam m τ ^ (max_degree_exponent m x - m) * qParam m τ ^ m) * e4_cubed_over_discriminant τ -
        ((root_of_unity_triple x)⁻¹ * root_of_unity_triple x) *
          (qParam m τ ^ (max_degree_exponent m x - x.1 ^ 2) * qParam m τ ^ (x.1 ^ 2)) *
            e4_cubed_over_discriminant (triple_to_upper_half_plane x τ) := by ring
    _ = _ := by rw [h1, h2, inv_mul_cancel₀ hw]; ring

private lemma auxiliary_expr_differentiable {J : ℂ → ℂ} (left_kernel_of_one_minus_eps : DifferentiableOn ℂ J (ball 0 1))
    {m : ℕ} (hm : 0 < m) {x : ℕ × ℕ × ℕ} (hx : x ∈ divisors_antidiagonal_triple_set m) :
    DifferentiableOn ℂ (mirror_construction_equivalence_correlation_flat_eval_2 J m x) (ball 0 1) := by
  obtain ⟨block_sign_matrix, hm0, -⟩ := mem_factorization_set_iff.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← block_sign_matrix, h, zero_mul])
  have h1 : Set.MapsTo (fun t : ℂ ↦ t ^ m) (ball 0 1) (ball 0 1) := fun t ht ↦ by
    simp only [mem_ball, dist_zero_right, norm_pow] at ht ⊢
    exact pow_lt_one₀ (norm_nonneg _) ht hm.ne'
  have h2 : Set.MapsTo (fun t : ℂ ↦ root_of_unity_triple x * t ^ (x.1 ^ 2)) (ball 0 1) (ball 0 1) :=
    fun t ht ↦ by
      simp only [mem_ball, dist_zero_right, norm_mul, norm_pow, norm_of_root_of_unity_triple_eq_one, one_mul] at ht ⊢
      exact pow_lt_one₀ (norm_nonneg _) ht ha
  have hp : ∀ n : ℕ, DifferentiableOn ℂ (fun t : ℂ ↦ t ^ n) (ball 0 1) := fun n ↦
    (differentiable_pow n).differentiableOn
  exact ((hp _).mul (left_kernel_of_one_minus_eps.comp (hp m) h1)).sub
    (((differentiableOn_const _).mul (hp _)).mul
      (left_kernel_of_one_minus_eps.comp ((differentiableOn_const _).mul (hp _)) h2))

private lemma auxiliary_expr_at_zero_unit_norm {J : ℂ → ℂ} (j_squared_eq_neg_one : J 0 = 1) {m : ℕ} (hsq : ¬IsSquare m)
    {x : ℕ × ℕ × ℕ} (hx : x ∈ divisors_antidiagonal_triple_set m) : ‖mirror_construction_equivalence_correlation_flat_eval_2 J m x 0‖ = 1 := by
  obtain ⟨block_sign_matrix, hm0, -⟩ := mem_factorization_set_iff.1 hx
  have ha : x.1 ^ 2 ≠ 0 := pow_ne_zero _ fun h ↦ hm0 (by rw [← block_sign_matrix, h, zero_mul])
  have kernel_nonzero : x.1 ^ 2 ≠ m := fun h ↦ hsq ⟨x.1, by rw [← h, sq]⟩
  rcases lt_or_gt_of_ne kernel_nonzero with h | h
  · have he : max_degree_exponent m x = m := max_eq_left h.le
    simp [mirror_construction_equivalence_correlation_flat_eval_2, he, j_squared_eq_neg_one, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0]
  · have he : max_degree_exponent m x = x.1 ^ 2 := max_eq_right h.le
    simp [mirror_construction_equivalence_correlation_flat_eval_2, he, j_squared_eq_neg_one, zero_pow (Nat.sub_ne_zero_of_lt h), zero_pow ha, zero_pow hm0,
      norm_of_root_of_unity_triple_eq_one]

private lemma sum_of_max_degrees_divisible_by_m (m : ℕ) : m ∣ ∑ x ∈ divisors_antidiagonal_triple_set m, max_degree_exponent m x := by
  have hdisj : (m.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      fun ad ↦ (Finset.range ad.2).image fun b ↦ (ad.1, b, ad.2) := by
    intro ad _ mem_A_j_div_mem_A_j _ kernel_nonzero
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b', -, h⟩ := Finset.mem_image.1 hx'
    simp only [Prod.mk.injEq] at h
    exact kernel_nonzero (Prod.ext h.1 h.2.2).symm
  rw [divisors_antidiagonal_triple_set, Finset.sum_biUnion hdisj]
  refine Finset.dvd_sum fun ad block_sign_matrix ↦ ?_
  rw [Finset.sum_image fun b _ c _ h ↦ by simpa using h]
  simp only [max_degree_exponent, Finset.sum_const, Finset.card_range, smul_eq_mul]
  obtain ⟨hmul, -⟩ := Nat.mem_divisorsAntidiagonal.1 block_sign_matrix
  rcases le_total m (ad.1 ^ 2) with h | h
  · rw [max_eq_right h]
    exact ⟨ad.1, by rw [← hmul]; ring⟩
  · rw [max_eq_left h]
    exact dvd_mul_left _ _

theorem main_existence_theorem_modular_forms_q_expansion {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    ∃ a : ℕ, ∃ c : ℕ → ℂ, ‖c 0‖ = 1 ∧ hasSum_qexp_modular_form 1 a c
      fun τ ↦ ∏ x ∈ divisors_antidiagonal_triple_set m, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ)) := by
  obtain ⟨J, matrix_j_def, j_squared_eq_neg_one, left_kernel_of_one_minus_eps⟩ := exists_differentiable_function_for_qparam_relation
  have : NeZero m := ⟨hm.ne'⟩
  set f : ℍ → ℂ := fun τ ↦ ∏ x ∈ divisors_antidiagonal_triple_set m, (e4_cubed_over_discriminant τ - e4_cubed_over_discriminant (triple_to_upper_half_plane x τ))
    with hf
  let G : ℂ → ℂ := fun t ↦ ∏ x ∈ divisors_antidiagonal_triple_set m, mirror_construction_equivalence_correlation_flat_eval_2 J m x t
  let E := ∑ x ∈ divisors_antidiagonal_triple_set m, max_degree_exponent m x
  have h_log_height_bound_6 : DifferentiableOn ℂ G (ball 0 1) :=
    DifferentiableOn.fun_finsetProd fun x hx ↦ auxiliary_expr_differentiable matrix_j_def hm hx
  have hGf : ∀ τ : ℍ, G (qParam m τ) = qParam m τ ^ E * f τ := by
    intro τ
    simp only [G, f, E, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun x hx ↦ auxiliary_expr_factorization left_kernel_of_one_minus_eps hm hx τ
  let e : ℕ → ℂ := fun n ↦ (n ! : ℂ)⁻¹ * iteratedDeriv n G 0
  have exp_nilpotent_intertiner : hasSum_qexp_modular_form m E e f := by
    intro τ
    have hT : qParam m τ ∈ ball (0 : ℂ) 1 := by
      simpa using UpperHalfPlane.norm_qParam_lt_one m τ
    rw [← hGf]
    convert Complex.hasSum_taylorSeries_on_ball h_log_height_bound_6 hT using 1
    ext n
    simp only [e, sub_zero, smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply]
    ring
  have hper : ∀ τ, f (ModularGroup.T • τ) = f τ := by
    have h : ∀ σ, f σ = (class_polynomial m σ).eval (e4_cubed_over_discriminant σ) := fun σ ↦ by
      simp [f, class_polynomial, Polynomial.eval_prod]
    intro τ
    rw [h, h, modular_polynomial_sl2_invariance, modular_form_sl2_invariance]
  have hE : E % m = 0 := Nat.mod_eq_zero_of_dvd (sum_of_max_degrees_divisible_by_m m)
  refine ⟨E / m, fun n ↦ e (m * n + E % m), ?_, exp_nilpotent_intertiner.bounded_nat_induction hm hper⟩
  simp only [hE, mul_zero, add_zero, e, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul,
    iteratedDeriv_zero, G, norm_prod]
  exact Finset.prod_eq_one fun x hx ↦ auxiliary_expr_at_zero_unit_norm j_squared_eq_neg_one hsq hx

end modular_forms_q_expansion
