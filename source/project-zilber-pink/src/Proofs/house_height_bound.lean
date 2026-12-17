import Proofs.charpoly_trace_height_bound
import Proofs.integrality_trace_bounds

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
open NumberField Module bounded_height_framework.algebraic_number_theory_minkowski Polynomial
open diophantine_approximation_height_bounds (ht)

namespace height_house_integral

theorem height_le_log_house_integral {K : Type} [Field K] [NumberField K] (a : 𝓞 K) :
    ht (a : K) ≤ Real.log (max 1 (house (a : K))) := by
  have hfin : ∑ᶠ v : FinitePlace K, Real.posLog (v (a : K)) = 0 := by
    apply finsum_eq_zero_of_forall_eq_zero
    intro v
    have h1 : v (a : K) ≤ 1 := by
      rw [← FinitePlace.norm_embedding_eq]
      exact FinitePlace.norm_le_one (K := K) (v := FinitePlace.maximalIdeal v) (x := a)
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg _ _)]
    exact h1
  have hinf : ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (a : K)) ≤
      finrank ℚ K * Real.posLog (house (a : K)) := by
    calc ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v (a : K))
        ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (house (a : K)) := by
          refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          refine Real.posLog_le_posLog (by linarith [apply_nonneg v (a : K)]) ?_
          rw [← InfinitePlace.norm_embedding_eq]
          exact norm_embedding_le_house _ _
      _ = finrank ℚ K * Real.posLog (house (a : K)) := by
          rw [← Finset.sum_mul]
          exact_mod_cast congrArg (fun n : ℕ => (n : ℝ) * Real.posLog (house (a : K))) InfinitePlace.sum_mult_eq
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  unfold ht
  rw [div_le_iff₀ hd, NumberField.logHeight₁_eq, hfin, add_zero, ← Real.posLog_eq_log_max_one (house_nonneg _)]
  linarith

theorem height_le_log_house_integral_element {K : Type} [Field K] [NumberField K] {v : K} (boolean_component_weight : IsIntegral ℤ v) :
    ht v ≤ Real.log (max 1 (house v)) :=
  height_le_log_house_integral (⟨v, boolean_component_weight⟩ : 𝓞 K)

theorem root_bound_from_coefficient_growth {n : ℕ} (z : ℂ) (c : Fin n → ℂ) {M : ℝ} (hM : 0 < M)
    (hc : ∀ k, ‖c k‖ ≤ M ^ (n - k : ℕ)) (h : z ^ n + ∑ k, c k * z ^ (k : ℕ) = 0) : ‖z‖ ≤ 2 * M := by
  by_contra hlt'
  have hlt := not_le.mp hlt'
  set r := ‖z‖ with hr
  have key : ∀ m : ℕ, ∑ k ∈ Finset.range m, M ^ (m - k) * r ^ k ≤ r ^ m - M ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : ∑ k ∈ Finset.range (m + 1), M ^ (m + 1 - k) * r ^ k =
          M * (∑ k ∈ Finset.range m, M ^ (m - k) * r ^ k + r ^ m) := by
        rw [Finset.sum_range_succ, mul_add, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
          ring
        · simp
      rw [hsplit]
      have hrM : 2 * M ≤ r := hlt.le
      have hr0 : 0 ≤ r := norm_nonneg _
      have m_le_threshold : 0 ≤ M ^ m := pow_nonneg hM.le _
      have hrm : M ^ m ≤ r ^ m := pow_le_pow_left₀ hM.le (by linarith) m
      calc M * (∑ k ∈ Finset.range m, M ^ (m - k) * r ^ k + r ^ m) ≤ M * (r ^ m - M ^ m + r ^ m) :=
            mul_le_mul_of_nonneg_left (by linarith) hM.le
        _ ≤ r ^ (m + 1) - M ^ (m + 1) := by
            rw [pow_succ, pow_succ]
            nlinarith [mul_le_mul_of_nonneg_left hrM (by linarith : (0 : ℝ) ≤ r ^ m)]
  have h_z_eq_neg_sum : z ^ n = -∑ k, c k * z ^ (k : ℕ) := eq_neg_of_add_eq_zero_left h
  have hle : r ^ n ≤ ∑ k ∈ Finset.range n, M ^ (n - k) * r ^ k := by
    have := congrArg norm h_z_eq_neg_sum
    rw [norm_pow, norm_neg] at this
    rw [← hr] at this
    rw [this, ← Fin.sum_univ_eq_sum_range (fun k => M ^ (n - k) * r ^ k)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (hc k) (pow_nonneg (norm_nonneg _) _)
  have := (hle.trans (key n))
  linarith [pow_pos hM n]


theorem house_decreases_under_field_extension {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (t : F) : house (algebraMap F E t) ≤ house t := by
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun φ : E →+* ℂ => ‖φ (algebraMap F E t)‖₊)
  rw [house_eq_sup', hσ, coe_nnnorm]
  exact norm_embedding_le_house t (σ.comp (algebraMap F E))

theorem alg_int_norm_bound_exp {K : Type} [Field K] [NumberField K] {t : 𝓞 K} {b : ℝ} (hb : height_bound_monomial_system.log_house t ≤ b)
    (σ : K →+* ℂ) : ‖σ t‖ ≤ Real.exp b := by
  have h1 : max 1 (house (t : K)) ≤ Real.exp b := by
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact hb
  exact (norm_embedding_le_house _ σ).trans ((le_max_right _ _).trans h1)

theorem charpoly_cayley_hamilton {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (x : E) :
    x ^ finrank F E + ∑ k : Fin (finrank F E),
      algebraMap F E ((LinearMap.charpoly (Algebra.lmul F E x)).coeff k) * x ^ (k : ℕ) = 0 := by
  have h_charpoly_eval : aeval x (LinearMap.charpoly (Algebra.lmul F E x)) = 0 := by
    have h := LinearMap.aeval_self_charpoly (Algebra.lmul F E x)
    rw [Polynomial.aeval_algHom_apply] at h
    simpa using congrArg (fun f => f 1) h
  set p := LinearMap.charpoly (Algebra.lmul F E x)
  have h_nat_degree_bound_3 : p.Monic := LinearMap.charpoly_monic _
  have total_coeff_degree : p.natDegree = finrank F E := LinearMap.charpoly_natDegree _
  rw [aeval_eq_sum_range, total_coeff_degree, Finset.sum_range_succ, ← total_coeff_degree, h_nat_degree_bound_3.coeff_natDegree, total_coeff_degree, one_smul,
    add_comm] at h_charpoly_eval
  rw [← h_charpoly_eval, Fin.sum_univ_eq_sum_range (fun k => algebraMap F E (p.coeff k) * x ^ k)]
  simp only [Algebra.smul_def]

end height_house_integral

open height_house_integral in
theorem height_bound_main_implication_height_bound_main_3_2 : height_house_integral := by
  intro hB hC F E _ _ _ _ _ _ N h y hN hy hh hyh
  classical
  set b := energy_bound_formula N h (height_bound_constant_def F) with b_def_3
  set d := finrank F E with hd
  set a : E → ℕ → F := fun x i => (LinearMap.charpoly (Algebra.lmul F E x)).coeff i with ha
  obtain ⟨m, z, hm0, hmb, hz⟩ := hB F (E × ℕ) (y ×ˢ Finset.range d) (fun q => a q.1 q.2)
  have hsum : ∑ q ∈ y ×ˢ Finset.range d, ht (a q.1 q.2) + 2 * height_bound_constant_def F ≤ b := by
    have log_height_bound_2 : ∀ q ∈ y ×ˢ Finset.range d, ht (a q.1 q.2) ≤ N * (h + 1) := by
      intro q hq
      have hx := hyh q.1 (Finset.mem_product.1 hq).1
      have h0 : 0 ≤ ht q.1 := div_nonneg (by positivity) (Nat.cast_nonneg _)
      calc ht (a q.1 q.2) ≤ d * (ht q.1 + 1) := hC F E q.1 q.2
        _ ≤ N * (h + 1) := mul_le_mul (by exact_mod_cast hN) (by linarith) (by linarith) (Nat.cast_nonneg _)
    have hcard : ((y ×ˢ Finset.range d).card : ℝ) ≤ N * N := by
      rw [Finset.card_product, Finset.card_range]
      push_cast
      exact mul_le_mul (by exact_mod_cast hy) (by exact_mod_cast hN) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hs := Finset.sum_le_card_nsmul _ _ _ log_height_bound_2
    rw [nsmul_eq_mul] at hs
    have h_nonneg_mul : 0 ≤ (N : ℝ) * (h + 1) := by positivity
    have H_product_rule := mul_le_mul_of_nonneg_right hcard h_nonneg_mul
    have he : (N : ℝ) ^ 2 * (N * h + N) = N * N * (N * (h + 1)) := by ring
    simp only [b_def_3, energy_bound_formula]
    linarith
  have h_abs_m_bound : height_bound_monomial_system.log_house m ≤ b := hmb.trans hsum
  have h_def_5 : IsIntegral ℤ (algebraMap F E (m : F)) := (RingOfIntegers.isIntegral_coe m).algebraMap
  have tau_eval_bound : ∀ τ : E →+* ℂ, ‖τ (algebraMap F E (m : F))‖ ≤ Real.exp b := fun τ =>
    alg_int_norm_bound_exp h_abs_m_bound (τ.comp (algebraMap F E))
  refine ⟨m, hm0, fun φ => alg_int_norm_bound_exp h_abs_m_bound φ, ?_, ?_⟩
  · calc ht (algebraMap F E (m : F)) ≤ Real.log (max 1 (house (algebraMap F E (m : F)))) :=
          height_le_log_house_integral_element h_def_5
      _ ≤ height_bound_monomial_system.log_house m := Real.log_le_log (by positivity) (max_le_max le_rfl (house_decreases_under_field_extension _))
      _ ≤ b := h_abs_m_bound
  intro x hx
  set D' := algebraMap F E (m : F) with hD'
  have null_space_span_bound_bounded_integral_element : ∀ k : Fin d, (z (x, k) : F) = m * a x k ∧ height_bound_monomial_system.log_house (z (x, k)) ≤ b := fun k =>
    let h' := hz (x, k) (Finset.mem_product.2 ⟨hx, Finset.mem_range.2 k.2⟩)
    ⟨h'.1, h'.2.trans hsum⟩
  set e : Fin d → E := fun k => D' ^ (d - k - 1) * algebraMap F E (z (x, k)) with he
  have heq : (D' * x) ^ d + ∑ k, e k * (D' * x) ^ (k : ℕ) = 0 := by
    have hfac : (D' * x) ^ d + ∑ k, e k * (D' * x) ^ (k : ℕ) =
        D' ^ d * (x ^ d + ∑ k : Fin d, algebraMap F E (a x k) * x ^ (k : ℕ)) := by
      rw [mul_add, Finset.mul_sum, mul_pow]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk := k.isLt
      have house_pow_le_pow_house : D' ^ d = D' ^ (d - k - 1) * D' * D' ^ (k : ℕ) := by
        rw [← pow_succ, ← pow_add]
        congr 1
        omega
      simp only [he, (null_space_span_bound_bounded_integral_element k).1, map_mul, house_pow_le_pow_house, mul_pow]
      ring
    rw [hfac, charpoly_cayley_hamilton x, mul_zero]
  refine ⟨bounded_height_framework.V.four_distinct_indices.trace_span_decomposition.integral_root_of_integral_coeffs (D' * x) e (fun k => ?_) heq, fun τ => ?_⟩
  · exact (h_def_5.pow _).mul (RingOfIntegers.isIntegral_coe (z (x, k))).algebraMap
  · refine root_bound_from_coefficient_growth (τ (D' * x)) (fun k => τ (e k)) (Real.exp_pos b) (fun k => ?_) ?_
    · have hk := k.isLt
      have h_z_bounded : ‖τ (algebraMap F E (z (x, k) : F))‖ ≤ Real.exp b :=
        alg_int_norm_bound_exp (null_space_span_bound_bounded_integral_element k).2 (τ.comp (algebraMap F E))
      calc ‖τ (e k)‖ = ‖τ D'‖ ^ (d - k - 1) * ‖τ (algebraMap F E (z (x, k) : F))‖ := by
            simp only [he, map_mul, map_pow, norm_mul, norm_pow]
        _ ≤ Real.exp b ^ (d - k - 1) * Real.exp b :=
            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (tau_eval_bound τ) _) h_z_bounded (norm_nonneg _)
              (pow_nonneg (Real.exp_pos b).le _)
        _ = Real.exp b ^ (d - k : ℕ) := by
            rw [← pow_succ]
            congr 1
            omega
    · have h2 := congrArg τ heq
      rw [map_add, map_pow, map_sum, map_zero] at h2
      rw [← h2]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul τ (e k), map_pow]

end bounded_height_framework.diophantine_approximation_bounds.number_field_height.height_bound_main_2
