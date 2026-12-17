module
public import Proofs.directional_deriv_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.hilbert_irreducibility_main
namespace directional_derivative_iterative_bound
open MvPolynomial
open scoped Polynomial

theorem aeval_linear_substitution_identity_directional_derivative_iterative_bound (a a' b b' x y : ℝ) (h : a' ≠ a) (F : MvPolynomial (Fin 2) ℝ) :
    aeval (span_single x y (a' / (a' - a)) (1 / (a' - a)))
        (aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F) =
      aeval ![Polynomial.X + Polynomial.C (x - a * y - b), Polynomial.C (x - a' * y - b')] F := by
  have hd : a' - a ≠ 0 := sub_ne_zero.mpr h
  have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℝ)
    (f := ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'])
    (aeval (span_single x y (a' / (a' - a)) (1 / (a' - a))))) F
  rw [AlgHom.comp_apply] at hcomp
  rw [hcomp]
  refine congrArg (fun g => aeval g F) (funext fun i => ?_)
  have h1 : Polynomial.C (a' / (a' - a)) - Polynomial.C a * Polynomial.C (1 / (a' - a)) = 1 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_1]
    congr 1
    field_simp
  have h2 : Polynomial.C (a' / (a' - a)) - Polynomial.C a' * Polynomial.C (1 / (a' - a)) = 0 := by
    rw [← Polynomial.C_mul, ← Polynomial.C_sub, ← Polynomial.C_0]
    congr 1
    field_simp
    ring
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_sub, map_mul, aeval_X, aeval_C,
      Polynomial.algebraMap_eq, span_single, Matrix.cons_val_one]
    linear_combination h1 * Polynomial.X
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul,
      aeval_X, aeval_C, Polynomial.algebraMap_eq, span_single]
    linear_combination h2 * Polynomial.X

theorem coeff_aeval_linear_substitution (F : MvPolynomial (Fin 2) ℝ) (s t : ℝ) (n : ℕ) :
    (aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F).coeff n =
      ∑ m ∈ F.support, F.coeff m * ((m 0).choose n * s ^ (m 0 - n) * t ^ (m 1)) := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_eq,
    ← Polynomial.C_pow]
  rw [mul_comm ((Polynomial.X + Polynomial.C s) ^ m 0), ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  ring

def slice_x0_degree (F : MvPolynomial (Fin 2) ℝ) (i : ℕ) : ℝ[X] :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i), Polynomial.monomial (m 1) (F.coeff m)

theorem fin2_finsupp_ext_directional_derivative_iterative_bound {m m' : Fin 2 →₀ ℕ} (h0 : m 0 = m' 0) (h1 : m 1 = m' 1) : m = m' :=
  Finsupp.ext fun i => by fin_cases i <;> assumption

theorem slice_coeff_extract (F : MvPolynomial (Fin 2) ℝ) (m : Fin 2 →₀ ℕ) :
    (slice_x0_degree F (m 0)).coeff (m 1) = F.coeff m := by
  classical
  rw [slice_x0_degree, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single m]
  · simp
  · intro m' hm' kernel_nonzero
    exact ite_eq_right_iff.mpr fun h1 => absurd (fin2_finsupp_ext_directional_derivative_iterative_bound (Finset.mem_filter.mp hm').2 h1) kernel_nonzero
  · intro hm
    simp only [↓reduceIte]
    exact notMem_support_iff.mp fun h => hm (Finset.mem_filter.mpr ⟨h, rfl⟩)

theorem slice_eval_binomial_expansion (F : MvPolynomial (Fin 2) ℝ) (s t : ℝ) (i D : ℕ)
    (hD : ∀ m ∈ F.support, m 0 ≤ D) :
    (slice_x0_degree F i).eval t = ∑ n ∈ Finset.range (D + 1), ((n + i).choose i : ℝ) *
      (aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F).coeff (n + i) * (-s) ^ n := by
  set φ := aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F with hφ
  have hQ : Polynomial.taylor (-s) φ = aeval ![Polynomial.X, Polynomial.C t] F := by
    rw [Polynomial.taylor_apply, Polynomial.comp_eq_aeval, hφ]
    have hcomp := DFunLike.congr_fun (MvPolynomial.comp_aeval (R := ℝ)
      (f := ![Polynomial.X + Polynomial.C s, Polynomial.C t])
      (Polynomial.aeval (Polynomial.X + Polynomial.C (-s)))) F
    rw [AlgHom.comp_apply] at hcomp
    rw [hcomp]
    refine congrArg (fun g => aeval g F) (funext fun j => ?_)
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_add, Polynomial.aeval_X,
        Polynomial.aeval_C, Polynomial.algebraMap_eq, Polynomial.C_neg]
      ring
    · simp
  have hcol : (slice_x0_degree F i).eval t = (aeval ![Polynomial.X, Polynomial.C t] F).coeff i := by
    have h0 := coeff_aeval_linear_substitution F 0 t i
    rw [Polynomial.C_0, add_zero] at h0
    rw [h0, slice_x0_degree, Polynomial.eval_finsetSum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.eval_monomial]
    split_ifs with hm
    · subst hm
      simp
    · rcases Nat.lt_or_gt_of_ne hm with hm | hm
      · simp [Nat.choose_eq_zero_of_lt hm]
      · simp [zero_pow (by omega : m 0 - i ≠ 0)]
  have h_phi_d_ne_zero : φ.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hφ, coeff_aeval_linear_substitution]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [Nat.choose_eq_zero_of_lt (by have := hD m hm; omega)]
    simp
  rw [hcol, ← hQ, Polynomial.taylor_coeff,
    Polynomial.eval_eq_sum_range' (n := D + 1) ((Polynomial.natDegree_hasseDeriv_le _ _).trans_lt
      (by omega))]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.hasseDeriv_coeff]

theorem power_bound_inequality_directional_derivative_iterative_bound {k a b : ℕ} {s t R : ℝ} (hk : 1 ≤ k) (hR : 1 ≤ R) (hs : |s| ≤ R)
    (ht : |t| ≤ R) (ha : k - 1 ≤ a) (hab : a + b < 2 * k) (hb : a + 1 = k → b ≠ k) :
    |s| ^ (a - (k - 1)) * |t| ^ b ≤ R ^ (k - 1) * (1 + |s|) := by
  have hs0 := abs_nonneg s
  have height_of_finite_family_nonneg := abs_nonneg t
  rcases Nat.eq_or_lt_of_le ha with h | h
  · have hb' : b ≤ k - 1 := by
      have := hb (by omega)
      omega
    rw [← h, Nat.sub_self, pow_zero, one_mul]
    calc |t| ^ b ≤ R ^ b := pow_le_pow_left₀ height_of_finite_family_nonneg ht b
      _ ≤ R ^ (k - 1) := pow_le_pow_right₀ hR hb'
      _ ≤ R ^ (k - 1) * (1 + |s|) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
  · rw [show a - (k - 1) = (a - k) + 1 by omega, pow_succ]
    calc |s| ^ (a - k) * |s| * |t| ^ b ≤ R ^ (a - k) * |s| * R ^ b := by gcongr
      _ = R ^ (a - k + b) * |s| := by ring
      _ ≤ R ^ (k - 1) * |s| :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) hs0
      _ ≤ R ^ (k - 1) * (1 + |s|) := by gcongr; linarith

theorem coeff_k_minus_1_approximation (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hF : ∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k))
    (mk : Fin 2 →₀ ℕ) (h_kernel_nonzero_2 : mk 0 = k) (lift_result : mk 1 = k) (s t R : ℝ) (hR : 1 ≤ R) (hs : |s| ≤ R)
    (ht : |t| ≤ R) :
    |(aeval ![Polynomial.X + Polynomial.C s, Polynomial.C t] F).coeff (k - 1) -
        k * F.coeff mk * s * t ^ k| ≤
      (∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ)) * R ^ (k - 1) * (1 + |s|) := by
  rw [coeff_aeval_linear_substitution]
  have hlead : F.coeff mk * ((mk 0).choose (k - 1) * s ^ (mk 0 - (k - 1)) * t ^ (mk 1)) =
      k * F.coeff mk * s * t ^ k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [h_kernel_nonzero_2, lift_result, Nat.add_sub_cancel, Nat.choose_succ_self_right, Nat.add_sub_cancel_left]
    push_cast
    ring
  have hsplit :
      ∑ m ∈ F.support, F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1)) -
        k * F.coeff mk * s * t ^ k = ∑ m ∈ F.support.erase mk,
        F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1)) := by
    rw [← hlead]
    by_cases hm : mk ∈ F.support
    · rw [Finset.sum_erase_eq_sub hm]
    · rw [Finset.erase_eq_of_notMem hm, notMem_support_iff.mp hm, zero_mul, sub_zero]
  have key : ∀ m ∈ F.support.erase mk,
      |F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))| ≤
        |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) := by
    intro m hm
    obtain ⟨kernel_nonzero, h_mem_filter_2⟩ := Finset.mem_erase.mp hm
    obtain ⟨h1, h2⟩ := hF m h_mem_filter_2
    rcases Nat.lt_or_ge (m 0) (k - 1) with hlt | independent_on_Z
    · rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    have hab : m 0 + m 1 < 2 * k :=
      h1.resolve_right fun h => kernel_nonzero (fin2_finsupp_ext_directional_derivative_iterative_bound (h.1.trans h_kernel_nonzero_2.symm) (h.2.trans lift_result.symm))
    have log_height_bound_2 := power_bound_inequality_directional_derivative_iterative_bound hk hR hs ht independent_on_Z hab fun h h' => h2 ⟨h, h'⟩
    calc |F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))|
        = |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * (|s| ^ (m 0 - (k - 1)) * |t| ^ (m 1)) := by
          rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, Nat.abs_cast]
          ring
      _ ≤ |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * (R ^ (k - 1) * (1 + |s|)) := by gcongr
      _ = |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) := by ring
  rw [hsplit]
  calc |∑ m ∈ F.support.erase mk,
        F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))|
      ≤ ∑ m ∈ F.support.erase mk,
        |F.coeff m * ((m 0).choose (k - 1) * s ^ (m 0 - (k - 1)) * t ^ (m 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ F.support.erase mk,
          |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) :=
        Finset.sum_le_sum key
    _ ≤ ∑ m ∈ F.support, |F.coeff m| * ((m 0).choose (k - 1) : ℝ) * R ^ (k - 1) * (1 + |s|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun m _ _ => by
          have : (0 : ℝ) ≤ R := by linarith
          positivity
    _ = _ := by simp only [Finset.sum_mul]

end directional_derivative_iterative_bound
end bounded_height_framework.valid_construction.hilbert_irreducibility_main
