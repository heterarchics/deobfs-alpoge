import Proofs.root_height_homogenization_2

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

variable {K B : Type} [Field K] [CommRing B] [Algebra K B] (modified_derivative_sequence : Derivation K B B)

private theorem derivation_product_rule_root_height_bound_homogenization (a b : B) : modified_derivative_sequence (a * b) = a * modified_derivative_sequence b + b * modified_derivative_sequence a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem seq_recurrence_step (g u : B) (j : ℕ) :
    recurrence_sequence modified_derivative_sequence g u (j + 2) = g * modified_derivative_sequence (recurrence_sequence modified_derivative_sequence g u (j + 1)) -
      ((2 * j + 1 : ℕ) : B) * (modified_derivative_sequence g * recurrence_sequence modified_derivative_sequence g u (j + 1)) := rfl

private theorem seq_mul_scalar_linearity {c : B} (hc : modified_derivative_sequence c = 0) (g u : B) :
    ∀ j, recurrence_sequence modified_derivative_sequence g (c * u) j = c * recurrence_sequence modified_derivative_sequence g u j
  | 0 => rfl
  | 1 => by simp [recurrence_sequence, hc]
  | j + 2 => by
    rw [seq_recurrence_step, seq_recurrence_step, seq_mul_scalar_linearity hc g u (j + 1),
      derivation_product_rule_root_height_bound_homogenization, hc]
    ring

private theorem seq_additivity (g u v : B) :
    ∀ j, recurrence_sequence modified_derivative_sequence g (u + v) j = recurrence_sequence modified_derivative_sequence g u j + recurrence_sequence modified_derivative_sequence g v j
  | 0 => rfl
  | 1 => map_add modified_derivative_sequence u v
  | j + 2 => by
    rw [seq_recurrence_step, seq_recurrence_step, seq_recurrence_step,
      seq_additivity g u v (j + 1), map_add]
    ring

theorem operator_mul_scalar_linearity (p : ℕ) (g kronecker_delta_index : B) {c : B} (hc : modified_derivative_sequence c = 0) (u : B) :
    taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index (c * u) = c * taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index u := by
  simp only [taylor_like_expansion, seq_mul_scalar_linearity modified_derivative_sequence hc, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ => by ring

theorem operator_additivity (p : ℕ) (g kronecker_delta_index u v : B) :
    taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index (u + v) = taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index u + taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index v := by
  simp only [taylor_like_expansion, seq_additivity, mul_add, Finset.sum_add_distrib]
  ring

theorem operator_minus_power_in_ideal (p : ℕ) (g kronecker_delta_index u : B) :
    taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index u - g ^ (2 * p) * u ∈ Ideal.span {kronecker_delta_index} := by
  rw [taylor_like_expansion, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun j hj => Ideal.mem_span_singleton.mpr ?_
  have hj : j ≠ 0 := Nat.one_le_iff_ne_zero.mp (Finset.mem_Ico.mp hj).1
  exact (((dvd_pow (dvd_neg.mpr dvd_rfl) hj).mul_right _).mul_right _).mul_right _

private theorem derivation_ideal_power_reduction_root_height_bound_homogenization {kronecker_delta_index x : B} (n : ℕ) (hx : x ∈ Ideal.span {kronecker_delta_index ^ n}) :
    modified_derivative_sequence x ∈ Ideal.span {kronecker_delta_index ^ (n - 1)} := by
  obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  rw [derivation_product_rule_root_height_bound_homogenization, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ ?_) (Ideal.mul_mem_right _ _ ?_)
  · exact Ideal.mem_span_singleton.mpr ⟨(n : B) * modified_derivative_sequence kronecker_delta_index, by ring⟩
  · exact Ideal.mem_span_singleton.mpr (pow_dvd_pow kronecker_delta_index (Nat.sub_le n 1))

private theorem seq_product_first_step (g kronecker_delta_index E : B) (hw0 : modified_derivative_sequence kronecker_delta_index = g) :
    recurrence_sequence modified_derivative_sequence g (kronecker_delta_index * E) 1 = kronecker_delta_index * recurrence_sequence modified_derivative_sequence g E 1 + g * E := by
  simp only [recurrence_sequence, derivation_product_rule_root_height_bound_homogenization, hw0]
  ring

private theorem seq_product_recurrence (g kronecker_delta_index E : B) (hw0 : modified_derivative_sequence kronecker_delta_index = g) :
    ∀ j, recurrence_sequence modified_derivative_sequence g (kronecker_delta_index * E) (j + 2) =
      kronecker_delta_index * recurrence_sequence modified_derivative_sequence g E (j + 2) + ((j + 2 : ℕ) : B) * g ^ 2 * recurrence_sequence modified_derivative_sequence g E (j + 1)
  | 0 => by
    rw [seq_recurrence_step, seq_recurrence_step, seq_product_first_step modified_derivative_sequence g kronecker_delta_index E hw0]
    simp only [recurrence_sequence, map_add, derivation_product_rule_root_height_bound_homogenization, hw0, sq]
    push_cast
    ring
  | j + 1 => by
    have hY := seq_recurrence_step modified_derivative_sequence g E j
    rw [seq_recurrence_step, seq_recurrence_step modified_derivative_sequence g E (j + 1),
      seq_product_recurrence g kronecker_delta_index E hw0 j]
    simp only [map_add, derivation_product_rule_root_height_bound_homogenization, hw0, Derivation.map_natCast, sq]
    push_cast at hY ⊢
    linear_combination (-((j : B) + 2) * (g * g)) * hY

private theorem seq_diff_in_ideal_power (p : ℕ) (g kronecker_delta_index period_matrix_col0 E : B)
    (hw1 : modified_derivative_sequence period_matrix_col0 = -(kronecker_delta_index ^ (p - 1) * g)) :
    ∀ j, recurrence_sequence modified_derivative_sequence g (period_matrix_col0 * E) j - period_matrix_col0 * recurrence_sequence modified_derivative_sequence g E j ∈
      Ideal.span {kronecker_delta_index ^ (p - j)}
  | 0 => by simp [recurrence_sequence]
  | 1 => by
    rw [recurrence_sequence, recurrence_sequence, derivation_product_rule_root_height_bound_homogenization, hw1, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.mpr ⟨-(E * g), by ring⟩
  | j + 2 => by
    have ih := seq_diff_in_ideal_power p g kronecker_delta_index period_matrix_col0 E hw1 (j + 1)
    have hD := derivation_ideal_power_reduction_root_height_bound_homogenization modified_derivative_sequence _ ih
    rw [Nat.sub_sub] at hD
    have hle : Ideal.span {kronecker_delta_index ^ (p - (j + 1))} ≤ Ideal.span {kronecker_delta_index ^ (p - (j + 2))} :=
      Ideal.span_singleton_le_span_singleton.mpr (pow_dvd_pow kronecker_delta_index (by omega))
    have hw : modified_derivative_sequence period_matrix_col0 ∈ Ideal.span {kronecker_delta_index ^ (p - (j + 2))} := by
      rw [hw1]
      exact neg_mem (Ideal.mul_mem_right _ _
        (Ideal.mem_span_singleton.mpr (pow_dvd_pow kronecker_delta_index (by omega))))
    have heq : recurrence_sequence modified_derivative_sequence g (period_matrix_col0 * E) (j + 2) - period_matrix_col0 * recurrence_sequence modified_derivative_sequence g E (j + 2) =
        g * modified_derivative_sequence (recurrence_sequence modified_derivative_sequence g (period_matrix_col0 * E) (j + 1) - period_matrix_col0 * recurrence_sequence modified_derivative_sequence g E (j + 1)) +
          g * recurrence_sequence modified_derivative_sequence g E (j + 1) * modified_derivative_sequence period_matrix_col0 - ((2 * j + 1 : ℕ) : B) * modified_derivative_sequence g *
          (recurrence_sequence modified_derivative_sequence g (period_matrix_col0 * E) (j + 1) - period_matrix_col0 * recurrence_sequence modified_derivative_sequence g E (j + 1)) := by
      rw [seq_recurrence_step, seq_recurrence_step, map_sub, derivation_product_rule_root_height_bound_homogenization modified_derivative_sequence period_matrix_col0]
      ring
    rw [heq]
    exact Ideal.sub_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ hD)
      (Ideal.mul_mem_left _ _ hw)) (Ideal.mul_mem_left _ _ (hle ih))

private theorem seq_summation_identity (p : ℕ) [CharP K p] (g kronecker_delta_index E : B) (hw0 : modified_derivative_sequence kronecker_delta_index = g) :
    ∀ n, n + 2 ≤ p → g ^ (2 * p) * (kronecker_delta_index * E) + ∑ j ∈ Finset.Ico 1 (n + 2),
        (-kronecker_delta_index) ^ j * algebraMap K B ((j.factorial : K)⁻¹) * g ^ (2 * p + 1 - 2 * j) *
          recurrence_sequence modified_derivative_sequence g (kronecker_delta_index * E) j =
      (-kronecker_delta_index) ^ (n + 1) * kronecker_delta_index * algebraMap K B (((n + 1).factorial : K)⁻¹) *
        g ^ (2 * p + 1 - 2 * (n + 1)) * recurrence_sequence modified_derivative_sequence g E (n + 1)
  | 0, hn => by
    have hg : g ^ (2 * p) = g ^ (2 * p + 1 - 2 * 1) * g := by
      rw [← pow_succ]
      congr 1
      omega
    rw [show Finset.Ico 1 (0 + 2) = {1} from rfl, Finset.sum_singleton,
      seq_product_first_step modified_derivative_sequence g kronecker_delta_index E hw0, hg]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, map_one]
    ring
  | n + 1, hn => by
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ n + 2), ← add_assoc,
      seq_summation_identity p g kronecker_delta_index E hw0 n (by omega), seq_product_recurrence modified_derivative_sequence g kronecker_delta_index E hw0 n]
    have hn2 : ((n + 2 : ℕ) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      exact fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    have ha : algebraMap K B (((n + 2).factorial : K)⁻¹) * ((n + 2 : ℕ) : B) =
        algebraMap K B (((n + 1).factorial : K)⁻¹) := by
      rw [← map_natCast (algebraMap K B) (n + 2), ← map_mul, Nat.factorial_succ (n + 1),
        Nat.cast_mul, mul_inv, mul_right_comm, inv_mul_cancel₀ hn2, one_mul]
    have hg : g ^ (2 * p + 1 - 2 * (n + 1)) = g ^ (2 * p + 1 - 2 * (n + 2)) * g ^ 2 := by
      rw [← pow_add]
      congr 1
      omega
    rw [hg, ← ha]
    ring

theorem operator_product_in_ideal_power (p : ℕ) [hp : Fact p.Prime] [CharP K p] (g kronecker_delta_index E : B)
    (hw0 : modified_derivative_sequence kronecker_delta_index = g) :
    taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index (kronecker_delta_index * E) ∈ Ideal.span {kronecker_delta_index ^ p} := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hp.out.two_le; omega⟩
  rw [taylor_like_expansion, seq_summation_identity modified_derivative_sequence (q + 2) g kronecker_delta_index E hw0 q le_rfl, neg_pow]
  exact Ideal.mem_span_singleton.mpr ⟨(-1) ^ (q + 1) * algebraMap K B (((q + 1).factorial : K)⁻¹) *
    g ^ (2 * (q + 2) + 1 - 2 * (q + 1)) * recurrence_sequence modified_derivative_sequence g E (q + 1), by ring⟩

theorem operator_product_in_mixed_ideal (p : ℕ) (g kronecker_delta_index period_matrix_col0 E : B) (hw1 : modified_derivative_sequence period_matrix_col0 = -(kronecker_delta_index ^ (p - 1) * g)) :
    taylor_like_expansion p modified_derivative_sequence g kronecker_delta_index (period_matrix_col0 * E) ∈ Ideal.span {kronecker_delta_index ^ p, period_matrix_col0} := by
  have h1 : period_matrix_col0 ∈ Ideal.span ({kronecker_delta_index ^ p, period_matrix_col0} : Set B) := Ideal.subset_span (by simp)
  have h0 : kronecker_delta_index ^ p ∈ Ideal.span ({kronecker_delta_index ^ p, period_matrix_col0} : Set B) := Ideal.subset_span (by simp)
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1))
    (Ideal.sum_mem _ fun j hj => ?_)
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp
    (seq_diff_in_ideal_power modified_derivative_sequence p g kronecker_delta_index period_matrix_col0 E hw1 j)
  rw [eq_add_of_sub_eq' hz.symm, mul_add]
  refine Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ h1)) ?_
  have house_pow_le_pow_house : kronecker_delta_index ^ p = kronecker_delta_index ^ j * kronecker_delta_index ^ (p - j) := by
    rw [← pow_add, Nat.add_sub_cancel' (Finset.mem_Ico.mp hj).2.le]
  convert Ideal.mul_mem_left _ ((-1) ^ j * algebraMap K B ((j.factorial : K)⁻¹) *
    g ^ (2 * p + 1 - 2 * j) * z) h0 using 1
  rw [house_pow_le_pow_house, neg_pow]
  ring

end multivariate_polynomial_homogeneous.heights_valuations_kahler
