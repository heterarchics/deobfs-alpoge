module
public import Auxiliary.product_ratio_inequalities

@[expose] public section

noncomputable section
namespace valuation_weight_filtration
open MvPolynomial
open scoped Polynomial ENNReal

namespace noetherian_fiberwise_analysis

lemma outer_measure_monotone_in_set {n m : ℕ} (x : ℝ≥0∞) (w : V n → ℕ) {A B : spanning_communicator_condition n m → Prop}
    (h : ∀ a, A a → B a) : lift_sum_formula x w A ≤ lift_sum_formula x w B := by
  unfold lift_sum_formula
  exact ENNReal.tsum_le_tsum fun a => by split_ifs with h1 h2 <;> simp_all
lemma of_stab {a b : ℝ≥0∞} (k : ℕ) (h : 2 ^ k * a ≤ 2 ^ k * b) : a ≤ b :=
  (ENNReal.mul_le_mul_iff_right (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).1 h
lemma outer_measure_nontrivial {n m p : ℕ} (hp : 0 < p) {x : ℝ≥0∞} (hx : x < 1) :
    lift_sum_formula (n := n) (m := m) x (weight_times_exponent p) (fun _ => True) ≠ 0 ∧
    lift_sum_formula (n := n) (m := m) x (weight_times_exponent p) (fun _ => True) ≠ ⊤ := by
  rw [eq_prod_complement]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ => ENNReal.inv_ne_zero.2
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self), ENNReal.prod_ne_top fun v _ =>
    ENNReal.inv_ne_top.2 (tsub_pos_of_lt (pow_lt_one₀ (by positivity) hx ?_)).ne'⟩
  simp [weight_times_exponent, hp.ne']
lemma geometric_series_sum_equals_two_pow_n (n : ℕ) : ∑' e : Fin n → ℕ, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) = 2 ^ n := by
  simpa [Finset.prod_pow_eq_pow_sum, ENNReal.one_sub_inv_two] using
    fintype_tprod_geom_series fun _ : Fin n => (2⁻¹ : ℝ≥0∞)
end noetherian_fiberwise_analysis

open valuation_weight_filtration.noetherian_fiberwise_analysis in
theorem floor_log_theta_inverse_over_f (n q : ℕ) : ∃ c : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ p : ℕ, 0 < p → ∀ T : ℕ,
    (m + 1) * (m + 2) * p ^ m ≤ T → ∃ x : ℝ≥0∞, 0 < x ∧ x < 1 ∧
      (q : ℝ≥0∞) * (∑ i : Fin n, lift_sum_formula (m := m) x (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T)
        + ∑ i : Fin n, lift_sum_formula (m := m) x (weight_times_exponent p) (fun a => (l + c) * T < a.wt (weight_value_at p i))
        + ∑' e : Fin n → ℕ, ∑ i0 : Fin n, lift_sum_formula (m := m) x (weight_with_prime_power p)
            (fun a => (∀ i, l * T ≤ a (i, 0)) ∧ (l + c) * T + 2 * T * ∑ i, e i < a.wt (rotated_exponential p i0)))
      < lift_sum_formula (n := n) (m := m) x (weight_times_exponent p) (fun _ => True) := by
  obtain ⟨k, hk⟩ : ∃ k, 10 * n * q ≤ 2 ^ k := ⟨_, (Nat.lt_two_pow_self (n := 10 * n * q)).le⟩
  obtain ⟨r, hr⟩ : ∃ r, r = k + (k + 2) * n + 1 := ⟨_, rfl⟩
  refine ⟨k + 1 + 2 * r, fun l => ?_⟩
  obtain ⟨h, norm_le_one_2, h_infimum⟩ : ∃ h, l + k ≤ 2 * h ∧ 2 * h ≤ l + k + 1 :=
    ⟨(l + k + 1) / 2, by omega, by omega⟩
  have h4 : 4 ^ h = 2 ^ (2 * h) := by rw [pow_mul]; norm_num
  obtain ⟨m, hm⟩ : ∃ m, m + 1 = 4 ^ h :=
    ⟨4 ^ h - 1, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity))⟩
  have hlk : 2 ^ (l + k) ≤ m + 1 := by rw [hm, h4]; exact Nat.pow_le_pow_right (by norm_num) norm_le_one_2
  have hmn : (m + 1) ^ n ≤ 2 ^ (l * n + (k + 1) * n) := by
    rw [hm, h4, ← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  refine ⟨m, fun p hp T hT => ?_⟩
  have valuation_subring_integral : 0 < T := lt_of_lt_of_le (Nat.mul_pos (by positivity) (pow_pos hp _)) hT
  obtain ⟨z, hz⟩ : ∃ z : ℝ≥0∞, z ^ (2 * T) = 2⁻¹ := ⟨2⁻¹ ^ ((1 : ℝ) / (2 * T : ℕ)), by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      one_div_mul_cancel (by exact_mod_cast (by omega : 2 * T ≠ 0)), ENNReal.rpow_one]⟩
  have h_prod_ne_zero : (z ^ 2) ^ T = 2⁻¹ := by rw [← pow_mul, hz]
  have hx1 : z ^ 2 < 1 := pow_lt_one₀ (by positivity) (weighted_product_bounds.pow_eq_inv_two_implies_lt_one hz) two_ne_zero
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; rw [zero_pow (by omega)] at hz; exact absurd hz.symm (by simp)
  obtain ⟨hF0, chi_in_weighted_set⟩ := outer_measure_nontrivial (n := n) (m := m) hp hx1
  set F := lift_sum_formula (n := n) (m := m) (z ^ 2) (weight_times_exponent p) (fun _ => True)
  refine ⟨z ^ 2, pos_iff_ne_zero.2 (pow_ne_zero 2 norm_nonneg_z), hx1, ?_⟩
  have h_ker_finrank_eq : k ≤ r := by omega
  have bound_iterated : ∀ i : Fin n,
      2 ^ k * lift_sum_formula (m := m) (z ^ 2) (weight_times_exponent p) (fun a => a.wt (weight_value_at p i) < l * T) ≤ 2 * F :=
    fun i => of_stab l <| le_trans
      (by rw [← mul_assoc, ← pow_add]; gcongr; exact_mod_cast hlk.trans (Nat.le_succ _))
      ((weighted_count_bound_with_constraint (l := l) hp h_prod_ne_zero hT i).trans_eq (by ring))
  have k_leq_R_bound : ∀ i : Fin n, 2 ^ k * lift_sum_formula (m := m) (z ^ 2) (weight_times_exponent p)
      (fun a => (l + (k + 1 + 2 * r)) * T < a.wt (weight_value_at p i)) ≤ 2 * F :=
    fun i => of_stab h <| le_trans
      (by
        rw [pow_add, mul_assoc]
        exact mul_le_mul_right (mul_le_mul' (pow_le_pow_right₀ one_le_two h_ker_finrank_eq)
          (outer_measure_monotone_in_set _ _ fun a ha => lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) ha)) _)
      ((evaluation_invariance_under_reduction (u := h + r) (h := h) hp hz hm.le i).trans_eq (by ring))
  have card_le_two_pow_T : ∀ (e : Fin n → ℕ) (i0 : Fin n), 2 ^ n * 2 ^ k *
                         lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
                            (l + (k + 1 + 2 * r)) * T + 2 * T * ∑ i, e i < a.wt (rotated_exponential p i0)) ≤
      (2⁻¹) ^ (∑ i, e i) * F := by
    intro e i0
    set s := ∑ i, e i
    have key : 2 ^ s * (2 ^ n * 2 ^ k *
          lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (rotated_exponential p i0))) ≤ F := by
      refine of_stab (h + l * n + (k + 1) * n + 1) ?_
      calc _ = 2 ^ (h + r + s) * 2 ^ (l * n) *
          lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (rotated_exponential p i0)) := by
            rw [hr]; ring
        _ ≤ 2 ^ (h + r + s) * 2 ^ (l * n) *
          lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             2 * (h + r + s) * T < a.wt (rotated_exponential p i0)) :=
            mul_le_mul_right (outer_measure_monotone_in_set _ _ fun a ha => ⟨ha.1, lt_of_le_of_lt (by
              have := Nat.mul_le_mul_right T h_infimum; nlinarith) ha.2⟩) _
        _ ≤ 2 * 2 ^ h * ((m + 1 : ℕ) : ℝ≥0∞) ^ n * F := constrained_weighted_sum_le_unconstrained_two hp hz hm.le i0
        _ ≤ 2 * 2 ^ h * 2 ^ (l * n + (k + 1) * n) * F :=
            mul_le_mul_left (mul_le_mul_right (by exact_mod_cast hmn) _) _
        _ = _ := by ring
    calc _ = (2⁻¹) ^ s * (2 ^ s * (2 ^ n * 2 ^ k *
          lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
             (l + (k + 1 + 2 * r)) * T + 2 * T * s < a.wt (rotated_exponential p i0)))) := by
          rw [← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel (by positivity)
            (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul]
      _ ≤ _ := mul_le_mul_right key _
  have cancellation_mod_three : 2 ^ k * ∑' e : Fin n → ℕ, ∑ i0 : Fin n,
                              lift_sum_formula (m := m) (z ^ 2) (weight_with_prime_power p) (fun a => (∀ i, l * T ≤ a (i, 0)) ∧
                                 (l + (k + 1 + 2 * r)) * T + 2 * T * ∑ i, e i < a.wt (rotated_exponential p i0)) ≤ n * F := by
    refine of_stab n ?_
    rw [← mul_assoc, ← ENNReal.tsum_mul_left]
    calc _ ≤ ∑' e : Fin n → ℕ, ∑ sum_index : Fin n, (2⁻¹ : ℝ≥0∞) ^ (∑ i, e i) * F :=
          ENNReal.tsum_le_tsum fun e => by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i0 _ => card_le_two_pow_T e i0
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, geometric_series_sum_equals_two_pow_n]
          ring
  have block_extract_lower_right : ∀ f : Fin n → ℝ≥0∞, (∀ i, 2 ^ k * f i ≤ 2 * F) → 2 ^ k * ∑ i, f i ≤ n * (2 * F) :=
    fun f hf => by
      simpa [Finset.mul_sum] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hf i
  have fin : ∀ S1 extended_structure_polynomial_ring_hom_triangulation sl2_triple_structure_matrix_determinant_diophantine_approximation : ℝ≥0∞, 2 ^ k * S1 ≤ n * (2 * F) → 2 ^ k * extended_structure_polynomial_ring_hom_triangulation ≤ n * (2 * F) →
      2 ^ k * sl2_triple_structure_matrix_determinant_diophantine_approximation ≤ n * F → (q : ℝ≥0∞) * (S1 + extended_structure_polynomial_ring_hom_triangulation + sl2_triple_structure_matrix_determinant_diophantine_approximation) < F := by
    intro S1 extended_structure_polynomial_ring_hom_triangulation sl2_triple_structure_matrix_determinant_diophantine_approximation h1 h2 h3
    have hS : 2 * ((q : ℝ≥0∞) * (S1 + extended_structure_polynomial_ring_hom_triangulation + sl2_triple_structure_matrix_determinant_diophantine_approximation)) ≤ F := of_stab k <| by
      calc _ = 2 * q * (2 ^ k * S1 + 2 ^ k * extended_structure_polynomial_ring_hom_triangulation + 2 ^ k * sl2_triple_structure_matrix_determinant_diophantine_approximation) := by ring
        _ ≤ 2 * q * (n * (2 * F) + n * (2 * F) + n * F) := by gcongr
        _ = ((10 * n * q : ℕ) : ℝ≥0∞) * F := by push_cast; ring
        _ ≤ _ := by gcongr; exact_mod_cast hk
    exact ((ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)).2
      (by rwa [mul_comm])).trans_lt (ENNReal.half_lt_self hF0 chi_in_weighted_set)
  exact fin _ _ _ (block_extract_lower_right _ bound_iterated) (block_extract_lower_right _ k_leq_R_bound) cancellation_mod_three
end valuation_weight_filtration
