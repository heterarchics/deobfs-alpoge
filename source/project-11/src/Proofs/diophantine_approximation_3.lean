import Proofs.diophantine_elimination
import Proofs.bounded_polynomial_enumeration

section

noncomputable section
namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.existence_of_bad_tuple
open MvPolynomial Finset

theorem schmidt_bogomolny_over_grid {k : ℕ} {P : MvPolynomial (Fin k) ℤ} (hP : P ≠ 0) (T : Finset ℚ)
    (hT : T.Nonempty) :
    #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T ≤ P.totalDegree * #T ^ k := by
  classical
  set Q : MvPolynomial (Fin k) ℚ := map (algebraMap ℤ ℚ) P with hQ
  have h_log_height_nonneg_2 : Q ≠ 0 := by
    intro h
    apply hP
    apply map_injective (algebraMap ℤ ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
    rw [← hQ, h, map_zero]
  have total_coeff_degree : Q.totalDegree ≤ P.totalDegree := Finset.sup_mono (support_map_subset _ _)
  have h_len_eq : ({t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} : Finset (Fin k → ℚ)) =
      {t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} := by
    refine Finset.filter_congr fun t _ => ?_
    rw [hQ, eval_map, aeval_def]
  rw [h_len_eq]
  have log_height_upper_bound_height_bounds_and_monotonicity := schwartz_zippel_totalDegree h_log_height_nonneg_2 T
  have h_t_pos_2 : (0 : ℚ≥0) < #T := by exact_mod_cast hT.card_pos
  have factorial_degree_bound : (0 : ℚ≥0) < (#T : ℚ≥0) ^ k := pow_pos h_t_pos_2 k
  rw [div_le_div_iff₀ factorial_degree_bound h_t_pos_2] at log_height_upper_bound_height_bounds_and_monotonicity
  have : (#{t ∈ Fintype.piFinset fun _ : Fin k => T | eval t Q = 0} * #T : ℚ≥0) ≤
      (P.totalDegree * #T ^ k : ℚ≥0) :=
    log_height_upper_bound_height_bounds_and_monotonicity.trans (by gcongr)
  exact_mod_cast this

theorem coeff_nat_abs_le_mv_polynomial_l1_norm {σ : Type} (P : MvPolynomial σ ℤ) (s : σ →₀ ℕ) :
    (P.coeff s).natAbs ≤ mv_polynomial_l1_norm_polynomial_l1_norm_height P := by
  unfold mv_polynomial_l1_norm_polynomial_l1_norm_height
  by_cases h : P.coeff s = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _)
      (MvPolynomial.mem_support_iff.mpr h)

def floor_exp_threshold (m E : ℕ) (J : ℝ) : ℤ := ⌊Real.exp (E * J / m)⌋

theorem exists_vanishing_poly {m E k : ℕ} {J : ℝ} (hm : 0 < m) {t : Fin k → ℚ}
    (h : diophantine_approximation_property_def m E J t) :
    ∃ P ∈ valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J), P ≠ 0 ∧ P.totalDegree ≤ E ∧ aeval
        t P = 0 := by
  obtain ⟨X, hX, nonvanishing_log_representation, H, h_alg_indep_apply, ⟨total_coeff_degree, l_ne_one⟩, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := h
  refine ⟨H, valuation_radical_condition.Choice.bounded_poly_membership_bounded_polynomial_enumeration total_coeff_degree fun s => ?_, h_alg_indep_apply, total_coeff_degree, house_zero_eq_zero_house_function_and_theta_polynomials⟩
  have h_log_height_nonneg_3 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have h_abs_m_eq : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : |H.coeff s| ≤ ((X ^ E : ℕ) : ℤ) := by
    have := (coeff_nat_abs_le_mv_polynomial_l1_norm H s).trans l_ne_one
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hcR : ((|H.coeff s| : ℤ) : ℝ) ≤ (X : ℝ) ^ E := by exact_mod_cast hc
  have h_log_x_ge_one : Real.log X ≤ J / m := by
    rw [le_div_iff₀ h_abs_m_eq]
    linarith
  have hXE : (X : ℝ) ^ E ≤ Real.exp (E * J / m) := by
    calc (X : ℝ) ^ E = Real.exp (E * Real.log X) := by rw [Real.exp_nat_mul, Real.exp_log h_log_height_nonneg_3]
      _ ≤ Real.exp (E * (J / m)) := Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left h_log_x_ge_one (Nat.cast_nonneg _))
      _ = Real.exp (E * J / m) := by rw [mul_div_assoc]
  unfold floor_exp_threshold
  rw [Int.le_floor]
  exact hcR.trans hXE

theorem choice_set_cardinality_bound {m E k : ℕ} {J : ℝ} (left_kernel_of_one_minus_eps : 0 ≤ J) :
    (#(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) : ℝ) ≤
        3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by
  have hnn : 0 ≤ (E : ℝ) * J / m := div_nonneg (mul_nonneg (Nat.cast_nonneg _) left_kernel_of_one_minus_eps)
      (Nat.cast_nonneg _)
  have hH : 1 ≤ Real.exp (E * J / m) := Real.one_le_exp hnn
  have house_pow_le_pow_house : Real.exp (E * J / m) ^ ((E + 1) ^ k) = Real.exp ((E + 1) ^ k * E * J / m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hB0 : 0 ≤ floor_exp_threshold m E J := Int.floor_nonneg.2 (by linarith)
  have b_lt_h : ((floor_exp_threshold m E J : ℤ) : ℝ) ≤ Real.exp (E * J / m) := Int.floor_le _
  have h_card_icc : (#(Icc (-floor_exp_threshold m E J) (floor_exp_threshold m E J)) : ℝ) ≤ 3 * Real.exp (E * J / m) := by
    have h1 := Int.card_Icc_of_le (a := -floor_exp_threshold m E J) (b := floor_exp_threshold m E J) (by linarith)
    have h2 : (#(Icc (-floor_exp_threshold m E J) (floor_exp_threshold m E J)) : ℝ) =
        (((floor_exp_threshold m E J + 1 - -floor_exp_threshold m E J : ℤ)) : ℝ) := by
      rw [← h1]; norm_cast
    rw [h2]; push_cast; linarith
  calc (#(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) : ℝ)
      ≤ ((#(Icc (-floor_exp_threshold m E J) (floor_exp_threshold m E J)) ^ ((E + 1) ^ k) : ℕ) : ℝ) := by
        exact_mod_cast valuation_radical_condition.Choice.bounded_poly_set_card_bound k E _
    _ = (#(Icc (-floor_exp_threshold m E J) (floor_exp_threshold m E J)) : ℝ) ^ ((E + 1) ^ k) := by push_cast; rfl
    _ ≤ (3 * Real.exp (E * J / m)) ^ ((E + 1) ^ k) := by gcongr
    _ = 3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [mul_pow, house_pow_le_pow_house]

theorem choice_set_times_E_lt_exp {a k E m : ℕ} {J : ℝ} (ha : 0 < a)
    (tau_eval_bound : 4 * a * (E + 2) ^ (k + 1) = m)
    (left_kernel_of_one_minus_eps : (m : ℝ) ≤ J) : (#(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) : ℝ) * E <
                                  Real.exp (J / a) := by
  have h_ceil_bound_2 : (0 : ℝ) < a := by exact_mod_cast ha
  have h_m_eq_product : (m : ℝ) = 4 * a * ((E : ℝ) + 2) ^ (k + 1) := by rw [← tau_eval_bound]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ ((E : ℝ) + 2) ^ (k + 1) :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg E : (0 : ℝ) ≤ E)])
  have h_abs_m_eq : (0 : ℝ) < m := by rw [h_m_eq_product]; positivity
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  have hL : ((E : ℝ) + 2) ^ (k + 1) ≤ J / (4 * a) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h_mul_ne_zero : ((E : ℝ) + 1) ^ k * E ≤ ((E : ℝ) + 2) ^ (k + 1) := by
    rw [pow_succ]
    have h1 : ((E : ℝ) + 1) ^ k ≤ ((E : ℝ) + 2) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    exact mul_le_mul h1 (by linarith) (Nat.cast_nonneg _) (by positivity)
  have exp_nilpotent_intertiner : ((E : ℝ) + 1) ^ k * E * J / m ≤ J / (4 * a) := by
    calc ((E : ℝ) + 1) ^ k * E * J / m ≤ ((E : ℝ) + 2) ^ (k + 1) * J / m := by
          rw [div_le_div_iff_of_pos_right h_abs_m_eq]
          exact mul_le_mul_of_nonneg_right h_mul_ne_zero j_squared_eq_neg_one
      _ = J / (4 * a) := by
          rw [h_m_eq_product]
          field_simp
  have height_product_bound_height_invariance_and_dependence := choice_set_cardinality_bound (m := m) (E := E) (k := k) j_squared_eq_neg_one
  have hcast : ((((E + 1) ^ k : ℕ)) : ℝ) = ((E : ℝ) + 1) ^ k := by push_cast; ring
  have lie_adj_intertwining : (E : ℝ) ≤ 3 ^ E := by exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 3)).le
  have logHeight_nat_bound : E + (E + 1) ^ k ≤ (E + 2) ^ (k + 1) := by
    have h1 : (E + 1) ^ k ≤ (E + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have h2 : 1 ≤ (E + 1) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  have h_approx_const_eq : (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
    calc (3 : ℝ) ^ (E + (E + 1) ^ k) ≤ 3 ^ ((E + 2) ^ (k + 1)) :=
          pow_le_pow_right₀ (by norm_num) logHeight_nat_bound
      _ ≤ Real.exp 2 ^ ((E + 2) ^ (k + 1)) := pow_le_pow_left₀ (by norm_num) h3 _
      _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          push_cast
          ring
  have h_house_bound : 4 * (J / (4 * a)) = J / a := by field_simp
  calc (#(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) : ℝ) * E
      ≤ (3 ^ ((E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m)) * 3 ^ E :=
        mul_le_mul height_product_bound_height_invariance_and_dependence lie_adj_intertwining (Nat.cast_nonneg _) (by positivity)
    _ = 3 ^ (E + (E + 1) ^ k) * Real.exp ((E + 1) ^ k * E * J / m) := by rw [pow_add]; ring
    _ ≤ Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1)) * Real.exp (J / (4 * a)) := by
        refine mul_le_mul h_approx_const_eq (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (Real.exp_pos _).le
        exact_mod_cast exp_nilpotent_intertiner
    _ = Real.exp (2 * ((E : ℝ) + 2) ^ (k + 1) + J / (4 * a)) := by rw [Real.exp_add]
    _ < Real.exp (J / a) := by
        rw [Real.exp_lt_exp, ← h_house_bound]
        linarith

theorem bounded_point_existence {a k E m : ℕ} {J : ℝ} {T : Finset ℚ} (ha : 0 < a)
    (tau_eval_bound : 4 * a * (E + 2) ^ (k + 1) = m)
    (left_kernel_of_one_minus_eps : (m : ℝ) ≤ J) (hT : Real.exp (J / a) ≤ #T) :
    ∃ t : Fin k → ℚ, (∀ j, t j ∈ T) ∧ ¬ diophantine_approximation_property_def m E J t := by
  classical
  have hm0 : 0 < m := by rw [← tau_eval_bound]; positivity
  let Qs : Finset (MvPolynomial (Fin k) ℤ) :=
    (valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)).filter
        fun P => P ≠ 0 ∧ P.totalDegree ≤ E
  let submodule_bound_def : Finset (Fin k → ℚ) := Qs.biUnion fun P =>
      {t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}
  have h_t_pos_2 : 0 < #T := by
    have : (0 : ℝ) < #T := lt_of_lt_of_le (Real.exp_pos _) hT
    exact_mod_cast this
  have type_nonempty : T.Nonempty := card_pos.1 h_t_pos_2
  have log_bound := (choice_set_times_E_lt_exp ha tau_eval_bound left_kernel_of_one_minus_eps).trans_le hT
  have logHeight_nat_bound : #(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) * E < #T :=
      by exact_mod_cast log_bound
  have volume_zero : #submodule_bound_def * #T ≤ #(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) * E * #T ^ k :=
      by
    calc #submodule_bound_def * #T ≤ (∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0}) * #T :=
          Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ P ∈ Qs, #{t ∈ Fintype.piFinset fun _ : Fin k => T | aeval t P = 0} * #T := sum_mul _ _ _
      _ ≤ ∑ P ∈ Qs, E * #T ^ k := sum_le_sum fun P hP => by
          obtain ⟨-, h0, hd⟩ := mem_filter.1 hP
          exact (schmidt_bogomolny_over_grid h0 T type_nonempty).trans (Nat.mul_le_mul_right _ hd)
      _ = #Qs * (E * #T ^ k) := by rw [sum_const, smul_eq_mul]
      _ ≤ #(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) * (E * #T ^ k) :=
          Nat.mul_le_mul_right _ (card_filter_le _ _)
      _ = #(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) * E * #T ^ k := by ring
  have factorial_degree_bound : 0 < #T ^ k := pow_pos h_t_pos_2 k
  have hlt : #submodule_bound_def < #T ^ k := by
    by_contra hc
    rw [not_lt] at hc
    have h1 : #T ^ k * #T ≤ #submodule_bound_def * #T := Nat.mul_le_mul_right _ hc
    have h2 : #(valuation_radical_condition.Choice.bounded_poly_set_bounded_polynomial_enumeration k E (floor_exp_threshold m E J)) * E * #T ^ k < #T * #T ^
        k :=
        Nat.mul_lt_mul_of_pos_right logHeight_nat_bound factorial_degree_bound
    nlinarith
  obtain ⟨t, ht, h_teichmuller_zero⟩ := exists_mem_notMem_of_card_lt_card (s := submodule_bound_def)
      (t := Fintype.piFinset fun _ : Fin k => T)
    (by rw [Fintype.card_piFinset_const]; exact hlt)
  refine ⟨t, fun j => Fintype.mem_piFinset.1 ht j, fun h => h_teichmuller_zero ?_⟩
  obtain ⟨P, h_poly_vanishing, hP0, h_divides, hPz⟩ := exists_vanishing_poly hm0 h
  exact mem_biUnion.2 ⟨P, mem_filter.2 ⟨h_poly_vanishing, hP0, h_divides⟩, mem_filter.2 ⟨ht, hPz⟩⟩

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds.existence_of_bad_tuple

namespace multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds

theorem main_2 : existence_of_bad_tuple := by
  intro a k E J T ha left_kernel_of_one_minus_eps hT
  exact existence_of_bad_tuple.bounded_point_existence ha rfl left_kernel_of_one_minus_eps hT

end multivariate_polynomial_homogeneous.minimal_poly_height_bounds.tower_data_probabilistic_independence_bounds
