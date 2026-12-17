module
public import Proofs.norm_height_bound_steps
public import Proofs.fast_growing_iterate_bounds

public section
noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.witt_vector_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

theorem valuation_nonneg_witt_vector_weight_filtration (m : ℤ) : 0 ≤ negation_vector m :=
  Real.log_nonneg (le_max_left _ _)

theorem eq_log_abs_witt_vector_height_bounds_2 {m : ℤ} (hm : m ≠ 0) : negation_vector m = Real.log |(m : ℝ)| := by
  rw [negation_vector, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

theorem mul_pow_additivity {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (a e : ℕ) :
    negation_vector (m ^ a * n ^ e) = a * negation_vector m + e * negation_vector n := by
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  rw [eq_log_abs_witt_vector_height_bounds_2 (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)), eq_log_abs_witt_vector_height_bounds_2 hm,
    eq_log_abs_witt_vector_height_bounds_2 hn]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hm') (pow_ne_zero _ hn'),
    Real.log_pow, Real.log_pow]

theorem p_adic_val_pow {m : ℤ} (hm : m ≠ 0) (n : ℕ) : negation_vector (m ^ n) = n * negation_vector m := by
  simpa using mul_pow_additivity hm one_ne_zero n 0

theorem log_bound_on_coefficients {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (hP : bounded_height_number_field_structure b P) (m : σ →₀ ℕ) :
    negation_vector (P.coeff m) ≤ b := by
  have habs : (P.coeff m).natAbs ≤ 2 ^ b := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hP.2
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      positivity
  have hle : max 1 |((P.coeff m : ℤ) : ℝ)| ≤ 2 ^ b := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast habs
  calc negation_vector (P.coeff m) ≤ Real.log (2 ^ b) := Real.log_le_log (by positivity) hle
    _ = b * Real.log 2 := Real.log_pow _ _
    _ ≤ b * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
    _ = b := mul_one _

theorem iterated_growth_bound_witt_vector_height_bounds_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {g d t a e k g_image_finset bs B mul_W_is_zero N : ℕ} (hg : 1 ≤ g)
    (hd : d ≤ g) (ht : t ≤ G g) (ha : a = g * (d * t * g + 1)) (h_div_le : e + k ≤ G (g + a))
    (hgs : g_image_finset = d + a + e + k + g) (hbs : bs = G g + g + a + e + 2) (hB : B = d * (G g * g))
    (local_witness : mul_W_is_zero = G g_image_finset + g + 2 + bs + 2 * B + a * g + e * B)
    (hN : N ≤ d + (g + 3) + (g + 2) + 2 + 1 + mul_W_is_zero) : G N * bs ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, reduce_polynomial_identity_to_S, -⟩ := growth_hierarchy_axioms_holds G hG
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g :=
    fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x + y ≤ G^[i + 1] g :=
    fun hx hy => (reduce_polynomial_identity_to_S _ _ _ _ hx hy).1
  have mul : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x * y ≤ G^[i + 1] g :=
    fun hx hy => (reduce_polynomial_identity_to_S _ _ _ _ hx hy).2.1
  have app : ∀ {x i : ℕ}, x ≤ G^[i] g → G x ≤ G^[i + 1] g :=
    fun hx => (reduce_polynomial_identity_to_S _ _ _ _ hx hx).2.2.2.2.2
  have h0 : g ≤ G^[0] g := le_rfl
  have moller_character_formula : d ≤ G^[0] g := hd
  have one : 1 ≤ G^[0] g := hg
  have two : 2 ≤ G^[1] g := add one one
  have h_thousand_le : G g ≤ G^[1] g := app h0
  have hdt : d * t ≤ G^[2] g := mul (up moller_character_formula zero_le_one) (ht.trans h_thousand_le)
  have h_iterate_bound_34 : d * t * g + 1 ≤ G^[4] g :=
    add (mul hdt (up h0 (by norm_num))) (up one (by norm_num))
  have h_entropy_bound_7 : a ≤ G^[5] g := ha ▸ mul (up h0 (by norm_num)) h_iterate_bound_34
  have h7 : G (g + a) ≤ G^[7] g := app (add (up h0 (by norm_num)) h_entropy_bound_7)
  have he : e ≤ G^[7] g := ((Nat.le_add_right e k).trans h_div_le).trans h7
  have hk : k ≤ G^[7] g := ((Nat.le_add_left k e).trans h_div_le).trans h7
  have hda : d + a ≤ G^[8] g := add (up moller_character_formula (by norm_num)) (up h_entropy_bound_7 (by norm_num))
  have h_sum_bound_5 : d + a + e ≤ G^[9] g := add hda (up he (by norm_num))
  have h_sum_le_iterate_2 : d + a + e + k ≤ G^[10] g := add h_sum_bound_5 (up hk (by norm_num))
  have hgs' : G g_image_finset ≤ G^[12] g := hgs ▸ app (add h_sum_le_iterate_2 (up h0 (by norm_num)))
  have g_plus_a_le_iter : G g + g + a ≤ G^[6] g :=
    add (up (add h_thousand_le (up h0 (by norm_num))) (by norm_num)) (up h_entropy_bound_7 (by norm_num))
  have h_bs_prop : bs ≤ G^[9] g :=
    hbs ▸ add (add (up g_plus_a_le_iter (by norm_num)) (up he (by norm_num))) (up two (by norm_num))
  have hB' : B ≤ G^[3] g := hB ▸ mul (up moller_character_formula (by norm_num)) (mul h_thousand_le (up h0 (by norm_num)))
  have h_growth_bound_16 : G g_image_finset + g ≤ G^[13] g := add hgs' (up h0 (by norm_num))
  have h_ineq_6 : G g_image_finset + g + 2 ≤ G^[14] g := add (up h_growth_bound_16 le_rfl) (up two (by norm_num))
  have iterates_bound : G g_image_finset + g + 2 + bs ≤ G^[15] g := add h_ineq_6 (up h_bs_prop (by norm_num))
  have h_sum_component : G g_image_finset + g + 2 + bs + 2 * B ≤ G^[16] g :=
    add iterates_bound (up (mul (up two (by norm_num)) hB') (by norm_num))
  have h_log_bound_28 : G g_image_finset + g + 2 + bs + 2 * B + a * g ≤ G^[17] g :=
    add h_sum_component (up (mul h_entropy_bound_7 (up h0 (by norm_num))) (by norm_num))
  have h_mul_w_le_iterate : mul_W_is_zero ≤ G^[18] g := local_witness ▸ add h_log_bound_28 (up (mul he (up hB' (by norm_num))) (by norm_num))
  have three : 3 ≤ G^[2] g := add two (up one (by norm_num))
  have degree_triple : g + 3 ≤ G^[3] g := add (up h0 (by norm_num)) three
  have shift_two_2 : g + 2 ≤ G^[2] g := add (up h0 (by norm_num)) two
  have square_cubic_bound : d + (g + 3) ≤ G^[4] g := add (up moller_character_formula (by norm_num)) degree_triple
  have triple_product_cubic_bound : d + (g + 3) + (g + 2) ≤ G^[5] g := add square_cubic_bound (up shift_two_2 (by norm_num))
  have product_bound_cubic_analytic_iteration_bounds : d + (g + 3) + (g + 2) + 2 ≤ G^[6] g := add triple_product_cubic_bound (up two (by norm_num))
  have main_hypotheses_chain_one : d + (g + 3) + (g + 2) + 2 + 1 ≤ G^[7] g := add product_bound_cubic_analytic_iteration_bounds (up one (by norm_num))
  have hN' : N ≤ G^[19] g := hN.trans (add (up main_hypotheses_chain_one (by norm_num)) h_mul_w_le_iterate)
  exact (mul (app hN') (up h_bs_prop (by norm_num))).trans (hmono _ _ _ _ (by norm_num) le_rfl)

theorem real_inequality_bound_witt_vector_height_bounds_2 {a d t g e mul_W_is_zero : ℕ} {J γ filtration_conjugation_approximation single_solver_property : ℝ} (ha : a = g * (d * t * g + 1))
    (hg : 0 < g) (local_witness : 1 ≤ mul_W_is_zero) (left_kernel_of_one_minus_eps : 0 < J) (hx : (d * γ + 1 / g) * J ≤ filtration_conjugation_approximation) :
    (d * (a * γ + t * g + e * (single_solver_property / J)) + 1 / mul_W_is_zero) * J ≤ a * filtration_conjugation_approximation + e * (d * single_solver_property) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h_mul_w_le_iterate : (1 : ℝ) ≤ mul_W_is_zero := by exact_mod_cast local_witness
  have h_sum_le_tower : (a : ℝ) * (1 / g) = d * t * g + 1 := by
    rw [ha]
    push_cast
    field_simp
  have h_extend_scalars_2 : (d : ℝ) * (e * (single_solver_property / J)) * J = e * (d * single_solver_property) := by
    field_simp
  have hW : 1 / (mul_W_is_zero : ℝ) * J ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hax := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  nlinarith

theorem positivity_chain {diophantine_bounded_span bs G' ρ J discr_log_bound_height_bound_monomial_system : ℝ} (hρ : 1 ≤ diophantine_bounded_span * ρ) (g_le_n : 1 ≤ diophantine_bounded_span) (hbs : 1 ≤ bs)
    (h : diophantine_bounded_span * bs ≤ G') (h_log_d_le_e : 1 ≤ discr_log_bound_height_bound_monomial_system) (left_kernel_of_one_minus_eps : G' * discr_log_bound_height_bound_monomial_system ≤ J) :
    0 < ρ ∧ 1 ≤ J ∧ discr_log_bound_height_bound_monomial_system ≤ ρ * J ∧ bs ≤ ρ * J := by
  have h_delta_bound_3 : 0 < ρ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans g_le_n) (not_lt.mp hn)]
  have h_sub_equiv_mapped_2 : diophantine_bounded_span ≤ G' := (le_mul_of_one_le_right (zero_le_one.trans g_le_n) hbs).trans h
  have hG' : 1 ≤ G' := g_le_n.trans h_sub_equiv_mapped_2
  refine ⟨h_delta_bound_3, (one_le_mul_of_one_le_of_one_le hG' h_log_d_le_e).trans left_kernel_of_one_minus_eps, ?_, ?_⟩
  · calc discr_log_bound_height_bound_monomial_system ≤ discr_log_bound_height_bound_monomial_system * (diophantine_bounded_span * ρ) := le_mul_of_one_le_right (zero_le_one.trans h_log_d_le_e) hρ
      _ = diophantine_bounded_span * discr_log_bound_height_bound_monomial_system * ρ := by ring
      _ ≤ G' * discr_log_bound_height_bound_monomial_system * ρ := by gcongr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _
  · calc bs ≤ bs * (diophantine_bounded_span * ρ) := le_mul_of_one_le_right (zero_le_one.trans hbs) hρ
      _ = diophantine_bounded_span * bs * ρ := by ring
      _ ≤ G' * ρ := by gcongr
      _ ≤ G' * discr_log_bound_height_bound_monomial_system * ρ := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hG') h_log_d_le_e
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding.witt_vector_height_bounds
