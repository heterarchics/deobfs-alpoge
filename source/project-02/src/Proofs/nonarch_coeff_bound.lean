import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

theorem nonarchimedean_coeff_bound_of_product (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) (T : Finset ℕ) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : dual_algebraic_closure_Q))).coeff j) ≤ 1 := by
  have hA : ∀ a : ℕ, v (a : dual_algebraic_closure_Q) ≤ 1 := fun a =>
    IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) frame_derivative_formula
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    rw [Finset.prod_insert ha, mul_comm]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg]
      exact (mul_le_mul (ih 0) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (frame_derivative_formula _ _).trans (max_le (ih j) ?_)
      rw [AbsoluteValue.map_neg, map_mul]
      exact (mul_le_mul (ih (j + 1)) (hA a) (v.nonneg _) zero_le_one).trans (by norm_num)

theorem coeff_bound_trivial_absolute_value (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : ∀ j : ℕ, v j = j) (N : ℕ)
    (T : Finset ℕ) (hT : ∀ m ∈ T, m ≤ N) :
    ∀ j, v ((∏ m ∈ T, (X - C (m : dual_algebraic_closure_Q))).coeff j) ≤ ((N : ℝ) + 1) ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    intro j
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert a T ha ih =>
    intro j
    have ih' := ih (fun m hm => hT m (Finset.mem_insert_of_mem hm))
    have haN : (a : ℝ) ≤ N := by exact_mod_cast hT a (Finset.mem_insert_self a T)
    have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ T.card := by positivity
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha, pow_succ]
    cases j with
    | zero =>
      rw [mul_coeff_zero]
      simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, map_mul, AbsoluteValue.map_neg,
        frame_derivative_formula]
      exact mul_le_mul (ih' 0) (by linarith) (by positivity) h0
    | succ j =>
      rw [coeff_mul_X_sub_C, sub_eq_add_neg]
      refine (v.add_le _ _).trans ?_
      rw [AbsoluteValue.map_neg, map_mul, frame_derivative_formula]
      have h1 := ih' j
      have h2 := mul_le_mul (ih' (j + 1)) haN (by positivity) h0
      nlinarith

theorem factorial_value_bound (v : AbsoluteValue dual_algebraic_closure_Q ℝ) (frame_derivative_formula : IsNonarchimedean v) {N k : ℕ}
    (hk : 0 < k) (transition_bound : k ≤ N) : v (N.factorial : dual_algebraic_closure_Q) ≤ v (k : dual_algebraic_closure_Q) := by
  obtain ⟨r, hr⟩ := Nat.dvd_factorial hk transition_bound
  rw [hr, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.nonneg _)
    (IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) frame_derivative_formula)

theorem difference_value_realization (v : AbsoluteValue dual_algebraic_closure_Q ℝ) {N l m : ℕ} (hl : l ≤ N) (hm : m ≤ N)
    (hlm : l ≠ m) : ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ v ((l : dual_algebraic_closure_Q) - m) = v (k : dual_algebraic_closure_Q) := by
  rcases le_total m l with h | h
  · refine ⟨l - m, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h]
  · refine ⟨m - l, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h, ← AbsoluteValue.map_neg, neg_sub]

theorem bounded_eval_degree_bound_result : theorem_type_3_bounded_eval_degree := by
  intro v p c e N Λ t he hΛ total_coeff_degree
  set q : dual_algebraic_closure_Q[X] := (taylor c p).comp (C e * X) with hq_def
  have hqc : ∀ j, q.coeff j = (taylor c p).coeff j * e ^ j := fun j => comp_C_mul_X_coeff
  have h_approx_4 : ∀ l : ℕ, q.eval (l : dual_algebraic_closure_Q) = p.eval (c + l * e) := by
    intro l
    rw [hq_def, eval_comp, eval_mul, eval_C, eval_X, taylor_eval]
    ring_nf
  have h_fourth_component_3 : q.degree < Λ.card := by
    have h1 : q.natDegree ≤ p.natDegree := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_taylor, natDegree_C_mul_X e he, mul_one]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast h1.trans_lt total_coeff_degree)
  have hinj : Set.InjOn (fun l : ℕ => (l : dual_algebraic_closure_Q)) (Λ : Set ℕ) :=
    fun a _ b _ h => Nat.cast_injective h
  have hq := Lagrange.eq_interpolate (v := fun l : ℕ => (l : dual_algebraic_closure_Q)) hinj h_fourth_component_3
  rw [Lagrange.interpolate_apply] at hq
  have hcoeff : ∀ j, q.coeff j = ∑ l ∈ Λ, q.eval (l : dual_algebraic_closure_Q) *
      (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m))⁻¹ * (∏ m ∈ Λ.erase l, (X - C (m : dual_algebraic_closure_Q))).coeff j := by
    intro j
    conv_lhs => rw [hq]
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Lagrange.basis, Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod,
      ← mul_assoc, ← C_mul, coeff_C_mul, Finset.prod_inv_distrib]
  have height_one_integral_cond : ∀ j, v ((taylor c p).coeff j) * v e ^ j = v (q.coeff j) := by
    intro j; rw [hqc, map_mul, map_pow]
  have kernel_nonzero : Λ.Nonempty := Finset.card_pos.mp (by omega)
  have hcard : Λ.card ≤ N + 1 := by
    calc Λ.card ≤ (Finset.range (N + 1)).card :=
          Finset.card_le_card fun l hl => Finset.mem_range.mpr (Nat.lt_succ_of_le (hΛ l hl).1)
      _ = N + 1 := Finset.card_range _
  have h_antidiag_card_bound : ∀ l ∈ Λ, (Λ.erase l).card ≤ N := by
    intro l hl; rw [Finset.card_erase_of_mem hl]; omega
  have hmem : ∀ l ∈ Λ, ∀ m ∈ Λ.erase l, m ≤ N ∧ m ≠ l := fun l _ m hm =>
    ⟨(hΛ m (Finset.mem_of_mem_erase hm)).1, Finset.ne_of_mem_erase hm⟩
  have height_of_finite_family_nonneg : 0 ≤ t := by
    obtain ⟨l, hl⟩ := kernel_nonzero
    exact (v.nonneg _).trans (hΛ l hl).2
  constructor
  · intro frame_derivative_formula
    have rational_in_zmultiples_implies_zero : 0 < v (N.factorial : dual_algebraic_closure_Q) :=
      v.pos (by exact_mod_cast (Nat.factorial_pos N).ne')
    have hf1 : v (N.factorial : dual_algebraic_closure_Q) ≤ 1 :=
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) frame_derivative_formula
    have hpos : 0 < v (N.factorial : dual_algebraic_closure_Q) ^ N := pow_pos rational_in_zmultiples_implies_zero N
    have log_height_bound : ∀ j, ∀ l ∈ Λ, v (N.factorial : dual_algebraic_closure_Q) ^ N * v (q.eval (l : dual_algebraic_closure_Q) *
        (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : dual_algebraic_closure_Q))).coeff j) ≤ t := by
      intro j l hl
      have hD : v (N.factorial : dual_algebraic_closure_Q) ^ N ≤ v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)) := by
        rw [map_prod]
        calc v (N.factorial : dual_algebraic_closure_Q) ^ N ≤ v (N.factorial : dual_algebraic_closure_Q) ^ (Λ.erase l).card :=
              pow_le_pow_of_le_one rational_in_zmultiples_implies_zero.le hf1 (h_antidiag_card_bound l hl)
          _ = ∏ m ∈ Λ.erase l, v (N.factorial : dual_algebraic_closure_Q) := (Finset.prod_const _).symm
          _ ≤ ∏ m ∈ Λ.erase l, v ((l : dual_algebraic_closure_Q) - m) := by
            refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) fun m hm => ?_
            obtain ⟨k, transition_matrix_existence, transition_bound, hk⟩ :=
              difference_value_realization v (hΛ l hl).1 (hmem l hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk]; exact factorial_value_bound v frame_derivative_formula transition_matrix_existence transition_bound
      have discriminant_pos : 0 < v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)) := hpos.trans_le hD
      rw [map_mul, map_mul, map_inv₀, h_approx_4]
      have hc := nonarchimedean_coeff_bound_of_product v frame_derivative_formula (Λ.erase l) j
      have hp := (hΛ l hl).2
      have gauss_valuation_on_polynomials : v (N.factorial : dual_algebraic_closure_Q) ^ N * (v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)))⁻¹ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one discriminant_pos]; exact hD
      calc v (N.factorial : dual_algebraic_closure_Q) ^ N * (v (p.eval (c + l * e)) *
            (v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : dual_algebraic_closure_Q))).coeff j))
          = (v (N.factorial : dual_algebraic_closure_Q) ^ N * (v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)))⁻¹) *
              v (p.eval (c + l * e)) * v ((∏ m ∈ Λ.erase l, (X - C (m : dual_algebraic_closure_Q))).coeff j) := by ring
        _ ≤ 1 * t * 1 := by
          gcongr
        _ = t := by ring
    have hle : val_ev_dominated_by_const v p c (v e) ≤ t / v (N.factorial : dual_algebraic_closure_Q) ^ N := by
      refine ciSup_le fun j => ?_
      rw [height_one_integral_cond, le_div_iff₀ hpos, mul_comm, hcoeff]
      obtain ⟨l, hl, hb⟩ := IsNonarchimedean.finset_image_add_of_nonempty
        (fun l : ℕ => q.eval (l : dual_algebraic_closure_Q) * (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : dual_algebraic_closure_Q))).coeff j) frame_derivative_formula kernel_nonzero
      exact (mul_le_mul_of_nonneg_left hb hpos.le).trans (log_height_bound j l hl)
    rw [le_div_iff₀ hpos] at hle
    linarith
  · intro frame_derivative_formula
    have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
    have log_height_bound : ∀ j, ∀ l ∈ Λ, v (q.eval (l : dual_algebraic_closure_Q) * (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m))⁻¹ *
          (∏ m ∈ Λ.erase l, (X - C (m : dual_algebraic_closure_Q))).coeff j) ≤ t * ((N : ℝ) + 1) ^ N := by
      intro j l hl
      have hD : 1 ≤ v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)) := by
        rw [map_prod]
        calc (1 : ℝ) = ∏ m ∈ Λ.erase l, (1 : ℝ) := by simp
          _ ≤ _ := by
            refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun m hm => ?_
            obtain ⟨k, transition_matrix_existence, transition_bound, hk⟩ :=
              difference_value_realization v (hΛ l hl).1 (hmem l            hl m hm).1 (hmem l hl m hm).2.symm
            rw [hk, frame_derivative_formula]; exact_mod_cast transition_matrix_existence
      have hc := (coeff_bound_trivial_absolute_value v frame_derivative_formula N (Λ.erase l) (fun m hm => (hmem l hl m hm).1) j).trans
        (pow_le_pow_right₀ hN1 (h_antidiag_card_bound l hl))
      rw [map_mul, map_mul, map_inv₀, h_approx_4]
      have hp := (hΛ l hl).2
      have hinv : (v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD
      calc v (p.eval (c + l * e)) * (v (∏ m ∈ Λ.erase l, ((l : dual_algebraic_closure_Q) - m)))⁻¹ *
              v ((∏ m ∈ Λ.erase l, (X - C (m : dual_algebraic_closure_Q))).coeff j)
          ≤ t * 1 * ((N : ℝ) + 1) ^ N := by
            gcongr
        _ = t * ((N : ℝ) + 1) ^ N := by ring
    refine ciSup_le fun j => ?_
    rw [height_one_integral_cond, hcoeff]
    refine (v.sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (log_height_bound j)).trans ?_
    rw [nsmul_eq_mul, pow_succ]
    have : (Λ.card : ℝ) ≤ N + 1 := by exact_mod_cast hcard
    have h0 : 0 ≤ t * ((N : ℝ) + 1) ^ N := by positivity
    nlinarith

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
