import Proofs.multivar_poly_construction
set_option autoImplicit false

attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness

namespace parametrization_bound_main_framework.diophantine_log_height_bounds
open MvPolynomial Height Matrix
open E291425 (dual_algebraic_closure_Q)
noncomputable section

theorem log_height_pair_eq_logHeight1 (x : ℚ) : height_chain_conjectures.log_house ![1, x] = logHeight₁ x := by
  rw [height_chain_conjectures.log_house, Module.finrank_self, Nat.cast_one, div_one, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem log_height_vector_eq_logHeight {κ : Type} [Fintype κ] (x : κ → ℚ) : height_chain_conjectures.log_house x = logHeight x := by
  rw [height_chain_conjectures.log_house, Module.finrank_self, Nat.cast_one, div_one]

theorem logHeight_nat_bound (n : ℕ) : logHeight₁ (n : ℚ) ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [logHeight₁_zero]
  · haveI : NeZero n := ⟨hn.ne'⟩
    rw [Rat.logHeight₁_natCast]
    exact Real.log_le_self (Nat.cast_nonneg n)

theorem hint (k : ℤ) : logHeight₁ (k : ℚ) ≤ k.natAbs := by
  have e2 : logHeight₁ (k : ℚ) = logHeight₁ |(k : ℚ)| := by
    rcases abs_choice (k : ℚ) with h | h <;> rw [h]
    rw [logHeight₁_neg]
  have phi_preserves_sum_condition : |(k : ℚ)| = ((k.natAbs : ℕ) : ℚ) := by simp
  rw [e2, phi_preserves_sum_condition]
  exact logHeight_nat_bound _

theorem quadratic_times_pow_two_le_T6 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ hilbert_function_degree_bounds.T 6 g := by
  have a0 : hilbert_function_degree_bounds.Le 0 (hilbert_function_degree_bounds.T 0 g) g := hilbert_function_degree_bounds.Le.le_of_le_R (hilbert_function_degree_bounds.shifted_iterate_le_self 0 g)
  have h2 : hilbert_function_degree_bounds.Le 2 (hilbert_function_degree_bounds.T 0 g) (2 + g * g) := (hilbert_function_degree_bounds.Le.le_of_le_default (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : hilbert_function_degree_bounds.Le 2 (hilbert_function_degree_bounds.T 0 g) (2 ^ g) := (hilbert_function_degree_bounds.Le.le_of_le_default (j := 0) (a := 2)).pow a0
  exact hilbert_function_degree_bounds.T_inequality_via_sum_indices 3 0 (h2.mul h3)

theorem double_n_squared_le_T10 (n : ℕ) : 2 * n * n ≤ hilbert_function_degree_bounds.T 10 n := by
  have a0 : hilbert_function_degree_bounds.Le 0 (hilbert_function_degree_bounds.T 0 n) n := hilbert_function_degree_bounds.Le.le_of_le_R (hilbert_function_degree_bounds.shifted_iterate_le_self 0 n)
  have h1 : hilbert_function_degree_bounds.Le 1 (hilbert_function_degree_bounds.T 0 n) (2 * n) := (hilbert_function_degree_bounds.Le.le_of_le_default (j := 0) (a := 2)).mul a0
  exact hilbert_function_degree_bounds.T_inequality_via_sum_indices 2 0 (h1.mul (a0.mono (k := 1)))

theorem logHeight_le_sum_logHeight1 {κ : Type} [Fintype κ] (x : κ → ℚ) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → ℚ := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := ℚ) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem ev_field_point_unit (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → ℚ) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : bounded_height_framework_2.V.primcodable_structure.bounded_height_number_field_conditions g R) (hU : 1 ≤ U) (hc : parametrization_bound_main_framework.M.ge_pow_two U c) :
    height_chain_conjectures.log_house ![1, aeval c R] ≤ (hilbert_function_degree_bounds.T 6 g : ℕ) * U := by
  classical
  obtain ⟨total_coeff_degree, hsum⟩ := hR
  have h_bound_54 : (0 : ℝ) ≤ U := by linarith
  have hc' : ∀ i, logHeight₁ (c i) ≤ U := fun i => by rw [← log_height_pair_eq_logHeight1]; exact hc i
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have log_height_bound_2 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : ℚ) * ∏ i, c i ^ a i) ≤
      (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add (hint _) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans total_coeff_degree)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) h_bound_54)
      _ = g * g * U := by ring
  rw [log_height_pair_eq_logHeight1, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank, Module.finrank_self, Nat.cast_one, one_mul]
  have hs := Finset.sum_le_sum log_height_bound_2
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have nonvanishing_log_representation : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_bound_54
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (hilbert_function_degree_bounds.T 6 g : ℕ) := by exact_mod_cast quadratic_times_pow_two_le_T6 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h2U : (2 : ℝ) ^ g * 2 ≤ 2 ^ g * 2 * U := le_mul_of_one_le_right (by positivity) hU
  have hTU := mul_le_mul_of_nonneg_right hT h_bound_54
  nlinarith

theorem ev : parametrization_bound_main_framework.M.height_estimates := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => ev_field_point_unit γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [log_height_pair_eq_logHeight1, log_height_pair_eq_logHeight1, log_height_pair_eq_logHeight1, div_eq_mul_inv]
    exact (logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])
  · rw [log_height_pair_eq_logHeight1]; exact logHeight_nat_bound n

end
end parametrization_bound_main_framework.diophantine_log_height_bounds
