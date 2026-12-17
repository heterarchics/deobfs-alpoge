module
public import Proofs.recursive_height_bound_2

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain
open MvPolynomial bounded_height_framework_2.V.primcodable_structure
open bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3 (choice_admissibility mv_polynomial_coefficient_sum_abs)
open Fintype (card)

namespace prop_implies_chain_5

theorem size_monotone_inductive_step_arithmetic {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem monotone_params_inductive_step_arithmetic {ι : Type} {N N' m m' : ℕ} {J : ℝ} {y : ι → ℚ} (hN : N ≤ N') (hm : m ≤ m')
    (h : nonvanishing_condition_recursive_height_bound_chain N' m J y) : nonvanishing_condition_recursive_height_bound_chain N m' J y := by
  intro H hH hs
  refine h H hH ⟨hs.1.trans hN, fun b => ?_⟩
  have h0 : 0 ≤ bounded_height_framework_2.iterate_F_R (H.coeff b) := Real.log_nonneg (le_max_left _ _)
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h0).trans (hs.2 b)

theorem log_bound_via_exp_ceiling {P X Y : ℕ} {J : ℝ} (hP : 0 < P) (hX : 2 ≤ X)
    (left_kernel_of_one_minus_eps : 4 * (P : ℝ) * Real.log X ≤ J) (hY : Y ≤ max X ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊) :
    (P : ℝ) * Real.log Y ≤ J := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hX2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
  have path_extension_with_constraints : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have gauss_theta_witness : 0 ≤ (P : ℝ) * Real.log X := mul_nonneg hP'.le (path_extension_with_constraints.le.trans hX2)
  have j_squared_eq_neg_one : 0 ≤ J := by linarith
  rcases Nat.eq_zero_or_pos Y with rfl | log_height_nonneg_5
  · simpa using j_squared_eq_neg_one
  have h_exp_neg_small_2 : (0 : ℝ) < Y := by exact_mod_cast log_height_nonneg_5
  rcases le_max_iff.1 hY with h | h
  · have h1 : Real.log Y ≤ Real.log X := Real.log_le_log h_exp_neg_small_2 (by exact_mod_cast h)
    nlinarith [mul_le_mul_of_nonneg_left h1 hP'.le]
  · set t := J / ((2 * P : ℕ) : ℝ) with ht
    have height_of_finite_family_nonneg : 0 ≤ t := div_nonneg j_squared_eq_neg_one (by positivity)
    have hE : (Y : ℝ) ≤ 2 * Real.exp t := by
      have h1 : (Y : ℝ) ≤ ⌈Real.exp t⌉₊ := by exact_mod_cast h
      have h2 := Nat.ceil_lt_add_one (Real.exp_pos t).le
      have h3 : 1 ≤ Real.exp t := Real.one_le_exp height_of_finite_family_nonneg
      linarith
    have nonvanishing_log_representation : Real.log Y ≤ Real.log 2 + t := by
      calc Real.log Y ≤ Real.log (2 * Real.exp t) := Real.log_le_log h_exp_neg_small_2 hE
        _ = Real.log 2 + t := by rw [Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
    have h_bound_61 : (P : ℝ) * t = J / 2 := by
      rw [ht]; push_cast; field_simp
    nlinarith [mul_le_mul_of_nonneg_left nonvanishing_log_representation hP'.le, mul_le_mul_of_nonneg_left hX2 hP'.le]

theorem system_trivial_universe {σ τ : Type} [Fintype τ] (X L : ℕ) (p : σ → ℚ) (ω : τ → ℚ) :
    System X L p ω Finset.univ :=
  ⟨0, fun _ => ⟨by simp, by simp [mv_polynomial_coefficient_sum_abs]⟩,
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v ratio_le_sum_cross _ => funext fun l => ratio_le_sum_cross l (Finset.mem_univ l)⟩⟩

theorem hensel_derivative_val_one_factorization (matrix_reduction_2 : matrix_reduction_relation) (frobenius_twist_evaluation : ambient_scheme_bounds) (h_intro_var_72 : parameter_sequence_properties) {s : ℕ} {τ : Type} [Fintype τ]
    [DecidableEq τ] {a X L A m : ℕ} {J : ℝ} {p : Fin s → ℚ} {ω : τ → ℚ} (hs : s + card τ ≤ a)
    (hA : threshold_power a 3 ≤ A) (h_a_le_l : a ≤ L) (hL : 0 < L) (hX : 2 ≤ X)
    (left_kernel_of_one_minus_eps : ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J)
    (hp : nonvanishing_condition_recursive_height_bound_chain (size (A ^ (2 * card τ + 2) * L)) m J p) {i Y : ℕ} {U : Finset τ}
    (hU : U.card + i ≤ card τ) (hXY : X ≤ Y)
    (hY : Y ≤ max X ⌈Real.exp (J / ((2 * (boltzmann_factor a A L m (card τ) i + 2) ^
      size (A * (step_three a A L i + threshold_power a 1)) : ℕ) : ℝ))⌉₊)
    (h_aeval_eq_zero : System Y (step_three a A L i) p ω U) :
    (∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + threshold_power a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + threshold_power a 1)) : ℕ) * Real.log X' ≤ J ∧
      nonvanishing_condition_recursive_height_bound_chain (size (A * (L' + threshold_power a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))) ∨
    ∃ (U' : Finset τ) (Y' : ℕ), U'.card + (i + 1) ≤ card τ ∧ X ≤ Y' ∧
      Y' ≤ max X ⌈Real.exp (J / ((2 * (boltzmann_factor a A L m (card τ) (i + 1) + 2) ^
        size (A * (step_three a A L (i + 1) + threshold_power a 1)) : ℕ) : ℝ))⌉₊ ∧
      System Y' (step_three a A L (i + 1)) p ω U' := by
  have hi : i ≤ card τ := by omega
  have height_bound_3 : 0 < threshold_power a 3 := by unfold threshold_power; positivity
  have hA1 : 0 < A := by omega
  obtain ⟨hr0, h_m_le_n, h_r_le_r_pow4, hrec⟩ := h_intro_var_72 a A L m (card τ) X J hA hL hX (by omega) left_kernel_of_one_minus_eps i hi
  obtain ⟨h_one_le_pow_10, -, hli⟩ := frobenius_twist_evaluation a A L i hA hL
  have h_le_bound : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) h_le_bound) left_kernel_of_one_minus_eps
  have house_pow_le_pow_house : A ^ (2 * i + 1) * L ≤ A ^ (2 * card τ + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hA1 (by omega))
  have hℓ : A * (step_three a A L i + threshold_power a 1) ≤ A ^ (2 * card τ + 2) * L :=
    calc A * (step_three a A L i + threshold_power a 1) ≤ A * (A ^ (2 * card τ + 1) * L) :=
          Nat.mul_le_mul_left _ (hli.trans house_pow_le_pow_house)
      _ = A ^ (2 * card τ + 2) * L := by ring
  have cost_le_scaled : step_three a A L i + threshold_power a 1 ≤ A * (step_three a A L i + threshold_power a 1) := Nat.le_mul_of_pos_left _ hA1
  by_cases hno : nonvanishing_condition_recursive_height_bound_chain (size (A * (step_three a A L i + threshold_power a 1))) (boltzmann_factor a A L m (card τ) i) J
      (Sum.elim p (ω ∘ Subtype.val : U → ℚ))
  · refine Or.inl ⟨U, Y, step_three a A L i, boltzmann_factor a A L m (card τ) i, hXY, h_one_le_pow_10, hli.trans house_pow_le_pow_house, h_aeval_eq_zero, ?_, hno⟩
    have hP : 0 < (boltzmann_factor a A L m (card τ) i + 2) ^ size (A * (step_three a A L i + threshold_power a 1)) := by positivity
    exact prop_implies_chain_5.log_bound_via_exp_ceiling hP hX h_r_le_r_pow4 hY
  rcases matrix_reduction_2 s τ a Y (step_three a A L i) (A * (step_three a A L i + threshold_power a 1)) (boltzmann_factor a A L m (card τ) i) J p ω U hs
      (by omega) (by omega) hr0 (hX.trans hXY) h_aeval_eq_zero hno with hd | ⟨j, hj, aeval_vanishes⟩
  · exact absurd (prop_implies_chain_5.monotone_params_inductive_step_arithmetic (prop_implies_chain_5.size_monotone_inductive_step_arithmetic hℓ) h_m_le_n hp) hd
  have hcard := Finset.card_erase_of_mem hj
  have hpos := Finset.card_pos.2 ⟨j, hj⟩
  have hr := hrec (by omega)
  set P := (boltzmann_factor a A L m (card τ) i + 2) ^ size (A * (step_three a A L i + threshold_power a 1)) with h_p_def_4
  set Q := (boltzmann_factor a A L m (card τ) (i + 1) + 2) ^ size (A * (step_three a A L (i + 1) + threshold_power a 1)) with q_zero_eq
  have hQP : 2 * Q ≤ 2 * P := by
    have : boltzmann_factor a A L m (card τ) i + 2 ≤ P :=
      Nat.le_self_pow (by unfold size; positivity) _
    omega
  have hQ : 0 < 2 * Q := by positivity
  have hmono : ⌈Real.exp (J / ((2 * P : ℕ) : ℝ))⌉₊ ≤ ⌈Real.exp (J / ((2 * Q : ℕ) : ℝ))⌉₊ :=
    Nat.ceil_mono (Real.exp_le_exp.2 (div_le_div_of_nonneg_left j_squared_eq_neg_one (by exact_mod_cast hQ)
      (by exact_mod_cast hQP)))
  refine Or.inr ⟨U.erase j, max Y ⌈Real.exp (J / (boltzmann_factor a A L m (card τ) i : ℝ))⌉₊, by omega,
    le_max_of_le_left hXY, ?_, aeval_vanishes⟩
  rw [hr]
  exact max_le (hY.trans (max_le_max le_rfl hmono)) (le_max_right _ _)

end prop_implies_chain_5

theorem main_result_recursive_height_bound_chain : prop_implies_chain_5 := by
  intro matrix_reduction_2 frobenius_twist_evaluation h_intro_var_72 s τ _ _ a X L A m J p ω hs hA h_a_le_l hL hX left_kernel_of_one_minus_eps hp
  by_contra kernel_nonzero
  have key : ∀ i, ∃ (U : Finset τ) (Y : ℕ), U.card + i ≤ card τ ∧ X ≤ Y ∧
      Y ≤ max X ⌈Real.exp (J / ((2 * (boltzmann_factor a A L m (card τ) i + 2) ^
        size (A * (step_three a A L i + threshold_power a 1)) : ℕ) : ℝ))⌉₊ ∧ System Y (step_three a A L i) p ω U := by
    intro i
    induction i with
    | zero => exact ⟨Finset.univ, X, by simp, le_rfl, le_max_left _ _, prop_implies_chain_5.system_trivial_universe X L p ω⟩
    | succ i ih =>
      obtain ⟨U, Y, hU, hXY, hY, h_aeval_eq_zero⟩ := ih
      exact (prop_implies_chain_5.hensel_derivative_val_one_factorization matrix_reduction_2 frobenius_twist_evaluation h_intro_var_72 hs hA h_a_le_l hL hX left_kernel_of_one_minus_eps hp hU hXY hY h_aeval_eq_zero).resolve_left kernel_nonzero
  obtain ⟨U, Y, hU, -⟩ := key (card τ + 1)
  omega

end bounded_height_framework_2.V.height_bound_roth_theorem.recursive_height_bound_chain
