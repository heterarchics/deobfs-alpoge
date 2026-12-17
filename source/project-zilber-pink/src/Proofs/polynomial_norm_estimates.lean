import Mathlib
import Proofs.derivation_extension_norms
import Proofs.coeff_nat_abs_sum_bounds
import Proofs.polynomial_degree_bounds_6
import Proofs.ten_var_poly_valuation

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.X.norm_valuation_estimates

open MvPolynomial elliptic_torsion_conjecture.G elliptic_torsion_conjecture.E

theorem norm_add_le_norm_valuation_estimates (f g : sc_extended_class) : mv_polynomial_l1_norm_height_bounds_and_derivations (f + g) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f + mv_polynomial_l1_norm_height_bounds_and_derivations g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := sum_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem norm_neg_eq_norm_valuation_estimates (f : sc_extended_class) : mv_polynomial_l1_norm_height_bounds_and_derivations (-f) = mv_polynomial_l1_norm_height_bounds_and_derivations f := by
  unfold mv_polynomial_l1_norm_height_bounds_and_derivations
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem norm_sub_le_norm_valuation_estimates (f g : sc_extended_class) : mv_polynomial_l1_norm_height_bounds_and_derivations (f - g) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f + mv_polynomial_l1_norm_height_bounds_and_derivations g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := norm_add_le_norm_valuation_estimates f (-g)
  rw [← sub_eq_add_neg, norm_neg_eq_norm_valuation_estimates, totalDegree_neg] at h
  exact h

theorem norm_pow_bound (f : sc_extended_class) (n : ℕ) : mv_polynomial_l1_norm_height_bounds_and_derivations (f ^ n) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold mv_polynomial_l1_norm_height_bounds_and_derivations
    rw [show (1 : sc_extended_class) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := product_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem norm_const_bound (a : ℤ) : mv_polynomial_l1_norm_height_bounds_and_derivations (C a : sc_extended_class) ≤ a.natAbs := by
  classical
  unfold mv_polynomial_l1_norm_height_bounds_and_derivations
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem norm_X_bound (i : Fin 10) : mv_polynomial_l1_norm_height_bounds_and_derivations (X i : sc_extended_class) ≤ 1 := by
  classical
  unfold mv_polynomial_l1_norm_height_bounds_and_derivations
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem norm_C_mul_bound (a : ℤ) (f : sc_extended_class) : mv_polynomial_l1_norm_height_bounds_and_derivations (C a * f) ≤ a.natAbs * mv_polynomial_l1_norm_height_bounds_and_derivations f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := product_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (norm_const_bound a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem norm_specific_poly_bound : mv_polynomial_l1_norm_height_bounds_and_derivations discriminant_poly_second_half_variable ≤ 2 ∧ discriminant_poly_second_half_variable.totalDegree ≤ 1 := by
  unfold discriminant_poly_second_half_variable
  have h := norm_sub_le_norm_valuation_estimates (second_half_variable 0) (first_half_variable 0)
  have h1 := norm_X_bound (Fin.natAdd 5 (0 : Fin 5))
  have h2 := norm_X_bound (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [second_half_variable, first_half_variable] at *; omega
  · simp [second_half_variable, first_half_variable, totalDegree_X]

theorem norm_bind1_bound (g : Y) : mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ first_half_variable g) ≤ mv_polynomial_l1_norm_height_bounds_and_derivations g ∧
    (bind₁ first_half_variable g).totalDegree ≤ g.totalDegree := by
  have h := bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 5) (Fin 10) g first_half_variable
  refine ⟨?_, h.2 (fun i => by simp [first_half_variable, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => norm_X_bound _)
  simpa using this

theorem norm_sum_bound_norm_valuation_estimates {ι : Type} (s : Finset ι) (f : ι → sc_extended_class) (B D : ℕ)
    (hB : ∀ i ∈ s, mv_polynomial_l1_norm_height_bounds_and_derivations (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    mv_polynomial_l1_norm_height_bounds_and_derivations (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := sum_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, mv_polynomial_l1_norm_height_bounds_and_derivations (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def structure_main_conditions (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem norm_bound_norm_valuation_estimates_2 (μ : ℕ) (i : Fin 5) : mv_polynomial_l1_norm_height_bounds_and_derivations (weighted_mv_polynomial μ i) ≤ (μ + 2) * structure_main_conditions μ ∧
    (weighted_mv_polynomial μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have log_height_bound_2 : ∀ j ∈ Finset.range (μ + 1),
      mv_polynomial_l1_norm_height_bounds_and_derivations (((μ.factorial / j.factorial : ℕ) : sc_extended_class) * bind₁ first_half_variable ((D ℤ)^[j] (X i)) *
        (second_half_variable 0 - first_half_variable 0) ^ j) ≤ structure_main_conditions μ ∧
      (((μ.factorial / j.factorial : ℕ) : sc_extended_class) * bind₁ first_half_variable ((D ℤ)^[j] (X i)) *
        (second_half_variable 0 - first_half_variable 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have h_j_le_mu : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := degree_and_height_bound j i
    have hY := norm_bind1_bound ((D ℤ)^[j] (X i))
    have ht := norm_pow_bound (second_half_variable 0 - first_half_variable 0) j
    have height_of_finite_family_nonneg := norm_specific_poly_bound
    simp only [discriminant_poly_second_half_variable] at height_of_finite_family_nonneg
    have hC := norm_C_mul_bound ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ first_half_variable ((D ℤ)^[j] (X i)))
    have hm := product_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ first_half_variable ((D ℤ)^[j] (X i))) ((second_half_variable 0 - first_half_variable 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : sc_extended_class) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold structure_main_conditions
      have h1 : mv_polynomial_l1_norm_height_bounds_and_derivations (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ first_half_variable ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) h_j_le_mu
      have h2 : mv_polynomial_l1_norm_height_bounds_and_derivations ((second_half_variable 0 - first_half_variable 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left height_of_finite_family_nonneg.1 j).trans (Nat.pow_le_pow_right (by omega) h_j_le_mu))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (second_half_variable 0 - first_half_variable 0).totalDegree ≤ j := by
        have := height_of_finite_family_nonneg.2; nlinarith
      omega
  have hs := norm_sum_bound_norm_valuation_estimates (Finset.range (μ + 1)) _ (structure_main_conditions μ) (3 * μ + 1) (fun j hj => (log_height_bound_2 j hj).1)
    (fun j hj => (log_height_bound_2 j hj).2)
  have hq : mv_polynomial_l1_norm_height_bounds_and_derivations ((μ.factorial : sc_extended_class) * second_half_variable i) ≤ μ ^ μ ∧
      ((μ.factorial : sc_extended_class) * second_half_variable i).totalDegree ≤ 1 := by
    have e : (μ.factorial : sc_extended_class) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := norm_C_mul_bound ((μ.factorial : ℕ) : ℤ) (second_half_variable i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [second_half_variable, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := norm_X_bound (Fin.natAdd 5 i)
    calc μ.factorial * mv_polynomial_l1_norm_height_bounds_and_derivations (second_half_variable i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := norm_sub_le_norm_valuation_estimates ((μ.factorial : sc_extended_class) * second_half_variable i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : sc_extended_class) * bind₁ first_half_variable ((D ℤ)^[j] (X i)) *
      (second_half_variable 0 - first_half_variable 0) ^ j)
  unfold weighted_mv_polynomial
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ structure_main_conditions μ := by
    unfold structure_main_conditions
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem norm_bound_norm_valuation_estimates_3 (μ c : ℕ) : mv_polynomial_l1_norm_height_bounds_and_derivations (auxiliary_poly_mu_c μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * structure_main_conditions μ)) ∧
    (auxiliary_poly_mu_c μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := norm_pow_bound discriminant_poly_second_half_variable (μ + 1)
  have height_of_finite_family_nonneg := norm_specific_poly_bound
  have h1 := norm_C_mul_bound (μ.factorial : ℤ) (discriminant_poly_second_half_variable ^ (μ + 1))
  have first_map_eq : mv_polynomial_l1_norm_height_bounds_and_derivations (C (μ.factorial : ℤ) * discriminant_poly_second_half_variable ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * discriminant_poly_second_half_variable ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left height_of_finite_family_nonneg.1 _))
    · have := height_of_finite_family_nonneg.2; nlinarith
  have hs := norm_sum_bound_norm_valuation_estimates (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * weighted_mv_polynomial μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))
    ((c + 1) ^ 3 * ((μ + 2) * structure_main_conditions μ)) (3 * μ + 1) (fun i _ => by
      have h := norm_C_mul_bound ((c : ℤ) ^ (i.val + 1)) (weighted_mv_polynomial μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))
      have hg := norm_bound_norm_valuation_estimates_2 μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (norm_C_mul_bound _ _).2.trans (norm_bound_norm_valuation_estimates_2 μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := norm_add_le_norm_valuation_estimates (C (μ.factorial : ℤ) * discriminant_poly_second_half_variable ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * weighted_mv_polynomial μ (elliptic_torsion_conjecture.M.variable_index_map_matrix_derivation_solution i))
  unfold auxiliary_poly_mu_c
  exact ⟨h.1.trans (Nat.add_le_add first_map_eq.1 hs.1), h.2.trans (max_le first_map_eq.2 hs.2)⟩

theorem pow_two_mul_le {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem pow_two_pow_le {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem pow_two_mono_norm_valuation_estimates {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem key_growth_inequality (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * structure_main_conditions (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have modular_difference_expression_derivative : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have d_pow_29_eq : d * d ^ 28 = d ^ 29 := by ring
  have pow_le_pow_sq : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have iterated_deriv_eq : 1024 * d ≤ d ^ 2 := by nlinarith
  have h_is_integral_16 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := pow_two_pow_le modular_difference_expression_derivative 28
  have h_exp_bound_4 : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := pow_two_pow_le hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← d_pow_29_eq]; ring
  have lam_ge_hundred : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h_power_inequality_3 : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (pow_two_pow_le lam_ge_hundred _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← d_pow_29_eq]; ring
  have h_pow_le_18 : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) h_is_integral_16
  have h_threshold_le_t : structure_main_conditions (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold structure_main_conditions
    refine (pow_two_mul_le (pow_two_mul_le h_exp_bound_4 h_power_inequality_3) h_pow_le_18).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have d_pow_ineq : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have h_sq_le_pow4 : d ^ 24 ≤ 2 ^ (d * 24) := pow_two_pow_le modular_difference_expression_derivative 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (pow_two_pow_le h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := pow_two_mono_norm_valuation_estimates (a := 2) (by norm_num) (by nlinarith)
  have h_second_in_k0 : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * structure_main_conditions (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (pow_two_mul_le h3 (pow_two_mul_le hc1 (pow_two_mul_le d_pow_ineq h_threshold_le_t))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have first_map_eq : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (pow_two_mul_le h_exp_bound_4 (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * structure_main_conditions (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add first_map_eq h_second_in_k0
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have h_pow_succ : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [h_pow_succ]; nlinarith

theorem bind_composite_bound (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → sc_extended_class)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mv_polynomial_l1_norm_height_bounds_and_derivations (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (discriminant_poly_second_half_variable ^ delta_pow_28 δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ lam (discriminant_poly_second_half_variable ^ delta_pow_28 δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mv_polynomial_l1_norm_height_bounds_and_derivations (bind₁ lam (auxiliary_poly_mu_c (delta_pow_28 δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (Fin 10) (discriminant_poly_second_half_variable ^ delta_pow_28 δ) lam
  have integrality_under_hasse_derivative_property := bind1_bound_coeff_and_degree_height_bounds_and_derivations_3 (Fin 10) (Fin 10) (auxiliary_poly_mu_c (delta_pow_28 δ) c) lam
  have ht := norm_pow_bound discriminant_poly_second_half_variable (delta_pow_28 δ)
  have height_of_finite_family_nonneg := norm_specific_poly_bound
  have boolean_component_weight := norm_bound_norm_valuation_estimates_3 (delta_pow_28 δ) c
  have v_none_eq_x := key_growth_inequality δ c hδ hc
  unfold delta_pow_28 at *
  have disc_total_degree : (discriminant_poly_second_half_variable ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := height_of_finite_family_nonneg.2; nlinarith [ht.2]
  have h_last_component_30 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have h_is_integral_16 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have h_delta_pow_succ : δ ^ 31 = δ * δ ^ 30 := by ring
  have h_pow_succ : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have t_pow_bound_2 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 h_last_component_30).trans (disc_total_degree.trans h_is_integral_16), ?_, (integrality_under_hasse_derivative_property.2 h_last_component_30).trans boolean_component_weight.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : mv_polynomial_l1_norm_height_bounds_and_derivations (discriminant_poly_second_half_variable ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left height_of_finite_family_nonneg.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (discriminant_poly_second_half_variable ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ disc_total_degree)
    refine (pow_two_mul_le h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← h_pow_succ, h_delta_pow_succ]
    have h_coeff_eq_15 : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (integrality_under_hasse_derivative_property.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (auxiliary_poly_mu_c (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ boolean_component_weight.2)
    refine (pow_two_mul_le (boolean_component_weight.1.trans v_none_eq_x) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h_g3_fixed : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [h_pow_succ]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [h_delta_pow_succ, h_g3_fixed]; omega

end elliptic_torsion_conjecture.X.norm_valuation_estimates
