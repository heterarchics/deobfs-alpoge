module
public import Proofs.dual_derivations_valuation
public import Proofs.mv_polynomial_l1_norm

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_valuation_framework
namespace option_polynomial_derivations
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties

variable {n : ℕ}

private theorem aeval_option_split {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    aeval (fun o => o.elim x y) H = (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

private theorem optionEquivLeft_pderiv_derivative {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, Derivation.leibniz, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul, pderiv_X, Pi.single_apply] <;> ring

private theorem derivation_polynomial_valuation_bound {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : Fin n → K)
    (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0) (P : MvPolynomial (Option (Fin n)) ℤ) :
    D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P) * D y +
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv (some i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : D (a : K) = 0 := by
      have h' := D.map_algebraMap (a : ℚ)
      simpa only [eq_ratCast, Rat.cast_intCast] using h'
    simp [algebraMap_int_eq, eq_intCast, h]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    cases o with
    | none =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X none : MvPolynomial (Option (Fin n)) ℤ) = y := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      simp <;> ring
    | some j =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X (some j) : MvPolynomial (Option (Fin n)) ℤ) = z j := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hz j]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp <;> ring
      · simp [hij, Ne.symm hij] <;> ring

private def poisson_bracket_option_poly (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n)
    (P : MvPolynomial (Option (Fin n)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  pderiv (some i) P * pderiv none H - pderiv none P * pderiv (some i) H

private def exists_lifted_poly_identity (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n) :
    ℕ → MvPolynomial (Option (Fin n)) ℤ
  | 0 => X none
  | k + 1 => pderiv none H * poisson_bracket_option_poly H i (exists_lifted_poly_identity H i k) -
      C (2 * k : ℤ) * exists_lifted_poly_identity H i k * poisson_bracket_option_poly H i (pderiv none H)

private theorem derivation_bracket_identity {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) *
        D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (poisson_bracket_option_poly H i P) := by
  have h0 := derivation_polynomial_valuation_bound D z y i hz H
  rw [hH, map_zero] at h0
  rw [derivation_polynomial_valuation_bound D z y i hz P, poisson_bracket_option_poly, map_sub, map_mul, map_mul]
  linear_combination (-(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P))) * h0

private theorem derivation_pow_mul {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (q : K) (m : ℕ) :
    q * D (q ^ m) = m * q ^ m * D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination q * ih

private theorem pderiv_iterated_derivation_identity {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (k : ℕ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D^[k] y =
      aeval (fun o : Option (Fin n) => o.elim y z) (exists_lifted_poly_identity H i k) := by
  induction k with
  | zero => simp [exists_lifted_poly_identity]
  | succ k ih =>
    have e1 := derivation_bracket_identity D z y i hz hH (exists_lifted_poly_identity H i k)
    have e2 := derivation_bracket_identity D z y i hz hH (pderiv none H)
    have eval_rename_sum_inr_eq_aeval_map := derivation_pow_mul D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) (2 * k)
    have bounded_rational_projection_with_lifting_main_implication_chains : D (aeval (fun o : Option (Fin n) => o.elim y z) (exists_lifted_poly_identity H i k)) =
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D (D^[k] y) +
          D^[k] y * D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k)) := by
      rw [← ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [Function.iterate_succ_apply', exists_lifted_poly_identity, map_sub, map_mul, map_mul, map_mul, ← e1, ← e2,
      aeval_C]
    simp only [algebraMap_int_eq, eq_intCast] at *
    push_cast at *
    rw [← ih] at bounded_rational_projection_with_lifting_main_implication_chains ⊢
    linear_combination -(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) ^ 2 * bounded_rational_projection_with_lifting_main_implication_chains -
      (D^[k] y) * (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) * eval_rename_sum_inr_eq_aeval_map

private theorem degree_and_coeff_bound_from_g {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : bounded_univariate_poly_of_mv g (optionEquivLeft ℤ σ R)) : R.totalDegree ≤ 2 * g ∧ mv_polynomial_coefficient_sum_abs R ≤ 2 ^ (2 * g) := by
  set q := optionEquivLeft ℤ σ R
  rw [optionEquivLeft_expand_polynomial_l1_norm_height R]
  have log_height_bound : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        mv_polynomial_coefficient_sum_abs (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := height_rename_algebraic_independence_bounding (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (mv_polynomial_l1_norm_mul_le _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, mv_polynomial_l1_norm_monomial, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := max_coeff_sum_le _ _ log_height_bound
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem resultant_degree_coeff_bound {H P : MvPolynomial (Option (Fin n)) ℤ} {g a M : ℕ} (i : Fin n)
    (homogeneous_poly_deriv_at_zero : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mv_polynomial_coefficient_sum_abs (pderiv o H) ≤ 2 ^ (4 * g))
    (ha : P.totalDegree ≤ a) (hM : mv_polynomial_coefficient_sum_abs P ≤ M) :
    (poisson_bracket_option_poly H i P).totalDegree ≤ a + 2 * g ∧
      mv_polynomial_coefficient_sum_abs (poisson_bracket_option_poly H i P) ≤ 2 * (a * M * 2 ^ (4 * g)) := by
  have hp : ∀ o, (pderiv o P).totalDegree ≤ a ∧ mv_polynomial_coefficient_sum_abs (pderiv o P) ≤ a * M := fun o =>
    ⟨(pderiv_total_degree_le_polynomial_l1_norm_height P o).trans ha, (max_coeff_pderiv_le P o).trans (Nat.mul_le_mul ha hM)⟩
  have log_height_bound : ∀ o o', (pderiv o P * pderiv o' H).totalDegree ≤ a + 2 * g ∧
      mv_polynomial_coefficient_sum_abs (pderiv o P * pderiv o' H) ≤ a * M * 2 ^ (4 * g) := fun o o' =>
    ⟨(totalDegree_mul _ _).trans (add_le_add (hp o).1 (homogeneous_poly_deriv_at_zero o').1),
      (mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul (hp o).2 (homogeneous_poly_deriv_at_zero o').2)⟩
  unfold poisson_bracket_option_poly
  rw [sub_eq_add_neg]
  refine ⟨(totalDegree_add _ _).trans (max_le (log_height_bound _ _).1 ((totalDegree_neg _).le.trans (log_height_bound _ _).1)),
    (mv_polynomial_l1_norm_add_le _ _).trans ?_⟩
  rw [mv_polynomial_l1_norm_neg]
  have h1 := (log_height_bound (some i) none).2
  have h2 := (log_height_bound none (some i)).2
  omega

private theorem iterated_pderiv_degree_coeff_bound {H : MvPolynomial (Option (Fin n)) ℤ} {g : ℕ} (i : Fin n)
    (homogeneous_poly_deriv_at_zero : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mv_polynomial_coefficient_sum_abs (pderiv o H) ≤ 2 ^ (4 * g)) (k : ℕ) :
    (exists_lifted_poly_identity H i k).totalDegree ≤ 1 + 4 * g * k ∧
      mv_polynomial_coefficient_sum_abs (exists_lifted_poly_identity H i k) ≤ 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) := by
  induction k with
  | zero => simp [exists_lifted_poly_identity, X, mv_polynomial_l1_norm_monomial]
  | succ k ih =>
    obtain ⟨ha, hM⟩ := ih
    obtain ⟨moller_column_decomposition, hn1⟩ := resultant_degree_coeff_bound i homogeneous_poly_deriv_at_zero ha hM
    obtain ⟨modular_difference_expression_derivative, hn2⟩ := resultant_degree_coeff_bound i homogeneous_poly_deriv_at_zero (homogeneous_poly_deriv_at_zero none).1 (homogeneous_poly_deriv_at_zero none).2
    have h_t_pos_2 : 1 ≤ 2 ^ (4 * g) := Nat.one_le_two_pow
    have hC : mv_polynomial_coefficient_sum_abs (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) = 2 * k := by
      rw [C_apply, mv_polynomial_l1_norm_monomial]; omega
    have h_finrank_bound_2 : (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ).totalDegree = 0 := totalDegree_C _
    rw [exists_lifted_poly_identity, sub_eq_add_neg]
    constructor
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have := (homogeneous_poly_deriv_at_zero none).1
        nlinarith
      · rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        have h3 := (totalDegree_mul (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) (exists_lifted_poly_identity H i k))
        nlinarith
    · have hN := (mv_polynomial_l1_norm_add_le _ _).trans (add_le_add ((mv_polynomial_l1_norm_mul_le _ _).trans
        (Nat.mul_le_mul (homogeneous_poly_deriv_at_zero none).2 hn1)) ((mv_polynomial_l1_norm_neg _).le.trans ((mv_polynomial_l1_norm_mul_le _ _).trans
          (Nat.mul_le_mul ((mv_polynomial_l1_norm_mul_le _ _).trans (Nat.mul_le_mul hC.le hM)) hn2))))
      refine hN.trans ?_
      have hE : 2 + 16 * g * k ≤ 2 ^ (2 + 16 * g * k) := Nat.lt_two_pow_self.le
      have implies_chain_step : 2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g) = 2 ^ (12 * g) := by
        rw [← pow_add, ← pow_add]; ring_nf
      calc 2 ^ (4 * g) * (2 * ((1 + 4 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (4 * g))) +
            2 * k * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 * (2 * g * 2 ^ (4 * g) * 2 ^ (4 * g)))
          = (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 ^ (4 * g) * 2 ^ (4 * g)) := by
            ring
        _ ≤ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) *
            (2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h_t_pos_2)
        _ ≤ 2 ^ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (12 * g) := by
            rw [implies_chain_step]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE)
        _ = 2 ^ (2 + 16 * g * k + (k * (12 * g + 2) + 16 * g * k ^ 2) + 12 * g) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ ((k + 1) * (12 * g + 2) + 16 * g * (k + 1) ^ 2) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end option_polynomial_derivations

open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties option_polynomial_derivations in
theorem main_theorem_30 : option_polynomial_derivations := by
  intro K _ _ n g k z D i y W hD hgen hW
  have hz : ∀ j, D i (z j) = if i = j then 1 else 0 := hD i
  set H := (optionEquivLeft ℤ (Fin n)).symm W with h_height_def
  have le_of_kernel : optionEquivLeft ℤ (Fin n) H = W := by simp [h_height_def]
  have complex_sign_to_zmod2 : ∀ P, aeval (fun o : Option (Fin n) => o.elim y z) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval z).toRingHom y := aeval_option_split z y
  have h_alg_indep_apply : aeval (fun o : Option (Fin n) => o.elim y z) H = 0 := by
    rw [complex_sign_to_zmod2, le_of_kernel]; exact hgen.2.1
  have hQ : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) = eval_poly_at_point_lift_preservation_main_theorems z y W.derivative := by
    rw [complex_sign_to_zmod2, optionEquivLeft_pderiv_derivative, le_of_kernel]; rfl
  have h_log_height_nonneg_2 : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ≠ 0 := hQ ▸ hgen.2.2.1
  have h_second_component_18 := degree_and_coeff_bound_from_g (R := H) (le_of_kernel ▸ hW)
  have homogeneous_poly_deriv_at_zero : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ mv_polynomial_coefficient_sum_abs (pderiv o H) ≤ 2 ^ (4 * g) := fun o =>
    ⟨(pderiv_total_degree_le_polynomial_l1_norm_height H o).trans h_second_component_18.1, (max_coeff_pderiv_le H o).trans (by
      calc H.totalDegree * mv_polynomial_coefficient_sum_abs H ≤ 2 ^ (2 * g) * 2 ^ (2 * g) :=
            Nat.mul_le_mul (h_second_component_18.1.trans Nat.lt_two_pow_self.le) h_second_component_18.2
        _ = 2 ^ (4 * g) := by rw [← pow_add]; ring_nf)⟩
  have hQb : main_estimates_and_descent (4 * g) (pderiv none H) := ⟨(homogeneous_poly_deriv_at_zero none).1.trans (by omega), (homogeneous_poly_deriv_at_zero none).2⟩
  have hB : 8 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧ 1 + 4 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧
      k * (12 * g + 2) + 16 * g * k ^ 2 ≤ 30 * (g + k + 1) ^ 3 := by
    obtain ⟨s, hs⟩ : ∃ s, s = g + k + 1 := ⟨_, rfl⟩
    rw [← hs]
    have hg : g ≤ s := by omega
    have hk : k ≤ s := by omega
    have h1 : 1 ≤ s := by omega
    have hgk : g * k ≤ s * s := Nat.mul_le_mul hg hk
    have gk2_le_ss : g * k ^ 2 ≤ s * s * s := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hg hk) hk
    have hss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ h1
    have hsq : s ≤ s * s := Nat.le_mul_of_pos_right _ h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hn1, hn2⟩ := iterated_pderiv_degree_coeff_bound (n := n) i homogeneous_poly_deriv_at_zero k
  refine ⟨⟨exists_lifted_poly_identity H i k, pderiv none H ^ (2 * k), ⟨hn1.trans hB.2.1,
    hn2.trans (Nat.pow_le_pow_right (by norm_num) hB.2.2)⟩, poly_degree_monotone_algebraic_independence_bounding (by nlinarith [hB.1]) (height_pow_algebraic_independence_bounding hQb (2 * k)),
    by rw [map_pow]; exact pow_ne_zero _ h_log_height_nonneg_2, by rw [map_pow]; exact pderiv_iterated_derivation_identity (D i) z y i hz h_alg_indep_apply k⟩,
    ⟨pderiv none H, 1, hQb, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [hQ]⟩⟩

end bounded_height_framework.height_bound_valuation_framework
