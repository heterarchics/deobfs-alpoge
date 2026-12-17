import Mathlib
import Proofs.weierstrass_function_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem fin_cast_nat_add_inequality (i j : Fin 4) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem castAdd_injective_ne {i j : Fin 4} (h : i ≠ j) : (Fin.castAdd 4 i : Fin 8) ≠ Fin.castAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem natAdd_injective_ne {i j : Fin 4} (h : i ≠ j) : (Fin.natAdd 4 i : Fin 8) ≠ Fin.natAdd 4 j := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  simp at this
  exact Fin.ext this

theorem lambda_i_vanishes_on_unrelated_X (i : Fin 4) (k : Fin 8) (h1 : k ≠ Fin.castAdd 4 i) (h2 : k ≠ Fin.natAdd 4 i) :
    Λ.derivation_i i (MvPolynomial.X k) = 0 := by
  simp only [lattice_relation_data.derivation_i, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    Pi.single_apply, if_neg h1, if_neg h2, smul_zero, add_zero]

theorem lambda_i_X_k_formula (j : Fin 4) (k : Fin 8) :
    Λ.derivation_i j (MvPolynomial.X k) = 2 * x_var_high j * (Pi.single (Fin.castAdd 4 j) (1 : hermitian_complex_structure) : Fin 8 → hermitian_complex_structure) k +
      Polynomial.aeval (a2_2 j) (Polynomial.derivative (Λ.fourier_coefficient j)) *
        (Pi.single (Fin.natAdd 4 j) (1 : hermitian_complex_structure) : Fin 8 → hermitian_complex_structure) k := by
  simp only [lattice_relation_data.derivation_i, Derivation.add_apply, Derivation.smul_apply, MvPolynomial.pderiv_X,
    smul_eq_mul]

theorem lambda_i_vanishes_on_x_j {i j : Fin 4} (h : i ≠ j) : Λ.derivation_i i (a2_2 j) = 0 :=
  lambda_i_vanishes_on_unrelated_X Λ i _ (castAdd_injective_ne (Ne.symm h)) (fin_cast_nat_add_inequality j i)

theorem lambda_i_vanishes_on_w_j {i j : Fin 4} (h : i ≠ j) : Λ.derivation_i i (x_var_high j) = 0 :=
  lambda_i_vanishes_on_unrelated_X Λ i _ (fun e => fin_cast_nat_add_inequality i j e.symm) (natAdd_injective_ne (Ne.symm h))

theorem lambda_composition_vanishes_cross {i j : Fin 4} (h : i ≠ j) (k : Fin 8) :
    Λ.derivation_i i (Λ.derivation_i j (MvPolynomial.X k)) = 0 := by
  have hx := lambda_i_vanishes_on_x_j Λ h
  have hy := lambda_i_vanishes_on_w_j Λ h
  have ha : ∀ p : Polynomial ℂ, Λ.derivation_i i (Polynomial.aeval (a2_2 j) p) = 0 := by
    intro p
    rw [Derivation.map_aeval, hx, smul_zero]
  have h2 : Λ.derivation_i i (2 * x_var_high j) = 0 := by
    rw [two_mul, map_add, hy, add_zero]
  rw [lambda_i_X_k_formula]
  simp only [Pi.single_apply]
  split_ifs <;> simp only [mul_one, mul_zero, map_add, map_zero, h2, ha, add_zero]

theorem lambda_bracket_vanishes (i j : Fin 4) : ⁅Λ.derivation_i i, Λ.derivation_i j⁆ = 0 := by
  by_cases h : i = j
  · subst h
    exact lie_self _
  · apply MvPolynomial.derivation_ext
    intro k
    rw [Derivation.commutator_apply, lambda_composition_vanishes_cross Λ h k, lambda_composition_vanishes_cross Λ (Ne.symm h) k, sub_zero]
    rfl

theorem lambda_v_w_bracket_vanishes (v w : Fin 4 → ℂ) : ⁅Λ.adjugate_times_eval v, Λ.adjugate_times_eval w⁆ = 0 := by
  simp only [lattice_relation_data.adjugate_times_eval, sum_lie, lie_sum, smul_lie, lie_smul, lambda_bracket_vanishes, smul_zero,
    Finset.sum_const_zero]

theorem lambda_v_w_commute (v w : Fin 4 → ℂ) :
    Commute (Λ.adjugate_times_eval v : Module.End ℂ hermitian_complex_structure) (Λ.adjugate_times_eval w : Module.End ℂ hermitian_complex_structure) := by
  have h := congrArg (fun D : Derivation ℂ hermitian_complex_structure hermitian_complex_structure => (D : Module.End ℂ hermitian_complex_structure)) (lambda_v_w_bracket_vanishes Λ v w)
  simp only [Derivation.commutator_coe_linear_map, Ring.lie_def] at h
  have h' : (Λ.adjugate_times_eval v : Module.End ℂ hermitian_complex_structure) * (Λ.adjugate_times_eval w : Module.End ℂ hermitian_complex_structure) -
      (Λ.adjugate_times_eval w : Module.End ℂ hermitian_complex_structure) * (Λ.adjugate_times_eval v : Module.End ℂ hermitian_complex_structure) = 0 := by
    rw [h]
    rfl
  exact sub_eq_zero.mp h'

theorem lambda_additive (v w : Fin 4 → ℂ) (c : ℂ) : Λ.adjugate_times_eval (v + c • w) = Λ.adjugate_times_eval v + c • Λ.adjugate_times_eval w := by
  simp only [lattice_relation_data.adjugate_times_eval, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul,
    Finset.sum_add_distrib, Finset.smul_sum]

theorem iterate_lambda_linear_combination (a : ℂ) (k : ℕ) (P : hermitian_complex_structure) :
    (⇑(Λ.adjugate_times_eval (Λ.period_matrix_col0 + a • Λ.period_matrix_col1)))^[k] P =
      ((a • (Λ.adjugate_times_eval Λ.period_matrix_col1 : Module.End ℂ hermitian_complex_structure) + (Λ.adjugate_times_eval Λ.period_matrix_col0 : Module.End ℂ hermitian_complex_structure)) ^ k) P := by
  have e : (Λ.adjugate_times_eval (Λ.period_matrix_col0 + a • Λ.period_matrix_col1) : Module.End ℂ hermitian_complex_structure) =
      a • (Λ.adjugate_times_eval Λ.period_matrix_col1 : Module.End ℂ hermitian_complex_structure) + (Λ.adjugate_times_eval Λ.period_matrix_col0 : Module.End ℂ hermitian_complex_structure) := by
    rw [lambda_additive, add_comm]
    ext x
    simp
  rw [← e, Module.End.coe_pow, Derivation.coeFn_coe]

theorem derivation_iterate_eq_endomorphism_power (D : Derivation ℂ hermitian_complex_structure hermitian_complex_structure) (k : ℕ) (P : hermitian_complex_structure) :
    (⇑D)^[k] P = ((D : Module.End ℂ hermitian_complex_structure) ^ k) P := by
  rw [Module.End.coe_pow, Derivation.coeFn_coe]

end elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_operator_degree_bounds

theorem iterated_derivative_vanishing_main : elliptic_torsion_conjecture.weierstrass_period_bounds.A.iterated_derivative_vanishing_weierstrass_function_properties := by
  intro l Λ T P hP κ hκ
  set A : Module.End ℂ hermitian_complex_structure := (Λ.adjugate_times_eval Λ.period_matrix_col0 : Module.End ℂ hermitian_complex_structure) with hA
  set B : Module.End ℂ hermitian_complex_structure := (Λ.adjugate_times_eval Λ.period_matrix_col1 : Module.End ℂ hermitian_complex_structure) with hB
  have hAB : Commute A B := lambda_v_w_commute Λ Λ.period_matrix_col0 Λ.period_matrix_col1
  set k := κ 0 + κ 1 with hk
  let c : ℕ → ℂ := fun m => MvPolynomial.aeval Λ.zeta_eval_pair ((B ^ m * A ^ (k - m)) P)
  let Q : Polynomial ℂ := ∑ m ∈ Finset.range (k + 1),
    Polynomial.C ((k.choose m : ℂ) * c m) * Polynomial.X ^ m
  have aeval_homogeneous_scaling_independence_valuation : ∀ a : ℕ, a ≤ T → Q.eval (a : ℂ) = 0 := by
    intro a ha
    have h0 := hP a ha k hκ
    rw [iterate_lambda_linear_combination, (hAB.symm.smul_left (a : ℂ)).add_pow] at h0
    rw [← h0]
    simp only [Q, c, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, LinearMap.sum_apply, map_sum,
      smul_pow, Module.End.mul_apply, LinearMap.smul_apply, Module.End.natCast_apply,
      map_nsmul, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [nsmul_eq_mul]
    ring
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' Q
      ((Finset.range (T + 1)).image (fun n : ℕ => (n : ℂ)))
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact aeval_homogeneous_scaling_independence_valuation a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have : Q.natDegree ≤ k := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro m hm
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      omega
  have h_deg := congrArg (fun q : Polynomial ℂ => q.coeff (κ 1)) hQ
  simp only [Q, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at h_deg
  rw [Finset.sum_eq_single (κ 1)] at h_deg
  · rw [if_pos rfl] at h_deg
    have hch : (k.choose (κ 1) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have hc := (mul_eq_zero.mp h_deg).resolve_left hch
    simp only [c] at hc
    have final_assembly_result : k - κ 1 = κ 0 := by omega
    rw [final_assembly_result, ((hAB.pow_pow (κ 0) (κ 1)).eq).symm] at hc
    rw [lattice_relation_data.iterated_shift_composition, Function.comp_apply, derivation_iterate_eq_endomorphism_power, derivation_iterate_eq_endomorphism_power]
    simpa [Module.End.mul_apply] using hc
  · intro m _ hm
    rw [if_neg (Ne.symm hm)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h

end elliptic_torsion_conjecture.weierstrass_period_bounds
