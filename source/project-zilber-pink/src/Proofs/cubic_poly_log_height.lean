import Mathlib
import Proofs.weierstrass_function_bounds
import Proofs.place_height_bounds
import Proofs.coeff_nat_abs_sum_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.log_height_main_inequality

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.A MvPolynomial

noncomputable section

abbrev algebraic_conditions : Type := MvPolynomial (Fin 8 ⊕ Fin 9) ℤ

def x_left_var (i : Fin 4) : algebraic_conditions := X (Sum.inl (Fin.castAdd 4 i))

def x_right_var (i : Fin 4) : algebraic_conditions := X (Sum.inl (Fin.natAdd 4 i))

def x_param_var (j : Fin 9) : algebraic_conditions := X (Sum.inr j)

def adjoint_pair_integral_symplectic_embedding (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 2 else 3

def param_index_for_constant (i : Fin 4) : Fin 9 := if (i : ℕ) < 2 then 1 else 4

def frobenius_lift_degree_bound_result (i : Fin 4) : algebraic_conditions := C 3 * x_left_var i ^ 2 + C 2 * x_param_var (adjoint_pair_integral_symplectic_embedding i) * x_left_var i + x_param_var (param_index_for_constant i)

def single_derivation (i : Fin 4) : Derivation ℤ algebraic_conditions algebraic_conditions :=
  (C 2 * x_right_var i) • pderiv (Sum.inl (Fin.castAdd 4 i)) + frobenius_lift_degree_bound_result i • pderiv (Sum.inl (Fin.natAdd 4 i))

def sum_derivation (v : Fin 4 → ℤ) : Derivation ℤ algebraic_conditions algebraic_conditions := ∑ i, v i • single_derivation i

def Z_F_family {K1 : Type} [Field K1] (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : algebraic_conditions →ₐ[ℤ] hermitian_complex_structure :=
  aeval (Sum.elim (fun k => X k) (fun j => C (ι (discrete_gaussian_lattice l1 r j))))

lemma castAdd_ne_natAdd_theta_series_lie_algebra (i j : Fin 4) : Fin.castAdd 4 i ≠ Fin.natAdd 4 j := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

lemma natAdd_ne_castAdd_log_height_main_inequality (i j : Fin 4) : Fin.natAdd 4 i ≠ Fin.castAdd 4 j := fun h => castAdd_ne_natAdd_theta_series_lie_algebra j i h.symm


section Gen

variable {l : ℂ} {Λ : lattice_relation_data l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma lambda_periodicity : Λ.A_factorial_bound 3 = Λ.A_factorial_bound 2 := by simp [lattice_relation_data.A_factorial_bound, lattice_relation_data.fromBlocks_2]

lemma derivative_evaluation_formula_log_height_main_inequality (H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r) (i : Fin 4) :
    Polynomial.aeval (a2_2 i) (Polynomial.derivative (Λ.A_factorial_bound i)) =
      C 3 * a2_2 i ^ 2 + C 2 * C (ι (discrete_gaussian_lattice l1 r (adjoint_pair_integral_symplectic_embedding i))) * a2_2 i + C (ι (discrete_gaussian_lattice l1 r (param_index_for_constant i))) := by
  have height_zero_one_bound_2 : ∀ j : Fin 4, (j : ℕ) < 2 → Λ.A_factorial_bound j = elliptic_torsion_conjecture.f l := by
    intro j hj
    have : Λ.fromBlocks_2 j = Λ.L1 := by simp [lattice_relation_data.fromBlocks_2, hj]
    simp only [lattice_relation_data.A_factorial_bound, this, Λ.def_legendre_transform]
  have hf : ∀ j, Polynomial.aeval (a2_2 j) (Polynomial.derivative (elliptic_torsion_conjecture.f l)) =
      C 3 * a2_2 j ^ 2 + C 2 * C (-(1 + l)) * a2_2 j + C l := by
    intro j
    simp only [elliptic_torsion_conjecture.f, Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_one, Polynomial.derivative_C, map_add, map_mul, map_sub,
      Polynomial.aeval_X, Polynomial.aeval_C, map_one, sub_zero, MvPolynomial.algebraMap_eq, map_neg]
    simp only [C_mul, C_add, C_1, C_neg, map_ofNat]
    ring
  have hg : ∀ j, Polynomial.aeval (a2_2 j) (Polynomial.derivative (Λ.A_factorial_bound 2)) =
      C 3 * a2_2 j ^ 2 + C 2 * C (ι (-(r 0 + r 1 + r 2))) * a2_2 j +
        C (ι (r 0 * r 1 + r 0 * r 2 + r 1 * r 2)) := by
    intro j
    rw [H.hg, Fin.prod_univ_three]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      sub_zero, MvPolynomial.algebraMap_eq, map_neg, map_one]
    simp only [C_mul, C_add, C_neg, map_ofNat]
    ring
  fin_cases i
  · rw [show ((⟨0, by decide⟩ : Fin 4)) = 0 from rfl, height_zero_one_bound_2 0 (by decide), hf]
    simp [adjoint_pair_integral_symplectic_embedding, param_index_for_constant, discrete_gaussian_lattice, H.hl]
  · rw [show ((⟨1, by decide⟩ : Fin 4)) = 1 from rfl, height_zero_one_bound_2 1 (by decide), hf]
    simp [adjoint_pair_integral_symplectic_embedding, param_index_for_constant, discrete_gaussian_lattice, H.hl]
  · rw [show ((⟨2, by decide⟩ : Fin 4)) = 2 from rfl, hg]
    simp [adjoint_pair_integral_symplectic_embedding, param_index_for_constant, discrete_gaussian_lattice]
  · rw [show ((⟨3, by decide⟩ : Fin 4)) = 3 from rfl, lambda_periodicity, hg]
    simp [adjoint_pair_integral_symplectic_embedding, param_index_for_constant, discrete_gaussian_lattice]

end Gen

lemma sum_derivations_apply_log_height_main_inequality {R A M : Type} [CommSemiring R] [CommSemiring A] [AddCommMonoid M] [Algebra R A]
    [Module A M] [Module R M] {κ : Type} (s : Finset κ) (D : κ → Derivation R A M) (a : A) :
    (∑ i ∈ s, D i) a = ∑ i ∈ s, D i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [Finset.sum_insert hx, ih]

section h_section_66

variable {l : ℂ} {Λ : lattice_relation_data l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma sum_derivation_on_left_var (v : Fin 4 → ℤ) (i : Fin 4) : sum_derivation v (x_left_var i) = C (v i) * (C 2 * x_right_var i) := by
  fin_cases i <;> simp [sum_derivation, single_derivation, x_left_var, sum_derivations_apply_log_height_main_inequality, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma sum_derivation_on_right_var (v : Fin 4 → ℤ) (i : Fin 4) : sum_derivation v (x_right_var i) = C (v i) * frobenius_lift_degree_bound_result i := by
  fin_cases i <;> simp [sum_derivation, single_derivation, x_right_var, sum_derivations_apply_log_height_main_inequality, Fin.sum_univ_four, pderiv_X, Pi.single_apply,
    smul_eq_C_mul, zsmul_eq_mul] <;> ring

lemma deriv_eval_at_index_zero (v : Fin 4 → ℤ) (j : Fin 9) : sum_derivation v (x_param_var j) = 0 := by
  simp [sum_derivation, single_derivation, x_param_var, sum_derivations_apply_log_height_main_inequality, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma lambda_action_on_variable (w : Fin 4 → ℂ) (i : Fin 4) : Λ.dvd_map w (a2_2 i) = w i • (2 * x_var_high i) := by
  fin_cases i <;> simp [lattice_relation_data.dvd_map, lattice_relation_data.derivation_i, a2_2, sum_derivations_apply_log_height_main_inequality, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma lambda_action_on_derivative (w : Fin 4 → ℂ) (i : Fin 4) :
    Λ.dvd_map w (x_var_high i) = w i • Polynomial.aeval (a2_2 i) (Polynomial.derivative (Λ.A_factorial_bound i)) := by
  fin_cases i <;> simp [lattice_relation_data.dvd_map, lattice_relation_data.derivation_i, x_var_high, sum_derivations_apply_log_height_main_inequality, Fin.sum_univ_four, pderiv_X, Pi.single_apply]

lemma lambda_action_on_constant (w : Fin 4 → ℂ) (c : ℂ) : Λ.dvd_map w (C c) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact Derivation.map_algebraMap _ _

end h_section_66

section acts_as_p_power_frobenius

variable {l : ℂ} {Λ : lattice_relation_data l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma integer_cast_equals_complex_constant (a : ℤ) : ((a : hermitian_complex_structure)) = C (a : ℂ) := (map_intCast (C : ℂ →+* hermitian_complex_structure) a).symm

omit [NumberField K1] in
lemma ring_hom_on_inl_variable (k : Fin 8) : Z_F_family ι l1 r (X (Sum.inl k)) = X k := by simp [Z_F_family]

omit [NumberField K1] in
lemma ring_hom_on_inr_variable (j : Fin 9) : Z_F_family ι l1 r (X (Sum.inr j)) = C (ι (discrete_gaussian_lattice l1 r j)) := by simp [Z_F_family]

lemma fin8_decomposition (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  fin_cases k <;> decide

omit [NumberField K1] in
lemma ring_hom_on_integer_constant (a : ℤ) : Z_F_family ι l1 r (C a) = C (a : ℂ) := by
  rw [Z_F_family, aeval_C, eq_intCast, integer_cast_equals_complex_constant]

lemma ring_hom_commutes_with_deriv_on_variable (H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (s : Fin 8 ⊕ Fin 9) :
    Z_F_family ι l1 r (sum_derivation v (X s)) = Λ.dvd_map (fun i => (v i : ℂ)) (Z_F_family ι l1 r (X s)) := by
  rcases s with k | j
  · rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · change Z_F_family ι l1 r (sum_derivation v (x_left_var i)) = Λ.dvd_map _ (Z_F_family ι l1 r (x_left_var i))
      have hx : Z_F_family ι l1 r (x_left_var i) = a2_2 i := by simp [Z_F_family, x_left_var, a2_2]
      rw [sum_derivation_on_left_var, hx, lambda_action_on_variable]
      simp [Z_F_family, x_right_var, x_var_high, smul_eq_C_mul, ring_hom_on_integer_constant]
    · change Z_F_family ι l1 r (sum_derivation v (x_right_var i)) = Λ.dvd_map _ (Z_F_family ι l1 r (x_right_var i))
      have hy : Z_F_family ι l1 r (x_right_var i) = x_var_high i := by simp [Z_F_family, x_right_var, x_var_high]
      rw [sum_derivation_on_right_var, hy, lambda_action_on_derivative, derivative_evaluation_formula_log_height_main_inequality H]
      simp [Z_F_family, frobenius_lift_degree_bound_result, x_left_var, x_param_var, a2_2, smul_eq_C_mul, ring_hom_on_integer_constant, map_ofNat]
      ring
  · change Z_F_family ι l1 r (sum_derivation v (x_param_var j)) = Λ.dvd_map _ (Z_F_family ι l1 r (x_param_var j))
    have hz : Z_F_family ι l1 r (x_param_var j) = C (ι (discrete_gaussian_lattice l1 r j)) := by simp [Z_F_family, x_param_var]
    rw [deriv_eval_at_index_zero, map_zero, hz, lambda_action_on_constant]

lemma ring_hom_commutes_with_deriv_on_poly (H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (P : algebraic_conditions) :
    Z_F_family ι l1 r (sum_derivation v P) = Λ.dvd_map (fun i => (v i : ℂ)) (Z_F_family ι l1 r P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (C a : algebraic_conditions) = algebraMap ℤ algebraic_conditions a := rfl
    rw [e, Derivation.map_algebraMap, map_zero, ← e, ring_hom_on_integer_constant, lambda_action_on_constant]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, ring_hom_commutes_with_deriv_on_variable H v s]

lemma ring_hom_commutes_with_deriv_iterate (H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r) (v : Fin 4 → ℤ) (k : ℕ) (P : algebraic_conditions) :
    Z_F_family ι l1 r ((⇑(sum_derivation v))^[k] P) = (⇑(Λ.dvd_map (fun i => (v i : ℂ))))^[k] (Z_F_family ι l1 r P) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ring_hom_commutes_with_deriv_on_poly H, ih]

def variable_injection_right : Fin 4 → Fin 8 ⊕ Fin 9 := fun i => Sum.inl (Fin.castAdd 4 i)

lemma rename_commutes_with_map (F : MvPolynomial (Fin 4) ℤ) :
    Z_F_family ι l1 r (rename variable_injection_right F) = rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [ring_hom_on_integer_constant, rename_low_vars]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, rename_X, map_X, variable_injection_right, ring_hom_on_inl_variable]
    simp [rename_low_vars]

lemma aeval_commutes_with_ring_hom_log_height_main_inequality (P : algebraic_conditions) :
    aeval Λ.zeta_eval_pair (Z_F_family ι l1 r P) = aeval (Sum.elim Λ.zeta_eval_pair (fun j => ι (discrete_gaussian_lattice l1 r j))) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ring_hom_on_integer_constant]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp =>
    rw [map_mul, map_mul, map_mul, hp]
    rcases s with k | j
    · rw [ring_hom_on_inl_variable, aeval_X, aeval_X]; rfl
    · rw [ring_hom_on_inr_variable, aeval_C, aeval_X]; rfl

end acts_as_p_power_frobenius

section single_map_equivalence_data

variable {l : ℂ} {Λ : lattice_relation_data l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

lemma derivative_weierstrass_p_vanishes_at_half_lattice (L : PeriodPair) (w : ℂ) (hw : w ∈ L.lattice) :
    L.derivWeierstrassP (w / 2) = 0 := by
  have h1 := L.derivWeierstrassP_sub_coe (w / 2) ⟨w, hw⟩
  have h2 := L.derivWeierstrassP_neg (w / 2)
  have e : w / 2 - w = -(w / 2) := by ring
  simp only at h1
  rw [e, h2] at h1
  linear_combination (-1 / 2 : ℂ) * h1

lemma weierstrass_p_half_shift_root (L : PeriodPair) (c w : ℂ) (hw : w ∈ L.lattice) (hn : w / 2 ∉ L.lattice) :
    (trace_nilpotency_bound L c).eval (L.weierstrassP (w / 2) - c / 3) = 0 := by
  have h := L.derivWeierstrassP_sq (w / 2) hn
  rw [derivative_weierstrass_p_vanishes_at_half_lattice L w hw] at h
  simp only [trace_nilpotency_bound, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_mul]
  linear_combination (-1 / 4 : ℂ) * h

lemma half_period_in_lattice_not_half (i : Fin 4) : Λ.half_periods i ∈ (Λ.fromBlocks_2 i).lattice ∧ Λ.half_periods i / 2 ∉ (Λ.fromBlocks_2 i).lattice := by
  fin_cases i <;>
    simp [lattice_relation_data.half_periods, lattice_relation_data.fromBlocks_2, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice,
      PeriodPair.ω₁_div_two_notMem_lattice, PeriodPair.ω₂_div_two_notMem_lattice]

lemma extended_sequence_vanishes (i : Fin 4) : Λ.zeta_eval_pair (Fin.natAdd 4 i) = 0 := by
  simp only [lattice_relation_data.zeta_eval_pair, lattice_relation_data.min_gap_nnreal, Fin.addCases_right, lattice_relation_data.half_derivative_weierstrass_p]
  rw [derivative_weierstrass_p_vanishes_at_half_lattice _ _ (half_period_in_lattice_not_half i).1, zero_div]

lemma polynomial_eval_at_shifted_index (i : Fin 4) : (Λ.A_factorial_bound i).eval (Λ.zeta_eval_pair (Fin.castAdd 4 i)) = 0 := by
  simp only [lattice_relation_data.zeta_eval_pair, lattice_relation_data.min_gap_nnreal, Fin.addCases_left, lattice_relation_data.x_inl_ratio_formula, lattice_relation_data.A_factorial_bound]
  exact weierstrass_p_half_shift_root _ _ _ (half_period_in_lattice_not_half i).1 (half_period_in_lattice_not_half i).2

def is_zero_or_monomial (s : MvPolynomial (Fin 9) ℤ) : Prop := s = 0 ∨ ∃ j, s = X j

lemma exists_zero_or_monomial_representation (H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r) (i : Fin 4) :
    ∃ s : MvPolynomial (Fin 9) ℤ, is_zero_or_monomial s ∧ Λ.zeta_eval_pair (Fin.castAdd 4 i) = ι (aeval (discrete_gaussian_lattice l1 r) s) := by
  have hr := polynomial_eval_at_shifted_index (Λ := Λ) i
  set x := Λ.zeta_eval_pair (Fin.castAdd 4 i)
  by_cases hi : (i : ℕ) < 2
  · have hf : Λ.A_factorial_bound i = elliptic_torsion_conjecture.f l := by
      have : Λ.fromBlocks_2 i = Λ.L1 := by simp [lattice_relation_data.fromBlocks_2, hi]
      simp only [lattice_relation_data.A_factorial_bound, this, Λ.def_legendre_transform]
    rw [hf] at hr
    simp only [elliptic_torsion_conjecture.f, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_C, mul_eq_zero, sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨0, Or.inl rfl, by simp [h]⟩
    · exact ⟨X 0, Or.inr ⟨0, rfl⟩, by simp [h, discrete_gaussian_lattice]⟩
    · exact ⟨X 1, Or.inr ⟨1, rfl⟩, by simp [h, discrete_gaussian_lattice, H.hl]⟩
  · have hf : Λ.A_factorial_bound i = Λ.A_factorial_bound 2 := by
      have h1 : Λ.fromBlocks_2 i = Λ.L2 := by simp [lattice_relation_data.fromBlocks_2, hi]
      have h2 : Λ.fromBlocks_2 2 = Λ.L2 := by simp [lattice_relation_data.fromBlocks_2]
      simp only [lattice_relation_data.A_factorial_bound, h1, h2]
    rw [hf, H.hg, Polynomial.eval_prod, Fin.prod_univ_three] at hr
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
      sub_eq_zero] at hr
    rcases hr with (h | h) | h
    · exact ⟨X 6, Or.inr ⟨6, rfl⟩, by simp [h, discrete_gaussian_lattice]⟩
    · exact ⟨X 7, Or.inr ⟨7, rfl⟩, by simp [h, discrete_gaussian_lattice]⟩
    · exact ⟨X 8, Or.inr ⟨8, rfl⟩, by simp [h, discrete_gaussian_lattice]⟩

end single_map_equivalence_data

section section_name_11

variable {l : ℂ} {Λ : lattice_relation_data l} {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ}
  {l1 : K1} {r : Fin 3 → K1}

def indicator_index (Λ : lattice_relation_data l) (a : ℕ) : Fin 4 → ℤ :=
  ![Λ.M 0 0 + a * Λ.M 0 1, Λ.M 1 0 + a * Λ.M 1 1, 1, a]

lemma homogeneous_polynomial_separation (a : ℕ) : Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity = fun i => ((indicator_index Λ a i : ℤ) : ℂ) := by
  funext i
  fin_cases i <;> simp [lattice_relation_data.w_of_EE_identity, lattice_relation_data.w_of_WEx_identity, lattice_relation_data.admissibility_condition_hensel_lift_isometry_admissibility, indicator_index]

lemma ring_hom_commutes_with_aeval_log_height_main_inequality {σ : Type} (x : σ → K1) (Q : MvPolynomial σ ℤ) :
    ι (aeval x Q) = aeval (fun j => ι (x j)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

theorem valuation_of_conductor_formula (H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r) (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) :
    ∃ lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ, (∀ s, is_zero_or_monomial (lam s)) ∧
      indicator_nnreal_module_map_teichmuller Λ F a k = ι (aeval (discrete_gaussian_lattice l1 r) (bind₁ lam ((⇑(sum_derivation (indicator_index Λ a)))^[k] (rename variable_injection_right F)))) := by
  choose ite_choice generic_point_eq complex_sign_to_zmod2 using exists_zero_or_monomial_representation H
  let lx : Fin (4 + 4) → MvPolynomial (Fin 9) ℤ := Fin.addCases ite_choice (fun _ => 0)
  let lam : Fin 8 ⊕ Fin 9 → MvPolynomial (Fin 9) ℤ := Sum.elim lx X
  have hx : ∀ k : Fin 8, Sum.elim Λ.zeta_eval_pair (fun j => ι (discrete_gaussian_lattice l1 r j)) (Sum.inl k) =
      aeval (fun j => ι (discrete_gaussian_lattice l1 r j)) (lam (Sum.inl k)) := by
    intro k
    rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
      rw [complex_sign_to_zmod2 i, ring_hom_commutes_with_aeval_log_height_main_inequality]
    · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right, map_zero]
      exact extended_sequence_vanishes i
  refine ⟨lam, ?_, ?_⟩
  · rintro (k | j)
    · rcases fin8_decomposition k with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_left]
        exact generic_point_eq i
      · simp only [Sum.elim_inl, lam, lx, Fin.addCases_right]
        exact Or.inl rfl
    · exact Or.inr ⟨j, rfl⟩
  · unfold indicator_nnreal_module_map_teichmuller
    rw [homogeneous_polynomial_separation, ← rename_commutes_with_map (ι := ι) (l1 := l1) (r := r), ← ring_hom_commutes_with_deriv_iterate H, aeval_commutes_with_ring_hom_log_height_main_inequality, ring_hom_commutes_with_aeval_log_height_main_inequality,
      aeval_bind₁]
    have e : Sum.elim Λ.zeta_eval_pair (fun j => ι (discrete_gaussian_lattice l1 r j)) =
        fun s => aeval (fun j => ι (discrete_gaussian_lattice l1 r j)) (lam s) := by
      funext s
      rcases s with k | j
      · exact hx k
      · simp [lam]
    rw [e]

end section_name_11

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.log_height_main_inequality
