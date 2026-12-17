import Mathlib
import Proofs.iterated_derivations
import Proofs.weierstrass_lambert_series
import Proofs.weight_ideal_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation

open MvPowerSeries elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.iterated_derivations elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

noncomputable section

section evaluation_continuity_factorization

variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem multi_derivation_zero_index : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (b : B), iterated_derivation_apply_taylor_shift_ideal_variety δ 0 b = b
  | 0, _, _ => rfl
  | n + 1, δ, b => by
    rw [multiderivation_succ_recursion]
    have : (0 : Fin (n + 1) →₀ ℕ).tail = 0 := by
      ext i
      rfl
    rw [this, multi_derivation_zero_index]
    rfl

theorem multi_derivation_single_index : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (k : Fin n) (b : B),
    iterated_derivation_apply_taylor_shift_ideal_variety δ (Finsupp.single k 1) b = δ k b
  | 0, _, k, _ => k.elim0
  | n + 1, δ, k, b => by
    rw [multiderivation_succ_recursion]
    refine Fin.cases ?_ (fun k' => ?_) k
    · have ht : (Finsupp.single (0 : Fin (n + 1)) 1).tail = 0 := by
        ext i
        simp [Finsupp.tail_apply]
      rw [ht, multi_derivation_zero_index, Finsupp.single_eq_same]
      rfl
    · have ht : (Finsupp.single k'.succ 1).tail = Finsupp.single k' 1 := by
        ext i
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h0 : (Finsupp.single k'.succ 1 : Fin (n + 1) →₀ ℕ) 0 = 0 := by
        simp [Fin.succ_ne_zero]
      rw [ht, h0, multi_derivation_single_index]
      rfl

theorem derivation_iterate_zero (D : Derivation ℂ B B) : ∀ k : ℕ, (⇑D)^[k] 0 = 0
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, map_zero, derivation_iterate_zero D k]

theorem higher_derivations_vanish : ∀ {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B),
    μ ≠ 0 → (∀ k, δ k b = 0) → iterated_derivation_apply_taylor_shift_ideal_variety δ μ b = 0
  | 0, _, μ, _, hμ, _ => absurd (Subsingleton.elim μ 0) hμ
  | n + 1, δ, μ, b, hμ, hk => by
    rw [multiderivation_succ_recursion]
    by_cases ht : μ.tail = 0
    · rw [ht, multi_derivation_zero_index]
      have h0 : μ 0 ≠ 0 := by
        intro h
        apply hμ
        rw [← Finsupp.cons_tail μ, ht, h, Finsupp.cons_zero_zero]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      rw [hj, Function.iterate_succ_apply, hk 0, derivation_iterate_zero]
    · rw [higher_derivations_vanish (fun j => δ j.succ) μ.tail b ht (fun k => hk k.succ), derivation_iterate_zero]

end evaluation_continuity_factorization

variable {l : ℂ} (Λ : lattice_relation_data l) {m : ℕ}

def local_height (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) : hermitian_complex_structure →+* MvPowerSeries (Fin m) ℂ :=
  ring_hom_to_power_series (fun j => Λ.adjugate_times_eval (u j)) (MvPolynomial.aeval (Λ.teichmuller_product w)).toRingHom

theorem power_series_map_eq_alt (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : hermitian_complex_structure) :
    local_height Λ u w b = taylor_series_from_vectors Λ u w b := rfl

theorem power_series_coeff_formula_weight_ideal_weierstrass_approximation (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : hermitian_complex_structure) (μ : Fin m →₀ ℕ) :
    coeff μ (local_height Λ u w b) =
      MvPolynomial.aeval (Λ.teichmuller_product w) (normalized_multiderivation (fun j => Λ.adjugate_times_eval (u j)) μ b) :=
  power_series_coeff_eq_derivation_apply _ _ _ _

theorem power_series_map_smul (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (c : ℂ) (b : hermitian_complex_structure) :
    local_height Λ u w (c • b) = c • local_height Λ u w b := by
  ext μ
  rw [power_series_coeff_formula_weight_ideal_weierstrass_approximation, normalized_multiderivation_smul, map_smul, coeff_smul, power_series_coeff_formula_weight_ideal_weierstrass_approximation, smul_eq_mul]

theorem power_series_constant_coeff (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : hermitian_complex_structure) :
    constantCoeff (local_height Λ u w b) = MvPolynomial.aeval (Λ.teichmuller_product w) b := by
  rw [← coeff_zero_eq_constantCoeff_apply, power_series_coeff_formula_weight_ideal_weierstrass_approximation, normalized_multiderivation]
  simp [multi_derivation_zero_index]

theorem power_series_single_coeff (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (b : hermitian_complex_structure) (k : Fin m) :
    coeff (Finsupp.single k 1) (local_height Λ u w b) = MvPolynomial.aeval (Λ.teichmuller_product w) (Λ.adjugate_times_eval (u k) b) := by
  rw [power_series_coeff_formula_weight_ideal_weierstrass_approximation, normalized_multiderivation, multi_derivation_single_index]
  have : (∏ j, (((Finsupp.single k 1 : Fin m →₀ ℕ) j).factorial : ℂ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    rw [Finsupp.single_apply]
    split_ifs <;> simp
  rw [this, inv_one, one_smul]

theorem weierstrass_p_equation (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.adjugate_times_eval v (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.fourier_coefficient i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, linear_map_eval_at_derivative, linear_map_eval_at_omega_i]
  simp only [smul_eq_mul, nsmul_eq_mul, MvPolynomial.smul_eq_C_mul]
  push_cast
  ring

theorem weierstrass_p_equation_off_lattice (w : Fin 4 → ℂ) (i : Fin 4) (hw : w i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) :
    MvPolynomial.aeval (Λ.teichmuller_product w) (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.fourier_coefficient i)) = 0 := by
  rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply]
  simp only [x_var_high, a2_2, MvPolynomial.aeval_X, lambert_series_cast_add_eval, lambert_series_nat_add_eval, Polynomial.coe_aeval_eq_eval]
  rw [lattice_relation_data.fourier_coefficient, lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice, lattice_relation_data.half_derivative_weierstrass_p, weierstrass_polynomial_eval_identity _ _ _ hw, sub_self]

theorem weierstrass_p_equation_power_series (u : Fin m → Fin 4 → ℂ) (w : Fin 4 → ℂ) (i : Fin 4)
    (hw : w i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice) :
    local_height Λ u w (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.fourier_coefficient i)) = 0 := by
  ext μ
  rw [power_series_coeff_formula_weight_ideal_weierstrass_approximation, map_zero]
  by_cases hμ : μ = 0
  · subst hμ
    simp only [normalized_multiderivation, multi_derivation_zero_index, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero,
      Nat.cast_one, Finset.prod_const_one, inv_one, one_smul]
    exact weierstrass_p_equation_off_lattice Λ w i hw
  · rw [normalized_multiderivation, higher_derivations_vanish _ μ _ hμ (fun k => weierstrass_p_equation Λ _ i), smul_zero, map_zero]

theorem half_not_in_lattice (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) : z ∉ L.lattice := by
  intro hz
  apply h
  have : (2 : ℂ) * z = z + z := two_mul z
  rw [this]
  exact L.lattice.add_mem hz hz

theorem weierstrass_p_derivative_nonzero (hinj : injectivity_on_nonlattice) (L : PeriodPair) (z : ℂ) (h : 2 * z ∉ L.lattice) :
    PeriodPair.derivWeierstrassP L z ≠ 0 := by
  intro h0
  have hz := half_not_in_lattice L z h
  have hz' : -z ∉ L.lattice := fun h' => hz (by simpa using L.lattice.neg_mem h')
  have := hinj L z (-z) hz hz' (PeriodPair.weierstrassP_neg L z).symm
    (by rw [PeriodPair.derivWeierstrassP_neg, h0, neg_zero])
  apply h
  rwa [sub_neg_eq_add, ← two_mul] at this

theorem distinct_shifts_distinguish_values (hinj : injectivity_on_nonlattice) (J : Finset (Fin 4)) (p1 γ γ' : Fin 4 → ℂ)
    (hγ : γ ∈ recurrence_seq J) (hγ' : γ' ∈ recurrence_seq J)
    (hoff : ∀ i ∈ J, p1 i + γ i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice)
    (h_y_bound_3 : ∀ i ∈ J, p1 i + γ' i ∉ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice)
    (hdist : γ - γ' ∈ lattice_meet_coordinate Λ J → γ = γ') (kernel_nonzero : γ ≠ γ') :
    ∃ i ∈ J, Λ.shifted_weierstrass_p_weierstrass_height_lattice i (p1 i + γ i) ≠ Λ.shifted_weierstrass_p_weierstrass_height_lattice i (p1 i + γ' i) ∨
      Λ.half_derivative_weierstrass_p i (p1 i + γ i) ≠ Λ.half_derivative_weierstrass_p i (p1 i + γ' i) := by
  by_contra cubic_diophantine_bound_for_helper_fn
  push Not at cubic_diophantine_bound_for_helper_fn
  apply kernel_nonzero
  apply hdist
  refine ⟨?_, ?_⟩
  · intro i _
    show (γ - γ') i ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice
    by_cases hi : i ∈ J
    · obtain ⟨hx, hy⟩ := cubic_diophantine_bound_for_helper_fn i hi
      have hx' : PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (p1 i + γ i) =
          PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (p1 i + γ' i) := by
        simpa [lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice] using hx
      have hy' : PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (p1 i + γ i) =
          PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) (p1 i + γ' i) := by
        simpa [lattice_relation_data.half_derivative_weierstrass_p] using hy
      have := hinj _ _ _ (hoff i hi) (h_y_bound_3 i hi) hx' hy'
      simpa [Pi.sub_apply] using this
    · rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]
      exact (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.zero_mem
  · intro i hi
    show (γ - γ') i = 0
    rw [Pi.sub_apply, hγ i hi, hγ' i hi, sub_zero]

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weight_ideal_weierstrass_approximation
