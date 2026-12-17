import Mathlib
import Proofs.normalized_log_height_2
import Proofs.weierstrass_curve_points

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open scoped Polynomial

noncomputable section

def isomorphic_over_algebraic_closure {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ iteration_data : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    iteration_data • W.baseChange (AlgebraicClosure K) = augmented_label l

def height_bound_formula_weierstrass_period_bounds (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def conductor_bound_conjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), isomorphic_over_algebraic_closure W l → ¬ has_rational_isogeny W → has_galois_stable_order W N →
      N ≤ height_bound_formula_weierstrass_period_bounds (Module.finrank ℚ K) (weighted_sum_sieve_parameters_and_approximation l) N ^ 90

def hermite_reduction_conditions (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def shifted_weierstrass_polynomial (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure lattice_relation_data (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  nondegenerate_kernel_trivial : hermite_reduction_conditions L1
  transition_matrix_injective : hermite_reduction_conditions L2
  omega1_relation : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  def_legendre_transform : shifted_weierstrass_polynomial L1 (a_le_t_minus_invR_times_J_t_eq_one l) = f l

namespace lattice_relation_data

variable {l : ℂ} (Λ : lattice_relation_data l)

def N : ℕ := Λ.M.det.natAbs

def main_existence_theorem_homogeneous_approximation_4 (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def fourier_coefficient (i : Fin 4) : ℂ[X] := shifted_weierstrass_polynomial (Λ.main_existence_theorem_homogeneous_approximation_4 i) (a_le_t_minus_invR_times_J_t_eq_one l)

def shifted_weierstrass_p_weierstrass_height_lattice (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) z - a_le_t_minus_invR_times_J_t_eq_one l / 3

def half_derivative_weierstrass_p (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.main_existence_theorem_homogeneous_approximation_4 i) z / 2

def teichmuller_product (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.shifted_weierstrass_p_weierstrass_height_lattice i (z i)) (fun i => Λ.half_derivative_weierstrass_p i (z i))

def half_periods : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def zeta_eval_pair : Fin 8 → ℂ := Λ.teichmuller_product fun i => Λ.half_periods i / 2

def relation_module : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.toAddSubgroup

def period_matrix : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def period_range_submodule : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.period_matrix)

def period_matrix_col0 : Fin 4 → ℂ := fun k => Λ.period_matrix k 0

def period_matrix_col1 : Fin 4 → ℂ := fun k => Λ.period_matrix k 1

end lattice_relation_data

abbrev hermitian_complex_structure : Type := MvPolynomial (Fin 8) ℂ

def a2_2 (i : Fin 4) : hermitian_complex_structure := MvPolynomial.X (Fin.castAdd 4 i)

def x_var_high (i : Fin 4) : hermitian_complex_structure := MvPolynomial.X (Fin.natAdd 4 i)

def rename_low_vars : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] hermitian_complex_structure := MvPolynomial.rename (Fin.castAdd 4)

namespace lattice_relation_data

variable {l : ℂ} (Λ : lattice_relation_data l)

def derivation_i (i : Fin 4) : Derivation ℂ hermitian_complex_structure hermitian_complex_structure :=
  (2 * x_var_high i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (a2_2 i) (Polynomial.derivative (Λ.fourier_coefficient i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def adjugate_times_eval (v : Fin 4 → ℂ) : Derivation ℂ hermitian_complex_structure hermitian_complex_structure := ∑ i, v i • Λ.derivation_i i

def iterated_shift_composition (κ : Fin 2 → ℕ) : hermitian_complex_structure → hermitian_complex_structure :=
  (⇑(Λ.adjugate_times_eval Λ.period_matrix_col0))^[κ 0] ∘ (⇑(Λ.adjugate_times_eval Λ.period_matrix_col1))^[κ 1]

end lattice_relation_data

def power_fourteen (ℓ : ℕ) : ℕ := ℓ ^ 14

def scaled_degree_bound_weierstrass_period_bounds (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * power_fourteen ℓ ^ 2

def discrete_gaussian_lattice {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def b_base_value {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * weighted_sum_sieve_parameters_and_approximation l1 + 26 * Real.log (6 * (N : ℝ))

def auxiliary_diophantine_approximation : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.fourier_coefficient 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (discrete_gaussian_lattice l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ b_base_value l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * b_base_value l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < power_fourteen ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < scaled_degree_bound_weierstrass_period_bounds ℓ →
          MvPolynomial.aeval Λ.zeta_eval_pair (Λ.iterated_shift_composition κ (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def main_conjecture_unfolded : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.zeta_eval_pair (Λ.iterated_shift_composition κ (rename_low_vars F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def j_invariant_height_bound_weierstrass_period_bounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), isomorphic_over_algebraic_closure W l → weighted_sum_sieve_parameters_and_approximation l ≤ weighted_sum_sieve_parameters_and_approximation W.j + 10

def log_linear_bound_weierstrass_period_bounds : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def matrix_reduction_relation : Prop := conductor_bound_conjecture → j_invariant_height_bound_weierstrass_period_bounds → log_linear_bound_weierstrass_period_bounds → torsion_bound_conjecture (10 ^ 1800) 180

theorem degree_bound_inequality_weierstrass_period_bounds (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * power_fourteen ℓ) ^ 2 + 1) < scaled_degree_bound_weierstrass_period_bounds ℓ := by
  have hD : 1 ≤ power_fourteen ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold scaled_degree_bound_weierstrass_period_bounds
  rw [mul_pow]
  omega

theorem power_six_bound (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * power_fourteen ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold power_fourteen
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem half_periods_in_period_range_submodule {l : ℂ} (Λ : lattice_relation_data l) : Λ.half_periods ∈ Λ.period_range_submodule := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [lattice_relation_data.half_periods, lattice_relation_data.period_matrix, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.omega1_relation, Λ.hM1]

theorem half_periods_in_log_card_balanced_partitions {l : ℂ} (Λ : lattice_relation_data l) : Λ.half_periods ∈ Λ.relation_module := by
  intro k _
  fin_cases k <;> simp [lattice_relation_data.half_periods, lattice_relation_data.main_existence_theorem_homogeneous_approximation_4, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end elliptic_torsion_conjecture.weierstrass_period_bounds
