import Mathlib
import Proofs.normalized_log_height
import Proofs.weierstrass_curve_points
import Proofs.weierstrass_period_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.A

open elliptic_torsion_conjecture.weierstrass_period_bounds
open scoped Polynomial

noncomputable section

structure lie_submodule_congruence_data {l : ℂ} (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.A_factorial_bound 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (discrete_gaussian_lattice l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ h_nonzero l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * h_nonzero l1 Λ.N ≤ ℓ
  h_lower_bound_l : 46000 ≤ ℓ

def t_pow_r_eq (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def x0_2 (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def threshold_count (ℓ : ℕ) : ℝ := Real.exp (-t_pow_r_eq ℓ)

def unit_sum_mod_p (ℓ : ℕ) : ℝ := Real.exp (-(3 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ))

def good_point_struct (ℓ : ℕ) : ℝ := Real.exp (t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / 2)

def periodic_function_bound_weierstrass_function_properties : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def disk_function_bound : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def exponential_sum_gap : Prop :=
  ∀ L : PeriodPair, hermite_reduction_conditions L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def lattice_summable_cubes : Prop :=
  ∀ L : PeriodPair, hermite_reduction_conditions L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def weierstrass_p_approximation : Prop :=
  ∀ L : PeriodPair, hermite_reduction_conditions L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def omega_one_lower_bound_weierstrass_function_properties : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def omega_exponential_bound : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def period_ratio_bound_weierstrass_function_properties : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def matrix_entry_bound_weierstrass_function_properties : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : lattice_relation_data l)

def period_ratio_vector : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def power_bound_property (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(x0_2 ℓ + 2) / |(period_ratio_vector Λ i).im|⌋₊

def finite_sin_product (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(power_bound_property Λ ℓ i : ℤ)) (power_bound_property Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * period_ratio_vector Λ i))

open Classical in
def pushforward_x (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.half_periods i * ζ ∈ (Λ.fromBlocks_2 i).lattice then deriv (finite_sin_product Λ ℓ i) ζ ^ 2 / Λ.half_periods i ^ 2
  else finite_sin_product Λ ℓ i ζ ^ 2 * Λ.x_inl_ratio_formula i (Λ.half_periods i * ζ)

def inv_sq (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (inv_sq Λ ℓ : ℂ) * Λ.w_of_WEx_identity k

def epsilon_M (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.half_periods i

def multivariate_construction (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s) ^ (2 * (schmidt_subspace_conditions ℓ - m i)) * pushforward_x Λ ℓ i (epsilon_M Λ ℓ i t s) ^ (m i)

def indicator_nnreal_module_map_teichmuller (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.zeta_eval_pair ((⇑(Λ.dvd_map (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity)))^[k]
    (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def lattice_imaginary_part_and_width_bound : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(period_ratio_vector Λ i).im| ∧ (2 * power_bound_property Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * x0_2 ℓ

def prop_periodicity : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    finite_sin_product Λ ℓ i (ζ + 1) ^ 2 = finite_sin_product Λ ℓ i ζ ^ 2 ∧ pushforward_x Λ ℓ i (ζ + 1) = pushforward_x Λ ℓ i ζ

def prop_differentiability_and_growth : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (pushforward_x Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ x0_2 ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ x0_2 ℓ + 1 →
        ‖finite_sin_product Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * x0_2 ℓ ^ 2) ∧
          ‖pushforward_x Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * x0_2 ℓ ^ 2)

def prop_lower_bound : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * x0_2 ℓ)) ≤ ‖finite_sin_product Λ ℓ i ζ‖

def prop_factorization : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < schmidt_subspace_conditions ℓ) →
    (∀ i, Λ.half_periods i * epsilon_M Λ ℓ i t s ∉ (Λ.fromBlocks_2 i).lattice) →
      multivariate_construction Λ ℓ F t s = (∏ i, finite_sin_product Λ ℓ i (epsilon_M Λ ℓ i t s) ^ (2 * schmidt_subspace_conditions ℓ)) *
        MvPolynomial.aeval (Λ.min_gap_nnreal fun i => Λ.half_periods i * epsilon_M Λ ℓ i t s)
          (rename_low_vars (MvPolynomial.map (Int.castRingHom ℂ) F))

def prop_smoothness_and_periodicity : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < schmidt_subspace_conditions ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ auxiliary_data_weight_decomposition_proximity ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => multivariate_construction Λ ℓ F t s) {t : ℂ | |t.im| ≤ x0_2 ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ x0_2 ℓ →
          DifferentiableOn ℂ (fun s => multivariate_construction Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, multivariate_construction Λ ℓ F (t + 1) s = multivariate_construction Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ x0_2 ℓ → ‖s‖ ≤ 1 → ‖multivariate_construction Λ ℓ F t s‖ ≤ good_point_struct ℓ

def odd_integer_existence_in_interval : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / x0_2 ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / x0_2 ℓ

def final_power_inequality : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / x0_2 ℓ →
    (4 * good_point_struct ℓ / unit_sum_mod_p ℓ) ^ (4 * auxiliary_data_weight_decomposition_proximity ℓ * n1) < (2 : ℝ) ^ (auxiliary_data_weight_decomposition_proximity ℓ * schmidt_subspace_conditions ℓ ^ 4)

def prime_coprime_property : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / x0_2 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / x0_2 ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < schmidt_subspace_conditions ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ auxiliary_data_weight_decomposition_proximity ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * auxiliary_data_weight_decomposition_proximity ℓ →
            ‖multivariate_construction Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((threshold_count ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * auxiliary_data_weight_decomposition_proximity ℓ : ℕ) : ℂ)))‖ ≤ unit_sum_mod_p ℓ

def grid_bound_implies_disk_bound : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / x0_2 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / x0_2 ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < schmidt_subspace_conditions ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ auxiliary_data_weight_decomposition_proximity ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * auxiliary_data_weight_decomposition_proximity ℓ →
            ‖multivariate_construction Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((threshold_count ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * auxiliary_data_weight_decomposition_proximity ℓ : ℕ) : ℂ)))‖ ≤ unit_sum_mod_p ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ threshold_count ℓ → ‖s‖ ≤ threshold_count ℓ →
              ‖multivariate_construction Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ))

def disk_bound_implies_coefficient_small : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < schmidt_subspace_conditions ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ threshold_count ℓ → ‖s‖ ≤ threshold_count ℓ →
        ‖multivariate_construction Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ))) →
        ∀ a : ℕ, a ≤ auxiliary_data_weight_decomposition_proximity ℓ → ∀ k : ℕ, k < auxiliary_data_weight_decomposition_proximity ℓ → ‖indicator_nnreal_module_map_teichmuller Λ F a k‖ ≤ Real.exp (-(t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / 4))

def small_derived_quantity_is_zero : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), lie_submodule_congruence_data Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < schmidt_subspace_conditions ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ auxiliary_data_weight_decomposition_proximity ℓ) →
        ∀ a : ℕ, a ≤ auxiliary_data_weight_decomposition_proximity ℓ → ∀ k : ℕ, k < auxiliary_data_weight_decomposition_proximity ℓ →
          ‖indicator_nnreal_module_map_teichmuller Λ F a k‖ ≤ Real.exp (-(t_pow_r_eq ℓ * auxiliary_data_weight_decomposition_proximity ℓ / 4)) → indicator_nnreal_module_map_teichmuller Λ F a k = 0

def iterated_derivative_vanishing_weierstrass_function_properties : Prop :=
  ∀ (l : ℂ) (Λ : lattice_relation_data l) (T : ℕ) (P : hermitian_complex_structure),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.zeta_eval_pair ((⇑(Λ.dvd_map (Λ.w_of_EE_identity + (a : ℂ) • Λ.w_of_WEx_identity)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.zeta_eval_pair (Λ.iterated_shift_composition κ P) = 0

theorem main_theorem_assembly_weierstrass_function_properties (h_odd_integer_exists : odd_integer_existence_in_interval) (h4 : prime_coprime_property) (leading_monomial_dom : grid_bound_implies_disk_bound) (h_alg_dependence_2 : disk_bound_implies_coefficient_small) (derived_qty_is_zero : small_derived_quantity_is_zero) (five_d_le_result : iterated_derivative_vanishing_weierstrass_function_properties) : auxiliary_condition_f := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd h_lower_bound_l
  have H : lie_submodule_congruence_data Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, h_lower_bound_l⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := h_odd_integer_exists ℓ h_lower_bound_l
  obtain ⟨F, hF0, total_coeff_degree, h_deg, h_intro_var_33⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, total_coeff_degree, ?_⟩
  have h_j_bound_2 := leading_monomial_dom l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F total_coeff_degree h_deg h_intro_var_33
  have hγ := h_alg_dependence_2 l Λ ℓ K1 ι l1 r H F total_coeff_degree h_j_bound_2
  exact five_d_le_result l Λ (auxiliary_data_weight_decomposition_proximity ℓ) _ fun a ha k hk => derived_qty_is_zero l Λ ℓ K1 ι l1 r H F total_coeff_degree h_deg a ha k hk (hγ a ha k hk)

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.A
