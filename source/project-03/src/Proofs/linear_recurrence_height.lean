module
public import Proofs.schwarz_lemma_bounds
public import Proofs.normalized_log_height_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

def satisfies_linear_recurrence {k : ℕ} (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  ∀ m, u (m + k) = ∑ i : Fin k, a i * u (m + i)

def characteristic_polynomial_height_and_lattice_definitions {k : ℕ} (a : Fin k → ℤ) : Polynomial ℚ :=
  Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (a i : ℚ) * Polynomial.X ^ (i : ℕ)

def bounded_recurrence_conditions (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  satisfies_linear_recurrence a u ∧ (characteristic_polynomial_height_and_lattice_definitions a).Separable ∧ (characteristic_polynomial_height_and_lattice_definitions a).coeff 0 ≠ 0 ∧
    (∀ i, |a i| ≤ H) ∧ ∀ i < k, |u i| ≤ H

def weighted_power_sum_height_and_lattice_definitions {n : ℕ} (e z : Fin n → ℂ) (m : ℕ) : ℂ := ∑ s, e s * z s ^ m

def restricted_weighted_power_sum {n : ℕ} (e z : Fin n → ℂ) (R : ℝ) (m : ℕ) : ℂ :=
  ∑ s ∈ Finset.univ.filter (fun s => ‖z s‖ = R), e s * z s ^ m

def all_unit_modulus {n : ℕ} (x : Fin n → ℂ) : Prop := ∀ j, ‖x j‖ = 1

def monomial_product_height_and_lattice_definitions {n : ℕ} (x : Fin n → ℂ) (b : Fin n → ℤ) : ℂ := ∏ j, x j ^ b j

def linear_combination_monomials_height_and_lattice_definitions {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ) (x : Fin s → ℂ) : ℂ :=
  ∑ i, c i * monomial_product_height_and_lattice_definitions x (e i)

def symmetric_power_sum_real {s : ℕ} (D : ℕ) (x : Fin s → ℂ) : ℝ :=
  ∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re

def bound_d_h (d h : ℕ) : ℕ := 2 * 3 ^ (d * (4 * h + 1))

def poly_bound_d (d : ℕ) : ℕ := 4 * d ^ 2 * (2 ^ (d + 2) + 1) ^ (d + 1)

def degree_bound_n_d_h (n d h : ℕ) : ℕ := (n * h * poly_bound_d d + 2 * n + 2) ^ n + 1

def factorial_power_bound_height_and_lattice_definitions_2 (n β : ℕ) : ℕ := n.factorial * (β + 1) ^ n

def coefficient_bound_n_k (n k : ℕ) : ℕ := 16 * (n + 1) ^ 2 * k ^ 4

def exponential_bound_n_k_kappa (n k κ : ℕ) : ℕ := 4 * κ * (2 * coefficient_bound_n_k n k + 1) ^ n + 1

def linear_bound_s_D0 (s D₀ : ℕ) : ℕ := 2 * s * D₀ + 1

def centered_index_map {s : ℕ} (D : ℕ) (b : Fin s → Fin (2 * D)) : Fin s → ℤ := fun j => (b j : ℤ) - D

def bound_s_D0 (s D₀ : ℕ) : ℕ := (s * (2 * s * D₀ + 2 * D₀ + 1) + 1) * (s + 1)

def bound_s_m_D0_h (s m D₀ h : ℕ) : ℕ :=
  m * ((m + 1) ^ bound_s_D0 s D₀ * (bound_s_D0 s D₀ * (h + D₀ + 1) + 1) + h + 1)

def char_poly_of_matrix {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) : Polynomial (Polynomial R) :=
  Matrix.det (Matrix.of fun a b =>
    (if a = b then Polynomial.C Polynomial.X else 0) - (A a b).map Polynomial.C)

def bound_N_T_hA (N T hA : ℕ) : ℕ := N.factorial * (T + 2) ^ N * (N * hA + 1)

def bound_d_s_m_D0_h (d s m D₀ h : ℕ) : ℕ :=
  ((2 * linear_bound_s_D0 s D₀) ^ s + 1) *
    3 ^ (2 * d * bound_N_T_hA ((2 * linear_bound_s_D0 s D₀) ^ s) (bound_s_D0 s D₀) (bound_s_m_D0_h s m D₀ h))

def power_2d_d_plus_1 (d : ℕ) : ℕ := (2 * d) ^ (d + 1)

def bound_A_n_d_h_D (A : ℕ → ℕ → ℕ → ℕ → ℕ) (n d h D : ℕ) : ℕ :=
  (Finset.range (n + 1)).sup (fun n' => A n' 0 d (2 * bound_d_h d h * n * h)) *
      (1 + 2 * n * h + D) + 2 * bound_d_h d h * (n + 2 * d * h) + 1

def bound_n_d_h (n d h : ℕ) : ℕ :=
  let Lt := power_2d_d_plus_1 d
  let hν := 2 * h * Lt
  let hc := 2 * h + 2 * h * Lt + 2
  let δ := bound_d_s_m_D0_h d n (2 * n) (factorial_power_bound_height_and_lattice_definitions_2 n (degree_bound_n_d_h n d hν)) hc
  let k := 2 * n * 3 ^ (d * hc) * δ + 1
  2 * Lt * (exponential_bound_n_k_kappa n k (3 ^ (d * (n * coefficient_bound_n_k n k * hν + 1))) + 2)

def bound_k_H (k H : ℕ) : ℕ := 8 * k ^ 3 * (H + 1)

def bound_k_H_d (k H d : ℕ) : ℕ := k * (bound_k_H k H + power_2d_d_plus_1 d * H + 1)

def sup_bound_A_C_k_H (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => power_2d_d_plus_1 d *
    ((Finset.range (k + 1)).sup (fun n => bound_A_n_d_h_D A n d (bound_k_H_d k H d) (C k d * (1 + k * H))) + 1)

def sup_bound_A_C_k_H_with_extra (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k.factorial + 1)).sup fun d => power_2d_d_plus_1 d *
    ((Finset.range (k + 1)).sup (fun n => bound_A_n_d_h_D A n d (bound_k_H_d k H d) (C k d * (1 + k * H)) +
      bound_n_d_h n d (bound_k_H_d k H d)) + 1)

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
