module
public import Proofs.content_one_density_bound
public import Proofs.resultant_growth_bounds

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset valuation_height_bounds_4

def bounded_multivariate_polynomial_local_density_root_counting {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

def separable_root_separation_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      main_theorems_and_valuation_conditions (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1))
        (fun L => L / d + C f.natDegree H d n)

def tower_exponential_bound_local_density_root_counting (n e H : ℕ) : ℕ := 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H)

def quadratic_degree_bound (e : ℕ) : ℕ := 2 * e * e + e

def iterated_polynomial_bound (n e H : ℕ) : ℕ :=
  ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1)

def augmented_degree_bound (e : ℕ) : ℕ := quadratic_degree_bound e + e

def product_degree_iterated_bound (n e H : ℕ) : ℕ := (e + 1) ^ n * H * iterated_polynomial_bound n e H

def scaled_quadratic_bound_local_density_root_counting (s e : ℕ) : ℕ := s * quadratic_degree_bound e

def recursive_bound_base : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H => H
  | s + 1, n, e, H =>
    (quadratic_degree_bound e + 1) ^ n * iterated_polynomial_bound n e (tower_exponential_bound_local_density_root_counting (n + 1) e H) *
        recursive_bound_base s n e (tower_exponential_bound_local_density_root_counting (n + 1) e H) + H

def power_two_times_e_plus_one (n e : ℕ) : ℕ := 2 ^ n * (e + 1)

def linear_bound_in_e_a (n E group_local_satisfiability e a : ℕ) : ℕ :=
  group_local_satisfiability + 2 * e * power_two_times_e_plus_one n E + power_two_times_e_plus_one n E + 2 * e * ((a + 1) * (E + 1) + 1)

def exponential_bound_z_a (n E group_local_satisfiability a z : ℕ) : ℕ := z ^ (a + 1) + (E + 1) ^ n * group_local_satisfiability * 2 ^ E + 1

def recursive_sum_bound : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H, _ => H
  | n + 1, s, e, H, a =>
    recursive_sum_bound n (s * (e + 1)) e H a +
      s * linear_bound_in_e_a n (scaled_quadratic_bound_local_density_root_counting s e) (recursive_bound_base s n e H) e a

def recursive_sum_bound_z : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | n + 1, s, e, H, a, z =>
    recursive_sum_bound_z n (s * (e + 1)) e H a z +
      exponential_bound_z_a n (scaled_quadratic_bound_local_density_root_counting s e) (recursive_bound_base s n e H) a z

def r_plus_A_plus_one (r A : ℕ) : ℕ := r + 1 + A

def quadratic_r_A_bound (r A : ℕ) : ℕ := 2 * r ^ 2 * (2 + A)

def C_eval_at_tower (C : ℕ → ℕ → ℕ → ℕ → ℕ) (s J : ℕ) : ℕ := C J (J ^ J) s 0 + J * J

def cubic_r_A_a_bound (r A a : ℕ) : ℕ :=
  r * (2 * r * (a + 1) * (3 * (r_plus_A_plus_one r A + r_plus_A_plus_one 1 2) + quadratic_r_A_bound r A + 1))

def exponential_C_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) : ℕ :=
  3 ^ (4 + 2 * J * J + ∑ s ∈ range (r + 1), C_eval_at_tower C s J) + (J + 1) ^ (2 * (a + 1))

def linear_r_b_bound (r b : ℕ) : ℕ := 18 * (r + 1) * (b + 1)

def scaled_cubic_bound (r A a b : ℕ) : ℕ := 6 * cubic_r_A_a_bound r A a * (b + 1) + 1

def composite_exponential_bound (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r A a b z : ℕ) : ℕ :=
  exponential_C_bound C r a (scaled_cubic_bound r A a b) + z ^ (2 * (a + 1)) +
    (6 * (b + 1) * (cubic_r_A_a_bound r A a + r * scaled_cubic_bound r A a b)) ^ (a + 1) +
    scaled_cubic_bound r A a b

def recursive_bound_with_b : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, H, _, _ => H
  | n + 1, e, H, a, b =>
    recursive_bound_with_b n e (tower_exponential_bound_local_density_root_counting (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * recursive_sum_bound (n + 1) 2 e (tower_exponential_bound_local_density_root_counting (n + 1) e H) a +
      4 * (b + 1) * recursive_sum_bound (n + 1) 2 (augmented_degree_bound e)
        (product_degree_iterated_bound n e (tower_exponential_bound_local_density_root_counting (n + 1) e H)) a +
      linear_r_b_bound e (4 * b + 3)

def recursive_bound_with_C (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, e, H, a, b =>
    recursive_bound_with_C C n e (tower_exponential_bound_local_density_root_counting (n + 1) e H) a (4 * b + 3) +
      recursive_sum_bound_z (n + 1) 2 e (tower_exponential_bound_local_density_root_counting (n + 1) e H) a (recursive_bound_with_b (n + 1) e H a b) +
      recursive_sum_bound_z (n + 1) 2 (augmented_degree_bound e) (product_degree_iterated_bound n e (tower_exponential_bound_local_density_root_counting (n + 1) e H)) a
        (recursive_bound_with_b (n + 1) e H a b) +
      composite_exponential_bound C e (e + 1) a (4 * b + 3) (recursive_bound_with_b (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * tower_exponential_bound_local_density_root_counting (n + 1) e H + 2

def recursive_bound_expression (C : ℕ → ℕ → ℕ → ℕ → ℕ) (n e H k a b : ℕ) : ℕ :=
  recursive_bound_with_C C n e H a (3 * b + 2) +
    (6 * n * (b + 1) * 4 ^ (k * recursive_bound_with_b n e H a (3 * b + 2)) + 1) ^ (a + 1)

end valuation_height_bounds_4.residue_field_derivations
