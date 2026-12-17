module
public import Proofs.power_divisibility_density
public import Proofs.resultant_height_bounds_3

@[expose] public section

namespace valuation_height_bounds_4.residue_field_derivations

open Polynomial Finset

def bound_base_d_H (d H : ℕ) : ℕ := ((2 * d + 1) * ((d + 1) * H)) ^ (2 * d + 1)

def bound_shifted_d_H_b (d H b : ℕ) : ℕ := bound_base_d_H d H + 18 * (d + 1) * (b + 1)

def H_shift (H : ℕ) : ℕ := 2 * H + 3

def a_shift (a : ℕ) : ℕ := 4 * (a + 1)

def ab_product_bound (a b : ℕ) : ℕ := 12 * (a_shift a + 1) * (b + 1)

noncomputable def shifted_composition_product (f : ℤ[X]) (J l : ℕ) : ℤ[X] :=
  ∏ i ∈ range J, f.comp (X + C ((i * l : ℕ) : ℤ))

def bound_d_H_J_l (d H J l : ℕ) : ℕ := ((d + 1) * H * (J * l + 1) ^ d) ^ J

def aux_bound_with_exponential (K : ℕ → ℕ → ℕ → ℕ) (d H J : ℕ) : ℕ :=
  bound_d_H_J_l d H J (H_shift H) * 2 ^ (J * d) *
      K (J * d) (bound_d_H_J_l d H J (H_shift H)) 0 +
    bound_d_H_J_l d H J (H_shift H)

def aux_linear_combination_bound (d H a b : ℕ) : ℕ :=
  12 * (b + 1) * (a_shift a * H_shift H + d * ab_product_bound a b) + bound_shifted_d_H_b d H b

def aux_power_sum_bound (K : ℕ → ℕ → ℕ → ℕ) (d H a b : ℕ) : ℕ :=
  aux_linear_combination_bound d H a b ^ (a + 1) + ab_product_bound a b * H_shift H +
    9 * aux_bound_with_exponential K d H (ab_product_bound a b) * bound_shifted_d_H_b d H b ^ (4 * a + 5) + 1

def aux_with_k_parameter (K : ℕ → ℕ → ℕ → ℕ) (d H k a b : ℕ) : ℕ :=
  aux_power_sum_bound K d H a b + (3 * (b + 1) * 4 ^ (k * bound_shifted_d_H_b d H b)) ^ (a + 1)

def shifted_dimension_bound (d H : ℕ) : ℕ := bound_base_d_H d H + 2 * d + 2

noncomputable def epsilon_bound_local_density_root_counting (d H k : ℕ) : ℝ := 1 / (2 * 4 ^ (k * shifted_dimension_bound d H))

def specialized_bound_at_zero (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) : ℕ :=
  aux_with_k_parameter K d H k 0 (4 * 4 ^ (k * shifted_dimension_bound d H))

def unit_dimension_bound (K : ℕ → ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  aux_with_k_parameter K 1 1 2 a b

end valuation_height_bounds_4.residue_field_derivations
