module
public import Proofs.sphere_lattice_energy

@[expose] public section

noncomputable section
namespace bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds

def diophantine_quadruple_condition (C : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (B : ℕ) (e z : Fin 4 → ℤ), 1 ≤ B → vector_gcd e = 1 →
  squared_norm e ≤ B → squared_norm z ≤ B →
    ({y : Fin 4 → ℤ | y ≠ 0 ∧ z - y ≠ 0 ∧ e ⬝ᵥ y = 0 ∧ e ⬝ᵥ (z - y) = 0 ∧ y ⬝ᵥ (z - y) = 0 ∧
      squared_norm (primitive_part y) ≤ squared_norm e ∧ squared_norm (primitive_part (z - y)) ≤ squared_norm e}.ncard : ℝ) ≤
      C ε * (B : ℝ) ^ ε

def fourier_coefficient_bound_gowers_sphere_energy_bounds (K : ℝ → ℝ) : Prop := ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  additive_energy 4 n a ≤ K ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2

def orthogonality_from_equal_norm_sum_gowers_sphere_energy_bounds_2 : Prop := ∀ (d : ℕ) (m : ℤ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), squared_norm x₁ = m → squared_norm x₂ = m →
  squared_norm x₃ = m → squared_norm x₄ = m → x₁ + x₂ = x₃ + x₄ →
    (x₁ + x₂) ⬝ᵥ (x₁ - x₃) = 0 ∧ (x₁ + x₂) ⬝ᵥ (x₁ - x₄) = 0 ∧ (x₁ - x₃) ⬝ᵥ (x₁ - x₄) = 0

def gcd_primitive_decomposition : Prop := ∀ (d : ℕ) (x y : Fin d → ℤ),
  0 ≤ vector_gcd x ∧ (∀ i, vector_gcd x ∣ x i) ∧ (x ≠ 0 → 0 < vector_gcd x ∧ vector_gcd (primitive_part x) = 1) ∧
    x = vector_gcd x • primitive_part x ∧ squared_norm (primitive_part (-x)) = squared_norm (primitive_part x) ∧
    (x ⬝ᵥ y = 0 ↔ primitive_part x ⬝ᵥ y = 0 ∨ x = 0) ∧ squared_norm (primitive_part x) ≤ squared_norm x

def determinant_row_operations : Prop := ∀ (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop) (K : ℝ)
  (a : (Fin d → ℤ) → ℂ),
  (∀ p ∈ sphere_integer_points d n, ∀ q ∈ sphere_integer_points d n, ({int_to_zmod_reduction : (Fin d → ℤ) × (Fin d → ℤ) |
    int_to_zmod_reduction.1 ∈ sphere_integer_points d n ∧ int_to_zmod_reduction.2 ∈ sphere_integer_points d n ∧ R p q int_to_zmod_reduction.1 int_to_zmod_reduction.2}.ncard : ℝ) ≤ K) →
  (∀ r ∈ sphere_integer_points d n, ∀ s ∈ sphere_integer_points d n, ({scaled_rational_vector_pair : (Fin d → ℤ) × (Fin d → ℤ) |
    scaled_rational_vector_pair.1 ∈ sphere_integer_points d n ∧ scaled_rational_vector_pair.2 ∈ sphere_integer_points d n ∧ R scaled_rational_vector_pair.1 scaled_rational_vector_pair.2 r s}.ncard : ℝ) ≤ K) →
  quadruple_sum_with_relation d n R a ≤ K * l2_mass_on_sphere d n a ^ 2

def gowers_count_monotonicity_and_subadditivity : Prop := ∀ (d n : ℕ) (R S : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
  (a : (Fin d → ℤ) → ℂ),
  ((∀ x₁ x₂ x₃ x₄, R x₁ x₂ x₃ x₄ → S x₁ x₂ x₃ x₄) → quadruple_sum_with_relation d n R a ≤ quadruple_sum_with_relation d n S a) ∧
  quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => R x₁ x₂ x₃ x₄ ∨ S x₁ x₂ x₃ x₄) a ≤ quadruple_sum_with_relation d n R a + quadruple_sum_with_relation d n S a ∧
  quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => R x₁ x₃ x₂ x₄) a = quadruple_sum_with_relation d n R a

def sphere_quadruple_bounds : Prop := ∀ (d n : ℕ) (a : (Fin d → ℤ) → ℂ),
  quadruple_sum_with_relation d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄)) a ≤
    3 * l2_mass_on_sphere d n a ^ 2

def sumset_degeneracy_trichotomy : Prop := ∀ (d : ℕ) (x₁ x₂ x₃ x₄ : Fin d → ℤ), x₁ + x₂ = x₃ + x₄ →
  (x₁ + x₂ = 0 ∨ x₁ = x₃ ∨ x₁ = x₄) ∨ reduction_ordering (x₁ + x₂) (x₁ - x₃) (x₁ - x₄) ∨
    reduction_ordering (x₁ - x₃) (x₁ + x₂) (x₁ - x₄) ∨ reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)

def orthogonal_decomposition : Prop := ∀ C : ℝ → ℝ, diophantine_quadruple_condition C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  quadruple_sum_with_relation 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ + x₂) (x₁ - x₃) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2

def epsilon_power_bound_case2 : Prop := ∀ C : ℝ → ℝ, diophantine_quadruple_condition C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ), 1 ≤ n →
  quadruple_sum_with_relation 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₃) (x₁ + x₂) (x₁ - x₄)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2

def epsilon_power_bound_case3 : Prop := ∀ C : ℝ → ℝ, diophantine_quadruple_condition C → ∀ ε > (0 : ℝ), ∀ (n : ℕ) (a : (Fin 4 → ℤ) → ℂ),
  1 ≤ n → quadruple_sum_with_relation 4 n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄ ∧ reduction_ordering (x₁ - x₄) (x₁ + x₂) (x₁ - x₃)) a ≤
    C ε * 4 ^ ε * (n : ℝ) ^ ε * l2_mass_on_sphere 4 n a ^ 2

end bounded_height_framework.divisor_bound_lattice_geometry.gowers_sphere_energy_bounds
