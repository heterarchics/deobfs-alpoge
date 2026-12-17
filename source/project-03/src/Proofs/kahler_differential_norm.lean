module
public import Proofs.smooth_variety_rational_points

@[expose] public section

namespace bounded_height_framework.V.extended_scheme_height_properties

open AlgebraicGeometry NumberField Module MvPolynomial

def interleave_theta_powers {k F : Type} [Field k] [NumberField k] [Field F] [Algebra k F] (M : ℕ) (θ : 𝓞 k)
    (y : Fin (M + 1) → F) (j : Fin (2 * M + 1 + 1)) : F :=
  y ⟨j / 2, by have := j.isLt; omega⟩ * algebraMap k F (θ : k) ^ (j.val % 2)

def kahler_differential_determinant_condition {k K : Type} [Field k] [Field K] [Algebra k K] [CharZero K] {n : ℕ}
    (shift_deriv : Basis (Fin n) K (Derivation ℚ K K)) (E : ⋀[K]^n Ω[K⁄k] →ₗ[K] K) : Prop :=
  ∀ v : Fin n → K, E (exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (v i)) =
    (Matrix.of fun i j => shift_deriv j (v i)).det

namespace V_structure

variable {k : Type} [Field k] [NumberField k] (V : V_structure k)

instance charZero_instance_V_K : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

noncomputable def weighted_product_term (θ : 𝓞 k) : Fin (2 * V.M + 1 + 1) → V.K :=
  interleave_theta_powers V.M θ fun i => V.coord i / V.coord 0

theorem normalized_coord_zero_is_one (θ : 𝓞 k) : V.weighted_product_term θ 0 = 1 := by
  simp [weighted_product_term, interleave_theta_powers, div_self (V.elem_map_nonzero 0)]

theorem normalized_coord_nonzero (θ : 𝓞 k) (hθ : θ ≠ 0) (j : Fin (2 * V.M + 1 + 1)) :
    V.weighted_product_term θ j ≠ 0 := by
  have h : (θ : k) ≠ 0 := by exact_mod_cast hθ
  exact mul_ne_zero (div_ne_zero (V.elem_map_nonzero _) (V.elem_map_nonzero 0))
    (pow_ne_zero _ ((map_ne_zero (algebraMap k V.K)).2 h))

def polynomial_local_integrality (θ : 𝓞 k) (D : V.X.IdealSheafData)
    (g : MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ) : Prop :=
  ∀ x ∈ D.support, ∀ j : Fin (2 * V.M + 1 + 1),
    x ∈ (V.adjoin_subalgebra ⟨j / 2, by have := j.isLt; omega⟩).1 →
    ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk x),
      algebraMap _ V.K c = aeval (fun i => V.weighted_product_term θ i / V.weighted_product_term θ j) g

def unit_like_element (D : V.X.IdealSheafData) (x : V.X) (u : V.K) : Prop :=
  u ≠ 0 ∧ is_function_field_element x u ∧ ∀ f : V.K, is_function_field_element x f →
    (∀ z : V.X, z ⤳ x → z ∈ D.support →
      ∃ c ∈ IsLocalRing.maximalIdeal (V.X.presheaf.stalk z), algebraMap _ V.K c = f) →
    is_function_field_element x (f * u⁻¹)

structure pair_data_linear_recurrence_and_polynomial_bounds (D : V.X.IdealSheafData) where
  θ : 𝓞 k
  theta_ne_zero : θ ≠ 0
  adjoin_theta_eq_top_2 : IntermediateField.adjoin ℚ {(θ : k)} = ⊤
  adjoin_normalized_coords_eq_top : IntermediateField.adjoin ℚ (Set.range (V.weighted_product_term θ)) = ⊤
  shift_deriv : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (2 * V.M + 1 + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  valuation_lt_one_iff_membership : ∀ j, V.polynomial_local_integrality θ D (g j)
  span : ∀ G e, G.IsHomogeneous e → V.polynomial_local_integrality θ D G → G ∈ Ideal.span (Set.range g)
  proper : ∃ j, aeval (V.weighted_product_term θ) (g j) ≠ 0

variable {V}

noncomputable def pair_data_linear_recurrence_and_polynomial_bounds.to_pair {D : V.X.IdealSheafData} (d : V.pair_data_linear_recurrence_and_polynomial_bounds D) : diophantine_approximation_height_bounds.Pair where
  K := V.K
  M := 2 * V.M + 1
  x := V.weighted_product_term d.θ
  x_zero := V.normalized_coord_zero_is_one d.θ
  x_ne := V.normalized_coord_nonzero d.θ d.theta_ne_zero
  adjoin_eq_top_3 := d.adjoin_normalized_coords_eq_top
  n := V.dim
  shift_deriv := d.shift_deriv
  r := d.r
  g := d.g
  deg := d.deg
  homogeneous := d.homogeneous
  proper := d.proper

end V_structure

end bounded_height_framework.V.extended_scheme_height_properties
