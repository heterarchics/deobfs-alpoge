module
public import Proofs.pair_data_pivot_conditions
public import Proofs.table_frame_compatibility

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module diophantine_approximation_height_bounds Polynomial IntermediateField valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

def scaled_power_quotient {F : Type} [Field F] (x u : F) (m n : ℕ) : F := x * u ^ m / u ^ n

def bounded_difference_condition {F ι : Type} [Field F] (w : AbsoluteValue F ℝ) (u : F) (a : ι → F) (m n : ι → ι → ℕ) : Prop :=
  ∀ i j, i ≠ j → w (scaled_power_quotient (a j - a i) u (m i j) (n i j)) ≤ 1 ∧
    w (u / scaled_power_quotient (a j - a i) u (m i j) (n i j)) ≤ 1

variable {s : graph_data_with_weight_condition} {d : ℕ} {la : s.σ.Γ → bounded_by_Q s.σ.g d} {X : geometric_setup_linear_recurrence_and_polynomial_bounds s.σ.g d}
  {e : Fin (basis_count_formula s.σ.g d) → X.K} {ψ φ : Type}

open Classical in
def extended_structure_with_pivot.loc_scale (c : extended_structure_with_pivot s ψ φ) {R : Type} [CommRing R] (q computable_inv_computable_function_closure_2 : R) (f : φ) : extended_fiber_index s.σ.g → R
  | .inl i => if i = c.pivot_to_indexed_pair then q ^ (8 * (8 * s.σ.g - 8) * c.ε f) else computable_inv_computable_function_closure_2 ^ (c.A * c.ε f)
  | .inr true => 1
  | .inr false => 0

def graph_data_with_weight_condition.height_bound_expression_linear_recurrence_and_polynomial_bounds (s : graph_data_with_weight_condition) : ℝ :=
  lagrange_coeff_norm_sum s.local_height_error_bound * 2 ^ (s.σ.degree_param_map_ring_hom_group * s.β.d) *
    (((s.β.r : ℝ) + 2) ^ s.β.r) ^ (s.σ.degree_param_map_ring_hom_group * s.β.d + Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) + (s.β.r + 2)

namespace global_covering_structure

variable (C : global_covering_structure la X e)

structure spectrum_parameters (lam : fiber_index_type s.σ.g → ℝ) (B : ℝ) (R A U q : ℕ) : Prop where
  U_ge_two : 2 ≤ U
  prime_pow_ge_two : 2 ≤ q
  small : ∀ l ∈ X.S, FinitePlace.mk l (U : X.F) < 1 ∧ ∀ i j, i ≠ j →
    |Real.log (FinitePlace.mk l (C.a j - C.a i))| ≤ R * |Real.log (FinitePlace.mk l (U : X.F))|
  cubic_growth_dominance : ∀ (v : InfinitePlace X.F) i j, i ≠ j → |Real.log (v (C.a j - C.a i))| ≤ R * Real.log U
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  lam_bound_exp : ∀ i, lam i ≤ (q : ℝ) ^ A
  modified_energy_functional : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U

structure extended_spectrum_data (c : extended_structure_with_pivot s ψ φ) (lam : fiber_index_type s.σ.g → ℝ) (B : ℝ) where
  U : ℕ
  q : ℕ
  spectrum_decomp : HeightOneSpectrum (𝓞 X.F) → ψ ⊕ φ
  phi_map : InfinitePlace X.F → φ
  U_ge_two : 2 ≤ U
  prime_pow_ge_two : 2 ≤ q
  pow_le : (q : ℝ) ^ (8 * (8 * s.σ.g - 8)) ≤ Real.exp B
  lam_bound_exp : ∀ i, lam i ≤ (q : ℝ) ^ c.A
  modified_energy_functional : B / (32 * (8 * s.σ.g - 8 : ℕ)) ≤ Real.log q - 2 * Real.log U
  h_lambda_bound_3 : lam c.pivot_to_indexed_pair ≤ Real.exp (-B)
  good : ∀ l ∉ X.S, ∃ p, spectrum_decomp l = .inl p ∧ C.pair l = (c.first p, c.second p)
  used : ∀ p, ∃ l ∉ X.S, C.pair l = (c.first p, c.second p)
  bad_locus : ∀ l ∈ X.S, ∃ f, spectrum_decomp l = .inr f ∧ c.ε f = 0 ∧ c.pivot_target_set f = C.height_one_index_set l ∧
    bounded_difference_condition (FinitePlace.mk l).1 (U : X.F) C.a (c.raise f) (c.lower f)
  infinite : ∀ v, c.ε (phi_map v) = 1 ∧ c.pivot_target_set (phi_map v) = C.infinite_place_index_set v ∧
    bounded_difference_condition v.1 (U : X.F)⁻¹ C.a (c.raise (phi_map v)) (c.lower (phi_map v))

structure canonical_table_structure (c : extended_structure_with_pivot s ψ φ) (f : fiber_index_type s.σ.g → X.K) (U q : ℕ) (t : full_data_linear_recurrence_and_polynomial_bounds s ψ φ X.F) : Prop where
  proj_to_spec_satisfies_scheme_covering : C.ring_aut_extension_structure f t.base
  U_eq : t.base.U = U
  base_inverse : t.base.h_coefficient_2 = (U : X.F)⁻¹
  twisted_bilinear_form_eval : t.base.q = q
  inv_computable : t.base.computable_inv_computable_function_closure_2 = (q : X.F)⁻¹
  canonical : ∀ i η, (t.classes.table i η).weight_function_structure (C.build_frame η)
    fun j => c.loc_scale (q : X.F) (q : X.F)⁻¹ i j • C.scalar_family_evaluation f η j
  fiber_count_function_evaluation : ∀ i j k, t.part i j k = scaled_power_quotient (C.a k - C.a j) (t.small c i) (c.raise i j k) (c.lower i j k)
  table_eq_small_div_part : ∀ i j k, t.coeff_map_4 i j k = t.small c i / t.part i j k
  pair : ∀ p, ∀ l ∉ X.S, C.pair l = (c.first p, c.second p) → ∀ z ∈ t.curry_at_pair c (.inl p), FinitePlace.mk l z ≤ 1

end global_covering_structure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
