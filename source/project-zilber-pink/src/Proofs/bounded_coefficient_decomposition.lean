import Proofs.graded_algebra_submonoids
import Proofs.bounded_field_degree_2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [fast_growing_bounds_algebraic.bounded_field_degree_framework.sc_extended_class]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition
open Matrix IsLocalRing
open frobenius_lift_framework (graded_structure is_clearable_by_scaling Eqv map_to_real_x)
open Lie (is_good_transform commutator_x)
variable {n l : ℕ} (H : graded_structure n l) {R : Type} [CommRing R]
variable (Λ : lie_algebra_basis_structure l) (A : Subring R)
def bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh : ℕ) (Sₜ : fast_growing_bounds_algebraic.Y.bound_predicate) (P : ∀ {n l : ℕ}, graded_structure n l → ℕ → lie_algebra_basis_structure l → Prop) : Prop := ∀ n l (H : graded_structure n l), Std H → fast_growing_bounds_algebraic.Y.root_system_parameters ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds n).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds l).tower_le_prod ((fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds H).tower_le_prod (Sₜ)))) term_lkhxgh fast_growing_bounds_algebraic.Y.theta_function_properties_trace_identities_and_valuation_bounds fun c => 0 < c ∧ ∀ Λ, P H c Λ
theorem bounded_coefficient_existence_algebraic_group_decomposition.up {pad_dim term_lkhxgh shift_le_out_inst : ℕ} {Sₜ s_t_2 : fast_growing_bounds_algebraic.Y.bound_predicate} {P} (shift_le_inst : bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := pad_dim) (Sₜ := s_t_2) P) [h_eq_10 : fast_growing_bounds_algebraic.Y.shift_le_out Sₜ s_t_2 shift_le_out_inst]
    [fast_growing_bounds_algebraic.Y.Le (Nat.add pad_dim shift_le_out_inst) term_lkhxgh] : bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := term_lkhxgh) (Sₜ := Sₜ) P := @fun x0 x1 c0_prime_bound n0_times_c0_cubed_bound => (@shift_le_inst x0 x1 c0_prime_bound n0_times_c0_cubed_bound).lift h_eq_10
def graded_ring_structured_existence : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (R : Type) [CommRing R] (A : Subring R), base_change_data c A → H.K A = G H ⊤ A ∧
  (∀ g ∈ G H Λ A, is_good_transform H.L g ∧ (∀ i j, g i j ∈ A) ∧ ∃ g' ∈ G H Λ A, g * g' = 1) ∧ ∀ i, H.wt i ≠ 0 →
    (∀ a b : R, x H i a * x H i b = x H i (a + b)) ∧ (∃ j, H.wt i + H.wt j = 0) ∧
    (∀ ν (u : Rˣ) (a : R), H.nat_poly_bound_growth_bound_predicates ν u * x H i a = x H i ((u ^ (H.wt i ⬝ᵥ ν) : Rˣ) * a) * H.nat_poly_bound_growth_bound_predicates ν u) ∧ ∀ j, H.wt j ≠ 0 →
      (H.wt i + H.wt j ≠ 0 → ∀ a ∈ A, ∀ b ∈ A, ∃ y ∈ U H A {v | ∃ p q : ℕ, v = (p + 1) • H.wt i + (q + 1) • H.wt j},
        x H i a * x H j b = x H j b * x H i a * y) ∧
      (H.wt i + H.wt j = 0 → ∃ (m : ℤ) (ν : _), m ∣ c.factorial ∧ H.wt i ⬝ᵥ ν = 2 ∧ ∀ (a b : R) (u : Rˣ),
        2 * u.1 = 2 + m * a * b → x H i a * x H j b = x H j (b * u⁻¹.1) * H.nat_poly_bound_growth_bound_predicates ν u * x H i (a * u⁻¹.1))
def integral_lattice_basis_property : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c _ => ∃ 𝒟 : Finset (sq_matrix _ ℤ), (∀ δ ∈ 𝒟, ∀ i j, δ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R], base_change_data c (⊤ : Subring R) → ∀ g : sq_matrix _ R,
    is_good_transform H.L g ↔ ∃! δ, δ ∈ 𝒟 ∧ ∃ k ∈ H.K (⊤ : Subring R), (c.factorial : R) • g = δ.map (Int.cast : ℤ → R) * k
def group_decomposition_property_algebraic_group_decomposition : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), base_change_data c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ((∀ i j, g i j ∈ O) → g ∈ G H Λ O.toSubring) ∧
    ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring F) 1, ∃ t ∈ T H (⊤ : Subring F), ∃ k ∈ G H Λ O.toSubring, g = u * t * k
def cartan_decomposition_property : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F) ϖ, discrete_valuation_ring_with_uniformizer O ϖ → base_change_data c O.toSubring →
  ∀ g ∈ G H Λ (⊤ : Subring F), ∃! ν, (∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν) ∧
    ∃ k ∈ G H Λ O.toSubring, ∃ k' ∈ G H Λ O.toSubring, g = k * H.nat_poly_bound_growth_bound_predicates ν ϖ * k'
def torus_conjugation_property : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (F : Type) [Field F] (O : ValuationSubring F), base_change_data c O.toSubring → ∀ d ∈ O,
  ∀ η ∈ T H (⊤ : Subring F), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∃ b ∈ O, b * (η i i - 1) = d) → ∀ g ∈ G H Λ (⊤ : Subring F),
    ∀ k ∈ G H Λ O.toSubring, η * g = g * k → ∃ t ∈ T H (⊤ : Subring F), ∀ i j, d ^ c * (t * g) i j ∈ O ∧ d ^ c * (t * g)⁻¹ i j ∈ O
def adic_completeness_property : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (O : Type) [CommRing O] (I : Ideal O) [IsAdicComplete I O] [IsLocalRing O],
  base_change_data c (⊤ : Subring O) → (∀ t₀ ∈ T H (⊤ : Subring O), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring O), comparison_condition I g t₀ → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ t ∈ T H (⊤ : Subring O), comparison_condition I k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : vec_2 _ O, cartan_involution_structure H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L O y₀ i i)) → (∀ i, (y - y₀) i ∈ I) →
    ∃ k ∈ H.K (⊤ : Subring O), comparison_condition I k 1 ∧ cartan_involution_structure H (k *ᵥ y)
def algebraically_closed_property : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (k : Type) [Field k] [IsAlgClosed k], base_change_data c (⊤ : Subring k) →
  (∀ g ∈ G H Λ (⊤ : Subring k), ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H (⊤ : Subring k), ∃ u ∈ p_adic_field_data H Λ (⊤ : Subring k) 1, h * g = t * u * h ∧ t * u = u * t) ∧
  (∀ y : vec_2 _ k, Module.End.IsSemisimple (toLin' (ad H.L k y)) → ∃ h ∈ H.K (⊤ : Subring k), cartan_involution_structure H (h *ᵥ y)) ∧
  ∀ t ∈ T H (⊤ : Subring k), ∀ t' ∈ T H (⊤ : Subring k), ∀ h ∈ G H Λ (⊤ : Subring k), h * t = t' * h → ∃ w ∈ N H Λ (⊤ : Subring k), w * t = t' * w
def frobenius_twist_property : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
  [IsAdicComplete (maximalIdeal O) O] [IsAlgClosed (ResidueField O)] (σ : O →+* O) (q : ℕ) (θ : sq_matrix _ O), 2 ≤ q →
  base_change_data c (⊤ : Subring O) → (∀ a, σ a - a ^ q ∈ maximalIdeal O) → is_good_transform H.L θ →
  (∀ i j, θ i j ≠ 0 → (H.wt i ∈ Λ ↔ H.wt j ∈ Λ)) → ∀ g ∈ G H Λ (⊤ : Subring O), ∃ h ∈ G H Λ (⊤ : Subring O), h * g * θ = θ * h.map σ
def primitive_root_twist_property : Prop := bounded_coefficient_existence_algebraic_group_decomposition (term_lkhxgh := (fast_growing_bounds_algebraic.Y.tower_10_pow_100 1)) (Sₜ := fast_growing_bounds_algebraic.Y.bound_predicate.top) fun H c Λ => ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O]
  [IsAlgClosed (ResidueField O)] (τ : O →+* O) (e : ℕ) (ζ : Oˣ), base_change_data c (⊤ : Subring O) → IsUnit (e : O) →
  IsPrimitiveRoot (residue O ζ) e → ζ ^ e = 1 → τ ^ e = 1 → (∀ a, τ a - a ∈ maximalIdeal O) → ∀ g ∈ G H Λ (⊤ : Subring O),
    ((List.range e).map fun j => g.map (τ ^ j : O →+* O)).prod = 1 → ∃ k ∈ G H Λ (⊤ : Subring O), ∃ ν, k * g = H.nat_poly_bound_growth_bound_predicates ν ζ * k.map τ
end almost_complex_lattice_automorphic.algebraic_group_decomposition
