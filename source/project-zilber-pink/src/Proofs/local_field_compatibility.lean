import Proofs.frobenius_lift_solutions

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open Matrix IsLocalRing
open frobenius_lift_framework (graded_structure)
structure bounded_degree_condition_witness_weighted_valuation (p ε : ℕ) (K F : Type) [Field K] [Field F] where
  ι : K →+* F
  W : ValuationSubring K
  O : ValuationSubring F
  ϖ : Kˣ
  v : Fˣ
  ζ : Fˣ
  σ : K ≃+* K
  s : F ≃+* F
  τ : F ≃+* F
  int : ∀ a, ι a ∈ O ↔ a ∈ W
  laurent_quotient_is_power_series : algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer W ϖ ∧ algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer O v ∧ ϖ.1 = p ∧ v.1 ^ ε = p ∧ p.Prime ∧ 0 < ε
  exists_compl_x : IsAdicComplete (maximalIdeal W) W ∧ IsAdicComplete (maximalIdeal O) O ∧ IsAlgClosed (ResidueField W) ∧
    IsAlgClosed (ResidueField O)
  p_adic_main_theorem : (∀ a, s (ι a) = ι (σ a)) ∧ s v = v ∧ τ v = ζ * v ∧ τ ζ = ζ ∧ τ ^ ε = 1 ∧ ζ ^ ε = 1 ∧ (∀ x, τ x = x ↔ ∃ a, ι a = x) ∧
    ∀ i : ℕ, (ζ.1 ^ i - 1) / v ∈ O → ε ∣ i
  iso : ∀ x, (s x ∈ O ↔ x ∈ O) ∧ (τ x ∈ O ↔ x ∈ O) ∧ (x ∈ O → (s x - x ^ p) / v ∈ O ∧ (τ x - x) / v ∈ O ∧
    ∃ P : Polynomial W, P.eval₂ (ι.comp W.subtype) v = x)
variable {p : ℕ} (e : Loc p)
def Loc.matroid_isomorphism (τ : ℂ ≃+* ℂ) : Prop := ∀ a, e.v.ν (τ a) = e.v.ν a
structure Loc.compatibility_condition_extension_data_boundedness {ε : ℕ} {F : Subfield ℂ} (T : bounded_degree_condition_witness_weighted_valuation p ε e.K F) : Prop where
  base : (∀ a, (T.ι a : ℂ) = a) ∧ T.W = e.W ∧ T.ϖ = e.ϖ ∧ T.σ = e.σ ∧ ∀ x : F, x ∈ T.O ↔ e.v.ν x ≤ 1
  ext : ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ∃ τ, e.matroid_isomorphism τ ∧ ∀ x : F, (g x : ℂ) = τ x
  root : ∀ d, d ∣ ε → ∀ (Γ : Subgroup (ℂ ≃+* ℂ)) (Q : Type) [Group Q] (φ : Γ →* Q), (∀ τ, τ ∈ Γ ↔ e.matroid_isomorphism τ ∧ ∀ a ∈ e.K, τ a = a) →
    Nat.card Q ∣ d → ∀ x, IsAlgebraic e.K x → (∀ τ, φ τ = 1 → τ.1 x = x) → x ∈ F ∧
      (x ≠ 0 → ∃ r : ℤ, e.v.ν x = e.v.ν (T.v.1 : F) ^ ((ε / d : ℕ) * r))
def torus_fourier_theta_series : Prop := ∀ p (e : Loc p) (F : IntermediateField e.K ℂ) (x y : ℂ), Algebra.IsAlgebraic e.K F → IsAlgebraic F x →
  Polynomial.aeval y (minpoly F x) = 0 → ∃ τ, e.matroid_isomorphism τ ∧ (∀ a ∈ F, τ a = a) ∧ τ x = y
def existence_of_ramified_extension : Prop := ∀ p (e : Loc p) ε, 0 < ε → ε < p → ∃ (F : Subfield ℂ) (T : bounded_degree_condition_witness_weighted_valuation p ε e.K F), e.compatibility_condition_extension_data_boundedness T
def local_main_implication : Prop := loc_global_hypotheses → torus_fourier_theta_series → existence_of_ramified_extension
def subfield_integral_element : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H c Λ => ∀ (K F : Type) [Field K] [Field F] (ι : K →+* F), algebraic_group_decomposition.base_change_data c (⊤ : Subring K) →
  ∀ g : sq_matrix _ K, g.map ι ∈ algebraic_group_decomposition.G H Λ ⊤ → g ∈ algebraic_group_decomposition.G H Λ ⊤
def m_def_14 : Prop := ∀ s : approx_condition_A, ∃ ε c, 0 < ε ∧ ∀ p (e : Loc p), e.toapprox_condition_A = s → c < p → ∀ (F : Subfield ℂ) (T : bounded_degree_condition_witness_weighted_valuation p ε e.K F), e.compatibility_condition_extension_data_boundedness T →
  ∀ Λ ϱ (B : ℕ), e.toroidal_decomposition_data Λ ϱ → (∀ i j, e.v.ν (ϱ i j) ≤ p ^ B) → ∃ t ∈ algebraic_group_decomposition.T e.H ⊤, ∃ bound_3 ∈ algebraic_group_decomposition.G e.H Λ (⊤ : Subring F),
    bound_3.map F.subtype = ϱ * t ∧ (∀ i j, (p : F) ^ (c * B) * bound_3 i j ∈ T.O) ∧
      ∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), bound_3⁻¹ * bound_3.map g ∈ algebraic_group_decomposition.N e.H Λ T.O.toSubring
def condition_implies_main : Prop := subfield_integral_element → m_def_14
def lub_bound_property : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun H c Λ => ∀ μ, (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → ∀ (F : Type) [Field F] (O : ValuationSubring F) (v : Fˣ),
  algebraic_group_decomposition.discrete_valuation_ring_with_uniformizer O v → algebraic_group_decomposition.base_change_data c O.toSubring → ∀ k ∈ algebraic_group_decomposition.G H Λ O.toSubring, (∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → k i j / v ∈ O) →
    ∃ Z : vec_2 _ F, main_arithmetic_geometry_results H μ Λ Z ∧ (∀ i, Z i / v ∈ O) ∧ strict_weight_vanishing H μ (k * ex H Z)
def poly_q {n : ℕ} {F : Type} [Field F] (O : ValuationSubring F) (v : Fˣ) (k : sq_matrix n F) : Prop := ∀ i j, (k - 1) i j / v ∈ O
def reduction_and_galois_descent : Prop := algebraic_group_decomposition.holds_free_lattice_evaluation fun {n _} H c Λ => ∀ p ε (K F : Type) [Field K] [Field F] (T : bounded_degree_condition_witness_weighted_valuation p ε K F) μ b ϱ, c + 2 * ε < p →
  (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → diophantine_valuation_approximation.parameter_conditions H Λ T.W.toSubring T.ϖ μ b → b.map T.σ = b → ϱ ∈ algebraic_group_decomposition.G H Λ ⊤ →
  ϱ⁻¹ * b.map T.ι * ϱ ∈ algebraic_group_decomposition.T H ⊤ → (∀ g ∈ ({T.s, T.τ} : Set (F ≃+* F)), ϱ⁻¹ * ϱ.map g ∈ algebraic_group_decomposition.N H Λ T.O.toSubring) →
  ∃ h ∈ algebraic_group_decomposition.G H Λ (⊤ : Subring K), (∃ k ∈ algebraic_group_decomposition.G H Λ T.W.toSubring, h⁻¹ * b * h.map T.σ = k * H.nat_poly_bound_growth_bound_predicates μ T.ϖ) ∧
    (∀ i j, (p : F) * (ϱ⁻¹ * h.map T.ι) i j ∈ T.O) ∧
    (∀ j ∈ algebraic_group_decomposition.G H Λ (⊤ : Subring K), poly_q T.O T.v (ϱ⁻¹ * j.map T.ι * ϱ) → h⁻¹ * j * h ∈ algebraic_group_decomposition.G H Λ T.W.toSubring) ∧
    h⁻¹ * h.map (T.σ ^ (n.factorial * ε.factorial * (p ^ (n.factorial * ε.factorial) - 1)) : K ≃+* K) ∈ algebraic_group_decomposition.G H Λ T.W.toSubring ∧
    ∃ w ∈ algebraic_group_decomposition.N H Λ (⊤ : Subring F), ∃ k ∈ algebraic_group_decomposition.G H Λ T.O.toSubring, poly_q T.O T.v k ∧ strict_weight_vanishing H μ ((ϱ * w)⁻¹ * h.map T.ι * k)
def main_implication_chain_two_group_action_analytic_solution : Prop := algebraic_group_decomposition.frobenius_twist_conjugation → algebraic_group_decomposition.primitive_root_conjugation → reduction_and_galois_descent
def final_implication_chain_p_adic_valuation_galois_2 : Prop := existence_of_ramified_extension → subfield_integral_element → m_def_14 → lub_bound_property → reduction_and_galois_descent → base_data_existence_prop

end almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
