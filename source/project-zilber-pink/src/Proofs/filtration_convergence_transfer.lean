import Proofs.valuation_ring_lift
import Proofs.valuation_galois

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
open Matrix almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.valuation_frobenius_approximation

structure height_growth_structure {G ι : Type} [Group G] (Γ Δ 𝒦 : Subgroup G) (𝒥 : ℕ → Subgroup G) (δ : ι → G) : Prop where
  inf : Δ ⊓ 𝒦 = Γ
  mem : ∀ i, δ i ∈ 𝒦
  top_divides_y0 : Antitone 𝒥 ∧ ∀ j, 𝒥 j ≤ 𝒦 ∧ ∀ k ∈ 𝒦, ∀ a ∈ 𝒥 j, k * a * k⁻¹ ∈ 𝒥 j
  jet_universe_contains_special_set : ∀ i, ∀ η ∈ Δ, (∀ j, ∃ a ∈ Γ ⊓ 𝒥 j, δ i * (a * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ
  unit_from_truncation : ∀ η ∈ Δ, ∀ j, ∃ j', ∀ a ∈ 𝒥 j', η * a * η⁻¹ ∈ 𝒥 j
  fin : ∀ j, ∃ N, 0 < N ∧ ∀ i, δ i ^ N ∈ 𝒥 j
  int : ∀ η ∈ Δ, ∀ η' ∈ Δ, ∀ N, 0 < N → ∃ j, ∀ γ ∈ Γ, ∀ s, s = η' * γ * η → (∀ i, δ i ^ N * s * (δ i ^ N)⁻¹ * s⁻¹ ∈ 𝒥 j) →
    ∀ i (l : ℕ), η * ((δ i ^ l)⁻¹ * s) * η⁻¹ ∈ 𝒦 → s ∈ 𝒦
  tower_one_lower_bound : ∀ i N, 0 < N → ∃ η ∈ Δ, η * δ i ^ N * η⁻¹ ∉ 𝒦
def convergence_or_escape_condition_transfer_structure_and_integral_closure : Prop := universal_property_at_level_3 fun T m _ V p _ _ _ _ r _ => ∀ x s δ Φ φ Δ, compatible_family_truncated_gauge_approximation p r x s δ Φ φ → m.rational_point_def algebraic_closure_Q_in_C x → peirce_condition m V Δ → m.Γ ≤ Δ →
  (∀ i, ∀ η ∈ Δ, (∃ γ ∈ m.Γ, δ i * (γ * η) * (δ i)⁻¹ ∈ Δ) ∧ ∃ γ ∈ m.Γ, (δ i)⁻¹ * (γ * η) * δ i ∈ Δ) → is_clearable_by_scaling m V Δ x ∨ ∃ i N, 0 < N ∧
    ∀ η a : ℕ → T.G, (∀ k, η k ∈ Δ ∧ a k ∈ m.Γ ∧ η (k + 1) = δ i * (a k * η k) * (δ i)⁻¹) → m.congruent_mod_n V m.Γ (η N • x) (η 0 • x)
def local_approximation_and_group_action : Prop := universal_property_at_level_3 fun _ m _ V p _ _ _ _ r _ => m.integrality_expansion V → ∀ s g Φ φ A y y', polynomial_function_family p s g Φ r r φ → fintype_index m m g⁻¹ ≤ p + 1 → OpSubgroupStructure m A → m.frame_structure_pade_approximation_main V A →
  (∀ a ∈ A, g * a * g⁻¹ ∈ m.Γ → g * a * g⁻¹ ∈ A) → m.rational_point_def algebraic_closure_Q_in_C y → m.rational_point_def algebraic_closure_Q_in_C y' → m.congruent_mod_n V A y y' → m.triplet_structure V (s • g • y) →
    m.triplet_structure V (s • g • y') → m.congruent_mod_n V A (s • g • y) (s • g • y')
def nullstellensatz_closure : Prop := universal_property_at_level_3 fun _ m _ V p _ _ _ _ r _ => m.integrality_expansion V → ∀ x s δ Φ φ Δ 𝒦 𝒥, compatible_family_truncated_gauge_approximation p r x s δ Φ φ → m.rational_point_def algebraic_closure_Q_in_C x → peirce_condition m V Δ →
  height_growth_structure m.Γ Δ 𝒦 𝒥 δ → (∀ i, fintype_index m m (δ i)⁻¹ ≤ p + 1) → (∀ j, OpSubgroupStructure m (m.Γ ⊓ 𝒥 j) ∧ m.frame_structure_pade_approximation_main V (m.Γ ⊓ 𝒥 j)) → is_clearable_by_scaling m V Δ x
def gl_n_over_l : Prop := uniform_property_wrapper fun _ 𝔱 ρ M T o m => group_action_analytic_solution fun r _ => contraction_like_map fun p v => ∀ (δ : Fin T.n → T.G) Δ, fast_growing_structure o (power_equivalence_condition _ r M) Δ →
  (∀ j, matrix_degree_bounded.toroidal_decomposition_data v 𝔱 M (ρ.e (ρ.J (j.cast o.can.2), 1)) (o.mat (δ j)) ∧ ∀ N ∈ T.Op, (N.subgroupOf m.Γ).Normal →
    (∀ γ ∈ N, γ ∈ m.Γ → (δ j)⁻¹ * γ * δ j ∈ m.Γ) → p ∣ N.relIndex m.Γ) →
  ∃ Δ' ≤ Δ, ∃ 𝒦 𝒥, height_growth_structure m.Γ Δ' 𝒦 𝒥 δ ∧ ∀ j, OpSubgroupStructure m (m.Γ ⊓ 𝒥 j) ∧ ¬ p ∣ (m.Γ ⊓ 𝒥 j).relIndex m.Γ

end almost_complex_lattice_automorphic.transfer_structure_and_integral_closure
