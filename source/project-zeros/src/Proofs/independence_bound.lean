module

public import Proofs.scalar_isometry_preservation
public import Proofs.group_action_invariance
public import Proofs.bilinear_estimate_bound
public import Proofs.norm_group_action_properties
public import Proofs.distance_bound_under_strategy
public import Proofs.approx_triangle_inequality

@[expose] public section

noncomputable section

namespace spectral_character_approximation.matroid_extension

open entropy_decomposition_determinant entropy_decomposition_determinant.normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field spectral_character_approximation.matroid_extension.ring_like_structure_on_relation
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : masking_structure L} {p : place_type_measure_minkowski_constructions L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

theorem membership_implies_bound (hℓ : ∀ i, norm_from_origin (ℓ i).1 ≤ ρ / 2 ∧ norm_from_origin (ℓ i).2 ≤ ρ / 2) (ho : o ≤ ρ / 2) :
    ∀ y u : h.W.M.F, (y, u) ∈ perturbed_pair_set h.toExt ℓ o → choice_admissibility h.toExt ρ y ∧ choice_admissibility h.toExt ρ u := by
  intro y u hq
  obtain ⟨hy0, hu0, i, g, hy, hu⟩ := hq
  have key : ∀ x z : h.W.M.F, dist x (g • z) ≤ o → norm_from_origin z ≤ ρ / 2 → norm_from_origin x ≤ ρ := by
    intro x z hd hz
    have hg : dist (g • z) 0 = norm_from_origin z := by
      unfold norm_from_origin
      conv_lhs => rw [← smul_zero_eq_zero_indexed_family_kernel_3 (X := h.W.M.F) g]
      exact _root_.dist_smul g z 0
    have ht : norm_from_origin x ≤ dist x (g • z) + dist (g • z) 0 := dist_triangle x (g • z) 0
    linarith
  exact ⟨⟨hy0, key y _ hy (hℓ i).1⟩, hu0, key u _ hu (hℓ i).2⟩

namespace mirror_pair_structure

structure weak_weight_structure (U : mirror_pair_structure h p ℓ A ρ o) (γ : ℝ) : Prop where
  sup : (A * ρ) ^ 2 / (2 * U.t) + (U.e + U.κ) + 8 * A * ρ * U.θ ≤ A * γ
  birkhoff_bounded_difference : U.r * √(2 * (U.e + U.κ)) + U.ε + A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  drop : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
    A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ
  sub : (A * (ρ + U.θ) + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + A * U.θ * (20 * ρ + 10 * U.θ) ≤ A * γ
  main_inequality_decay : 2 * ρ * (U.e + 2 * U.θ) ≤ γ
  strip : 2 * ρ * ((ρ + U.θ + U.r) ^ 2 / (2 * U.t) + 4 * U.ε +
    5 * U.r * √(U.r' + 1) * (U.e + 2 * U.κ) ^ (1 / 4 : ℝ) + U.κ +
    (U.r + 2 * (ρ + U.θ)) * √(2 * (U.e + U.κ)) + 10 * U.θ * (ρ + U.θ + 1)) ≤ γ

theorem indep_2 (U : mirror_pair_structure h p ℓ A ρ o) (hρ : 1 ≤ ρ) (hℓ : ∀ i, norm_from_origin (ℓ i).1 ≤ ρ / 2 ∧ norm_from_origin (ℓ i).2 ≤ ρ / 2)
    (ho : o ≤ ρ / 2) {γ : ℝ} (hb : U.weak_weight_structure γ) : Indep U.s.constructed_extension_data (perturbed_pair_set h.toExt ℓ o) A ρ γ :=
  ⟨membership_implies_bound hℓ ho, U.sup_2 hb.sup, U.main_inequality_decay hb.main_inequality_decay, U.birkhoff_bounded_difference hb.birkhoff_bounded_difference, U.drop hb.drop, U.comp_2 hb.sub,
    U.single_step hρ hb.strip⟩

end mirror_pair_structure

end spectral_character_approximation.matroid_extension
