import Proofs.mv_power_series_system

namespace multivariable_power_series_bounds

structure Schmidt_subspace_structure (σ α β γ S : Type) [Fintype σ] [Fintype α] [Fintype β] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → ℂ
  denominator : σ →₀ ℕ
  height_bound_two_variable : γ → α
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  h_reduced_subset : reduced ⊆ domain
  lattice_shift_membership : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  bounded_expansion_exists : ∀ s a, ∃ B, bounded_order_power_series_expansion domain B fun ξ => base s ξ a
  h_bounded_order_expansion : ∀ s b, ∃ B, bounded_order_power_series_expansion domain B fun ξ => multivariable_exponential_character denominator ξ * fibre s ξ b
  scaled_bounded : ∀ s, ∃ B, bounded_order_power_series_expansion domain B fun ξ => multivariable_exponential_character denominator ξ ^ m * form s ξ
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ index_map_x ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' index_map_x ∧
    fibre s ξ = d • fibre s' index_map_x ∧ form s ξ = c ^ k * d ^ m * form s' index_map_x
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ index_map_x ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' index_map_x ∧
    fibre s ξ = d • fibre s' index_map_x ∧ form s ξ = c ^ k * d ^ m * form s' index_map_x
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ‖form s ξ‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ domain ∧
    ∀ s, ∀ ξ ∈ reduced, (∀ c, δ ≤ ‖base s ξ (height_bound_two_variable c)‖) → ξ ∈ K
  nonzero_nonone_preserved : ∃ s, ∃ ξ ∈ domain, ∀ c, base s ξ (height_bound_two_variable c) ≠ 0
  reduced_bound : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

noncomputable def Schmidt_subspace_structure.dual_span_set {σ α β γ S : Type} [Fintype σ] [Fintype α] [Fintype β] {k m : ℕ}
    (X : Schmidt_subspace_structure σ α β γ S k m) (K L e : ℕ) (s : S) (ξ : σ → ℂ) (o : Option ((Fin K → α) × (Fin L → β))) : ℂ :=
  multivariable_exponential_character X.denominator ξ ^ L *
    o.elim (X.form s ξ ^ e) fun u => (∏ i, X.base s ξ (u.1 i)) * ∏ i, X.fibre s ξ (u.2 i)

end multivariable_power_series_bounds
