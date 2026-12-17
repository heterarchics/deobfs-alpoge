import Proofs.mv_power_series_system

namespace multivariable_power_series_bounds

structure analytic_family_structure_multivariable_power_series_bounds (σ α β δ S : Type) [Fintype σ] (k m : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  base : S → (σ → ℂ) → α → ℂ
  fibre : S → (σ → ℂ) → β → ℂ
  form : S → (σ → ℂ) → δ → ℂ
  denominator : σ →₀ ℕ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  h_reduced_subset : reduced ⊆ domain
  lattice_shift_membership : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  bounded_expansion_exists : ∀ s a, ∃ B, bounded_order_power_series_expansion domain B fun ξ => base s ξ a
  h_bounded_order_expansion : ∀ s b, ∃ B, bounded_order_power_series_expansion domain B fun ξ => multivariable_exponential_character denominator ξ * fibre s ξ b
  scaled_bounded : ∀ s j, ∃ B, bounded_order_power_series_expansion domain B fun ξ => multivariable_exponential_character denominator ξ ^ m * form s ξ j
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ index_map_x ∈ domain, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' index_map_x ∧
    fibre s ξ = d • fibre s' index_map_x ∧ form s ξ = (c ^ k * d ^ m) • form s' index_map_x
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ index_map_x ∈ reduced, ∃ c d : ℂ, c ≠ 0 ∧ d ≠ 0 ∧ base s ξ = c • base s' index_map_x ∧
    fibre s ξ = d • fibre s' index_map_x ∧ form s ξ = (c ^ k * d ^ m) • form s' index_map_x
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖base s ξ a‖ ≤ C) ∧ (∀ b, ‖fibre s ξ b‖ ≤ C) ∧ ∀ j, ‖form s ξ j‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, (∃ a, 1 / 2 ≤ ‖base s ξ a‖) ∧ ∃ b, 1 / 2 ≤ ‖fibre s ξ b‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  reduced_bound : ∀ s, ∀ ξ ∈ reduced, ∀ (c d : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => base s (ξ + t • v) a) (c * base s ξ a) 0) →
    (∀ b, HasDerivAt (fun t : ℂ => fibre s (ξ + t • v) b) (d * fibre s ξ b) 0) → v = 0

namespace analytic_family_structure_multivariable_power_series_bounds

variable {σ α β γ δ S : Type} [Fintype σ] [Fintype γ] {k m : ℕ} (X : analytic_family_structure_multivariable_power_series_bounds σ α β δ S k m)

def coeff_bounded_by_q_pow (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.base s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def good_state_structure (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖X.form s ξ j‖

noncomputable def dual_span_set (χ : γ → α) (e n : ℕ) (s : S) (ξ : σ → ℂ) (o : (Bool ⊕ δ) × α × β) : ℂ :=
  multivariable_exponential_character X.denominator ξ ^ (m * e + 1) * (X.base s ξ o.2.1 * X.fibre s ξ o.2.2 *
    o.1.elim (fun b => (bif b then (∏ c, X.base s ξ (χ c)) * X.base s ξ o.2.1 ^ n else X.base s ξ o.2.1 ^ (k * e)) *
      X.fibre s ξ o.2.2 ^ (m * e)) fun j => X.form s ξ j ^ e)

structure conditions [Fintype α] [Fintype β] [Fintype δ] [Fintype S] (A : ℕ) : Prop where
  card : Fintype.card σ ≤ A ∧ Fintype.card α ≤ A ∧ Fintype.card β ≤ A ∧ Fintype.card δ ≤ A ∧ Fintype.card S ≤ A
  degree : X.denominator.degree ≤ A
  base : ∀ s a, bounded_order_power_series_expansion X.domain A fun ξ => X.base s ξ a
  fibre : ∀ s b, bounded_order_power_series_expansion X.domain A fun ξ => multivariable_exponential_character X.denominator ξ * X.fibre s ξ b
  form : ∀ s j, bounded_order_power_series_expansion X.domain A fun ξ => multivariable_exponential_character X.denominator ξ ^ m * X.form s ξ j
  upper : ∀ ξ ∈ X.reduced, ∀ B : ℕ, A ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ X.domain ∧ ∀ s,
    (∀ a, ‖X.base s (fun j => ξ j + t) a‖ ≤ A) ∧ (∀ b, ‖X.fibre s (fun j => ξ j + t) b‖ ≤ A) ∧
      ∀ l, ‖X.form s (fun j => ξ j + t) l‖ ≤ A

end analytic_family_structure_multivariable_power_series_bounds

def exponential_bound_multivariable_power_series_bounds (A k m e : ℕ) : ℕ := (48 ^ (A + 1) * (A + 1)) ^ ((k + m + 1) * e + 5)

end multivariable_power_series_bounds
