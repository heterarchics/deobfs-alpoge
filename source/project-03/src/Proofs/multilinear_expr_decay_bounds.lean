import Proofs.mv_power_series_system

namespace multivariable_power_series_bounds

inductive multilinear_form_expr {α β : Type} (k : ℕ) : ℕ → ((α → ℂ) → (β → ℂ) → ℂ) → Prop
  | one : multilinear_form_expr k 0 fun _ _ => 1
  | left (a : α) : multilinear_form_expr k 1 fun x _ => x a
  | right (b : β) : multilinear_form_expr k k fun _ z => z b
  | mul {m n : ℕ} {F G : (α → ℂ) → (β → ℂ) → ℂ} :
      multilinear_form_expr k m F → multilinear_form_expr k n G → multilinear_form_expr k (m + n) fun x z => F x z * G x z

structure reduction_data_structure_multivariable_power_series_bounds (σ α β S : Type) [Fintype σ] [Fintype α] [Fintype β] (k : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  null : S → (σ → ℂ) → α → ℂ
  form : S → (σ → ℂ) → β → ℂ
  size : (σ → ℂ) → ℝ
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  h_reduced_subset : reduced ⊆ domain
  floor_scaled_value_in_interval : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  null_bound_property : ∀ s a, ∃ B, bounded_order_power_series_expansion domain B fun ξ => null s ξ a
  scaled_bounded : ∀ s b, ∃ B, bounded_order_power_series_expansion domain B fun ξ => form s ξ b
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ index_map_x ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' index_map_x ∧
    form s ξ = c ^ k • form s' index_map_x
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ index_map_x ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ null s ξ = c • null s' index_map_x ∧
    form s ξ = c ^ k • form s' index_map_x
  upper : ∃ (R : ℕ) (C : ℝ) (U : Set (σ → ℂ)), reduced ⊆ U ∧ U ⊆ domain ∧
    (∀ ξ ∈ reduced, ∀ B : ℕ, R ≤ B → ∀ t : ℂ, t.im = -1 / B → (fun j => ξ j + t) ∈ U) ∧
    ∀ s, ∀ ξ ∈ U, (∀ a, ‖null s ξ a‖ ≤ C) ∧ ∀ b, ‖form s ξ b‖ ≤ C
  lower : ∀ s, ∀ ξ ∈ reduced, ∃ a, 1 / 2 ≤ ‖null s ξ a‖
  compact : ∀ r : ℝ, ∃ K, IsCompact K ∧ K ⊆ domain ∧ ∀ ξ ∈ reduced, size ξ ≤ r → ξ ∈ K
  reduced_bound : ∀ s, ∀ ξ ∈ reduced, ∀ (c : ℂ) (v : σ → ℂ),
    (∀ a, HasDerivAt (fun t : ℂ => null s (ξ + t • v) a) (c * null s ξ a) 0) → v = 0

namespace reduction_data_structure_multivariable_power_series_bounds

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] {k : ℕ} (X : reduction_data_structure_multivariable_power_series_bounds σ α β S k)

def coeff_bounded_by_q_pow {γ : Type} (χ : γ → α) (t : ℝ) : Prop :=
  ∃ C : ℝ, ∀ s, ∀ ξ ∈ X.reduced, ∃ c, ‖X.null s ξ (χ c)‖ ≤ C * Real.exp (-(t * X.size ξ))

def tree_data_validity {κ : Type} (G : κ → (α → ℂ) → (β → ℂ) → ℂ) (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ s, ∀ ξ ∈ X.reduced, ∃ j, c * Real.exp (-(r * X.size ξ)) ≤ ‖G j (X.null s ξ) (X.form s ξ)‖

end reduction_data_structure_multivariable_power_series_bounds

end multivariable_power_series_bounds
