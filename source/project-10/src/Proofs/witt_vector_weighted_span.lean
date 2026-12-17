module
public import Proofs.witt_vector_polynomials_5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.height_bound_implications.shift_invariance_bounds

def witt_partial_sum {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def weight_of_element (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : grid_index_type dep) : ℕ := Finsupp.weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) I

def bounded_weight_finset_witt_vector_filtration_and_weighted_graded (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (grid_index_type dep) :=
  (sublevel_set_finite_graded_ideal_witt_constructions_3 (p := p) (dep := dep) b).toFinset

def strict_weight_filter (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (grid_index_type dep) :=
  (bounded_weight_finset_witt_vector_filtration_and_weighted_graded p dep t).filter fun I => dual_vector_sum_formula p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def option_extension_map {ζ : Type} (k : ℕ) (R : witt_mv_polynomial K n ζ) : witt_mv_polynomial K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((teichm_ller_lift p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - weight_of_element p a)) *
    ev K _ (fun w => teichm_ller_lift p (fun _ : Option ζ => n) K (some w) * witt_partial_sum n (teichm_ller_lift p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def span_of_weighted_images {ι : Type} (T : witt_mv_polynomial K n ι →ₗ[K] witt_mv_polynomial K n ι) (θ a : ℕ) (P : witt_mv_polynomial K n ι) : Submodule K (witt_mv_polynomial K n ι) :=
  Submodule.span K {x | ∃ I : grid_index_type fun _ : ι => n, dual_vector_sum_formula p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure linear_map_degree_conditions (T : witt_mv_polynomial K n (α ⊕ β) →ₗ[K] witt_mv_polynomial K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = witt_denominator_power p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ γ →
    T A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  perturbed_point : ∀ (b : ℕ) A, θ ≤ b → A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 b → witt_vanishing_criterion p K n den num A →
    witt_denominator_power p K n (β := β) den ^ (n * (b - θ)) * T A ∈ perturbed_point p K n θ b (rel p K n den num) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (b + n * c * b : ℕ)
end

def linear_step_formula (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def product_formula_nktheta (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def expanded_product_formula (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def squared_k_product_formula (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def double_k_product_formula (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def linear_theta_k_formula (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def hilbert_property_bound (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : computable_with_exp_bound K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ weight_eq_submodule p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ map_stab p dep K h ∈ ideal_from_degree_bound p (2 * S) Q

end bounded_height_framework.height_bound_implications.derivation_on_polynomial_ring
