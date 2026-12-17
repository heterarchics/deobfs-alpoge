module
public import Proofs.number_field_p_adic

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.height_bound_implications.shift_invariance_bounds bounded_height_framework.V.number_field_p_adic_transfer
open bounded_height_framework.height_bound_monomial_system (log_house discr_log_bound_height_bound_monomial_system)

def monomial_sum_coefficients : Prop := ∀ (σ μ : Type) [Fintype μ] (κ : ℕ) (mon : μ → σ →₀ ℕ), Function.Injective mon →
  (∀ b, Finsupp.degree (mon b) = κ) → ∀ (F : Type) [Field F] [NumberField F] (y : σ → 𝓞 F) (L : ℝ) (c : μ → 𝓞 F),
    0 ≤ L → (∀ b, log_house (c b) ≤ L) → c ≠ 0 → ∑ b, c b * (mon b).prod (fun j m => y j ^ m) = 0 → homogeneous_polynomial_vanishing_number_field_p_adic_transfer κ L y

def norm_product_nonzero_coeff_mod_p : Prop := ∀ (F : Type) [Field F] [NumberField F] (d p : ℕ) [Fact p.Prime]
  (σ : Fin d → (𝓞 F →+* WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) (x : 𝓞 F),
  (∀ y, ∏ i, σ i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))) → ¬ (p : ℤ) ∣ Algebra.norm ℤ x →
    ∀ i, (σ i x).coeff 0 ≠ 0

def map_specialize_commute_diophantine_approximation_main_4_2 : Prop :=
  (∀ (α β σ μ R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (den : MvPolynomial α R)
    (num : β → MvPolynomial α R) (e : σ → α) (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) (q : β ⊕ Bool ⊕ μ × μ),
    map f (constraint_polynomial_system_number_field_p_adic_transfer den num e u a E mon q) = constraint_polynomial_system_number_field_p_adic_transfer (map f den) (fun l => map f (num l)) e u a E mon q) ∧
  ∀ (γ α R S : Type) [CommRing R] [CommRing S] (f : R →+* S) (c : γ → R) (g : MvPolynomial (γ ⊕ α) ℤ),
    specialize (f ∘ c) g = map f (specialize c g)

def bounded_element_existence_diophantine_approximation_main_4 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (D : 𝓞 F) (T : ℝ), D ≠ 0 → log_house D ≤ T → ∃ ζ : 𝓞 F, ζ ≠ 0 ∧ log_house ζ ≤ d * T + C * discr_log_bound_height_bound_monomial_system F ∧
    log_house (ζ * D) ≤ T + C * discr_log_bound_height_bound_monomial_system F ∧ d * T ≤ negation_vector (Algebra.norm ℤ (ζ * D)) + C * discr_log_bound_height_bound_monomial_system F

def main_implication_diophantine_approximation_main_4 : Prop := height_function_axioms_number_field_p_adic_transfer_2 → approximate_element_in_ideal → bounded_element_existence_diophantine_approximation_main_4

end bounded_height_framework.diophantine_approximation_bounds.approximation_teichmuller.birational_geometry_bundle_main_implication_chain_2
