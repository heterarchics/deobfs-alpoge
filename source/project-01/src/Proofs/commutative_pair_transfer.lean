module
public import Proofs.nonvanishing_height_scheme
public import Proofs.derivation_localization_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Matrix

namespace cone_polynomial_data
variable {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {S : Type} [CommRing S]

def commutative_pair_conditions (x v : 𝒞.θ ⊕ 𝒞.η → S) : Prop :=
  ∀ a e e', 𝓗.swap_properties x a v e e' = 𝓗.swap_properties x a v e' e ∧
    (∀ b, x (.inl b) ^ 2 * 𝓗.swap_properties x a v e e' = x (.inl a) ^ 2 * 𝓗.swap_properties x b v e e') ∧
    ∀ E₀, aeval x (𝓗.D E₀) * 𝓗.swap_properties x a v e e' = ∑ j, 𝓗.embed_option_sigma x E₀ e j * 𝓗.swap_properties x a v (E₀ j) e'

end cone_polynomial_data

namespace commutativity_under_representation_2

def derivation_from_pi_single_element (g : ℕ) (t : extended_domain_as_option g) : Derivation ℂ (fraction_ring_of_integral_domain g) (fraction_ring_of_integral_domain g) :=
  bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.Derivation.to_derivation_K (bounded_height_framework_2.base_hypotheses_spectral_sl2_analytic_3.smooth_function_subalgebra_ring_localization_derivation.derivation (invertible_matrix_opens g) (Pi.single t 1))

def cone_ideal_conditions : Prop := inductive_property_scheme_admissible_structure_main_existence fun g _ _ T 𝓗 =>
  (∀ E₀ E : Fin g → 𝓗.E, 𝓗.D E₀ ^ g * 𝓗.D E -
      𝓗.D E₀ * (Matrix.of fun i j => 𝓗.D (Function.update E₀ j (E i))).det ∈ T.cone.I) ∧
  (∀ (E₀ : Fin g → 𝓗.E) i j, i ≠ j → 𝓗.D (Function.update E₀ j (E₀ i)) ∈ T.cone.I) ∧
  ∀ a e e', ∑ c, 𝓗.R a e e' c * X (.inl c) ∈ T.cone.I

def commutativity_under_rep : Prop := inductive_property_scheme_admissible_structure_main_existence fun g _ _ T 𝓗 => ∀ t : extended_domain_as_option g,
  𝓗.commutative_pair_conditions (fun l => T.ρ (X l)) fun l => derivation_from_pi_single_element g t (T.ρ (X l))

def transfer_commutativity : Prop := inductive_property_scheme_admissible_structure_main_existence fun g _ _ T 𝓗 =>
  (∀ t : extended_domain_as_option g, 𝓗.commutative_pair_conditions (fun l => T.ρ (X l)) fun l => derivation_from_pi_single_element g t (T.ρ (X l))) →
  ∀ (F : Type) [Field F] [CharZero F] (x : T.cone.θ ⊕ T.cone.η → F), 𝓗.is_open_point x →
    ∀ v, cone_polynomial_data.busemann_retraction_structure T.cone x v → 𝓗.commutative_pair_conditions x v

theorem main_result_internal (h₁ : cone_ideal_conditions) (h₂ : commutativity_under_rep) (h₃ : transfer_commutativity) : commutativity_under_representation_2 := by
  intro g M s T R U hM hT hR hU
  obtain ⟨l₁, l₂, l₃⟩ := h₁ g M s T R U hM hT hR hU
  intro F _ _ x hx
  refine ⟨fun E₀ E => ?_, fun E₀ i j hij => ?_, fun a e e' => ?_, fun v ratio_le_sum_cross => ?_⟩
  · have h := hx.1 _ (l₁ E₀ E)
    rw [map_sub, sub_eq_zero, map_mul, map_pow, map_mul, AlgHom.map_det] at h
    exact h
  · exact hx.1 _ (l₂ E₀ i j hij)
  · have h := hx.1 _ (l₃ a e e')
    simpa [cone_polynomial_data.swap_properties, map_sum] using h
  · exact h₃ g M s T R U hM hT hR hU (h₂ g M s T R U hM hT hR hU) F x hx v ratio_le_sum_cross

end commutativity_under_representation_2
end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data
