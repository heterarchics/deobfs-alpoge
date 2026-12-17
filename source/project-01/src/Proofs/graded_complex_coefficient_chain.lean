module
public import Proofs.graded_complex_homotopy

@[expose] public section

noncomputable section

universe u

namespace bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous

open graded_complex

def inductive_step_property_graded_flatness_complex : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    (uniform_card_and_degree n c → uniform_card_and_degree (n + 1) (alternating_sum_over_subsets c)) ∧
    (degree_shifted_by_twist μ c → degree_shifted_by_twist μ (alternating_sum_over_subsets c))

def inverse_composition_property : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B]
    (vertex : (ι → ℤ) → ι) (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    alternating_sum_over_subsets (boundary_operator vertex c) + boundary_operator vertex (alternating_sum_over_subsets c) = c

def decrease_step_property_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    uniform_card_and_degree n c → degree_shifted_by_twist μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    uniform_card_and_degree (n - 1) (boundary_operator (select_vertex i₀) c) ∧
      degree_shifted_by_twist μ (boundary_operator (select_vertex i₀) c)

def existence_of_preimage_property_graded_flatness_complex_2 : Prop :=
  ∀ (ι B : Type u) (κ : Type) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → add_monoid_algebra_int_indexed ι B),
    uniform_card_and_degree n c → degree_shifted_by_twist μ c → alternating_sum_over_subsets c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, uniform_card_and_degree (n - 1) b ∧ degree_shifted_by_twist μ b ∧ alternating_sum_over_subsets b = c

def combined_coefficient_property : Prop :=
  inverse_composition_property.{u} → decrease_step_property_graded_flatness_complex_2.{u} → existence_of_preimage_property_graded_flatness_complex_2.{u}

def full_coefficient_implication_chain : Prop :=
  boundary_map_squares_to_zero_graded_flatness_complex_3.{u} → inductive_step_property_graded_flatness_complex.{u} → complex_boundary_preserves_degree_weight_graded_flatness_complex_2.{u} → complex_boundary_is_chain_map_graded_flatness_complex_2.{u} →
    step_extension_property.{u} → double_step_extension_property.{u} → existence_of_preimage_property_graded_flatness_complex_2.{u} → backward_descent_property_graded_flatness_complex_2.{u}

end bounded_height_framework_2.gaussian_theta_transformations.hahn_series_homogeneous
