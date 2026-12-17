import Proofs.witt_vector_valuation_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure polynomial_variable_generators

namespace ball_containment_degree

variable {σ : Type}

private lemma mono (hL : polynomial_l1_norm_height) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : bounded_height_number_field_conditions g P) : bounded_height_number_field_conditions g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma variable_degree_one_ball_containment_degree (hL : polynomial_l1_norm_height) (i : σ) : bounded_height_number_field_conditions 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma zero_satisfies_property_ball_containment_degree (hL : polynomial_l1_norm_height) (g : ℕ) : bounded_height_number_field_conditions g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma one_satisfies_property_ball_containment_degree (hL : polynomial_l1_norm_height) (g : ℕ) : bounded_height_number_field_conditions g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma variable_power_degree (hL : polynomial_l1_norm_height) (i : σ) (k : ℕ) :
    bounded_height_number_field_conditions k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (variable_degree_one_ball_containment_degree hL i) k

private lemma mixed_monomial_degree (hL : polynomial_l1_norm_height) (i i' : σ) (k : ℕ) :
    bounded_height_number_field_conditions (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (variable_degree_one_ball_containment_degree hL i) (variable_power_degree hL i' k)

end ball_containment_degree

open ball_containment_degree in
theorem property_holds_for_all_polynomials : ball_containment_degree := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, bounded_height_number_field_conditions ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (variable_degree_one_ball_containment_degree hL i)
  have h0 : bounded_height_number_field_conditions ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := zero_satisfies_property_ball_containment_degree hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact one_satisfies_property_ball_containment_degree hL _
  · unfold pair_generator
    split_ifs
    · exact hX _
    · exact h0
  · unfold kind_one_indicator
    split_ifs
    · exact hX _
    · exact h0
  · unfold poly_scaled_by_shape_exponent_neg coeff_in_W_of_sum_mem bool_generator
    have := hW f l
    exact mono hL (by omega) (mixed_monomial_degree hL _ _ _)
  · unfold poly_scaled_by_shape_exponent_pos bool_generator
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (variable_power_degree hL _ _)
  · unfold base_element_power_by_sign coeff_in_W_of_sum_mem
    exact mono hL (by split_ifs <;> omega) (variable_power_degree hL _ _)

end bounded_height_framework_2.witt_vector_valuation_filtration
