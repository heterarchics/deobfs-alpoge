module
public import Proofs.valuation_ring_specialization

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main.local_ring_condition
open MvPolynomial

variable {E : Type} [Field E] (O : ValuationSubring E)

private lemma valuation_product_difference_bound_valuation_approximation_ratios {γ : O.ValueGroup} {a b c d : E} (hac : O.valuation (a - c) ≤ γ)
    (homogeneous_poly_eval_bound_galois_valuation_analytic_structure : O.valuation (b - d) ≤ γ) (hb : O.valuation b ≤ 1) (hc : O.valuation c ≤ 1) :
    O.valuation (a * b - c * d) ≤ γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine O.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hac hb
  · simpa using mul_le_mul' hc homogeneous_poly_eval_bound_galois_valuation_analytic_structure

private lemma algebraic_rearrangement_identity_valuation_approximation_ratios (a₁₁ a₁₀ x_rearrangement_var x_rearrange b₁₁ b11_val x_coeff h_last_31 : E) :
    a₁₁ * b₁₁ - a₁₀ * b11_val - x_rearrangement_var * x_coeff + x_rearrange * h_last_31 = (a₁₁ - a₁₀ - x_rearrangement_var + x_rearrange) * b₁₁ +
      (a₁₀ - x_rearrange) * (b₁₁ - b11_val) + (x_rearrangement_var - x_rearrange) * (b₁₁ - x_coeff) + x_rearrange * (b₁₁ - b11_val - x_coeff + h_last_31) := by
  ring

private lemma valuation_triple_term_bound {γ γ' : O.ValueGroup} {m a b c d b₁₁ : E}
    (hm : O.valuation m ≤ γ * γ') (h_val_b11 : O.valuation b₁₁ ≤ 1) (ha : O.valuation a ≤ γ) (hb : O.valuation b ≤ γ')
    (hc : O.valuation c ≤ γ') (hd : O.valuation d ≤ γ) :
    O.valuation (m * b₁₁ + a * b + c * d) ≤ γ * γ' := by
  refine O.valuation.map_add_le (O.valuation.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hm h_val_b11
  · exact mul_le_mul' ha hb
  · rw [mul_comm γ]; exact mul_le_mul' hc hd

def congruence_subring (γ γ' : O.ValueGroup) : Subring (E × E × E × E) where
  carrier := {a | a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
    O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
    O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
    O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ'}
  mul_mem' := by
    rintro ⟨a₁₁, a₁₀, x_rearrangement_var, x_rearrange⟩ ⟨b₁₁, b11_val, x_coeff, h_last_31⟩ ⟨ha₁, ha₂, ha₃, h_a4_zero, h_mid, a6_ne_zero_2, intro_hypothesis_6, h_extra_condition_2, h_extra_61⟩
      ⟨hb₁, hb₂, hd3, h_5, tuple_elem, coefficients_integral, h_tuple_elem_2, coeff_integrality, h_last_12⟩
    dsimp only at *
    simp only [← O.valuation_le_one_iff] at ha₁ ha₂ ha₃ h_a4_zero hb₁ hb₂ hd3 h_5
    simp only [Prod.mk_mul_mk, Set.mem_setOf_eq, ← O.valuation_le_one_iff, map_mul]
    refine ⟨mul_le_one' ha₁ hb₁, mul_le_one' ha₂ hb₂, mul_le_one' ha₃ hd3, mul_le_one' h_a4_zero h_5,
      valuation_product_difference_bound_valuation_approximation_ratios O h_mid tuple_elem hb₁ ha₃, valuation_product_difference_bound_valuation_approximation_ratios O a6_ne_zero_2 coefficients_integral hb₂ h_a4_zero,
      valuation_product_difference_bound_valuation_approximation_ratios O intro_hypothesis_6 h_tuple_elem_2 hb₁ ha₂, valuation_product_difference_bound_valuation_approximation_ratios O h_extra_condition_2 coeff_integrality hd3 h_a4_zero, ?_⟩
    rw [algebraic_rearrangement_identity_valuation_approximation_ratios]
    refine O.valuation.map_add_le (valuation_triple_term_bound O h_extra_61 hb₁ a6_ne_zero_2 h_tuple_elem_2 h_extra_condition_2 tuple_elem) ?_
    rw [map_mul]
    simpa using mul_le_mul' h_a4_zero h_last_12
  one_mem' := by simp
  add_mem' := by
    rintro ⟨a₁₁, a₁₀, x_rearrangement_var, x_rearrange⟩ ⟨b₁₁, b11_val, x_coeff, h_last_31⟩ ⟨ha₁, ha₂, ha₃, h_a4_zero, h_mid, a6_ne_zero_2, intro_hypothesis_6, h_extra_condition_2, h_extra_61⟩
      ⟨hb₁, hb₂, hd3, h_5, tuple_elem, coefficients_integral, h_tuple_elem_2, coeff_integrality, h_last_12⟩
    dsimp only at *
    simp only [Prod.mk_add_mk, Set.mem_setOf_eq]
    refine ⟨add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ hd3, add_mem h_a4_zero h_5, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_mid tuple_elem
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le a6_ne_zero_2 coefficients_integral
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le intro_hypothesis_6 h_tuple_elem_2
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le h_extra_condition_2 coeff_integrality
    · rw [show a₁₁ + b₁₁ - (a₁₀ + b11_val) - (x_rearrangement_var + x_coeff) + (x_rearrange + h_last_31) =
        (a₁₁ - a₁₀ - x_rearrangement_var + x_rearrange) + (b₁₁ - b11_val - x_coeff + h_last_31) by ring]
      exact O.valuation.map_add_le h_extra_61 h_last_12
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨a₁₁, a₁₀, x_rearrangement_var, x_rearrange⟩ ⟨ha₁, ha₂, ha₃, h_a4_zero, h_mid, a6_ne_zero_2, intro_hypothesis_6, h_extra_condition_2, h_extra_61⟩
    dsimp only at *
    simp only [Prod.neg_mk, Set.mem_setOf_eq]
    refine ⟨neg_mem ha₁, neg_mem ha₂, neg_mem ha₃, neg_mem h_a4_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rw [show -a₁₁ - -a₁₀ - -x_rearrangement_var + -x_rearrange = -(a₁₁ - a₁₀ - x_rearrangement_var + x_rearrange) by ring, Valuation.map_neg]
      exact h_extra_61

private lemma mem_four_tuple_iff_valuation_bounds {γ γ' : O.ValueGroup} {a : E × E × E × E} :
    a ∈ congruence_subring O γ γ' ↔ a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
      O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
      O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
      O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ' :=
  Iff.rfl

variable {O}

theorem unit_entry_implies_all_units {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ congruence_subring O γ γ') (h : O.valuation a.2.2.2 = 1) :
    O.valuation a.1 = 1 ∧ O.valuation a.2.1 = 1 ∧ O.valuation a.2.2.1 = 1 := by
  obtain ⟨-, -, -, -, h₅, h₆, -, h₈, -⟩ := ha
  have h₃ : O.valuation a.2.2.1 = 1 :=
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₈.trans_lt hγ')
  exact ⟨h₃ ▸ Valuation.map_eq_of_sub_lt _ (h₃ ▸ h₅.trans_lt hγ),
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₆.trans_lt hγ), h₃⟩

private lemma valuation_inv_sub_inv_eq {p q : E} (hp : O.valuation p = 1) (hq : O.valuation q = 1) :
    O.valuation (p⁻¹ - q⁻¹) = O.valuation (p - q) := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have zero_character_bounded_denominator : q ≠ 0 := fun h0 => by simp [h0] at hq
  rw [inv_sub_inv' hp0 zero_character_bounded_denominator, map_mul, map_mul, map_inv₀, map_inv₀, hp, hq, Valuation.map_sub_swap]
  simp

theorem inverse_preserves_relation_valuation_approximation_ratios {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ congruence_subring O γ γ') (h : O.valuation a.2.2.2 = 1) :
    a⁻¹ ∈ congruence_subring O γ γ' := by
  obtain ⟨h₁₁, h₁₀, h₀₁⟩ := unit_entry_implies_all_units hγ hγ' ha h
  obtain ⟨a₁₁, a₁₀, x_rearrangement_var, x_rearrange⟩ := a
  obtain ⟨-, -, -, -, h_mid, a6_ne_zero_2, intro_hypothesis_6, h_extra_condition_2, h_extra_61⟩ := ha
  dsimp only at h h₁₁ h₁₀ h₀₁ h_mid a6_ne_zero_2 intro_hypothesis_6 h_extra_condition_2 h_extra_61
  have hu : ∀ {p : E}, O.valuation p = 1 → p * p⁻¹ = 1 := fun hp =>
    mul_inv_cancel₀ fun h0 => by simp [h0] at hp
  have tuple_elem := (valuation_inv_sub_inv_eq h₁₁ h₀₁).trans_le h_mid
  have coefficients_integral := (valuation_inv_sub_inv_eq h₁₀ h).trans_le a6_ne_zero_2
  have h_tuple_elem_2 := (valuation_inv_sub_inv_eq h₁₁ h₁₀).trans_le intro_hypothesis_6
  have coeff_integrality := (valuation_inv_sub_inv_eq h₀₁ h).trans_le h_extra_condition_2
  have hinv : ∀ {p : E}, O.valuation p = 1 → O.valuation p⁻¹ ≤ 1 := fun hp => by simp [map_inv₀, hp]
  simp only [Prod.inv_mk]
  refine ⟨(O.valuation_le_one_iff _).1 (hinv h₁₁), (O.valuation_le_one_iff _).1 (hinv h₁₀),
    (O.valuation_le_one_iff _).1 (hinv h₀₁), (O.valuation_le_one_iff _).1 (hinv h), tuple_elem, coefficients_integral, h_tuple_elem_2, coeff_integrality, ?_⟩
  have key : x_rearrange * (a₁₁⁻¹ - a₁₀⁻¹ - x_rearrangement_var⁻¹ + x_rearrange⁻¹) = -((a₁₁ - a₁₀ - x_rearrangement_var + x_rearrange) * a₁₁⁻¹ +
      (a₁₀ - x_rearrange) * (a₁₁⁻¹ - a₁₀⁻¹) + (x_rearrangement_var - x_rearrange) * (a₁₁⁻¹ - x_rearrangement_var⁻¹)) := by
    linear_combination hu h₁₁ - hu h₁₀ - hu h₀₁ + hu h
  have complex_sign_to_zmod2 := congrArg O.valuation key
  rw [map_mul, h, one_mul, Valuation.map_neg] at complex_sign_to_zmod2
  rw [complex_sign_to_zmod2]
  exact valuation_triple_term_bound O h_extra_61 (hinv h₁₁) a6_ne_zero_2 h_tuple_elem_2 h_extra_condition_2 tuple_elem

theorem mvpolynomial_eval_preserves_relation {k σ : Type} [CommRing k] [Algebra k E] (P : MvPolynomial (σ ⊕ σ) k)
    (hP : ∀ α, algebraMap k E (P.coeff α) ∈ O) {γ γ' : O.ValueGroup} {x x₀ y y₀ : σ → E} (hx : ∀ i, x i ∈ O)
    (hx₀ : ∀ i, x₀ i ∈ O) (hy : ∀ i, y i ∈ O) (hy₀ : ∀ i, y₀ i ∈ O) (hxx : ∀ i, O.valuation (x i - x₀ i) ≤ γ)
    (h_eval_pair : ∀ i, O.valuation (y i - y₀ i) ≤ γ') :
    (aeval (Sum.elim x y) P, aeval (Sum.elim x y₀) P, aeval (Sum.elim x₀ y) P, aeval (Sum.elim x₀ y₀) P) ∈
      congruence_subring O γ γ' := by
  let φ := (aeval (Sum.elim x y)).prod ((aeval (Sum.elim x y₀)).prod
    ((aeval (Sum.elim x₀ y)).prod (aeval (R := k) (Sum.elim x₀ y₀))))
  change φ P ∈ _
  rw [aeval_unique φ, aeval_def, eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · simp [mem_four_tuple_iff_valuation_bounds, Prod.algebraMap_apply, hP α]
  · rcases i with i | i
    · simp [mem_four_tuple_iff_valuation_bounds, φ, hx i, hx₀ i, hxx i]
    · simp [mem_four_tuple_iff_valuation_bounds, φ, hy i, hy₀ i, h_eval_pair i]

end valuation_height_bounds_3.derivation_height_main.local_ring_condition
