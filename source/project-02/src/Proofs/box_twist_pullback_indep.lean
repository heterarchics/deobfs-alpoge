import Proofs.quadratic_form_valuation
import Proofs.bounded_submodule_norm

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem box_twist_len_implies_pullback_linear_independence : prop_pullback_linear_independence_chain := by
  intro hO h_ae_linear h_intro_67 intro_var_3 L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G A w w' M₁ M₂ N₁ N₂ h1 h2 h3 h4
  have := hx.closed
  obtain ⟨⟨o, add_order_eq_n⟩, ⟨o', h_base_change_4⟩⟩ := hO 2
  obtain ⟨f1, h_exists_le_ker, h_exists_le_ker_2⟩ := Submodule.exists_le_ker_of_notMem h2.1
  obtain ⟨pair_zero_eq_encode_decode_state, h_not_mem_6, h_submodule_prop⟩ := Submodule.exists_le_ker_of_notMem h1.1
  have f1_zero_on_a : ∀ a ∈ A, f1 a = 0 := fun a ha => h_exists_le_ker_2 (Submodule.mem_sup_left ha)
  have h_f1_w_eq_zero : f1 w = 0 := h_exists_le_ker_2 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have f_inv_in_a : ∀ a ∈ A, pair_zero_eq_encode_decode_state a = 0 := fun a ha => h_submodule_prop ha
  let g1 : W →ₗ[K] K := (f1 w')⁻¹ • f1
  let g_at_base : W →ₗ[K] K := (pair_zero_eq_encode_decode_state w)⁻¹ • pair_zero_eq_encode_decode_state - ((pair_zero_eq_encode_decode_state w)⁻¹ * pair_zero_eq_encode_decode_state w') • g1
  have hg1 : ∀ v, g1 v = (f1 w')⁻¹ * f1 v := fun v => rfl
  have hg0 : ∀ v, g_at_base v = (pair_zero_eq_encode_decode_state w)⁻¹ * pair_zero_eq_encode_decode_state v - ((pair_zero_eq_encode_decode_state w)⁻¹ * pair_zero_eq_encode_decode_state w') * g1 v := fun v => rfl
  have h_g1_zero_2 : ∀ a ∈ A, g1 a = 0 := fun a ha => by rw [hg1, f1_zero_on_a a ha, mul_zero]
  have g_vanishes : ∀ a ∈ A, g_at_base a = 0 := fun a ha => by rw [hg0, f_inv_in_a a ha, h_g1_zero_2 a ha]; ring
  have h_g1_zero : g1 w = 0 := by rw [hg1, h_f1_w_eq_zero, mul_zero]
  have g1_eq_one : g1 w' = 1 := by rw [hg1, inv_mul_cancel₀ h_exists_le_ker]
  have h_g_at_base_2 : g_at_base w = 1 := by rw [hg0, h_g1_zero, inv_mul_cancel₀ h_not_mem_6]; ring
  have h_g_at_base_zero : g_at_base w' = 0 := by rw [hg0, g1_eq_one]; ring
  let π : W →ₗ[K] (Fin 2 → K) := LinearMap.pi ![g_at_base, g1]
  let e := Pi.basisFun K (Fin 2)
  have h_poly_forall : ∀ a ∈ A, π a = 0 := fun a ha => by
    funext i; fin_cases i <;> simp [π, g_vanishes a ha, h_g1_zero_2 a ha]
  have h_val_lt_one_18 : π w = e 0 := by funext i; fin_cases i <;> simp [π, e, h_g_at_base_2, h_g1_zero]
  have h_pi_eq_e : π w' = e 1 := by funext i; fin_cases i <;> simp [π, e, h_g_at_base_zero, g1_eq_one]
  have h_img_in_a : A.map π = ⊥ := (Submodule.eq_bot_iff _).mpr fun _ ⟨a, ha, h⟩ => h ▸ h_poly_forall a ha
  have h_span_map_eq : (A ⊔ K ∙ w).map π = K ∙ e 0 := by
    rw [Submodule.map_sup, h_img_in_a, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_val_lt_one_18]
  have map_span_eq : (A ⊔ K ∙ w').map π = K ∙ e 1 := by
    rw [Submodule.map_sup, h_img_in_a, bot_sup_eq, Submodule.map_span, Set.image_singleton, h_pi_eq_e]
  set A' := A ⊔ K ∙ w ⊔ K ∙ w' with hA'
  have h_le_a : A ≤ A' := le_sup_left.trans le_sup_left
  have w_in_sup : w ∈ A' := Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have h_mem_sup_right : w' ∈ A' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w')
  have sup_le_bound_2 : A ⊔ K ∙ w ≤ A' := le_sup_left
  have h_sup_le_a_prime : A ⊔ K ∙ w' ≤ A' := sup_le h_le_a le_sup_right
  have existence_of_differentiable_determinant_function : A' ⊓ LinearMap.ker π ≤ A := by
    intro v frame_derivative_formula
    have cons_le_sum_pairs := LinearMap.mem_ker.mp frame_derivative_formula.2
    obtain ⟨y, hy, z', hz', rfl⟩ := Submodule.mem_sup.mp frame_derivative_formula.1
    obtain ⟨residual_vector, hy0, z, hz, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.mp hz
    obtain ⟨s', rfl⟩ := Submodule.mem_span_singleton.mp hz'
    have e0 := congrFun cons_le_sum_pairs 0
    have e1 := congrFun cons_le_sum_pairs 1
    simp [π, g_vanishes residual_vector hy0, h_g1_zero_2 residual_vector hy0, h_g_at_base_2, h_g_at_base_zero, h_g1_zero, g1_eq_one] at e0 e1
    subst e0 e1
    simpa using hy0
  have hk : ∀ A₁, A ≤ A₁ → A' ⊓ LinearMap.ker π ≤ A₁ := fun A₁ h => existence_of_differentiable_determinant_function.trans h
  obtain ⟨G', E, -, reduce_polynomial_identity_to_S⟩ := h_ae_linear L Ω K t x ht hx W (Fin 2 → K) G A' π
  have s1 := (reduce_polynomial_identity_to_S A w w_in_sup M₁ (hk A le_rfl) h_le_a).mp h1
  have s2 := (reduce_polynomial_identity_to_S _ w' h_mem_sup_right M₂ (hk _ le_sup_left) sup_le_bound_2).mp h2
  have main_theorem_chain_2_main_implication_chains := (reduce_polynomial_identity_to_S A w' h_mem_sup_right N₁ (hk A le_rfl) h_le_a).mp h3
  have main_theorem_chain_3_main_implication_chains := (reduce_polynomial_identity_to_S _ w w_in_sup N₂ (hk _ le_sup_left) h_sup_le_a_prime).mp h4
  rw [h_img_in_a, h_val_lt_one_18] at s1
  rw [h_span_map_eq, h_pi_eq_e] at s2
  rw [h_img_in_a, h_pi_eq_e] at main_theorem_chain_2_main_implication_chains
  rw [map_span_eq, h_val_lt_one_18] at main_theorem_chain_3_main_implication_chains
  have h_monomial_set_empty : {j | monomial_order_lt_single o j (0 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [add_order_eq_n]
  have h_quadratic_identity : {j | monomial_order_lt_single o j (1 : Fin 2)} = {0} := by ext j; fin_cases j <;> simp [add_order_eq_n]
  have mono_order_lt_empty : {j | monomial_order_lt_single o' j (1 : Fin 2)} = ∅ := by ext j; fin_cases j <;> simp [h_base_change_4]
  have h_mono_set : {j | monomial_order_lt_single o' j (0 : Fin 2)} = {1} := by ext j; fin_cases j <;> simp [h_base_change_4]
  have hc : chain_of_boxes L Ω o G' e ![M₁ + E, M₂ + E] := by
    intro i; fin_cases i
    · show matrix_reduction_step L Ω G' (Submodule.span K (e '' {j | monomial_order_lt_single o j 0})) (e 0) (M₁ + E)
      rw [h_monomial_set_empty, Set.image_empty, Submodule.span_empty]; exact s1
    · show matrix_reduction_step L Ω G' (Submodule.span K (e '' {j | monomial_order_lt_single o j 1})) (e 1) (M₂ + E)
      rw [h_quadratic_identity, Set.image_singleton]; exact s2
  have hc' : chain_of_boxes L Ω o' G' e ![N₂ + E, N₁ + E] := by
    intro i; fin_cases i
    · show matrix_reduction_step L Ω G' (Submodule.span K (e '' {j | monomial_order_lt_single o' j 0})) (e 0) (N₂ + E)
      rw [h_mono_set, Set.image_singleton]; exact main_theorem_chain_3_main_implication_chains
    · show matrix_reduction_step L Ω G' (Submodule.span K (e '' {j | monomial_order_lt_single o' j 1})) (e 1) (N₁ + E)
      rw [mono_order_lt_empty, Set.image_empty, Submodule.span_empty]; exact main_theorem_chain_2_main_implication_chains
  have hd := h_intro_67 L Ω K t x ht hx (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have hw1 := intro_var_3 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o G' e _ hc o' _ hc'
  have exists_lift_with_decomposition := intro_var_3 L Ω K t x ht hx B hB (Fin 2 → K) (Fin 2) o' G' e _ hc' o _ hc
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hd hw1 exists_lift_with_decomposition
  have hS : equivalent_characters L Ω (M₁ + M₂) (N₁ + N₂) := fun V hV => by
    have h := hd V hV
    rw [show M₁ + E + (M₂ + E) = (M₁ + M₂) + (E + E) by abel,
      show N₂ + E + (N₁ + E) = (N₁ + N₂) + (E + E) by abel, S_bound_add_le_shift (M₁ + M₂), S_bound_add_le_shift (N₁ + N₂)] at h
    exact mul_right_cancel₀ (divisor_valuation_ne_zero _ V) h
  refine ⟨hS, ?_⟩
  have hX : B (M₁ + M₂) E = B (N₁ + N₂) E := linear_constraints.both hB hS.valuation_eventually_max linear_constraints.rfl
  simp only [map_add, LinearMap.add_apply] at hw1 exists_lift_with_decomposition hX
  rw [hB.symm E M₁, hB.symm E M₂, hB.symm E N₁, hB.symm E N₂] at hw1 exists_lift_with_decomposition
  linarith

end bounded_height_framework.scheme_height_bounds.integral_element_structure
