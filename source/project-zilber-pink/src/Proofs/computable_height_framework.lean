module
public import Proofs.bounded_height_covering

@[expose] public section

noncomputable section
namespace bounded_height_framework
open height_bound_monomial_system

section Calculus
variable {α : Type} [Primcodable α] {f g : α → ℕ}
theorem composition_respects_addition (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg
theorem sandwich_mul_distrib (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg
theorem integral_pow_diff (hf : Computable f) (hg : Computable g) : Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg
theorem computable_const_bound_expression_positivity (c : ℕ) : Computable fun _ : α => c := Computable.const c

theorem computable_bounded_height_framework {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => rank_bound_height_bound_monomial_system (d a) (t a) :=
  sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 22) (composition_respects_addition ht (computable_const_bound_expression_positivity 2))) (integral_pow_diff (computable_const_bound_expression_positivity 2) (composition_respects_addition hd (computable_const_bound_expression_positivity 2)))
theorem computable_composition_with_binary_fn (s : ℕ) {d t : α → ℕ} (hd : Computable d) (ht : Computable t) : Computable fun a => lam_eq s (d a) (t a) :=
  sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity (40 * (s + 1))) (composition_respects_addition ht (computable_const_bound_expression_positivity 2))) (integral_pow_diff (computable_const_bound_expression_positivity 2) (composition_respects_addition hd (computable_const_bound_expression_positivity 2)))
theorem computable_composition_with_six_args (s : ℕ) {d r l m κ : α → ℕ} (hd : Computable d) (hr : Computable r) (hl : Computable l)
    (hm : Computable m) (hκ : Computable κ) : Computable fun a => threshold_k (d a) (r a) s (l a) (m a) (κ a) :=
  sandwich_mul_distrib (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 100) hd) (integral_pow_diff hr (computable_const_bound_expression_positivity 4)))
    (composition_respects_addition (sandwich_mul_distrib (sandwich_mul_distrib (computable_const_bound_expression_positivity 8) (integral_pow_diff (composition_respects_addition hm (computable_const_bound_expression_positivity 1)) (computable_const_bound_expression_positivity 2))) (composition_respects_addition (composition_respects_addition hl (computable_const_bound_expression_positivity s)) (computable_const_bound_expression_positivity 1)))
      (sandwich_mul_distrib (integral_pow_diff (sandwich_mul_distrib (computable_const_bound_expression_positivity 8) hd) (composition_respects_addition hd (computable_const_bound_expression_positivity 1))) (composition_respects_addition hκ (computable_const_bound_expression_positivity 1))))
theorem computable_composition_with_binary_and_unary {cF : ℕ → ℕ → ℕ} (hc : Computable₂ cF) {d t J Q : α → ℕ} (hd : Computable d) (ht : Computable t)
    (left_kernel_of_one_minus_eps : Computable J) (hQ : Computable Q) : Computable fun a => inverse_matrix_is_positive cF (d a) (t a) (J a) (Q a) :=
  composition_respects_addition (composition_respects_addition (composition_respects_addition (sandwich_mul_distrib (computable_bounded_height_framework hd ht) (hc.comp hd (computable_bounded_height_framework hd ht))) left_kernel_of_one_minus_eps) hQ) (computable_const_bound_expression_positivity 1)
end Calculus

theorem computability_transfer_under_conditions {tower_height combined_degree_bound_bounded_height_framework : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (C_map_subtype_commutes : Computable tower_height) (c_in_o : Computable combined_degree_bound_bounded_height_framework)
    (cc : Computable₂ cF) (hM : uniform_smoothness_bound) (hE : computable_solution_exists_bounded_height_framework) (hC : cover_property_bounded_height_framework tower_height) (hO : oracle_property combined_degree_bound_bounded_height_framework)
    (hF : number_field_generator_property cF) (hA : over_product_case) (hG : field_structure_main_convergence) : diophantine_approximation_height_bounds.exists_computable_approximant_two_arg := by
  obtain ⟨B, inverse_jacobian_column, power_bound_formula, hB⟩ := hM
  obtain ⟨s, auxiliary_complex_matrix_G_result, kf, cm, matrix_map_K_to_C, hs⟩ := hE
  let k : ℕ → ℕ → ℕ := fun d t => threshold_k d (rank_bound_height_bound_monomial_system d t) s (lam_eq s d t) (auxiliary_complex_matrix_G_result (lam_eq s d t)) (kf (lam_eq s d t))
  have cl := computable_composition_with_binary_fn s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => k a.1 a.2 :=
    computable_composition_with_six_args s Computable.fst (computable_bounded_height_framework Computable.fst Computable.snd) cl (cm.comp cl) (matrix_map_K_to_C.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => combined_degree_bound_bounded_height_framework (k a.1 a.2) := c_in_o.comp hk
  have h2 : Computable fun a : ℕ × ℕ => tower_height (combined_degree_bound_bounded_height_framework (k a.1 a.2)) := C_map_subtype_commutes.comp h1
  have h3 : Computable fun a : ℕ × ℕ => B (tower_height (combined_degree_bound_bounded_height_framework (k a.1 a.2))) := inverse_jacobian_column.comp h2
  refine ⟨fun d t => inverse_matrix_is_positive cF d t ((B (tower_height (combined_degree_bound_bounded_height_framework (k d t))) + B (tower_height (combined_degree_bound_bounded_height_framework (k d t))) + 1) * tower_height (combined_degree_bound_bounded_height_framework (k d t)))
    (((B (tower_height (combined_degree_bound_bounded_height_framework (k d t))) + 1) * tower_height (combined_degree_bound_bounded_height_framework (k d t)) + 1) * combined_degree_bound_bounded_height_framework (k d t)),
    computable_composition_with_binary_and_unary cc Computable.fst Computable.snd (sandwich_mul_distrib (composition_respects_addition (composition_respects_addition h3 h3) (computable_const_bound_expression_positivity 1)) h2)
      (sandwich_mul_distrib (composition_respects_addition (sandwich_mul_distrib (composition_respects_addition h3 (computable_const_bound_expression_positivity 1)) h2) (computable_const_bound_expression_positivity 1)) h1), fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact indicator_prop_linear_eq_zero _ _
  obtain ⟨𝒯, hT, h⟩ := main_composition_theorem_bounded_height_framework hC hO hF hA hG hd (hs (lam_eq s d t))
  exact h _ _ fun T hT' => (hB T (hT T hT').1).mono (power_bound_formula (hT T hT').2) (power_bound_formula (hT T hT').2)

end bounded_height_framework
