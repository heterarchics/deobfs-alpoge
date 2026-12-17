import Proofs.composed_computability_root_height

namespace bounded_height_framework.D

section
variable {α : Type} [Primcodable α]

theorem computable_composition_root_height_bounds_3_2 {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => bound_scaled_by_degree (a x) (N x) (d x) := by
  have hN1 : Computable fun x => N x - 1 := Primrec.nat_sub.to_comp.comp hN (computable_const_bound_expression_positivity 1)
  have hT : Computable fun x => spectral_decomposition_core (a x) (N x) := by
    unfold spectral_decomposition_core
    exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 8) ha) (computable_pow_bounded_height_framework hN (computable_const_bound_expression_positivity 2))
  have quadratic_form_real_part_nonnegativity : Computable fun x => bound_intermediate (a x) (N x) := by
    unfold bound_intermediate
    exact computable_add_bounded_height_framework (computable_mul_bounded_height_framework hT (computable_add_bounded_height_framework (computable_mul_bounded_height_framework ha hN) (computable_const_bound_expression_positivity 2))) (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) ha) hN1)
  have hP : Computable fun x => bound_upper_root_height_bounds_3 (a x) (N x) := by
    unfold bound_upper_root_height_bounds_3
    exact computable_add_bounded_height_framework (computable_add_bounded_height_framework quadratic_form_real_part_nonnegativity (computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 100) (computable_pow_bounded_height_framework ha (computable_const_bound_expression_positivity 2))) (computable_pow_bounded_height_framework hN (computable_const_bound_expression_positivity 4)))) (computable_const_bound_expression_positivity 5)
  unfold bound_scaled_by_degree
  exact computable_mul_bounded_height_framework (computable_mul_bounded_height_framework (computable_const_bound_expression_positivity 2) (computable_add_bounded_height_framework hd (computable_const_bound_expression_positivity 1))) hP

theorem computable_composition_root_height_bounds_3_3 {B combined_degree_bound_bounded_height_framework : ℕ → ℕ} {sigma_embedding_s_component : ℕ → ℕ → ℕ → ℕ} (hB : Computable B) (hO : Computable combined_degree_bound_bounded_height_framework)
    (h_entropy_bound_5 : Computable (fun q : ℕ × ℕ × ℕ => sigma_embedding_s_component q.1 q.2.1 q.2.2))
    {a N d : α → ℕ} (ha : Computable a) (hN : Computable N) (hd : Computable d) :
    Computable fun x => constructed_bound B combined_degree_bound_bounded_height_framework sigma_embedding_s_component (a x) (N x) (d x) := by
  have hs : Computable fun x => combined_degree_bound_bounded_height_framework (bound_scaled_by_degree (a x) (N x) (d x)) := hO.comp (computable_composition_root_height_bounds_3_2 ha hN hd)
  have hb : Computable fun x => B (combined_degree_bound_bounded_height_framework (bound_scaled_by_degree (a x) (N x) (d x))) := hB.comp hs
  have hc : Computable fun x => sigma_embedding_s_component (a x) (N x) (d x) := h_entropy_bound_5.comp (ha.pair (hN.pair hd))
  unfold constructed_bound
  exact computable_mul_bounded_height_framework hc (computable_add_bounded_height_framework (computable_add_bounded_height_framework hb (computable_mul_bounded_height_framework (computable_add_bounded_height_framework hb (computable_const_bound_expression_positivity 1)) hs)) (computable_const_bound_expression_positivity 1))

end

theorem computability_of_composed_bound_root_height_bounds_3 : computability_of_root_height_bounds_3 := fun _ _ _ hB hO h_entropy_bound_5 =>
  computable_composition_root_height_bounds_3_3 hB hO h_entropy_bound_5 Computable.fst (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd)

end bounded_height_framework.D
