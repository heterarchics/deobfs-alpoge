import Proofs.polynomial_l1_norm_bounds

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open MvPolynomial V.extended_scheme_height_properties implication_to_2

theorem eval_ring_hom_computable_relation_implies_polynomial_axioms : implication_to_2 := by
  intro hC hE
  exact {
    comp := fun {_ _ _ _ _ f} ⟨c, hc, frame_derivative_formula⟩ hf => ⟨fun a => c (f a), hc.comp hf, fun a => frame_derivative_formula (f a)⟩
    var := fun {_ _ f} hf => ⟨fun a => [(false, [f a])], by fun_prop, fun a => by simp [signed_nat_list.val]⟩
    int := fun {_ _ f} hf => ⟨fun a => List.replicate (f a).toNat (false, []) ++ List.replicate (-f a).toNat (true, []),
      by fun_prop, fun a => by
        rw [val_append]
        obtain ⟨n, h | h⟩ := Int.eq_nat_or_neg (f a) <;> simp [signed_nat_list.val, List.sum_replicate, h]⟩
    add := fun ⟨c, hc, h_s_c_ne_zero⟩ ⟨d, hd, h_forall_k_j⟩ => ⟨fun a => c a ++ d a, by fun_prop, fun a => by
      rw [val_X_additive hC, h_s_c_ne_zero, h_forall_k_j]⟩
    sub := fun ⟨c, hc, h_s_c_ne_zero⟩ ⟨d, hd, h_forall_k_j⟩ => ⟨fun a => signed_nat_list.sub_2 (c a) (d a), by fun_prop, fun a => by
      rw [val_X_subtractive hC, h_s_c_ne_zero, h_forall_k_j]⟩
    mul := fun ⟨c, hc, h_s_c_ne_zero⟩ ⟨d, hd, h_forall_k_j⟩ => ⟨fun a => signed_nat_list.mul (c a) (d a), by fun_prop, fun a => by
      rw [val_X_multiplicative hC, h_s_c_ne_zero, h_forall_k_j]⟩
    ite := fun {_ _ _ _ b _} hb ⟨c, hc, h_s_c_ne_zero⟩ ⟨d, hd, h_forall_k_j⟩ => ⟨fun a => if b a then c a else d a,
      number_field_discriminant_height_bounds.computable_function_closure_3.pred_ite hb hc hd, fun a => by dsimp only; split_ifs <;> simp [h_s_c_ne_zero, h_forall_k_j]⟩
    sum := fun {_ _ n _} hn ⟨c, hc, h_s_c_ne_zero⟩ => ⟨fun a => (List.range (n a)).flatMap fun i => c (a, i), by fun_prop,
      fun a => by rw [val_flatMap, list_range_sum_eq_finset_sum]; simp only [h_s_c_ne_zero]⟩
    prod := fun {_ _ n _} hn ⟨c, hc, h_s_c_ne_zero⟩ => ⟨fun a => list_prod_val (List.range (n a)) fun i => c (a, i), by fun_prop,
      fun a => by rw [eval_prod_eq_list_prod_eval hC, list_range_prod_eq_finset_prod]; simp only [h_s_c_ne_zero]⟩
    subst := fun ⟨c, hc, h_s_c_ne_zero⟩ ⟨d, hd, h_forall_k_j⟩ => ⟨fun a => multiset_bind_mul (c a) fun i => d (a, i), by fun_prop,
      fun a => by rw [eval_substitute_eq_eval_of_eval hC]; simp only [h_forall_k_j]; rw [eval_as_aeval_transcendental_element_existence hC, h_s_c_ne_zero]; rfl⟩
    det := fun {_ _ n _} hn ⟨c, hc, h_s_c_ne_zero⟩ => ⟨fun a => multiset_bind_mul (det_poly_sequence (n a))
      (fun k => c (a, (Nat.unpair k).1, (Nat.unpair k).2)), by fun_prop, fun a => by
        rw [eval_substitute_eq_eval_of_eval hC]
        simp only [h_s_c_ne_zero]
        rw [eval_as_aeval_transcendental_element_existence hC, eval_sylvester_eq_det hC, lifted_polynomial, AlgHom.map_det]
        congr 1
        ext i j
        simp [Nat.unpair_pair]⟩
    isZero := fun ⟨c, hc, h_s_c_ne_zero⟩ => ComputablePred.computable_iff.2 ⟨fun a => signed_nat_list.is_valid_partition (c a),
      computable_isConstant.comp hc, funext fun a => propext (by rw [eq_zero_iff_2 hC, h_s_c_ne_zero])⟩
    deriv := computable_degree
    size := by
      show Computable fun c : signed_nat_list => (c.map fun m => m.2.length + 1).sum
      fun_prop
    bounded := fun c v frame_derivative_formula => size_val_satisfies_predicate c v frame_derivative_formula
    enumerate := existence_computable_cover hC hE }

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
