import Proofs.primrec_computable_congr

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_chain_to_conjunction

open V.extended_scheme_height_properties

abbrev product_type_with_nat_list : Type := (ℕ × List ℕ) × certificate_type

theorem primrec_fst_of_triple : Primrec fun a : product_type_with_nat_list => a.1.1 := Primrec.fst.comp Primrec.fst

theorem primrec_snd_of_triple : Primrec fun a : product_type_with_nat_list => a.1.2 := Primrec.snd.comp Primrec.fst

theorem primrec_select_by_bool_on_pair (drop_prefix_x : recursion_scheme_axioms) : binary_tree fun (p : product_type_with_nat_list × ℕ) x => indicator_fin2 p.1.1.2 x p.2 :=
  primrec_list_nth_is drop_prefix_x primrec_snd_of_triple

theorem primrec_val_composition_on_state (drop_prefix_x : recursion_scheme_axioms) : binary_tree fun (a : product_type_with_nat_list) x => a.2.1.val (indicator_fin2 a.1.2 x) :=
  drop_prefix_x.val (Primrec.fst.comp Primrec.snd).to_comp (primrec_select_by_bool_on_pair drop_prefix_x)

theorem primrec_mv_polynomial_var_image_on_pair (drop_prefix_x : recursion_scheme_axioms) : binary_tree fun (p : product_type_with_nat_list × ℕ) x => p.1.2.mv_polynomial_var_image p.1.1.1 p.1.1.2 x p.2 := by
  have h1 : binary_tree fun (p : product_type_with_nat_list × ℕ) (x : ℕ → ℂ) => 1 / p.1.2.1.val (indicator_fin2 p.1.1.2 x) :=
    congr_number_field_bounds_and_homogeneous_components_3 (drop_prefix_x.div (drop_prefix_x.int (Computable.const 1)) (primrec_comp_preserves drop_prefix_x (primrec_val_composition_on_state drop_prefix_x) Primrec.fst)) fun _ _ => by simp
  have h2 : binary_tree fun (p : (product_type_with_nat_list × ℕ) × ℕ) x => indicator_fin2 (List.range p.1.1.1.1) x p.2 :=
    primrec_list_nth_is drop_prefix_x (Primrec.list_range.comp (primrec_fst_of_triple.comp Primrec.fst))
  have hc : Primrec fun p : product_type_with_nat_list × ℕ => p.1.2.2.1.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact congr_number_field_bounds_and_homogeneous_components_3 (drop_prefix_x.val hc.to_comp (drop_prefix_x.cons h1 h2)) fun _ _ => rfl

theorem primrec_ratio_of_derivatives_on_triple (cl : computable_polynomial_axioms) (drop_prefix_x : recursion_scheme_axioms) : binary_tree fun (p : product_type_with_nat_list × ℕ × ℕ) x => p.1.2.ratio_mod_p p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have boolean_component_weight : binary_tree fun (q : (product_type_with_nat_list × ℕ × ℕ) × ℕ) x =>
      cons_nat (q.1.1.2.mv_polynomial_var_image q.1.1.1.1 q.1.1.1.2 x q.1.2.2) (fun i => indicator_fin2 q.1.1.1.2 x i) q.2 :=
    drop_prefix_x.cons (primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (primrec_comp_preserves drop_prefix_x (primrec_select_by_bool_on_pair drop_prefix_x) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have he : Primrec fun p : product_type_with_nat_list × ℕ × ℕ => p.1.2.2.2.1.getD p.2.2 [] :=
    (Primrec.list_getD []).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have d1 := cl.deriv.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp he.to_comp
  have d0 := cl.deriv.comp (Computable.const 0) he.to_comp
  exact congr_number_field_bounds_and_homogeneous_components_3 (drop_prefix_x.sub (drop_prefix_x.int (Computable.const 0)) (drop_prefix_x.div (drop_prefix_x.val d1 boolean_component_weight) (drop_prefix_x.val d0 boolean_component_weight)))
    fun _ _ => by rw [Int.cast_zero]; rfl

theorem primrec_h_equality_on_nonzero_on_pair (drop_prefix_x : recursion_scheme_axioms) : binary_tree fun (p : product_type_with_nat_list × ℕ) x => p.1.2.submodule_x p.1.1.1 p.1.1.2 x p.2 := by
  have hj : binary_tree fun (q : (product_type_with_nat_list × ℕ) × ℕ) x => q.1.1.2.mv_polynomial_var_image q.1.1.1.1 q.1.1.1.2 x q.2 :=
    primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hf : Primrec fun p : product_type_with_nat_list × ℕ => p.1.2.2.2.2.2.1.getD p.2 ([], []) :=
    (Primrec.list_getD ([], [])).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd
  exact congr_number_field_bounds_and_homogeneous_components_3 (drop_prefix_x.div (drop_prefix_x.val (Primrec.fst.comp hf).to_comp hj) (drop_prefix_x.val (Primrec.snd.comp hf).to_comp hj))
    fun _ _ => rfl

theorem primrec_cross_ratio_determinant_with_list (cl : computable_polynomial_axioms) (drop_prefix_x : recursion_scheme_axioms) : binary_tree fun (p : product_type_with_nat_list × ℕ × List ℕ) x => p.1.2.reindexed_matrix_det p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hI : Primrec fun e : (product_type_with_nat_list × ℕ × List ℕ) × ℕ × ℕ => e.1.2.2.getD e.2.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun e : (product_type_with_nat_list × ℕ × List ℕ) × ℕ × ℕ => e.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun e : (product_type_with_nat_list × ℕ × List ℕ) × ℕ × ℕ => e.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec fun e : (product_type_with_nat_list × ℕ × List ℕ) × ℕ × ℕ => e.2.2 := Primrec.snd.comp Primrec.snd
  have h_proj_onto_lie := primrec_comp_preserves drop_prefix_x (primrec_ratio_of_derivatives_on_triple cl drop_prefix_x) (ha.pair (hl.pair hI))
  have filter_bilinear_form_step := primrec_comp_preserves drop_prefix_x (primrec_ratio_of_derivatives_on_triple cl drop_prefix_x) (ha.pair (hl.pair hb))
  have nat_seq_to_real_seq := primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) (ha.pair hI)
  have tower_height_base := primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) (ha.pair hb)
  have h_p_divides := drop_prefix_x.div (drop_prefix_x.sub (drop_prefix_x.mul h_proj_onto_lie tower_height_base) (drop_prefix_x.mul nat_seq_to_real_seq filter_bilinear_form_step)) (drop_prefix_x.pow tower_height_base (Computable.const 2))
  exact congr_number_field_bounds_and_homogeneous_components_3 (drop_prefix_x.det (Primrec.list_length.comp (primrec_snd_of_triple.comp Primrec.fst)).to_comp h_p_divides) fun _ _ => rfl

end bounded_height_framework.computable_polynomial_axioms_and_schanuel.implication_chain_to_conjunction
