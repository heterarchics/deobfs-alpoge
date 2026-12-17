import Proofs.primrec_composition_lemmas

noncomputable section

namespace bounded_height_framework.computable_polynomial_axioms_and_schanuel

open V.extended_scheme_height_properties

namespace implication_chain_to_conjunction

theorem bi_arithmetically_definable_triple_product (cl : computable_polynomial_axioms) (dl : arithmetically_definable_relation_axioms) (drop_prefix_x : recursion_scheme_axioms) :
    bi_arithmetically_definable fun (a : (ℕ × List ℕ) × List signed_nat_list) η => covers_indices_or_vanishes a.1.1 a.1.2 a.2 η := by
  have h_cd_positive : Primrec fun p : ((ℕ × List ℕ) × List signed_nat_list) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List signed_nat_list) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd h_cd_positive) (Primrec.list_length.comp h_cd_positive)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List signed_nat_list) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := primrec_iterated_composition cl drop_prefix_x hQ (drop_prefix_x.var Computable.snd) (primrec_list_nth_is drop_prefix_x h_cd_positive)
  exact congr_primitive_recursive_state_operations (drop_prefix_x.below (drop_prefix_x.or (primrec_pred dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem bi_arithmetically_definable_alt_construction (cl : computable_polynomial_axioms) (dl : arithmetically_definable_relation_axioms) (drop_prefix_x : recursion_scheme_axioms) :
    bi_arithmetically_definable fun (a : product_type_with_nat_list) η => a.2.good_hypotheses a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : product_type_with_nat_list => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : bi_arithmetically_definable fun (a : product_type_with_nat_list) x => a.2.1.val (indicator_fin2 a.1.2 x) ≠ 0 :=
    congr_primitive_recursive_state_operations (drop_prefix_x.not (drop_prefix_x.eq (primrec_val_composition_on_state drop_prefix_x) (drop_prefix_x.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : bi_arithmetically_definable fun (a : product_type_with_nat_list) x => a.2.mv_polynomial_var_image a.1.1 a.1.2 x 0 = 1 :=
    congr_primitive_recursive_state_operations (drop_prefix_x.eq (primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) (Primrec.id.pair (Primrec.const 0)))
      (drop_prefix_x.int (Computable.const 1))) fun _ _ => by simp
  have matrix_divisibility_implies_subspace_preservation : bi_arithmetically_definable fun (a : product_type_with_nat_list) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    primrec_pred dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have four_element_fin_vector : bi_arithmetically_definable fun (a : product_type_with_nat_list) x => ∀ j < a.2.2.1.length, a.2.mv_polynomial_var_image a.1.1 a.1.2 x j ≠ 0 ∧
      alg_hom_smoothness (a.2.2.2.1.getD j []) (a.2.mv_polynomial_var_image a.1.1 a.1.2 x j) (indicator_fin2 a.1.2 x) := by
    have r1 : bi_arithmetically_definable fun (p : product_type_with_nat_list × ℕ) x => p.1.2.mv_polynomial_var_image p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      congr_primitive_recursive_state_operations (drop_prefix_x.not (drop_prefix_x.eq (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) (drop_prefix_x.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : product_type_with_nat_list × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : bi_arithmetically_definable fun (p : product_type_with_nat_list × ℕ) x =>
        alg_hom_smoothness (p.1.2.2.2.1.getD p.2 []) (p.1.2.mv_polynomial_var_image p.1.1.1 p.1.1.2 x p.2) (indicator_fin2 p.1.1.2 x) :=
      primrec_iterated_composition cl drop_prefix_x hQ (primrec_mv_polynomial_var_image_on_pair drop_prefix_x)
        (primrec_comp_preserves drop_prefix_x (primrec_select_by_bool_on_pair drop_prefix_x) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (drop_prefix_x.below (drop_prefix_x.and r1 r2) hlen.to_comp).1
  have shifted_cl_index : bi_arithmetically_definable fun (a : product_type_with_nat_list) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.mv_polynomial_var_image a.1.1 a.1.2 x j := by
    have s : bi_arithmetically_definable fun (q : (product_type_with_nat_list × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.mv_polynomial_var_image q.1.1.1.1 q.1.1.1.2 x q.2 :=
      drop_prefix_x.eq (drop_prefix_x.var (Primrec.snd.comp Primrec.fst).to_comp)
        (primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : bi_arithmetically_definable fun (p : product_type_with_nat_list × ℕ) x => x p.2 = 0 :=
      congr_primitive_recursive_state_operations (drop_prefix_x.eq (drop_prefix_x.var Computable.snd) (drop_prefix_x.int (Computable.const 0))) fun _ _ => by simp
    exact (drop_prefix_x.below (drop_prefix_x.or z (drop_prefix_x.below s (hlen.comp Primrec.fst).to_comp).2) primrec_fst_of_triple.to_comp).1
  have main_result_49 : bi_arithmetically_definable fun (a : product_type_with_nat_list) x => ∀ l < a.1.2.length, alg_hom_smoothness (a.2.2.2.2.2.2.1.getD l [])
      (indicator_fin2 a.1.2 x l) (indicator_fin2 (List.range a.1.2.length) fun i =>
        a.2.submodule_x a.1.1 a.1.2 x (i + 1) / a.2.submodule_x a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : product_type_with_nat_list × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : binary_tree fun (q : (product_type_with_nat_list × ℕ) × ℕ) x =>
        q.1.1.2.submodule_x q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.submodule_x q.1.1.1.1 q.1.1.1.2 x 0 :=
      drop_prefix_x.div (primrec_comp_preserves drop_prefix_x (primrec_h_equality_on_nonzero_on_pair drop_prefix_x) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (primrec_comp_preserves drop_prefix_x (primrec_h_equality_on_nonzero_on_pair drop_prefix_x) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := drop_prefix_x.pick (T := fun p : product_type_with_nat_list × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (primrec_snd_of_triple.comp Primrec.fst))).to_comp hψ
    exact (drop_prefix_x.below (primrec_iterated_composition cl drop_prefix_x hQ (primrec_select_by_bool_on_pair drop_prefix_x) hpk)
      (Primrec.list_length.comp primrec_snd_of_triple).to_comp).1
  have exp_nilpotent_intertiner : Primrec fun ν : (product_type_with_nat_list × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (product_type_with_nat_list × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp exp_nilpotent_intertiner (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : binary_tree fun (ν : (product_type_with_nat_list × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    congr_number_field_bounds_and_homogeneous_components_3 (primrec_nat_cast_is drop_prefix_x (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((product_type_with_nat_list × ℕ) × ℕ) × (signed_nat_list × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((product_type_with_nat_list × ℕ) × ℕ) × (signed_nat_list × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have complex_sign_to_zmod2 := drop_prefix_x.val (Primrec.fst.comp (Primrec.snd (α := (product_type_with_nat_list × ℕ) × ℕ) (β := signed_nat_list × List (List ℕ)))).to_comp
    (drop_prefix_x.div (primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) (ha.pair Primrec.snd)) (primrec_comp_preserves drop_prefix_x (primrec_mv_polynomial_var_image_on_pair drop_prefix_x) (ha.pair hb)))
  have hrange : Primrec fun w : ((product_type_with_nat_list × ℕ) × ℕ) × (signed_nat_list × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have H_product_rule := drop_prefix_x.prod (primrec_comp_preserves drop_prefix_x (primrec_cross_ratio_determinant_with_list cl drop_prefix_x) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := drop_prefix_x.sum (drop_prefix_x.mul complex_sign_to_zmod2 H_product_rule) (Primrec.snd.comp he).to_comp
  have main_classification_result := (drop_prefix_x.below (drop_prefix_x.below (drop_prefix_x.eq (drop_prefix_x.mul hL (primrec_comp_preserves drop_prefix_x (primrec_h_equality_on_nonzero_on_pair drop_prefix_x) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp primrec_snd_of_triple)).to_comp).1
  exact congr_primitive_recursive_state_operations (drop_prefix_x.and c1 (drop_prefix_x.and c2 (drop_prefix_x.and matrix_divisibility_implies_subspace_preservation (drop_prefix_x.and four_element_fin_vector (drop_prefix_x.and shifted_cl_index (drop_prefix_x.and main_result_49 main_classification_result))))))
    fun _ _ => Iff.rfl

end implication_chain_to_conjunction

theorem main_result_computable_polynomial_axioms_and_schanuel : implication_chain_to_conjunction := fun cl dl drop_prefix_x =>
  ⟨implication_chain_to_conjunction.bi_arithmetically_definable_alt_construction cl dl drop_prefix_x, implication_chain_to_conjunction.bi_arithmetically_definable_triple_product cl dl drop_prefix_x⟩

end bounded_height_framework.computable_polynomial_axioms_and_schanuel
