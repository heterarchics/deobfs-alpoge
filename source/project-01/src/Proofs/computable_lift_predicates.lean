import Proofs.computable_lattice_predicates
import Proofs.padic_norm_computable_bound

namespace matrix_quadratic_forms_2.computable_fin_encoding

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField

variable {α : Type} [Primcodable α] {g k m r s c q : α → ℕ}

theorem computable_exists_lift_scalar {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x)
    (hc : Computable c) : ComputablePred fun a => ∃ t, lift (g a) (r a) (x a) = c a • t :=
  (computable_pred_exists_lift_eq_smul hg hr hr hx hx hc (const 1)).of_eq fun a =>
    ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - lift (g a) (r a) (x a), by rwa [one_smul, add_sub_cancel]⟩⟩

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] {β δ : α → algebraic_closure_Q_galois_stabilizer_arithmetic} {C : α → List ℕ} {W V F : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} {ν O : α → List algebraic_closure_Q_galois_stabilizer_arithmetic}
  (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] fixed_element_under_stabilizer padic_norm_dominance_matrix_quadratic_forms_2

theorem computable_universal_predicate_with_image (hν : Computable ν) (hr : Computable r) (hc : Computable c) (hq : Computable q) :
    ComputablePred fun a => ∀ x y : extended_index_type_sieve_bilinear_intersection_axioms (Fin (g a)) (r a), (∃ t, approximation_hypotheses_valuation_definitions.up x = c a • t) → (∃ t, approximation_hypotheses_valuation_definitions.up y = c a • t) →
      padic_norm_dominance_matrix_quadratic_forms_2 (δ a) (mv_to_adjoin (fin_function_fin_equiv_sq (g a) (r a)) (ν a) x)
        (mv_to_adjoin (fin_function_fin_equiv_sq (g a) (r a)) (ν a) '' {b' | ∃ t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up y + q a • t}) := by
  classical
  have n := computable_range_of_pow_expr hg hr
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_fst_computable_function_closure_5 .fst
  have p := computable_pred_exists_lift_eq_smul (hg.comp π) (hr.comp π) (hr.comp π) .snd (snd .fst) (const 1) (hq.comp π)
  have L := computable_map_of_computable_list (computable_filter_of_computable_list (n.comp .fst) p) (computable_list_getD_computable_function_closure_5 (hν.comp π) .snd (const 0))
  have d := computable_pred_comp_computable_function_closure_5 padic_set_membership_computable (computable_pair_computable_function_closure_5_2 (hδ.comp π) (computable_pair_computable_function_closure_5_2 (computable_list_getD_computable_function_closure_5 (hν.comp π) .snd (const 0)) (L.comp .fst)))
  refine (computablePred_forall_mem (computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_exists_lift_scalar (hg.comp π) (hr.comp π) .snd (hc.comp π)) (computable_pred_imp_computable_function_closure_5
    (computable_exists_lift_scalar (hg.comp π) (hr.comp π) (snd .fst) (hc.comp π)) d)) (n.comp .fst)) n).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← exists_iff_range (fin_function_fin_equiv_sq _ _), ← main_implication_chain_1_placeholder, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem computable_pred_eval_computable_fin_encoding_3 (hW : Computable W) (hk : Computable k) (hm : Computable m) (hβ : Computable β)
    (hC : Computable C) (hV : Computable V) : ComputablePred fun a =>
      (computable_structure_def (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).good_table_structure ℚ⟮β a⟯ (δ a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_pair_function_computable_fin_encoding hg hk)
  refine (computable_pred_and_computable_function_closure_5 (computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_lift_zero_check (hg.comp .fst) (T.comp .fst) .snd)
    (computable_universal_predicate_with_image (hg.comp .fst) (hδ.comp .fst) (computable_list_getD_computable_function_closure_5 (hW.comp .fst) .snd (const [])) (N.comp .fst)
      ((map_div_2 N (const 9)).comp .fst) ((map_div_2 N (const 3)).comp .fst))) (computable_range_of_pow_expr hg T))
        (computable_pred_rational_ratio_condition hg hδ hk hm (map_div_2 (mul (const 16) (computable_pair_function_computable_fin_encoding hg hk)) (const 3)) T hβ hC
          hV)).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← main_implication_chain_1_placeholder]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.distance_is_little_o, h.fixed⟩⟩

end computable_fin_encoding

open computable_fin_encoding galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField

theorem primcodable_implies (h : ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure → computability_structure) : computable_reduction_exists := by
  intro _ c
  classical
  have : computable_ring := ⟨c.1, c.2⟩
  obtain ⟨S, hS, s⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_enumeration_of_set_galois_stable_sets_ring_automorphisms
  have π : Computable fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × ℕ × ℕ × ℕ => x.1.2.1 := computable_fst_computable_function_closure_5 (snd .fst)
  have T := pow (mul (mul (const 16) (computable_fst_computable_function_closure_5 .snd)) (computable_pair_function_computable_fin_encoding π (computable_fst_computable_function_closure_5 .snd))) π
  have H := computable_list_range_computable_function_closure_5 (add (snd (Computable.snd (α := (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) (β := ℕ × ℕ))) (const 1))
  have L := computable_flat_map_of_computable_list (computable_cartesian_product_of_lists H (computable_cartesian_product_of_lists H H)) (computable_generate_candidate_configs π
    (computable_fst_computable_function_closure_5 .snd) (computable_fst_computable_function_closure_5 (snd .snd)) (snd (snd .snd)) (mul T T) (computable_scaled_function π (computable_fst_computable_function_closure_5 .snd)) (hS.comp (snd (snd .fst))))
  have x : Computable fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × witness_data_type_abelian_variety_classification => x.2.2 := snd .snd
  have v : ComputablePred fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × witness_data_type_abelian_variety_classification =>
      (build_table_from_config x.1.2.1 x.2).good_hypotheses ℚ⟮x.1.1.1.1⟯ x.1.1.2 :=
    computable_pred_eval_computable_fin_encoding_2 (h c) (computable_fst_computable_function_closure_5 (snd .fst)) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .fst)) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 x))
      (computable_fst_computable_function_closure_5 (snd (computable_fst_computable_function_closure_5 x))) (computable_fst_computable_function_closure_5 (snd x)) (snd (snd (snd x))) (snd (snd (computable_fst_computable_function_closure_5 x))) (computable_fst_computable_function_closure_5 (snd (snd x)))
        (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)))
  have w : ComputablePred fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × witness_data_type_abelian_variety_classification =>
      (build_table_from_config x.1.2.1 x.2).cover_structure ℚ⟮x.1.1.1.1⟯ (2 * x.1.1.1.2) :=
    computable_pred_structural_result (computable_fst_computable_function_closure_5 (snd .fst)) (computable_mul_computable_function_closure_2_3 (const 2) (snd (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .snd))
      (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 x)) (computable_fst_computable_function_closure_5 (snd x)) (snd (snd (computable_fst_computable_function_closure_5 x)))
  have u : ComputablePred fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × witness_data_type_abelian_variety_classification =>
      (build_table_from_config x.1.2.1 x.2).good_table_structure ℚ⟮x.1.1.1.1⟯ (3 * x.1.1.1.2) :=
    computable_pred_eval_computable_fin_encoding_3 (computable_fst_computable_function_closure_5 (snd .fst)) (computable_mul_computable_function_closure_2_3 (const 3) (snd (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)))) (computable_fst_computable_function_closure_5 (snd (computable_fst_computable_function_closure_5 x)))
      (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .snd)) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 x)) (computable_fst_computable_function_closure_5 (snd x))
  refine ⟨_, computable_map_of_computable_list (computable_filter_of_computable_list L (computable_pred_and_computable_function_closure_5 (computable_pred_and_computable_function_closure_5 (computable_pred_nat_dvd (const 9) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd))) (computable_pred_and_computable_function_closure_5 v (computable_pred_and_computable_function_closure_5 w u)))
    (computable_pred_eq_computable_function_closure_5 (computable_list_length_computable_function_closure_5 (computable_fst_computable_function_closure_5 (snd (snd x)))) (snd (computable_fst_computable_function_closure_5 .snd)))))
    (computable_pair_computable_function_closure_5_2 (computable_fst_computable_function_closure_5 (snd (snd x))) (computable_map_range_to_pairs (computable_scaled_function (computable_fst_computable_function_closure_5 (snd .fst))
      (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd))) (snd (computable_fst_computable_function_closure_5 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c d v w u o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨d, v, w, u⟩, l⟩, rfl⟩
    exact ⟨_, _, _, d, v, w, u, trivial_cone_ring_equiv_extension l v⟩
  · obtain ⟨y, p, rfl⟩ := config_surjectivity_onto_table v fun z q => (s H z).2 (o.2 z q)
    have l := (number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.list_prefixes_n_mem_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
      ⟨d, v, w, u⟩, l⟩, trivial_cone_ring_equiv_extension l v⟩

end matrix_quadratic_forms_2
