import Proofs.computable_integral_basis
import Proofs.computable_config_encoding

namespace matrix_quadratic_forms_2.computable_fin_encoding

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField

variable {α : Type} [Primcodable α] [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] [computable_ring] {g k m r s : α → ℕ} {β δ : α → algebraic_closure_Q_galois_stabilizer_arithmetic}
  {C : α → List ℕ} {W V F : α → List (List algebraic_closure_Q_galois_stabilizer_arithmetic)} {ν O : α → List algebraic_closure_Q_galois_stabilizer_arithmetic} (hg : Computable g) (hδ : Computable δ)
include hg hδ

attribute [local irreducible] fixed_element_under_stabilizer padic_norm_dominance_matrix_quadratic_forms_2

theorem computable_pred_shifted_lattice_membership (hν : Computable ν) : ComputablePred fun a => ∀ x y : extended_index_type_sieve_bilinear_intersection_axioms (Fin (g a)) 8,
    padic_norm_dominance_matrix_quadratic_forms_2 (δ a) (mv_to_adjoin (fin_function_fin_equiv_sq (g a) 8) (ν a) x)
      (mv_to_adjoin (fin_function_fin_equiv_sq (g a) 8) (ν a) '' {b' | ∃ t, approximation_hypotheses_valuation_definitions.up b' = approximation_hypotheses_valuation_definitions.up y + 2 • t}) := by
  classical
  have c := computable_range_of_pow_expr hg (const 8)
  have p := computable_pred_exists_lift_eq_smul (hg.comp (computable_fst_computable_function_closure_5 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_map_of_computable_list (computable_filter_of_computable_list (c.comp .fst) p) (computable_list_getD_computable_function_closure_5 (hν.comp (computable_fst_computable_function_closure_5 .fst)) .snd (const 0))
  have q := computable_pred_comp_computable_function_closure_5 padic_set_membership_computable
    (computable_pair_computable_function_closure_5_2 (hδ.comp (computable_fst_computable_function_closure_5 .fst)) (computable_pair_computable_function_closure_5_2 (computable_list_getD_computable_function_closure_5 (hν.comp (computable_fst_computable_function_closure_5 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computablePred_forall_mem (computablePred_forall_mem q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← exists_iff_range (fin_function_fin_equiv_sq _ _), ← main_implication_chain_1_placeholder, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

theorem computable_pred_rational_ratio_condition (hk : Computable k) (hm : Computable m) (hr : Computable r) (hs : Computable s)
    (hβ : Computable β) (hC : Computable C) (hV : Computable V) :
    ComputablePred fun a => ∀ l z, (fin_function_fin_equiv_sq (g a) (k a) z : ℕ) ∈ C a →
      ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), approximation_hypotheses_valuation_definitions.up l = r a • (approximation_hypotheses_valuation_definitions.up z + k a • t) →
        ∀ i j : Fin (m a), fixed_element_under_stabilizer ℚ⟮β a⟯ (δ a)
          (mv_to_adjoin (fin_function_fin_equiv_sq (g a) (s a)) ((V a).getD i []) l / mv_to_adjoin (fin_function_fin_equiv_sq (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_fst_computable_function_closure_5 .fst
  have e : Computable fun x : ((α × ℕ) × ℕ) × ℕ =>
      ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0 :=
    computable_div_computable_function_closure_5_3 (computable_list_getD_computable_function_closure_5 (computable_list_getD_computable_function_closure_5 (hV.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (snd .fst) (const [])) (snd (computable_fst_computable_function_closure_5 .fst)) (const 0))
      (computable_list_getD_computable_function_closure_5 (computable_list_getD_computable_function_closure_5 (hV.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) .snd (const [])) (snd (computable_fst_computable_function_closure_5 .fst)) (const 0))
  have u := computable_pred_comp_computable_function_closure_5 (computable_predicate_divisibility ⟨computable_ring.add, computable_ring.mul⟩)
    (computable_pair_computable_function_closure_5_2 (hβ.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (computable_pair_computable_function_closure_5_2 (hδ.comp (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) e))
  have q := computablePred_forall_mem (computablePred_forall_mem u (computable_list_range_computable_function_closure_5 (hm.comp π))) (computable_list_range_computable_function_closure_5 (hm.comp .fst))
  refine (computablePred_forall_mem (computablePred_forall_mem (computable_pred_imp_computable_function_closure_5 (computable_pred_mem_list .snd (hC.comp π)) (computable_pred_imp_computable_function_closure_5
    (computable_pred_exists_lift_eq_smul (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (computable_pred_comp_computable_function_closure_5 q .fst))) ((computable_range_of_pow_expr hg hk).comp .fst)) (computable_range_of_pow_expr hg hs)).of_eq fun a => ?_
  simp only [← forall_iff_range (fin_function_fin_equiv_sq _ _), ← forall_iff_range (Equiv.refl (Fin (m a))), ← main_implication_chain_1_placeholder,
    mv_to_adjoin, Equiv.refl_apply, forall_exists_index]

theorem computable_pred_structural_result (hk : Computable k) (hm : Computable m) (hβ : Computable β) (hC : Computable C)
    (hV : Computable V) (hν : Computable ν) : ComputablePred fun a =>
      (computable_structure_def (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).cover_structure ℚ⟮β a⟯ (δ a) :=
  (computable_pred_and_computable_function_closure_5 (computable_pred_shifted_lattice_membership hg hδ hν) (computable_pred_rational_ratio_condition hg hδ hk hm
    (mul (const 4) (computable_pair_function_computable_fin_encoding hg hk)) (mul (mul (const 16) hk) (computable_pair_function_computable_fin_encoding hg hk)) hβ hC hV)).of_eq
      fun _ => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.distance_is_little_o, h.fixed⟩⟩

end computable_fin_encoding

open computable_fin_encoding galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField

theorem primcodable_implication_conclusion (h : ∀ [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic], computable_add_mul_on_algebraic_closure → computability_structure) : computable_cover_existence := by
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
      (build_table_from_config x.1.2.1 x.2).cover_structure ℚ⟮x.1.1.1.1⟯ x.1.1.1.2 :=
    computable_pred_structural_result (computable_fst_computable_function_closure_5 (snd .fst)) (snd (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .snd))
      (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 x)) (computable_fst_computable_function_closure_5 (snd x)) (snd (snd (computable_fst_computable_function_closure_5 x)))
  refine ⟨_, computable_map_of_computable_list (computable_filter_of_computable_list L (computable_pred_and_computable_function_closure_5 (computable_pred_and_computable_function_closure_5 v w) (computable_pred_eq_computable_function_closure_5 (computable_list_length_computable_function_closure_5 (computable_fst_computable_function_closure_5 (snd (snd x)))) (snd (computable_fst_computable_function_closure_5 .snd)))))
    (computable_pair_computable_function_closure_5_2 (computable_fst_computable_function_closure_5 (snd (snd x))) (computable_map_range_to_pairs (computable_scaled_function (computable_fst_computable_function_closure_5 (snd .fst))
      (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd))) (snd (computable_fst_computable_function_closure_5 .snd)) (snd (snd (snd x))))), fun α δ n g H => ?_⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq, exists_exists_and_eq_and]
  refine ⟨?_, fun k m c v w o => ?_⟩
  · rintro _ ⟨y, ⟨-, ⟨v, w⟩, l⟩, rfl⟩
    exact ⟨_, _, _, v, w, trivial_cone_ring_equiv_extension l v⟩
  · obtain ⟨y, p, rfl⟩ := config_surjectivity_onto_table v fun z q => (s H z).2 (o.2 z q)
    have l := (number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.list_prefixes_n_mem_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
      (List.mem_product.1 p).2).2).2).1).1
    have := o.1
    exact ⟨_, ⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩, ⟨v, w⟩, l⟩,
      trivial_cone_ring_equiv_extension l v⟩

end matrix_quadratic_forms_2
