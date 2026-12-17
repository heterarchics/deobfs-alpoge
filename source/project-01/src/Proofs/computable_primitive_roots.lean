import Proofs.poly_interpolation_span

namespace matrix_quadratic_forms_2

open computable_fin_encoding galois_stabilizer_spec number_field_discriminant_height_bounds.prime_ideal_containment_set IntermediateField

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

attribute [local irreducible] auxiliary_data_structure_matrix_quadratic_forms.auxiliary_prop_structure in
theorem computable_predicate_instance [computable_ring] : ComputablePred fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ) × witness_data_type_abelian_variety_classification × witness_data_type_abelian_variety_classification =>
    (build_table_from_config x.1.2 x.2.1).auxiliary_prop_structure (build_table_from_config x.1.2 ((x.2.1.1.1, x.2.2.1.2), x.2.2.2)) ℚ⟮x.1.1.1⟯ x.1.1.2.1 x.1.1.2.2 :=
  have x : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ) × witness_data_type_abelian_variety_classification × witness_data_type_abelian_variety_classification => x.2.1 := computable_fst_computable_function_closure_5 .snd
  have y : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × ℕ) × witness_data_type_abelian_variety_classification × witness_data_type_abelian_variety_classification => x.2.2 := snd .snd
  (computable_pairing_relation (C := fun x => x.2.1.2.1.1) (C' := fun x => x.2.2.2.1.1) (W := fun x => x.2.1.2.1.2.1)
    (W' := fun x => x.2.2.2.1.2.1) (F := fun x => x.2.1.2.2.2.2) (F' := fun x => x.2.2.2.2.2.2)
    (ν := fun x => x.2.1.2.1.2.2) (ν' := fun x => x.2.2.2.1.2.2) (snd .fst) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 x)) (snd (computable_fst_computable_function_closure_5 x)) (snd (computable_fst_computable_function_closure_5 y))
    (computable_fst_computable_function_closure_5 (snd (computable_fst_computable_function_closure_5 .fst))) (snd (snd (computable_fst_computable_function_closure_5 .fst))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .fst)) (computable_fst_computable_function_closure_5 (snd (snd x))) (computable_fst_computable_function_closure_5 (snd (snd y)))
    (computable_fst_computable_function_closure_5 (snd (snd (snd x)))) (computable_fst_computable_function_closure_5 (snd (snd (snd y))))).of_eq fun _ => Iff.rfl

structure exponent_triple_condition (α δ ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (n g k q R : ℕ) (x : witness_data_type_abelian_variety_classification) : Prop where
  exponent : x.1.1 = k
  length : x.2.2.2.1.length = x.1.2
  valid : (build_table_from_config g x).good_hypotheses ℚ⟮α⟯ n
  two : (build_table_from_config g x).cover_structure ℚ⟮α⟯ (2 * δ)
  three : (build_table_from_config g x).good_table_structure ℚ⟮α⟯ (3 * δ)
  submodule_family_from_aux : (build_table_from_config g x).approximation_conditions_one_point_action_gl_transform ζ q R

theorem injective_nonzero_coloring (c : computable_add_mul_on_algebraic_closure) (D : computability_structure) :
    ∃ L : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ → List witness_data_type_abelian_variety_classification, Computable L ∧ ∀ α δ n g H k ζ q R,
      (∀ x ∈ L ((((α, δ), n), g, H), k, ζ, q, R), exponent_triple_condition α δ ζ n g k q R x) ∧
      ∀ m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses ℚ⟮α⟯ n → c.cover_structure ℚ⟮α⟯ (2 * δ) → c.good_table_structure ℚ⟮α⟯ (3 * δ) → c.approximation_conditions_one_point_action_gl_transform ζ q R →
        c.choice_admissibility H → ∃ y, ((k, m), y) ∈ L ((((α, δ), n), g, H), k, ζ, q, R) ∧ build_table_from_config g ((k, m), y) = c := by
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
    computable_pred_eval_computable_fin_encoding_2 D (computable_fst_computable_function_closure_5 (snd .fst)) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .snd)) (snd (computable_fst_computable_function_closure_5 .fst)) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 x))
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
  have L' := computable_filter_of_computable_list L (computable_pred_and_computable_function_closure_5 (computable_pred_and_computable_function_closure_5 v (computable_pred_and_computable_function_closure_5 w u)) (computable_pred_eq_computable_function_closure_5 (computable_list_length_computable_function_closure_5 (computable_fst_computable_function_closure_5 (snd (snd x)))) (snd (computable_fst_computable_function_closure_5 .snd))))
  have y : Computable fun x : ((((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × witness_data_type_abelian_variety_classification => x.1.2.2 := snd (snd .fst)
  have f : ComputablePred fun x : ((((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ × ℕ) × ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic × ℕ × ℕ) × witness_data_type_abelian_variety_classification => x.2.1.1 ≠ 0 ∧
      (build_table_from_config x.1.1.2.1 x.2).approximation_conditions_one_point_action_gl_transform x.1.2.2.1 x.1.2.2.2.1 x.1.2.2.2.2 :=
    computable_pred_composition (computable_fst_computable_function_closure_5 (snd (computable_fst_computable_function_closure_5 .fst))) (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (computable_fst_computable_function_closure_5 (snd y)) (snd (snd y)) (computable_fst_computable_function_closure_5 y)
      (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 (snd .snd))) (computable_fst_computable_function_closure_5 (snd (computable_fst_computable_function_closure_5 (snd .snd))))
  refine ⟨_, computable_filter_of_computable_list (L'.comp .fst) (computable_pred_and_computable_function_closure_5 f (computable_pred_eq_computable_function_closure_5 (computable_fst_computable_function_closure_5 (computable_fst_computable_function_closure_5 .snd)) (computable_fst_computable_function_closure_5 (snd .fst)))),
    fun α δ n g H k ζ q R => ?_⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  refine ⟨fun y ⟨⟨_, ⟨v, w, u⟩, l⟩, f, e⟩ => ⟨e, l, v, w, u, f.2⟩, fun m c v w u f o => ?_⟩
  obtain ⟨y, p, rfl⟩ := config_surjectivity_onto_table v fun z q => (s H z).2 (o.2 z q)
  have l := (number_field_discriminant_height_bounds.recursively_enumerable_predicates_2.list_prefixes_n_mem_iff.1 (List.mem_product.1 (List.mem_product.1 (List.mem_product.1
    (List.mem_product.1 p).2).2).2).1).1
  have := o.1
  exact ⟨_, ⟨⟨List.mem_flatMap.2 ⟨(k, m, _), by simp only [List.mem_product, List.mem_range]; omega, p⟩,
    ⟨v, w, u⟩, l⟩, ⟨v.ne_zero, f⟩, trivial⟩, rfl⟩

theorem computable_primitive_roots (c : computable_add_mul_on_algebraic_closure) :
    ∃ Z : ℕ → algebraic_closure_Q_galois_stabilizer_arithmetic, Computable Z ∧ ∀ N, N ≠ 0 → IsPrimitiveRoot (Z N) N := by
  have : computable_ring := ⟨c.1, c.2⟩
  obtain ⟨Z, morphism_evaluation_at_points, z⟩ := computable_choice (r := fun (N : ℕ) (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) => ζ ^ N = 1 ∧ ∀ l ∈ List.range N, 0 < l → ¬ ζ ^ l = 1)
    (computable_pred_and_computable_function_closure_5 (computable_pred_eq_computable_function_closure_5 (computable_pow_computable_function_closure_2_3 .snd .fst) (const 1)) (computable_pred_forall_mem_list_computable_function_closure_5 (r := fun (x : ℕ × algebraic_closure_Q_galois_stabilizer_arithmetic) l => 0 < l → ¬ x.2 ^ l = 1)
      (computable_pred_imp_computable_function_closure_5 (computable_pred_nat_lt_computable_function_closure_5 (const 0) .snd) (computable_pred_eq_computable_function_closure_5 (computable_pow_computable_function_closure_2_3 (snd .fst) .snd) (const 1)).not) (computable_list_range_computable_function_closure_5 .fst))) fun N => by
    rcases eq_or_ne N 0 with rfl | o
    · exact ⟨1, pow_zero _, by simp⟩
    have := NeZero.mk o
    obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot algebraic_closure_Q_galois_stabilizer_arithmetic N
    exact ⟨ζ, h.pow_eq_one, fun l m p => h.pow_ne_one_of_pos_of_lt p.ne' (List.mem_range.1 m)⟩
  exact ⟨Z, morphism_evaluation_at_points, fun N o => .mk_of_lt _ o.bot_lt (z N).1 fun l p m => (z N).2 l (List.mem_range.2 m) p⟩

end matrix_quadratic_forms_2
