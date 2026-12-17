import Proofs.computable_primitive_roots
import Proofs.greedy_filter_computability

namespace matrix_quadratic_forms_2

open computable_fin_encoding galois_stabilizer_spec NumberField IntermediateField galois_stabilizer_arithmetic.padic_norm_roots_of_unity

theorem isomorphic_divisor_classes.dim_eq_under_morphism {K : field_structure_def} {A B : proper_integral_group_object_galois_stabilizer_arithmetic K} (h : isomorphic_divisor_classes A B) : dim A = dim B := by
  obtain ⟨f, -⟩ := h
  exact congrArg (fun x => (WithBot.unbotD 0 x).toNat) (IsHomeomorph.topologicalKrullDim_eq _
    (AlgebraicGeometry.Scheme.homeoOfIso ((CategoryTheory.Over.forget _).mapIso f)).isHomeomorph)

noncomputable def equations (g : ℕ) (x : witness_data_type_abelian_variety_classification) : constraint_data_type :=
  (x.2.2.2.1, x.2.2.2.2.map (pseudo_rank_sum (tower_exponent_bound_matrix_quadratic_forms g (16 * x.1.1)) x.1.2))

def primitive_root_order_bound_matrix_quadratic_forms (g q d : ℕ) : ℕ := 9 * (q * q * (degree_bound_formula_matrix_quadratic_forms_3 g q d).factorial)

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

private theorem threshold_exists (field : computable_add_mul_on_algebraic_closure) {D H : ℕ → ℕ → ℕ} {q : ℕ → ℕ}
    (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) :
    ∃ R : ((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ → List constraint_data_type, Computable R ∧ ∀ α δ n g, ∃ (ζ : algebraic_closure_Q_galois_stabilizer_arithmetic) (k : ℕ) (L : List witness_data_type_abelian_variety_classification),
      k = primitive_root_order_bound_matrix_quadratic_forms g (q n) (D n (q n)) ∧ IsPrimitiveRoot ζ (2 * scaled_tower_exponent_bound g k ^ 2) ∧
      R (((α, δ), n), g) = (filter_by_relation (fun x y => open Classical in decide ((build_table_from_config g x).auxiliary_prop_structure
        (build_table_from_config g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L).map (equations g) ∧
      (∀ x ∈ L, exponent_triple_condition α δ ζ n g k (q n) (degree_bound_formula_matrix_quadratic_forms_3 g (q n) (D n (q n))) x) ∧
      ∀ m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses ℚ⟮α⟯ n → c.cover_structure ℚ⟮α⟯ (2 * δ) → c.good_table_structure ℚ⟮α⟯ (3 * δ) →
        c.approximation_conditions_one_point_action_gl_transform ζ (q n) (degree_bound_formula_matrix_quadratic_forms_3 g (q n) (D n (q n))) → c.choice_admissibility (H n k) →
          ∃ y, ((k, m), y) ∈ L ∧ build_table_from_config g ((k, m), y) = c := by
  classical
  have : number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_ring := ⟨field.1, field.2⟩
  obtain ⟨L, hL, l⟩ := injective_nonzero_coloring field (computability_structure_from_field field)
  obtain ⟨Z, morphism_evaluation_at_points, z⟩ := computable_primitive_roots field
  have n : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ => x.1.2 := number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .fst
  have q' := hq.comp n
  have d := hD.comp n q'
  have r : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ => degree_bound_formula_matrix_quadratic_forms_3 x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (computable_scaled_function .snd q') d) (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (.const 8) d))
      (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul d d)) (.const 1)
  have k : Computable fun x : ((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ => primitive_root_order_bound_matrix_quadratic_forms x.2 (q x.1.2) (D x.1.2 (q x.1.2)) :=
    number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (.const 9) (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul q' q') (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_factorial_computable_function_closure_5 r))
  have ζ := morphism_evaluation_at_points.comp (number_field_discriminant_height_bounds.prime_ideal_containment_set.mul (.const 2) (number_field_discriminant_height_bounds.prime_ideal_containment_set.pow (computable_pair_function_computable_fin_encoding .snd k) (.const 2)))
  have c := hL.comp ((Computable.fst.pair (Computable.snd.pair (hH.comp n k))).pair (k.pair (ζ.pair (q'.pair r))))
  have T := (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_pred_comp_computable_function_closure_5 computable_predicate_instance (g := fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ) × witness_data_type_abelian_variety_classification × witness_data_type_abelian_variety_classification =>
    (((x.1.1.1.1, q x.1.1.2, D x.1.1.2 (q x.1.1.2)), x.1.2), x.2)) ((((number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst))).pair
      ((q'.comp .fst).pair (d.comp .fst))).pair (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .fst)).pair .snd)).decide
  have x : Computable fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ) × witness_data_type_abelian_variety_classification => x.2.2.2.2 := number_field_discriminant_height_bounds.prime_ideal_containment_set.snd (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .snd))
  have e : Computable fun x : (((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ) × witness_data_type_abelian_variety_classification => equations x.1.2 x.2 := (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 x).pair
    (computable_map_range_to_pairs (computable_scaled_function (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .fst) (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd))) (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .snd))
      (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd x))
  refine ⟨_, computable_map_of_computable_list (computable_filter_by_relation (T := fun (a : ((algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) × ℕ) x y => decide ((build_table_from_config a.2 x).auxiliary_prop_structure
    (build_table_from_config a.2 ((x.1.1, y.1.2), y.2)) ℚ⟮a.1.1.1⟯ (q a.1.2) (D a.1.2 (q a.1.2)))) T c) e, fun α δ n g =>
      ⟨_, _, _, rfl, z _ ?_, rfl, l _ _ _ _ _ _ _ _ _⟩⟩
  have := q₀ n
  unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms primitive_root_order_bound_matrix_quadratic_forms
  positivity

theorem computable_solver_exists (field : computable_add_mul_on_algebraic_closure) {β : ℕ → ℕ} {D H : ℕ → ℕ → ℕ}
    {q : ℕ → ℕ} (hD : Computable₂ D) (hH : Computable₂ H) (hq : Computable q) (q₀ : ∀ n, q n ≠ 0) (covers : is_quasi_polarizable_by β)
    (sound : main_theorem_statement_matrix_quadratic_forms) (complete : bounded_degree_isogeny_statement β D) (submodule_family_from_aux : curve_existence_statement β q H) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → good_ring_def R b := by
  classical
  obtain ⟨R, hR, approximating_set⟩ := threshold_exists field hD hH hq q₀
  obtain ⟨N, hN, level⟩ := bracketing_existence_bound field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g), number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_flatMap
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.add .snd (.const 1))) (h := fun (x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) g => R ((x.1, N x), g))
    (hR.comp (((number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst).pair (hN.comp .fst)).pair .snd)), fun b hb => ?_⟩
  have key (α δ : algebraic_closure_Q_galois_stabilizer_arithmetic) [NumberField ℚ⟮α⟯] (deg : Module.finrank ℚ ℚ⟮α⟯ ≤ b) (m : δ ∈ ℚ⟮α⟯) (o : δ ≠ 0)
      (i : IsIntegral ℤ δ) (g : ℕ) (hg : g ≤ b) :
      (∀ x ∈ R (((α, δ), N ((α, δ), b)), g), ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, dim A = g ∧ cover_structure b δ A ∧ cone_lift_structure x A) ∧
      (∀ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, dim A = g → cover_structure b δ A → ∃ x ∈ R (((α, δ), N ((α, δ), b)), g), cone_lift_structure x A) ∧
      (R (((α, δ), N ((α, δ), b)), g)).Pairwise fun x y =>
        ∀ A B : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, cone_lift_structure x A → cone_lift_structure y B → ¬ isomorphic_divisor_classes A B := by
    obtain ⟨h₂, h₃, field_sum_sq_bound, sigma_tendsto_at_top⟩ := level α δ b
    replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
    obtain ⟨ζ, k, L, hk, root, e, pass, generate_candidate_configs⟩ := approximating_set α δ (N ((α, δ), b)) g
    generalize N ((α, δ), b) = n at *
    obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = δ :=
      ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
    have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = 2 * ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) := rfl
    have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = 3 * ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) := rfl
    have nine : 9 ∣ k := hk ▸ dvd_mul_right _ _
    have above {A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯} (good : cover_structure b ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) A) : bounded_rank_property (β n) n A :=
      ⟨good.1.trans (hb _ h₃), fun w E l => ((integral_element_norm_two_three x).1 good.2).1 w E
        (le_antisymm (norm_embedding_le_one (E.e.comp (algebraMap ℚ⟮α⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)) (2 * x)) (two ▸ sigma_tendsto_at_top _ E.e o l))⟩
    have degree_bound_extension_to_larger_dimension (y) (hy : y ∈ L) : ∃ A : proper_integral_group_object_galois_stabilizer_arithmetic ℚ⟮α⟯, dim A = g ∧ cover_structure b ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) A ∧
        (build_table_from_config g y).chamber_condition A ∧ cone_lift_structure (equations g y) A := by
      have p := pass y hy
      obtain ⟨A, dim, h_dim_3, -⟩ := p.valid.existence_of_dim_g_field_with_property
      exact ⟨A, dim, ⟨dim.trans_le hg, (integral_element_norm_two_three x).2 ⟨(p.valid.ring_membership_equiv h_dim_3 x).1 (two ▸ p.two),
        (p.valid.three_x_torsion_criterion (p.exponent ▸ nine) (p.valid.bounded_degree_ring_existence covers h₂ deg field_sum_sq_bound (hg.trans (hb _ h₃)))
          h_dim_3 x).1 (three ▸ p.three)⟩⟩, h_dim_3, trivial_cone_ring_equiv_extension p.length p.valid A h_dim_3⟩
    obtain ⟨sub, pair, cover⟩ := filter_by_relation_properties (fun x y => open Classical in decide ((build_table_from_config g x).auxiliary_prop_structure
      (build_table_from_config g ((x.1.1, y.1.2), y.2)) ℚ⟮α⟯ (q n) (D n (q n)))) L
    rw [e]
    refine ⟨List.forall_mem_map.2 fun y hy => (degree_bound_extension_to_larger_dimension y (sub.subset hy)).imp fun _ h => ⟨h.1, h.2.1, h.2.2.2⟩,
      ?_, List.pairwise_map.2 (pair.imp_of_mem ?_)⟩
    · rintro A rfl good
      obtain ⟨p, p'⟩ := (integral_element_norm_two_three x).1 good.2
      obtain ⟨m, c, valid, small, h_dim_3, f⟩ := submodule_family_from_aux _ n A k _ ζ h₂ deg field_sum_sq_bound (above good)
        (by have := q₀ n; rw [hk, primitive_root_order_bound_matrix_quadratic_forms]; positivity) (Dvd.intro_left 9 hk.symm) root
      obtain ⟨y, hy, rfl⟩ := generate_candidate_configs m c valid (two ▸ (valid.ring_membership_equiv h_dim_3 x).2 p) (three ▸
        (valid.three_x_torsion_criterion nine (valid.bounded_degree_ring_existence covers h₂ deg field_sum_sq_bound (hg.trans (hb _ h₃))) h_dim_3 x).2 p') f small
      obtain h | ⟨⟨⟨k', m'⟩, z⟩, hz, h⟩ := cover _ hy
      · exact ⟨_, List.mem_map_of_mem h, trivial_cone_ring_equiv_extension (pass _ hy).length valid A h_dim_3⟩
      · obtain ⟨B, -, -, d, p⟩ := degree_bound_extension_to_larger_dimension _ (sub.subset hz)
        have u := pass _ (sub.subset hz)
        obtain rfl : k' = k := u.exponent
        exact ⟨_, List.mem_map_of_mem hz, p.satisfaction_downward_closed
          (sound _ n n _ _ _ _ _ _ ζ _ _ A B valid u.valid f u.submodule_family_from_aux h_dim_3 d (by simpa using h))⟩
    · rintro ⟨⟨k₁, m₁⟩, y⟩ ⟨⟨k₂, m₂⟩, z⟩ hy hz h A B p p' j
      obtain ⟨A', -, good, d, r⟩ := degree_bound_extension_to_larger_dimension _ (sub.subset hy)
      obtain ⟨B', -, -, d', r'⟩ := degree_bound_extension_to_larger_dimension _ (sub.subset hz)
      have u := pass _ (sub.subset hy)
      have v := pass _ (sub.subset hz)
      obtain rfl : k₁ = k := u.exponent
      obtain rfl : k₂ = k₁ := v.exponent
      exact (show ¬ _ by simpa using h) (complete _ n n n _ _ _ _ _ _ ζ _ _ A' B' deg field_sum_sq_bound (hg.trans (hb _ h₃)) (above good)
        u.valid v.valid u.submodule_family_from_aux v.submodule_family_from_aux d d' (((p'.satisfaction_downward_closed j).satisfaction_downward_closed (r.implies_matrix_quadratic_forms_3 p)).implies_matrix_quadratic_forms_3 r'))
  refine ⟨fun α δ _ deg m o i => ⟨fun x hx => ?_, fun A good => ?_⟩, fun α δ _ deg m o i =>
    List.pairwise_flatMap.2 ⟨fun g hg => (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).2.2,
      List.pairwise_lt_range.imp_of_mem fun {g g'} hg hg' l x hx y hy A B p p' j => l.ne ?_⟩⟩
  · obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
    exact ((key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx).imp fun _ h => h.2
  · obtain ⟨x, hx, p⟩ := (key α δ deg m o i _ good.1).2.1 A rfl good
    exact ⟨x, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hx⟩, p⟩
  · obtain ⟨A', rfl, -, r⟩ := (key α δ deg m o i g (Nat.lt_succ_iff.1 (List.mem_range.1 hg))).1 x hx
    obtain ⟨B', rfl, -, r'⟩ := (key α δ deg m o i g' (Nat.lt_succ_iff.1 (List.mem_range.1 hg'))).1 y hy
    exact (r.implies_matrix_quadratic_forms_3 p).dim_eq_under_morphism.trans (j.dim_eq_under_morphism.trans (p'.implies_matrix_quadratic_forms_3 r').dim_eq_under_morphism)

end matrix_quadratic_forms_2
