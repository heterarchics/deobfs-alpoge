import Proofs.computable_growth_bound
import Proofs.schmidt_subspace_torsion
import Proofs.computable_lift_predicates

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField galois_stabilizer_arithmetic.padic_norm_roots_of_unity

section
variable {K : field_structure_def} [NumberField K] {g k m n : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} {β : ℕ → ℕ}

omit [NumberField K] in
theorem integral_element_norm_two_three {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (x : 𝓞 K) : (∀ (w : rule_entry K) (E : padic_data w), ‖E.e (x : K)‖ = 1 → ramification_condition_ramification_uniformization A w) ↔
    (∀ (w : rule_entry K) (E : padic_data w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → ramification_condition_ramification_uniformization A w) ∧
      ∀ (w : rule_entry K) (E : padic_data w), ‖E.e ((3 * x : 𝓞 K) : K)‖ = 1 → ramification_condition_ramification_uniformization A w := by
  simp only [extension_norm_one_iff_not_in_ideal]
  refine ⟨fun h => ⟨fun w E o => h w E (mt (w.asIdeal.mul_mem_left 2) o),
    fun w E o => h w E (mt (w.asIdeal.mul_mem_left 3) o)⟩, fun h w E o => ?_⟩
  by_cases p : 2 * x ∈ w.asIdeal
  · exact h.2 w E fun q => o (by simpa only [show 3 * x - 2 * x = x by ring] using w.asIdeal.sub_mem q p)
  · exact h.1 w E p

theorem auxiliary_data_structure_matrix_quadratic_forms.good_hypotheses.bounded_degree_ring_existence (covers : is_quasi_polarizable_by β) (v : c.good_hypotheses K n) (h₂ : 2 ≤ n)
    (deg : Module.finrank ℚ K ≤ min (β n) n) (field_sum_sq_bound : (discr K).natAbs ≤ n) (hg : g ≤ β n) (B : proper_integral_group_object_galois_stabilizer_arithmetic K)
    (dim : dim B = g) (d : c.chamber_condition B) : has_splitting_condition B := by
  obtain ⟨A, good, a, a₀, ha⟩ := good_implies holds_matrix_quadratic_forms_3 g k m c K n h₂ v
  obtain ⟨b, b₀, hb⟩ := d
  obtain ⟨H, -, h⟩ := covers
  exact fun e _ F => ⟨_, h n K B e _ F (deg.trans (min_le_left _ _)) ((F.dim_eq.symm.trans dim).trans_le hg)
    ⟨deg.trans (min_le_right _ _), field_sum_sq_bound⟩ fun w E l =>
      (equivalence_preserves_zero_witness b a (fun y => (hb y).trans (ha y).symm) b₀ a₀).predicate_transfer_between_fields (good.2 w E l)⟩

end

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

theorem computable_ring_from_covering (field : computable_add_mul_on_algebraic_closure) {β : ℕ → ℕ} (covers : is_quasi_polarizable_by β) (complete : computable_bound_exists_matrix_quadratic_forms_3 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → computable_integral_element_list R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := primcodable_implies (fun f => computability_structure_from_field f) field
  obtain ⟨N, hN, level⟩ := bracketing_existence_bound field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R ((x.1, N x), g, H (N x)), number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_flatMap
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.add .snd (.const 1))) (h := fun (x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) g => R ((x.1, N x), g, H (N x)))
    (hR.comp (((number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst).pair (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, field_sum_sq_bound, sigma_tendsto_at_top⟩ := level α δ b
  replace deg := le_min (deg.trans (hb _ h₃)) (deg.trans h₃)
  obtain ⟨x, rfl⟩ : ∃ x : 𝓞 ℚ⟮α⟯, ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  have two : (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = 2 * ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) := rfl
  have three : (((3 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = 3 * ((x : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) := rfl
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    replace hg := Nat.lt_succ_iff.1 (List.mem_range.1 hg)
    obtain ⟨k, m, c, nine, valid, test, test', trivial_cone_ring_equiv_extension⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_dim_3, -⟩ := valid.existence_of_dim_g_field_with_property
    rw [← two] at test
    rw [← three] at test'
    exact ⟨A, ⟨dim.trans_le hg, (integral_element_norm_two_three x).2 ⟨(valid.ring_membership_equiv h_dim_3 x).1 test, (valid.three_x_torsion_criterion nine
      (valid.bounded_degree_ring_existence covers h₂ deg field_sum_sq_bound (hg.trans (hb _ h₃))) h_dim_3 x).1 test'⟩⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩
  · obtain ⟨p, q⟩ := (integral_element_norm_two_three x).1 good.2
    obtain ⟨k, m, c, nine, valid, small, h_dim_3⟩ := complete _ _ A h₂ deg field_sum_sq_bound ⟨good.1.trans (hb _ h₃),
      fun w E l => p w E (le_antisymm (norm_embedding_le_one (E.e.comp (algebraMap ℚ⟮α⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)) (2 * x)) (two ▸ sigma_tendsto_at_top _ E.e o l))⟩
    have test := (valid.ring_membership_equiv h_dim_3 x).2 p
    have test' := (valid.three_x_torsion_criterion nine (valid.bounded_degree_ring_existence covers h₂ deg field_sum_sq_bound (good.1.trans (hb _ h₃)))
      h_dim_3 x).2 q
    rw [two] at test
    rw [three] at test'
    obtain ⟨y, hy, trivial_cone_ring_equiv_extension⟩ := (search α _ _ _ _).2 k m c nine valid test test' small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩

theorem computable_matrix_existence.computable_ring_from_covering (field : computable_add_mul_on_algebraic_closure) {β : ℕ → ℕ} (h : computable_matrix_existence β)
    (hβ : Computable β) : ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → computable_integral_element_list R b :=
  have covers := frames_implies motive_character_torsion_finiteness_result (h.computable_implies_prop_a hβ)
  matrix_quadratic_forms_2.computable_ring_from_covering field covers (main_result_matrix_quadratic_forms_2 hβ motive_character_torsion_finiteness_result motive_isomorphism_from_integral_matrix_matrix_quadratic_forms_3 covers
    (computable_growth_implies_growth hβ (h.factorial_matrix_bound hβ)) holds_matrix_quadratic_forms_3 p_adic_invariance_discriminant_criterion_result span_membership_from_condition_matrix_quadratic_forms_2)

theorem computable_ring_existence (field : computable_add_mul_on_algebraic_closure) (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) (b : ℕ) :
    ∃ R, Computable R ∧ computable_integral_element_list R b :=
  have ⟨_, _, h, level⟩ := height_bound_family_with_divisibility_existence h
  ((constant_bound_from_divisibility h level b).computable_ring_from_covering field (.const b)).imp fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem computable_ideals_existence : computable_list_existence := ⟨primcodable_field_existence, fun field =>
  ⟨fun h => computable_ring_existence field (.inl h), fun h =>
    ((identity_satisfies_bound h).computable_ring_from_covering field .id).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩⟩

end matrix_quadratic_forms_2
