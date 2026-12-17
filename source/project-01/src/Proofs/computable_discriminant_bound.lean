import Proofs.derivative_bound_transfer
import Proofs.computable_lattice_predicates
import Proofs.computable_classification_abelian

namespace matrix_quadratic_forms_2

open galois_stabilizer_spec NumberField IntermediateField galois_stabilizer_arithmetic.padic_norm_roots_of_unity

section
variable {K : field_structure_def} [NumberField K] {g k m n : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} {A : proper_integral_group_object_galois_stabilizer_arithmetic K}

omit [NumberField K] in
theorem extension_norm_one_iff_not_in_ideal {w : rule_entry K} (E : padic_data w) (x : 𝓞 K) : ‖E.e (x : K)‖ = 1 ↔ x ∉ w.asIdeal := by
  rw [E.above, not_lt]
  exact ⟨fun h => h.ge, le_antisymm (norm_embedding_le_one (E.e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) x)⟩

theorem auxiliary_data_structure_matrix_quadratic_forms.good_hypotheses.ring_membership_equiv (v : c.good_hypotheses K n) (d : c.chamber_condition A) (x : 𝓞 K) :
    c.cover_structure K ((2 * x : 𝓞 K) : K) ↔ ∀ (w : rule_entry K) (E : padic_data w), ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1 → ramification_condition_ramification_uniformization A w := by
  have odd {w : rule_entry K} (E : padic_data w) (h : ‖E.e ((2 * x : 𝓞 K) : K)‖ = 1) : ¬ derivation_structure_standard_etale_charts w 2 := fun o =>
    (extension_norm_one_iff_not_in_ideal E _).1 h (w.asIdeal.mul_mem_right x (by simpa [derivation_structure_standard_etale_charts] using o))
  refine ⟨fun h w E u => (v.property_transfer_via_forget d w (odd E u)).2 fun E' => ?_, fun h => ?_⟩
  · replace u := (extension_norm_one_iff_not_in_ideal E' _).2 ((extension_norm_one_iff_not_in_ideal E _).1 u)
    refine ⟨fun a b => ?_, fun s f l a ha t e i j => h.fixed l a ha t e i j E'.p E'.e s u f⟩
    obtain ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩ := h.distance_is_little_o a b E'.p E'.e u
    exact ⟨b', t, e, o⟩
  have key (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p) (u : ‖ι ((2 * x : 𝓞 K) : K)‖ = 1) :=
    let E : padic_data (height_one_ideal (ι.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) := ⟨p, ι, fun _ => Iff.rfl⟩
    (v.property_transfer_via_forget d _ (odd E u)).1 (h _ E u) E
  refine ⟨fun a b p _ ι u => ?_, fun l a ha t e i j p _ ι s u f => (key p ι u).2 s f l a ha t e i j⟩
  obtain ⟨b', t, e, o⟩ := (key p ι u).1 a b
  exact ⟨_, ⟨b', ⟨t, e⟩, rfl⟩, o⟩

end

variable [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic]

theorem bracketing_existence_bound (field : computable_add_mul_on_algebraic_closure) : ∃ N : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ → ℕ, Computable N ∧
    ∀ (α δ : algebraic_closure_Q_galois_stabilizer_arithmetic) (b : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ N ((α, δ), b) ∧ b ≤ N ((α, δ), b) ∧
      (discr ℚ⟮α⟯).natAbs ≤ N ((α, δ), b) ∧ ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), δ ≠ 0 →
        N ((α, δ), b) < p → 1 ≤ ‖ι (2 * δ)‖ := by
  have : number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_ring := ⟨field.1, field.2⟩
  obtain ⟨S, hS, s⟩ := number_field_discriminant_height_bounds.galois_stable_sets_ring_automorphisms.computable_sublist_and_membership
  obtain ⟨Φ, hΦ, d⟩ := number_field_discriminant_height_bounds.discriminant_bound_from_generator_number_field_discriminant_height_bounds
  have h : Computable fun x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ => (S [x.1.1, 2 * x.1.2]).2 :=
    number_field_discriminant_height_bounds.prime_ideal_containment_set.snd (hS.comp (Computable.list_cons.comp (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst) (Computable.list_cons.comp (field.2.comp (.const 2) (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd .fst)) (.const []))))
  refine ⟨_, number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (number_field_discriminant_height_bounds.prime_ideal_containment_set.add (.const 2) .snd) h) (hΦ.1.comp h), fun α δ b _ =>
    ⟨by dsimp only; omega, by dsimp only; omega, le_add_left (d _ _ (AdjoinSimple.gen ℚ α) ?_ ?_).2,
      fun p _ ι o l => padic_norm_lower_bound_matrix_quadratic_forms ι (((s _).2 _).1 ((s [α, 2 * δ]).1 _ (by simp)))
        (mul_ne_zero two_ne_zero o) (by dsimp only at l; omega)⟩⟩
  · exact lift_injective _ (by rw [lift_top, lift_adjoin_simple]; rfl)
  · exact (number_field_discriminant_height_bounds.height_map_iff (algebraMap ℚ⟮α⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)).1 (((s _).2 _).1 ((s [α, 2 * δ]).1 α (by simp)))

theorem computable_bound_from_complete_sequence (field : computable_add_mul_on_algebraic_closure) {β : ℕ → ℕ} (complete : computable_bound_existence_matrix_quadratic_forms_3 β) :
    ∃ R, Computable R ∧ ∀ b, (∀ n, b ≤ n → b ≤ β n) → computable_enumeration_property R b := by
  obtain ⟨H, hH, complete⟩ := complete
  obtain ⟨R, hR, search⟩ := primcodable_implication_conclusion (fun f => computability_structure_from_field f) field
  obtain ⟨N, hN, level⟩ := bracketing_existence_bound field
  refine ⟨fun x => (List.range (x.2 + 1)).flatMap fun g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)), number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_flatMap
    (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_list_range_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.add .snd (.const 1)))
    (h := fun (x : (algebraic_closure_Q_galois_stabilizer_arithmetic × algebraic_closure_Q_galois_stabilizer_arithmetic) × ℕ) g => R (((x.1.1, 2 * x.1.2), N x), g, H (N x)))
    (hR.comp ((((number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst)).pair (field.2.comp (.const 2) (number_field_discriminant_height_bounds.prime_ideal_containment_set.snd (number_field_discriminant_height_bounds.prime_ideal_containment_set.computable_fst_computable_function_closure_5 .fst)))).pair
      (hN.comp .fst)).pair (Computable.snd.pair (hH.comp (hN.comp .fst))))),
    fun b hb α δ _ deg m o i => ?_⟩
  obtain ⟨h₂, h₃, field_sum_sq_bound, sigma_tendsto_at_top⟩ := level α δ b
  obtain ⟨x, hx⟩ : ∃ x : 𝓞 ℚ⟮α⟯, (((2 * x : 𝓞 ℚ⟮α⟯) : ℚ⟮α⟯) : algebraic_closure_Q_galois_stabilizer_arithmetic) = 2 * δ :=
    ⟨⟨⟨δ, m⟩, (isIntegral_algHom_iff (ℚ⟮α⟯.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 i⟩, rfl⟩
  refine ⟨fun y hy => ?_, fun A good => ?_⟩
  · obtain ⟨g, hg, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨k, m, c, valid, test, trivial_cone_ring_equiv_extension⟩ := (search α _ _ g _).1 y hy
    obtain ⟨A, dim, h_dim_3, -⟩ := valid.existence_of_dim_g_field_with_property
    exact ⟨A, ⟨dim.trans_le (Nat.lt_succ_iff.1 (List.mem_range.1 hg)),
      hx ▸ (valid.ring_membership_equiv h_dim_3 x).1 (hx ▸ test)⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩
  · obtain ⟨k, m, c, valid, small, h_dim_3⟩ := complete _ _ A h₂ (le_min (deg.trans (hb _ h₃)) (deg.trans h₃)) field_sum_sq_bound
      ⟨good.1.trans (hb _ h₃), fun w E l => good.2 w E (le_antisymm
        (hx ▸ norm_embedding_le_one (E.e.comp (algebraMap ℚ⟮α⟯ algebraic_closure_Q_galois_stabilizer_arithmetic)) (2 * x)) (sigma_tendsto_at_top _ E.e o l))⟩
    obtain ⟨y, hy, trivial_cone_ring_equiv_extension⟩ := (search α (2 * δ) _ _ _).2 k m c valid
      (hx ▸ (valid.ring_membership_equiv h_dim_3 x).2 (hx ▸ good.2)) small
    exact ⟨y, List.mem_flatMap.2 ⟨_, List.mem_range.2 (Nat.lt_succ_iff.2 good.1), hy⟩, trivial_cone_ring_equiv_extension A h_dim_3⟩

theorem computable_bound_under_hypothesis (field : computable_add_mul_on_algebraic_closure) (h : elimination_height_bounds.height_bound_system ∨ bounded_height_framework_2.gaussian_theta_transformations.height_bound_conjecture_gaussian_theta_transformations_3) (b : ℕ) :
    ∃ R, Computable R ∧ computable_enumeration_property R b :=
  have ⟨_, _, h, level⟩ := height_bound_family_with_divisibility_existence h
  (computable_bound_from_complete_sequence field ((constant_bound_from_divisibility h level b).computable_function_property_transfer (.const b))).imp
    fun _ k => ⟨k.1, k.2 b fun _ _ => le_rfl⟩

omit [Primcodable algebraic_closure_Q_galois_stabilizer_arithmetic] in
theorem main_conjecture_holds_matrix_quadratic_forms : main_conjecture := fun field => ⟨fun h => computable_bound_under_hypothesis field (.inl h), fun h =>
  (computable_bound_from_complete_sequence field ((identity_satisfies_bound h).computable_function_property_transfer .id)).imp fun _ k => ⟨k.1, fun b => k.2 b fun _ l => l⟩⟩

end matrix_quadratic_forms_2
