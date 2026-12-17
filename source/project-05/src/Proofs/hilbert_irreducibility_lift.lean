import Proofs.coefficient_lift_encoding
import Proofs.solution_encoding_transfer

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions} {K : intermediate_field_Q_galois_scheme_definitions}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n →
    short_element_data f}
  {ζ : short_element_data f}

theorem factorization_lift_criterion [DecidableEq algebraic_closure_Q_galois_scheme_definitions] {N M t : ℕ} (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M)
    (hN : N ∣ M) (ht : M ≤ t)
    {ξ : algebraic_closure_Q_galois_scheme_definitions} {w : pair_of_fin_functions (Fin g) t → pair_of_fin_functions (Fin g) N → algebraic_closure_Q_galois_scheme_definitions} :
      (table_represents ξ (M := M) w → ∃ y : pair_of_fin_functions (Fin g) M → algebraic_closure_Q_galois_scheme_definitions,
      (∀ r, ∃ l b, y r = w l b) ∧ composite_hypothesis_on_root_and_rank ξ y ∧ ∀ l b,
        w l b = indicator_map ξ y (pair_nat_to_int_cast l) ((M / N) • pair_nat_to_int_cast b)) ∧
        ∀ y : pair_of_fin_functions (Fin g) M → algebraic_closure_Q_galois_scheme_definitions, composite_hypothesis_on_root_and_rank ξ y →
          (∀ l b, w l b = indicator_map ξ y (pair_nat_to_int_cast l) ((M / N) • pair_nat_to_int_cast b)) →
          table_represents ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, sym_implies, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : pair_of_fin_functions (Fin g) M) : algebraic_closure_Q_galois_scheme_definitions :=
      w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : eval_quadratic_form_on_lattice M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [equals_matrix_quadratic_forms sym_implies, show scale_lattice_point (0 : pair_of_fin_functions (Fin g) N) = 0 by
        ext <;> simp [scale_lattice_point], translation_by_zero_is_identity, eval_quadratic_form_on_lattice,
          canonical_rep_formula]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (relation_characterization_via_embedding hL h₄ e.injective he).2 ⟨Ω, sym_implies, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, gaussian_sum_scaling_identity hM hN sym_implies, hy, smul_setoid_compat, ring_hom_commutes_with_solution_search_encoding, he]
  · obtain ⟨e, he⟩ := primitive_root_2M2_characterization.1 (h.primitive_root_order_bound_solution_search_encoding hM)
    obtain ⟨Ω, sym_implies, c, c₀, hc⟩ := (relation_characterization_via_embedding hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, sym_implies, c₀, fun l b => by
      rw [gaussian_sum_scaling_identity hM hN sym_implies, hc, smul_setoid_compat, hw, ring_hom_commutes_with_solution_search_encoding, he]⟩

theorem hilbert_irreducibility_main_solution_search_encoding (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encode_2 β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (unramified_at_good_places : ∀ z ∈ K,
      fixed_by_ring_autos_mod_p ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p), ν < p → ‖ι (2 * encode_2 β δ)‖ = 1)
    (real : ring_aut_extension_structure (root_set_of_polynomial f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, bounded_height_solution_search_encoding H z → ∃ x ∈ polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B), φ x = z) :
    (∀ x ∈ bounded_solution_finset g k κ q T δ H B ζ, ∃ c, x.absolute_value_bounds φ β c ∧ c.good_hypotheses K ν ∧
      c.cover_condition K (2 * encode_2 β δ) ∧
      c.table_class_structure K (3 * encode_2 β δ) ∧ c.approximation_conditions_one_point_action_gl_transform (φ ζ) q R) ∧
      ∀ m (c : construction_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses K ν → c.cover_condition K (2 * encode_2 β δ) →
        c.table_class_structure K (3 * encode_2 β δ) →
        c.approximation_conditions_one_point_action_gl_transform (φ ζ) q R → c.choice_admissibility H →
          ∃ x ∈ bounded_solution_finset g k κ q T δ H B ζ, ∀ A : proper_integral_group_obj K, c.character_origin_condition A →
            compatibility_condition_algebraic_height_bounds_5 (x.2.2.mv_to_adjoin β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = encode_2 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encode_2, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 :=
    fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have mk_valuation_data_entropy_decomposition_determinant {w} := factorization_lift_criterion (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * scaled_tower_exponent_bound g k)
    (g_le_solution_search_encoding g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [bounded_solution_finset, evaluation_existence, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, congruence_iff_lattice_translation, zero_add]
  refine ⟨?_, fun m c valid two three setoid_ker_on_subset small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ unramified_at_good_places (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, solution_from_rational_parametrization (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      mk_valuation_data_entropy_decomposition_determinant.2 _ ((ring_hom_preserves_relation_solution_search_encoding real.injective).2 a.1.2) fun _ _ => ring_hom_commutes_with_solution_search_encoding ..⟩
  have : NeZero (16 * k * scaled_tower_exponent_bound g k) := ⟨by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, k₀]⟩
  obtain ⟨y', hy, null, local_factor_poly⟩ := mk_valuation_data_entropy_decomposition_determinant.1 setoid_ker_on_subset.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ =>
    Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : bounded_height_solution_search_encoding H z) :
    ∃ u ∈ pairing_pattern_structure.bounded_vector_finite_set T ((H + 1) ^ (3 * n)), encode_2 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, height_bound_membership table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o deg_lex_monomial_order e₃ using fun i => coord (valid.bounded_degree_polynomial_representation_height_integrality_etale_results.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.bounded_degree_polynomial_representation_height_integrality_etale_results.2 _ (c.triple_from_pair.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.triple_from_pair.get_mem i, μ, rfl⟩)))
  have triple_from_pair : c.triple_from_pair = List.ofFn fun i => encode_2 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have T_r_determine_point : transfer_structure_instance_solution_search_encoding φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i,
    F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (construction_data_structure_matrix_quadratic_forms.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a =>
      (ring_hom_commutes_with_solution_search_encoding ..).trans (local_factor_poly l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) triple_from_pair.symm⟩
    obtain ⟨a', u⟩ :
      ∃ a' : pair_of_fin_functions (Fin g) (16 * k), pair_nat_to_int_cast a' = (2 * k) • pair_nat_to_int_cast a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [pair_nat_to_int_cast, funext_iff]⟩
    rw [← z₂ a a' u, local_factor_poly, u, smul_smul, scaled_lattice_point_evaluation, ring_hom_commutes_with_solution_search_encoding,
      show scaled_tower_exponent_bound g k / 8 = scaled_tower_exponent_bound g k / (16 * k) * (2 * k) by
      rw [scaled_tower_exponent_bound, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.triple_from_pair.length), ⟨le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨deg_lex_monomial_order, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (setoid_ker_on_subset.exponent a ha), y, my,
      sufficiency real hκ ne (num δ ▸ int) ((ring_hom_preserves_relation_solution_search_encoding real.injective).1 null)
        (T_r_determine_point.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, solution_from_rational_parametrization (funext e₃).symm triple_from_pair⟩
  all_goals rwa [T_r_determine_point, num]

omit [NumberField K] in
theorem hilbert_irreducibility_construction (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * scaled_tower_exponent_bound g k ^ 2 ≤ H) (field : bounded_search_with_property T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → short_element_data f) (ζ : short_element_data f)
      (φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions),
      ring_aut_extension_structure (root_set_of_polynomial f B) φ ∧ (∀ i, φ (κ i) = β i) ∧
        (∀ z, bounded_height_solution_search_encoding H z → ∃ x ∈ polynomial_eval_set f (pairing_pattern_structure.bounded_rational_finite_set B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * scaled_tower_exponent_bound g k ^ 2) ∧
          fin_prefix_set (root_of_unity_finset T δ g k q d H B) = minimal_related_set (root_set_of_polynomial f B) κ q d
            (bounded_solution_finset g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * scaled_tower_exponent_bound g k ^ 2 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have mem := minimal_set_member (S := root_of_unity_finset T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, splitting_field_prop, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.main_embedding_construction table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot algebraic_closure_Q_galois_scheme_definitions (2 * scaled_tower_exponent_bound g k ^ 2)
    obtain ⟨ζ, h_zeta_ne_zero, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf,
      Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨splitting_field_prop, h_zeta_ne_zero⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.main_embedding_construction table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end matrix_quadratic_forms.solution_search_encoding
