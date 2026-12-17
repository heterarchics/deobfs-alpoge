import Proofs.monic_poly_embedding
import Proofs.alg_hom_height_bound
import Proofs.partial_solution_search
import Proofs.solution_search_encoding

open multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

variable {n : ℕ} {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n →
    ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encode_2 β δ))

omit [NumberField K] in
private theorem solution_transfer_via_encoding {g k m : ℕ} {c : construction_data_structure_matrix_quadratic_forms g k m} {A : proper_integral_group_obj K}
    (h : c.character_origin_condition A) {x : system_data_type}
    (origin : x.1 = List.ofFn c.origin) (bounded_degree_polynomial_representation_height_integrality_etale_results : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q,
      t.1 ∈ K)
    (triple_from_pair : ∀ y : Fin m → algebraic_closure_Q_galois_scheme_definitions, (∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) :
        compatibility_condition_algebraic_height_bounds_5 x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨bounded_degree_polynomial_representation_height_integrality_etale_results.1, bounded_degree_polynomial_representation_height_integrality_etale_results.2, ch, p, fun y => (q y).trans (and_congr_right' (triple_from_pair y))⟩

omit [NumberField K] in
theorem solution_from_rational_parametrization {g k m j : ℕ} {c : construction_data_structure_matrix_quadratic_forms g k m} {o : Fin m → Fin n → ℚ} {F : Fin j →
    _ → Fin n → ℚ}
    (origin : c.origin = encode_2 β ∘ o) (triple_from_pair : c.triple_from_pair = List.ofFn fun i =>
      encode_2 β ∘ F i) (A : proper_integral_group_obj K)
    (h : c.character_origin_condition A) : compatibility_condition_algebraic_height_bounds_5 ((encode_rational_data_as_list_tuple o F).mv_to_adjoin β) A := by
  refine solution_transfer_via_encoding h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [triple_from_pair, solution_encoding_type.mv_to_adjoin, encode_rational_data_as_list_tuple, List.map_ofFn, List.forall_mem_ofFn_iff,
    Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp)

include table δ₀ int

theorem bidirectional_solution_characterization {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (unramified_at_good_places : ∀ z ∈ K,
    fixed_by_ring_autos_mod_p ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_scheme_definitions →+* PadicAlgCl p), ν < p → ‖ι (2 * encode_2 β δ)‖ = 1)
      (b : ℕ) {H B : ℕ}
    (field : bounded_search_with_property T H B fun _ => True) :
    (∀ x ∈ finite_search_yields_rational_solution T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : construction_data_structure_matrix_quadratic_forms g k m, c.good_hypotheses K ν ∧
      c.cover_condition K (2 * encode_2 β δ) ∧ c.table_class_structure K (3 * encode_2 β δ) ∧
        ∀ A : proper_integral_group_obj K, c.character_origin_condition A → compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A) ∧
      ∀ g ≤ b, ∀ m (c : construction_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses K ν → c.cover_condition K (2 * encode_2 β δ) →
        c.table_class_structure K (3 * encode_2 β δ) → c.choice_admissibility H → 2 * scaled_tower_exponent_bound g k ^ 2 ≤ H →
          ∃ x ∈ finite_search_yields_rational_solution T δ b k H B, ∀ A : proper_integral_group_obj K, c.character_origin_condition A →
            compatibility_condition_algebraic_height_bounds_5 (x.mv_to_adjoin β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions} {κ : Fin n → short_element_data f} (h : ∀ i,
    φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = encode_2 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encode_2, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : short_element_data f →+* algebraic_closure_Q_galois_scheme_definitions} {κ : Fin n → short_element_data f} (h : ∀ i,
    φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 :=
        fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [finite_search_yields_rational_solution, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.main_embedding_construction table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ unramified_at_good_places (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, solution_from_rational_parametrization (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, splitting_field_prop, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.main_embedding_construction table
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, k₀]
  have : NeZero (16 * k * scaled_tower_exponent_bound g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, local_factor_poly⟩ := gaussian_sum_decomposition_existence
    (g_le_solution_search_encoding g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by
      positivity)) valid.ring_hom_preserves_gaussian_sum
  have pos : 0 < 2 * scaled_tower_exponent_bound g k ^ 2 := by positivity
  obtain ⟨ζ, h_zeta_ne_zero, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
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
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) triple_from_pair.symm⟩
    obtain ⟨a', q⟩ :
      ∃ a' : pair_of_fin_functions (Fin g) (16 * k), pair_nat_to_int_cast a' = (2 * k) • pair_nat_to_int_cast a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [pair_nat_to_int_cast, funext_iff]⟩
    rw [← z₂ a a' q, local_factor_poly, q, smul_smul, scaled_lattice_point_evaluation, ring_hom_commutes_with_solution_search_encoding,
      show scaled_tower_exponent_bound g k / 8 = scaled_tower_exponent_bound g k / (16 * k) * (2 * k) by
      rw [scaled_tower_exponent_bound, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.triple_from_pair.length), ⟨hg, le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, (o, F),
    ⟨⟨deg_lex_monomial_order, mF⟩, s, hs, f, hf, κ, splitting_field_prop, split, ζ, h_zeta_ne_zero, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    sufficiency real hκ (ne hκ) (num hκ δ ▸ int) ((ring_hom_preserves_relation_solution_search_encoding real.injective).1 null)
      (T_r_determine_point.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, solution_from_rational_parametrization (funext e₃).symm triple_from_pair⟩
  all_goals rwa [T_r_determine_point, num hκ]

end matrix_quadratic_forms.solution_search_encoding
