import Proofs.cover_solution_encoding
import Proofs.splitting_filtration_bounds
import Proofs.linear_recurrence_roots
import Proofs.gauss_sum_congruence

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec ring_automorphism_lifting.K

variable {n : ℕ} {K : field_structure_def} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encode_2 β δ))

omit [NumberField K] in
private theorem vanishing_from_coefficient_data {g k m : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} (h : c.chamber_condition A) {x : constraint_data_type}
    (origin : x.1 = List.ofFn c.origin) (bounded_degree_polynomial_representation_height_integrality_etal : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K)
    (triple_from_pair : ∀ y : Fin m → algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ Q ∈ c.triple_from_pair, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) : cone_lift_structure x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨bounded_degree_polynomial_representation_height_integrality_etal.1, bounded_degree_polynomial_representation_height_integrality_etal.2, ch, p, fun y => (q y).trans (and_congr_right' (triple_from_pair y))⟩

omit [NumberField K] in
private theorem vanishing_from_composed_data {g k m j : ℕ} {c : auxiliary_data_structure_matrix_quadratic_forms g k m} {o : Fin m → Fin n → ℚ} {F : Fin j → _ → Fin n → ℚ}
    (origin : c.origin = encode_2 β ∘ o) (triple_from_pair : c.triple_from_pair = List.ofFn fun i => encode_2 β ∘ F i) (A : proper_integral_group_object_galois_stabilizer_arithmetic K)
    (h : c.chamber_condition A) : cone_lift_structure ((encode_solution_to_list_pair o F).mv_to_adjoin β) A := by
  refine vanishing_from_coefficient_data h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [triple_from_pair, solution_encoding_type.mv_to_adjoin, encode_solution_to_list_pair, List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by simp)

include table δ₀ int

theorem main_bijection_for_solutions {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (exists_prime_set_bounding_discriminant : ∀ z ∈ K, p_adic_galois_invariance ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), ν < p → ‖ι (2 * encode_2 β δ)‖ = 1) (b : ℕ) {H B : ℕ}
    (field : bounded_witness_existence_solution_search_encoding T H B fun _ => True) :
    (∀ x ∈ candidate_solution_finset_solution_search_encoding_3 T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms g k m, c.good_hypotheses K ν ∧
      c.cover_structure K (2 * encode_2 β δ) ∧ c.good_table_structure K (3 * encode_2 β δ) ∧
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.mv_to_adjoin β) A) ∧
      ∀ g ≤ b, ∀ m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses K ν → c.cover_structure K (2 * encode_2 β δ) →
        c.good_table_structure K (3 * encode_2 β δ) → c.choice_admissibility H → 2 * scaled_tower_exponent_bound g k ^ 2 ≤ H →
          ∃ x ∈ candidate_solution_finset_solution_search_encoding_3 T δ b k H B, ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.mv_to_adjoin β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic} {κ : Fin n → short_element_data f} (h : ∀ i, φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = encode_2 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encode_2, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic} {κ : Fin n → short_element_data f} (h : ∀ i, φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [candidate_solution_finset_solution_search_encoding_3, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.ring_homomorphism_with_surjectivity table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ exists_prime_set_bounding_discriminant (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, vanishing_from_composed_data (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, splitting_field_prop, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.ring_homomorphism_with_surjectivity table
  have M₀ : scaled_tower_exponent_bound g k ≠ 0 := by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, k₀]
  have : NeZero (16 * k * scaled_tower_exponent_bound g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, local_factor_poly⟩ := existence_of_root_of_unified_vanishing
    (thue_bound_le_siegel_bound g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)) valid.gauss_sum_injective_transfer
  have pos : 0 < 2 * scaled_tower_exponent_bound g k ^ 2 := by positivity
  obtain ⟨ζ, h_zeta_ne_zero, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : is_algebraic_bounded_solution_search_encoding H z) : ∃ u ∈ rational_grid_height_bounds.box T ((H + 1) ^ (3 * n)), encode_2 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, coefficients_in_box table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o equiv_fin_to_finsupp e₃ using fun i => coord (valid.bounded_degree_polynomial_representation_height_integrality_etal.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.bounded_degree_polynomial_representation_height_integrality_etal.2 _ (c.triple_from_pair.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.triple_from_pair.get_mem i, μ, rfl⟩)))
  have triple_from_pair : c.triple_from_pair = List.ofFn fun i => encode_2 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have equiv_centers : computable_structure_def φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i, F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (auxiliary_data_structure_matrix_quadratic_forms.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (ring_hom_compat_hensel_lift_main_2 ..).trans (local_factor_poly l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) triple_from_pair.symm⟩
    obtain ⟨a', q⟩ : ∃ a' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k), approximation_hypotheses_valuation_definitions.up a' = (2 * k) • approximation_hypotheses_valuation_definitions.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [approximation_hypotheses_valuation_definitions.up, funext_iff]⟩
    rw [← z₂ a a' q, local_factor_poly, q, smul_smul, scaled_lift_map_definition, ring_hom_compat_hensel_lift_main_2,
      show scaled_tower_exponent_bound g k / 8 = scaled_tower_exponent_bound g k / (16 * k) * (2 * k) by
      rw [scaled_tower_exponent_bound, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.triple_from_pair.length), ⟨hg, le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, (o, F),
    ⟨⟨equiv_fin_to_finsupp, mF⟩, s, hs, f, hf, κ, splitting_field_prop, split, ζ, h_zeta_ne_zero, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    cover_conditions_imply_main real hκ (ne hκ) (num hκ δ ▸ int) ((injective_ring_hom_preserves_primitive_root real.injective).1 null) (equiv_centers.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, vanishing_from_composed_data (funext e₃).symm triple_from_pair⟩
  all_goals rwa [equiv_centers, num hκ]

theorem output_set_bijection {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (exists_prime_set_bounding_discriminant : ∀ z ∈ K, p_adic_galois_invariance ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), ν < p → ‖ι (2 * encode_2 β δ)‖ = 1) (b H : ℕ) :
    ∃ out ∈ bounded_search T δ b k H, (∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : auxiliary_data_structure_matrix_quadratic_forms g k m, c.good_hypotheses K ν ∧
      c.cover_structure K (2 * encode_2 β δ) ∧ c.good_table_structure K (3 * encode_2 β δ) ∧
        ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.mv_to_adjoin β) A) ∧
      ∀ g ≤ b, ∀ m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses K ν → c.cover_structure K (2 * encode_2 β δ) →
        c.good_table_structure K (3 * encode_2 β δ) → c.choice_admissibility H → 2 * scaled_tower_exponent_bound g k ^ 2 ≤ H →
          ∃ x ∈ out, ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.mv_to_adjoin β) A := by
  have ex : ∃ B, bounded_witness_existence_solution_search_encoding T H B fun _ => True := (galois_invariant_construction table H).imp fun B ⟨s, a, f, b, κ, c, d⟩ =>
    ⟨s, a, f, b, κ, c, d, trivial⟩
  exact ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec ex,
    fun h => by simpa using Nat.find_min ex h⟩),
    main_bijection_for_solutions table δ₀ int k₀ nine exists_prime_set_bounding_discriminant unit b (Nat.find_spec ex)⟩

end matrix_quadratic_forms_2.solution_search_encoding
