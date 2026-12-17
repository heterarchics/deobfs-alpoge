import Proofs.coefficient_relation_transfer
import Proofs.solution_set_bijection

namespace matrix_quadratic_forms_2.solution_search_encoding

open galois_stabilizer_spec ring_automorphism_lifting.K rational_grid_height_bounds

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic} {K : field_structure_def} [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n → short_element_data f}
  {ζ : short_element_data f}

open private primitive_root_characterization_matrix_quadratic_forms gauss_sum_scaling_identity from Proofs.gauss_sum_congruence
open private vanishing_from_composed_data from Proofs.solution_set_bijection

theorem factorization_extension_iff [DecidableEq algebraic_closure_Q_galois_stabilizer_arithmetic] {N M t : ℕ} (hL : def_factorial_power_bound g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) (ht : M ≤ t)
    {ξ : algebraic_closure_Q_galois_stabilizer_arithmetic} {w : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) t → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N → algebraic_closure_Q_galois_stabilizer_arithmetic} : (cm_field_embedding_condition ξ (M := M) w → ∃ y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → algebraic_closure_Q_galois_stabilizer_arithmetic,
      (∀ r, ∃ l b, y r = w l b) ∧ main_hypothesis ξ y ∧ ∀ l b, w l b = indicator_map ξ y (approximation_hypotheses_valuation_definitions.up l) ((M / N) • approximation_hypotheses_valuation_definitions.up b)) ∧
        ∀ y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → algebraic_closure_Q_galois_stabilizer_arithmetic, main_hypothesis ξ y → (∀ l b, w l b = indicator_map ξ y (approximation_hypotheses_valuation_definitions.up l) ((M / N) • approximation_hypotheses_valuation_definitions.up b)) →
          cm_field_embedding_condition ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, sym_implies, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : algebraic_closure_Q_galois_stabilizer_arithmetic := w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : evaluate_quadratic_form M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [theta_shift_identity_matrix_quadratic_forms_2 sym_implies, show scaled_y0 (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) N) = 0 by ext <;> simp [scaled_y0], approximation_hypotheses_valuation_definitions.one_zero_id, evaluate_quadratic_form, approximation_hypotheses_valuation_definitions.eq_scaled_up]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (cyclotomic_periodicity_equiv hL h₄ e.injective he).2 ⟨Ω, sym_implies, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, gauss_sum_scaling_identity hM hN sym_implies, hy, smul_setoid_compat, ring_hom_compat_hensel_lift_main_2, he]
  · obtain ⟨e, he⟩ := primitive_root_characterization_matrix_quadratic_forms.1 (h.primitive_root_order_bound_solution_search_encoding hM)
    obtain ⟨Ω, sym_implies, c, c₀, hc⟩ := (cyclotomic_periodicity_equiv hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, sym_implies, c₀, fun l b => by rw [gauss_sum_scaling_identity hM hN sym_implies, hc, smul_setoid_compat, hw, ring_hom_compat_hensel_lift_main_2, he]⟩

theorem main_existence_and_uniqueness (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encode_2 β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (exists_prime_set_bounding_discriminant : ∀ z ∈ K, p_adic_galois_invariance ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : algebraic_closure_Q_galois_stabilizer_arithmetic →+* PadicAlgCl p), ν < p → ‖ι (2 * encode_2 β δ)‖ = 1)
    (real : galois_descent_structure (root_set f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, is_algebraic_bounded_solution_search_encoding H z → ∃ x ∈ polynomial_eval_set f (rational_grid B), φ x = z) :
    (∀ x ∈ role_composition_with_sign_type g k κ q T δ H B ζ, ∃ c, x.absolute_value_bounds φ β c ∧ c.good_hypotheses K ν ∧ c.cover_structure K (2 * encode_2 β δ) ∧
      c.good_table_structure K (3 * encode_2 β δ) ∧ c.approximation_conditions_one_point_action_gl_transform (φ ζ) q R) ∧
      ∀ m (c : auxiliary_data_structure_matrix_quadratic_forms g k m), c.good_hypotheses K ν → c.cover_structure K (2 * encode_2 β δ) → c.good_table_structure K (3 * encode_2 β δ) →
        c.approximation_conditions_one_point_action_gl_transform (φ ζ) q R → c.choice_admissibility H →
          ∃ x ∈ role_composition_with_sign_type g k κ q T δ H B ζ, ∀ A : proper_integral_group_object_galois_stabilizer_arithmetic K, c.chamber_condition A → cone_lift_structure (x.2.2.mv_to_adjoin β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = encode_2 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encode_2, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have approx_of_leq_R {w} := factorization_extension_iff (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * scaled_tower_exponent_bound g k)
    (thue_bound_le_siegel_bound g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [role_composition_with_sign_type, approximation_condition_solution_search_encoding, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, congruence_iff_lattice_translation, zero_add]
  refine ⟨?_, fun m c valid two three submodule_family_from_aux small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ exists_prime_set_bounding_discriminant (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, vanishing_from_composed_data (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      approx_of_leq_R.2 _ ((injective_ring_hom_preserves_primitive_root real.injective).2 a.1.2) fun _ _ => ring_hom_compat_hensel_lift_main_2 ..⟩
  have : NeZero (16 * k * scaled_tower_exponent_bound g k) := ⟨by simp [scaled_tower_exponent_bound, tower_exponent_bound_matrix_quadratic_forms, k₀]⟩
  obtain ⟨y', hy, null, local_factor_poly⟩ := approx_of_leq_R.1 submodule_family_from_aux.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : is_algebraic_bounded_solution_search_encoding H z) : ∃ u ∈ box T ((H + 1) ^ (3 * n)), encode_2 β u = z := by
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
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) triple_from_pair.symm⟩
    obtain ⟨a', u⟩ : ∃ a' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) (16 * k), approximation_hypotheses_valuation_definitions.up a' = (2 * k) • approximation_hypotheses_valuation_definitions.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [approximation_hypotheses_valuation_definitions.up, funext_iff]⟩
    rw [← z₂ a a' u, local_factor_poly, u, smul_smul, scaled_lift_map_definition, ring_hom_compat_hensel_lift_main_2,
      show scaled_tower_exponent_bound g k / 8 = scaled_tower_exponent_bound g k / (16 * k) * (2 * k) by
      rw [scaled_tower_exponent_bound, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.triple_from_pair.length), ⟨le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨equiv_fin_to_finsupp, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (submodule_family_from_aux.exponent a ha), y, my,
      cover_conditions_imply_main real hκ ne (num δ ▸ int) ((injective_ring_hom_preserves_primitive_root real.injective).1 null) (equiv_centers.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, vanishing_from_composed_data (funext e₃).symm triple_from_pair⟩
  all_goals rwa [equiv_centers, num]

omit [NumberField K] in
theorem construction_of_ring_and_primitive_root (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * scaled_tower_exponent_bound g k ^ 2 ≤ H) (field : bounded_witness_existence_solution_search_encoding T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → short_element_data f) (ζ : short_element_data f) (φ : short_element_data f →+* algebraic_closure_Q_galois_stabilizer_arithmetic),
      galois_descent_structure (root_set f B) φ ∧ (∀ i, φ (κ i) = β i) ∧ (∀ z, is_algebraic_bounded_solution_search_encoding H z → ∃ x ∈ polynomial_eval_set f (rational_grid B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * scaled_tower_exponent_bound g k ^ 2) ∧
          optimal_solution_union (solution_finset T δ g k q d H B) = minimal_related_set (root_set f B) κ q d (role_composition_with_sign_type g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * scaled_tower_exponent_bound g k ^ 2 := by
    unfold scaled_tower_exponent_bound tower_exponent_bound_matrix_quadratic_forms
    positivity
  have mem := is_member_of_nonempty_finset (S := solution_finset T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, splitting_field_prop, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.ring_homomorphism_with_surjectivity table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot algebraic_closure_Q_galois_stabilizer_arithmetic (2 * scaled_tower_exponent_bound g k ^ 2)
    obtain ⟨ζ, h_zeta_ne_zero, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨splitting_field_prop, h_zeta_ne_zero⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.ring_homomorphism_with_surjectivity table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end matrix_quadratic_forms_2.solution_search_encoding
