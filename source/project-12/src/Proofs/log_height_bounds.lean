import Proofs.field_height_growth_bounds

noncomputable section
namespace bounded_height_framework.four_distinct_indices
open NumberField IsDedekindDomain Height Module WithZero IntermediateField bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field valuation_derivation_core
open bounded_height_framework.valuation_dichotomy_main.Field.field_lemma_trivial

section
variable {M : Type} [Field M] [NumberField M] {x y : M}

theorem log_height_one_addition_bound (x y : M) : logHeight₁ (x + y) ≤ logHeight₁ x + logHeight₁ y + finrank ℚ M := by
  have := logHeight₁_add_le x y
  rw [totalWeight_eq_finrank] at this
  nlinarith [Real.log_two_lt_d9, (Nat.cast_nonneg (finrank ℚ M) : (0 : ℝ) ≤ _)]

theorem log_height_one_nat_bound (n : ℕ) : logHeight₁ (n : M) ≤ n * finrank ℚ M := by
  induction n with
  | zero => simp
  | succ n ih => have := log_height_one_addition_bound (n : M) 1; rw [logHeight₁_one] at this; push_cast; linarith

theorem log_height_one_of_nat_bound (n : ℕ) [n.AtLeastTwo] : logHeight₁ (ofNat(n) : M) ≤ ofNat(n) * finrank ℚ M := log_height_one_nat_bound n

theorem log_height_one_quadratic_root_bound {a b : M} (e : x ^ 2 = a * x + -b) : logHeight₁ x ≤ logHeight₁ a + logHeight₁ b + finrank ℚ M := by
  have := log_height_one_addition_bound (a * x) (-b)
  rw [← e, logHeight₁_pow, logHeight₁_neg] at this
  push_cast at this
  linarith [logHeight₁_mul_le a x]

theorem log_height_tuple_bound (t : Fin 4 → M) : logHeight t ≤ ∑ j, logHeight₁ (t j) := by
  have k : ∀ j, logHeight (![t j, 1] ∘ fun i => if i = j then 0 else 1) ≤ logHeight₁ (t j) := fun j =>
    (logHeight_comp_le _ _).trans_eq (logHeight₁_eq_logHeight _).symm
  refine (congrArg logHeight (funext fun i => ?_)).trans_le (((logHeight_mul_le _ _).trans (add_le_add
    ((logHeight_mul_le _ _).trans (add_le_add ((logHeight_mul_le _ _).trans (add_le_add (k 0) (k 1))) (k 2)))
    (k 3))).trans_eq (Fin.sum_univ_four fun j => logHeight₁ (t j)).symm)
  fin_cases i <;> simp

theorem log_height_one_symmetric_function_bound (x y : M) (j : Fin 4) :
    logHeight₁ (field_polynomial_tuple x y j) ≤ 4 * (logHeight₁ x + logHeight₁ y) + 4 * finrank ℚ M := by
  have a0 := log_height_one_of_nat_bound (M := M) 2
  have a1 := log_height_one_addition_bound x 1
  have a2 := logHeight₁_mul_le (2 * x ^ 4) (y ^ 2)
  have a3 := logHeight₁_mul_le 2 (x ^ 4)
  have a_le_t_minus_invR_times_J_with_Q := logHeight₁_mul_le 2 (y ^ 2)
  have ackermann_bound_by_A := logHeight₁_mul_le (y ^ 4) ((x + 1) ^ 4)
  have := zero_le_logHeight₁ x
  have := zero_le_logHeight₁ y
  have := zero_le_logHeight₁ (2 : M)
  simp only [logHeight₁_pow, logHeight₁_one, Nat.cast_ofNat] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q ackermann_bound_by_A
  fin_cases j <;> simp [field_polynomial_tuple, logHeight₁_pow, logHeight₁_neg] <;> linarith

theorem height_bound_for_relation (hx : x ≠ 0) (hy : y ≠ 0) (g : atom_for_index_i x y) : logHeight₁ y ≤ 3 * logHeight₁ x + 8 * finrank ℚ M ∧
    logHeight₁ x + logHeight₁ y ≤ 2 * logHeight₁ (2 * x / (x + 1) ^ 2) + 10 * finrank ℚ M := by
  unfold atom_for_index_i at g
  have x1 : x + 1 ≠ 0 := fun z => by simp [z, hx, hy] at g
  have a0 := log_height_one_of_nat_bound (M := M) 2
  have a1 := log_height_one_quadratic_root_bound (x := y) (a := 2 * x / (x + 1) ^ 2 + -2) (b := 1) (by field_simp; linear_combination g)
  have a2 := log_height_one_quadratic_root_bound (x := x) (a := 2 * (2 * x / (x + 1) ^ 2)⁻¹ + -2) (b := 1) (by field_simp; ring)
  have a3 := log_height_one_addition_bound (2 * x / (x + 1) ^ 2) (-2)
  have a_le_t_minus_invR_times_J_with_Q := log_height_one_addition_bound (2 * (2 * x / (x + 1) ^ 2)⁻¹) (-2)
  have ackermann_bound_by_A := logHeight₁_mul_le 2 (2 * x / (x + 1) ^ 2)⁻¹
  have iterate_ack_four_le_ack_six := logHeight₁_mul_le (2 * x) ((x + 1) ^ 2)⁻¹
  have a7 := log_height_one_addition_bound x 1
  simp only [logHeight₁_pow, logHeight₁_one, logHeight₁_neg, logHeight₁_inv, Nat.cast_ofNat] at a1 a2 a3 a_le_t_minus_invR_times_J_with_Q iterate_ack_four_le_ack_six a7
  rw [logHeight₁_inv] at ackermann_bound_by_A
  rw [← div_eq_mul_inv] at iterate_ack_four_le_ack_six
  constructor <;> linarith [logHeight₁_mul_le 2 x]

theorem height_bound_special_case (hx : x ≠ 0) (hy : y ≠ 0) (g : atom_for_index_i x y) (h : Lw (2 * x / (x + 1) ^ 2) = 0 ∨ x ^ 8 = 1 ∨ y ^ 8 = 1) :
    logHeight₁ x + logHeight₁ y ≤ 36 * finrank ℚ M := by
  have u : ∀ z : M, z ^ 8 = 1 → logHeight₁ z = 0 := fun z e => by simpa [logHeight₁_pow] using congrArg logHeight₁ e
  have a0 := log_height_one_of_nat_bound (M := M) 2
  have := zero_le_logHeight₁ (2 : M)
  obtain ⟨a1, a2⟩ := height_bound_for_relation hx hy g
  rcases h with h | h | h
  · generalize 2 * x / (x + 1) ^ 2 = w at h a2
    simp only [Lw, mul_eq_zero] at h
    rcases h with (h | h) | h
    · have := log_height_one_quadratic_root_bound (x := w) (a := 0) (b := 2) (by linear_combination h)
      rw [logHeight₁_zero] at this; linarith
    · linarith [log_height_one_quadratic_root_bound (x := w) (a := 4) (b := 8) (by linear_combination h), log_height_one_of_nat_bound (M := M) 4, log_height_one_of_nat_bound (M := M) 8]
    · have := log_height_one_quadratic_root_bound (x := w) (a := 1) (b := 2⁻¹) (by linear_combination h / 2)
      rw [logHeight₁_one, logHeight₁_inv] at this; linarith
  · linarith [u x h]
  · linarith [u y h, (height_bound_for_relation hy hx (predicate_symmetry x y g)).1]
end

variable {F : Type} [Field F] [NumberField F] {S : Set (HeightOneSpectrum (𝓞 F))} (hS : S.Finite)
include hS

theorem valuation_count_bound {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hG : atom_for_index_i x y) (hg : 2 * x ^ 2 + 3 * x + 2 ≠ 0)
    (z_sub_x_ne_zero : valuation_separation_condition_field_parametrization_and_valuation S (field_polynomial_tuple x y)) : (fiber_card fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
      v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) ≤ 7 / 4 * logHeight₁ x + fiber_card (· ∈ S) + 18 * finrank ℚ F := by
  have hI : logHeight₁ (2 * x ^ 2 + 3 * x + 2) ≤ 2 * logHeight₁ x + 32 * finrank ℚ F := by
    have a1 := logHeight₁_mul_le ((4 * x + 3) ^ 2 + 7) 8⁻¹
    have a2 := log_height_one_addition_bound ((4 * x + 3) ^ 2) 7
    rw [logHeight₁_inv, show ((4 * x + 3) ^ 2 + 7) * 8⁻¹ = 2 * x ^ 2 + 3 * x + 2 by ring] at a1
    rw [logHeight₁_pow, Nat.cast_ofNat] at a2
    linarith [log_height_one_addition_bound (4 * x) 3, logHeight₁_mul_le 4 x, log_height_one_of_nat_bound (M := F) 3, log_height_one_of_nat_bound (M := F) 4, log_height_one_of_nat_bound (M := F) 7,
      log_height_one_of_nat_bound (M := F) 8]
  have f2 := nonunit_valuations_finite_field_parametrization_and_valuation (2 : F) two_ne_zero
  have c1 := height_one_spectrum_measure_union_bound (· ∈ S) _ hS f2
  have c2 := (height_bound_from_valuation_field_parametrization_and_valuation (2 : F) 1 (fun v => v.valuation F 2 ≠ 1) two_ne_zero fun v h => by
    obtain ⟨k, hk⟩ := valuation_is_integer_power v (two_ne_zero (α := F))
    have : v.valuation F 2 < 1 := lt_of_le_of_ne (v.valuation_le_one (K := F) 2) h
    rw [hk, ← exp_zero, exp_lt_exp] at this
    rw [hk, exp_le_exp]; omega).trans (log_height_one_of_nat_bound 2)
  have h_good_sequence : {v | v ∈ S ∨ v.valuation F 2 ≠ 1}.Finite := hS.union f2
  rw [Nat.cast_one, one_mul] at c2
  obtain ⟨A, hA, c1⟩ : ∃ A : HeightOneSpectrum (𝓞 F) → Prop, (∀ v, A v ↔ (v ∈ S ∨ v.valuation F 2 ≠ 1)) ∧
      fiber_card A ≤ _ := ⟨_, fun v => Iff.rfl, c1⟩
  replace h_good_sequence : {v | A v}.Finite := h_good_sequence.subset fun v boolean_component_weight => (hA v).1 boolean_component_weight
  have hoff : ∀ v, ¬ A v → v ∉ S ∧ v.valuation F 2 = 1 := fun v boolean_component_weight => by
    rw [hA, not_or, not_not] at boolean_component_weight; exact boolean_component_weight
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Z v ↔ (¬ A v ∧ v.valuation F x < 1) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨Pl, hPl⟩ : ∃ Pl : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, Pl v ↔ (¬ A v ∧ 1 < v.valuation F x) := ⟨_, fun v => Iff.rfl⟩
  obtain ⟨good_rank_condition, h_last_component⟩ : ∃ good_rank_condition : HeightOneSpectrum (𝓞 F) → Prop,
      ∀ v, good_rank_condition v ↔ (¬ A v ∧ v.valuation F (2 * x ^ 2 + 3 * x + 2) < 1) := ⟨_, fun v => Iff.rfl⟩
  have h_combined_conditions : ∀ v, Z v → v.valuation F x ≤ WithZero.exp (-((4 : ℕ) : ℤ)) := by
    intro v boolean_component_weight
    obtain ⟨h_exists_poly, hlt⟩ := (morphism_evaluation_at_points v).1 boolean_component_weight
    obtain ⟨h_mem_set, h2⟩ := hoff v h_exists_poly
    obtain ⟨m, hm, hxm, h_result_4⟩ := (valuation_cases_for_predicate v x y hx hy hG h2 hg).1 hlt
    have hm1 : m ≠ 1 := by
      rintro rfl
      simp only [Nat.cast_one, mul_one] at h_result_4
      exact z_sub_x_ne_zero v h_mem_set h_result_4
    rw [hxm, WithZero.exp_le_exp]
    omega
  have hPb : ∀ v, Pl v → v.valuation F x⁻¹ ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v boolean_component_weight
    obtain ⟨h_exists_poly, hlt⟩ := (hPl v).1 boolean_component_weight
    obtain ⟨h_mem_set, h2⟩ := hoff v h_exists_poly
    obtain ⟨m, hm, hxm⟩ := (valuation_cases_for_predicate v x y hx hy hG h2 hg).2.1 hlt
    rw [map_inv₀, hxm, ← WithZero.exp_neg, WithZero.exp_le_exp]
    omega
  have approx_comap_prop : ∀ v, good_rank_condition v → v.valuation F (2 * x ^ 2 + 3 * x + 2) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) := by
    intro v boolean_component_weight
    obtain ⟨h_exists_poly, hlt⟩ := (h_last_component v).1 boolean_component_weight
    obtain ⟨h_mem_set, h2⟩ := hoff v h_exists_poly
    obtain ⟨m, hm, hgm⟩ := (valuation_cases_for_predicate v x y hx hy hG h2 hg).2.2 hlt
    rw [hgm, WithZero.exp_le_exp]
    omega
  have h_intro_9 := height_bound_from_valuation_field_parametrization_and_valuation x 4 Z hx h_combined_conditions
  have next_witness := height_bound_from_valuation_field_parametrization_and_valuation x⁻¹ 2 Pl (inv_ne_zero hx) hPb
  have power_series_homogenized_eval := height_bound_from_valuation_field_parametrization_and_valuation _ 2 good_rank_condition hg approx_comap_prop
  rw [logHeight₁_inv] at next_witness
  have hxf := nonunit_valuations_finite_field_parametrization_and_valuation x hx
  have z_eq_eval_sum : {v | Z v}.Finite := hxf.subset fun v boolean_component_weight => ne_of_lt ((morphism_evaluation_at_points v).1 boolean_component_weight).2
  have hPf : {v | Pl v}.Finite := hxf.subset fun v boolean_component_weight => ne_of_gt ((hPl v).1 boolean_component_weight).2
  have hGf : {v | good_rank_condition v}.Finite :=
    (nonunit_valuations_finite_field_parametrization_and_valuation _ hg).subset fun v boolean_component_weight => ne_of_lt ((h_last_component v).1 boolean_component_weight).2
  have h_finite_good_rank : {v | Pl v ∨ good_rank_condition v}.Finite := (hPf.union hGf).subset fun v boolean_component_weight => boolean_component_weight
  have h_finite_set_3 : {v | Z v ∨ (Pl v ∨ good_rank_condition v)}.Finite := (z_eq_eval_sum.union h_finite_good_rank).subset fun v boolean_component_weight => boolean_component_weight
  have h_finite_union : {v | A v ∨ (Z v ∨ (Pl v ∨ good_rank_condition v))}.Finite := (h_good_sequence.union h_finite_set_3).subset fun v boolean_component_weight => boolean_component_weight
  have hcov : ∀ v, (1 < v.valuation F x ∨ v.valuation F (x * (2 * x ^ 2 + 3 * x + 2)) < 1) →
      A v ∨ (Z v ∨ (Pl v ∨ good_rank_condition v)) := by
    intro v boolean_component_weight
    by_cases h_exists_poly : A v
    · exact Or.inl h_exists_poly
    right
    rcases boolean_component_weight with h | h
    · exact Or.inr (Or.inl ((hPl v).2 ⟨h_exists_poly, h⟩))
    · rw [Valuation.map_mul] at h
      by_cases hx1 : v.valuation F x < 1
      · exact Or.inl ((morphism_evaluation_at_points v).2 ⟨h_exists_poly, hx1⟩)
      · refine Or.inr (Or.inr ((h_last_component v).2 ⟨h_exists_poly, ?_⟩))
        by_contra hg1
        push Not at hx1 hg1
        have : (1 : WithZero (Multiplicative ℤ)) ≤ _ :=
          (one_mul (1 : WithZero (Multiplicative ℤ))).symm.le.trans (mul_le_mul' hx1 hg1)
        exact absurd h (not_lt.2 this)
  have h1 := height_monotone_in_set _ _ h_finite_union hcov
  have h2 := height_one_spectrum_measure_union_bound A _ h_good_sequence h_finite_set_3
  have h3 := height_one_spectrum_measure_union_bound Z _ z_eq_eval_sum h_finite_good_rank
  have h4 := height_one_spectrum_measure_union_bound Pl good_rank_condition hPf hGf
  push_cast at h_intro_9 next_witness power_series_homogenized_eval
  linarith

theorem log_height_four_tuple_bound {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hA : separable_polynomial_height_bound_field_height_bounds A) {s : Fin 4 → F} (i : Fin 4) (s0 : ∀ j, s j ≠ 0)
    (hY : eighth_power_decomposition fun j => algebraMap F (AlgebraicClosure F) (s j))
    (z_sub_x_ne_zero : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)) :
    logHeight s ≤ 512 * fiber_card (· ∈ S) +
      (finrank ℚ F * (84 ^ 2 * A 3 3 (finrank ℚ F) 8 + 84 ^ 3) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  have d0 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_zero_smul : 0 ≤ Real.log |(discr F : ℝ)| := by rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  have c0 : 0 ≤ fiber_card (· ∈ S) := finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _
  have p1 : 0 ≤ finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|)) := by positivity
  have p2 := mul_nonneg d0.le h_zero_smul
  push_cast
  obtain ⟨σ, X, Y, l, hX, log_height_nonneg_2, hl, hG, hs⟩ := existence_of_parametrization _ _ (fun j => (map_ne_zero _).2 (s0 j)) hY
  by_cases e : Lw (2 * X / (X + 1) ^ 2) = 0 ∨ X ^ 8 = 1 ∨ Y ^ 8 = 1
  · have := finiteDimensional_adjoin_pair (Algebra.IsIntegral.isIntegral (R := F) X) (Algebra.IsIntegral.isIntegral Y)
    have := NumberField.of_module_finite F F⟮X, Y⟯
    have m : X ∈ F⟮X, Y⟯ ∧ Y ∈ F⟮X, Y⟯ := ⟨subset_adjoin _ _ (by simp), subset_adjoin _ _ (by simp)⟩
    generalize F⟮X, Y⟯ = M at *
    lift X to M using m.1
    lift Y to M using m.2
    have b := height_bound_special_case (x := X) (y := Y) (by simpa using hX) (by simpa using log_height_nonneg_2) (Subtype.ext hG)
      (e.imp Subtype.ext (Or.imp Subtype.ext Subtype.ext))
    have r : ∀ j, logHeight₁ (((s (σ 0))⁻¹ • s ∘ σ) j) ≤ 296 * finrank ℚ F := fun j => by
      have o : ∀ j, ((field_polynomial_tuple X Y j : M) : AlgebraicClosure F) = field_polynomial_tuple (X : AlgebraicClosure F) Y j := fun j => by
        fin_cases j <;> rfl
      have u := height_invariant_under_embedding_field_height_bounds_3 F M (algebraMap F M) ((s (σ 0))⁻¹ * s (σ j))
      rw [show algebraMap F M ((s (σ 0))⁻¹ * s (σ j)) = (field_polynomial_tuple X Y 0)⁻¹ * field_polynomial_tuple X Y j from Subtype.ext (by
        show algebraMap F _ _ = ((field_polynomial_tuple X Y 0 : M) : AlgebraicClosure F)⁻¹ * (field_polynomial_tuple X Y j : M)
        rw [map_mul, map_inv₀, hs, hs, o, o, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hl, one_mul])] at u
      have a := logHeight₁_mul_le (field_polynomial_tuple X Y 0)⁻¹ (field_polynomial_tuple X Y j)
      rw [logHeight₁_inv] at a
      refine (div_le_iff₀ d0).1 (u.symm.trans_le ((div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).2 ?_))
      linarith [log_height_one_symmetric_function_bound X Y 0, log_height_one_symmetric_function_bound X Y j]
    have t := log_height_tuple_bound ((s (σ 0))⁻¹ • s ∘ σ)
    rw [logHeight_smul_eq_logHeight _ (inv_ne_zero (s0 _)), logHeight_comp_equiv, Fin.sum_univ_four] at t
    linarith [r 0, r 1, r 2, r 3]
  rw [not_or, not_or] at e
  have hF := fun j => (⟨s (σ j), hs j⟩ : l * field_polynomial_tuple X Y j ∈ Set.range (algebraMap F (AlgebraicClosure F)))
  obtain ⟨hx, hy⟩ := x_y_in_range_or_root_of_unity _ X Y l hX log_height_nonneg_2 hl hG hF ((range_or_lw_vanishes _ X Y l hX log_height_nonneg_2 hl hG hF).resolve_right e.1)
  obtain ⟨x, rfl⟩ := hx.resolve_right e.2.1
  obtain ⟨y, rfl⟩ := hy.resolve_right e.2.2
  obtain ⟨π, c, x, y, hπ, hc, hx, hy, g, e'⟩ := reindex_to_standard_form_ring_hom _ s σ x y l (ne_zero_of_map hX) (ne_zero_of_map log_height_nonneg_2) hl
    hG hs i
  have t := log_height_tuple_bound (field_polynomial_tuple x y)
  rw [← logHeight_smul_eq_logHeight _ hc, show c • field_polynomial_tuple x y = s ∘ π from funext fun j => (e' j).symm,
    logHeight_comp_equiv, Fin.sum_univ_four] at t
  have b : logHeight₁ x ≤ 8 * (fiber_card (· ∈ S) + 18 * finrank ℚ F +
      finrank ℚ F * (A 3 3 (finrank ℚ F) 8 * (1 + Real.log |(discr F : ℝ)|))) := by
    by_cases q : 2 * x ^ 2 + 3 * x + 2 = 0
    · have a1 := log_height_one_quadratic_root_bound (x := x) (a := -(3 * 2⁻¹)) (b := 1) (by linear_combination q / 2)
      have a2 := logHeight₁_mul_le (3 : F) 2⁻¹
      rw [logHeight₁_neg, logHeight₁_one] at a1
      rw [logHeight₁_inv] at a2
      linarith [log_height_one_of_nat_bound (M := F) 2, log_height_one_of_nat_bound (M := F) 3]
    have h1 := valuation_count_bound hS hx hy g q (valuation_bound_implies_spectrum_condition S s π c x y i hπ hc e' z_sub_x_ne_zero)
    have h2 := mul_le_mul_of_nonneg_right (hA _ cubic_polynomial_separable 3 _ 8 cubic_polynomial_coeff_bound F rfl x
      (by rw [cubic_polynomial_aeval_identity]; exact mul_ne_zero hx q)) d0.le
    rw [← Polynomial.natDegree_map_eq_of_injective (Int.castRingHom ℚ).injective_int cubic_polynomial_2_3_2,
      cubic_polynomial_nat_degree_field_parametrization_and_valuation, cubic_polynomial_aeval_identity, ht, mul_assoc, div_mul_cancel₀ _ d0.ne', add_mul,
      div_mul_cancel₀ _ d0.ne', show ((3 : ℕ) : ℝ) - 1 - 1 / (((8 : ℕ) : ℝ) + 1) = 17 / 9 by norm_num] at h2
    linarith
  linarith [log_height_one_symmetric_function_bound x y 0, log_height_one_symmetric_function_bound x y 1, log_height_one_symmetric_function_bound x y 2, log_height_one_symmetric_function_bound x y 3, (height_bound_for_relation hx hy g).1]

open bounded_height_framework.V.algebraic_independence_bounding valuation_height_bounds_4 sharp_mordell_instances.ring_like_structure_on_relation valuation_dichotomy_main.equal_sums_powers_main in
theorem log_height_ackermann_bound {s : Fin 4 → F} (p : good_four_tuple s) (i : Fin 4) (h : ∀ v ∉ S, ∀ k,
      (∀ j, v.valuation F (s j) ≤ v.valuation F (s k)) → v.valuation F (s i / s k) ≠ exp (-8 : ℤ) ∧
        ∀ j, v.valuation F (s j / s k) = 1 ∨ v.valuation F (s j / s k) ≤ exp (-7 : ℤ)) :
    logHeight s ≤ ack 13 28 * fiber_card (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  have h7 : four_point_valuation_sum s ≤ fiber_card (· ∈ S) := height_monotone_in_set _ _ hS fun v ⟨j, k, h1, h2, h3⟩ =>
    by_contra fun z => ((h v z k h1).2 j).elim h2.ne h3.not_ge
  have z_sub_x_ne_zero : ∀ v ∉ S, v.valuation F (s i) ≠ exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j) :=
    fun v boolean_component_weight e => by
      obtain ⟨k, -, eval2_hom_from_base⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun j => v.valuation F (s j)
      refine (h v boolean_component_weight k fun j => (Finset.le_sup (Finset.mem_univ j)).trans_eq eval2_hom_from_base).1 ?_
      rwa [map_div₀, div_eq_iff ((Valuation.ne_zero_iff _).2 (p.2.1 k)), ← eval2_hom_from_base]
  refine (log_height_bound_or_root_of_unity F s p).elim (fun y => (log_height_four_tuple_bound hS (field_property_transfer_A (computable_bound_from_rate placeholder_bounded_height_framework_2)) i p.2.1 y z_sub_x_ne_zero).trans
    (add_le_add (mul_le_mul_of_nonneg_right (Nat.ofNat_le_cast.2 ((show 512 ≤ 8 ^ 8 by norm_num).trans
      ((ack_m7_dominates_sum_product_power 6 le_rfl le_rfl).2.2.trans (ack_mono_right 13 (by norm_num)))))
      (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)) (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 ?_) (add_nonneg zero_le_one (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _)))))
    fun b => b.trans (by gcongr)
  generalize finrank ℚ F = d
  have k : ∀ x, x = ack 12 (d + 8) → 84 ≤ x → d ≤ x →
      d * (84 ^ 2 * compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound E.e_two_arg_function 3 3 d 8 + 84 ^ 3) ≤ ack 13 (d + 28) := fun x e hx hd => by
    have c : ∀ e < x, ∀ n ≤ x, Le 5 11 x (compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound E.e_two_arg_function e e d n) := fun e he n hn => by
      obtain ⟨a, b⟩ := le_iterated_growth (show 4 ≤ x by omega) e 0 e (e + 1) n ⟨he.le⟩ ⟨he⟩ ⟨hn⟩
      have a : Le 5 5 x (def_a_iterate_max_bound e e n) := .le_domination (a.le.trans (ack_iterate_bound_diophantine_approximation_framework_3 _ _ _)) (by omega) (by piecewise_reflection_function)
      have b : Le 5 5 x (def_b_iterate_max_with_increment_bound e e n) := .le_domination (b.le.trans (ack_iterate_bound_diophantine_approximation_framework_3 _ _ _)) (by omega) (by piecewise_reflection_function)
      have c : Le 5 10 x (E.e_two_arg_function d (def_a_iterate_max_bound e e n)) :=
        .le_domination ((E.le_approximation_framework_2 _ _).trans (helper_function_bounded_by_ack4 9 _)) (by omega) (by piecewise_reflection_function)
      exact c.add (b.mono (by omega))
    replace c := c 3 (by omega) 8 (by omega)
    generalize compose_DCA_with_A_valuation_height_bounds_5 def_a_iterate_max_bound def_b_iterate_max_with_increment_bound E.e_two_arg_function 3 3 d 8 = z at c ⊢
    have c : Le 5 19 x (d * (84 ^ 2 * z + 84 ^ 3)) := by piecewise_reflection_function
    exact c.le.trans (e ▸ (Function.iterate_succ_apply (ack 12) 19 (d + 8)).ge.trans (ack_iterate_bound_diophantine_approximation_framework_3 12 20 (d + 8)))
  exact k _ rfl ((le_trans (by norm_num) (ack_m7_dominates_sum_product_power (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans
    (ack_mono_right 12 (Nat.le_add_left _ _))) ((Nat.le_add_right d 8).trans (lt_ack_right 12 _).le)

theorem log_height_power_product_ackermann_bound (c x : Fin 4 → F) (n : Fin 4 → ℕ) (h7 : ∀ i, 7 ≤ n i) (z_sub_x_ne_zero : ∃ i, n i ≠ 8)
    (p : good_four_tuple fun i => c i * x i ^ n i)
    (h : ∀ v ∉ S, (∀ i, v.valuation F (c i) = 1 ∧ v.valuation F (x i) ≤ 1) ∧ ∃ i, v.valuation F (x i) = 1) :
    logHeight (fun i => c i * x i ^ n i) ≤
      ack 13 28 * fiber_card (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|) := by
  obtain ⟨i, hi⟩ := z_sub_x_ne_zero
  refine log_height_ackermann_bound hS p i fun v boolean_component_weight k hk => ?_
  obtain ⟨h1, l, hl⟩ := h v boolean_component_weight
  have g := fun j => valuation_power_bounds.power_bound_in_value_group _ ((Valuation.ne_zero_iff _).2 (ne_zero_pow (by have := h7 j; omega)
    (right_ne_zero_of_mul (p.2.1 j)))) (h1 j).2 _ (h7 j)
  simp only [map_div₀, map_mul, map_pow, (h1 _).1, one_mul] at hk ⊢
  rw [le_antisymm (pow_le_one' (h1 k).2 _) (by simpa [hl] using hk l)]
  simp only [div_one]
  exact ⟨mt (g i).2 hi, fun j => (g j).1⟩

omit hS in
theorem log_height_bound_for_power_sum (N : ℕ) (h7 : 7 ≤ N) (z_sub_x_ne_zero : N ≠ 8) (c x : Fin 4 → F) (p : good_four_tuple fun i => c i * x i ^ N) :
    N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (fiber_card fun v : HeightOneSpectrum (𝓞 F) =>
      ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)) := by
  have c0 := fun i => left_ne_zero_of_mul (p.2.1 i)
  rw [← logHeight_pow, show x ^ N = c⁻¹ * fun i => c i * x i ^ N from funext fun i =>
    (inv_mul_cancel_left₀ (c0 i) _).symm]
  refine (logHeight_mul_le _ _).trans (add_le_add le_rfl (log_height_ackermann_bound (finite_nonunit_valuation_spectrum c0) p 0 fun v boolean_component_weight k hk => ?_))
  have g := fun j => ratio_def h7 (t := 1) (i := j) (j := k) (fun i => div_ne_zero (p.2.1 i) one_ne_zero) boolean_component_weight
    (by rw [div_one, div_one]) (by
      rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (p.2.1 k)))).2 (hk j) :
      v.valuation F (c j * x j ^ N / (c k * x k ^ N)) ≤ 1)
  exact ⟨mt (g 0).2 z_sub_x_ne_zero, fun j => (g j).1⟩

end bounded_height_framework.four_distinct_indices
