import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace quartic_invariant_finiteness

theorem invariant_scaling_degree8 {R : Type} [CommRing R] (c : R) (u : Fin 4 → R) :
    quartic_invariant (c • u) = c ^ 8 * quartic_invariant u := by
  simp only [quartic_invariant, discriminant_like_poly_quartic_invariant_dependence_conjectures, Pi.smul_apply, smul_eq_mul]
  ring

theorem zero_component (j : Fin 3) : swap_properties j 0 = 0 := by
  fin_cases j <;> decide

theorem bounded_height_finite (F : Type) [Field F] [NumberField F] (B : ℝ) :
    {a : Fin 4 → F | a 0 = 1 ∧ logHeight a ≤ B}.Finite := by
  refine (Set.Finite.pi (t := fun _ : Fin 4 => {x : F | logHeight₁ x ≤ B})
    (fun _ => NumberField.finite_setOfPred_logHeight₁_le F B)).subset ?_
  rintro a ⟨h0, hB⟩
  refine Set.mem_univ_pi.2 fun i => ?_
  show logHeight₁ (a i) ≤ B
  have e : (![a i, 1] : Fin 2 → F) = a ∘ ![i, 0] := by
    funext k
    fin_cases k <;> simp [h0]
  rw [logHeight₁_eq_logHeight, e]
  exact (logHeight_comp_le _ a).trans hB

theorem constrained_height_finite (F : Type) [Field F] [CharZero F] (hD : dual_extension_main_theorem) (hC : (elliptic_curve_set F).Finite)
    (j : Fin 3) :
    {a : Fin 4 → F | a 0 = 1 ∧ good_four_tuple a ∧ quartic_invariant (a ∘ swap_properties j) = 0}.Finite := by
  let φ : (Fin 4 → F) → Fin 4 → F := fun a => (-32 / a (swap_properties j 3)) • (a ∘ swap_properties j)
  refine Set.Finite.of_finite_image (f := φ) (((hD F).union (hC.image curve_point_to_tuple)).subset ?_) ?_
  · rintro _ ⟨a, ⟨h0, hP, hO⟩, rfl⟩
    by_cases hm : φ a ∈ curve_point_to_tuple '' elliptic_curve_set F
    · exact Or.inr hm
    · refine Or.inl ⟨?_, ?_, ?_, hm⟩
      · show -32 / a (swap_properties j 3) * a (swap_properties j 3) = -32
        exact div_mul_cancel₀ _ (hP.2.1 _)
      · show ∑ i, -32 / a (swap_properties j 3) * a (swap_properties j i) = 0
        rw [← Finset.mul_sum, Equiv.sum_comp (swap_properties j) a, hP.1, mul_zero]
      · simp only [φ, invariant_scaling_degree8, hO, mul_zero]
  · intro a ha b hb hab
    have h0 := congrFun hab 0
    simp only [φ, Pi.smul_apply, Function.comp_apply, zero_component, ha.1, hb.1, smul_eq_mul,
      mul_one] at h0
    have hc : (-32 / a (swap_properties j 3)) ≠ 0 := div_ne_zero (by norm_num) (ha.2.1.2.1 _)
    funext i
    have hi := congrFun hab ((swap_properties j).symm i)
    simp only [φ, Pi.smul_apply, Function.comp_apply, Equiv.apply_symm_apply, smul_eq_mul] at hi
    rw [← h0] at hi
    exact mul_left_cancel₀ hc hi

theorem forward (hA : log_height_upper_bound_quartic_invariant_dependence_conjectures) (hD : dual_extension_main_theorem) (F : Type) [Field F] [NumberField F]
    (S : Set (HeightOneSpectrum (𝓞 F))) (hS : S.Finite)
    (h : {a : Fin 4 → F | a 0 = 1 ∧ good_four_tuple a ∧ normalization_structure S a}.Infinite) : (elliptic_curve_set F).Infinite := by
  intro hC
  apply h
  refine ((bounded_height_finite F (ack 13 28 * fiber_card (· ∈ S) +
      ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|))).union
    (Set.finite_iUnion fun j => constrained_height_finite F hD hC j)).subset ?_
  rintro a ⟨h0, hP, hF⟩
  rcases hA F S hS a hP hF with ⟨j, hj⟩ | hb
  · exact Or.inr (Set.mem_iUnion.2 ⟨j, h0, hP, hj⟩)
  · exact Or.inl ⟨h0, hb⟩

theorem square_roots_finite {F : Type} [Field F] (c : F) : {y : F | y ^ 2 = c}.Finite := by
  classical
  exact ((Polynomial.nthRoots 2 c).toFinset.finite_toSet).subset fun y hy => by
    simpa [Polynomial.mem_nthRoots] using hy

theorem curve_points_finite_over_finite_x {F : Type} [Field F] (X : Set F) (hX : X.Finite) :
    {P : F × F | P ∈ elliptic_curve_set F ∧ P.1 ∈ X}.Finite := by
  refine (hX.biUnion fun x _ =>
    (Set.finite_singleton x).prod (square_roots_finite (x ^ 3 + x + 2))).subset ?_
  rintro ⟨x, y⟩ ⟨hP, hx⟩
  exact Set.mem_biUnion hx (Set.mk_mem_prod rfl hP)

theorem quartic_shift_roots_finite {F : Type} [Field F] (d : F) : {x : F | (x + 1) ^ 4 = d}.Finite := by
  classical
  refine (((Polynomial.nthRoots 4 d).toFinset.finite_toSet).image fun z => z - 1).subset ?_
  intro x hx
  refine ⟨x + 1, ?_, by ring⟩
  simpa [Polynomial.mem_nthRoots] using hx

def option_condition {F : Type} [Field F] (x : F) : F :=
  (x - 1) * (x + 1) * ((x + 1) ^ 4 + 16) * ((x - 1) ^ 8 - 64 * (x + 1) ^ 4)

theorem finite_nonunit_valuation_spectrum {F : Type} [Field F] [CharZero F] : {x : F | option_condition x = 0}.Finite := by
  let q : Polynomial F := (Polynomial.X - 1) * (Polynomial.X + 1) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 8 - 64 * (Polynomial.X + 1) ^ 4)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ x, q.eval x = option_condition x := by intro x; simp [q, option_condition]
  refine (bounded_height_framework.valuation_dichotomy_main.Field.field_lemma_trivial.polynomial_roots_finite q ?_).subset ?_
  · rw [homogeneous_form_eval_diophantine_approximation_main_2]; norm_num [option_condition]
  · intro x hx
    show q.eval x = 0
    rw [homogeneous_form_eval_diophantine_approximation_main_2]
    exact hx

section Val
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem valuation_three_le_one (h2 : v.valuation F 2 = 1) : v.valuation F 3 ≤ 1 := by
  have h3 : (3 : F) = 1 + 2 := by norm_num
  rw [h3]
  exact Valuation.map_add_le _ (by rw [map_one]) h2.le

theorem valuation_four_eq_one (h2 : v.valuation F 2 = 1) : v.valuation F 4 = 1 := by
  rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, h2, one_mul]

theorem valuations_are_even_multiples (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2) (h2 : v.valuation F 2 = 1)
    (hX : x + 1 ≠ 0) (hm : x ^ 2 + 3 - 2 * y ≠ 0) (hp : x ^ 2 + 3 + 2 * y ≠ 0) :
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 - 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x ^ 2 + 3 + 2 * y) = WithZero.exp (4 * n)) ∧
    (∃ n : ℤ, v.valuation F (x + 1) = WithZero.exp (2 * n)) := by
  have e0 : (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 := rfl
  have h3 := valuation_three_le_one v h2
  have h4 := valuation_four_eq_one v h2
  have H_product_rule : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hx1 : x - 1 ≠ 0 := fun h => mul_ne_zero hp hm (by rw [H_product_rule, h]; ring)
  have valuation_mul_2 : v.valuation F (2 * y) = v.valuation F y := by rw [Valuation.map_mul, h2, one_mul]
  rcases lt_or_ge 1 (v.valuation F x) with hA | hB
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hA
    obtain ⟨scalar_coefficient_map, hkx⟩ := field_lemma_trivial.valuation_is_integer_power v hx0
    have hk : 0 < scalar_coefficient_map := by rw [hkx, e0, WithZero.exp_lt_exp] at hA; exact hA
    have j_inv_variant_div : v.valuation F (x + 1) = WithZero.exp scalar_coefficient_map := by
      rw [Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hA), hkx]
    have hx3 : v.valuation F (x ^ 3) = WithZero.exp (3 * scalar_coefficient_map) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hx2 : v.valuation F (x ^ 2) = WithZero.exp (2 * scalar_coefficient_map) := by
      rw [map_pow, hkx, ← WithZero.exp_nsmul, nsmul_eq_mul]; norm_num
    have hlt : v.valuation F (x + 2) < v.valuation F (x ^ 3) := by
      rw [hx3]
      refine lt_of_le_of_lt (Valuation.map_add_le _ hkx.le (h2.le.trans ?_)) ?_
      · rw [e0, WithZero.exp_le_exp]; omega
      · rw [WithZero.exp_lt_exp]; omega
    have shifted_poly_eq : v.valuation F (y ^ 2) = WithZero.exp (3 * scalar_coefficient_map) := by
      rw [hy, show x ^ 3 + x + 2 = x ^ 3 + (x + 2) by ring,
        Valuation.map_add_eq_of_lt_left _ hlt, hx3]
    have hy0 : y ≠ 0 := by rintro rfl; simp at shifted_poly_eq; exact WithZero.exp_ne_zero shifted_poly_eq.symm
    obtain ⟨span_decomposition_modular, aeval_eqns_zero⟩ := field_lemma_trivial.valuation_is_integer_power v hy0
    have hyk : 2 * span_decomposition_modular = 3 * scalar_coefficient_map := by
      rw [map_pow, aeval_eqns_zero, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at shifted_poly_eq
      push_cast at shifted_poly_eq
      exact shifted_poly_eq
    have hsq : v.valuation F (x ^ 2 + 3) = WithZero.exp (2 * scalar_coefficient_map) := by
      rw [Valuation.map_add_eq_of_lt_left _
        (lt_of_le_of_lt h3 (by rw [hx2, e0, WithZero.exp_lt_exp]; omega)), hx2]
    have h_max_lt : v.valuation F (2 * y) < v.valuation F (x ^ 2 + 3) := by
      rw [valuation_mul_2, aeval_eqns_zero, hsq, WithZero.exp_lt_exp]; omega
    have h_valuation_lt : v.valuation F (-(2 * y)) < v.valuation F (x ^ 2 + 3) := by
      rwa [Valuation.map_neg]
    refine ⟨⟨scalar_coefficient_map / 2, ?_⟩, ⟨scalar_coefficient_map / 2, ?_⟩, ⟨scalar_coefficient_map / 2, ?_⟩⟩
    · rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ h_valuation_lt, hsq, WithZero.exp_inj]; omega
    · rw [Valuation.map_add_eq_of_lt_left _ h_max_lt, hsq, WithZero.exp_inj]; omega
    · rw [j_inv_variant_div, WithZero.exp_inj]; omega
  · have h_val_add_le : v.valuation F (x + 1) ≤ 1 := Valuation.map_add_le _ hB (by rw [map_one])
    have h_place_attained : v.valuation F y ≤ 1 := by
      by_contra hc
      push Not at hc
      have hy0 : y ≠ 0 := by rintro rfl; simp at hc
      obtain ⟨span_decomposition_modular, aeval_eqns_zero⟩ := field_lemma_trivial.valuation_is_integer_power v hy0
      have hk : 0 < span_decomposition_modular := by rw [aeval_eqns_zero, e0, WithZero.exp_lt_exp] at hc; exact hc
      have hle : v.valuation F (x ^ 3 + x + 2) ≤ 1 :=
        Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 3) hB) h2.le
      rw [← hy, map_pow, aeval_eqns_zero, ← WithZero.exp_nsmul, e0, WithZero.exp_le_exp,
        nsmul_eq_mul] at hle
      push_cast at hle
      omega
    rcases lt_or_eq_of_le h_val_add_le with hX1 | hX1
    · obtain ⟨kX, k_le_x_pow_nine⟩ := field_lemma_trivial.valuation_is_integer_power v hX
      have hk : kX < 0 := by rw [k_le_x_pow_nine, e0, WithZero.exp_lt_exp] at hX1; exact hX1
      have hX2 : v.valuation F ((x + 1) ^ 2) < 1 := by
        rw [map_pow, k_le_x_pow_nine, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
        push_cast
        omega
      have c_le_x : ∀ c : F, v.valuation F c ≤ 1 → v.valuation F (c * (x + 1)) < 1 := by
        intro c hc
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' hc) hX1
      have hq : v.valuation F ((x + 1) ^ 2 + (-3) * (x + 1) + 4) = 1 := by
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ hX2 (c_le_x _ (by rw [Valuation.map_neg]; exact h3))), h4]
      have hfac : y ^ 2 = (x + 1) * ((x + 1) ^ 2 + (-3) * (x + 1) + 4) := by
        linear_combination hy
      have hy2 : v.valuation F (y ^ 2) = WithZero.exp kX := by
        rw [hfac, Valuation.map_mul, hq, mul_one, k_le_x_pow_nine]
      have hy0 : y ≠ 0 := by rintro rfl; simp at hy2; exact WithZero.exp_ne_zero hy2.symm
      obtain ⟨span_decomposition_modular, aeval_eqns_zero⟩ := field_lemma_trivial.valuation_is_integer_power v hy0
      have hyk : 2 * span_decomposition_modular = kX := by
        rw [map_pow, aeval_eqns_zero, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at hy2
        push_cast at hy2
        exact hy2
      have hylt : v.valuation F (2 * y) < 1 := by
        rw [valuation_mul_2, aeval_eqns_zero, e0, WithZero.exp_lt_exp]; omega
      have hg : ∀ s : F, v.valuation F s < 1 →
          v.valuation F ((x + 1) ^ 2 + (-2) * (x + 1) + s + 4) = 1 := by
        intro s hs
        rw [Valuation.map_add_eq_of_lt_right _ (by
          rw [h4]
          exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hX2
            (c_le_x _ (by rw [Valuation.map_neg]; exact h2.le))) hs), h4]
      refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨span_decomposition_modular, ?_⟩⟩
      · rw [show x ^ 2 + 3 - 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + -(2 * y) + 4 by ring,
          hg _ (by rwa [Valuation.map_neg])]
        simp
      · rw [show x ^ 2 + 3 + 2 * y = (x + 1) ^ 2 + (-2) * (x + 1) + 2 * y + 4 by ring, hg _ hylt]
        simp
      · rw [k_le_x_pow_nine, WithZero.exp_inj]; omega
    · have h_valuation_bound_3 : ∀ s : F, v.valuation F s ≤ 1 → v.valuation F (x ^ 2 + 3 + s) ≤ 1 :=
        fun s hs => Valuation.map_add_le _
          (Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_one' hB 2) h3) hs
      have remainder_bound : v.valuation F (x ^ 2 + 3 - 2 * y) ≤ 1 := by
        rw [sub_eq_add_neg]; exact h_valuation_bound_3 _ (by rw [Valuation.map_neg, valuation_mul_2]; exact h_place_attained)
      have h_val_le_one : v.valuation F (x ^ 2 + 3 + 2 * y) ≤ 1 := h_valuation_bound_3 _ (by rw [valuation_mul_2]; exact h_place_attained)
      obtain ⟨product_le_c_m_sq_both_le_m, from_membership⟩ := field_lemma_trivial.valuation_is_integer_power v hx1
      have house_pow_le_pow_house : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) =
          WithZero.exp (4 * product_le_c_m_sq_both_le_m) := by
        rw [← Valuation.map_mul, H_product_rule, map_pow, from_membership, ← WithZero.exp_nsmul, nsmul_eq_mul]
        norm_num
      have house_one_le_one_house_function_and_theta_polynomials : v.valuation F (x ^ 2 + 3 + 2 * y) = 1 ∨
          v.valuation F (x ^ 2 + 3 - 2 * y) = 1 := by
        by_contra hc
        push Not at hc
        have p_lt_idx := lt_of_le_of_ne h_val_le_one hc.1
        have h_m_lt_card := lt_of_le_of_ne remainder_bound hc.2
        have hsum : v.valuation F (x ^ 2 + 3) < 1 := by
          have := Valuation.map_add_lt _ p_lt_idx h_m_lt_card
          rwa [show x ^ 2 + 3 + 2 * y + (x ^ 2 + 3 - 2 * y) = 2 * (x ^ 2 + 3) by ring,
            Valuation.map_mul, h2, one_mul] at this
        have h_one_le_k : product_le_c_m_sq_both_le_m < 0 := by
          have : v.valuation F (x ^ 2 + 3 + 2 * y) * v.valuation F (x ^ 2 + 3 - 2 * y) < 1 :=
            lt_of_le_of_lt (mul_le_of_le_one_left' h_val_le_one) h_m_lt_card
          rw [house_pow_le_pow_house, e0, WithZero.exp_lt_exp] at this
          omega
        have term_mftdnc : v.valuation F ((x - 1) ^ 2) < 1 := by
          rw [map_pow, from_membership, ← WithZero.exp_nsmul, e0, WithZero.exp_lt_exp, nsmul_eq_mul]
          push_cast
          omega
        have h_linear_map_2 : v.valuation F (2 * (x - 1)) < 1 := by
          rw [Valuation.map_mul, h2, one_mul, from_membership, e0, WithZero.exp_lt_exp]; exact h_one_le_k
        have h1 : v.valuation F ((x - 1) ^ 2 + 2 * (x - 1) + 4) = 1 := by
          rw [Valuation.map_add_eq_of_lt_right _ (by
            rw [h4]; exact Valuation.map_add_lt _ term_mftdnc h_linear_map_2), h4]
        rw [show (x - 1) ^ 2 + 2 * (x - 1) + 4 = x ^ 2 + 3 by ring] at h1
        rw [h1] at hsum
        exact lt_irrefl _ hsum
      rcases house_one_le_one_house_function_and_theta_polynomials with h1 | h1
      · refine ⟨⟨product_le_c_m_sq_both_le_m, ?_⟩, ⟨0, by rw [h1]; simp⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, one_mul] at house_pow_le_pow_house
        exact house_pow_le_pow_house
      · refine ⟨⟨0, by rw [h1]; simp⟩, ⟨product_le_c_m_sq_both_le_m, ?_⟩, ⟨0, by rw [hX1]; simp⟩⟩
        rw [h1, mul_one] at house_pow_le_pow_house
        exact house_pow_le_pow_house

end Val

theorem scalar_mul_preserves_property_quartic_invariant_finiteness {F : Type} [Field F] {c : F} (hc : c ≠ 0) {s : Fin 4 → F} (hs : good_four_tuple s) :
    good_four_tuple (c • s) := by
  refine ⟨?_, fun i => mul_ne_zero hc (hs.2.1 i), fun i j hij => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hs.1, mul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_add]
    exact mul_ne_zero hc (hs.2.2 i j hij)

theorem predicate_implies_height_bounds_and_valuations_3 {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (u : Fin 4 → F)
    (z_sub_x_ne_zero : ∀ v ∉ S, ∀ i, ∃ n : ℤ, v.valuation F (u i) = WithZero.exp (8 * n))
    {c : F} (hc : c ≠ 0) : normalization_structure S (c • u) := by
  intro v boolean_component_weight k hk i
  obtain ⟨upper_triangular_forces_zero_column, hni⟩ := z_sub_x_ne_zero v boolean_component_weight i
  obtain ⟨noetherian_implies_factorization_opaque, hnk⟩ := z_sub_x_ne_zero v boolean_component_weight k
  obtain ⟨unit_ball_embedding, orthogonality_condition⟩ := field_lemma_trivial.valuation_is_integer_power v hc
  have hik := hk i
  simp only [Pi.smul_apply, smul_eq_mul, Valuation.map_mul] at hik
  rw [hni, hnk, orthogonality_condition, ← WithZero.exp_add, ← WithZero.exp_add, WithZero.exp_le_exp] at hik
  have hr : (c • u) i / (c • u) k = u i / u k := by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_div_mul_left _ _ hc
  rw [hr, map_div₀, hni, hnk, ← WithZero.exp_sub]
  rcases eq_or_lt_of_le (show upper_triangular_forces_zero_column ≤ noetherian_implies_factorization_opaque by omega) with h | h
  · left
    rw [h, sub_self, WithZero.exp_zero]
  · right
    rw [WithZero.exp_le_exp]
    omega

theorem support_constraint {F : Type} [Field F] [NumberField F] (x y : F) (hy : y ^ 2 = x ^ 3 + x + 2)
    (hb : option_condition x ≠ 0) : good_four_tuple (curve_point_to_tuple (x, y)) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = 1 →
        ∀ i, ∃ n : ℤ, v.valuation F (curve_point_to_tuple (x, y) i) = WithZero.exp (8 * n) := by
  simp only [option_condition, mul_ne_zero_iff] at hb
  obtain ⟨⟨⟨hx1, hX⟩, h3⟩, h4⟩ := hb
  have e0 : curve_point_to_tuple (x, y) 0 = (x ^ 2 + 3 - 2 * y) ^ 2 := rfl
  have e1 : curve_point_to_tuple (x, y) 1 = (x ^ 2 + 3 + 2 * y) ^ 2 := rfl
  have e2 : curve_point_to_tuple (x, y) 2 = -2 * (x + 1) ^ 4 := rfl
  have ratio_bilinear_derivation_difference : curve_point_to_tuple (x, y) 3 = -32 := rfl
  have H_product_rule : (x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) = (x - 1) ^ 4 := by
    linear_combination (-4) * hy
  have hm : x ^ 2 + 3 - 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← H_product_rule, h, mul_zero])
  have hp : x ^ 2 + 3 + 2 * y ≠ 0 := fun h => pow_ne_zero 4 hx1 (by rw [← H_product_rule, h, zero_mul])
  refine ⟨⟨?_, fun i => ?_, fun i j hij => ?_⟩, fun v h2 i => ?_⟩
  · rw [Fin.sum_univ_four, e0, e1, e2, ratio_bilinear_derivation_difference]
    linear_combination 8 * hy
  · fin_cases i
    · exact pow_ne_zero 2 hm
    · exact pow_ne_zero 2 hp
    · exact mul_ne_zero (by norm_num) (pow_ne_zero 4 hX)
    · show (-32 : F) ≠ 0
      norm_num
  · have height_zero_one_bound : curve_point_to_tuple (x, y) 0 + curve_point_to_tuple (x, y) 1 ≠ 0 := by
      rw [e0, e1]; intro h; apply h3; linear_combination (1 / 2) * h - 4 * hy
    have h23 : curve_point_to_tuple (x, y) 2 + curve_point_to_tuple (x, y) 3 ≠ 0 := by
      rw [e2, ratio_bilinear_derivation_difference]; intro h; apply h3; linear_combination (-1 / 2) * h
    have h_height_bound_7 : curve_point_to_tuple (x, y) 0 + curve_point_to_tuple (x, y) 2 ≠ 0 := by
      rw [e0, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 - 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 - 2 * y) ^ 2) * h
    have h13 : curve_point_to_tuple (x, y) 1 + curve_point_to_tuple (x, y) 3 ≠ 0 := by
      rw [e1, ratio_bilinear_derivation_difference]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 - 2 * y) ^ 2 - 32) * h
    have sum_ne_zero : curve_point_to_tuple (x, y) 0 + curve_point_to_tuple (x, y) 3 ≠ 0 := by
      rw [e0, ratio_bilinear_derivation_difference]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        256) * hy + ((x ^ 2 + 3 + 2 * y) ^ 2 - 32) * h
    have h12 : curve_point_to_tuple (x, y) 1 + curve_point_to_tuple (x, y) 2 ≠ 0 := by
      rw [e1, e2]; intro h; apply h4
      linear_combination (4 * ((x ^ 2 + 3 + 2 * y) * (x ^ 2 + 3 - 2 * y) + (x - 1) ^ 4) +
        8 * (x ^ 2 + 3 + 2 * y) ^ 2) * hy + (32 - (x ^ 2 + 3 + 2 * y) ^ 2) * h
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact height_zero_one_bound | exact h23 | exact h_height_bound_7 | exact h13 | exact sum_ne_zero | exact h12
      | exact (add_comm _ _).trans_ne height_zero_one_bound | exact (add_comm _ _).trans_ne h23
      | exact (add_comm _ _).trans_ne h_height_bound_7 | exact (add_comm _ _).trans_ne h13
      | exact (add_comm _ _).trans_ne sum_ne_zero | exact (add_comm _ _).trans_ne h12
  · obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := valuations_are_even_multiples v x y hy h2 hX hm hp
    fin_cases i
    · refine ⟨a, ?_⟩
      show v.valuation F ((x ^ 2 + 3 - 2 * y) ^ 2) = _
      rw [map_pow, ha, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨b, ?_⟩
      show v.valuation F ((x ^ 2 + 3 + 2 * y) ^ 2) = _
      rw [map_pow, hb, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨c, ?_⟩
      show v.valuation F (-2 * (x + 1) ^ 4) = _
      rw [Valuation.map_mul, Valuation.map_neg, h2, one_mul, map_pow, hc, ← WithZero.exp_nsmul,
        WithZero.exp_inj, nsmul_eq_mul]
      push_cast
      ring
    · refine ⟨0, ?_⟩
      show v.valuation F (-32) = _
      rw [Valuation.map_neg, show (32 : F) = 2 ^ 5 by norm_num, map_pow, h2, one_pow]
      simp

theorem backward (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F)))
    (hS2 : ∀ v ∉ S, v.valuation F 2 = 1) (h : (elliptic_curve_set F).Infinite) :
    {a : Fin 4 → F | a 0 = 1 ∧ good_four_tuple a ∧ normalization_structure S a}.Infinite := by
  let G : Set (F × F) := {P | P ∈ elliptic_curve_set F ∧ option_condition P.1 ≠ 0}
  have hG : G.Infinite := by
    intro hGf
    apply h
    refine (hGf.union (curve_points_finite_over_finite_x _ finite_nonunit_valuation_spectrum)).subset ?_
    intro P hP
    by_cases hb : option_condition P.1 = 0
    · exact Or.inr ⟨hP, hb⟩
    · exact Or.inl ⟨hP, hb⟩
  let f : F × F → Fin 4 → F := fun P => (curve_point_to_tuple P 0)⁻¹ • curve_point_to_tuple P
  have hmem : ∀ P ∈ G, f P ∈ {a : Fin 4 → F | a 0 = 1 ∧ good_four_tuple a ∧ normalization_structure S a} := by
    rintro ⟨x, y⟩ ⟨hP, hb⟩
    obtain ⟨hpr, z_sub_x_ne_zero⟩ := support_constraint x y hP hb
    have hc : (curve_point_to_tuple (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    refine ⟨?_, scalar_mul_preserves_property_quartic_invariant_finiteness hc hpr, predicate_implies_height_bounds_and_valuations_3 S _ (fun v boolean_component_weight => z_sub_x_ne_zero v (hS2 v boolean_component_weight)) hc⟩
    show (curve_point_to_tuple (x, y) 0)⁻¹ * curve_point_to_tuple (x, y) 0 = 1
    exact inv_mul_cancel₀ (hpr.2.1 0)
  have last_component_3 : ∀ a : Fin 4 → F, {P | P ∈ G ∧ f P = a}.Finite := by
    intro a
    refine (curve_points_finite_over_finite_x _ (quartic_shift_roots_finite (16 * a 2 / a 3))).subset ?_
    rintro ⟨x, y⟩ ⟨⟨hP, hb⟩, rfl⟩
    refine ⟨hP, ?_⟩
    obtain ⟨hpr, -⟩ := support_constraint x y hP hb
    have hc : (curve_point_to_tuple (x, y) 0)⁻¹ ≠ 0 := inv_ne_zero (hpr.2.1 0)
    show (x + 1) ^ 4 = 16 * ((curve_point_to_tuple (x, y) 0)⁻¹ * (-2 * (x + 1) ^ 4)) /
      ((curve_point_to_tuple (x, y) 0)⁻¹ * -32)
    have h0 := hpr.2.1 0
    field_simp
    ring
  intro hA
  apply hG
  have h_zero_locus_prop : (f '' G).Finite := hA.subset (by rintro _ ⟨P, hP, rfl⟩; exact hmem P hP)
  refine (h_zero_locus_prop.biUnion fun a _ => last_component_3 a).subset ?_
  intro P hP
  exact Set.mem_biUnion (Set.mem_image_of_mem f hP) ⟨hP, rfl⟩

end quartic_invariant_finiteness

theorem quartic_invariant_finiteness : hypothesis_chain_c_quartic_invariant_dependence_conjectures := by
  intro hA hD F _ _ S hS hS2
  exact ⟨quartic_invariant_finiteness.forward hA hD F S hS, quartic_invariant_finiteness.backward F S hS2⟩

end bounded_height_framework.quartic_invariant_dependence_conjectures
