import Proofs.polynomial_bounded_measurable
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.derivation_eval_structure
open Matrix Complex matrix_quadratic_form_bounds NumberField
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions minimal_height_height_bounds_and_theta_series_approximation polynomial_data_structure scaling_factor_existence automorphic_data_structure_automorphic_equivariance_bounds lie_algebra_approximation_property exists_nontrivial_section_with_bound bounded_by_X floor_power_bound_existence descent_with_degree_bound_height_bounds_and_theta_series_approximation quotient_ker_one_minus_sigma_mod_range symmetric_submodule ht p_adic_condition inner_derivation_mod valuation_ring_contraction family_of_points pairwise_comparison_bound flat_instance_indexed_norm_entropy_fiber divisibility_and_valuation_minimization toroidal_decomposition_data algebraic_structure_data_centralizer_adjoin_approximation mod_p_map)
open theta_series_lie_algebra.lie_algebra_height_and_submodule (triangular_group_structure extract_witness_from_existential_bounded_field_degree_framework Ext main_conjugation_result universal_product_expansion_holds prime_ideal_divisibility_tools theta_value_rationality_bound character_exponential_field_bound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem real_polynomial_inequality_bound_structure_compatibility_and_submodule_decomposition {E q h h₁ A W n : ℝ} (A_succ2_E1 : 1 ≤ E) (q0 : 0 ≤ q) (h0 : 0 ≤ h) (A1 : 1 ≤ A) (vanishing_propagation : 0 ≤ W) (n0 : 0 ≤ n)
    (pair_index_with_even_embedding : n ≤ E) (e : h₁ ≤ q * (E * (q * h + 1))) :
    n * (n * n * (h₁ / ((q + 1) ^ 2 * E ^ 4 * A) + W)) ≤ h / A + (1 + E ^ 3 * W) := by
  have a : h₁ / ((q + 1) ^ 2 * E ^ 4 * A) ≤ (h / A + 1) / E ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have : (h / A + 1) / E ^ 3 * ((q + 1) ^ 2 * E ^ 4 * A) = E * ((q + 1) ^ 2 * (h + A)) := by field_simp
    rw [this]
    refine e.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    nlinarith [mul_nonneg q0 h0, mul_nonneg q0 (sub_nonneg.2 A1), mul_nonneg (mul_nonneg q0 q0) (zero_le_one.trans A1)]
  calc _ ≤ n * (n * n * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ ≤ E * (E * E * ((h / A + 1) / E ^ 3 + W)) := by gcongr
    _ = _ := by field_simp; ring

theorem drop (h0 : quotient_ker_one_minus_sigma_mod_range) (wt : flat_instance_indexed_norm_entropy_fiber) (gc : galois_equivariance_prop) {M c2 : ℕ} (M0 : 0 < M) (z_sub_x_ne_zero : 8 ∣ M)
    (ih : ∀ a < g, pairwise_comparison_bound a r M (fun _ _ _ => True) ∧ galois_conjugation_condition a M)
    (d2 : ∀ (X : ℝ) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y, 2 ≤ X →
      family_of_points M T k y → bounded_by_X X T → ∃ g₀ < g, ∃ (T₀ : triplet_structure (g₀ + r)) (theta_series_sub : Sub r) (k₀ : vector_field_and_frame_conditions) (_ : NumberField k₀) (y₀ : _ → k₀),
      k ≤ k₀ ∧ (Module.finrank ℚ k₀ : ℝ) ≤ X ^ c2 * Module.finrank ℚ k ∧ family_of_points M T₀ k₀ y₀ ∧ ht y₀ ≤ X ^ c2 * (ht y + 1) ∧
      automorphic_data_structure_automorphic_equivariance_bounds theta_series_sub ∧ ∀ (σ : ℂ ≃+* ℂ) T' union_finset 𝔲 (Y : ℝ), automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → σ (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M → F.filtered_module_data (extended_siegel_domain g r) (theta_series_lie_algebra.co M) σ T T' →
      F.filtered_module_data (extended_siegel_domain g₀ r) (theta_series_lie_algebra.co M) σ T₀ union_finset → lie_algebra_approximation_property (𝔲 ⊔ theta_series_sub) Y union_finset T₀ → lie_algebra_approximation_property 𝔲 ((X + Y) ^ c2) T' T) :
    ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (𝔲 : Sub r) (T T' : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) [NumberField k] y y', automorphic_data_structure_automorphic_equivariance_bounds 𝔲 → family_of_points M T k y →
      family_of_points M T' k y' → bounded_by_X A T' →
      p_adic_condition k (inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T'))) (ht y / A + A ^ c) ∨ lie_algebra_approximation_property 𝔲 (A ^ c) T T' := by
  classical
  choose! c0 hc0 using fun a ha => (ih a ha).1
  obtain ⟨c1, hc1⟩ := ex_norm_bounded c0 g
  obtain ⟨q, hq⟩ := ex_norm_bounded (fun a => Fintype.card (coefficient_sum_type a r M) ^ 2) g
  have pE := e7_structure.identity_is_polynomial_growth.pow c2
  have w_is := (((((e7_structure.const q).add e7_structure.one_2).pow 2).mul (pE.pow 4)).mul e7_structure.identity_is_polynomial_growth).pow c1
  obtain ⟨c, hc⟩ := ((e7_structure.one_2.add ((pE.pow 3).mul w_is)).add (e7_structure.const M)).add ((e7_structure.identity_is_polynomial_growth.add w_is).pow c2)
  refine ⟨c, fun A A2 𝔲 T T' k _ y y' hu hT hT' height_data_distance => or_iff_not_imp_right.2 fun nb => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have A_succ2_E1 : 1 ≤ A ^ c2 := one_le_pow₀ (by linarith)
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have coeff_map_ideal_image : 2 ≤ ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A := A2.trans (le_mul_of_one_le_left (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ A_succ2_E1)))
  have hn := fun h₁ n => real_polynomial_inequality_bound_structure_compatibility_and_submodule_decomposition (h₁ := h₁) (n := n) A_succ2_E1 q0 (ht_nonneg_height_degree_bounds_3 y) (by linarith : 1 ≤ A)
    (pow_nonneg (zero_le_two.trans coeff_map_ideal_image) c1)
  generalize ((q : ℝ) + 1) ^ 2 * (A ^ c2) ^ 4 * A = A' at hc coeff_map_ideal_image hn
  have vanishing_propagation : 0 ≤ A' ^ c1 := by positivity
  have ax_schining_main : 0 ≤ (A ^ c2) ^ 3 * A' ^ c1 := by positivity
  have matrix_determinant_diophantine_approximation : 0 ≤ (A + A' ^ c1) ^ c2 := by positivity
  have y0_in_domain_X := div_nonneg (ht_nonneg_height_degree_bounds_3 y) (zero_le_two.trans A2)
  refine wt_monotone (sufficient_condition_with_valuation wt M0 (t := ht y / A + (1 + (A ^ c2) ^ 3 * A' ^ c1)) (wt_vanishes_off_diagonal (by linarith) ?_)) (fun _ => id)
    (by linarith)
  rintro O₁ ⟨⟨σ₁, i₁, e₁⟩, v₁⟩
  have le : IntermediateField.adjoin ℚ ({height_bounds_and_theta_series_approximation.epsilon_M M} ∪ Set.range (scaling_factor_existence (theta_series_lie_algebra.co M T'))) ≤ k :=
    IntermediateField.adjoin_le_iff.2 (Set.union_subset (Set.singleton_subset_iff.2 hT.2.1)
      (Set.range_subset_iff.2 fun i => hT'.2.2 i ▸ (y' i).2))
  have := nat_find_le_bound le
  have := product_sum_eval (IntermediateField.adjoin ℚ ({height_bounds_and_theta_series_approximation.epsilon_M M} ∪ Set.range (scaling_factor_existence (theta_series_lie_algebra.co M T'))))
  obtain ⟨a, component_x, T₀, theta_series_sub, k₀, _, y₀, h_subfield_le, dg, h₀, hh, hu₁, tr⟩ := d2 A T'
    (IntermediateField.adjoin ℚ ({height_bounds_and_theta_series_approximation.epsilon_M M} ∪ Set.range (scaling_factor_existence (theta_series_lie_algebra.co M T'))))
    (fun i => ⟨scaling_factor_existence (theta_series_lie_algebra.co M T') i, IntermediateField.subset_adjoin _ _ (.inr ⟨i, rfl⟩)⟩) A2
    ⟨hT'.1, IntermediateField.subset_adjoin _ _ (.inl rfl), fun _ => rfl⟩ height_data_distance
  obtain ⟨S, hS, nonconstant_ideal⟩ := finsupp_of_tuple h_subfield_le y₀ dg
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (height_bound_under_sigma h0 σ₁ hT.2.2 (fun i => congrFun e₁ i) (hq g le_rfl)) 1) (zero_le_one.trans A_succ2_E1))
  have height_bind_le : ∀ {O σ}, valuation_ring_contraction O σ → O.valuation (M : ℂ) = 1 → (scaling_factor_existence (theta_series_lie_algebra.co M T') = fun i => σ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) →
      σ.symm (height_bounds_and_theta_series_approximation.epsilon_M M) = height_bounds_and_theta_series_approximation.epsilon_M M ∧ ∀ i, σ.symm (scaling_factor_existence (theta_series_lie_algebra.co M T') i) = scaling_factor_existence (theta_series_lie_algebra.co M T) i := fun i v e =>
    ⟨sigma_fixes_root_of_unity (continuous_equiv_symm_preserves i) M0 z_sub_x_ne_zero v, fun j => by rw [e, RingEquiv.symm_apply_apply]⟩
  refine wt_monotone (sufficient_condition_multiplicative wt S (fun s O => O.valuation (M : ℂ) = 1 ∧ ∃ σ, valuation_ring_contraction O σ ∧
      (scaling_factor_existence (theta_series_lie_algebra.co M T') = fun i => σ (scaling_factor_existence (theta_series_lie_algebra.co M T) i)) ∧ ∀ i, σ₁ (σ.symm (y₀ i)) = s i) (fun s _ => wt_vanishes_off_diagonal ?_ ?_) ?_)
    (fun _ => id) (hn (q * ht y₀) _ (Nat.cast_nonneg _) hS (mul_le_mul_of_nonneg_left hh' q0))
  · have := ht_nonneg_height_degree_bounds_3 y₀
    positivity
  · rintro O₂ ⟨v₂, σ₂, i₂, e₂, s₂⟩
    obtain ⟨z₂, r₂⟩ := height_bind_le i₂ v₂ e₂
    obtain ⟨union_finset, -, -, matrix_conjugate⟩ := gc a r M M0 (ih a component_x).2 σ₂.symm (sigma_fixes_gauss_sum M0 z₂) T₀ h₀.1
    have e_map_i_idempotent : ∀ i, scaling_factor_existence (theta_series_lie_algebra.co M union_finset) i = σ₂.symm (y₀ i) := fun i => by rw [conj_implies_same_norm matrix_conjugate.2.2, conjugate_commutes_with_sigma, h₀.2.2]
    obtain ⟨K, vanishing_set_function_family, def_index_map, iterated_shift_composition, lift_affine_point⟩ := factorial_le_f k _ (Sum.elim (fun i => (y₀ i : ℂ)) fun i => σ₂.symm (y₀ i))
      ((S ×ˢ S).image fun p => Sum.elim p.1 fun i => σ₂.symm (p.2 i)) fun σ hσ => Finset.mem_image.2
        ⟨(_, _), Finset.mem_product.2 ⟨nonconstant_ideal σ fun a ha => hσ a (le ha), nonconstant_ideal ((σ₂.symm.trans σ).trans σ₂) fun b hb => by
          have : σ₂.symm b ∈ k := adjoin_map_mem_subalgebra σ₂.symm (by
            rintro _ (rfl | ⟨i, rfl⟩)
            exacts [z₂.symm ▸ hT.2.1, (r₂ i).symm ▸ hT.2.2 i ▸ (y i).2]) b hb
          simp [hσ _ this]⟩, by funext i; cases i <;> simp⟩
    have := product_sum_eval K
    obtain ⟨B, hB⟩ := hc0 a component_x A' coeff_map_ideal_image
    have up : A' ^ c0 a ≤ A' ^ c1 := pow_le_pow_right₀ (by linarith) (hc1 a component_x.le)
    rcases (hB (𝔲 ⊔ theta_series_sub) union_finset T₀ K (fun i => ⟨_, lift_affine_point (.inr i)⟩) (fun i => ⟨_, lift_affine_point (.inl i)⟩) (property_closed_under_sup hu hu₁)
      ⟨matrix_conjugate.2.1, def_index_map hT.2.1, fun i => (e_map_i_idempotent i).symm⟩ ⟨h₀.1, def_index_map hT.2.1, h₀.2.2⟩).1 with w | n
    · refine wt_monotone (((wt k).2.2.2 K _ _ (S.card * S.card) def_index_map).2 (iterated_shift_composition.trans (by
        rw [mul_comm, ← Finset.card_product]; exact Nat.mul_le_mul_right _ Finset.card_image_le)) w) ?_ ?_
      · rintro O ⟨-, σ, i, -, s⟩
        refine ⟨⟨σ, i, funext fun j => ?_⟩, trivial⟩
        rw [e_map_i_idempotent, σ₁.injective ((s₂ j).trans (s j).symm), RingEquiv.apply_symm_apply, h₀.2.2]
      · rw [Nat.cast_mul]
        refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right ?_ (by linarith)) up) (by positivity)
        exact height_bound_under_sigma h0 σ₂.symm h₀.2.2 (fun i => congrArg σ₂.symm (h₀.2.2 i)) (hq a component_x.le)
    · refine absurd (count_monotonicity (tr σ₂.symm T union_finset 𝔲 _ hu z₂ ⟨hT'.1, hT.1, same_norm_implies_conj ?_⟩ matrix_conjugate (count_monotonicity n up)) ?_) nb
      · rw [conjugate_commutes_with_sigma]; exact funext fun i => (r₂ i).symm
      · have := Nat.cast_nonneg (α := ℝ) M
        linarith
  · rintro O - ⟨⟨σ, i, e⟩, v⟩
    refine ⟨_, nonconstant_ideal (σ.symm.trans σ₁) fun b hb => ?_, v, σ, i, e, fun _ => rfl⟩
    have := ring_equiv_agree_on_adjoin σ.symm σ₁.symm (by
      rintro _ (rfl | ⟨j, rfl⟩)
      exacts [(height_bind_le i v e).1.trans (height_bind_le i₁ v₁ e₁).1.symm, ((height_bind_le i v e).2 j).trans ((height_bind_le i₁ v₁ e₁).2 j).symm]) b hb
    simp [this]

theorem threshold_property_for_large_k (h0 : quotient_ker_one_minus_sigma_mod_range) : height_bounds_and_theta_series_approximation.conjecture_variant_b_nine_hypotheses := by
  intro lw wt gc good d1 d2 bool_flag_fin4 gamma_existence_2 g
  induction g using Nat.strong_induction_on with
  | _ g ih =>
  refine subset_of_null_is_null (and_of_null_sets (and_of_null_sets (lw g) (and_of_null_sets (d2 g) (bool_flag_fin4 g))) (infinitely_many_finite_pi _ g fun a ha => and_of_null_sets (ih a ha) (good a)))
    fun M M0 ⟨⟨l, d2, bool_flag_fin4⟩, ih⟩ r => ?_
  obtain ⟨c2, d2⟩ := d2 r
  obtain ⟨cp, dp⟩ := drop h0 wt gc M0 (Dvd.dvd.trans (by norm_num) l.1)
    (fun a ha => ⟨(ih a ha).1 r, (ih a ha).2.elim fun _ x => x.elim fun _ y => y.p_adic_main_theorem⟩) d2
  obtain ⟨tuple_x, bool_flag_fin4⟩ := bool_flag_fin4 r
  obtain ⟨cd, gamma_existence_2⟩ := gamma_existence_2 g M l r
  obtain ⟨c1, d1⟩ := d1 g r
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (coefficient_sum_type g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have p1 := ((e7_structure.const q).add e7_structure.one_2).mul e7_structure.identity_is_polynomial_growth
  obtain ⟨c, hc⟩ := ((p1.pow tuple_x).add (p1.pow cd)).add (((p1.pow cd).add e7_structure.identity_is_polynomial_growth).pow cp)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  beta_reduce at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have coeff_map_ideal_image : 2 ≤ ((q : ℝ) + 1) * A := by nlinarith
  obtain ⟨B, bool_flag_fin4⟩ := bool_flag_fin4 _ coeff_map_ideal_image
  refine ⟨B + ⌊((((q : ℝ) + 1) * A) ^ cd + 2) ^ c1⌋₊, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have ax_schining_main : 0 ≤ (((q : ℝ) + 1) * A) ^ tuple_x := by positivity
  have matrix_determinant_diophantine_approximation : 0 ≤ (((q : ℝ) + 1) * A) ^ cd := by positivity
  have descent_approximation_framework : 0 ≤ ((((q : ℝ) + 1) * A) ^ cd + A) ^ cp := by positivity
  have y0_in_domain_X := ht_nonneg_height_degree_bounds_3 y
  rcases gamma_existence_2 _ coeff_map_ideal_image T' k y' hT' with w | height_data_distance
  · have key : ∀ Q : ValuationSubring ℂ → Prop, p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧
        divisibility_and_valuation_minimization M T' O ∧ Q O) (ht y / ((q + 1) * A) + ((q + 1) * A) ^ tuple_x) →
        p_adic_condition k (fun O => inner_derivation_mod (scaling_factor_existence (theta_series_lie_algebra.co M T)) (scaling_factor_existence (theta_series_lie_algebra.co M T')) O ∧ True ∧ Q O) (ht y / A + A ^ c) := fun Q h =>
      wt_vanishes_off_diagonal (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => wt_monotone (valuation_subring_additive wt h w fun O _ x =>
        (em (divisibility_and_valuation_minimization M T' O)).imp_left fun z => ⟨x.1, z, x.2.2⟩) (fun _ => id) (by
          have a := div_le_div_of_nonneg_right (height_bound_under_sigma h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq)
            (zero_le_two.trans coeff_map_ideal_image)
          have b : ht y / ((q + 1) * A) + q * ht y / ((q + 1) * A) = ht y / A := by field_simp; ring
          linarith)
    obtain ⟨r1, r2⟩ := bool_flag_fin4 𝔲 T T' k y y' hu hT hT'
    exact ⟨r1.imp (fun h => wt_monotone (key (fun _ => True) (wt_monotone h (fun _ x => ⟨x.1, x.2.1⟩) le_rfl))
      (fun _ x => ⟨x.1, trivial, trivial⟩) le_rfl) fun h => count_monotonicity h (by linarith),
      r2.imp (key _) fun h => nat_relation_monotone_in_bound h (Nat.le_add_right _ _)⟩
  · refine ⟨(dp _ (by linarith) 𝔲 T T' k y y' hu hT hT' (relation_monotone_in_real_arg height_data_distance (le_add_of_nonneg_right (by linarith : 0 ≤ A)))).imp
      (fun h => wt_monotone h (fun _ x => x.1) ?_) fun h => count_monotonicity h (by linarith),
      .inr (nat_relation_monotone_in_bound (d1 _ 𝔲 hu T' hT'.1 height_data_distance) (Nat.le_add_left _ _))⟩
    have := div_le_div_of_nonneg_left y0_in_domain_X (by linarith : 0 < A) (le_add_of_nonneg_left matrix_determinant_diophantine_approximation)
    linarith
end theta_series_lie_algebra.derivation_eval_structure
