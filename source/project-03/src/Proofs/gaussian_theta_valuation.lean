module
public import Proofs.compatible_valuation_transitivity
public import Proofs.adjoin_transitivity_valuation

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open IsDedekindDomain NumberField MvPolynomial KaehlerDifferential determinant_bound_composition

private theorem valuation_bound_existence_gaussian_theta_transformations (h_intro_24 : valuation_subring_extension_property_gaussian_theta_transformations) (h_intro_var_44 : transcendence_basis_extension_property_gaussian_theta_transformations)
    (hLog : kahler_differential_integrality_bound) (height_compat_ext : height_compatibility_under_extension_gaussian_theta_transformations_2) (intro_hypothesis_12 : scalar_compat_under_base_change)
    (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : derivation_rank_kernel_structure g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F)
    (m m₀ : transcendence_basis_data_gaussian_theta_transformations L (intermediate_field_from_ratio hM ρ) g) (a : L) (N₁ δ : ℕ) (hN₁ : 0 < N₁)
    (h_delta_bound_4 : ρ (X (zero_cocycle hM)) ≠ 0) (hy : y ≠ 0) (ha : a ≠ 0)
    (hInt : exterior_power_integral_condition hM ρ y m₀ N₁) (algebraic_input : algebraic_independence_finite_rank hM ρ δ)
    (group_convolution_form : transcendence_basis_data_gaussian_theta_transformations.eval_2 m = algebraMap L (intermediate_field_from_ratio hM ρ) a • transcendence_basis_data_gaussian_theta_transformations.eval_2 m₀)
    (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
    (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (intermediate_field_from_ratio hM ρ) K']
    [IsScalarTower L L' K'] [IsScalarTower L (intermediate_field_from_ratio hM ρ) K']
    (w' : HeightOneSpectrum (𝓞 L'))
    (hinj : Function.Injective (Algebra.TensorProduct.productMap
      (IsScalarTower.toAlgHom L (intermediate_field_from_ratio hM ρ) K') (IsScalarTower.toAlgHom L L' K')))
    (htop : IntermediateField.adjoin L' (Set.range (algebraMap (intermediate_field_from_ratio hM ρ) K')) = ⊤)
    (hw' : compatible_valuations w w') :
    ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
      (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
      (m.height_value_set w w' O).Nonempty ∧ ∀ t ∈ m.height_value_set w w' O,
        Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
          Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
  set r : derivation_rank_kernel_structure g M → K' := fun c =>
    algebraMap (intermediate_field_from_ratio hM ρ) K' (normalized_evaluation hM ρ c) with h_r_def
  have adjoin_range_eq_top_2 : IntermediateField.adjoin L' (Set.range r) = ⊤ := adjoin_range_derived_map_eq_top hM ρ htop
  have hr0 : r (zero_cocycle hM) = 1 := by
    simp only [h_r_def, map_at_special_point_is_one hM ρ h_delta_bound_4, map_one]
  have hx : IsTranscendenceBasis L' fun j =>
      algebraMap (intermediate_field_from_ratio hM ρ) K' (m.coord j : intermediate_field_from_ratio hM ρ) :=
    transcendence_basis_preserved_adjoin_transitivity_valuation (fun j => (m.coord j : intermediate_field_from_ratio hM ρ))
      m.isTranscendenceBasis hinj htop
  obtain ⟨L'', _, _, _, K'', _, _, _, _, _, _, w'', twisted_section, h_twisted_section_prop, obtain_result_3, h_idempotent_6, hx0, hu, h_obtain_3⟩ :=
    h_intro_var_44 L' K' g (derivation_rank_kernel_structure g M) r (zero_cocycle hM) _ w' adjoin_range_eq_top_2 hr0 hx
  let _ : Algebra L L'' := ((algebraMap L' L'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower L L' L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let _ : Algebra (intermediate_field_from_ratio hM ρ) K'' :=
    ((algebraMap K' K'').comp (algebraMap (intermediate_field_from_ratio hM ρ) K')).toAlgebra
  let _ : Algebra L K'' := ((algebraMap L' K'').comp (algebraMap L L')).toAlgebra
  have _ : IsScalarTower (intermediate_field_from_ratio hM ρ) K' K'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L'' K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) = algebraMap L'' K'' (algebraMap L' L'' (algebraMap L L' c))
    exact IsScalarTower.algebraMap_apply L' L'' K'' _
  have _ : IsScalarTower L (intermediate_field_from_ratio hM ρ) K'' := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap L' K'' (algebraMap L L' c) =
      algebraMap K' K'' (algebraMap (intermediate_field_from_ratio hM ρ) K' (algebraMap L _ c))
    rw [← IsScalarTower.algebraMap_apply L (intermediate_field_from_ratio hM ρ) K',
      IsScalarTower.algebraMap_apply L L' K', ← IsScalarTower.algebraMap_apply L' K' K'']
  have hw'' : compatible_valuations w w'' := height_one_spectrum_transitive hw' h_twisted_section_prop
  set u : Fin g → K'' := fun j => sum_over_coefficient_times_generator hM ρ (twisted_section j.succ) / sum_over_coefficient_times_generator hM ρ (twisted_section 0)
    with h_u_exists_2
  have hu' : AlgebraicIndependent L'' u := hu
  have h_nonempty_5 : sum_over_coefficient_times_generator hM ρ (twisted_section 0) ≠ (0 : K'') := hx0
  have adjoin_eq_2 : IntermediateField.adjoin L''
      (Set.range (algebraMap (intermediate_field_from_ratio hM ρ) K'')) = ⊤ :=
    adjoin_top_transitivity (L' := L') (K := intermediate_field_from_ratio hM ρ) (K' := K') htop obtain_result_3
  obtain ⟨hfd, hrank⟩ := algebraic_input L'' K'' twisted_section adjoin_eq_2 hu'
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin L'' (Set.range u)) K'' := by
    haveI := hfd
    infer_instance
  obtain ⟨h_val_subring, obtain_witness_3_2, witness_tuple, h_alg_result⟩ := h_intro_24 L'' K'' g u w'' hu' halg
  obtain ⟨l, hl, h_log_height_7⟩ := exists_prime_with_small_valuation w
  have linear_indep : w''.valuation L'' (l : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'') l]
    exact (hw'' _).2 h_log_height_7
  have hlq : (l : L'') ≠ 0 := Nat.cast_ne_zero.2 hl.ne_zero
  obtain ⟨h_pair, h_l''_exists⟩ := h_alg_result (l : L'') hlq linear_indep
  have nonvanishing_log_representation := hLog L'' K'' g δ l u w'' (l : L'') h_val_subring hl linear_indep hu' hfd hrank obtain_witness_3_2 witness_tuple hlq linear_indep
    h_pair h_l''_exists
  obtain ⟨tower_function_growth_tower_construction, hyb, hsup, h_place_attained⟩ := sup_finite_place_attained w y hy
  obtain ⟨B, hB⟩ := derivations_form_basis_adjoin_transitivity_valuation (k := L'') u hu' halg
  have h_multi_eq : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) = exteriorPower.ιMulti K'' g B := by
    congr 1
    funext j
    exact (hB j).symm
  obtain ⟨γ, gamma_eq⟩ : ∃ γ : K'', γ =
      algebraMap (intermediate_field_from_ratio hM ρ) K'' (m₀.coeff : intermediate_field_from_ratio hM ρ) *
        B.det (fun j => D L'' K'' (algebraMap (intermediate_field_from_ratio hM ρ) K''
          (m₀.coord j : intermediate_field_from_ratio hM ρ))) := ⟨_, rfl⟩
  have kahler_gen_eq : m₀.canonical_kahler_generator L'' K'' = γ • exteriorPower.ιMulti K'' g B := by
    rw [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, exterior_power_Multi_basis_change B, smul_smul, gamma_eq]
  have hγ : γ ≠ 0 := by
    rw [gamma_eq]
    refine mul_ne_zero ?_ (det_nonzero_when_spanning B _ (derivations_span_top _ ?_))
    · refine (map_ne_zero_iff _ (algebraMap (intermediate_field_from_ratio hM ρ) K'').injective).2 ?_
      intro h
      exact m₀.coeff_ne_zero (by simpa using h)
    · exact adjoin_eq_top_is_algebraic (fun j => (m₀.coord j : intermediate_field_from_ratio hM ρ))
        m₀.isTranscendenceBasis.isAlgebraic_field adjoin_eq_2
  have kahler_gen_ne_zero : m₀.canonical_kahler_generator L'' K'' ≠ 0 := by
    rw [kahler_gen_eq]
    exact smul_ne_zero hγ (exterior_power_basis_nonzero B)
  obtain ⟨Y, h_y_def_3⟩ : ∃ Y : K'', Y = algebraMap L K'' (y tower_function_growth_tower_construction ^ 2) := ⟨_, rfl⟩
  have hY : Y ≠ 0 := by
    rw [h_y_def_3]
    exact (map_ne_zero_iff _ (algebraMap L K'').injective).2 (pow_ne_zero 2 hyb)
  obtain ⟨β, beta_def⟩ : ∃ β : K'', β = (Y * γ)⁻¹ := ⟨_, rfl⟩
  have hβ : exteriorPower.ιMulti K'' g (fun j => D L'' K'' (u j)) =
      β • (algebraMap L K'' (y tower_function_growth_tower_construction ^ 2) • m₀.canonical_kahler_generator L'' K'') := by
    rw [h_multi_eq, kahler_gen_eq, ← h_y_def_3, smul_smul, smul_smul, beta_def, mul_assoc,
      inv_mul_cancel₀ (mul_ne_zero hY hγ), one_smul]
  have hI := hInt L'' K'' tower_function_growth_tower_construction twisted_section β hyb h_nonempty_5 kahler_gen_ne_zero hβ
  have hcst : ∀ e : L'', w''.valuation L'' e ≤ 1 → algebraMap L'' K'' e ∈ h_val_subring :=
    fun e he => (witness_tuple e).2 he
  have h_u_good : ∀ j, u j ∈ h_val_subring := by
    intro j
    have h := (obtain_witness_3_2 (X j)).2 (by
      intro d
      rw [MvPolynomial.coeff_X']
      split_ifs
      · simp
      · simp)
    simpa using h
  have h_norm_not_dvd : (N₁ : K'') * β ∈ h_val_subring := by
    refine integral_element_in_valuation_subring_adjoin_transitivity_valuation h_val_subring _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨wronskian_det_derivation_valuation_bounds_6, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩))
    · refine hcst _ ?_
      exact w''.valuation_le_one ⟨(e : L''), e.2⟩
    · exact hcst _ (h_idempotent_6 _ _)
    · show algebraMap L K'' (y c / y tower_function_growth_tower_construction) ∈ h_val_subring
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      exact hcst _ ((valuation_subring_comap_le_one hw'' _).2 (h_place_attained c))
    · refine integral_element_in_valuation_subring_adjoin_transitivity_valuation h_val_subring _ ?_ _ (h_obtain_3 c)
      rintro t (⟨e, he, rfl⟩ | ⟨j, rfl⟩)
      · exact hcst e he
      · exact h_u_good j
  have sym_implies := intro_hypothesis_12 g L (intermediate_field_from_ratio hM ρ) m m₀ a L'' K'' group_convolution_form
  have height_set_prop : ∀ t ∈ m.height_value_set w w'' h_val_subring,
      Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
        Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t := by
    rintro t ⟨c, hc, opaque_X_property_from_group_data, rfl⟩
    have hC : algebraMap L'' K'' c ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap L'' K'').injective]
      exact hc
    have hmem := valuation_membership_ratio h_val_subring u B hB _ _ (algebraMap L K'' a) β Y (algebraMap L'' K'' c)
      ((l : K'') ^ (if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2))) (N₁ : K'')
      sym_implies (h_y_def_3 ▸ hβ) h_norm_not_dvd nonvanishing_log_representation hC hY opaque_X_property_from_group_data
    set E := if δ < l then 0 else g * (2 * padicValNat l δ.factorial + 2) with hE
    have hint : w''.valuation L'' (algebraMap L L'' (((l ^ E : ℕ) : L) * N₁ * a) /
        (c * algebraMap L L'' (y tower_function_growth_tower_construction ^ 2))) ≤ 1 := by
      refine (witness_tuple _).1 ?_
      convert hmem using 1
      simp only [map_div₀, map_mul, map_natCast, map_pow, Nat.cast_pow, h_y_def_3,
        ← IsScalarTower.algebraMap_apply L L'' K'']
    rw [hsup]
    have hdvd : l ^ E * N₁ ∣ N₁ * δ.factorial ^ (4 * g) := by
      rw [mul_comm (l ^ E)]
      exact mul_dvd_mul_left _ (prime_power_divides_factorial_power_adjoin_transitivity_valuation g δ l hl)
    exact log_finite_place_upper_bound hw'' a (y tower_function_growth_tower_construction) c (l ^ E) N₁ _ ha hyb hc
      (pow_ne_zero _ hl.ne_zero) hN₁.ne'
      (mul_ne_zero hN₁.ne' (pow_ne_zero _ (Nat.factorial_ne_zero _))) hdvd hint
  obtain ⟨h_is_integral_5, h_result_2⟩ := height_compat_ext g L (intermediate_field_from_ratio hM ρ) m w _ L' L'' K' K'' w' w'' h_val_subring
    h_twisted_section_prop witness_tuple height_set_prop
  have h_beta_nat_multiple := abs_norm_nonzero_and_small_valuation w
  have h_log_le_transfer : ((Ideal.absNorm w.asIdeal : ℕ) : L'') ≠ 0 := by
    rw [← map_natCast (algebraMap L L'')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L'').injective]
    exact h_beta_nat_multiple.1
  have val_lt_one_2 : w''.valuation L'' ((Ideal.absNorm w.asIdeal : ℕ) : L'') < 1 := by
    rw [← map_natCast (algebraMap L L'')]
    exact (hw'' _).2 h_beta_nat_multiple.2
  obtain ⟨h_exists_15, -⟩ := h_alg_result _ h_log_le_transfer val_lt_one_2
  have h_product_bound_4 : ∀ x : K', ∃ k : ℕ,
      algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ h_val_subring.comap (algebraMap K' K'') := by
    intro x
    obtain ⟨k, hk⟩ := h_exists_15 (algebraMap K' K'' x)
    refine ⟨k, ?_⟩
    change algebraMap K' K'' (algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x) ∈ h_val_subring
    convert hk using 1
    simp only [map_mul, map_pow, map_natCast]
  refine ⟨h_val_subring.comap (algebraMap K' K''), h_is_integral_5, h_product_bound_4, ?_, h_result_2⟩
  have coord_ne_zero : ∀ j, algebraMap (intermediate_field_from_ratio hM ρ) K' (m.coord j : intermediate_field_from_ratio hM ρ) ≠ 0 :=
    fun j => hx.1.ne_zero j
  set exp_to_GL : Fin g → K'ˣ := fun j => Units.mk0 _ (coord_ne_zero j)
  obtain ⟨k, hk⟩ := h_product_bound_4 (algebraMap (intermediate_field_from_ratio hM ρ) K' (m.coeff : intermediate_field_from_ratio hM ρ) *
    ∏ j, (exp_to_GL j : K'))
  have abs_norm_ne_zero_2 : ((Ideal.absNorm w.asIdeal : ℕ) : L') ≠ 0 := by
    rw [← map_natCast (algebraMap L L')]
    rw [ne_eq, map_eq_zero_iff _ (algebraMap L L').injective]
    exact h_beta_nat_multiple.1
  refine ⟨_, ((Ideal.absNorm w.asIdeal : ℕ) : L')⁻¹ ^ k, pow_ne_zero _ (inv_ne_zero abs_norm_ne_zero_2),
    ⟨1, fun _ => _, fun _ => exp_to_GL, fun _ => hk, ?_⟩, rfl⟩
  rw [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, Fin.sum_univ_one, smul_smul]
  dsimp only
  rw [show (fun j => D L' K' (algebraMap (intermediate_field_from_ratio hM ρ) K'
      (m.coord j : intermediate_field_from_ratio hM ρ))) = fun j => D L' K' ((exp_to_GL j : K'ˣ) : K') from rfl,
    derivatives_exterior_power_scaling]
  congr 1
  rw [← mul_assoc, IsScalarTower.algebraMap_apply L L' K', ← map_mul, map_pow, map_natCast,
    ← mul_pow, inv_mul_cancel₀ abs_norm_ne_zero_2, one_pow, map_one, one_mul]

theorem base_change_chain_to_finite_place_holds : base_change_chain_to_finite_place := by
  intro h_intro_24 h_intro_var_44 hLog height_compat_ext intro_hypothesis_12 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ h_delta_bound_4 hy ha hN₁ hInt
    algebraic_input group_convolution_form w L' _ _ _ K' _ _ _ _ _ _ w' hinj htop hw'
  exact valuation_bound_existence_gaussian_theta_transformations h_intro_24 h_intro_var_44 hLog height_compat_ext intro_hypothesis_12 g M hM L y F ρ m m₀ a N₁ δ hN₁ h_delta_bound_4
    hy ha hInt algebraic_input group_convolution_form w L' K' w' hinj htop hw'

end bounded_height_framework.gaussian_theta_transformations
