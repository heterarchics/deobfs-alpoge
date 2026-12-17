import Proofs.algebraic_height_house_bound_3

noncomputable section
namespace bounded_height_framework.F
open NumberField Module IsDedekindDomain Height

variable {F : Type} [Field F] [NumberField F]

theorem valuation_inverse_gt_one {x : F} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 F)}
    (h : v.valuation F x < 1) : 1 < v.valuation F x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation F x * (v.valuation F x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation F x * (v.valuation F x)⁻¹ ≤ v.valuation F x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

theorem finite_place_mk_injective_algebraic_height_and_house_bound :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F) := by
  intro a b h
  have := congrArg FinitePlace.maximalIdeal h
  rwa [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at this

theorem valuation_nonunit_finite {x : F} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset ?_
  intro v boolean_component_weight
  simp only [Set.mem_ofPred_eq] at boolean_component_weight
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne boolean_component_weight with h | h
  · exact Or.inr (valuation_inverse_gt_one hx h)
  · exact Or.inl h

theorem abs_norm_le_finite_place_inv {x : F} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (boolean_component_weight : v.valuation F x < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v x⁻¹ := by
  have kernel_nonzero : v.valuation F x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx)
  have hgt : 1 < v.valuation F x⁻¹ := valuation_inverse_gt_one hx boolean_component_weight
  have hu : 1 < WithZero.unzero kernel_nonzero := by
    rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
    simpa using hgt
  have hn : (1 : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero kernel_nonzero) := by
    have := Multiplicative.toAdd_lt.mpr hu
    simp only [toAdd_one] at this
    omega
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ kernel_nonzero]
  push_cast
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN hn

theorem log_height_sum_bound_algebraic_height_and_house_bound {y : F} (hy : y ≠ 0) :
    ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ logHeight₁ y := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
    (valuation_nonunit_finite hy).subset (fun v boolean_component_weight => ne_of_lt boolean_component_weight)
  have norm_nonneg_z : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hf1 : ∀ w : FinitePlace F, 1 ≤ max (w y⁻¹) 1 := fun w => le_max_right _ _
  have hfin : (Function.mulSupport fun w : FinitePlace F => max (w y⁻¹) 1).Finite := by
    refine (FinitePlace.hasFiniteMulSupport norm_nonneg_z).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    simp [h]
  have hinj : Set.InjOn (FinitePlace.mk : HeightOneSpectrum (𝓞 F) → FinitePlace F)
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1} := finite_place_mk_injective_algebraic_height_and_house_bound.injOn
  have H_product_rule : (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) =
      ∏ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, max (w y⁻¹) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inr hw
  calc ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}, Real.log (Ideal.absNorm v.asIdeal : ℝ)
      = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        finsum_mem_eq_finite_toFinset_sum _ hS
    _ ≤ ∑ v ∈ hS.toFinset, Real.log (max (FinitePlace.mk v y⁻¹) 1) := by
        apply Finset.sum_le_sum
        intro v boolean_component_weight
        have h_mem_set_3 : v.valuation F y < 1 := hS.mem_toFinset.mp boolean_component_weight
        have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact Real.log_le_log hN ((abs_norm_le_finite_place_inv hy v h_mem_set_3).trans (le_max_left _ _))
    _ = ∑ w ∈ hS.toFinset.image FinitePlace.mk, Real.log (max (w y⁻¹) 1) := by
        rw [Finset.sum_image]
        intro a ha b hb h
        exact hinj (hS.mem_toFinset.mp ha) (hS.mem_toFinset.mp hb) h
    _ ≤ ∑ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, Real.log (max (w y⁻¹) 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun w _ _ => Real.log_nonneg (hf1 w))
    _ = Real.log (∏ᶠ w : FinitePlace F, max (w y⁻¹) 1) := by
        rw [H_product_rule, Real.log_prod]
        intro w _
        exact (lt_of_lt_of_le zero_lt_one (hf1 w)).ne'
    _ ≤ logHeight₁ y := by
        rw [← logHeight₁_inv y]
        show _ ≤ Real.log (mulHeight₁ y⁻¹)
        rw [NumberField.mulHeight₁_eq]
        have hA : 1 ≤ ∏ v : InfinitePlace F, max (v y⁻¹) 1 ^ v.mult :=
          Finset.prod_induction _ (fun a => 1 ≤ a) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl (fun v _ => one_le_pow₀ (le_max_right _ _))
        have hB : 0 < ∏ᶠ w : FinitePlace F, max (w y⁻¹) 1 := by
          rw [H_product_rule]
          exact Finset.prod_pos (fun w _ => lt_of_lt_of_le zero_lt_one (hf1 w))
        exact Real.log_le_log hB (le_mul_of_one_le_left hB.le hA)

theorem valuation_dichotomy_or_bound {X : F} (one_add_x_ne_zero : 1 + X ≠ 0) (v : HeightOneSpectrum (𝓞 F))
    (h : v.valuation F (min_gap_nnreal X) ≠ 1 ∨ v.valuation F (min_gap_nnreal X - 1) ≠ 1) :
    (v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1) ∨ v.valuation F (2 * (1 + X)) < 1 := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨hX, hX1⟩, entropy_subadditive_bound⟩ := hc
  have h_two_pow_bound : v.valuation F 2 ≤ 1 := by
    have := (v.valuation F).map_add 1 1
    rwa [map_one, max_self, one_add_one_eq_two] at this
  have valuation_one_plus_x : v.valuation F (1 + X) ≤ 1 := by
    have := (v.valuation F).map_add 1 X
    rwa [map_one, hX, max_self] at this
  rw [map_mul] at entropy_subadditive_bound
  have h2 : v.valuation F 2 = 1 := le_antisymm h_two_pow_bound (entropy_subadditive_bound.trans (mul_le_of_le_one_right' valuation_one_plus_x))
  have h_valuation_one : v.valuation F (1 + X) = 1 := by
    refine le_antisymm valuation_one_plus_x ?_
    rw [h2, one_mul] at entropy_subadditive_bound
    exact entropy_subadditive_bound
  have e1 : min_gap_nnreal X = 2 * 2 * X / (1 + X) ^ 2 := by unfold min_gap_nnreal; norm_num
  have e2 : min_gap_nnreal X - 1 = -((X - 1) ^ 2) / (1 + X) ^ 2 := by unfold min_gap_nnreal; field_simp; ring
  rcases h with h | h
  · apply h
    rw [e1, map_div₀, map_mul, map_mul, map_pow, h2, hX, h_valuation_one]
    simp
  · apply h
    rw [e2, map_div₀, Valuation.map_neg, map_pow, map_pow, hX1, h_valuation_one]
    simp

theorem mobius_height_function_bound_holds : mobius_height_function_bound := by
  intro F _ _ X h_log_height_nonneg_3 hX1 hx2_2
  classical
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  have h_valuation_one : 1 + X ≠ 0 := fun h => hx2_2 (by linear_combination h)
  have sub_ne_zero_2 : X - 1 ≠ 0 := sub_ne_zero.mpr hX1
  have hu0 : (2 : F) * (1 + X) ≠ 0 := mul_ne_zero two_ne_zero h_valuation_one
  have hfX : {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1}.Finite :=
    ((valuation_nonunit_finite h_log_height_nonneg_3).union (valuation_nonunit_finite sub_ne_zero_2)).subset
      (fun v boolean_component_weight => boolean_component_weight)
  have h_exists_28 : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1}.Finite :=
    (valuation_nonunit_finite hu0).subset (fun v boolean_component_weight => ne_of_lt boolean_component_weight)
  have hsub : {v : HeightOneSpectrum (𝓞 F) | v.valuation F (min_gap_nnreal X) ≠ 1 ∨ v.valuation F (min_gap_nnreal X - 1) ≠ 1} ⊆
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1} ∪
      {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1} :=
    fun v boolean_component_weight => valuation_dichotomy_or_bound h_valuation_one v boolean_component_weight
  have fl_psi_eq_phi := (hfX.union h_exists_28).subset hsub
  have hT := log_height_sum_bound_algebraic_height_and_house_bound hu0
  have iterated_power_tower_bounded_height_finiteness : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by exact_mod_cast totalWeight_eq_finrank F
  have norm_le_one_2 : logHeight₁ (1 + X) ≤ finrank ℚ F * Real.log 2 + logHeight₁ X := by
    have := logHeight₁_add_le (1 : F) X
    rw [logHeight₁_one, iterated_power_tower_bounded_height_finiteness] at this
    linarith
  have h_infimum : logHeight₁ (2 : F) ≤ finrank ℚ F * Real.log 2 := by
    have e : (2 : F) = 1 + 1 := by norm_num
    have := logHeight₁_add_le (1 : F) 1
    rw [logHeight₁_one, iterated_power_tower_bounded_height_finiteness] at this
    rw [e]
    linarith
  have obtain_last_component_2 := logHeight₁_mul_le (2 : F) (1 + X)
  have nonvanishing_log_representation : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hdl : (finrank ℚ F : ℝ) * Real.log 2 ≤ finrank ℚ F := mul_le_of_le_one_right hd.le nonvanishing_log_representation.le
  have hg : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
    fun v => Real.log_natCast_nonneg _
  have key : ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (min_gap_nnreal X) ≠ 1 ∨ v.valuation F (min_gap_nnreal X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) +
      ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (2 * (1 + X)) < 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ fl_psi_eq_phi, finsum_mem_eq_finite_toFinset_sum _ hfX,
      finsum_mem_eq_finite_toFinset_sum _ h_exists_28]
    have hu := Finset.sum_union_inter (s₁ := hfX.toFinset) (s₂ := h_exists_28.toFinset)
      (f := fun v : HeightOneSpectrum (𝓞 F) => Real.log (Ideal.absNorm v.asIdeal : ℝ))
    have h0 : 0 ≤ ∑ v ∈ hfX.toFinset ∩ h_exists_28.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
      Finset.sum_nonneg (fun v _ => hg v)
    have hle : ∑ v ∈ fl_psi_eq_phi.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
        ∑ v ∈ hfX.toFinset ∪ h_exists_28.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun v _ _ => hg v)
      intro v boolean_component_weight
      rw [Set.Finite.mem_toFinset] at boolean_component_weight
      rw [Finset.mem_union, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
      exact hsub boolean_component_weight
    linarith
  unfold diophantine_approximation_height_bounds.normalized_varying_places_height diophantine_approximation_height_bounds.ht
  change (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F (min_gap_nnreal X) ≠ 1 ∨ v.valuation F (min_gap_nnreal X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F ≤
      (∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F X ≠ 1 ∨ v.valuation F (X - 1) ≠ 1},
        Real.log (Ideal.absNorm v.asIdeal : ℝ)) / finrank ℚ F + logHeight₁ X / finrank ℚ F + 2
  rw [← add_div, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  linarith

end bounded_height_framework.F
