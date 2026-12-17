import Proofs.lattice_point_approximation_2
import Proofs.scaled_mixed_embedding

noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical

variable {F : Type} [Field F] [NumberField F]

private def mixed_space_scaling_map (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)

private lemma norm_at_place_bound_algebraic_number_theory_minkowski_2 {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖mixed_space_scaling_map N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(mixed_space_scaling_map N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [mixed_space_scaling_map, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(mixed_space_scaling_map N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖mixed_space_scaling_map N x‖ := WithLp.norm_fst_le (x := mixed_space_scaling_map N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(mixed_space_scaling_map N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [mixed_space_scaling_map, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(mixed_space_scaling_map N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖mixed_space_scaling_map N x‖ := WithLp.norm_snd_le (x := mixed_space_scaling_map N x)

private lemma fractional_ideal_basis_card (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F :=
  (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm

private def fractional_ideal_basis_fin (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (fractional_ideal_basis_card I))

private lemma exp_discriminant_bound {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-normalized_log_discriminant_algebraic_number_theory_minkowski F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-normalized_log_discriminant_algebraic_number_theory_minkowski F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, normalized_log_discriminant_algebraic_number_theory_minkowski]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP

private theorem minkowski_lattice_existence_algebraic_number_theory_minkowski (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w,
      normAtPlace w (x - mixedEmbedding F u) ≤ approximation_constant F * N w := by
  set d := finrank ℚ F
  set l := normalized_log_discriminant_algebraic_number_theory_minkowski F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ scaled_mixed_embedding F N (fractional_ideal_basis_fin I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have theorem_aux : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b :=
    preserves_linear_independence_algebraic_number_theory_minkowski F N (fun w ↦ (hN w).ne') _ (fractional_ideal_basis_fin I).linearIndependent
  have h_deformation : span ℤ (Set.range b) =
      (span ℤ (Set.range (fractional_ideal_basis_fin I))).map (scaled_mixed_embedding F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : scaled_mixed_embedding F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [h_deformation]
    refine mem_map_of_mem ?_
    rw [fractional_ideal_basis_fin, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → integer_inner_product (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖ := by
    intro y _ hy0 h_directed
    have span_inner_product : integer_inner_product (span ℤ (scaled_mixed_embedding F N '' (I : Set F))) y :=
      fun z hz ↦ h_directed z (span_le.mpr hsub hz)
    have key := minkowski_lower_bound_algebraic_number_theory_minkowski_2 F I (Units.ne_zero I) N hN y hy0 span_inner_product
    have exp_nilpotent_intertiner := exp_discriminant_bound (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left exp_nilpotent_intertiner theorem_aux.le
  have hx : mixed_space_scaling_map N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, boolean_component_weight, hxv⟩ := approximation_by_lattice_point _ hli ρ hρ _ hx
  rw [h_deformation] at boolean_component_weight
  obtain ⟨z, hz, rfl⟩ := boolean_component_weight
  rw [fractional_ideal_basis_fin, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have h_norm_bound_37 : ‖mixed_space_scaling_map N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ approximation_constant F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [approximation_constant]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖mixed_space_scaling_map N (x - mixedEmbedding F z)‖ :=
        norm_at_place_bound_algebraic_number_theory_minkowski_2 hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left h_norm_bound_37 hw.le
    _ ≤ approximation_constant F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le

theorem main_result_approximation_property : approximation_property_algebraic_number_theory_minkowski := by
  intro F _ _ I N hI hN hnorm x
  exact minkowski_lattice_existence_algebraic_number_theory_minkowski (Units.mk0 I hI) hN hnorm x

end bounded_height_framework.algebraic_number_theory_minkowski
