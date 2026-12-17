module
public import Proofs.height_bound_extension_compat

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module

section Valuation

variable {L' L'' : Type} [Field L'] [NumberField L'] [Field L''] [NumberField L''] [Algebra L' L'']
  {w' : HeightOneSpectrum (𝓞 L')} {w'' : HeightOneSpectrum (𝓞 L'')}

private theorem valuation_subring_comap_le_one (h : compatible_valuations w' w'') (c : L') :
    w''.valuation L'' (algebraMap L' L'' c) ≤ 1 ↔ w'.valuation L' c ≤ 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have h_constant_bound : algebraMap L' L'' c ≠ 0 := (map_ne_zero _).2 hc
  rw [← not_lt, ← not_lt, Valuation.one_lt_val_iff _ hc, Valuation.one_lt_val_iff _ h_constant_bound,
    ← map_inv₀ (algebraMap L' L'') c, h]

private theorem valuation_preserved_under_extension (h : compatible_valuations w' w'') {u : L'}
    (hu : w'.valuation L' u = 1) : w''.valuation L'' (algebraMap L' L'' u) = 1 := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have cons_le_sum_pairs : w''.valuation L'' (algebraMap L' L'' u) ≠ 0 := by simpa using hu0
  refine le_antisymm ((valuation_subring_comap_le_one h u).2 hu.le) ?_
  have hinv := (valuation_subring_comap_le_one h u⁻¹).2 (by rw [map_inv₀, hu, inv_one])
  rw [map_inv₀, map_inv₀] at hinv
  exact (inv_le_one₀ (zero_lt_iff.2 cons_le_sum_pairs)).1 hinv

private theorem uniformizer_valuation_multiplicative (h : compatible_valuations w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) (x : L') :
    valuation_log_gaussian_theta_transformations w'' (algebraMap L' L'' x) =
      valuation_log_gaussian_theta_transformations w' x * valuation_log_gaussian_theta_transformations w'' (algebraMap L' L'' π) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [valuation_log_gaussian_theta_transformations]
  have pi_ne_zero_2 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := valuation_log_gaussian_theta_transformations w' x with hk
  have hvx : w'.valuation L' x = WithZero.exp (-k) := by
    rw [hk, valuation_log_gaussian_theta_transformations, neg_neg, WithZero.exp_log (by simpa using hx)]
  have hu : w'.valuation L' (x * (π ^ k)⁻¹) = 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ, hvx, ← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one,
      mul_inv_cancel₀ WithZero.exp_ne_zero]
  have hx' : x = x * (π ^ k)⁻¹ * π ^ k := (inv_mul_cancel_right₀ (zpow_ne_zero k pi_ne_zero_2) x).symm
  have ratio_le_sum_cross : w''.valuation L'' (algebraMap L' L'' x) =
      w''.valuation L'' (algebraMap L' L'' π) ^ k := by
    conv_lhs => rw [hx']
    rw [map_mul, map_mul, valuation_preserved_under_extension h hu, one_mul, map_zpow₀, map_zpow₀]
  rw [valuation_log_gaussian_theta_transformations, ratio_le_sum_cross, WithZero.log_zpow, smul_eq_mul, valuation_log_gaussian_theta_transformations, mul_neg]

private theorem uniformizer_image_nonzero (h : compatible_valuations w' w'') {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1)) :
    valuation_log_gaussian_theta_transformations w'' (algebraMap L' L'' π) ≠ 0 := by
  have pi_ne_zero_2 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have cons_le_sum_pairs : w''.valuation L'' (algebraMap L' L'' π) ≠ 0 := by simpa using pi_ne_zero_2
  have hlt : w''.valuation L'' (algebraMap L' L'' π) < 1 :=
    (h π).2 (by rw [hπ, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by norm_num))
  intro h0
  have nonvanishing_log_representation : WithZero.log (w''.valuation L'' (algebraMap L' L'' π)) = 0 := by
    simpa [valuation_log_gaussian_theta_transformations] using h0
  rw [← WithZero.exp_log cons_le_sum_pairs, nonvanishing_log_representation, WithZero.exp_zero] at hlt
  exact lt_irrefl _ hlt

private theorem relative_valuation_formula {L : Type} [Field L] [NumberField L] [Algebra L L']
    [Algebra L L''] [IsScalarTower L L' L''] (w : HeightOneSpectrum (𝓞 L))
    (h : compatible_valuations w' w'') (c : L') :
    local_height_contribution_gaussian_theta_transformations w w'' (algebraMap L' L'' c) = local_height_contribution_gaussian_theta_transformations w w' c := by
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  have he : (valuation_log_gaussian_theta_transformations w'' (algebraMap L' L'' π) : ℝ) ≠ 0 := by
    exact_mod_cast uniformizer_image_nonzero h hπ
  unfold local_height_contribution_gaussian_theta_transformations
  rw [IsScalarTower.algebraMap_apply L L' L'', uniformizer_valuation_multiplicative h hπ c,
    uniformizer_valuation_multiplicative h hπ (algebraMap L L' (Ideal.absNorm w.asIdeal : L))]
  push_cast
  rw [mul_right_comm (valuation_log_gaussian_theta_transformations w' c : ℝ), mul_div_mul_right _ _ he]

end Valuation

section subalgebra_extension_existence

variable {g : ℕ} (L' L'' K' K'' : Type) [Field L'] [Field L''] [Algebra L' L''] [Field K']
  [Field K''] [Algebra L' K'] [Algebra L'' K''] [Algebra K' K''] [Algebra L' K'']
  [IsScalarTower L' L'' K''] [IsScalarTower L' K' K'']

private def ext_pow_restrict_scalars : Ω[K''⁄L''] [⋀^Fin g]→ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  { (exteriorPower.ιMulti K'' g).toMultilinearMap.restrictScalars K' with
    map_eq_zero_of_eq' := fun v _ _ h hij =>
      (exteriorPower.ιMulti K'' g).map_eq_zero_of_eq v h hij }

private def ext_pow_kahler_map : ⋀[K']^g Ω[K'⁄L'] →ₗ[K'] ⋀[K'']^g Ω[K''⁄L''] :=
  exteriorPower.alternatingMapLinearEquiv
    ((ext_pow_restrict_scalars (g := g) L'' K' K'').compLinearMap
      (KaehlerDifferential.map L' L'' K' K''))

private theorem ext_pow_kahler_map_on_iota (v : Fin g → Ω[K'⁄L']) :
    ext_pow_kahler_map L' L'' K' K'' (exteriorPower.ιMulti K' g v) =
      exteriorPower.ιMulti K'' g (fun i => KaehlerDifferential.map L' L'' K' K'' (v i)) := by
  rw [ext_pow_kahler_map, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  rfl

private theorem ext_pow_kahler_map_smul (a : K') (x : ⋀[K']^g Ω[K'⁄L']) :
    ext_pow_kahler_map L' L'' K' K'' (a • x) = algebraMap K' K'' a • ext_pow_kahler_map L' L'' K' K'' x := by
  rw [map_smul, algebraMap_smul]

private theorem kaehler_diff_map_commutes_smul_inv (u : K'ˣ) :
    KaehlerDifferential.map L' L'' K' K'' ((u : K')⁻¹ • KaehlerDifferential.D L' K' u) =
      ((Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) : K'')⁻¹ •
        KaehlerDifferential.D L'' K'' (Units.map (algebraMap K' K'').toMonoidHom u : K''ˣ) := by
  rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul K'', map_inv₀]
  rfl

private theorem valuation_subring_comap_transfer_gaussian_theta_transformations (h_val_subring_2 : ValuationSubring K'') (c : K')
    (ω : ⋀[K']^g Ω[K'⁄L']) (h : kaehler_form_in_subring (h_val_subring_2.comap (algebraMap K' K'')) c ω) :
    kaehler_form_in_subring h_val_subring_2 (algebraMap K' K'' c) (ext_pow_kahler_map L' L'' K' K'' ω) := by
  obtain ⟨n, a, u, ha, rfl⟩ := h
  refine ⟨n, fun j => algebraMap K' K'' (a j),
    fun j i => Units.map (algebraMap K' K'').toMonoidHom (u j i), fun j => ha j, ?_⟩
  rw [ext_pow_kahler_map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ext_pow_kahler_map_smul, ext_pow_kahler_map_on_iota]
  congr 2
  funext i
  exact kaehler_diff_map_commutes_smul_inv L' L'' K' K'' (u j i)

private theorem basis_change_commutes_with_map {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K K']
    [Algebra K K''] [IsScalarTower K K' K''] (m : transcendence_basis_data_gaussian_theta_transformations L K g) :
    ext_pow_kahler_map L' L'' K' K'' (m.canonical_kahler_generator L' K') = m.canonical_kahler_generator L'' K'' := by
  simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, ext_pow_kahler_map_smul, ext_pow_kahler_map_on_iota, KaehlerDifferential.map_D,
    ← IsScalarTower.algebraMap_apply]

end subalgebra_extension_existence

theorem height_compatibility_under_extension_gaussian_theta_transformations_3 : height_compatibility_under_extension_gaussian_theta_transformations_2 := by
  intro g L K _ _ _ _ m w ℓ L' L'' _ _ _ _ _ _ _ _ K' K'' _ _ _ _ _ _ _ _ _ _ _ w' w'' h_val_subring_2 hw hO hℓ
  have hmem : ∀ c : L', algebraMap L' K' c ∈ h_val_subring_2.comap (algebraMap K' K'') ↔
      w'.valuation L' c ≤ 1 := by
    intro c
    rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply L' L'' K'', hO, valuation_subring_comap_le_one hw]
  refine ⟨hmem, ?_⟩
  rintro t ⟨c, hc, h_det_bound, rfl⟩
  rw [← relative_valuation_formula w hw c]
  apply hℓ
  refine ⟨algebraMap L' L'' c, (map_ne_zero _).2 hc, ?_, rfl⟩
  have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions := valuation_subring_comap_transfer_gaussian_theta_transformations L' L'' K' K'' h_val_subring_2 _ _ h_det_bound
  rwa [basis_change_commutes_with_map, ← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply L' L'' K''] at map_commutes_homogeneous_component_linear_forms_and_integrality_conditions

end bounded_height_framework_2.gaussian_theta_transformations
