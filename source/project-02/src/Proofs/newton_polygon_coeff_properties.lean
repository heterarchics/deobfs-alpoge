import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

namespace newton_polygon_coeff_properties

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem newton_polygon_vanishing (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) {i : ℤ} (h : i < P.to_fin_conversion f) :
    P.basis_enum z i f = 0 := by
  unfold valuation_subring_data_reduced_basis_valuation.basis_enum
  simp [h]

private theorem coeff_eq_x (P : valuation_subring_data_reduced_basis_valuation k F) (z f : F) (i : ℤ) :
    (P.transition_sum_vanishes z f).coeff i = P.basis_enum z i f := by
  have hs : (Function.support fun i => P.basis_enum z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.to_fin_conversion f, ?_⟩).isPWO
    intro j hj
    by_contra hlt
    exact hj (newton_polygon_vanishing P z f (lt_of_not_ge hlt))
  unfold valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes
  simp only [hs, ↓reduceDIte]

variable [alg_closed_char_zero_with_transcendental_ext k F]

private theorem height_one_valuation_one (hC : valuation_trivial_on_base_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) : P.to_fin_conversion 1 = 0 := by
  simpa using hC k F P 1 one_ne_zero

private theorem valuation_inv_negates (hC : valuation_trivial_on_base_reduced_basis_valuation) (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) :
    P.to_fin_conversion a⁻¹ = -P.to_fin_conversion a := by
  have h := hM k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, height_one_valuation_one hC] at h
  omega

private theorem valuation_nat_pow_scales (hC : valuation_trivial_on_base_reduced_basis_valuation) (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0) :
    ∀ n : ℕ, P.to_fin_conversion (a ^ n) = n * P.to_fin_conversion a
  | 0 => by simp [height_one_valuation_one hC]
  | n + 1 => by
    rw [pow_succ, hM k F P _ _ (pow_ne_zero n ha) ha, valuation_nat_pow_scales hC hM P ha n]
    push_cast
    ring

private theorem valuation_int_pow_scales (hC : valuation_trivial_on_base_reduced_basis_valuation) (hM : valuation_multiplicative_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {a : F} (ha : a ≠ 0)
    (n : ℤ) : P.to_fin_conversion (a ^ n) = n * P.to_fin_conversion a := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, valuation_nat_pow_scales hC hM P ha]
  | negSucc n =>
    rw [zpow_negSucc, valuation_inv_negates hC hM P (pow_ne_zero _ ha), valuation_nat_pow_scales hC hM P ha, Int.negSucc_eq]
    push_cast
    ring

private theorem frame_D_nonzero_transcendental (hH : uniformizer_embedding_laurent) (h_etale_chart_2 : derivation_coefficient_formula_reduced_basis_valuation) (Φ : Frame k F)
    (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) : Φ.D z ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  have h_deg : ∀ (i : ℤ) (f : F), P.basis_enum z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeff_eq_x]
  have h1 := (h_etale_chart_2 k F P z (Φ.D.restrictScalars ℤ) 0 hz (fun c => by simp)).2 Φ.x 0
  simp only [Derivation.restrictScalars_apply, Φ.hD, h0, Derivation.zero_apply] at h1
  simp [h_deg] at h1

end newton_polygon_coeff_properties

open newton_polygon_coeff_properties in
theorem conjunction_prop_b_established : conj_prop_b_hypotheses := by
  intro hH _ h_etale_chart_2 _ _ hM hP _ hC hR k F _ _ _ _ Φ P g hg
  unfold Frame.residue_map_abbrev
  have hz : P.to_fin_conversion P.frame_K_of_other_place = 1 := by
    have h := hP k F P
    unfold valuation_subring_data_reduced_basis_valuation.frame_K_of_other_place
    simp only [h, ↓reduceDIte]
    exact Classical.choose_spec h
  set z := P.frame_K_of_other_place
  have norm_nonneg_z : z ≠ 0 := fun h => by
    rw [h, P.valuation_alt_zero_maps_to_zero] at hz
    exact absurd hz (by norm_num)
  have hDz : Φ.D z ≠ 0 := frame_D_nonzero_transcendental hH h_etale_chart_2 Φ P hz
  obtain ⟨φ, hφ, h_phi_prop_3⟩ := hH k F P z hz
  set m := P.to_fin_conversion g
  have obtain_decomp : z ^ m ≠ 0 := zpow_ne_zero m norm_nonneg_z
  set u := g * (z ^ m)⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero hg (inv_ne_zero obtain_decomp)
  have hgu : g = u * z ^ m := by rw [hu, mul_assoc, inv_mul_cancel₀ obtain_decomp, mul_one]
  have height_bounded_of_strict : P.to_fin_conversion u = 0 := by
    rw [hu, hM k F P _ _ hg (inv_ne_zero obtain_decomp), valuation_inv_negates hC hM P obtain_decomp, valuation_int_pow_scales hC hM P norm_nonneg_z, hz]
    ring
  set Y := (Φ.D z)⁻¹ * Φ.D u / u with h_y_def_4
  have hY : -1 < P.to_fin_conversion Y := by
    let D' : Derivation ℤ F F := ((Φ.D z)⁻¹ • Φ.D).restrictScalars ℤ
    have hD' : ∀ f, D' f = (Φ.D z)⁻¹ * Φ.D f := fun f => rfl
    have h_coord_2 : D' z ∈ P.R := by
      rw [hD', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have h_u_in_r : u ∈ P.R := (hR k F P u).2 (Or.inr (by rw [height_bounded_of_strict]))
    have hdu : D' u ∈ P.R :=
      (h_etale_chart_2 k F P z D' 0 hz (fun c => by simp [hD'])).1.2 h_coord_2 u h_u_in_r
    rw [hD'] at hdu
    by_cases h0 : (Φ.D z)⁻¹ * Φ.D u = 0
    · rw [h_y_def_4, h0, zero_div, P.valuation_alt_zero_maps_to_zero]
      norm_num
    · rcases (hR k F P _).1 hdu with h | h
      · exact absurd h h0
      · rw [h_y_def_4, div_eq_mul_inv, hM k F P _ _ h0 (inv_ne_zero hu0), valuation_inv_negates hC hM P hu0, height_bounded_of_strict]
        omega
  have hX : Φ.D g / g / Φ.D z = Y + (m : F) * z⁻¹ := by
    rw [h_y_def_4]
    conv_lhs => rw [hgu, Derivation.leibniz, Derivation.leibniz_zpow]
    simp only [smul_eq_mul, zsmul_eq_mul]
    rw [zpow_sub_one₀ norm_nonneg_z]
    field_simp
    ring
  have h_deg : ∀ (i : ℤ) (f : F), P.basis_enum z i f = (φ f).coeff i := fun i f => by
    rw [hφ, coeff_eq_x]
  have hinv : (HahnSeries.single (1 : ℤ) (1 : k))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : k) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [HahnSeries.single_mul_single]
    simp
  rw [h_deg, hX, map_add, map_mul, map_inv₀, h_phi_prop_3, hinv, map_intCast, HahnSeries.coeff_add,
    ← h_deg, newton_polygon_vanishing P z Y hY, zero_add,
    ← map_intCast (HahnSeries.C : k →+* HahnSeries ℤ k), HahnSeries.C_apply,
    HahnSeries.single_mul_single]
  simp

end bounded_height_framework.reduced_basis_valuation
