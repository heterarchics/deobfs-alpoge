import Proofs.principal_divisor_class
import Proofs.frame_derivative_root

namespace bounded_height_framework.reduced_basis_valuation

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [alg_closed_char_zero_with_transcendental_ext k F]

private theorem unit_is_nonzero (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) : z ≠ 0 := by
  intro h
  rw [h, P.valuation_alt_zero_maps_to_zero] at hz
  exact absurd hz (by norm_num)

private theorem valuation_pow_eq_ite (hU : partial_sum_coefficient_recovery) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (n i : ℤ) : P.basis_enum z i (z ^ n) = if i = n then 1 else 0 := by
  have h := hU k F P z (z ^ n) 0 n (max i n + 1) (fun j => if j = n then 1 else 0) hz
    (P.zero_base_valuation_arithmetic_laurent_series 0) (by omega) (by
      rw [mul_zero, add_zero, Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hn
        exact absurd (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩) hn)
  by_cases hi : i < n
  · rw [h.1 i hi, ite_eq_right (by omega)]
  · exact h.2 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

private theorem zero_index_eq_zero (hU : partial_sum_coefficient_recovery) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1)
    (i : ℤ) : P.basis_enum z i 0 = 0 :=
  (hU k F P z 0 0 (i + 1) (i + 1) (fun _ => 0) hz (P.zero_base_valuation_arithmetic_laurent_series 0) le_rfl
    (by simp)).1 i (lt_add_one i)

private theorem valuation_finitely_many_nonzero (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order) (P : valuation_subring_data_reduced_basis_valuation k F)
    {z : F} (hz : P.to_fin_conversion z = 1) (f : F) : ∃ m : ℤ, ∀ i < m, P.basis_enum z i f = 0 := by
  by_cases hf : f = 0
  · exact ⟨0, fun i _ => hf ▸ zero_index_eq_zero hU P hz i⟩
  · exact ⟨P.to_fin_conversion f, (hO k F P z f hz hf).1⟩

private theorem valuation_coeff_eq_laurent_coeff (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order) (P : valuation_subring_data_reduced_basis_valuation k F) {z : F}
    (hz : P.to_fin_conversion z = 1) {φ : F →ₐ[k] LaurentSeries k} (hφ : ∀ f, φ f = P.transition_sum_vanishes z f) (f : F)
    (i : ℤ) : P.basis_enum z i f = (φ f).coeff i := by
  obtain ⟨m, hm⟩ := valuation_finitely_many_nonzero hU hO P hz f
  have support_is_pwo : (Function.support fun i => P.basis_enum z i f).IsPWO := by
    refine Set.IsWF.isPWO (BddBelow.isWF ⟨m, fun j hj => ?_⟩)
    by_contra h
    exact hj (hm j (not_le.mp h))
  rw [hφ, valuation_subring_data_reduced_basis_valuation.transition_sum_vanishes, dite_eq_left support_is_pwo]

private theorem valuation_coeff_add_reduced_basis_valuation (hH : uniformizer_embedding_laurent) (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order) (P : valuation_subring_data_reduced_basis_valuation k F)
    {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ) (a b : F) :
    P.basis_enum z i (a + b) = P.basis_enum z i a + P.basis_enum z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [valuation_coeff_eq_laurent_coeff hU hO P hz hφ, map_add, HahnSeries.coeff_add]

private theorem valuation_coeff_sub (hH : uniformizer_embedding_laurent) (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order) (P : valuation_subring_data_reduced_basis_valuation k F)
    {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ) (a b : F) :
    P.basis_enum z i (a - b) = P.basis_enum z i a - P.basis_enum z i b := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [valuation_coeff_eq_laurent_coeff hU hO P hz hφ, map_sub, HahnSeries.coeff_sub]

private theorem valuation_coeff_smul (hH : uniformizer_embedding_laurent) (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order)
    (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (i : ℤ) (c : k) (a : F) :
    P.basis_enum z i (algebraMap k F c * a) = c * P.basis_enum z i a := by
  obtain ⟨φ, hφ, -⟩ := hH k F P z hz
  simp only [valuation_coeff_eq_laurent_coeff hU hO P hz hφ]
  rw [map_mul, AlgHom.commutes]
  rw [LaurentSeries.algebraMap_apply]
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

private theorem valuation_coeff_finset_sum (hH : uniformizer_embedding_laurent) (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order)
    (P : valuation_subring_data_reduced_basis_valuation k F) {z : F} (hz : P.to_fin_conversion z = 1) (s : Finset ℤ) (c : ℤ → k) (w : ℤ → F) (i : ℤ) :
    P.basis_enum z i (∑ j ∈ s, algebraMap k F (c j) * w j) = ∑ j ∈ s, c j * P.basis_enum z i (w j) := by
  induction s using Finset.induction_on with
  | empty => simp [zero_index_eq_zero hU P hz]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, valuation_coeff_add_reduced_basis_valuation hH hU hO P hz,
      valuation_coeff_smul hH hU hO P hz, ih]

private theorem valuation_neg_one_coeff_vanishes (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order) (P : valuation_subring_data_reduced_basis_valuation k F)
    {z : F} (hz : P.to_fin_conversion z = 1) {g : F} (hg : P.upper_tail_sup 0 g) : P.basis_enum z (-1) g = 0 := by
  by_cases hg0 : g = 0
  · rw [hg0]
    exact zero_index_eq_zero hU P hz (-1)
  · exact (hO k F P z g hz hg0).1 (-1) (by have := (P.iff_le_valuation hg0).mp hg; omega)

private theorem germ_derivative_in_set (hD : derivation_coefficient_formula_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z' : F} (hz' : P.to_fin_conversion z' = 1)
    {D' : Derivation k F F} (hD' : D' z' = 1) {f : F} (hf : f ∈ P.R) : D' f ∈ P.R :=
  (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).1.mpr
    (by rw [Derivation.coe_restrictScalars, hD']; exact P.R.one_mem) f hf

private theorem derivation_neg_one_coeff_zero (hU : partial_sum_coefficient_recovery) (hD : derivation_coefficient_formula_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F)
    {z' : F} (hz' : P.to_fin_conversion z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (y : F) :
    P.basis_enum z' (-1) (D' y) = 0 := by
  have h := (hD k F P z' (D'.restrictScalars ℤ) 0 hz' (fun c => by
      rw [Derivation.coe_restrictScalars, D'.map_algebraMap, Derivation.zero_apply,
        map_zero])).2 y (-1)
  simp only [Derivation.coe_restrictScalars, hD', Derivation.zero_apply,
    zero_add] at h
  rw [h]
  apply Finset.sum_eq_zero
  intro j _
  rw [← zpow_zero z', valuation_pow_eq_ite hU P hz']
  by_cases hj : j = 0
  · subst hj
    simp
  · simp [hj]

private theorem derivation_pow_coeff_zero (hU : partial_sum_coefficient_recovery) (hD : derivation_coefficient_formula_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F)
    {z' : F} (hz' : P.to_fin_conversion z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1) (z : F) {i : ℤ}
    (hi : i ≠ -1) : P.basis_enum z' (-1) (z ^ i * D' z) = 0 := by
  have : CharZero k := (inferInstance : alg_closed_char_zero_with_transcendental_ext k F).char_zero_k
  have kernel_nonzero : ((i + 1 : ℤ) : k) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have successor_nonzero : ((i + 1 : ℤ) : F) ≠ 0 := by
    rw [← map_intCast (algebraMap k F)]
    exact (map_ne_zero _).mpr kernel_nonzero
  have key : z ^ i * D' z = D' ((((i + 1 : ℤ) : k)⁻¹) • z ^ (i + 1)) := by
    rw [D'.map_smul, Derivation.leibniz_zpow, add_sub_cancel_right, Algebra.smul_def, map_inv₀,
      map_intCast, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ successor_nonzero, one_mul]
  rw [key]
  exact derivation_neg_one_coeff_zero hU hD P hz' hD' _

private theorem derivation_unit_coeff_one (hH : uniformizer_embedding_laurent) (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order)
    (hD : derivation_coefficient_formula_reduced_basis_valuation) (hM : valuation_multiplicative_reduced_basis_valuation) (h_integral : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z' u : F}
    (hz' : P.to_fin_conversion z' = 1) (hu0 : u ≠ 0) (hu : P.to_fin_conversion u = 0) {D' : Derivation k F F}
    (hD' : D' z' = 1) : P.basis_enum z' (-1) ((z' * u) ^ (-1 : ℤ) * D' (z' * u)) = 1 := by
  have norm_nonneg_z := unit_is_nonzero P hz'
  have h_u_in_r : u ∈ P.R := (h_integral k F P u).mpr (Or.inr hu.ge)
  have hdu : P.upper_tail_sup 0 (D' u) := (h_integral k F P _).mp (germ_derivative_in_set hD P hz' hD' h_u_in_r)
  have hiu : P.upper_tail_sup 0 u⁻¹ := Or.inr (by rw [P.valuation_inv_negates hM hu0, hu]; norm_num)
  have hreg : P.upper_tail_sup 0 (D' u * u⁻¹) := by
    have := P.field_valuation_mul hM hdu hiu
    rwa [zero_add] at this
  have heq : (z' * u) ^ (-1 : ℤ) * D' (z' * u) = z' ^ (-1 : ℤ) + D' u * u⁻¹ := by
    rw [Derivation.leibniz, hD', smul_eq_mul, smul_eq_mul, mul_one, zpow_neg_one, zpow_neg_one]
    field_simp
    ring
  rw [heq, valuation_coeff_add_reduced_basis_valuation hH hU hO P hz', valuation_pow_eq_ite hU P hz', ite_eq_left rfl,
    valuation_neg_one_coeff_vanishes hU hO P hz' hreg, add_zero]

private theorem valuation_change_of_uniformizer (hH : uniformizer_embedding_laurent) (hU : partial_sum_coefficient_recovery) (hO : coefficient_nonvanishing_at_order)
    (hD : derivation_coefficient_formula_reduced_basis_valuation) (hM : valuation_multiplicative_reduced_basis_valuation) (h_integral : valuation_ring_characterization_reduced_basis_valuation) (P : valuation_subring_data_reduced_basis_valuation k F) {z z' : F}
    (hz : P.to_fin_conversion z = 1) (hz' : P.to_fin_conversion z' = 1) {D' : Derivation k F F} (hD' : D' z' = 1)
    (g : F) : P.basis_enum z (-1) g = P.basis_enum z' (-1) (g * D' z) := by
  obtain ⟨m, hm⟩ := valuation_finitely_many_nonzero hU hO P hz g
  obtain ⟨m', h_one_le, m_le_neg_one⟩ : ∃ m' : ℤ, m' ≤ m ∧ m' ≤ -1 :=
    ⟨min m (-1), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨s, hs⟩ : ∃ s : F, s = ∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.basis_enum z i g) * z ^ i :=
    ⟨_, rfl⟩
  have eval2_homogeneous_scaling_compatible_embedding_lifting : ∀ i, P.basis_enum z i s = if i ∈ Finset.Ico m' 0 then P.basis_enum z i g else 0 := by
    intro i
    rw [hs, valuation_coeff_finset_sum hH hU hO P hz]
    simp only [valuation_pow_eq_ite hU P hz, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hh : P.upper_tail_sup 0 (g - s) := by
    by_cases h0 : g - s = 0
    · exact Or.inl h0
    right
    by_contra hlt
    push Not at hlt
    apply (hO k F P z (g - s) hz h0).2
    rw [valuation_coeff_sub hH hU hO P hz, eval2_homogeneous_scaling_compatible_embedding_lifting]
    by_cases hle : m' ≤ P.to_fin_conversion (g - s)
    · rw [ite_eq_left (Finset.mem_Ico.mpr ⟨hle, hlt⟩), sub_self]
    · rw [ite_eq_right (fun hmem => hle (Finset.mem_Ico.mp hmem).1), hm _ (by omega), sub_zero]
  have h_coord_2 : z ∈ P.R := (h_integral k F P z).mpr (Or.inr (by rw [hz]; norm_num))
  have hDz : P.upper_tail_sup 0 (D' z) := (h_integral k F P _).mp (germ_derivative_in_set hD P hz' hD' h_coord_2)
  have hreg : P.upper_tail_sup 0 ((g - s) * D' z) := by
    have := P.field_valuation_mul hM hh hDz
    rwa [zero_add] at this
  have log_height_bound : ∀ i, P.basis_enum z' (-1) (z ^ i * D' z) = if (-1 : ℤ) = i then 1 else 0 := by
    intro i
    by_cases hi : i = -1
    · subst hi
      rw [ite_eq_left rfl]
      have h_z_ne_zero_2 := unit_is_nonzero P hz'
      have norm_nonneg_z := unit_is_nonzero P hz
      have hu0 : z / z' ≠ 0 := div_ne_zero norm_nonneg_z h_z_ne_zero_2
      have hu : P.to_fin_conversion (z / z') = 0 := by rw [P.valuation_div_subtracts hM norm_nonneg_z h_z_ne_zero_2, hz, hz', sub_self]
      have hzu : z' * (z / z') = z := by field_simp
      have := derivation_unit_coeff_one hH hU hO hD hM h_integral P hz' hu0 hu hD'
      rwa [hzu] at this
    · rw [ite_eq_right (Ne.symm hi)]
      exact derivation_pow_coeff_zero hU hD P hz' hD' z hi
  have hR : g * D' z =
      (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.basis_enum z i g) * (z ^ i * D' z)) +
        (g - s) * D' z := by
    have hsum : (∑ i ∈ Finset.Ico m' 0, algebraMap k F (P.basis_enum z i g) * (z ^ i * D' z)) =
        s * D' z := by
      rw [hs, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [hsum]
    ring
  rw [hR, valuation_coeff_add_reduced_basis_valuation hH hU hO P hz', valuation_coeff_finset_sum hH hU hO P hz',
    valuation_neg_one_coeff_vanishes hU hO P hz' hreg, add_zero]
  simp only [log_height_bound, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_Ico.mpr ⟨m_le_neg_one, by norm_num⟩)]

theorem implication_chain_main_theorem : implication_chain_11_prop_c := by
  intro hH hU hO hD closed_under_d hFE hM _ hC h_integral _ k F _ _ _ _ Φ P z z' f hz hz'
  have hnc : ∀ c : k, z' ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.valuation_alt_zero_maps_to_zero] at hz'
      exact absurd hz' (by norm_num)
    · rw [hc, hC k F P c h0] at hz'
      exact absurd hz' (by norm_num)
  obtain ⟨D', hD'⟩ := hFE k F z' hnc
  have hΦ := closed_under_d k F D' Φ.D z' hD'
  have norm_nonneg_z : Φ.D z ≠ 0 := Φ.frame_derivative_nonzero_at_root_reduced_basis_valuation hC hFE closed_under_d P hz
  have hmul : Φ.D z = Φ.D z' * D' z := by
    conv_lhs => rw [hΦ]
    rw [Derivation.smul_apply, smul_eq_mul]
  have hDz : D' z ≠ 0 := by
    intro h
    apply norm_nonneg_z
    rw [hmul, h, mul_zero]
  rw [valuation_change_of_uniformizer hH hU hO hD hM h_integral P hz hz' hD' (f / Φ.D z), hmul,
    div_mul_eq_mul_div, mul_div_mul_right _ _ hDz]

end bounded_height_framework.reduced_basis_valuation
