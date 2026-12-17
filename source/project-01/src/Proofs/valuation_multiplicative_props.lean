module
public import Proofs.adelic_height_formula

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module

section l_function_analytic

variable {L : Type} [Field L] [NumberField L]

private theorem normalized_valuation_mul (w : HeightOneSpectrum (𝓞 L)) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valuation_log_gaussian_theta_transformations w (x * y) = valuation_log_gaussian_theta_transformations w x + valuation_log_gaussian_theta_transformations w y := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem weight_zpow (w : HeightOneSpectrum (𝓞 L)) (x : L) (n : ℤ) :
    valuation_log_gaussian_theta_transformations w (x ^ n) = n * valuation_log_gaussian_theta_transformations w x := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem weight_inv (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    valuation_log_gaussian_theta_transformations w x⁻¹ = -valuation_log_gaussian_theta_transformations w x := by
  unfold valuation_log_gaussian_theta_transformations
  rw [map_inv₀, WithZero.log_inv]

private theorem pos_valuation_iff_strictly_small (w : HeightOneSpectrum (𝓞 L)) {x : L} (hx : x ≠ 0) :
    0 < valuation_log_gaussian_theta_transformations w x ↔ w.valuation L x < 1 := by
  unfold valuation_log_gaussian_theta_transformations
  rw [neg_pos, WithZero.log_lt_iff_lt_exp ((Valuation.ne_zero_iff _).2 hx), WithZero.exp_zero]

private theorem abs_norm_nonzero_gaussian_theta_transformations (w : HeightOneSpectrum (𝓞 L)) :
    (Ideal.absNorm w.asIdeal : L) ≠ 0 :=
  Nat.cast_ne_zero.2 fun h => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

private theorem abs_norm_weight_positive (w : HeightOneSpectrum (𝓞 L)) :
    0 < valuation_log_gaussian_theta_transformations w (Ideal.absNorm w.asIdeal : L) := by
  rw [pos_valuation_iff_strictly_small w (abs_norm_nonzero_gaussian_theta_transformations w), ← map_natCast (algebraMap (𝓞 L) L)]
  exact (w.valuation_lt_one_iff_mem (K := L) _).2 (Ideal.absNorm_mem w.asIdeal)

variable {L' : Type} [Field L'] [NumberField L'] [Algebra L L']
  {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')}

private theorem compatible_valuation_pos_equiv (h : compatible_valuations w w') {x : L} (hx : x ≠ 0) :
    0 < valuation_log_gaussian_theta_transformations w' (algebraMap L L' x) ↔ 0 < valuation_log_gaussian_theta_transformations w x := by
  rw [pos_valuation_iff_strictly_small _ ((map_ne_zero _).2 hx), pos_valuation_iff_strictly_small _ hx, h]

private theorem compatible_valuation_zero_preserved (h : compatible_valuations w w') {x : L} (hx : x ≠ 0)
    (h0 : valuation_log_gaussian_theta_transformations w x = 0) : valuation_log_gaussian_theta_transformations w' (algebraMap L L' x) = 0 := by
  rcases lt_trichotomy (valuation_log_gaussian_theta_transformations w' (algebraMap L L' x)) 0 with hlt | heq | hgt
  · have hinv : 0 < valuation_log_gaussian_theta_transformations w' (algebraMap L L' x⁻¹) := by
      rw [map_inv₀, weight_inv]
      omega
    rw [compatible_valuation_pos_equiv h (inv_ne_zero hx), weight_inv] at hinv
    omega
  · exact heq
  · rw [compatible_valuation_pos_equiv h hx] at hgt
    omega

private theorem compatible_valuation_cross_product (h : compatible_valuations w w') {x N : L} (hx : x ≠ 0)
    (hN : N ≠ 0) :
    valuation_log_gaussian_theta_transformations w' (algebraMap L L' x) * valuation_log_gaussian_theta_transformations w N =
      valuation_log_gaussian_theta_transformations w x * valuation_log_gaussian_theta_transformations w' (algebraMap L L' N) := by
  have hx' : algebraMap L L' x ≠ 0 := (map_ne_zero _).2 hx
  have hN' : algebraMap L L' N ≠ 0 := (map_ne_zero _).2 hN
  have hy : x ^ valuation_log_gaussian_theta_transformations w N * N ^ (-valuation_log_gaussian_theta_transformations w x) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hx) (zpow_ne_zero _ hN)
  have h0 : valuation_log_gaussian_theta_transformations w (x ^ valuation_log_gaussian_theta_transformations w N * N ^ (-valuation_log_gaussian_theta_transformations w x)) = 0 := by
    rw [normalized_valuation_mul w (zpow_ne_zero _ hx) (zpow_ne_zero _ hN), weight_zpow, weight_zpow]
    ring
  have h1 := compatible_valuation_zero_preserved (L' := L') h hy h0
  rw [map_mul, map_zpow₀, map_zpow₀, normalized_valuation_mul w' (zpow_ne_zero _ hx') (zpow_ne_zero _ hN'),
    weight_zpow, weight_zpow] at h1
  linear_combination h1

private theorem relative_valuation_multiplicative {x y : L'} (hx : x ≠ 0) (hy : y ≠ 0) :
    local_height_contribution_gaussian_theta_transformations w w' (x * y) = local_height_contribution_gaussian_theta_transformations w w' x + local_height_contribution_gaussian_theta_transformations w w' y := by
  unfold local_height_contribution_gaussian_theta_transformations
  rw [normalized_valuation_mul w' hx hy]
  push_cast
  ring

private theorem relative_valuation_formula (h : compatible_valuations w w') {c : L} (hc : c ≠ 0) :
    local_height_contribution_gaussian_theta_transformations w w' (algebraMap L L' c) =
      -((valuation_log_gaussian_theta_transformations w c : ℝ) * Real.log (Ideal.absNorm w.asIdeal)) := by
  have hN := abs_norm_nonzero_gaussian_theta_transformations w
  have h_diag_im_lower_bound : 0 < valuation_log_gaussian_theta_transformations w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) :=
    (compatible_valuation_pos_equiv h hN).2 (abs_norm_weight_positive w)
  have key : (valuation_log_gaussian_theta_transformations w' (algebraMap L L' c) : ℝ) * valuation_log_gaussian_theta_transformations w (Ideal.absNorm w.asIdeal : L) =
      valuation_log_gaussian_theta_transformations w c * valuation_log_gaussian_theta_transformations w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) := by
    exact_mod_cast compatible_valuation_cross_product h hc hN
  have kernel_nonzero : (valuation_log_gaussian_theta_transformations w' (algebraMap L L' (Ideal.absNorm w.asIdeal : L)) : ℝ) ≠ 0 := by
    exact_mod_cast h_diag_im_lower_bound.ne'
  unfold local_height_contribution_gaussian_theta_transformations
  rw [key, mul_div_assoc, div_self kernel_nonzero, mul_one, neg_mul]

end l_function_analytic

private theorem valuation_smul_equiv {g : ℕ} {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    (O : ValuationSubring K') {b : K'} (hb : b ≠ 0) (x : K') (ω : ⋀[K']^g Ω[K'⁄L']) :
    kaehler_form_in_subring O x (b • ω) ↔ kaehler_form_in_subring O (x * b⁻¹) ω := by
  constructor
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    calc ω = b⁻¹ • (b • ω) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
      _ = _ := by rw [hω, smul_smul, mul_comm]
  · rintro ⟨n, a, u, ha, hω⟩
    refine ⟨n, a, u, ha, ?_⟩
    rw [hω, smul_smul, mul_comm x, ← mul_assoc, mul_inv_cancel₀ hb, one_mul]

private theorem smul_height_one_spectrum_shift (hF : smul_finite_val_scaling) {g : ℕ} {L K : Type} [Field L] [NumberField L]
    [Field K] [Algebra L K] (m : transcendence_basis_data_gaussian_theta_transformations L K g) {c : L} (hc : c ≠ 0)
    (w : HeightOneSpectrum (𝓞 L)) {L' K' : Type} [Field L'] [NumberField L'] [Algebra L L']
    [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K') :
    (m.smul c hc).height_value_set w w' O =
      (fun t => t + local_height_contribution_gaussian_theta_transformations w w' (algebraMap L L' c)) '' m.height_value_set w w' O := by
  have group_convolution_form := hF g L K m c hc L' K'
  have ha : algebraMap L L' c ≠ 0 := (map_ne_zero _).2 hc
  have hb : algebraMap L K' c = algebraMap L' K' (algebraMap L L' c) :=
    IsScalarTower.algebraMap_apply L L' K' c
  have corollary_Q : algebraMap L' K' (algebraMap L L' c) ≠ 0 := (map_ne_zero _).2 ha
  ext t
  simp only [transcendence_basis_data_gaussian_theta_transformations.height_value_set, Set.mem_ofPred_eq, Set.mem_image]
  rw [group_convolution_form, hb]
  constructor
  · rintro ⟨c', hc', h_det_bound, rfl⟩
    have h_constant_bound : c' * (algebraMap L L' c)⁻¹ ≠ 0 := mul_ne_zero hc' (inv_ne_zero ha)
    refine ⟨local_height_contribution_gaussian_theta_transformations w w' (c' * (algebraMap L L' c)⁻¹), ⟨_, h_constant_bound, ?_, rfl⟩, ?_⟩
    · rw [valuation_smul_equiv O corollary_Q] at h_det_bound
      rwa [map_mul, map_inv₀]
    · rw [← relative_valuation_multiplicative h_constant_bound ha, inv_mul_cancel_right₀ ha]
  · rintro ⟨s, ⟨c'', h_constant_bound, h_det_bound, rfl⟩, rfl⟩
    refine ⟨c'' * algebraMap L L' c, mul_ne_zero h_constant_bound ha, ?_, (relative_valuation_multiplicative h_constant_bound ha).symm⟩
    rw [valuation_smul_equiv O corollary_Q, map_mul, mul_inv_cancel_right₀ corollary_Q]
    exact h_det_bound

private def ereal_add_real_equiv (r : ℝ) : EReal ≃o EReal where
  toFun x := x + r
  invFun x := x - r
  left_inv _ := EReal.add_sub_cancel_right
  right_inv _ := EReal.sub_add_cancel
  map_rel_iff' := (EReal.addLECancellable_coe r).add_le_add_iff_right

private theorem ereal_add_real_equiv_apply (r : ℝ) (x : EReal) : ereal_add_real_equiv r x = x + r := rfl

theorem smul_finite_val_scaling_implies_shift : prop_imp_smul_scaling_to_shift := by
  intro hF g L K _ _ _ _ m c hc w
  rw [← ereal_add_real_equiv_apply]
  unfold transcendence_basis_data_gaussian_theta_transformations.global_height_at_place
  simp only [OrderIso.map_iInf, OrderIso.map_iSup]
  refine iInf_congr fun L' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun K' => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun w' =>
    iInf_congr fun _ => iInf_congr fun _ => iInf_congr fun hw => iSup_congr fun O =>
    iSup_congr fun _ => iSup_congr fun _ => ?_
  rw [smul_height_one_spectrum_shift hF m hc w w' O, relative_valuation_formula hw hc, OrderIso.map_sInf,
    ← sInf_image, Set.image_image, Set.image_image]
  congr 1

end bounded_height_framework_2.gaussian_theta_transformations
