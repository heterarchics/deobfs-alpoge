module
public import Proofs.weierstrass_torsion_height_bounds
public import Proofs.height_extension_invariance

@[expose] public section

namespace valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds

open diophantine_approximation_height_bounds Real Module NumberField
open scoped Classical

private lemma log_norm_bound_from_cubic {z w : ℂ} (hzw : w * 108 ^ 3 = z ^ 3) :
    Real.log (1 + ‖z‖) ≤ 5 + Real.log (max 1 ‖w‖) / 3 := by
  have hn : ‖w‖ * 108 ^ 3 = ‖z‖ ^ 3 := by
    have := congrArg norm hzw
    simpa [norm_mul, norm_pow] using this
  have norm_nonneg_z := norm_nonneg z
  set m := max 1 (‖z‖ / 108) with hm
  have h1 : 1 + ‖z‖ ≤ 109 * m := by
    have ha : 1 ≤ m := le_max_left _ _
    have hb : ‖z‖ / 108 ≤ m := le_max_right _ _
    rcases le_total ‖z‖ 108 with h | h
    · linarith
    · linarith
  have h3 : m ^ 3 = max 1 ‖w‖ := by
    rcases le_total ‖z‖ 108 with h | h
    · have hm' : m = 1 := max_eq_left (by rw [div_le_one (by norm_num)]; exact h)
      have hw : ‖w‖ ≤ 1 := by
        have : ‖z‖ ^ 3 ≤ 108 ^ 3 := pow_le_pow_left₀ norm_nonneg_z h 3
        nlinarith
      rw [hm', max_eq_left hw]
      norm_num
    · have hm' : m = ‖z‖ / 108 := max_eq_right (by rw [one_le_div (by norm_num)]; exact h)
      have hw : 1 ≤ ‖w‖ := by
        have : (108 : ℝ) ^ 3 ≤ ‖z‖ ^ 3 := pow_le_pow_left₀ (by norm_num) h 3
        nlinarith
      rw [hm', max_eq_right hw, div_pow, ← hn]
      field_simp
  have floor_log_pos : 0 < m := lt_of_lt_of_le one_pos (le_max_left _ _)
  have nonvanishing_log_representation : Real.log (1 + ‖z‖) ≤ Real.log 109 + Real.log m := by
    rw [← Real.log_mul (by norm_num) floor_log_pos.ne']
    exact Real.log_le_log (by positivity) h1
  have hlm : Real.log m = Real.log (max 1 ‖w‖) / 3 := by
    rw [← h3, Real.log_pow]
    push_cast
    ring
  have h_pow_ten : Real.log 109 ≤ 5 := by
    have log_109_le_log_128 : Real.log 109 ≤ Real.log (2 ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at log_109_le_log_128
    have := Real.log_two_lt_d9
    push_cast at log_109_le_log_128
    linarith
  linarith

private lemma rename_preserves_l1_coeff_sum {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (MvPolynomial.rename f Q).support, |((MvPolynomial.rename f Q).coeff m : ℝ)| =
      ∑ m ∈ Q.support, |(Q.coeff m : ℝ)| := by
  rw [MvPolynomial.support_rename_of_injective hf, Finset.sum_image]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.coeff_rename_mapDomain f hf]
  · intro x _ y _ hxy
    exact Finsupp.mapDomain_injective hf hxy

private lemma rename_increases_total_degree {σ τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (Q : MvPolynomial σ ℤ) : Q.totalDegree ≤ (MvPolynomial.rename f Q).totalDegree := by
  apply Finset.sup_le
  intro m hm
  have hmem : Finsupp.mapDomain f m ∈ (MvPolynomial.rename f Q).support := by
    rw [MvPolynomial.support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have := MvPolynomial.le_totalDegree hmem
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at this


private lemma log_height_eq_degree_times_height_weierstrass_torsion_height_bounds {F : Type} [Field F] [NumberField F] (x : F) :
    Height.logHeight₁ x = finrank ℚ F * ht x := by
  have : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht]
  field_simp

private lemma log_norm_bound_aeval_weierstrass (h_coeff_2 : field_embedding_height_bound) (h_intro_60 : multivariate_height_bound_weierstrass_torsion_height_bounds_3)
    (h_field_embedding : place_product_formulas) (auxiliary_inequality_main_result : bounded_height_torsion_coordinates) (p : ℕ) [Fact p.Prime]
    (L : IntermediateField ℚ hypothesis_bundle_discriminant_height_main) [NumberField L] (j : L) (Λ : PeriodPair)
    (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (hp : 3 ≤ p) (h_extra_58 : j_invariant_galois_condition L j Λ A)
    (ι : Type) (P : MvPolynomial ι ℤ) (val : ι → ℂ) (γ : L)
    (complex_sign_to_zmod2 : ∀ i, val i = Λ.g₂ / 2 ∨ ∃ (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p),
      val i = Λ.weierstrassP (sum_of_two_lattice_shifts Λ h a) ∨
        val i = Λ.derivWeierstrassP (sum_of_two_lattice_shifts Λ h a))
    (hγ : ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) = MvPolynomial.aeval val P) (h_diag_bound : γ ≠ 0) :
    -Real.log ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖ ≤
      finrank ℚ L * Real.log (∑ m ∈ P.support, |(P.coeff m : ℝ)|) +
        P.totalDegree * (finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3)) := by
  obtain ⟨M, _, c, β, h_extend_scalars_2, hc, hβ, hinf, hfin⟩ := auxiliary_inequality_main_result p L j Λ A hp h_extra_58
  choose b h_beta_lt_bound obtain_witness_2_2 using fun i => hβ (val i) (complex_sign_to_zmod2 i)
  obtain ⟨s, Q, rfl⟩ := MvPolynomial.exists_finset_rename P
  let _ : Algebra L M := (IntermediateField.inclusion h_extend_scalars_2).toRingHom.toAlgebra
  let φ : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hφ : Function.Injective φ := fun x y hxy => Subtype.ext (Subtype.ext hxy)
  let α : s → M := fun i => b i
  have hγ' : MvPolynomial.aeval α Q = algebraMap L M γ := by
    apply hφ
    rw [show φ (algebraMap L M γ) = ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) from rfl, hγ, MvPolynomial.aeval_rename,
      MvPolynomial.map_aeval, MvPolynomial.aeval_def,
      RingHom.ext_int (φ.comp (algebraMap ℤ M)) (algebraMap ℤ ℂ)]
    exact congrArg (fun f => MvPolynomial.eval₂Hom (algebraMap ℤ ℂ) f Q) (funext fun i => obtain_witness_2_2 i)
  have hc3 : c ^ 3 = algebraMap L M j := by
    apply hφ
    rw [map_pow, show φ (algebraMap L M j) = ((j : hypothesis_bundle_discriminant_height_main) : ℂ) from rfl,
      show φ c = ((c : hypothesis_bundle_discriminant_height_main) : ℂ) from rfl, hc]
    have hj := h_extra_58.2.1
    field_simp
    linear_combination -hj
  have level_dvd_m : (0 : ℝ) < finrank ℚ M := Nat.cast_pos.mpr Module.finrank_pos
  have hd : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  have h_card_mul_le : Height.logHeight₁ c = finrank ℚ M * ht j / 3 := by
    have := Height.logHeight₁_pow c 3
    rw [hc3, log_height_eq_degree_times_height_weierstrass_torsion_height_bounds, height_invariant_under_extension] at this
    push_cast at this
    linarith
  have hE := h_intro_60 M s α Q
  have hPl := h_field_embedding M s α c (2 * p) (10 ^ 16) (by omega) (by norm_num)
    (fun v i => by have := hinf (b i) (h_beta_lt_bound i) v; push_cast; exact this)
    (fun v i => hfin (b i) (h_beta_lt_bound i) v)
  rw [hγ', log_height_eq_degree_times_height_weierstrass_torsion_height_bounds, height_invariant_under_extension] at hE
  push_cast at hPl
  have pow_k_eq_16 : Real.log (10 ^ 16 : ℝ) ≤ 45 := by
    have h1 : Real.log (10 ^ 16 : ℝ) ≤ 64 * Real.log 2 := by
      calc Real.log (10 ^ 16 : ℝ) ≤ Real.log (2 ^ 64) := Real.log_le_log (by norm_num) (by norm_num)
        _ = 64 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith
  have h_approx_bound_12 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h2p : 0 ≤ Real.log (2 * p) := Real.log_nonneg (by norm_cast; omega)
  set K := 45 + 6 * Real.log (2 * p) + 2 * ht j / 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hα : Height.logHeight (fun i : Option s => i.elim 1 α) ≤ finrank ℚ M * K := by
    rw [h_card_mul_le] at hPl
    have exp_nilpotent_intertiner : (finrank ℚ M : ℝ) * K = finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
        2 * (finrank ℚ M * ht j / 3) := by
      rw [hK]
      ring
    calc _ ≤ finrank ℚ M * (Real.log (10 ^ 16) + 6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := hPl
      _ = finrank ℚ M * Real.log (10 ^ 16) + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by ring
      _ ≤ finrank ℚ M * 45 + finrank ℚ M * (6 * Real.log (2 * p)) +
          2 * (finrank ℚ M * ht j / 3) := by
            gcongr
      _ = _ := exp_nilpotent_intertiner.symm
  have total_degree_nonneg : (0 : ℝ) ≤ Q.totalDegree := Nat.cast_nonneg _
  have h_k_exists_2 : (finrank ℚ M : ℝ) * ht γ ≤ finrank ℚ M *
      (Real.log (∑ m ∈ Q.support, |(Q.coeff m : ℝ)|) + Q.totalDegree * K) := by
    nlinarith [mul_le_mul_of_nonneg_left hα total_degree_nonneg]
  have mul_le_cancel := le_of_mul_le_mul_left h_k_exists_2 level_dvd_m
  have h_continuous_3 : ((γ : hypothesis_bundle_discriminant_height_main) : ℂ) ≠ 0 := fun h0 => h_diag_bound (Subtype.ext (Subtype.ext h0))
  have hinv := h_coeff_2 L γ⁻¹
  rw [← log_height_eq_degree_times_height_weierstrass_torsion_height_bounds, Height.logHeight₁_inv, log_height_eq_degree_times_height_weierstrass_torsion_height_bounds] at hinv
  have hcoe : (((γ⁻¹ : L) : hypothesis_bundle_discriminant_height_main) : ℂ) = (((γ : L) : hypothesis_bundle_discriminant_height_main) : ℂ)⁻¹ := by
    push_cast
    rfl
  rw [hcoe, norm_inv] at hinv
  have ideal_restriction_norm_bound : -Real.log ‖((γ : hypothesis_bundle_discriminant_height_main) : ℂ)‖ ≤ finrank ℚ L * ht γ := by
    rw [← Real.log_inv]
    exact (Real.log_le_log (inv_pos.mpr (norm_pos_iff.mpr h_continuous_3)) (le_max_right _ _)).trans hinv
  rw [rename_preserves_l1_coeff_sum Subtype.val_injective]
  have total_coeff_degree : (Q.totalDegree : ℝ) ≤ (MvPolynomial.rename Subtype.val Q).totalDegree := by
    exact_mod_cast rename_increases_total_degree Subtype.val_injective Q
  nlinarith [mul_le_mul_of_nonneg_left mul_le_cancel hd.le, mul_le_mul_of_nonneg_right total_coeff_degree
    (mul_nonneg hd.le hK0)]

theorem main_conclusion_implication_unconditional : main_conclusion_implication_weierstrass_torsion_height_bounds := by
  intro h_coeff_2 h_intro_60 h_field_embedding auxiliary_inequality_main_result bounding_constant_existence_2 p _ L _ j Λ A l hp h_main_bound h_extra_58 hl
  have hd : (1 : ℝ) ≤ finrank ℚ L := Nat.one_le_cast.mpr Module.finrank_pos
  have h_approx_bound_12 : 0 ≤ ht j := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_log_le_pj : 0 ≤ Real.log p := Real.log_nonneg (by norm_cast; omega)
  have h_is_unit_diff : 0 ≤ (finrank ℚ L : ℝ) * ht j := mul_nonneg (by linarith) h_approx_bound_12
  have factorial_smul_divided_power : 0 ≤ (finrank ℚ L : ℝ) * Real.log p := mul_nonneg (by linarith) h_log_le_pj
  rw [loc_scale] at hl
  have hG : Real.log (1 + ‖Λ.g₂‖) ≤ 5 + finrank ℚ L * ht j / 3 := by
    have h1 := log_norm_bound_from_cubic h_extra_58.2.1
    have h2 := h_coeff_2 L j
    linarith
  obtain ⟨hs1, pfaffian_as_determinant_of_submatrix⟩ := bounding_constant_existence_2 Λ h_main_bound h_extra_58.1
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · have hpos : 0 < 1 + ‖Λ.g₂‖ := by positivity
    have h_pow_le_pow_8 : Real.log 20 ≤ 4 := by
      have h1 : Real.log 20 ≤ 5 * Real.log 2 := by
        calc Real.log 20 ≤ Real.log (2 ^ 5) := Real.log_le_log (by norm_num) (by norm_num)
          _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    calc ‖Λ.ω₁‖⁻¹ ≤ 20 * (1 + ‖Λ.g₂‖) ^ (1 / 4 : ℝ) := pfaffian_as_determinant_of_submatrix
      _ = Real.exp (Real.log 20 + Real.log (1 + ‖Λ.g₂‖) / 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.rpow_def_of_pos hpos]
        ring_nf
      _ ≤ Real.exp (l / 100) := Real.exp_le_exp.mpr (by nlinarith)
  · intro ι P val γ complex_sign_to_zmod2 hγ h_diag_bound
    have h := log_norm_bound_aeval_weierstrass h_coeff_2 h_intro_60 h_field_embedding auxiliary_inequality_main_result p L j Λ A hp h_extra_58 ι P val γ complex_sign_to_zmod2 hγ h_diag_bound
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have h_log_two_nonneg : Real.log (2 * p) = Real.log 2 + Real.log p := Real.log_mul (by norm_num) hp0
    have h2 := Real.log_two_lt_d9
    have hK : finrank ℚ L * (45 + 6 * Real.log (2 * p) + 2 * ht j / 3) ≤ l / 10 := by
      rw [h_log_two_nonneg, hl]
      nlinarith
    have total_coeff_degree : (0 : ℝ) ≤ P.totalDegree := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hK total_coeff_degree]

end valuation_height_bounds_4.main_result_and_hypothesis_chain.weierstrass_torsion_height_bounds
