module
public import Proofs.hecke_operator_q_series

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

private lemma sigma_fixpoint_on_upper_triangular_set (a b d : ℝ) (block_sign_matrix : 0 ≤ a * d) (c : ℂ) :
    σ (upper_triangular_gl2_matrix a b d) c = c := by
  unfold upper_triangular_gl2_matrix
  split_ifs with h
  · simp [σ]
  · have hpos : 0 < a * d := lt_of_le_of_ne block_sign_matrix (Ne.symm h)
    simp [σ, Matrix.det_fin_two, hpos]

private lemma sigma_sl2_real_trivial (g : SL(2, ℤ)) (c : ℂ) : σ (g : GL (Fin 2) ℝ) c = c := by
  simp [σ]

private lemma operator_additive_in_functions (M h l : ℕ) (g : SL(2, ℤ)) (G H : ℍ → ℂ) :
    hecke_operator_sum M h l g (G + H) = hecke_operator_sum M h l g G + hecke_operator_sum M h l g H := by
  unfold hecke_operator_sum
  simp only [SlashAction.add_slash, Finset.sum_add_distrib]
  split_ifs <;> abel

private lemma operator_sends_zero_to_zero (M h l : ℕ) (g : SL(2, ℤ)) : hecke_operator_sum M h l g 0 = 0 := by
  unfold hecke_operator_sum
  simp [SlashAction.zero_slash]

private lemma operator_homogeneous (M h l : ℕ) (g : SL(2, ℤ)) (c : ℂ) (G : ℍ → ℂ) :
    hecke_operator_sum M h l g (c • G) = c • hecke_operator_sum M h l g G := by
  unfold hecke_operator_sum
  have h1 : ∀ j : ℕ, σ (upper_triangular_gl2_matrix 1 ((h * j : ℕ) : ℝ) l) c = c := fun j ↦
    sigma_fixpoint_on_upper_triangular_set _ _ _ (by positivity) c
  have h2 : σ ((g : GL (Fin 2) ℝ) * upper_triangular_gl2_matrix l 0 1) c = c := by
    rw [σ_mul, sigma_fixpoint_on_upper_triangular_set _ _ _ (by positivity), sigma_sl2_real_trivial]
  simp only [ModularForm.smul_slash, h1, h2, Finset.smul_sum, smul_add]
  split_ifs <;> simp

private lemma operator_finite_sum {ι : Type*} (M h l : ℕ) (g : SL(2, ℤ)) (s : Finset ι)
    (G : ι → ℍ → ℂ) :
    hecke_operator_sum M h l g (∑ i ∈ s, G i) = ∑ i ∈ s, hecke_operator_sum M h l g (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [operator_sends_zero_to_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, operator_additive_in_functions, ih]

private lemma operator_independent_of_g_in_gamma0 {M h l : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) :
    hecke_operator_sum M h l g F = hecke_operator_sum M h l 1 F := by
  unfold hecke_operator_sum
  congr 1
  split_ifs
  · rfl
  · rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF g hg]
    simp

private lemma cusp_form_gamma0_invariant_valuation_height_bounds_5_2 {M : ℕ} (f : CuspForm (Gamma0 M) 2) :
    ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
  intro γ hγ
  rw [ModularForm.SL_slash]
  exact SlashInvariantForm.slash_action_eqn f _ ⟨γ, hγ, rfl⟩

private lemma cusp_form_q_expansion_converges {N : ℕ} (f : CuspForm (Gamma0 N) 2) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 f).coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (f τ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 N : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ModularForm.hasSum_qExpansion f one_pos h1 τ

private lemma hecke_operator_on_cusp_form (computable_expression : q_series_coefficient_uniqueness) {M h l : ℕ} {e : ℤ} (a : ℕ → ℤ)
    (f : CuspForm (Gamma0 M) 2) (hf : coeffs_match_qexpansion f a) (hl : l.Prime) (hlh : ¬ l ∣ h)
    (hrec : ∀ n, a (l * n) = e * a n - if l ∣ n ∧ ¬ l ∣ M then l * a (n / l) else 0) :
    hecke_operator_sum M h l 1 f = (e : ℂ) • (f : ℍ → ℂ) := by
  have hf' : ∀ n : ℕ, (qExpansion 1 f).coeff n = (a n : ℂ) := hf
  have hsum : ∀ τ : ℍ,
      HasSum (fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) (f τ) := by
    intro τ
    simpa [hf'] using cusp_form_q_expansion_converges f τ
  funext τ
  refine (computable_expression.1 M h l f (fun n ↦ (a n : ℂ)) hl hlh hsum τ).unique ?_
  convert (hsum τ).mul_left (e : ℂ) using 1
  funext n
  rw [hrec n]
  split_ifs <;> push_cast <;> ring

private lemma sl2z_coe_matrix_entry (g : SL(2, ℤ)) (i j : Fin 2) :
    (g : GL (Fin 2) ℝ) i j = (g i j : ℝ) := by
  simp

private lemma sl2z_coe_pow (g : SL(2, ℤ)) (k : ℕ) :
    ((g ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) = (g : GL (Fin 2) ℝ) ^ k :=
  map_pow (Matrix.SpecialLinearGroup.mapGL ℝ) g k

private lemma eisenstein_power_mul (n k : ℕ) : lower_unipotent_matrix_valuation_height_bounds_5_3 n ^ k = lower_unipotent_matrix_valuation_height_bounds_5_3 (n * k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lower_unipotent_matrix_valuation_height_bounds_5_3]
  | succ k ih =>
    rw [pow_succ, ih]
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [lower_unipotent_matrix_valuation_height_bounds_5_3, Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma gamma0_contains_upper_right (M : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) = upperRightHom (1 : ℝ) := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  rw [Subgroup.mem_strictPeriods_iff] at h1
  exact Subgroup.mem_map.1 h1

private lemma gamma0_conjugation_upper_right {M h r : ℕ} (hh : h ≠ 0) (hM : M = h ^ 2 * r) (N : ℕ) :
    ∃ γ ∈ Gamma0 M, (γ : GL (Fin 2) ℝ) * upperRightHom ((h : ℝ)⁻¹) ^ N =
      upperRightHom ((h : ℝ)⁻¹) ^ N * ((lower_unipotent_matrix_valuation_height_bounds_5_3 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  have det_bound_divisibility : Matrix.det !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ), 1 - N * h * r] =
      1 := by
    simp [Matrix.det_fin_two, hM]
    ring
  obtain ⟨γ, hγ⟩ : ∃ γ : SL(2, ℤ),
      (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![1 + (N : ℤ) * h * r, -((N : ℤ) ^ 2 * r); (M : ℤ),
        1 - N * h * r] := ⟨⟨_, det_bound_divisibility⟩, rfl⟩
  refine ⟨γ, Gamma0_mem.2 (by simp [hγ]), ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
  ext i j
  simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, sl2z_coe_matrix_entry, upperRightHom_apply]
  fin_cases i <;> fin_cases j <;> simp [lower_unipotent_matrix_valuation_height_bounds_5_3, hM, hγ] <;> field_simp <;> ring

private lemma slash_action_left_gamma0_invariant {M : ℕ} {F : ℍ → ℂ} (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (X : GL (Fin 2) ℝ) :
    F ∣[(2 : ℤ)] ((γ : GL (Fin 2) ℝ) * X) = F ∣[(2 : ℤ)] X := by
  rw [SlashAction.slash_mul, ← ModularForm.SL_slash, hF γ hγ]

private lemma slash_action_periodic_reduction {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) (N K : ℕ) :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N % h) *
        (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ (K % h)) := by
  obtain ⟨r, hr⟩ := hM
  have h_approx_cond_2 : (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ h =
      ((lower_unipotent_matrix_valuation_height_bounds_5_3 M : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← sl2z_coe_pow, eisenstein_power_mul]
    congr 2
    rw [hr, pow_two, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]
    ring_nf
  have u_degree_bound : upperRightHom ((h : ℝ)⁻¹) ^ h = upperRightHom (1 : ℝ) := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast hh)]
  obtain ⟨h_gamma0_contains, h_tendsto_nhds, gamma0_contains⟩ := gamma0_contains_upper_right M
  have hN : ∀ N q K : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (N + h * q) *
      (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ K) = F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N q K
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show N + h * (q + 1) = h + (N + h * q) by ring, pow_add, mul_assoc, u_degree_bound, ← gamma0_contains,
        slash_action_left_gamma0_invariant hF h_tendsto_nhds, ih]
  have hK : ∀ N K q : ℕ, F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N *
      (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ (K + h * q)) = F ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ N * (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ K) := by
    intro N K q
    induction q with
    | zero => simp
    | succ q ih =>
      obtain ⟨γ, hγ, gamma_factorization⟩ := gamma0_conjugation_upper_right hh hr N
      rw [show K + h * (q + 1) = h + (K + h * q) by ring, pow_add, ← mul_assoc, h_approx_cond_2, ← gamma_factorization,
        mul_assoc, slash_action_left_gamma0_invariant hF hγ, ih]
  conv_lhs => rw [← Nat.mod_add_div N h, ← Nat.mod_add_div K h]
  rw [hN, hK]

private lemma slash_invariant_under_mod_h_congruence {M h : ℕ} (hh : h ≠ 0) (hM : h ^ 2 ∣ M) {F : ℍ → ℂ}
    (hF : ∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) {N N' K K' : ℕ} (hN : (N : ZMod h) = N')
    (hK : (K : ZMod h) = K') :
    F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N * (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ K) =
      F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ N' *
        (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ K') := by
  rw [slash_action_periodic_reduction hh hM hF N K, slash_action_periodic_reduction hh hM hF N' K',
    (ZMod.natCast_eq_natCast_iff' N N' h).1 hN, (ZMod.natCast_eq_natCast_iff' K K' h).1 hK]

private lemma upper_right_hom_power_formula (h N : ℕ) :
    upperRightHom ((h : ℝ)⁻¹) ^ N = upperRightHom ((N : ℝ) / h) := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, div_eq_mul_inv]

private lemma sigma_trivial_on_upper_right_times_T (h M N K : ℕ) (c : ℂ) :
    σ (upperRightHom ((h : ℝ)⁻¹) ^ N * (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ K) c = c := by
  rw [← AddChar.map_nsmul_eq_pow, ← sl2z_coe_pow, σ_mul, sigma_sl2_real_trivial]
  simp [σ, Matrix.det_fin_two]

theorem modular_forms_main_implication_theorem : modular_forms_main_implication := by
  intro computable_expression h_degree_bound_11 h_intro_7 height_with_unity_prepended a M h l _ e t hM obtain_last_component h_pos_zero_two hl hlh hrec n
  obtain ⟨f, hf⟩ := h_pos_zero_two
  have hh : h ≠ 0 := NeZero.ne h
  have h_infimum : h ^ 2 ∣ M := (pow_dvd_pow h (by norm_num)).trans obtain_last_component
  have hcop : Nat.Coprime l h := (Nat.Prime.coprime_iff_not_dvd hl).2 hlh
  set lie_subalgebra_from_embedding : (ZMod h)ˣ := ZMod.unitOfCoprime l hcop
  have subalgebra_coe_eq : (lie_subalgebra_from_embedding : ZMod h) = (l : ZMod h) := ZMod.coe_unitOfCoprime l hcop
  set l' : ℕ := ((lie_subalgebra_from_embedding⁻¹ : (ZMod h)ˣ) : ZMod h).val
  have zmod_cast_eq : (l' : ZMod h) = ((lie_subalgebra_from_embedding⁻¹ : (ZMod h)ˣ) : ZMod h) := ZMod.natCast_zmod_val _
  have hll' : l * l' ≡ 1 [MOD h] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [zmod_cast_eq, ← subalgebra_coe_eq, Units.mul_inv]
  obtain ⟨g, hg, h_threshold_le_t⟩ := h_degree_bound_11 M h l l' hM obtain_last_component hl hlh hll'
  have hF := cusp_form_gamma0_invariant_valuation_height_bounds_5_2 f
  have eigenvalue_lower_bound : hecke_operator_sum M h l g f = (e : ℂ) • (f : ℍ → ℂ) :=
    (operator_independent_of_g_in_gamma0 hg hF).trans (hecke_operator_on_cusp_form computable_expression a f hf hl hlh hrec)
  have reduce_polynomial_identity_to_S : ∀ j k : ZMod h, hecke_operator_sum M h l g ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((h : ℝ)⁻¹) ^ j.val * (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ k.val)) =
      (e : ℂ) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * lie_subalgebra_from_embedding).val *
        (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ (k * ((lie_subalgebra_from_embedding⁻¹ : (ZMod h)ˣ) : ZMod h)).val)) := by
    intro j k
    rw [h_threshold_le_t f hF, eigenvalue_lower_bound, ModularForm.smul_slash, sigma_trivial_on_upper_right_times_T]
    congr 1
    refine slash_invariant_under_mod_h_congruence hh h_infimum hF ?_ ?_
    · push_cast
      simp [subalgebra_coe_eq]
    · push_cast
      simp [zmod_cast_eq]
  have htp : twisted_residue_class_cusp_form a M h t = ∑ x : (ZMod h)ˣ, ∑ k : ZMod h, ∑ j : ZMod h,
      (((h : ℂ)⁻¹ * ZMod.stdAddChar (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k))) *
        ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(j * (x : ZMod h))))) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j.val *
        (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) : GL (Fin 2) ℝ) ^ k.val)) := by
    unfold twisted_residue_class_cusp_form
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h_intro_7 M h f a x hM hf]
    simp only [ModularForm.SL_smul_slash, SlashAction.sum_slash, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [ModularForm.SL_slash, sl2z_coe_pow, SlashAction.slash_mul, upper_right_hom_power_formula]
  have hT : hecke_operator_sum M h l g (twisted_residue_class_cusp_form a M h t) = (e : ℂ) • twisted_residue_class_cusp_form a M h t := by
    rw [htp]
    simp only [operator_finite_sum, operator_homogeneous, reduce_polynomial_identity_to_S, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.mulLeft lie_subalgebra_from_embedding⁻¹) _ _ fun x ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight lie_subalgebra_from_embedding⁻¹) _ _ fun k ↦ ?_
    refine Fintype.sum_equiv (Units.mulRight lie_subalgebra_from_embedding) _ _ fun j ↦ ?_
    simp only [Equiv.coe_mulLeft, Units.mulRight_apply]
    congr 1
    have e1 : -(t * (((lie_subalgebra_from_embedding⁻¹ * x)⁻¹ : (ZMod h)ˣ) : ZMod h) * (k * ((lie_subalgebra_from_embedding⁻¹ : (ZMod h)ˣ) : ZMod h))) =
        -(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k) := by
      rw [mul_inv_rev, inv_inv, Units.val_mul]
      linear_combination (-(t * ((x⁻¹ : (ZMod h)ˣ) : ZMod h) * k)) * lie_subalgebra_from_embedding.mul_inv
    have e2 : -(j * (lie_subalgebra_from_embedding : ZMod h) * ((lie_subalgebra_from_embedding⁻¹ * x : (ZMod h)ˣ) : ZMod h)) = -(j * (x : ZMod h)) := by
      rw [Units.val_mul]
      linear_combination (-(j * (x : ZMod h))) * lie_subalgebra_from_embedding.mul_inv
    rw [e1, e2]
    ring
  obtain ⟨G, hG⟩ := (height_with_unity_prepended a M h hM obtain_last_component ⟨f, hf⟩).2 t
  have h_inv_decomposition : ∀ γ ∈ Gamma0 M, twisted_residue_class_cusp_form a M h t ∣[(2 : ℤ)] γ = twisted_residue_class_cusp_form a M h t := by
    rw [← hG]
    exact cusp_form_gamma0_invariant_valuation_height_bounds_5_2 G
  have analytic_approx : hecke_operator_sum M h l 1 (twisted_residue_class_cusp_form a M h t) = (e : ℂ) • twisted_residue_class_cusp_form a M h t :=
    (operator_independent_of_g_in_gamma0 hg h_inv_decomposition).symm.trans hT
  have h_sum_eq : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ (qExpansion 1 (twisted_residue_class_cusp_form a M h t)).coeff m *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (twisted_residue_class_cusp_form a M h t τ) := by
    intro τ
    have := cusp_form_q_expansion_converges G τ
    rwa [hG] at this
  have h1 := computable_expression.1 M h l _ (fun m ↦ (qExpansion 1 (twisted_residue_class_cusp_form a M h t)).coeff m) hl hlh h_sum_eq
  have h2 : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((e : ℂ) * (qExpansion 1 (twisted_residue_class_cusp_form a M h t)).coeff m) *
      Function.Periodic.qParam 1 (τ : ℂ) ^ m) (hecke_operator_sum M h l 1 (twisted_residue_class_cusp_form a M h t) τ) := by
    intro τ
    rw [analytic_approx]
    simpa [mul_assoc] using (h_sum_eq τ).mul_left (e : ℂ)
  have hcd := congrFun (computable_expression.2 _ _ _ h1 h2) n
  linear_combination hcd

end valuation_height_bounds_4
