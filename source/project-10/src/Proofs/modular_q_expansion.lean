module
public import Proofs.newform_cusp_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

private def periodic_modular_bounded (F : ℍ → ℂ) : Prop :=
  Function.Periodic (F ∘ ofComplex) 1 ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ IsBoundedAtImInfty F

private lemma periodic_modular_bounded.add {F G : ℍ → ℂ} (hF : periodic_modular_bounded F) (hG : periodic_modular_bounded G) :
    periodic_modular_bounded (F + G) :=
  ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, hF.2.2.add hG.2.2⟩

private lemma periodic_modular_bounded.periodic_modular_bounded_smul {F : ℍ → ℂ} (c : ℂ) (hF : periodic_modular_bounded F) :
    periodic_modular_bounded (c • F) := by
  refine ⟨fun z ↦ ?_, hF.2.1.const_smul c, hF.2.2.const_smul_left c⟩
  simpa using congrArg (c * ·) (hF.1 z)

private lemma periodic_modular_bounded.finsum_x {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, periodic_modular_bounded (F i)) : periodic_modular_bounded (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ ↦ rfl, mdifferentiable_const, zero_form_isBoundedAtImInfty⟩
  | insert i t hi IH =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i t)).add
      (IH fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

private lemma periodic_modular_bounded.q_expansion_converges {F : ℍ → ℂ} (hF : periodic_modular_bounded F) (τ : ℍ) :
    HasSum (fun n ↦ (qExpansion 1 F).coeff n * Function.Periodic.qParam 1 τ ^ n) (F τ) := by
  simpa [smul_eq_mul] using τ.hasSum_qExpansion one_pos hF.1 hF.2.1 hF.2.2

private lemma periodic_modular_bounded.q_expansion_coeff_unique {F : ℍ → ℂ} {c : ℕ → ℂ} (hF : periodic_modular_bounded F)
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ c n * Function.Periodic.qParam 1 τ ^ n) (F τ)) (n : ℕ) :
    (qExpansion 1 F).coeff n = c n := by
  let G : C(ℍ, ℂ) := ⟨F, hF.2.1.continuous⟩
  exact (UpperHalfPlane.qExpansion_coeff_unique (f := G) one_pos
    (analyticAt_cuspFunction_zero one_pos hF.1 hF.2.1 hF.2.2)
    (fun τ ↦ by simpa [G, smul_eq_mul] using hc τ) n).symm

private lemma periodic_modular_bounded.ext {F G : ℍ → ℂ} (hF : periodic_modular_bounded F) (hG : periodic_modular_bounded G)
    (h : ∀ n, (qExpansion 1 F).coeff n = (qExpansion 1 G).coeff n) : F = G := by
  funext τ
  exact (hF.q_expansion_converges τ).unique (by simpa [h] using hG.q_expansion_converges τ)

private lemma periodic_modular_bounded.q_expansion_linear_combination {ι : Type*} (s : Finset ι) (w : ι → ℂ) {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ s, periodic_modular_bounded (F i)) (n : ℕ) :
    (qExpansion 1 (∑ i ∈ s, w i • F i)).coeff n = ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n := by
  refine periodic_modular_bounded.q_expansion_coeff_unique (c := fun n ↦ ∑ i ∈ s, w i * (qExpansion 1 (F i)).coeff n)
    (periodic_modular_bounded.finsum_x s fun i hi ↦ (hF i hi).periodic_modular_bounded_smul (w i)) (fun τ ↦ ?_) n
  have := hasSum_sum fun i hi ↦ ((hF i hi).q_expansion_converges τ).mul_left (w i)
  simpa [Finset.sum_apply, Finset.sum_mul, mul_assoc] using this

private lemma cusp_form_weight2_is_periodic_modular_bounded {M : ℕ} (f : CuspForm (Gamma0 M) 2) : periodic_modular_bounded f := by
  have h1 : (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  have : Fact (IsCusp OnePoint.infty (Gamma0 M : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos h1⟩
  exact ⟨SlashInvariantFormClass.periodic_comp_ofComplex f h1, ModularFormClass.holo f,
    ModularFormClass.bdd_at_infty f⟩

private lemma arithmetic_progression_q_series {M h : ℕ} {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : coeffs_match_qexpansion f a) (x : ZMod h) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ (if (n : ZMod h) = x then (a n : ℂ) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (residue_class_q_series a h x τ) := by
  have hs : Summable fun n : ℕ ↦ (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n := by
    have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
    simpa [hc] using ((cusp_form_weight2_is_periodic_modular_bounded f).q_expansion_converges τ).summable
  have hi := hs.indicator {n : ℕ | (n : ZMod h) = x}
  have he : ({n : ℕ | (n : ZMod h) = x}.indicator fun n : ℕ ↦
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n) = fun n : ℕ ↦
      (if (n : ZMod h) = x then (a n : ℂ) else 0) * Function.Periodic.qParam 1 τ ^ n := by
    funext n
    by_cases hn : (n : ZMod h) = x <;> simp [Set.indicator, hn]
  rw [he] at hi
  convert hi.hasSum using 1
  unfold residue_class_q_series
  congr 1
  funext n
  split_ifs <;> simp

private lemma eisenstein_power_mul (c k : ℕ) : lower_unipotent_matrix_valuation_height_bounds_5_3 c ^ k = lower_unipotent_matrix_valuation_height_bounds_5_3 (k * c) := by
  induction k with
  | zero => rw [pow_zero]; ext i j; fin_cases i <;> fin_cases j <;> simp [lower_unipotent_matrix_valuation_height_bounds_5_3]
  | succ k ih =>
    rw [pow_succ, ih]
    refine Subtype.ext ?_
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [lower_unipotent_matrix_valuation_height_bounds_5_3, Matrix.SpecialLinearGroup.coe_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_mul]

private lemma mapGL_coe_entries (γ : SL(2, ℤ)) (i j : Fin 2) :
    (Matrix.SpecialLinearGroup.mapGL ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) i j =
      (((γ : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℝ) :=
  rfl

private lemma slash_action_commutation {M : ℕ} (f : CuspForm (Gamma0 M) 2) (g X : GL (Fin 2) ℝ)
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M)
    (h : Matrix.SpecialLinearGroup.mapGL ℝ γ * g = g * X) :
    (f : ℍ → ℂ) ∣[(2 : ℤ)] (g * X) = (f : ℍ → ℂ) ∣[(2 : ℤ)] g := by
  rw [← h, SlashAction.slash_mul,
    SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)]

private lemma exists_SL2Z_of_det_one (a b c d : ℤ) (h : a * d - b * c = 1) :
    ∃ γ : SL(2, ℤ), (γ : Matrix (Fin 2) (Fin 2) ℤ) = !![a, b; c, d] :=
  ⟨⟨!![a, b; c, d], by simp [Matrix.det_fin_two, h]⟩, rfl⟩

private lemma upper_triangular_matrix_form_valuation_height_bounds_5_3 (c : ℕ) :
    (lower_unipotent_matrix_valuation_height_bounds_5_3 c : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (c : ℤ), 1] :=
  rfl

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma Gamma0_conjugation_identity (h m k i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ *
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (lower_unipotent_matrix_valuation_height_bounds_5_3 (k * (h ^ 2 * m)))) =
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (lower_unipotent_matrix_valuation_height_bounds_5_3 (k * (h ^ 2 * m)))) *
        upperRightHom 1 := by
  obtain ⟨γ, hγ⟩ := exists_SL2Z_of_det_one
    (1 - (k * (h ^ 2 * m) : ℤ) - (k * (h ^ 2 * m) : ℤ) * (i * k * h * m))
    ((1 + (i * k * h * m : ℤ)) ^ 2) (-(k * (h ^ 2 * m) : ℤ) ^ 2)
    (1 + (k * (h ^ 2 * m) : ℤ) + (k * (h ^ 2 * m) : ℤ) * (i * k * h * m)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨-(k ^ 2 * h * m : ℤ), by simp; ring⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_entries, hγ,
      upper_triangular_matrix_form_valuation_height_bounds_5_3, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma exists_gamma_conjugating_upper_right_hom (h m i : ℕ) (hh : h ≠ 0) :
    ∃ γ ∈ Gamma0 (h ^ 3 * m), mapGL ℝ γ * upperRightHom ((i : ℝ) / h) =
      upperRightHom ((i : ℝ) / h) * mapGL ℝ (lower_unipotent_matrix_valuation_height_bounds_5_3 (h ^ 3 * m)) := by
  obtain ⟨γ, hγ⟩ := exists_SL2Z_of_det_one (1 + (i * h ^ 2 * m : ℤ)) (-(i ^ 2 * h * m : ℤ))
    (h ^ 3 * m : ℤ) (1 - (i * h ^ 2 * m : ℤ)) (by ring)
  refine ⟨γ, Gamma0_mem.mpr ((CharP.intCast_eq_zero_iff (ZMod _) _ _).mpr ?_), ?_⟩
  · rw [hγ]
    exact ⟨1, by simp⟩
  · have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    refine Units.ext ?_
    ext a b
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, mapGL_coe_entries, hγ,
      upper_triangular_matrix_form_valuation_height_bounds_5_3, upperRightHom_apply]
    fin_cases a <;> fin_cases b <;> simp <;> field_simp <;> ring

private lemma slash_action_factors_through_mapGL (F : ℍ → ℂ) (γ : SL(2, ℤ)) :
    F ∣[(2 : ℤ)] γ = F ∣[(2 : ℤ)] Matrix.SpecialLinearGroup.mapGL ℝ γ :=
  rfl

private lemma upper_right_hom_slash_action_is_additive_shift (F : ℍ → ℂ) (s : ℝ) (τ : ℍ) :
    (F ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom s) τ = F (s +ᵥ τ) := by
  have : Matrix.GeneralLinearGroup.upperRightHom s • τ = s +ᵥ τ := by
    ext
    simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  rw [ModularForm.slash_apply, this]
  simp [σ, denom, Matrix.GeneralLinearGroup.val_det_apply]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma upper_right_hom_times_gamma_sends_infinity_to_cusp (N : ℕ) [NeZero N] (r : ℚ) (γ : SL(2, ℤ)) :
    IsCusp ((upperRightHom (r : ℝ) * mapGL ℝ γ) • OnePoint.infty)
      (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff]
  refine ⟨(upperRightHom r * mapGL ℚ γ) • OnePoint.infty, ?_⟩
  rw [← Rat.coe_castHom, OnePoint.map_smul, OnePoint.map_infty, map_mul]
  congr 2
  · refine Units.ext ?_
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  · rw [← (Rat.castHom ℝ).algebraMap_toAlgebra, map_mapGL]

open Matrix.GeneralLinearGroup Matrix.SpecialLinearGroup in
private lemma cusp_form_slash_by_conjugated_translation {h m : ℕ} (hh : h ≠ 0) (hm : m ≠ 0)
    (f : CuspForm (Gamma0 (h ^ 3 * m)) 2) (k i : ℕ) :
    periodic_modular_bounded ((f : ℍ → ℂ) ∣[(2 : ℤ)]
      (upperRightHom ((i : ℝ) / h) * mapGL ℝ (lower_unipotent_matrix_valuation_height_bounds_5_3 (k * (h ^ 2 * m))))) := by
  have : NeZero (h ^ 3 * m) := ⟨by positivity⟩
  refine ⟨UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_,
    (ModularFormClass.holo f).slash 2 _, ?_⟩
  · obtain ⟨γ, hγ, hconj⟩ := Gamma0_conjugation_identity h m k i hh
    refine (upper_right_hom_slash_action_is_additive_shift _ 1 τ).symm.trans ?_
    rw [← SlashAction.slash_mul, slash_action_commutation f _ _ γ hγ hconj]
  · have hc := upper_right_hom_times_gamma_sends_infinity_to_cusp (h ^ 3 * m) ((i : ℚ) / h) (lower_unipotent_matrix_valuation_height_bounds_5_3 (k * (h ^ 2 * m)))
    push_cast at hc
    exact ((CuspFormClass.zero_at_cusps f hc) _ rfl).isBoundedAtImInfty

private lemma qParam_shift_addChar {h : ℕ} [NeZero h] (j : ZMod h) (τ : ℍ) (n : ℕ) :
    Function.Periodic.qParam 1 (((j.val : ℝ) / h +ᵥ τ : ℍ) : ℂ) ^ n =
      Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j) := by
  have hj : ((n : ZMod h) * j) = (((n * j.val : ℕ) : ℤ) : ZMod h) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  rw [hj, ZMod.stdAddChar_coe, Function.Periodic.qParam, Function.Periodic.qParam,
    UpperHalfPlane.coe_vadd, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private lemma fourier_coefficient_via_discrete_fourier_transform {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : coeffs_match_qexpansion f a) (x : ZMod h) :
    residue_class_q_series a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) •
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] Matrix.GeneralLinearGroup.upperRightHom ((j.val : ℝ) / h)) := by
  funext τ
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne h
  refine (arithmetic_progression_q_series hf x τ).unique ?_
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, upper_right_hom_slash_action_is_additive_shift]
  have H : ∀ j : ZMod h, HasSum (fun n : ℕ ↦ ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)))
      (ZMod.stdAddChar (-(x * j)) * f ((j.val : ℝ) / h +ᵥ τ)) := by
    intro j
    refine HasSum.mul_left _ ?_
    convert (cusp_form_weight2_is_periodic_modular_bounded f).q_expansion_converges ((j.val : ℝ) / h +ᵥ τ) using 1
    funext n
    rw [hf n, qParam_shift_addChar, mul_assoc]
  convert (hasSum_sum fun j _ ↦ H j).mul_left (h : ℂ)⁻¹ using 1
  funext n
  have key : ∑ j : ZMod h, ZMod.stdAddChar (-(x * j)) *
      ((a n : ℂ) * Function.Periodic.qParam 1 τ ^ n * ZMod.stdAddChar ((n : ZMod h) * j)) =
      (a n : ℂ) * Function.Periodic.qParam 1 τ ^ n *
        ∑ j : ZMod h, ZMod.stdAddChar (j * ((n : ZMod h) - x)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show j * ((n : ZMod h) - x) = -(x * j) + (n : ZMod h) * j by ring,
      AddChar.map_add_eq_mul]
    ring
  rw [key, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar h), ZMod.card]
  by_cases hn : (n : ZMod h) = x
  · simp [hn]
    field_simp
  · simp [hn, sub_eq_zero]

private lemma h_cubed_m_div_h_eq_h_squared_m {h : ℕ} (m : ℕ) (hh : h ≠ 0) : h ^ 3 * m / h = h ^ 2 * m := by
  rw [show h ^ 3 * m = h * (h ^ 2 * m) by ring, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hh)]

private lemma fourier_coefficient_slash_by_power {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : coeffs_match_qexpansion f a) (x : ZMod h) (k : ℕ) :
    periodic_modular_bounded (residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k)) := by
  obtain ⟨m, rfl⟩ := hh
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := NeZero.ne h
  have hm : m ≠ 0 := by rintro rfl; simp at hM
  rw [h_cubed_m_div_h_eq_h_squared_m m height_bound_with_discriminant_height_and_lattice_definitions, eisenstein_power_mul, fourier_coefficient_via_discrete_fourier_transform hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  refine periodic_modular_bounded.periodic_modular_bounded_smul _ (periodic_modular_bounded.finsum_x _ fun j _ ↦ ?_)
  rw [ModularForm.SL_smul_slash, slash_action_factors_through_mapGL, ← SlashAction.slash_mul]
  exact periodic_modular_bounded.periodic_modular_bounded_smul _ (cusp_form_slash_by_conjugated_translation height_bound_with_discriminant_height_and_lattice_definitions hm f k j.val)

private lemma fourier_coefficient_slash_by_pow_h_is_identity {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : coeffs_match_qexpansion f a) (x : ZMod h) :
    residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ h) = residue_class_q_series a h x := by
  obtain ⟨m, rfl⟩ := hh
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := NeZero.ne h
  rw [h_cubed_m_div_h_eq_h_squared_m m height_bound_with_discriminant_height_and_lattice_definitions, eisenstein_power_mul, fourier_coefficient_via_discrete_fourier_transform hf, ModularForm.SL_smul_slash,
    SlashAction.sum_slash]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ModularForm.SL_smul_slash, slash_action_factors_through_mapGL, ← SlashAction.slash_mul]
  obtain ⟨γ, hγ, hconj⟩ := exists_gamma_conjugating_upper_right_hom h m j.val height_bound_with_discriminant_height_and_lattice_definitions
  rw [show h * (h ^ 2 * m) = h ^ 3 * m by ring, slash_action_commutation f _ _ γ hγ hconj]

private lemma coefficients_vanish_at_prime_multiples (cone_satisfaction : Hecke_eigenvalue_not_divides_level) (hsq : supersingular_eigenvalue_level_bound)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M p : ℕ} (hE : hecke_recurrence W a)
    (hL : is_newform_level a M) (hp : p.Prime) (hp2 : p ^ 2 ∣ M) (n : ℕ) : a (p * n) = 0 := by
  obtain ⟨-, -, trunc_error_bound_2⟩ := hE
  by_cases hΔ : (p : ℤ) ∣ W.Δ
  · have hrel : ∀ n, a (p * n) = hasse_count W p * a n := fun n ↦ by
      rw [trunc_error_bound_2 p n hp]; simp [bad_reduction_indicator, hΔ]
    by_cases he : hasse_count W p = 0
    · rw [hrel, he, zero_mul]
    · exact absurd hp2 (hsq a M p (hasse_count W p) hp hL he hrel)
  · have hrel : ∀ n, a (p * n) = hasse_count W p * a n -
        if p ∣ n then (p : ℤ) * a (n / p) else 0 := fun n ↦ by
      rw [trunc_error_bound_2 p n hp]; simp [bad_reduction_indicator, hΔ]
    exact absurd (dvd_trans (dvd_pow_self p two_ne_zero) hp2)
      (cone_satisfaction a M p (hasse_count W p) hp hL hrel)

private lemma Hecke_recurrence_for_coefficients (cone_satisfaction : Hecke_eigenvalue_not_divides_level) (hdvd : fourier_coefficient_divisibility)
    {W : WeierstrassCurve ℤ} {a : ℕ → ℤ} {M : ℕ} (hE : hecke_recurrence W a)
    (hL : is_newform_level a M) (l : ℕ) (hl : l.Prime) (n : ℕ) :
    a (l * n) = hasse_count W l * a n - if l ∣ n ∧ ¬ l ∣ M then (l : ℤ) * a (n / l) else 0 := by
  obtain ⟨-, imaginary_part_inequality, trunc_error_bound_2⟩ := hE
  obtain ⟨f, hf⟩ := hL.2.1
  by_cases hΔ : (l : ℤ) ∣ W.Δ
  · have w_bound : l ∣ M := hdvd M l f a (hasse_count W l) hl hf (by rw [imaginary_part_inequality]; exact one_ne_zero)
      fun n ↦ by rw [trunc_error_bound_2 l n hl]; simp [bad_reduction_indicator, hΔ]
    rw [trunc_error_bound_2 l n hl]; simp [bad_reduction_indicator, hΔ, w_bound]
  · have w_bound : ¬ l ∣ M := cone_satisfaction a M l (hasse_count W l) hl hL
      fun n ↦ by rw [trunc_error_bound_2 l n hl]; simp [bad_reduction_indicator, hΔ]
    rw [trunc_error_bound_2 l n hl]; simp [bad_reduction_indicator, hΔ, w_bound]

private lemma uniqueness_of_Hecke_sequences {p M : ℕ} (hp : p.Prime) (e : ℕ → ℤ) {b d : ℕ → ℂ}
    (corollary_Q : b 0 = 0) (moller_character_formula : d 0 = 0) (uniform_height_bound_for_large_k : ∀ n, b (p * n) = 0) (factorial_smul_divided_power : ∀ n, d (p * n) = 0)
    (hb : ∀ l, l.Prime → l ≠ p → ∀ n,
      b (l * n) = e l * b n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * b (n / l) else 0)
    (hd : ∀ l, l.Prime → l ≠ p → ∀ n,
      d (l * n) = e l * d n - if l ∣ n ∧ ¬ l ∣ M then (l : ℂ) * d (n / l) else 0)
    (h1 : b 1 = d 1) : b = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 2 with hn | hn
    · interval_cases n
      · rw [corollary_Q, moller_character_formula]
      · exact h1
    · by_cases hpn : p ∣ n
      · obtain ⟨m, rfl⟩ := hpn
        rw [uniform_height_bound_for_large_k, factorial_smul_divided_power]
      · obtain ⟨l, hl, hln⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
        have ring_equiv_mul_div_identity : l ≠ p := by rintro rfl; exact hpn hln
        obtain ⟨m, rfl⟩ := hln
        have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
        have hml : m < l * m := by have := hl.two_le; nlinarith
        rw [hb l hl ring_equiv_mul_div_identity m, hd l hl ring_equiv_mul_div_identity m, ih m hml]
        split_ifs
        · rw [ih (m / l) (lt_of_le_of_lt (Nat.div_le_self _ _) hml)]
        · rfl

private noncomputable def cusp_form_construction_from_fourier_coefficients (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x y : ZMod h) : ℍ → ℂ :=
  ∑ k : ZMod h, ((h : ℂ)⁻¹ * ZMod.stdAddChar (-(y * k))) •
    residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k.val)

private lemma sum_over_y_recovers_fourier_coefficient (a : ℕ → ℤ) (M h : ℕ) [NeZero h] (x : ZMod h) :
    ∑ y : ZMod h, cusp_form_construction_from_fourier_coefficients a M h x y = residue_class_q_series a h x := by
  have hc (k : ZMod h) := AddChar.sum_mulShift (-k) (ZMod.isPrimitive_stdAddChar h)
  simp only [cusp_form_construction_from_fourier_coefficients, mul_neg, neg_eq_zero, ZMod.card] at hc ⊢
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Finset.mul_sum, hc]
  rw [Finset.sum_eq_single (0 : ZMod h) (fun k _ hk ↦ by simp [hk]) (by simp)]
  simp [Nat.cast_ne_zero.mpr (NeZero.ne h)]

private lemma slash_by_periodic_mod_h {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : coeffs_match_qexpansion f a) (x : ZMod h) (j : ℕ) :
    residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ j) =
      residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ (j % h)) := by
  conv_lhs => rw [← Nat.div_add_mod j h, pow_add, pow_mul, SlashAction.slash_mul]
  congr 1
  induction j / h with
  | zero => simp
  | succ n ih => rw [pow_succ, SlashAction.slash_mul, ih, fourier_coefficient_slash_by_pow_h_is_identity hM hh hf]

private lemma cusp_form_slash_divisor_action {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2}
    {a : ℕ → ℤ} (hM : 1 ≤ M) (hh : h ^ 3 ∣ M) (hf : coeffs_match_qexpansion f a) (x y : ZMod h) :
    cusp_form_construction_from_fourier_coefficients a M h x y ∣[(2 : ℤ)] lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) =
      ZMod.stdAddChar y • cusp_form_construction_from_fourier_coefficients a M h x y := by
  have complex_sign_to_zmod2 (k : ZMod h) : (residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ k.val)) ∣[(2 : ℤ)]
      lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) = residue_class_q_series a h x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / h) ^ (k + 1).val) := by
    rw [← SlashAction.slash_mul, ← pow_succ, slash_by_periodic_mod_h hM hh hf x (k.val + 1),
      ← ZMod.val_natCast]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp only [cusp_form_construction_from_fourier_coefficients, SlashAction.sum_slash, ModularForm.SL_smul_slash, complex_sign_to_zmod2, Finset.smul_sum,
    smul_smul]
  conv_lhs => rw [← (Equiv.subRight (1 : ZMod h)).sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.subRight_apply, sub_add_cancel]
  rw [show -(y * (j - 1)) = y + -(y * j) by ring, AddChar.map_add_eq_mul, mul_left_comm]

private lemma not_dvd_p_is_unit {p α n : ℕ} (hp : p.Prime) (hn : ¬ p ∣ n) :
    IsUnit (n : ZMod (p ^ α)) :=
  (ZMod.isUnit_iff_coprime _ _).mpr
    (Nat.Coprime.pow_right α (Nat.coprime_comm.mp ((hp.coprime_iff_not_dvd).mpr hn)))

private lemma nonunit_in_zmod_pow_prime_divides {p α n : ℕ} (hp : p.Prime) (hα : 1 ≤ α) (hn : p ∣ n) :
    ¬ IsUnit (n : ZMod (p ^ α)) := fun hu ↦ by
  have hc : Nat.Coprime n p :=
    ((ZMod.isUnit_iff_coprime _ _).mp hu).coprime_dvd_right (dvd_pow_self p (by omega))
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hn dvd_rfl))

private lemma gauss_sum_vanishes_nonunit {a : ℕ → ℤ} {p α : ℕ} (hp : p.Prime)
    (ha : ∀ n, a (p * n) = 0) {x : ZMod (p ^ α)} (hx : ¬ IsUnit x) :
    residue_class_q_series a (p ^ α) x = 0 := by
  funext τ
  simp only [residue_class_q_series, Pi.zero_apply]
  refine (tsum_congr fun n ↦ ?_).trans tsum_zero
  split_ifs with hn
  · obtain ⟨m, rfl⟩ : p ∣ n := not_not.mp fun hpn ↦ hx (hn ▸ not_dvd_p_is_unit hp hpn)
    simp [ha m]
  · rfl

private lemma cusp_form_sum_over_zmod_h {M h : ℕ} [NeZero h] {f : CuspForm (Gamma0 M) 2} {a : ℕ → ℤ}
    (hf : coeffs_match_qexpansion f a) : ∑ x : ZMod h, residue_class_q_series a h x = (f : ℍ → ℂ) := by
  funext τ
  rw [Finset.sum_apply]
  refine (hasSum_sum fun x _ ↦ arithmetic_progression_q_series hf x τ).unique ?_
  have hc : ∀ n, (qExpansion 1 f).coeff n = a n := hf
  convert (cusp_form_weight2_is_periodic_modular_bounded f).q_expansion_converges τ using 2 with n
  rw [← Finset.sum_mul, Finset.sum_ite_eq, hc]
  simp

private lemma slash_action_power {F : ℍ → ℂ} {γ : SL(2, ℤ)} {z : ℂ}
    (h : F ∣[(2 : ℤ)] γ = z • F) (n : ℕ) : F ∣[(2 : ℤ)] (γ ^ n) = z ^ n • F := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, SlashAction.slash_mul, ih, ModularForm.SL_smul_slash, h, smul_smul, pow_succ]

theorem main_chain_to_weierstrass_scalar_applied : main_chain_to_weierstrass_scalar := by
  intro h_witness_2 h_intro_24 cone_satisfaction hsq hdvd h_divisibility_7 h_s_upper_bound W a M p α _ _ hE hL hp hα hh
  have hpq : p ∣ p ^ α := dvd_pow_self p (by omega)
  have q_in_span_2 : p ^ α ∣ M := dvd_trans (dvd_pow_self _ three_ne_zero) hh
  have h_mem_filter_snd : p ∣ M := dvd_trans hpq q_in_span_2
  have hM : 1 ≤ M := hL.1
  obtain ⟨f, hf⟩ := hL.2.1
  have hap : ∀ n, a (p * n) = 0 := coefficients_vanish_at_prime_multiples cone_satisfaction hsq hE hL hp
    (dvd_trans (pow_dvd_pow_of_dvd hpq 2) (dvd_trans (pow_dvd_pow _ (by norm_num)) hh))
  have hR := fourier_coefficient_slash_by_power hM hh hf
  have r_nonneg (x : ZMod (p ^ α)) : periodic_modular_bounded (residue_class_q_series a (p ^ α) x) := by simpa using hR x 0
  have hS (x y : ZMod (p ^ α)) : periodic_modular_bounded (cusp_form_construction_from_fourier_coefficients a M (p ^ α) x y) :=
    periodic_modular_bounded.finsum_x _ fun k _ ↦ (hR x k.val).periodic_modular_bounded_smul _
  obtain ⟨hsupp, -⟩ := h_witness_2 a M (p ^ α) hM hh ⟨f, hf⟩
  have nonempty_set (x y : ZMod (p ^ α)) (n : ℕ) (hn : (n : ZMod (p ^ α)) ≠ x) :
      (qExpansion 1 (cusp_form_construction_from_fourier_coefficients a M (p ^ α) x y)).coeff n = 0 := by
    rw [cusp_form_construction_from_fourier_coefficients, periodic_modular_bounded.q_expansion_linear_combination _ _ fun k _ ↦ hR x k.val]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [hsupp x k.val n hn, mul_zero]
  have hT (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (twisted_residue_class_cusp_form a M (p ^ α) t)).coeff n =
      ∑ x : (ZMod (p ^ α))ˣ, (qExpansion 1 (cusp_form_construction_from_fourier_coefficients a M (p ^ α) x
        (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)))).coeff n := by
    have := periodic_modular_bounded.q_expansion_linear_combination Finset.univ (fun _ ↦ (1 : ℂ)) (F := fun x : (ZMod (p ^ α))ˣ ↦
      cusp_form_construction_from_fourier_coefficients a M (p ^ α) x (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))) (fun x _ ↦ hS _ _) n
    simp only [one_smul, one_mul] at this
    rw [← this]
    simp only [twisted_residue_class_cusp_form, cusp_form_construction_from_fourier_coefficients, mul_assoc]
  have h_mem_filter (t : ZMod (p ^ α)) (n : ℕ) (hn : ¬ IsUnit (n : ZMod (p ^ α))) :
      (qExpansion 1 (twisted_residue_class_cusp_form a M (p ^ α) t)).coeff n = 0 := by
    rw [hT]
    exact Finset.sum_eq_zero fun x _ ↦ nonempty_set _ _ n fun h ↦ hn (h ▸ x.isUnit)
  have hmul (t : ZMod (p ^ α)) (n : ℕ) : (qExpansion 1 (twisted_residue_class_cusp_form a M (p ^ α) t)).coeff n =
      (qExpansion 1 (twisted_residue_class_cusp_form a M (p ^ α) t)).coeff 1 * a n := by
    refine congrFun (uniqueness_of_Hecke_sequences (M := M) hp (fun l ↦ hasse_count W l)
      (b := fun n ↦ (qExpansion 1 (twisted_residue_class_cusp_form a M (p ^ α) t)).coeff n)
      (d := fun n ↦ (qExpansion 1 (twisted_residue_class_cusp_form a M (p ^ α) t)).coeff 1 * a n)
      (h_mem_filter t 0 (nonunit_in_zmod_pow_prime_divides hp hα (dvd_zero p))) (by simp [hE.1])
      (fun n ↦ h_mem_filter t _ (nonunit_in_zmod_pow_prime_divides hp hα (dvd_mul_right p n))) (fun n ↦ by simp [hap n])
      (fun l hl ring_equiv_mul_div_identity n ↦ h_intro_24 a M (p ^ α) l (hasse_count W l) t hM hh ⟨f, hf⟩ hl
        (fun hd ↦ ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq hl hp).mp (hl.dvd_of_dvd_pow hd)))
        (Hecke_recurrence_for_coefficients cone_satisfaction hdvd hE hL l hl) n)
      (fun l hl _ n ↦ ?_) (by simp [hE.2.1])) n
    rw [Hecke_recurrence_for_coefficients cone_satisfaction hdvd hE hL l hl n]
    split_ifs <;> push_cast <;> ring
  set c : ZMod (p ^ α) → ℂ := fun t ↦ (qExpansion 1 (twisted_residue_class_cusp_form a M (p ^ α) t)).coeff 1
  have v_le_bound_expr (x : (ZMod (p ^ α))ˣ) (y : ZMod (p ^ α)) :
      cusp_form_construction_from_fourier_coefficients a M (p ^ α) x y = c (y * x) • residue_class_q_series a (p ^ α) x := by
    refine periodic_modular_bounded.ext (hS _ _) ((r_nonneg _).periodic_modular_bounded_smul _) fun n ↦ ?_
    rw [periodic_modular_bounded.q_expansion_coeff_unique ((r_nonneg _).periodic_modular_bounded_smul (c (y * x)))
      (c := fun n ↦ c (y * x) * ((if (n : ZMod (p ^ α)) = x then (a n : ℂ) else 0))) (fun τ ↦ by
        simpa [mul_assoc] using (arithmetic_progression_q_series hf (x : ZMod (p ^ α)) τ).mul_left (c (y * x)))]
    by_cases hn : (n : ZMod (p ^ α)) = x
    · have := hT (y * x) n
      rw [Finset.sum_eq_single x
        (fun z _ hzx ↦ nonempty_set _ _ n fun h ↦ hzx (Units.ext (h.symm.trans hn))) (by simp),
        Units.mul_inv_cancel_right] at this
      rw [← this, hmul, ite_eq_left_of_eq_true _ _ (eq_true hn)]
    · rw [nonempty_set _ _ n hn, ite_eq_right_of_eq_false _ _ (eq_false hn), mul_zero]
  have eigenvalue_lower_bound (x : (ZMod (p ^ α))ˣ) (t : ZMod (p ^ α)) (ht : c t ≠ 0) :
      residue_class_q_series a (p ^ α) x ∣[(2 : ℤ)] lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p ^ α) =
        ZMod.stdAddChar (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _)) • residue_class_q_series a (p ^ α) x := by
    have h1 := cusp_form_slash_divisor_action hM hh hf (x : ZMod (p ^ α)) (t * ((x⁻¹ : (ZMod (p ^ α))ˣ) : ZMod _))
    rw [v_le_bound_expr x, Units.inv_mul_cancel_right, ModularForm.SL_smul_slash, smul_comm] at h1
    exact smul_right_injective _ ht h1
  have hR1 : residue_class_q_series a (p ^ α) 1 ≠ 0 := fun h0 ↦ by
    have e1 := periodic_modular_bounded.q_expansion_coeff_unique (r_nonneg 1) (fun τ ↦ arithmetic_progression_q_series hf 1 τ) 1
    rw [periodic_modular_bounded.q_expansion_coeff_unique (r_nonneg 1) (c := fun _ ↦ 0) (fun τ ↦ by simp [h0, hasSum_zero]) 1] at e1
    simp [hE.2.1] at e1
  have hsum : ∑ y, c y = 1 := by
    have h1 := sum_over_y_recovers_fourier_coefficient a M (p ^ α) 1
    simp only [fun y ↦ (by simpa using v_le_bound_expr 1 y : cusp_form_construction_from_fourier_coefficients a M (p ^ α) 1 y =
      c y • residue_class_q_series a (p    ^ α) 1), ← Finset.sum_smul] at h1
    have h3 : ((∑ y, c y) - 1) • residue_class_q_series a (p ^ α) 1 = 0 := by
      rw [sub_smul, h1, one_smul, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_right hR1)
  obtain ⟨t0, -, height_of_finite_family_nonneg⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hsum]; exact one_ne_zero)
  by_cases hu : IsUnit t0
  · exact ⟨hu.unit, by simpa using eigenvalue_lower_bound 1 t0 height_of_finite_family_nonneg⟩
  exfalso
  obtain ⟨w, hw⟩ : p ∣ t0.val := not_not.mp fun hpn ↦
    hu (ZMod.natCast_zmod_val t0 ▸ not_dvd_p_is_unit hp hpn)
  have hz : ((p ^ α / p : ℕ) : ZMod (p ^ α)) * t0 = 0 := by
    rw [← ZMod.natCast_zmod_val t0, hw, ← Nat.cast_mul, ← mul_assoc,
      Nat.div_mul_cancel hpq, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hfix (x : ZMod (p ^ α)) :
      residue_class_q_series a (p ^ α) x ∣[(2 : ℤ)] (lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p ^ α) ^ (p ^ α / p)) =
        residue_class_q_series a (p ^ α) x := by
    by_cases hx : IsUnit x
    · obtain ⟨u, rfl⟩ := hx
      rw [slash_action_power (eigenvalue_lower_bound u t0 height_of_finite_family_nonneg), ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
        ← mul_assoc, hz, zero_mul, AddChar.map_zero_eq_one, one_smul]
    · simp [gauss_sum_vanishes_nonunit hp hap hx]
  have house_pow_le_pow_house : lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p ^ α) ^ (p ^ α / p) = lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p) := by
    rw [eisenstein_power_mul]
    congr 1
    obtain ⟨m, hm⟩ := q_in_span_2
    obtain ⟨r, hr⟩ := hpq
    rw [hm, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne _)), hr,
      Nat.mul_div_cancel_left _ hp.pos, mul_assoc, Nat.mul_div_cancel_left _ hp.pos, mul_comm]
  have hfv : (f : ℍ → ℂ) ∣[(2 : ℤ)] lower_unipotent_matrix_valuation_height_bounds_5_3 (M / p) = f := by
    rw [← cusp_form_sum_over_zmod_h (h := p ^ α) hf, ← house_pow_le_pow_house, SlashAction.sum_slash]
    exact Finset.sum_congr rfl fun x _ ↦ hfix x
  let S : Subgroup SL(2, ℤ) :=
    { carrier := {γ | (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f}
      mul_mem' := fun {x y} hx hy ↦ by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [SlashAction.slash_mul, hx, hy]
      one_mem' := SlashAction.slash_one _ _
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        conv_lhs => rw [← hx]
        rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] }
  have hle : Gamma0 (M / p) ≤ S := by
    rw [← h_s_upper_bound (M / p) p hp, Nat.mul_div_cancel' h_mem_filter_snd]
    refine sup_le (fun γ hγ ↦ ?_) (Subgroup.zpowers_le.mpr hfv)
    change (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f
    rw [ModularForm.SL_slash]
    exact SlashInvariantForm.slash_action_eqn f _ (Subgroup.mem_map_of_mem _ hγ)
  exact hL.2.2 p hp h_mem_filter_snd (h_divisibility_7 M (M / p) f a hM (Nat.div_pos (Nat.le_of_dvd hM h_mem_filter_snd) hp.pos) hf
    fun γ hγ ↦ hle hγ)

end valuation_height_bounds_4
