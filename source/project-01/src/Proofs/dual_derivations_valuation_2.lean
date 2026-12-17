module
public import Proofs.kahler_differential_integrality

public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open IsDedekindDomain NumberField

variable {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']

private lemma existence_of_dual_derivations_gaussian_theta_transformations [CharZero L'] {n : ℕ} (u : Fin n → K')
    (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K') :
    ∃ D : Fin n → Derivation L' K' K', ∀ i k, D i (u k) = if i = k then 1 else 0 := by
  classical
  let P := MvPolynomial (Fin n) L'
  let Q := FractionRing P
  let F := IntermediateField.adjoin L' (Set.range u)
  let : Algebra Q F := (hu.aevalEquivField : Q →+* F).toAlgebra
  let : Algebra Q K' := ((algebraMap F K').comp (hu.aevalEquivField : Q →+* F)).toAlgebra
  let : Algebra P K' := ((algebraMap Q K').comp (algebraMap P Q)).toAlgebra
  have : IsScalarTower P Q K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Q F K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hPK (p : P) : algebraMap P K' p = MvPolynomial.aeval u p :=
    hu.aevalEquivField_algebraMap_apply_coe p
  have : IsScalarTower L' P K' := IsScalarTower.of_algebraMap_eq fun c => by
    rw [hPK, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  have : Module.Finite Q F :=
    Module.Finite.of_surjective (Algebra.linearMap Q F) hu.aevalEquivField.surjective
  have : Module.Finite Q K' := Module.Finite.trans F K'
  have : CharZero Q := charZero_of_injective_algebraMap (algebraMap L' Q).injective
  have : Algebra.IsSeparable Q K' := inferInstance
  have : Algebra.FormallyEtale Q K' := Algebra.FormallyEtale.of_isSeparable Q K'
  have : Algebra.FormallyEtale P Q :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.FormallyEtale P K' := Algebra.FormallyEtale.comp P Q K'
  let f : Fin n → TensorProduct P K' Ω[P⁄L'] →ₗ[K'] K' := fun i =>
    LinearMap.liftBaseChange K'
      ((Algebra.linearMap P K') ∘ₗ (KaehlerDifferential.mvPolynomialBasis L' (Fin n)).coord i)
  refine ⟨fun i => ((f i) ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm.toLinearMap).compDer
      (KaehlerDifferential.D L' K'), fun i k => ?_⟩
  have hu' : u k = algebraMap P K' (MvPolynomial.X k) := by rw [hPK, MvPolynomial.aeval_X]
  change f i ((KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale L' P K').symm
    (KaehlerDifferential.D L' K' (u k))) = _
  rw [hu', KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [f, LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply,
    Module.Basis.coord_apply, Algebra.linearMap_apply]
  erw [KaehlerDifferential.mvPolynomialBasis_repr_D_X]
  rw [Finsupp.single_apply]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma exterior_power_coefficient_as_determinant {n : ℕ} (u : Fin n → K') (D : Fin n → Derivation L' K' K')
    (hD : ∀ i k, D i (u k) = if i = k then 1 else 0) (ω : Fin n → Ω[K'⁄L']) (e : K')
    (h : exteriorPower.ιMulti K' n ω =
      e • exteriorPower.ιMulti K' n (fun j => KaehlerDifferential.D L' K' (u j))) :
    e = (Matrix.of fun j i => (D i).liftKaehlerDifferential (ω j)).det := by
  let φ : Ω[K'⁄L'] →ₗ[K'] (Fin n → K') :=
    LinearMap.pi fun i => (D i).liftKaehlerDifferential
  let F : Ω[K'⁄L'] [⋀^Fin n]→ₗ[K'] K' := (Matrix.detRowAlternating).compLinearMap φ
  have key := congrArg (exteriorPower.alternatingMapLinearEquiv F) h
  rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at key
  have house_one_le_one_house_function_and_theta_polynomials : F (fun j => KaehlerDifferential.D L' K' (u j)) = 1 := by
    have : (fun j => φ (KaehlerDifferential.D L' K' (u j))) = (1 : Matrix (Fin n) (Fin n) K') := by
      ext j i
      simp [φ, Derivation.liftKaehlerDifferential_comp_D, hD, Matrix.one_apply, eq_comm]
    simp only [F, AlternatingMap.compLinearMap_apply, this]
    exact Matrix.det_one
  rw [house_one_le_one_house_function_and_theta_polynomials, smul_eq_mul, mul_one] at key
  rw [← key]
  rfl

private lemma det_valuation_subring_bound {n : ℕ} (O : ValuationSubring K') (c : K')
    (M : Matrix (Fin n) (Fin n) K') (hM : ∀ i j, c * M i j ∈ O) : c ^ n * M.det ∈ O := by
  rw [Matrix.det_apply', Finset.mul_sum]
  refine O.sum_mem fun σ _ => ?_
  rw [mul_left_comm]
  refine O.mul_mem _ _ (intCast_mem O _) ?_
  have : c ^ n * ∏ i, M (σ i) i = ∏ i, c * M (σ i) i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [this]
  exact O.prod_mem fun i _ => hM _ _

private lemma derivation_preserves_adjoin_patch_matrix_derivations {n : ℕ} (u : Fin n → K') (D : Derivation L' K' K')
    (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K')) {y : K'}
    (hy : y ∈ IntermediateField.adjoin L' (Set.range u)) :
    D y ∈ IntermediateField.adjoin L' (Set.range u) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have h := hD k
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h <;> rw [h]
    · exact zero_mem _
    · exact one_mem _
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add x y _ _ ihx ihy => rw [map_add]; exact add_mem ihx ihy
  | inv x hx ih =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx) 2)) ih
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx ihy) (mul_mem hy ihx)

private lemma valuation_power_coefficient [NumberField L'] {n : ℕ}
    (w' : HeightOneSpectrum (𝓞 L')) (P : MvPolynomial (Fin n) L')
    (hP : ∀ d, w'.valuation L' (P.coeff d) ≤ 1) (hP1 : ∃ d, w'.valuation L' (P.coeff d) = 1)
    (k : ℕ) : ∃ d, w'.valuation L' ((P ^ k).coeff d) = 1 := by
  classical
  set R := (w'.valuation L').valuationSubring
  have hunit : ∀ a : R, IsUnit a ↔ w'.valuation L' a = 1 := by
    intro a
    constructor
    · intro h
      obtain ⟨b, hb⟩ := h.exists_right_inv
      have h_mul_eq_one_2 : (a : L') * (b : L') = 1 := congrArg (fun x : R => (x : L')) hb
      have hab := congrArg (w'.valuation L') h_mul_eq_one_2
      rw [map_mul, map_one] at hab
      refine le_antisymm a.2 ?_
      calc (1 : _) = w'.valuation L' a * w'.valuation L' b := hab.symm
        _ ≤ w'.valuation L' a := mul_le_of_le_one_right' b.2
    · intro h
      have ha0 : (a : L') ≠ 0 := by
        intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
      have hinv : (a : L')⁻¹ ∈ R := by
        show w'.valuation L' (a : L')⁻¹ ≤ 1
        rw [map_inv₀, h, inv_one]
      exact IsUnit.of_mul_eq_one (⟨(a : L')⁻¹, hinv⟩ : R) (Subtype.ext (mul_inv_cancel₀ ha0))
  obtain ⟨gamma_matrix_symplectic_identities, hPR⟩ : P ∈ (MvPolynomial.map R.subtype).range := by
    refine MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun c hc => ?_
    obtain ⟨d, hd, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP d⟩, rfl⟩
  obtain ⟨d, hd⟩ := hP1
  have kernel_nonzero : MvPolynomial.map (IsLocalRing.residue R) gamma_matrix_symplectic_identities ≠ 0 := by
    intro h0
    have h1 : IsLocalRing.residue R (gamma_matrix_symplectic_identities.coeff d) = 0 := by
      simpa [MvPolynomial.coeff_map] using congrArg (fun p => p.coeff d) h0
    rw [IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1
    refine h1 ((hunit _).mpr ?_)
    rw [← hd, ← hPR, MvPolynomial.coeff_map]
    rfl
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.mp (pow_ne_zero k kernel_nonzero)
  refine ⟨e, ?_⟩
  rw [← map_pow, MvPolynomial.coeff_map, Ne, IsLocalRing.residue_eq_zero_iff,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, hunit] at he
  rw [← hPR, ← map_pow, MvPolynomial.coeff_map]
  exact he

private lemma inverse_of_aeval_in_valuation_subring [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hO : height_one_spectrum_integral_condition w' u O) (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    (P : MvPolynomial (Fin n) L') (hP : ∀ d, w'.valuation L' (P.coeff d) ≤ 1)
    (hP1 : ∃ d, w'.valuation L' (P.coeff d) = 1) : (MvPolynomial.aeval u P)⁻¹ ∈ O := by
  by_contra h
  obtain ⟨k, hk⟩ := hrank _ ((hO P).mpr hP) h
  have hmem : MvPolynomial.aeval u (MvPolynomial.C q⁻¹ * P ^ k) ∈ O := by
    rw [map_mul, map_pow, MvPolynomial.aeval_C, map_inv₀, mul_comm]; exact hk
  obtain ⟨d, hd⟩ := valuation_power_coefficient w' P hP hP1 k
  have h2 := (hO _).mp hmem d
  rw [MvPolynomial.coeff_C_mul, map_mul, hd, mul_one, map_inv₀] at h2
  have zero_character_bounded_denominator : w'.valuation L' q ≠ 0 := (w'.valuation L').ne_zero_iff.mpr hq
  exact absurd hqw (not_lt.mpr ((inv_le_one₀ (zero_lt_iff.mpr zero_character_bounded_denominator)).mp h2))

private lemma aeval_and_derivation_in_valuation_subring [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (O : ValuationSubring K')
    (hO : height_one_spectrum_integral_condition w' u O) (h_extension_5 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (D : Derivation L' K' K') (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K'))
    (P : MvPolynomial (Fin n) L') (hP : ∀ d, w'.valuation L' (P.coeff d) ≤ 1) :
    MvPolynomial.aeval u P ∈ O ∧ D (MvPolynomial.aeval u P) ∈ O := by
  classical
  have hmul : ∀ a b : K', (a ∈ O ∧ D a ∈ O) → (b ∈ O ∧ D b ∈ O) →
      (a * b ∈ O ∧ D (a * b) ∈ O) := by
    rintro a b ⟨ha, algebra_map_prod⟩ ⟨hb, h_param_power_bound⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha h_param_power_bound) (mul_mem hb algebra_map_prod)
  have house_one_le_one_house_function_and_theta_polynomials : (1 : K') ∈ O ∧ D 1 ∈ O :=
    ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  have house_pow_le_pow_house : ∀ (x : K') (m : ℕ), (x ∈ O ∧ D x ∈ O) → (x ^ m ∈ O ∧ D (x ^ m) ∈ O) := by
    intro x m hx
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ]; exact hmul _ _ ih hx
  have hu : ∀ k, u k ∈ O ∧ D (u k) ∈ O := by
    intro k
    refine ⟨?_, ?_⟩
    · have h := (hO (MvPolynomial.X k)).mpr fun d => by
        rw [MvPolynomial.coeff_X]; split_ifs <;> simp
      simpa using h
    · have h := hD k
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with h | h <;> rw [h]
      exacts [zero_mem O, one_mem O]
  rw [MvPolynomial.as_sum P, map_sum]
  refine Finset.sum_induction _ (fun x => x ∈ O ∧ D x ∈ O)
    (fun a b ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩)
    ⟨zero_mem O, by rw [map_zero]; exact zero_mem O⟩ fun d _ => ?_
  rw [MvPolynomial.aeval_monomial]
  refine hmul _ _ ⟨(h_extension_5 _).mpr (hP d), by rw [Derivation.map_algebraMap]; exact zero_mem O⟩ ?_
  rw [Finsupp.prod]
  exact Finset.prod_induction _ (fun x => x ∈ O ∧ D x ∈ O) hmul house_one_le_one_house_function_and_theta_polynomials fun k _ => house_pow_le_pow_house _ _ (hu k)

private lemma factor_out_valuation_unit [NumberField L'] {n : ℕ} (w' : HeightOneSpectrum (𝓞 L'))
    (P : MvPolynomial (Fin n) L') (hP : P ≠ 0) :
    ∃ (c : L') (P₀ : MvPolynomial (Fin n) L'), c ≠ 0 ∧ P = MvPolynomial.C c * P₀ ∧
      (∀ d, w'.valuation L' (P₀.coeff d) ≤ 1) ∧ ∃ d, w'.valuation L' (P₀.coeff d) = 1 := by
  classical
  obtain ⟨d₀, hd₀, hmax⟩ := P.support.exists_max_image (fun d => w'.valuation L' (P.coeff d))
    (Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hP))
  have hc : P.coeff d₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hd₀
  have ratio_le_sum_cross : 0 < w'.valuation L' (P.coeff d₀) :=
    zero_lt_iff.mpr ((w'.valuation L').ne_zero_iff.mpr hc)
  refine ⟨P.coeff d₀, MvPolynomial.C (P.coeff d₀)⁻¹ * P, hc, ?_, fun d => ?_, d₀, ?_⟩
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hc, MvPolynomial.C_1, one_mul]
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    by_cases hd : d ∈ P.support
    · exact (inv_mul_le_one₀ ratio_le_sum_cross).mpr (hmax d hd)
    · rw [MvPolynomial.notMem_support_iff.mp hd, map_zero, mul_zero]; exact zero_le
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]

private lemma derivation_quotient_rule_unit_ball_integral_closure (D : Derivation L' K' K') {a b : K'} (ha : a ≠ 0)
    (hb : b ≠ 0) : (a / b)⁻¹ * D (a / b) = a⁻¹ * D a - b⁻¹ * D b := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

private lemma derivation_scalar_product_rule (D : Derivation L' K' K') {c : L'} (hc : c ≠ 0) {a : K'}
    (ha : a ≠ 0) :
    (algebraMap L' K' c * a)⁻¹ * D (algebraMap L' K' c * a) = a⁻¹ * D a := by
  have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).mpr hc
  rw [← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def, Algebra.smul_def]
  field_simp

private lemma element_decomposition_by_uniformizer [NumberField L'] (w' : HeightOneSpectrum (𝓞 L')) {π : L'}
    (hπ : w'.valuation L' π = WithZero.exp (-1 : ℤ)) {c : L'} (hc : c ≠ 0) :
    ∃ (k : ℤ) (e : L'), w'.valuation L' e = 1 ∧ c = π ^ k * e := by
  have ratio_le_sum_cross : w'.valuation L' c ≠ 0 := (w'.valuation L').ne_zero_iff.mpr hc
  have pi_ne_zero_2 : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  set k := -WithZero.log (w'.valuation L' c)
  refine ⟨k, (π ^ k)⁻¹ * c, ?_, ?_⟩
  · have house_pow_le_pow_house : WithZero.exp (-1 : ℤ) ^ k = WithZero.exp (WithZero.log (w'.valuation L' c)) := by
      rw [← WithZero.exp_zsmul]; congr 1; simp [k]
    rw [map_mul, map_inv₀, map_zpow₀, hπ, house_pow_le_pow_house, WithZero.exp_log ratio_le_sum_cross, inv_mul_cancel₀ ratio_le_sum_cross]
  · rw [← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ pi_ne_zero_2), one_mul]

private lemma element_decomposition_via_uniformizer [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hu : AlgebraicIndependent L' u) (hO : height_one_spectrum_integral_condition w' u O)
    (h_extension_5 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    {π : L'} (hπ : w'.valuation L' π = WithZero.exp (-1 : ℤ)) {y : K'}
    (hy : y ∈ IntermediateField.adjoin L' (Set.range u)) (hy0 : y ≠ 0) :
    ∃ (m : ℤ) (U : K'), U ∈ O ∧ U⁻¹ ∈ O ∧ y = algebraMap L' K' π ^ m * U := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) L') a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have transcendence_basis_implies_intermediate_field_generation : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have hp0 : p ≠ 0 := by
    rintro rfl; rw [map_zero, zero_div] at hy'; exact hy0 hy'
  have key : ∀ P : MvPolynomial (Fin n) L', P ≠ 0 → ∃ (k : ℤ) (U : K'), U ∈ O ∧ U⁻¹ ∈ O ∧
      MvPolynomial.aeval u P = algebraMap L' K' π ^ k * U := by
    intro P hP
    obtain ⟨c, P₀, hc, rfl, hP₀, hP₁⟩ := factor_out_valuation_unit w' P hP
    obtain ⟨k, e, he, rfl⟩ := element_decomposition_by_uniformizer w' hπ hc
    have h_derivation_4 : algebraMap L' K' e ∈ O := (h_extension_5 e).mpr he.le
    have h_inv_in_o_3 : (algebraMap L' K' e)⁻¹ ∈ O := by
      rw [← map_inv₀, h_extension_5, map_inv₀, he, inv_one]
    refine ⟨k, algebraMap L' K' e * MvPolynomial.aeval u P₀,
      mul_mem h_derivation_4 (aeval_and_derivation_in_valuation_subring u w' O hO h_extension_5 0 (fun _ => by simp) P₀ hP₀).1,
      ?_, ?_⟩
    · rw [mul_inv]; exact mul_mem h_inv_in_o_3 (inverse_of_aeval_in_valuation_subring u w' q O hO hq hqw hrank P₀ hP₀ hP₁)
    · rw [map_mul, MvPolynomial.aeval_C, map_mul, map_zpow₀, mul_assoc]
  obtain ⟨k, U, hU, hU', h_degree_bound_18⟩ := key p hp0
  obtain ⟨k', V, hV, hV', h_intro_var_78⟩ := key s hs0
  have pi_ne_zero_2 : algebraMap L' K' π ≠ 0 := by
    rw [map_ne_zero]; rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hV0 : V ≠ 0 := by rintro rfl; rw [mul_zero] at h_intro_var_78; exact transcendence_basis_implies_intermediate_field_generation h_intro_var_78
  refine ⟨k - k', U * V⁻¹, mul_mem hU hV', by rw [mul_inv, inv_inv]; exact mul_mem hU' hV, ?_⟩
  rw [hy', h_degree_bound_18, h_intro_var_78, zpow_sub₀ pi_ne_zero_2]
  field_simp

private lemma discrete_valuation_ring_from_adjoin [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hu : AlgebraicIndependent L' u) (hO : height_one_spectrum_integral_condition w' u O)
    (h_extension_5 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O) :
    IsDiscreteValuationRing
      (O.comap (algebraMap (IntermediateField.adjoin L' (Set.range u)) K')) := by
  classical
  obtain ⟨π, hπ⟩ := w'.valuation_exists_uniformizer L'
  set F := IntermediateField.adjoin L' (Set.range u)
  set ϖ := algebraMap L' K' π
  have h_varpi_ne_zero : ϖ ≠ 0 := by
    rw [map_ne_zero]; rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have varpi_in_o : ϖ ∈ O := (h_extension_5 π).mpr (by rw [hπ, WithZero.exp_le_one_iff]; norm_num)
  have inverse_not_in_open : ϖ⁻¹ ∉ O := by
    rw [← map_inv₀, h_extension_5, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg, WithZero.exp_le_one_iff]
    norm_num
  have uniformizer_witness : ϖ ∈ F := IntermediateField.algebraMap_mem F π
  have factor : ∀ y ∈ F, y ∈ O → y ≠ 0 →
      ∃ (m : ℕ) (U : K'), U ∈ O ∧ U⁻¹ ∈ O ∧ y = ϖ ^ m * U := by
    intro y hy h_key_input hy0
    obtain ⟨m, U, hU, hU', rfl⟩ := element_decomposition_via_uniformizer u w' q O hu hO h_extension_5 hq hqw hrank hπ hy hy0
    have h_bound_54 : U ≠ 0 := right_ne_zero_of_mul hy0
    by_cases hm : 0 ≤ m
    · refine ⟨m.toNat, U, hU, hU', ?_⟩
      rw [← zpow_natCast, Int.toNat_of_nonneg hm]
    · exfalso
      have hmem : ϖ ^ m ∈ O := by
        have h : ϖ ^ m = ϖ ^ m * U * U⁻¹ := by field_simp
        rw [h]; exact mul_mem h_key_input hU'
      rw [← map_zpow₀, h_extension_5, map_zpow₀, hπ, ← WithZero.exp_zsmul, WithZero.exp_le_one_iff] at hmem
      simp only [smul_eq_mul, mul_neg, mul_one, Left.neg_nonpos_iff] at hmem
      exact hm hmem
  set R := O.comap (algebraMap F K')
  have hcoe : ∀ x : R, ((x : F) : K') ∈ O := fun x => x.2
  have hunit : ∀ x : R, ((x : F) : K') ≠ 0 → ((x : F) : K')⁻¹ ∈ O → IsUnit x := by
    intro x hx0 hx
    let xinv : R := ⟨⟨((x : F) : K')⁻¹, inv_mem (x : F).2⟩, hx⟩
    exact IsUnit.of_mul_eq_one xinv (Subtype.ext (Subtype.ext (mul_inv_cancel₀ hx0)))
  have kernel_nonzero : ∀ x : R, x ≠ 0 → ((x : F) : K') ≠ 0 := by
    intro x hx h; exact hx (Subtype.ext (Subtype.ext h))
  let element_def : R := ⟨⟨ϖ, uniformizer_witness⟩, varpi_in_o⟩
  have hirr : Irreducible element_def := by
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · obtain ⟨b, hb⟩ := h.exists_right_inv
      have h1 : ϖ * ((b : F) : K') = 1 := congrArg (fun z : R => ((z : F) : K')) hb
      exact inverse_not_in_open (inv_eq_of_mul_eq_one_right h1 ▸ hcoe b)
    · have hab' : ϖ = ((a : F) : K') * ((b : F) : K') := congrArg (fun z : R => ((z : F) : K')) hab
      have ha0 : ((a : F) : K') ≠ 0 := left_ne_zero_of_mul (hab' ▸ h_varpi_ne_zero)
      have corollary_Q : ((b : F) : K') ≠ 0 := right_ne_zero_of_mul (hab' ▸ h_varpi_ne_zero)
      obtain ⟨i, U₁, hU₁, factor_witness, hai⟩ := factor _ (a : F).2 (hcoe a) ha0
      obtain ⟨j, U₂, hU₂, h_factor_5, hbj⟩ := factor _ (b : F).2 (hcoe b) corollary_Q
      by_contra hnot
      rw [not_or] at hnot
      have hi : i ≠ 0 := by
        rintro rfl
        exact hnot.1 (hunit a ha0 (by rw [hai, pow_zero, one_mul]; exact factor_witness))
      have hj : j ≠ 0 := by
        rintro rfl
        exact hnot.2 (hunit b corollary_Q (by rw [hbj, pow_zero, one_mul]; exact h_factor_5))
      obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      have h1 : ϖ * (ϖ * (ϖ ^ i' * ϖ ^ j' * U₁ * U₂)) = ϖ * 1 := by
        rw [mul_one]
        conv_rhs => rw [hab', hai, hbj]
        simp only [Nat.succ_eq_add_one, pow_succ]
        ring
      have h2 := mul_left_cancel₀ h_varpi_ne_zero h1
      refine inverse_not_in_open ?_
      rw [inv_eq_of_mul_eq_one_right h2]
      exact mul_mem (mul_mem (mul_mem (pow_mem varpi_in_o _) (pow_mem varpi_in_o _)) hU₁) hU₂
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨element_def, hirr, fun {x} hx => ?_⟩
  obtain ⟨m, U, hU, hU', hxm⟩ := factor _ (x : F).2 (hcoe x) (kernel_nonzero x hx)
  have u_ne_zero_2 : U ∈ F := by
    have h : U = ((x : F) : K') * (ϖ ^ m)⁻¹ := by
      rw [hxm]; field_simp
    rw [h]; exact mul_mem (x : F).2 (inv_mem (pow_mem uniformizer_witness _))
  let exists_factorization_with_quadratic_form : Rˣ := ⟨⟨⟨U, u_ne_zero_2⟩, hU⟩, ⟨⟨U⁻¹, inv_mem u_ne_zero_2⟩, hU'⟩,
    Subtype.ext (Subtype.ext (mul_inv_cancel₀ (right_ne_zero_of_mul (hxm ▸ kernel_nonzero x hx)))),
    Subtype.ext (Subtype.ext (inv_mul_cancel₀ (right_ne_zero_of_mul (hxm ▸ kernel_nonzero x hx))))⟩
  refine ⟨m, exists_factorization_with_quadratic_form, Subtype.ext (Subtype.ext ?_)⟩
  rw [hxm]
  rfl

private lemma logarithmic_derivative_in_subring [NumberField L'] {n : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K')
    (hu : AlgebraicIndependent L' u) (hO : height_one_spectrum_integral_condition w' u O)
    (h_extension_5 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    (D : Derivation L' K' K') (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K')) {y : K'}
    (hy : y ∈ IntermediateField.adjoin L' (Set.range u)) (hy0 : y ≠ 0) : y⁻¹ * D y ∈ O := by
  classical
  have hinj := algebraicIndependent_iff_injective_aeval.mp hu
  obtain ⟨a, ha⟩ := hu.aevalEquivField.surjective ⟨y, hy⟩
  obtain ⟨p, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin n) L') a
  have hy' : y = MvPolynomial.aeval u p / MvPolynomial.aeval u s := by
    have h := congrArg Subtype.val ha
    rw [map_div₀, IntermediateField.coe_div, hu.aevalEquivField_algebraMap_apply_coe,
      hu.aevalEquivField_algebraMap_apply_coe] at h
    exact h.symm
  have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
  have transcendence_basis_implies_intermediate_field_generation : MvPolynomial.aeval u s ≠ 0 := fun h => hs0 (hinj (by rw [h, map_zero]))
  have hpu : MvPolynomial.aeval u p ≠ 0 := by
    intro h; rw [h, zero_div] at hy'; exact hy0 hy'
  have hp0 : p ≠ 0 := by rintro rfl; exact hpu (map_zero _)
  have key : ∀ P : MvPolynomial (Fin n) L', P ≠ 0 → MvPolynomial.aeval u P ≠ 0 →
      (MvPolynomial.aeval u P)⁻¹ * D (MvPolynomial.aeval u P) ∈ O := by
    intro P hP surj_witness
    obtain ⟨c, P₀, hc, rfl, hP₀, hP₁⟩ := factor_out_valuation_unit w' P hP
    rw [map_mul, MvPolynomial.aeval_C] at surj_witness ⊢
    rw [derivation_scalar_product_rule D hc (right_ne_zero_of_mul surj_witness)]
    exact mul_mem (inverse_of_aeval_in_valuation_subring u w' q O hO hq hqw hrank P₀ hP₀ hP₁)
      (aeval_and_derivation_in_valuation_subring u w' O hO h_extension_5 D hD P₀ hP₀).2
  rw [hy', derivation_quotient_rule_unit_ball_integral_closure D hpu transcendence_basis_implies_intermediate_field_generation]
  exact sub_mem (key p hp0 hpu) (key s hs0 transcendence_basis_implies_intermediate_field_generation)

private lemma scaled_log_derivative_in_valuation_subring [NumberField L'] (h : derivation_integrality_bound)
    {n δ l : ℕ} (u : Fin n → K')
    (w' : HeightOneSpectrum (𝓞 L')) (q : L') (O : ValuationSubring K') (hl : l.Prime)
    (h_log_height_9 : w'.valuation L' (l : L') < 1) (hu : AlgebraicIndependent L' u)
    (hfin : FiniteDimensional (IntermediateField.adjoin L' (Set.range u)) K')
    (hδ : Module.finrank (IntermediateField.adjoin L' (Set.range u)) K' ≤ δ)
    (hO : height_one_spectrum_integral_condition w' u O) (h_extension_5 : ∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1)
    (hq : q ≠ 0) (hqw : w'.valuation L' q < 1)
    (hrank : ∀ x ∈ O, x⁻¹ ∉ O → ∃ k : ℕ, x ^ k * (algebraMap L' K' q)⁻¹ ∈ O)
    (D : Derivation L' K' K') (hD : ∀ k, D (u k) ∈ ({0, 1} : Set K')) (x : K') (hx : x ≠ 0) :
    (l : K') ^ (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * (x⁻¹ * D x) ∈ O := by
  have h_last_bound_2 : (l : L') ≠ 0 := Nat.cast_ne_zero.mpr hl.ne_zero
  have h_param_32 : (l : K') ∈ O := by
    rw [← map_natCast (algebraMap L' K'), h_extension_5]; exact h_log_height_9.le
  have hl' : (l : K')⁻¹ ∉ O := by
    rw [← map_natCast (algebraMap L' K'), ← map_inv₀, h_extension_5, map_inv₀, not_le]
    exact one_lt_inv_iff₀.mpr ⟨(w'.valuation L').pos_iff.mpr h_last_bound_2, h_log_height_9⟩
  exact h L' K' δ l hl _ O
    (discrete_valuation_ring_from_adjoin u w' q O hu hO h_extension_5 hq hqw hrank) hfin hδ h_param_32 hl' D
    (fun y hy => derivation_preserves_adjoin_patch_matrix_derivations u D hD hy)
    (fun y hy hy0 =>
      logarithmic_derivative_in_subring u w' q O hu hO h_extension_5 hq hqw hrank D hD hy hy0)
    x hx

theorem derivation_bound_implies_kahler_bound_gaussian_theta_transformations_3 : derivation_bound_implies_kahler_bound_gaussian_theta_transformations_2 := by
  intro hloc L' K' _ _ _ _ n δ l u w' q O hl h_log_height_9 hu hfin hδ hO h_extension_5 hq hqw h_bound_105 hrank v e h
  obtain ⟨D, hD⟩ := existence_of_dual_derivations_gaussian_theta_transformations u hu hfin
  have he := exterior_power_coefficient_as_determinant u D hD _ e h
  have exp_nilpotent_intertiner : (if δ < l then 0 else n * (2 * padicValNat l δ.factorial + 2)) =
      (if δ < l then 0 else 2 * padicValNat l δ.factorial + 2) * n := by
    split_ifs <;> ring
  rw [exp_nilpotent_intertiner, pow_mul, he]
  refine det_valuation_subring_bound O _ _ fun j i => ?_
  simp only [Matrix.of_apply, map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
  refine scaled_log_derivative_in_valuation_subring hloc u w' q O hl h_log_height_9 hu hfin hδ hO h_extension_5 hq hqw hrank (D i)
    (fun k => ?_) (v j) (v j).ne_zero
  rw [hD]; split_ifs <;> simp

end bounded_height_framework_2.gaussian_theta_transformations
