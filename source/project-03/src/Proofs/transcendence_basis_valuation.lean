module
public import Proofs.adelic_height_formula

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open NumberField IsDedekindDomain

open scoped TensorProduct

private theorem transcendence_basis_base_change_gaussian_theta_transformations {g : ℕ} {L K L' K' : Type} [Field L] [Field K]
    [Algebra L K] [Field L'] [Algebra L L'] [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K']
    [IsScalarTower L L' K'] [IsScalarTower L K K'] {x : Fin g → K} (hx : IsTranscendenceBasis L x)
    (hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')))
    (hadj : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) :
    IsTranscendenceBasis L' fun j => algebraMap K K' (x j) := by
  classical
  set y : Fin g → K' := fun j => algebraMap K K' (x j) with hy
  let G : L' ⊗[L] K →ₐ[L'] K' := Algebra.TensorProduct.lift (Algebra.ofId L' K')
    (IsScalarTower.toAlgHom L K K') (fun _ _ => Commute.all _ _)
  have hG : Function.Injective G := by
    have h : ∀ z, G z = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
        (IsScalarTower.toAlgHom L L' K') (Algebra.TensorProduct.comm L L' K z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul a k => simp [G, mul_comm]
      | add u v hu boolean_component_weight => rw [map_add, map_add, map_add, hu, boolean_component_weight]
    intro u v huv
    rw [h, h] at huv
    exact (Algebra.TensorProduct.comm L L' K).injective (hinj huv)
  let T : L' ⊗[L] MvPolynomial (Fin g) L →ₐ[L'] L' ⊗[L] K :=
    Algebra.TensorProduct.map (AlgHom.id L' L') (MvPolynomial.aeval x)
  have hT : Function.Injective T :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L') (MvPolynomial.aeval x).toLinearMap
      hx.1
  have hcomp : MvPolynomial.aeval y =
      (G.comp T).comp (MvPolynomial.algebraTensorAlgEquiv L L').symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [T, G, y]
  have hind : AlgebraicIndependent L' y := by
    change Function.Injective (MvPolynomial.aeval y)
    rw [hcomp]
    exact hG.comp (hT.comp (AlgEquiv.injective _))
  rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  set E := IntermediateField.adjoin L' (Set.range y) with hE
  have hmem : ∀ s : Algebra.adjoin L (Set.range x), algebraMap K K' s ∈ E := by
    have hle : Algebra.adjoin L (Set.range x) ≤
        ((E.restrictScalars L).toSubalgebra).comap (IsScalarTower.toAlgHom L K K') := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact IntermediateField.subset_adjoin L' _ ⟨j, rfl⟩
    intro s
    exact hle s.2
  let ψ : Algebra.adjoin L (Set.range x) →+* E :=
    ((algebraMap K K').comp (algebraMap _ K)).codRestrict E (fun s => hmem s)
  have hψ : Function.Injective ψ := by
    intro a b hab
    have := congrArg (fun z : E => (z : K')) hab
    exact Subtype.ext ((algebraMap K K').injective this)
  have halg : ∀ k : K, IsAlgebraic E (algebraMap K K' k) := by
    intro k
    obtain ⟨p, hp0, hpk⟩ := hx.isAlgebraic.isAlgebraic k
    refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).2 hp0, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have h1 : (algebraMap E K').comp ψ = (algebraMap K K').comp (algebraMap _ K) := rfl
    rw [h1, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hpk, map_zero]
  have htop : IntermediateField.adjoin E (Set.range (algebraMap K K')) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin L' (Set.range (algebraMap K K')) := by
      rw [hadj]; exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin L' (Set.range (algebraMap K K')) ≤
        (IntermediateField.adjoin E (Set.range (algebraMap K K'))).restrictScalars L' :=
      IntermediateField.adjoin_le_iff.2 (IntermediateField.subset_adjoin E _)
    exact hle hz
  have hA := IntermediateField.isAlgebraic_adjoin (K := E) (S := Set.range (algebraMap K K'))
    (by rintro _ ⟨k, rfl⟩; exact (halg k).isIntegral)
  rw [htop] at hA
  exact ⟨fun z => by
    simpa using (hA.isAlgebraic ⟨z, IntermediateField.mem_top⟩).algHom
      (⊤ : IntermediateField E K').val⟩

private theorem intermediate_field_fg_gaussian_theta_transformations {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L']
    [Algebra L L'] [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra K K'] [IsScalarTower L L' K']
    [IsScalarTower L K K'] (R : Subalgebra L K) (hR : R.FG) (hK : IsFractionRing R K)
    (hadj : IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤) :
    (⊤ : IntermediateField L' K').FG := by
  classical
  obtain ⟨s, hs⟩ := hR
  refine ⟨s.image (algebraMap K K'), ?_⟩
  set F := IntermediateField.adjoin L' (↑(s.image (algebraMap K K')) : Set K') with hF
  have h_intro_89 : ∀ r ∈ R, algebraMap K K' r ∈ F := by
    intro r hr
    rw [← hs] at hr
    induction hr using Algebra.adjoin_induction with
    | mem y hy =>
      exact IntermediateField.subset_adjoin _ _
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hy)))
    | algebraMap c =>
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L' K']
      exact F.algebraMap_mem _
    | add y z _ _ hy hz => rw [map_add]; exact F.add_mem hy hz
    | mul y z _ _ hy hz => rw [map_mul]; exact F.mul_mem hy hz
  rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
  rintro _ ⟨k, rfl⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) k
  rw [map_div₀]
  exact F.div_mem (h_intro_89 _ a.2) (h_intro_89 _ b.2)

open scoped IntermediateField.algebraAdjoinAdjoin in
private theorem kaehler_differential_wedge_nonzero {g : ℕ} {L' K' : Type} [Field L'] [CharZero L']
    [Field K'] [Algebra L' K'] {x : Fin g → K'} (hx : IsTranscendenceBasis L' x) :
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (x j)) ≠ 0 := by
  classical
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  let A := Algebra.adjoin L' (Set.range x)
  let E := IntermediateField.adjoin L' (Set.range x)
  have : Algebra.IsAlgebraic E K' := hx.isAlgebraic_field
  have : Algebra.IsSeparable E K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale E K' := Algebra.FormallyEtale.of_isSeparable E K'
  have : Algebra.FormallyEtale A E := Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors A)
  have : Algebra.FormallyEtale A K' := Algebra.FormallyEtale.comp A E K'
  have hbc : IsBaseChange K' (KaehlerDifferential.map L' L' A K') :=
    KaehlerDifferential.isBaseChange_of_formallyEtale L' A K'
  let e := hx.1.aevalEquiv
  have he : ∀ i,
      e (MvPolynomial.X i) = ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ := by
    intro i
    apply Subtype.ext
    simp [e]
  let dA : Fin g → Derivation L' A A := fun j =>
    Derivation.mk' ((e.toLinearMap).comp ((MvPolynomial.pderiv j).toLinearMap.comp
      e.symm.toLinearMap)) (fun a b => by
        show e (MvPolynomial.pderiv j (e.symm (a * b))) =
          a • e (MvPolynomial.pderiv j (e.symm b)) + b • e (MvPolynomial.pderiv j (e.symm a))
        simp only [smul_eq_mul, map_mul, Derivation.leibniz, map_add, AlgEquiv.apply_symm_apply])
  let φ : Fin g → Module.Dual K' (Ω[K'⁄L']) := fun j =>
    hbc.lift ((Algebra.linearMap A K').comp (dA j).liftKaehlerDifferential)
  have hφ : ∀ i j, φ j (KaehlerDifferential.D L' K' (x i)) = if i = j then 1 else 0 := by
    intro i j
    have hD : KaehlerDifferential.D L' K' (x i) = KaehlerDifferential.map L' L' A K'
        (KaehlerDifferential.D L' A ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩) := by
      rw [KaehlerDifferential.map_D]; rfl
    rw [hD]
    simp only [φ]
    rw [IsBaseChange.lift_eq]
    simp only [LinearMap.coe_comp, Function.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
    rw [← he]
    change algebraMap A K' (e (MvPolynomial.pderiv j (e.symm (e (MvPolynomial.X i))))) = _
    rw [AlgEquiv.symm_apply_apply, MvPolynomial.pderiv_X]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  intro h0
  have := congrArg (fun ω => exteriorPower.pairingDual K' (Ω[K'⁄L']) g
    (exteriorPower.ιMulti K' g φ) ω) h0
  simp only [exteriorPower.pairingDual_ιMulti_ιMulti, map_zero, hφ] at this
  have h1 : (Matrix.of fun i j : Fin g => if i = j then (1 : K') else 0) = 1 := by
    ext i j; simp [Matrix.one_apply]
  rw [h1, Matrix.det_one] at this
  exact one_ne_zero this

private theorem valuation_function_nonneg {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c : L} (hc : c ≠ 0) (h : w.valuation L c ≤ 1) :
    0 ≤ valuation_log_gaussian_theta_transformations w c := by
  have h0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have := (WithZero.log_le_log h0 one_ne_zero).2 h
  simp only [WithZero.log_one] at this
  unfold valuation_log_gaussian_theta_transformations
  omega

private theorem valuation_function_subadditive {L : Type} [Field L] [NumberField L]
    (w : HeightOneSpectrum (𝓞 L)) {c t : L} (hc : c ≠ 0) (ht : t ≠ 0) (k : ℕ)
    (h : w.valuation L (t ^ k / c) ≤ 1) : valuation_log_gaussian_theta_transformations w c ≤ k * valuation_log_gaussian_theta_transformations w t := by
  have hc0 : w.valuation L c ≠ 0 := (Valuation.ne_zero_iff _).2 hc
  have height_of_finite_family_nonneg : w.valuation L (t ^ k) ≠ 0 := (Valuation.ne_zero_iff _).2 (pow_ne_zero _ ht)
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hc0)] at h
  have := (WithZero.log_le_log height_of_finite_family_nonneg hc0).2 h
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul] at this
  unfold valuation_log_gaussian_theta_transformations
  linarith

public theorem valuation_subring_implies_scalar_tower_height : prop_imp_main_to_scalar_tower := by
  intro hG g L K _ _ _ _ m w L' _ _ _ K' _ _ _ _ _ _ w' hinj hadj h_covering
  set x' : Fin g → K' := fun j => algebraMap K K' (m.coord j : K) with x_prime_def
  have hx' : IsTranscendenceBasis L' x' :=
    transcendence_basis_base_change_gaussian_theta_transformations m.isTranscendenceBasis hinj hadj
  have hfg : (⊤ : IntermediateField L' K').FG :=
    intermediate_field_fg_gaussian_theta_transformations m.ring m.fg_property m.isFractionRing hadj
  set N : L := (Ideal.absNorm w.asIdeal : L) with card_def_2
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rw [card_def_2, Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have norm_times_unit : w.valuation L N < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (Ideal.absNorm w.asIdeal : 𝓞 L)).2
      (Ideal.absNorm_mem _)
    simpa [card_def_2] using h
  set t : L' := algebraMap L L' N with t_def
  have height_of_finite_family_nonneg : t ≠ 0 := (map_ne_zero _).2 valuation_bound_submodule_2
  have htv : w'.valuation L' t < 1 := (h_covering N).2 norm_times_unit
  obtain ⟨O, h_comap_over, h_extra_hypothesis_2, b, corollary_Q, hb⟩ := hG L' K' g x' hx' hfg w' t height_of_finite_family_nonneg htv
  have h_product_bound_4 : ∀ a : K', ∃ k : ℕ, algebraMap L K' (N ^ k) * a ∈ O := by
    intro a
    obtain ⟨k, hk⟩ := h_extra_hypothesis_2 a
    refine ⟨k, ?_⟩
    rwa [IsScalarTower.algebraMap_apply L L' K', map_pow]
  set f' : K' := algebraMap K K' (m.coeff : K) with h_f_def_2
  have h_f_ne_zero : f' ≠ 0 := by
    rw [h_f_def_2]
    refine (map_ne_zero _).2 ?_
    exact_mod_cast m.coeff_ne_zero
  have coord_ne_zero : ∀ j, x' j ≠ 0 := fun j => hx'.1.ne_zero j
  have h_norm_nonzero := kaehler_differential_wedge_nonzero hx'
  have group_convolution_form : m.canonical_kahler_generator L' K' =
      f' • exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (x' j)) := rfl
  refine ⟨_, O, h_comap_over, h_product_bound_4, ?_, ?_, rfl⟩
  · set u : Fin g → K'ˣ := fun j => Units.mk0 (x' j) (coord_ne_zero j) with hu_def
    set P : K' := ∏ j, x' j with h_p_def_4
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => coord_ne_zero j
    have nonvanishing_log_representation : exteriorPower.ιMulti K' g
        (fun i => ((u i : K')⁻¹) • KaehlerDifferential.D L' K' (u i : K')) =
        P⁻¹ • exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K' (x' j)) := by
      have := (exteriorPower.ιMulti K' g (M := Ω[K'⁄L'])).toMultilinearMap.map_smul_univ
        (fun i => (x' i)⁻¹) (fun j => KaehlerDifferential.D L' K' (x' j))
      simp only [AlternatingMap.coe_multilinearMap] at this
      simp only [hu_def, Units.val_mk0, h_p_def_4]
      rw [this, Finset.prod_inv_distrib]
    obtain ⟨k, hk⟩ := h_extra_hypothesis_2 (f' * P)
    have main_approximation_existence_e7_padic_matrix_and_dense_action : algebraMap L' K' (t ^ k) ≠ 0 := (map_ne_zero _).2 (pow_ne_zero _ height_of_finite_family_nonneg)
    refine ⟨_, (t ^ k)⁻¹, inv_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg),
      ⟨1, fun _ => _, fun _ => u, fun _ => hk, ?_⟩, rfl⟩
    rw [group_convolution_form, Fin.sum_univ_one, nonvanishing_log_representation, smul_smul, smul_smul, map_inv₀]
    congr 1
    field_simp
  · obtain ⟨k, hk⟩ := h_extra_hypothesis_2 (b * f'⁻¹)
    set p : ℝ := (valuation_log_gaussian_theta_transformations w N : ℝ) with poly_map_exists
    set q : ℝ := (valuation_log_gaussian_theta_transformations w' t : ℝ) with hq_def
    have hp : 0 ≤ p := by
      rw [poly_map_exists]; exact_mod_cast valuation_function_nonneg w valuation_bound_submodule_2 norm_times_unit.le
    have hq : 0 ≤ q := by
      rw [hq_def]; exact_mod_cast valuation_function_nonneg w' height_of_finite_family_nonneg htv.le
    have hl : 0 ≤ Real.log (Ideal.absNorm w.asIdeal) := Real.log_natCast_nonneg _
    refine ⟨-((k * q) * p / q) * Real.log (Ideal.absNorm w.asIdeal), ?_⟩
    rintro s ⟨c, hc0, hc, rfl⟩
    obtain ⟨a, h_aeval_integral, ha⟩ := hb _ _ hc
    rw [group_convolution_form] at ha
    have bilinear_form_add_left_pointwise_product_bilinear_shift : f' = algebraMap L' K' c * b * a := smul_left_injective K' h_norm_nonzero ha
    have hc' : algebraMap L' K' c ≠ 0 := (map_ne_zero _).2 hc0
    have hmem : algebraMap L' K' (t ^ k / c) ∈ O := by
      have : algebraMap L' K' (t ^ k / c) = algebraMap L' K' (t ^ k) * (b * f'⁻¹) * a := by
        rw [bilinear_form_add_left_pointwise_product_bilinear_shift, map_div₀]
        have ha0 : a ≠ 0 := by
          rintro rfl
          exact h_f_ne_zero (by rw [bilinear_form_add_left_pointwise_product_bilinear_shift, mul_zero])
        field_simp
      rw [this]
      exact O.mul_mem _ _ hk h_aeval_integral
    have add_order_eq_n := valuation_function_subadditive w' hc0 height_of_finite_family_nonneg k ((h_comap_over _).1 hmem)
    have h_base_change_2 : (valuation_log_gaussian_theta_transformations w' c : ℝ) ≤ k * q := by
      rw [hq_def]; exact_mod_cast add_order_eq_n
    unfold local_height_contribution_gaussian_theta_transformations
    rw [← t_def]
    have key : (valuation_log_gaussian_theta_transformations w' c : ℝ) * p / q ≤ (k * q) * p / q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h_base_change_2 hp) hq
    rw [neg_mul, neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_right key hl)

end bounded_height_framework.gaussian_theta_transformations
