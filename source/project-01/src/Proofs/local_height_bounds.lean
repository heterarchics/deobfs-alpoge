module
public import Proofs.valuation_ramification_tensor

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open NumberField IsDedekindDomain Module bounded_height_framework_2.gaussian_theta_transformations.valuation_ramification_tensor_field

section ultrafilter_limit_structure_reduction_valuation_roth

private def ereal_mul_order_equiv (r : ℝ) (hr : 0 < r) : EReal ≃o EReal where
  toFun x := (r : EReal) * x
  invFun x := ((r⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
  right_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hr.ne', EReal.coe_one, one_mul]
  map_rel_iff' {x y} := by
    show (r : EReal) * x ≤ r * y ↔ x ≤ y
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hr.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
        using h'
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hr.le)

private lemma ereal_mul_order_equiv_apply (r : ℝ) (hr : 0 < r) (x : EReal) :
    ereal_mul_order_equiv r hr x = (r : EReal) * x := rfl

end ultrafilter_limit_structure_reduction_valuation_roth

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma abs_norm_under_restriction (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (h : w'.asIdeal.under (𝓞 K) = w.asIdeal) :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  exact (Ideal.absNorm_pow_inertiaDeg w.asIdeal w'.asIdeal).symm

private lemma local_factor_scaling_under_restriction {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (h : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (c : L'') :
    local_height_contribution_gaussian_theta_transformations w' w'' c = ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) :
      ℝ) * local_height_contribution_gaussian_theta_transformations w w'' c := by
  have hf : 0 < w'.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [abs_norm_under_restriction w w' h, map_natCast, Nat.cast_pow]
  have h₁ : valuation_log_gaussian_theta_transformations w' (Ideal.absNorm w'.asIdeal : L) =
      w'.asIdeal.inertiaDeg (𝓞 K) * ((w'.asIdeal.ramificationIdx (𝓞 K) : ℤ) *
        valuation_log_gaussian_theta_transformations w (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, valuation_of_power_valuation_ramification_tensor_field, uniformizer_valuation_multiplicative w w' h]
  have h₂ : valuation_log_gaussian_theta_transformations w'' (algebraMap L L'' (Ideal.absNorm w'.asIdeal : L)) =
      w'.asIdeal.inertiaDeg (𝓞 K) * valuation_log_gaussian_theta_transformations w'' (algebraMap K L'' (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, map_pow, valuation_of_power_valuation_ramification_tensor_field, ← IsScalarTower.algebraMap_apply]
  have h₃ : Real.log (Ideal.absNorm w'.asIdeal) =
      w'.asIdeal.inertiaDeg (𝓞 K) * Real.log (Ideal.absNorm w.asIdeal) := by
    rw [abs_norm_under_restriction w w' h, Nat.cast_pow, Real.log_pow]
  simp only [local_height_contribution_gaussian_theta_transformations, h₁, h₂, h₃]
  push_cast
  have hf' : (w'.asIdeal.inertiaDeg (𝓞 K) : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  rcases eq_or_ne (valuation_log_gaussian_theta_transformations w'' (Ideal.absNorm w.asIdeal : L'') : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

section theta_structure_torus_fourier_theta_series

private def sup_inf_local_bound {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}
    (m : transcendence_basis_data_gaussian_theta_transformations F E g) (v : HeightOneSpectrum (𝓞 F)) (L' K' : Type) [Field L'] [NumberField L']
    [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K'] [Algebra E K']
    (v' : HeightOneSpectrum (𝓞 L')) : EReal :=
  ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ v'.valuation L' c ≤ 1)
    (_ : ∀ a : K', ∃ k : ℕ, algebraMap F K' ((Ideal.absNorm v.asIdeal : F) ^ k) * a ∈ O),
    sInf ((fun t : ℝ => (t : EReal)) '' m.height_value_set v v' O)

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}

private lemma le_sup_inf_bound (m : transcendence_basis_data_gaussian_theta_transformations F E g) (v : HeightOneSpectrum (𝓞 F))
    {L' K' : Type} [Field L'] [NumberField L'] [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K']
    [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K'] (v' : HeightOneSpectrum (𝓞 L'))
    (h₁ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
      (IsScalarTower.toAlgHom F L' K')))
    (h₂ : IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤) (h₃ : compatible_valuations v v') :
    m.global_height_at_place v ≤ sup_inf_local_bound m v L' K' v' :=
  iInf_le_of_le L' <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le K' <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le v' <|
    iInf_le_of_le h₁ <| iInf_le_of_le h₂ <| iInf_le_of_le h₃ le_rfl

private lemma is_greatest_lower_bound (m : transcendence_basis_data_gaussian_theta_transformations F E g) (v : HeightOneSpectrum (𝓞 F)) (x : EReal)
    (h : ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra F L'] (K' : Type) [Field K'] [Algebra F K']
      [Algebra L' K'] [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K']
      (v' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
        (IsScalarTower.toAlgHom F L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤ → compatible_valuations v v' →
      x ≤ sup_inf_local_bound m v L' K' v') :
    x ≤ m.global_height_at_place v :=
  le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun v' => le_iInf fun h₁ => le_iInf fun h₂ => le_iInf fun h₃ =>
    h L' K' v' h₁ h₂ h₃

end theta_structure_torus_fourier_theta_series

section BaseChange

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma ramification_inertia_positive (w' : HeightOneSpectrum (𝓞 L)) :
    0 < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := Ideal.ramificationIdx_pos w'.asIdeal (𝓞 K)
  have := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  positivity

private lemma compatibility_under_ring_hom (φ : E →+* E') (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g)
    (hypothesis_name : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra L L''] [Field K''] [Algebra L K'']
    [Algebra L'' K''] [Algebra E' K''] [IsScalarTower L L'' K''] (w'' : HeightOneSpectrum (𝓞 L'')) :
    letI : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    letI : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    letI : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    sup_inf_local_bound m' w' L'' K'' w'' = ((w'.asIdeal.ramificationIdx (𝓞 K) *
      w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * sup_inf_local_bound m w L'' K'' w'' := by
  let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
  let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
  let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
  have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr := ramification_inertia_positive (K := K) w'
  rw [← ereal_mul_order_equiv_apply _ hr]
  have hK (x : K) : algebraMap K K'' x = algebraMap L K'' (algebraMap K L x) := rfl
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [abs_norm_under_restriction w w' hw, map_natCast, Nat.cast_pow]
  have group_convolution_form : m'.canonical_kahler_generator L'' K'' = m.canonical_kahler_generator L'' K'' := by
    simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hypothesis_name, hcoeff]
  simp only [sup_inf_local_bound]
  rw [OrderIso.map_iSup]
  refine iSup_congr fun O => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun h₁ => ?_
  have hNO : algebraMap K K'' (Ideal.absNorm w.asIdeal : K) ∈ O := by
    rw [hK, IsScalarTower.algebraMap_apply L L'' K'', map_natCast, map_natCast, h₁,
      ← map_natCast (algebraMap (𝓞 L'') L''), HeightOneSpectrum.valuation_of_algebraMap]
    exact w''.intValuation_le_one _
  have house_pow_le_pow_house (k : ℕ) : algebraMap L K'' ((Ideal.absNorm w'.asIdeal : L) ^ k) =
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ (w'.asIdeal.inertiaDeg (𝓞 K) * k)) := by
    rw [hN, hK, map_pow, map_pow, map_pow, map_pow, pow_mul]
  rw [OrderIso.map_iSup]
  refine iSup_congr_Prop ⟨fun h a => ?_, fun h a => ?_⟩ fun h₂ => ?_
  · obtain ⟨k, hk⟩ := h a
    exact ⟨w'.asIdeal.inertiaDeg (𝓞 K) * k, by rw [← house_pow_le_pow_house]; exact hk⟩
  · obtain ⟨k, hk⟩ := h a
    refine ⟨k, ?_⟩
    rw [house_pow_le_pow_house]
    have hf := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
    obtain ⟨f, hf'⟩ : ∃ f, w'.asIdeal.inertiaDeg (𝓞 K) = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hf).symm⟩
    rw [hf', add_mul, one_mul, pow_add, map_mul, mul_assoc]
    exact O.mul_mem _ _ (by rw [map_pow]; exact pow_mem hNO _) hk
  · rw [OrderIso.map_sInf, ← sInf_image]
    simp only [Set.image_image]
    congr 1
    ext x
    simp only [transcendence_basis_data_gaussian_theta_transformations.height_value_set, group_convolution_form, Set.mem_image, Set.mem_ofPred_eq, ereal_mul_order_equiv_apply]
    constructor
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨local_height_contribution_gaussian_theta_transformations w w'' c, ⟨c, hc, hl, rfl⟩, by rw [local_factor_scaling_under_restriction w w' hw,
        EReal.coe_mul]⟩
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨local_height_contribution_gaussian_theta_transformations w' w'' c, ⟨c, hc, hl, rfl⟩, by rw [local_factor_scaling_under_restriction w w' hw,
        EReal.coe_mul]⟩

end BaseChange

section Restrict

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E']

private lemma height_one_spectrum_transitive {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (h : compatible_valuations w' w'') : compatible_valuations w w'' := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw.symm⟩
  intro c
  rw [IsScalarTower.algebraMap_apply K L L'', h, ← HeightOneSpectrum.valuation_liesOver L w w' c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

omit [NumberField K] [NumberField L] in
private lemma adjoin_preserved_under_precomposition (φ : E →+* E')
    (hφ : commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {L'' K'' : Type} [Field L''] [Algebra L L''] [Field K''] [Algebra L K''] [Algebra L'' K'']
    [Algebra E' K''] [IsScalarTower L L'' K''] [IsScalarTower L E' K'']
    (h : IntermediateField.adjoin L'' (Set.range (algebraMap E' K'')) = ⊤) :
    IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ)) = ⊤ := by
  set A := IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ))
  have hsub : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) ≤
      A.toSubfield.comap (algebraMap E' K'') := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      change algebraMap E' K'' (algebraMap L E' l) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L'' K'']
      exact A.algebraMap_mem _
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hφ.2.2] at hsub
  refine eq_top_iff.mpr (h ▸ IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  exact hsub (Set.mem_univ y)

end Restrict

section has_extension_axioms

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma sup_inf_bound_under_degree_scaling (m : transcendence_basis_data_gaussian_theta_transformations K E g) (w : HeightOneSpectrum (𝓞 K))
    {L'' K'' F field_type : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [Field F] [NumberField F] [Algebra K F] [Field field_type]
    [Algebra K field_type] [Algebra F field_type] [Algebra E field_type] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    [IsScalarTower K F field_type] [IsScalarTower K E field_type]
    (w'' : HeightOneSpectrum (𝓞 L'')) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* field_type)
    (hι : ∀ x : K, ι (algebraMap K L'' x) = algebraMap K F x)
    (h_kappa_agrees : ∀ x : E, κ (algebraMap E K'' x) = algebraMap E field_type x)
    (alg_map_compat : ∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F field_type (ι x))
    (e₀ : ℕ) (he₀ : 0 < e₀) (add_order_eq_n_2 : ∀ c : L'', valuation_log_gaussian_theta_transformations w''' (ι c) = e₀ * valuation_log_gaussian_theta_transformations w'' c) :
    sup_inf_local_bound m w F field_type w''' ≤ sup_inf_local_bound m w L'' K'' w'' := by
  have fiber_stalk_iso : (e₀ : ℝ) ≠ 0 := by exact_mod_cast he₀.ne'
  have complex_sign_to_zmod2 (c : L'') : w'''.valuation F (ι c) ≤ 1 ↔ w''.valuation L'' c ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have h1 : w''.valuation L'' c ≠ 0 := by simpa using hc
    have h2 : w'''.valuation F (ι c) ≠ 0 := by simpa using hc
    have := add_order_eq_n_2 c
    simp only [valuation_log_gaussian_theta_transformations] at this
    rw [← WithZero.log_le_log h1 one_ne_zero, ← WithZero.log_le_log h2 one_ne_zero]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor <;> intro h <;> simp only [WithZero.log_one] at h ⊢ <;> nlinarith
  have h_alg_map_eq_2 (x : K) : κ (algebraMap K K'' x) = algebraMap K field_type x := by
    rw [IsScalarTower.algebraMap_apply K L'' K'', alg_map_compat, hι, ← IsScalarTower.algebraMap_apply]
  have h_height_invariance (c : L'') : local_height_contribution_gaussian_theta_transformations w w''' (ι c) = local_height_contribution_gaussian_theta_transformations w w'' c := by
    simp only [local_height_contribution_gaussian_theta_transformations, ← hι, add_order_eq_n_2]
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ fiber_stalk_iso]
  let : Algebra L'' F := ι.toAlgebra
  let : Algebra K'' field_type := κ.toAlgebra
  let : Algebra L'' field_type := ((algebraMap F field_type).comp ι).toAlgebra
  have : IsScalarTower L'' K'' field_type := IsScalarTower.of_algebraMap_eq fun x => (alg_map_compat x).symm
  have : IsScalarTower L'' F field_type := IsScalarTower.of_algebraMap_eq fun x => rfl
  let data_structure_height_bounds_and_theta_series_approximation : Ω[K''⁄L''] →ₗ[K''] Ω[field_type⁄F] := KaehlerDifferential.map L'' F K'' field_type
  let Ψ : ⋀[K'']^g Ω[K''⁄L''] →ₗ[K''] ⋀[field_type]^g Ω[field_type⁄F] :=
    exteriorPower.alternatingMapLinearEquiv
      { ((exteriorPower.ιMulti field_type g).toMultilinearMap.restrictScalars K'').compLinearMap
          fun _ => data_structure_height_bounds_and_theta_series_approximation with
        map_eq_zero_of_eq' := fun v i j ratio_le_sum_cross hij =>
          (exteriorPower.ιMulti field_type g).map_eq_zero_of_eq (fun k => data_structure_height_bounds_and_theta_series_approximation (v k)) (congrArg data_structure_height_bounds_and_theta_series_approximation ratio_le_sum_cross) hij }
  have hΨ (v : Fin g → Ω[K''⁄L'']) :
      Ψ (exteriorPower.ιMulti K'' g v) = exteriorPower.ιMulti field_type g (fun i => data_structure_height_bounds_and_theta_series_approximation (v i)) := by
    simp only [Ψ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have h_sum_le_height (x : K'') : data_structure_height_bounds_and_theta_series_approximation (KaehlerDifferential.D L'' K'' x) = KaehlerDifferential.D F field_type (κ x) :=
    KaehlerDifferential.map_D L'' F K'' field_type x
  have aeval_scaling_homogeneous_norm_and_integral_dependence (a : K'') (y : ⋀[field_type]^g Ω[field_type⁄F]) : a • y = κ a • y :=
    (algebraMap_smul field_type a y).symm
  have group_convolution_form : Ψ (m.canonical_kahler_generator L'' K'') = m.canonical_kahler_generator F field_type := by
    simp only [transcendence_basis_data_gaussian_theta_transformations.canonical_kahler_generator, map_smul, hΨ, h_sum_le_height, h_kappa_agrees, aeval_scaling_homogeneous_norm_and_integral_dependence]
  have h_det_bound (O : ValuationSubring field_type) (c : L'')
      (h : kaehler_form_in_subring (O.comap κ) (algebraMap L'' K'' c) (m.canonical_kahler_generator L'' K'')) :
      kaehler_form_in_subring O (algebraMap F field_type (ι c)) (m.canonical_kahler_generator F field_type) := by
    obtain ⟨n, a, u, ha, hω⟩ := h
    refine ⟨n, fun j => κ (a j), fun j i => Units.map κ.toMonoidHom (u j i), fun j => ha j, ?_⟩
    rw [← group_convolution_form, hω, map_smul, aeval_scaling_homogeneous_norm_and_integral_dependence, alg_map_compat, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, aeval_scaling_homogeneous_norm_and_integral_dependence, hΨ]
    congr 2
    funext i
    rw [map_smul, h_sum_le_height, ← algebraMap_smul field_type, map_inv₀]
    rfl
  simp only [sup_inf_local_bound]
  refine iSup_le fun O => iSup_le fun h_gaussian_2 => iSup_le fun h_open_embedding => ?_
  have p₁ : ∀ c : L'', algebraMap L'' K'' c ∈ O.comap κ ↔ w''.valuation L'' c ≤ 1 := fun c => by
    rw [ValuationSubring.mem_comap, alg_map_compat, h_gaussian_2, complex_sign_to_zmod2]
  have p₂ : ∀ a : K'', ∃ k : ℕ,
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ k) * a ∈ O.comap κ := fun a => by
    obtain ⟨k, hk⟩ := h_open_embedding (κ a)
    exact ⟨k, by rw [ValuationSubring.mem_comap, map_mul, h_alg_map_eq_2]; exact hk⟩
  refine le_iSup_of_le (O.comap κ) (le_iSup_of_le p₁ (le_iSup_of_le p₂ (sInf_le_sInf ?_)))
  rintro _ ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
  exact ⟨local_height_contribution_gaussian_theta_transformations w w''' (ι c), ⟨ι c, (map_ne_zero ι).mpr hc, h_det_bound O c hl, rfl⟩,
    by rw [h_height_invariance]⟩


private lemma existence_of_compatible_extension_gaussian_theta_transformations (φ : E →+* E')
    (hφ : commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : compatible_valuations w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (field_type : Type) (_ : Field field_type)
      (_ : Algebra L field_type) (_ : Algebra F field_type) (_ : Algebra E' field_type) (_ : IsScalarTower L F field_type)
      (_ : IsScalarTower L E' field_type) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* field_type)
      (e₀ : ℕ),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' field_type)
        (IsScalarTower.toAlgHom L F field_type)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' field_type)) = ⊤ ∧ compatible_valuations w' w''' ∧
      (∀ x : K, ι (algebraMap K L'' x) = algebraMap L F (algebraMap K L x)) ∧
      (∀ x : E, κ (algebraMap E K'' x) = algebraMap E' field_type (φ x)) ∧
      (∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F field_type (ι x)) ∧
      0 < e₀ ∧ ∀ c : L'', valuation_log_gaussian_theta_transformations w''' (ι c) = e₀ * valuation_log_gaussian_theta_transformations w'' c := by
  obtain ⟨F, _, _, ι, ι₂, w''', e₀, hι, hab, he₀, add_order_eq_n_2⟩ := valuation_compatibility_composition w w' hw w'' h₃
  letI : Algebra L F := ι₂.toAlgebra
  obtain ⟨field_type, _, _, _, _, _, _, κ, hi, ha, h_kappa_agrees, alg_map_compat⟩ := exists_compositum_of_embeddings φ hφ hK h₂ ι ι₂ hι
  exact ⟨F, _, _, _, field_type, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, h_kappa_agrees, alg_map_compat, he₀, add_order_eq_n_2⟩

private lemma height_inequality_with_ramification_factor (φ : E →+* E')
    (hφ : commuting_square_compatible (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g)
    (hypothesis_name : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : compatible_valuations w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (field_type : Type) (_ : Field field_type)
      (_ : Algebra L field_type) (_ : Algebra F field_type) (_ : Algebra E' field_type) (_ : IsScalarTower L F field_type)
      (_ : IsScalarTower L E' field_type) (w''' : HeightOneSpectrum (𝓞 F)),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' field_type)
        (IsScalarTower.toAlgHom L F field_type)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' field_type)) = ⊤ ∧ compatible_valuations w' w''' ∧
      sup_inf_local_bound m' w' F field_type w''' ≤ ((w'.asIdeal.ramificationIdx (𝓞 K) *
        w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * sup_inf_local_bound m w L'' K'' w'' := by
  obtain ⟨F, _, _, _, field_type, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, h_kappa_agrees, alg_map_compat, he₀, add_order_eq_n_2⟩ :=
    existence_of_compatible_extension_gaussian_theta_transformations φ hφ hK w w' hw w'' h₂ h₃
  refine ⟨F, _, _, _, field_type, _, _, _, _, _, _, w''', hi, ha, hab, ?_⟩
  let : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let : Algebra K field_type := ((algebraMap L field_type).comp (algebraMap K L)).toAlgebra
  let : Algebra E field_type := ((algebraMap E' field_type).comp φ).toAlgebra
  have : IsScalarTower K F field_type := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L field_type (algebraMap K L x) = _
    rw [IsScalarTower.algebraMap_apply L F field_type]
    rfl
  have : IsScalarTower K E field_type := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L field_type (algebraMap K L x) = algebraMap E' field_type (φ (algebraMap K E x))
    rw [IsScalarTower.algebraMap_apply L E' field_type, ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
  have hr := ramification_inertia_positive (K := K) w'
  rw [compatibility_under_ring_hom φ m m' hypothesis_name hcoeff w w' hw w''']
  exact (ereal_mul_order_equiv _ hr).monotone (sup_inf_bound_under_degree_scaling m w w'' w''' ι κ hι h_kappa_agrees alg_map_compat e₀ he₀ add_order_eq_n_2)

end has_extension_axioms

theorem local_factor_scaling_theorem : local_factor_scaling := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hK m m' _ _ hypothesis_name hcoeff w w' hw
  have hr := ramification_inertia_positive (K := K) w'
  rw [← ereal_mul_order_equiv_apply _ hr]
  apply le_antisymm
  · rw [← OrderIso.symm_apply_le]
    refine is_greatest_lower_bound m w _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' _ h₂ h₃ => ?_
    obtain ⟨F, _, _, _, field_type, _, _, _, _, _, _, w''', hi, ha, hab, hle⟩ :=
      height_inequality_with_ramification_factor φ hφ hK m m' hypothesis_name hcoeff w w' hw w'' h₂ h₃
    rw [OrderIso.symm_apply_le, ereal_mul_order_equiv_apply]
    exact (le_sup_inf_bound m' w' w''' hi ha hab).trans hle
  · refine is_greatest_lower_bound m' w' _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' h₁ h₂ h₃ => ?_
    let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K L'' K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = _
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      rfl
    have : IsScalarTower K E K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = algebraMap E' K'' (φ (algebraMap K E x))
      rw [IsScalarTower.algebraMap_apply L E' K'', ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
    have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E K'')
        (IsScalarTower.toAlgHom K L'' K'')) :=
      ring_hom_from_field_injective (tensor_product_is_field hK) (AlgHom.toRingHom _)
    rw [compatibility_under_ring_hom φ m m' hypothesis_name hcoeff w w' hw w'', ← ereal_mul_order_equiv_apply _ hr]
    exact (ereal_mul_order_equiv _ hr).monotone (le_sup_inf_bound m w w'' hinj
      (adjoin_preserved_under_precomposition φ hφ h₂) (height_one_spectrum_transitive w w' hw w'' h₃))

end bounded_height_framework_2.gaussian_theta_transformations
