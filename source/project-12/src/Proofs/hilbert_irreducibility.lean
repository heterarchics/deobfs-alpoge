import Proofs.normalized_height_bound

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main.Field

open Classical MvPolynomial bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_dichotomy_main.equal_sums_powers_main IntermediateField NumberField Height Module
open IsDedekindDomain valuation_derivation_core

namespace irreducible_divisibility_extension

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem irreducible_poly_divides_vanishing_poly {ι k K : Type*} [Field k] [Field K] [Algebra k K] {a : ι → K}
    {F p : MvPolynomial ι k} (hF : Irreducible F) (i : ι)
    (H : AlgebraicIndependent k fun x : {j | j ≠ i} ↦ a x) (hFa : aeval a F = 0)
    (hpa : aeval a p = 0) : F ∣ p := by
  classical
  have hc : a '' {i}ᶜ = Set.range (fun x : {j | j ≠ i} ↦ a x) := by ext; simp
  let d : {j // j ≠ i} ≃ {j | j ≠ i} := .subtypeEquivRight (by simp)
  let inverse_twelve_k_sq := (renameEquiv k d).trans <|
    H.aevalEquiv.trans (Subalgebra.equivOfEq _ _ congr(Algebra.adjoin k $hc.symm))
  let E := ((renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k _)).trans
      (Polynomial.mapAlgEquiv inverse_twelve_k_sq)
  have hE : ∀ q, toPolynomialAdjoinImageCompl q a i = E q := by
    intro q
    unfold toPolynomialAdjoinImageCompl
    simp only [E, AlgEquiv.trans_apply]
    rw [Polynomial.coe_mapAlgEquiv, Polynomial.coe_mapAlgHom]
    refine congrFun (congrArg Polynomial.map ?_) _
    ext <;> simp [d, inverse_twelve_k_sq]
  have : UniqueFactorizationMonoid (Algebra.adjoin k (a '' {i}ᶜ)) :=
    inverse_twelve_k_sq.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have hirr : Irreducible (E F) := hE F ▸ irreducible_toPolynomialAdjoinImageCompl hF i H
  have h_aeval_zero_4 : Polynomial.aeval (a i) (E F) = 0 :=
    hE F ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hFa i
  have h_aeval_zero : Polynomial.aeval (a i) (E p) = 0 :=
    hE p ▸ aeval_toPolynomialAdjoinImageCompl_eq_zero hpa i
  have total_coeff_degree : (E F).natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.aeval_C] at h_aeval_zero_4
    have h1 : (E F).coeff 0 = 0 := Subtype.ext (by simpa using h_aeval_zero_4)
    apply hirr.ne_zero
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, h1, map_zero]
  have hprim := hirr.isPrimitive total_coeff_degree
  have h_irreducible_2 : Irreducible ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map).1 hirr
  have h_all_in_k1 : Polynomial.aeval (a i) ((E F).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact h_aeval_zero_4
  have hp_w : Polynomial.aeval (a i) ((E p).map
      (algebraMap (Algebra.adjoin k (a '' {i}ᶜ)) (IntermediateField.adjoin k (a '' {i}ᶜ))))
        = 0 := by
    rw [Polynomial.aeval_map_algebraMap]; exact h_aeval_zero
  obtain ⟨Q, hQ⟩ := hprim.dvd_of_fraction_map_dvd_fraction_map
    ((Dvd.intro _ (minpoly.eq_of_irreducible h_irreducible_2 h_all_in_k1)).trans (minpoly.dvd _ (a i) hp_w))
  refine ⟨E.symm Q, E.injective ?_⟩
  rw [map_mul, E.apply_symm_apply, ← hQ]

theorem gen_sub_iterate {A B M : Type*} [CommRing A] [CommRing B] [Field M] [IsAlgClosed M]
    [Algebra A B] [Algebra.IsIntegral A B] (hinj : Function.Injective (algebraMap A B))
    (φ : A →+* M) : ∃ ψ : B →+* M, ∀ r, ψ (algebraMap A B r) = φ r := by
  classical
  have hP : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B)
    (RingHom.ker φ) ⊥ (by
      intro r hr
      have h0 : algebraMap A B r = 0 := hr
      rw [hinj (h0.trans (map_zero _).symm)]
      exact zero_mem _)
  have := hQ
  let χ : A ⧸ Q.comap (algebraMap A B) →+* M := Ideal.Quotient.lift _ φ (fun r hr => by
    rw [← RingHom.mem_ker, ← hQP]; exact hr)
  have hχ : Function.Injective χ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ Q.under A
    rw [hQP]
    exact hz
  let _ : Algebra (A ⧸ Q.comap (algebraMap A B)) M := χ.toAlgebra
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) M :=
    Module.isTorsionFree_iff_algebraMap_injective.2 hχ
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (Ideal.quotientMap_injective)
  let g : (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] M := IsAlgClosed.lift
  refine ⟨(g : B ⧸ Q →+* M).comp (Ideal.Quotient.mk Q), fun r => ?_⟩
  have h1 : Ideal.Quotient.mk Q (algebraMap A B r) =
      algebraMap (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) (Ideal.Quotient.mk _ r) := rfl
  rw [RingHom.comp_apply, h1, RingHom.coe_coe, g.commutes]
  rfl

theorem quartic_form_preservation_under_hom {L M : Type} {A : Type*} [Field L] [Field M] [IsAlgClosed M] [CommRing A]
    [Algebra A L]
    (hA : Function.Injective (algebraMap A L)) (φ : A →+* M) (u : Fin 4 → A)
    (h : eighth_power_decomposition fun i => algebraMap A L (u i)) : eighth_power_decomposition fun i => φ (u i) := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, h_approx_condition, h1, h2⟩ := h
  have hi : ∀ (t : L) (m : ℕ) (r : A), 0 < m → t ^ m = algebraMap A L r →
      t ∈ integralClosure A L := fun t m r hm ht => IsIntegral.of_pow hm (by
        rw [ht]; exact isIntegral_algebraMap)
  have hinj : Function.Injective (algebraMap A (integralClosure A L)) := by
    intro r s hrs
    exact hA (congrArg (fun z : integralClosure A L => (z : L)) hrs)
  obtain ⟨ψ, hψ⟩ := gen_sub_iterate hinj φ
  have key : ∀ (z : integralClosure A L) (m : ℕ) (r : A), (z : L) ^ m = algebraMap A L r →
      ψ z ^ m = φ r := by
    intro z m r hz
    rw [← hψ r, ← map_pow]
    congr 1
    exact Subtype.ext (by rw [SubmonoidClass.coe_pow]; exact hz)
  obtain ⟨zα, rfl⟩ : ∃ z : integralClosure A L, (z : L) = α :=
    ⟨⟨α, hi α 4 2 (by norm_num) (by rw [hα, map_ofNat])⟩, rfl⟩
  obtain ⟨one_point_measure_def, rfl⟩ : ∃ z : integralClosure A L, (z : L) = A₁ :=
    ⟨⟨A₁, hi A₁ 8 (u (σ 0)) (by norm_num) hA₁⟩, rfl⟩
  obtain ⟨choose_good_lift, rfl⟩ : ∃ z : integralClosure A L, (z : L) = B₁ :=
    ⟨⟨B₁, hi B₁ 8 (u (σ 1)) (by norm_num) hB₁⟩, rfl⟩
  obtain ⟨z_not_in_set_given_conditions, rfl⟩ : ∃ z : integralClosure A L, (z : L) = C₁ :=
    ⟨⟨C₁, hi C₁ 8 (-u (σ 2)) (by norm_num) (by rw [hC₁, map_neg])⟩, rfl⟩
  obtain ⟨h_z_mem_e, rfl⟩ : ∃ z : integralClosure A L, (z : L) = E₁ :=
    ⟨⟨E₁, hi E₁ 8 (-u (σ 3)) (by norm_num) (by rw [h_approx_condition, map_neg])⟩, rfl⟩
  have r1 : one_point_measure_def ^ 2 + choose_good_lift ^ 2 = zα * z_not_in_set_given_conditions * h_z_mem_e := Subtype.ext (by push_cast; exact h1)
  have r2 : z_not_in_set_given_conditions ^ 2 + h_z_mem_e ^ 2 = zα * one_point_measure_def * choose_good_lift := Subtype.ext (by push_cast; exact h2)
  refine ⟨σ, ψ zα, ψ one_point_measure_def, ψ choose_good_lift, ψ z_not_in_set_given_conditions, ψ h_z_mem_e, ?_, key one_point_measure_def 8 _ hA₁, key choose_good_lift 8 _ hB₁, ?_, ?_, ?_, ?_⟩
  · rw [key zα 4 2 (by rw [hα, map_ofNat]), map_ofNat]
  · rw [key z_not_in_set_given_conditions 8 (-u (σ 2)) (by rw [hC₁, map_neg]), map_neg]
  · rw [key h_z_mem_e 8 (-u (σ 3)) (by rw [h_approx_condition, map_neg]), map_neg]
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r1
  · simpa only [map_add, map_mul, map_pow] using congrArg ψ r2

theorem quartic_form_scaling_invariant {M : Type} [Field M] [IsAlgClosed M] (b : M) (u : Fin 4 → M) (h : eighth_power_decomposition u) :
    eighth_power_decomposition fun i => b * u i := by
  obtain ⟨σ, α, A₁, B₁, C₁, E₁, hα, hA₁, hB₁, hC₁, h_approx_condition, h1, h2⟩ := h
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq b (by norm_num : 0 < 8)
  refine ⟨σ, α, β * A₁, β * B₁, β * C₁, β * E₁, hα, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mul_pow, hβ, hA₁]
  · rw [mul_pow, hβ, hB₁]
  · rw [mul_pow, hβ, hC₁, mul_neg]
  · rw [mul_pow, hβ, h_approx_condition, mul_neg]
  · linear_combination β ^ 2 * h1
  · linear_combination β ^ 2 * h2

end irreducible_divisibility_extension

theorem irreducible_divisibility_extension : schneider_transcendence_height := by
  intro F _ _ n Ψ c s b x y hfr L _ _ shifted_weierstrass_p_weierstrass_curve_parametrization half_deriv_weierstrass_p_weierstrass_curve_parametrization hx hΨ h_main_implication_2
  classical
  let a : Fin 2 → L := ![shifted_weierstrass_p_weierstrass_curve_parametrization, half_deriv_weierstrass_p_weierstrass_curve_parametrization]
  have psi_eval_product : aeval a (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hΨ
  have aeval_map_eq_zero_2 : aeval ![x, y] (map (Int.castRingHom ℚ) Ψ) = 0 := by
    rw [← algebraMap_int_eq, aeval_map_algebraMap]; exact hfr.point.2.2
  have hind : AlgebraicIndependent ℚ fun j : {j : Fin 2 | j ≠ 1} ↦ a j := by
    have : Subsingleton {j : Fin 2 | j ≠ 1} := ⟨fun u v => by
      rcases u with ⟨u, hu⟩; rcases v with ⟨v, boolean_component_weight⟩
      apply Subtype.ext
      fin_cases u <;> fin_cases v <;> first | rfl | exact absurd rfl hu | exact absurd rfl boolean_component_weight⟩
    rw [algebraicIndependent_singleton_iff (⟨0, by decide⟩ : {j : Fin 2 | j ≠ 1})]
    exact hx
  have existence_of_differentiable_determinant_function : ∀ p : MvPolynomial (Fin 2) ℚ, aeval a p = 0 → aeval ![x, y] p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := irreducible_divisibility_extension.irreducible_poly_divides_vanishing_poly hfr.irreducible_of_monic_mod_maximal 1 hind psi_eval_product hp
    rw [map_mul, aeval_map_eq_zero_2, zero_mul]
  let pair_zero_eq_encode_decode_state : MvPolynomial (Fin 2) ℚ →+* (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range :=
    (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).rangeRestrict.toRingHom
  have hsurj : Function.Surjective pair_zero_eq_encode_decode_state := AlgHom.rangeRestrict_surjective _
  let eval_at_point_integrated_degree_energy : MvPolynomial (Fin 2) ℚ →+* AlgebraicClosure F :=
    (algebraMap F (AlgebraicClosure F)).comp
      (aeval ![x, y] : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] F).toRingHom
  have hle : RingHom.ker pair_zero_eq_encode_decode_state ≤ RingHom.ker eval_at_point_integrated_degree_energy := by
    intro p hp
    rw [RingHom.mem_ker] at hp ⊢
    have h0 : aeval a p = 0 := congrArg Subtype.val hp
    simp [eval_at_point_integrated_degree_energy, existence_of_differentiable_determinant_function p h0]
  let φ := pair_zero_eq_encode_decode_state.liftOfRightInverse _ (Function.rightInverse_surjInv hsurj) ⟨eval_at_point_integrated_degree_energy, hle⟩
  have hφ : ∀ p, φ (pair_zero_eq_encode_decode_state p) = eval_at_point_integrated_degree_energy p := fun p =>
    pair_zero_eq_encode_decode_state.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hsurj) ⟨eval_at_point_integrated_degree_energy, hle⟩ p
  let pl : Fin 4 → MvPolynomial (Fin 2) ℚ := fun i =>
    C (c i 0 : ℚ) + C (c i 1 : ℚ) * X 0 + C (c i 2 : ℚ) * X 1
  have intertwining_structured_decomposition_partition_3 : ∀ {R : Type} [Field R] [CharZero R] (u v : R) i,
      aeval ![u, v] (pl i) = linear_2 c 1 u v i := by
    intro R _ _ u v i
    simp [pl, linear_2]
  have h_finite_mem : eighth_power_decomposition fun i => algebraMap (aeval a : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] L).range L
      (pair_zero_eq_encode_decode_state (pl i)) := by
    convert h_main_implication_2 using 2 with i
    exact intertwining_structured_decomposition_partition_3 shifted_weierstrass_p_weierstrass_curve_parametrization half_deriv_weierstrass_p_weierstrass_curve_parametrization i
  have hY := irreducible_divisibility_extension.quartic_form_scaling_invariant (algebraMap F (AlgebraicClosure F) b) _
    (irreducible_divisibility_extension.quartic_form_preservation_under_hom Subtype.val_injective φ (fun i => pair_zero_eq_encode_decode_state (pl i)) h_finite_mem)
  convert hY using 2 with i
  rw [hfr.point.2.1 i, map_mul, hφ]
  simp only [eval_at_point_integrated_degree_energy, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [intertwining_structured_decomposition_partition_3 x y i]

end bounded_height_framework.valuation_dichotomy_main.Field
