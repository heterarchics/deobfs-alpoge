module
public import Proofs.theta_series_modular_forms

@[expose] public section

namespace valuation_height_bounds_4
namespace adic_spectral_norm
open IsDedekindDomain NumberField WeierstrassCurve Module Polynomial
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] Valued.toNontriviallyNormedField

private theorem nonarchimedean_power_difference_bound {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (boolean_component_weight : IsNonarchimedean v) (z : L) (hz : v z = 1) (k : ℕ) : v (1 - z ^ k) ≤ v (1 - z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : 1 - z ^ (k + 1) = (1 - z ^ k) + z ^ k * (1 - z) := by ring
    rw [h]
    refine (boolean_component_weight _ _).trans (max_le ih ?_)
    rw [map_mul, map_pow, hz, one_pow, one_mul]

private theorem nonarchimedean_v_one_minus_mu_eq_v_one_minus_z {L : Type*} [Field L] (v : AbsoluteValue L ℝ)
    (boolean_component_weight : IsNonarchimedean v) {p : ℕ} [Fact p.Prime] {z μ : L} (hz : IsPrimitiveRoot z p)
    (hμ : IsPrimitiveRoot μ p) : v (1 - μ) = v (1 - z) := by
  have h1 : ∀ a : L, a ^ p = 1 → v a = 1 := fun a ha => by
    have h : v a ^ p = 1 := by rw [← map_pow, ha, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg a) (Fact.out : p.Prime).ne_zero).mp h
  obtain ⟨i, -, hi⟩ := hz.eq_pow_of_pow_eq_one hμ.pow_eq_one
  obtain ⟨j, -, hj⟩ := hμ.eq_pow_of_pow_eq_one hz.pow_eq_one
  apply le_antisymm
  · rw [← hi]
    exact nonarchimedean_power_difference_bound v boolean_component_weight z (h1 z hz.pow_eq_one) i
  · rw [← hj]
    exact nonarchimedean_power_difference_bound v boolean_component_weight μ (h1 μ hμ.pow_eq_one) j

private theorem nonarchimedean_v_p_eq_v_one_minus_z_pow {L : Type*} [Field L] (v : AbsoluteValue L ℝ) (boolean_component_weight : IsNonarchimedean v)
    {p : ℕ} [Fact p.Prime] {z : L} (hz : IsPrimitiveRoot z p) :
    v (p : L) = v (1 - z) ^ (p - 1) := by
  have he : ((p : ℕ) : L) = ∏ μ ∈ primitiveRoots p L, (1 - μ) := by
    rw [← Polynomial.eval_one_cyclotomic_prime (R := L) (p := p),
      Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots hz, Polynomial.eval_prod]
    simp
  rw [he, map_prod, Finset.prod_congr rfl (fun μ hμ => nonarchimedean_v_one_minus_mu_eq_v_one_minus_z v boolean_component_weight hz
      ((mem_primitiveRoots (Fact.out : p.Prime).pos).mp hμ)), Finset.prod_const,
    hz.card_primitiveRoots, Nat.totient_prime Fact.out]

section Local

variable (w : HeightOneSpectrum (𝓞 F))

private theorem adic_norm_is_power_of_abs_norm (a : w.adicCompletion F) (ha : a ≠ 0) :
    ∃ k : ℤ, ‖a‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ k := by
  rw [FinitePlace.norm_def]
  have h : Valued.v a ≠ 0 := by simpa using ha
  rw [WithZeroMulInt.toNNReal_neg_apply _ h]
  exact ⟨_, by rw [NNReal.coe_zpow, NNReal.coe_natCast]⟩

private theorem adic_norm_of_algebra_map_formula (x : F) (hx : x ≠ 0) :
    ‖(algebraMap F (w.adicCompletion F) x)‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ (-local_deficiency w x) := by
  have h := FinitePlace.norm_embedding w x
  rw [FinitePlace.embedding_apply] at h
  rw [show algebraMap F (w.adicCompletion F) x = (x : w.adicCompletion F) from rfl, h,
    NumberField.HeightOneSpectrum.adicAbv_def]
  have boolean_component_weight : w.valuation F x ≠ 0 := by simpa using hx
  rw [WithZeroMulInt.toNNReal_neg_apply _ boolean_component_weight, local_deficiency, neg_neg, NNReal.coe_zpow, NNReal.coe_natCast,
    WithZero.toAdd_unzero_eq_log]

private noncomputable def spectral_mul_alg_norm_def : AbsoluteValue (AlgebraicClosure (w.adicCompletion F)) ℝ where
  toFun := spectralMulAlgNorm (w.adicCompletion F) (AlgebraicClosure (w.adicCompletion F))
  map_mul' := map_mul _
  nonneg' := apply_nonneg _
  eq_zero' := fun _ => map_eq_zero_iff_eq_zero _
  add_le' := map_add_le_add _

private theorem spectral_mul_alg_norm_eq_spectral_norm (x : AlgebraicClosure (w.adicCompletion F)) :
    spectral_mul_alg_norm_def w x = spectralNorm (w.adicCompletion F) (AlgebraicClosure (w.adicCompletion F)) x := rfl

private theorem spectral_mul_alg_norm_is_nonarchimedean : IsNonarchimedean (spectral_mul_alg_norm_def w) := fun x y => by
  simpa only [spectral_mul_alg_norm_eq_spectral_norm] using isNonarchimedean_spectralNorm x y

private noncomputable def alg_closure_lift_to_adic :
    AlgebraicClosure F →ₐ[F] AlgebraicClosure (w.adicCompletion F) :=
  IsAlgClosed.lift

end Local

theorem serre_uniformity_main_bound (w : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : p.Prime)
    (hw : w.valuation F (p : F) < 1) :
    ∃ v : AbsoluteValue (AlgebraicClosure F) ℝ, IsNonarchimedean v ∧
      (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-local_deficiency w x)) ∧
      ∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → ζ ≠ 1 →
        (∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
          σ ζ = ζ ∨ σ ζ * ζ = 1) → (p : ℤ) - 1 ≤ 2 * local_deficiency w (p : F) := by
  have : Fact p.Prime := ⟨hp⟩
  let K := w.adicCompletion F
  let Ω := AlgebraicClosure K
  let ι := alg_closure_lift_to_adic w
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have valued_completion_apply : ∀ y, (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj y = spectral_mul_alg_norm_def w (ι y) := fun _ => rfl
  refine ⟨(spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj, fun x y => ?_, fun x hx => ?_, ?_⟩
  · simp only [valued_completion_apply, map_add]
    exact spectral_mul_alg_norm_is_nonarchimedean w _ _
  · rw [valued_completion_apply, ι.commutes, IsScalarTower.algebraMap_apply F K Ω, spectral_mul_alg_norm_eq_spectral_norm, spectralNorm_extends,
      adic_norm_of_algebra_map_formula w x hx]
  intro ζ h_rank_bound_4 hζ1 hD
  let _ : Algebra (AlgebraicClosure F) Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set z := ι ζ with z_def
  have coordinate_satisfies_H : z ≠ 1 := fun h => hζ1 (hinj (by rw [← z_def, h, map_one]))
  have hz : IsPrimitiveRoot z p := by
    have h_z_pow_eq : z ^ p = 1 := by rw [z_def, ← map_pow, h_rank_bound_4, map_one]
    have := IsPrimitiveRoot.orderOf z
    rwa [orderOf_eq_prime h_z_pow_eq coordinate_satisfies_H] at this
  have hconj : ∀ τ : Gal(Ω/K), τ z = z ∨ τ z * z = 1 := by
    intro τ
    let σ := (τ.restrictScalars F).restrictNormal (AlgebraicClosure F)
    have hσ : ∀ y, ι (σ y) = τ (ι y) := fun y => AlgEquiv.restrictNormal_commutes _ _ y
    have boolean_component_weight : ∀ y, (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj (σ y) =
        (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj y := fun y => by
      rw [valued_completion_apply, valued_completion_apply, hσ, spectral_mul_alg_norm_eq_spectral_norm, spectral_mul_alg_norm_eq_spectral_norm]
      exact (spectralNorm_eq_of_equiv τ _).symm
    rcases hD σ boolean_component_weight with h | h
    · left
      rw [z_def, ← hσ, h]
    · right
      rw [z_def, ← hσ, ← map_mul, h, map_one]
  set x := z - 1 with h_x_def
  have hx0 : x ≠ 0 := sub_ne_zero.mpr coordinate_satisfies_H
  have h_is_integral_4 : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  have hroots : ∀ y ∈ (minpoly K x).rootSet Ω, y = x ∨ y = z⁻¹ - 1 := by
    intro y hy
    rw [Polynomial.mem_rootSet] at hy
    have hm : minpoly K y = minpoly K x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_is_integral_4) hy.2
        (minpoly.monic h_is_integral_4)).symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).mp hm
    have hτ' : τ z - 1 = y := by simpa [AlgEquiv.smul_def, h_x_def] using hτ
    rcases hconj τ with h | h
    · left
      rw [← hτ', h]
    · right
      rw [← hτ', eq_inv_of_mul_eq_one_left h]
  have total_coeff_degree : (minpoly K x).natDegree ≤ 2 := by
    rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable K x)
      (IsAlgClosed.splits ((minpoly K x).map (algebraMap K Ω)))]
    calc Fintype.card ((minpoly K x).rootSet Ω)
        ≤ Fintype.card (({x, z⁻¹ - 1} : Finset Ω) : Set Ω) := by
          apply Set.card_le_card
          intro y hy
          rcases hroots y hy with h | h <;> simp [h]
      _ ≤ 2 := by
          simpa using (Finset.card_le_two (a := x) (b := z⁻¹ - 1))
  have h_last_component_7 : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos h_is_integral_4
  have ha0 := minpoly.coeff_zero_ne_zero h_is_integral_4 hx0
  obtain ⟨k, hk⟩ := adic_norm_is_power_of_abs_norm w _ ha0
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hN
  have hN1 : 1 < N := by
    rw [hN]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  set s := spectralNorm K Ω x with hs
  have hsn : s ^ (minpoly K x).natDegree = N ^ k := by
    rw [hs, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, hk, one_div,
      Real.rpow_inv_natCast_pow (zpow_nonneg (by linarith) _) h_last_component_7.ne']
  obtain ⟨m, hm⟩ : ∃ m : ℤ, s ^ 2 = N ^ m := by
    interval_cases h : (minpoly K x).natDegree
    · exact ⟨2 * k, by rw [zpow_mul', zpow_ofNat, ← hsn, pow_one]⟩
    · exact ⟨k, hsn⟩
  have hpz : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcyc : s ^ (p - 1) = N ^ (-local_deficiency w (p : F)) := by
    have h := nonarchimedean_v_p_eq_v_one_minus_z_pow (spectral_mul_alg_norm_def w) (spectral_mul_alg_norm_is_nonarchimedean w) hz
    have h2 : spectral_mul_alg_norm_def w (1 - z) = s := by rw [AbsoluteValue.map_sub, spectral_mul_alg_norm_eq_spectral_norm]
    rw [h2] at h
    rw [← h, spectral_mul_alg_norm_eq_spectral_norm, ← map_natCast (algebraMap K Ω), spectralNorm_extends,
      ← map_natCast (algebraMap F K), adic_norm_of_algebra_map_formula w _ hpz]
  have he1 : 0 < local_deficiency w (p : F) := by
    have cons_le_sum_pairs : w.valuation F (p : F) ≠ 0 := by simpa using hpz
    have h : WithZero.log (w.valuation F (p : F)) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log cons_le_sum_pairs, WithZero.exp_zero]
      exact hw
    unfold local_deficiency
    linarith
  have h1 : (s ^ 2) ^ (p - 1) = (s ^ (p - 1)) ^ 2 := by ring
  rw [hm, hcyc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
  have h2 := zpow_right_injective₀ (by linarith : 0 < N) hN1.ne' h1
  push_cast [Nat.cast_sub hp.one_le] at h2
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hm0 : m < 0 := by
    by_contra hc
    have hc' := not_lt.mp hc
    nlinarith
  nlinarith

theorem valuation_of_p_bounded_by_finite_rank (w : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : p.Prime) :
    local_deficiency w (p : F) ≤ finrank ℚ F := by
  rcases le_or_gt (local_deficiency w (p : F)) 0 with h0 | h0
  · exact h0.trans (Nat.cast_nonneg _)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, local_deficiency w (p : F) = m :=
    ⟨(local_deficiency w (p : F)).toNat, (Int.toNat_of_nonneg h0.le).symm⟩
  have w_pow_in_ring : (p : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcast : (p : F) = ((p : 𝓞 F) : F) := by simp
  have h1 : w.valuation F (p : F) ≠ 0 := by
    rw [hcast, HeightOneSpectrum.valuation_of_algebraMap]
    exact w.intValuation_ne_zero _ w_pow_in_ring
  have complex_sign_to_zmod2 : w.valuation F (p : F) = WithZero.exp (-(m : ℤ)) := by
    rw [← WithZero.exp_log h1]
    congr 1
    have : local_deficiency w (p : F) = -WithZero.log (w.valuation F (p : F)) := rfl
    omega
  have hdvd : w.asIdeal ^ m ∣ Ideal.span {(p : 𝓞 F)} := by
    rw [← HeightOneSpectrum.intValuation_le_pow_iff_dvd,
      ← HeightOneSpectrum.valuation_of_algebraMap (K := F)]
    convert complex_sign_to_zmod2.le using 2
    simp
  have hnorm : Ideal.absNorm (Ideal.span {(p : 𝓞 F)}) = p ^ finrank ℚ F := by
    rw [Ideal.absNorm_span_singleton, show (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) by simp,
      Algebra.norm_algebraMap, RingOfIntegers.rank]
    simp [Int.natAbs_pow]
  have h2 : Ideal.absNorm w.asIdeal ^ m ∣ p ^ finrank ℚ F := by
    rw [← hnorm, ← map_pow]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd)
  have hm1 : 1 ≤ m := by omega
  have h3 : Ideal.absNorm w.asIdeal ∣ p ^ finrank ℚ F := (dvd_pow_self _ (by omega)).trans h2
  obtain ⟨f, -, hfe⟩ := (Nat.dvd_prime_pow hp).1 h3
  have hlt := HeightOneSpectrum.one_lt_absNorm w
  have hf1 : f ≠ 0 := by
    rintro rfl
    simp [hfe] at hlt
  have hle : p ^ m ≤ p ^ finrank ℚ F :=
    calc p ^ m ≤ Ideal.absNorm w.asIdeal ^ m :=
          Nat.pow_le_pow_left (by rw [hfe]; exact Nat.le_self_pow hf1 p) m
      _ ≤ p ^ finrank ℚ F := Nat.le_of_dvd (pow_pos hp.pos _) h2
  have := (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
  omega

theorem serre_uniformity_intermediate_field_bound (w : HeightOneSpectrum (𝓞 F)) (p : ℕ) (hp : p.Prime)
    (hw : w.valuation F (p : F) < 1) :
    ∃ v : AbsoluteValue (AlgebraicClosure F) ℝ, IsNonarchimedean v ∧
      (∀ x : F, x ≠ 0 → v (algebraMap F _ x) = (Ideal.absNorm w.asIdeal : ℝ) ^ (-local_deficiency w x)) ∧
      ∀ (K : IntermediateField F (AlgebraicClosure F)), FiniteDimensional F K →
        ∀ ζ : AlgebraicClosure F, ζ ^ p = 1 → ζ ≠ 1 →
          (∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ) →
            (p : ℤ) - 1 ≤ finrank F K * local_deficiency w (p : F) := by
  have : Fact p.Prime := ⟨hp⟩
  let rule_kernel_hilbert_nullstellensatz_core := w.adicCompletion F
  let Ω := AlgebraicClosure rule_kernel_hilbert_nullstellensatz_core
  let ι := alg_closure_lift_to_adic w
  have hinj : Function.Injective ι := ι.toRingHom.injective
  have valued_completion_apply : ∀ y, (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj y = spectral_mul_alg_norm_def w (ι y) := fun _ => rfl
  refine ⟨(spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj, fun x y => ?_, fun x hx => ?_, ?_⟩
  · simp only [valued_completion_apply, map_add]
    exact spectral_mul_alg_norm_is_nonarchimedean w _ _
  · rw [valued_completion_apply, ι.commutes, IsScalarTower.algebraMap_apply F rule_kernel_hilbert_nullstellensatz_core Ω, spectral_mul_alg_norm_eq_spectral_norm, spectralNorm_extends,
      adic_norm_of_algebra_map_formula w x hx]
  intro L hL ζ h_rank_bound_4 hζ1 hD
  let _ : Algebra (AlgebraicClosure F) Ω := ι.toRingHom.toAlgebra
  have : IsScalarTower F (AlgebraicClosure F) Ω :=
    IsScalarTower.of_algebraMap_eq (fun x => (ι.commutes x).symm)
  have : CharZero rule_kernel_hilbert_nullstellensatz_core := charZero_of_injective_algebraMap (algebraMap F rule_kernel_hilbert_nullstellensatz_core).injective
  set z := ι ζ with z_def
  have coordinate_satisfies_H : z ≠ 1 := fun h => hζ1 (hinj (by rw [← z_def, h, map_one]))
  have hz : IsPrimitiveRoot z p := by
    have h_z_pow_eq : z ^ p = 1 := by rw [z_def, ← map_pow, h_rank_bound_4, map_one]
    have := IsPrimitiveRoot.orderOf z
    rwa [orderOf_eq_prime h_z_pow_eq coordinate_satisfies_H] at this
  let σ : Gal(Ω/rule_kernel_hilbert_nullstellensatz_core) → (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :=
    fun τ => (τ.restrictScalars F).restrictNormal (AlgebraicClosure F)
  have hσ : ∀ τ y, ι (σ τ y) = τ (ι y) := fun τ y => AlgEquiv.restrictNormal_commutes _ _ y
  have zv_pow_eq_one : ∀ τ y, (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj (σ τ y) =
      (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj y := fun τ y => by
    rw [valued_completion_apply, valued_completion_apply, hσ, spectral_mul_alg_norm_eq_spectral_norm, spectral_mul_alg_norm_eq_spectral_norm]
    exact (spectralNorm_eq_of_equiv τ _).symm
  have h_log_height_bound_5 : ∀ τ τ' : Gal(Ω/rule_kernel_hilbert_nullstellensatz_core), (∀ a ∈ L, σ τ a = σ τ' a) → τ z = τ' z := by
    intro τ τ' h
    have hmem : (σ τ)⁻¹ * σ τ' ∈ L.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro x hx
      rw [AlgEquiv.mul_apply, ← h x hx, AlgEquiv.aut_inv, AlgEquiv.symm_apply_apply]
    have hpres : ∀ y, (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj (((σ τ)⁻¹ * σ τ') y) =
        (spectral_mul_alg_norm_def w).comp (f := ι.toRingHom) hinj y := by
      intro y
      rw [AlgEquiv.mul_apply, ← zv_pow_eq_one τ, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, zv_pow_eq_one τ']
    have h1 := hD _ hmem hpres
    rw [AlgEquiv.mul_apply] at h1
    have h2 : σ τ' ζ = σ τ ζ := by
      have := congrArg (σ τ) h1
      rwa [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
    rw [z_def, ← hσ, ← hσ, h2]
  set x := z - 1 with h_x_def
  have hx0 : x ≠ 0 := sub_ne_zero.mpr coordinate_satisfies_H
  have h_is_integral_4 : IsIntegral rule_kernel_hilbert_nullstellensatz_core x := Algebra.IsIntegral.isIntegral x
  have := hL
  let Φ : (L →ₐ[F] AlgebraicClosure F) → Ω := fun φ =>
    if h : ∃ τ : Gal(Ω/rule_kernel_hilbert_nullstellensatz_core), ((σ τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp L.val) = φ
    then h.choose z - 1 else 0
  have hroots : ∀ y ∈ (minpoly rule_kernel_hilbert_nullstellensatz_core x).rootSet Ω, y ∈ Finset.univ.image Φ := by
    intro y hy
    rw [Polynomial.mem_rootSet] at hy
    have hm : minpoly rule_kernel_hilbert_nullstellensatz_core y = minpoly rule_kernel_hilbert_nullstellensatz_core x :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible h_is_integral_4) hy.2
        (minpoly.monic h_is_integral_4)).symm
    obtain ⟨τ, hτ⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).mp hm
    have hτ' : τ z - 1 = y := by simpa [AlgEquiv.smul_def, h_x_def] using hτ
    have hex : ∃ τ' : Gal(Ω/rule_kernel_hilbert_nullstellensatz_core), ((σ τ' : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp
        L.val) = (σ τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp L.val := ⟨τ, rfl⟩
    refine Finset.mem_image.mpr
      ⟨(σ τ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F).comp L.val, Finset.mem_univ _, ?_⟩
    simp only [Φ, hex, ↓reduceDIte]
    rw [← hτ', h_log_height_bound_5 _ τ]
    intro a ha
    have := AlgHom.congr_fun hex.choose_spec ⟨a, ha⟩
    simpa using this
  have total_coeff_degree : (minpoly rule_kernel_hilbert_nullstellensatz_core x).natDegree ≤ finrank F L := by
    rw [← Polynomial.card_rootSet_eq_natDegree (Algebra.IsSeparable.isSeparable rule_kernel_hilbert_nullstellensatz_core x)
      (IsAlgClosed.splits ((minpoly rule_kernel_hilbert_nullstellensatz_core x).map (algebraMap rule_kernel_hilbert_nullstellensatz_core Ω)))]
    calc Fintype.card ((minpoly rule_kernel_hilbert_nullstellensatz_core x).rootSet Ω)
        = ((minpoly rule_kernel_hilbert_nullstellensatz_core x).rootSet Ω).toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image Φ).card := by
          apply Finset.card_le_card
          intro y hy
          rw [Set.mem_toFinset] at hy
          exact hroots y hy
      _ ≤ Finset.univ.card := Finset.card_image_le
      _ = Nat.card (L →ₐ[F] AlgebraicClosure F) := by
          rw [Finset.card_univ, Nat.card_eq_fintype_card]
      _ ≤ finrank F L := card_algHom_le_finrank _ _ _
  have h_last_component_7 : 0 < (minpoly rule_kernel_hilbert_nullstellensatz_core x).natDegree := minpoly.natDegree_pos h_is_integral_4
  have ha0 := minpoly.coeff_zero_ne_zero h_is_integral_4 hx0
  obtain ⟨k, hk⟩ := adic_norm_is_power_of_abs_norm w _ ha0
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hN
  have hN1 : 1 < N := by
    rw [hN]
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w
  set s := spectralNorm rule_kernel_hilbert_nullstellensatz_core Ω x with hs
  set D := (minpoly rule_kernel_hilbert_nullstellensatz_core x).natDegree with hd_def
  have hsn : s ^ D = N ^ k := by
    rw [hs, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow, hk, one_div,
      Real.rpow_inv_natCast_pow (zpow_nonneg (by linarith) _) h_last_component_7.ne']
  have hpz : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hcyc : s ^ (p - 1) = N ^ (-local_deficiency w (p : F)) := by
    have h := nonarchimedean_v_p_eq_v_one_minus_z_pow (spectral_mul_alg_norm_def w) (spectral_mul_alg_norm_is_nonarchimedean w) hz
    have h2 : spectral_mul_alg_norm_def w (1 - z) = s := by rw [AbsoluteValue.map_sub, spectral_mul_alg_norm_eq_spectral_norm]
    rw [h2] at h
    rw [← h, spectral_mul_alg_norm_eq_spectral_norm, ← map_natCast (algebraMap rule_kernel_hilbert_nullstellensatz_core Ω), spectralNorm_extends,
      ← map_natCast (algebraMap F rule_kernel_hilbert_nullstellensatz_core), adic_norm_of_algebra_map_formula w _ hpz]
  have he1 : 0 < local_deficiency w (p : F) := by
    have cons_le_sum_pairs : w.valuation F (p : F) ≠ 0 := by simpa using hpz
    have h : WithZero.log (w.valuation F (p : F)) < 0 := by
      rw [← WithZero.exp_lt_exp, WithZero.exp_log cons_le_sum_pairs, WithZero.exp_zero]
      exact hw
    unfold local_deficiency
    linarith
  have h1 : (s ^ D) ^ (p - 1) = (s ^ (p - 1)) ^ D := by ring
  rw [hsn, hcyc, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at h1
  have h2 := zpow_right_injective₀ (by linarith : 0 < N) hN1.ne' h1
  push_cast [Nat.cast_sub hp.one_le] at h2
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hD1 : (1 : ℤ) ≤ D := by exact_mod_cast h_last_component_7
  have h_sum_le_height : (D : ℤ) ≤ finrank F L := by exact_mod_cast total_coeff_degree
  have transition_matrix_existence : k ≤ -1 := by
    by_contra hc
    have hc' : 0 ≤ k := by omega
    nlinarith
  nlinarith

end adic_spectral_norm
end valuation_height_bounds_4
