module
public import Proofs.weber_function_lattice
public import Proofs.sl2z_valuation_bounds
public import Proofs.sl2_integrality_bound
public import Proofs.lattice_equiv_j_invariant
public import Proofs.sl2_no_eigenvector
public import Proofs.lipschitz_upper_half_plane
public import Proofs.qexp_theta_products
public import Proofs.valuation_power_of_two
public import Proofs.modular_form_product

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private lemma six_p_not_in_valuation_ideal {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with reduction_coordinate_height_dichotomy | hpd
    · have := Nat.le_of_dvd (by norm_num) reduction_coordinate_height_dichotomy
      interval_cases l
      · norm_num at reduction_coordinate_height_dichotomy
      · norm_num at hl
    · exact ring_equiv_mul_div_identity ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

private noncomputable def valuation_via_embedding {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma valuation_from_height_one_spectrum_unfold {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (k : ιM.fieldRange) :
    valuation_via_embedding ιM w' k = WithZeroMulInt.toNNReal (e := 2) two_ne_zero
      (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm k)) := rfl

private lemma range_restrict_field_equiv_symm_apply {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma zeta_is_primitive_root_mod_p (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (std_add_char_zmod p) p := by
  have house_pow_le_pow_house : ∀ l : ℕ, std_add_char_zmod p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [std_add_char_zmod, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [house_pow_le_pow_house, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [house_pow_le_pow_house, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma ring_equiv_commutes_with_polynomial_eval {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S)
    (Q : Polynomial (MvPolynomial (Fin 2) R)) (x : Fin 2 → R) (y : R) :
    f ((Q.map (MvPolynomial.eval x)).eval y) =
      ((Q.map (MvPolynomial.map (f : R →+* S))).map (MvPolynomial.eval (f ∘ x))).eval (f y) := by
  have h : (MvPolynomial.eval (f ∘ x)).comp (MvPolynomial.map (f : R →+* S)) =
      (f : R →+* S).comp (MvPolynomial.eval x) := by
    ext <;> simp
  rw [Polynomial.map_map, h, ← Polynomial.map_map]
  exact (Polynomial.eval₂_at_apply (f : R →+* S) y).symm.trans (Polynomial.eval_map _ _).symm

open Classical in
theorem elliptic_curve_height_bound_valuation_height_bounds_5_7 (hT : axiom_bundle_for_modular_invariant_program) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, period_pair_matches_invariants ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : pseudodifferential_structure t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (h_norm_bound_5 : 5 ≤ l) (ring_equiv_mul_div_identity : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (incl_mem : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = std_add_char_zmod p)
    (preservation : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → perm_preserves_agreement_sets A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_j_invariant_ratio τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (h_perm_preserves_agr : ∀ i, perm_preserves_agreement_sets (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (sieve_bound : ∀ i, ιM (j₀ i) = modular_j_invariant_ratio (τ₀ i))
    (h_val_j0_eq_one : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1)
    (h_indexed_bound : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = power_of_twelve_p k p * scaled_weierstrass_triple k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (weber_function_value k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_x_nonneg : perm_preserves_agreement_sets X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_lattice_approx_conclusion : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → bounded_matrix_condition_valuation_height_bounds_5 ψ ((k : ℤ) • X₀)) :
    ∃ (Q : Polynomial (MvPolynomial (Fin 2) M)) (eval_zero_iff : M), Q.Monic ∧
      (∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((Q.coeff i).coeff s) ≤ 1) ∧ w'.valuation M eval_zero_iff = 1 ∧
      (Q.map (MvPolynomial.eval (fun i => algebraMap L M (algebraMap K L (j_invariant_variant (W i)))))).eval
        (algebraMap L M ρ * eval_zero_iff) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
        dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂] ((Q.coeff i).map ιM)‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  obtain ⟨h_prim, h_extra_hypothesis_4⟩ := hζ
  have h_nonneg : 7 ≤ p := by omega
  have h_not_in_ideal := six_p_not_in_valuation_ideal (Fact.out : p.Prime) hl h_norm_bound_5 ring_equiv_mul_div_identity q hq w hw w' hw'
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun v z => (power_of_twelve_p 0 p : ℂ) * scaled_weierstrass_triple 0 p v z with h_stabilizer_3
  let red : SL(2, ℤ) → SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have h_main_bound : ∀ γ : SL(2, ℤ), (red γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have analyticity_hyp : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ZMod p) (z : ℍ),
      Ξ v (γ • z) = Ξ ((red γ)⁻¹.1.mulVec v) z := by
    intro γ v z
    have h := hT.theta_covariance 0 p γ ((red γ)⁻¹.1.mulVec v) z
    rw [← h_main_bound, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h
    simp only [h_stabilizer_3, h]
  have alg_hom_result : ∀ (g : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → g.1.mulVec v ≠ 0 := by
    intro g v boolean_component_weight h
    apply boolean_component_weight
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel g,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have h_det_eq_d : ∀ v : Fin 2 → ZMod p, v ≠ 0 → MDiff (Ξ v) := fun v boolean_component_weight =>
    (hT.beta_seq_height_bound_5 0 p v boolean_component_weight).choose_spec.2.1
  set S : Finset SL(2, ZMod p) := Finset.univ.filter fun g => g ≠ 1 ∧ g ≠ -1 with hS
  have cone_satisfaction : ∀ g ∈ S, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (g⁻¹).1.mulVec a ≠ a ∧ (g⁻¹).1.mulVec a ≠ -a := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    refine sl2_no_eigenvector g⁻¹ (inv_ne_one.2 hg.2.1) fun h => hg.2.2 ?_
    rw [← inv_inv g, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! a ha using cone_satisfaction
  set b : SL(2, ZMod p) → Fin 2 → ZMod p := fun g => (g⁻¹).1.mulVec (a g) with hb
  have corollary_Q : ∀ g ∈ S, b g ≠ 0 := fun g hg => alg_hom_result _ _ (ha g hg).1
  have exists_nonzero_annihilator : ∀ i, ∃ h_dense_subspace : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (h_dense_subspace v) = power_of_twelve_p 0 p * scaled_weierstrass_triple 0 p v (τ₀ i) := by
    intro i
    choose! f hf using (preservation (τ₀ i) (A₀ i) (hA₀ i) (h_perm_preserves_agr i)).2 0
    exact ⟨f, hf⟩
  choose h_dense_subspace dominates_image_bound using exists_nonzero_annihilator
  set μ₀ := N * K₀ with hμ₀
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ g ∈ S, (Ξ (a g) z - ιM (h_dense_subspace i (b g))) ^ μ₀ with hT'
  have h_x0_ne_zero_2 : X₀ ≠ 0 := by
    rintro rfl
    simp [perm_preserves_agreement_sets] at h_x_nonneg
  have injective_smul : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' h_x0_ne_zero_2
  set s : Finset (Matrix (Fin 2) (Fin 2) ℤ) := (Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀ with h_s_def
  have hscard : s.card = K₀ := by
    rw [h_s_def, Finset.card_image_of_injective _ injective_smul, Nat.card_Icc]
    omega
  have hs : ∀ X ∈ s, bounded_matrix_condition_valuation_height_bounds_5 ψ X ∧ perm_preserves_agreement_sets X (τ₀ 0) (τ₀ 1) ∧ -X ∉ s := by
    intro X hX
    rw [h_s_def, Finset.mem_image] at hX
    obtain ⟨k, hk, rfl⟩ := hX
    rw [Finset.mem_Icc] at hk
    refine ⟨h_lattice_approx_conclusion k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin]
      have : (0 : ℤ) < k := by exact_mod_cast hk.1
      exact mul_pos (pow_pos this 2) h_x_nonneg.1
    · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : ℂ) * h_x_nonneg.2
    · rw [h_s_def, Finset.mem_image]
      rintro ⟨k', hk', h⟩
      rw [Finset.mem_Icc] at hk'
      have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
      rcases smul_eq_zero.1 h' with h'' | h''
      · omega
      · exact h_x0_ne_zero_2 h''
  set derivative_bilinear_form := ιM.fieldRange
  set v' := valuation_via_embedding ιM w' with hv'
  have hKx : ∀ x : M, ιM x ∈ derivative_bilinear_form := fun x => ιM.mem_fieldRange_self x
  have h_v_prime_eq : ∀ x : M, v' ⟨ιM x, hKx x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
    intro x
    rw [hv', valuation_from_height_one_spectrum_unfold, range_restrict_field_equiv_symm_apply]
  have h_valuation_equiv : ∀ x : M, v' ⟨ιM x, hKx x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := fun x => by
    rw [h_v_prime_eq]
    exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two
  have group_morphism_eq_of_hom_eq : valuation_from_height_spectrum ιM w' derivative_bilinear_form hKx v' := by
    intro x hx
    rw [h_v_prime_eq]
    apply NNReal.coe_injective
    rw [valuation_as_power_of_two w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]
  set A : Subring ℂ := v'.integer.map derivative_bilinear_form.subtype
  have h_mem_set_5 : ∀ z ∈ A, ∃ h : z ∈ derivative_bilinear_form, v' ⟨z, h⟩ ≤ 1 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩
  have bounded_dep_implies_mem : ∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A := fun x hx =>
    Subring.mem_map.2 ⟨⟨ιM x, hKx x⟩, (h_valuation_equiv x).2 hx, rfl⟩
  have house_pow_le_pow_house : h_prim ^ p = 1 :=
    ιM.injective (by rw [map_pow, h_extra_hypothesis_4, (zeta_is_primitive_root_mod_p p).pow_eq_one, map_one])
  have root_in_integral_closure : (cyclotomic_subring p : Set ℂ) ⊆ A := by
    have h_v_zeta_eq_one : w'.valuation M h_prim ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, house_pow_le_pow_house, map_one])
    have hmem : std_add_char_zmod p ∈ A := h_extra_hypothesis_4 ▸ bounded_dep_implies_mem h_prim h_v_zeta_eq_one
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  have hprim : IsPrimitiveRoot h_prim p :=
    IsPrimitiveRoot.of_map_of_injective (f := ιM) (by rw [h_extra_hypothesis_4]; exact zeta_is_primitive_root_mod_p p)
      ιM.injective
  have h_pos_zero_two : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : red γ = 1 := Subtype.ext (by rw [h_main_bound, hγ]; rfl)
    simp only [hT', analyticity_hyp, h1, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have exp_nilpotent_intertiner : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), qparam_expansion_property p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ derivative_bilinear_form, v' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := qexp_of_theta_product hT.beta_seq_height_bound_5 A root_in_integral_closure S
      (fun g => (red γ)⁻¹.1.mulVec (a g)) (fun g hg => alg_hom_result _ _ (ha g hg).1)
      (fun g => ιM (h_dense_subspace i (b g))) (fun g hg => bounded_dep_implies_mem _ (height_one_valuation_bound_valuation_height_bounds_5 hT ιM p w' hl
        (τ₀ i) (A₀ i) (hA₀ i) (h_perm_preserves_agr i) 0 (b g) (corollary_Q g hg) _ (dominates_image_bound i _ (corollary_Q g hg)))) μ₀
    refine ⟨B, φ, ?_, fun k => h_mem_set_5 _ (hφ k)⟩
    convert hE using 2 with z
    simp only [hT']
    simp only [analyticity_hyp]
    rfl
  have h_j_bound_2 : ∀ i (γ : SL(2, ℤ)),
      (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ i ≠ γ • τ₀ i) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₀ i) ≤ ε →
        ‖T i z‖ ≤ C * ε ^ (N * s.card) := by
    intro i γ hγ
    have h_bound_instance : red γ ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hγ γ ?_ rfl, fun h => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← h_main_bound, h]
        rfl
      · have hneg : red (-γ) = -red γ := by
          ext i j
          simp [red]
        rw [← h_main_bound, hneg, h, neg_neg]
        rfl
    obtain ⟨ha0, -, -⟩ := ha _ h_bound_instance
    set g := red γ
    set f : ℍ → ℂ := fun z => Ξ (a g) z - ιM (h_dense_subspace i (b g))
    have rational_in_zmultiples_implies_zero : f (γ • τ₀ i) = 0 := by
      show Ξ (a g) (γ • τ₀ i) - ιM (h_dense_subspace i (b g)) = 0
      rw [analyticity_hyp, sub_eq_zero, dominates_image_bound i _ (corollary_Q g h_bound_instance)]
    obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ :=
      locally_lipschitz_on_upper_half_plane ((h_det_eq_d _ ha0).sub mdifferentiable_const) (γ • τ₀ i)
    set h_to_c_map : ℍ → ℂ := fun z => ∏ g' ∈ S.erase g, (Ξ (a g') z - ιM (h_dense_subspace i (b g'))) ^ μ₀
    have h_transform_set : Continuous h_to_c_map := continuous_finsetProd _ fun g' hg' =>
      ((h_det_eq_d _ (ha g' (Finset.mem_of_mem_erase hg')).1).continuous.sub continuous_const).pow _
    obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 h_transform_set (γ • τ₀ i) 1 one_pos
    refine ⟨(max C₁ 0) ^ μ₀ * (‖h_to_c_map (γ • τ₀ i)‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
    have moller_character_formula : 0 ≤ dist z (γ • τ₀ i) := dist_nonneg
    have hz₁ : dist z (γ • τ₀ i) < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
    have hz₂ : dist z (γ • τ₀ i) < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
    have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
      calc ‖f z‖ = ‖f z - f (γ • τ₀ i)‖ := by rw [rational_in_zmultiples_implies_zero, sub_zero]
        _ ≤ C₁ * dist z (γ • τ₀ i) := hC₁ z hz₁
        _ ≤ max C₁ 0 * dist z (γ • τ₀ i) := mul_le_mul_of_nonneg_right (le_max_left _ _) moller_character_formula
        _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
    have h_witness_8 : ‖h_to_c_map z‖ ≤ ‖h_to_c_map (γ • τ₀ i)‖ + 1 := by
      have h := hR₂ z hz₂
      rw [dist_eq_norm] at h
      linarith [norm_sub_norm_le (h_to_c_map z) (h_to_c_map (γ • τ₀ i))]
    have hsplit : T i z = f z ^ μ₀ * h_to_c_map z :=
      (Finset.mul_prod_erase S (fun g' => (Ξ (a g') z - ιM (h_dense_subspace i (b g'))) ^ μ₀) h_bound_instance).symm
    rw [hscard, ← hμ₀, hsplit, norm_mul, norm_pow]
    calc ‖f z‖ ^ μ₀ * ‖h_to_c_map z‖ ≤ (max C₁ 0 * ε) ^ μ₀ * (‖h_to_c_map (γ • τ₀ i)‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_witness_8 (norm_nonneg _)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (moller_character_formula.trans hz)) _)
      _ = (max C₁ 0) ^ μ₀ * (‖h_to_c_map (γ • τ₀ i)‖ + 1) * ε ^ μ₀ := by rw [mul_pow]; ring
  obtain ⟨Q, h_witness_exists, h_val_le_one, h_vanishing_5, h_polynomial_case⟩ := existence_of_vanishing_multivariate_polynomial_valuation_height_bounds_5 hT.q_expansion_valuation_bounds hprim hR ψ hψ derivative_bilinear_form hKx v'
    group_morphism_eq_of_hom_eq s hs (h_pos_zero_two 0) (h_pos_zero_two 1) (exp_nilpotent_intertiner 0) (exp_nilpotent_intertiner 1) (h_j_bound_2 0) (h_j_bound_2 1)
  have j_not_in_k : ∀ i, modular_j_invariant_ratio (τ i) = ιM (algebraMap L M (algebraMap K L (j_invariant_variant (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, lattice_bound, -⟩ := hτ i
    rw [j_invariant_equality_for_weierstrass_curve hT.j_invariant_ratio _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) lattice_bound,
      ← RingHom.comp_apply ιM, incl_mem, j_invariant_variant, j_invariant_variant, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  set t : Fin 2 → M := fun i =>
    ∏ g ∈ S, (algebraMap L M (weber_function_value 0 p (W i) (e i (a g))) - h_dense_subspace i (b g)) ^ μ₀ with ht
  have iota_algebra_map : ∀ i, ιM (t i) = T i (τ i) := by
    intro i
    simp only [ht, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun g hg => ?_
    rw [← RingHom.comp_apply ιM, incl_mem,
      weber_function_analytic_identity ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) 0 (a g) (ha g hg).1]
  have htu : ∀ i, w'.valuation M (t i) = 1 := by
    intro i
    simp only [ht, map_prod, map_pow]
    refine Finset.prod_eq_one fun g hg => ?_
    obtain ⟨ha0, kernel_nonzero, hne'⟩ := ha g hg
    obtain ⟨x, hx, hxv⟩ := h_indexed_bound i 0 (a g) ha0
    have hxe : x = h_dense_subspace i (a g) := ιM.injective (by rw [hx, dominates_image_bound i _ ha0])
    have hsep := valuation_of_difference_of_j_invariants hT ιM p h_nonneg w' h_not_in_ideal (τ₀ i) (j₀ i) (sieve_bound i) (h_val_j0_eq_one i).1
      (h_val_j0_eq_one i).2 (h_dense_subspace i) (dominates_image_bound i) (a g) (b g) ha0 (corollary_Q g hg) (Ne.symm kernel_nonzero)
      (fun h => hne' (neg_eq_iff_eq_neg.2 h).symm)
    rw [hxe] at hxv
    have hd : algebraMap L M (weber_function_value 0 p (W i) (e i (a g))) - h_dense_subspace i (b g) =
        (h_dense_subspace i (a g) - h_dense_subspace i (b g)) - (h_dense_subspace i (a g) - algebraMap L M (weber_function_value 0 p (W i) (e i (a g)))) := by
      ring
    rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv), hsep,
      one_pow]
  set inverse_complexity_factor := ιM.rangeRestrictFieldEquiv
  have inverse_complexity_symm : ∀ k : derivative_bilinear_form, ιM (inverse_complexity_factor.symm k) = k := fun k => ιM.rangeRestrictFieldEquiv_apply_symm_apply k
  have total_coeff_degree : (Q.map (MvPolynomial.map (inverse_complexity_factor.symm : derivative_bilinear_form →+* M))).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ inverse_complexity_factor.symm.injective) Q
  refine ⟨Q.map (MvPolynomial.map (inverse_complexity_factor.symm : derivative_bilinear_form →+* M)), t 0 * t 1, h_witness_exists.map _, fun i s' => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  · rw [Polynomial.coeff_map, MvPolynomial.coeff_map]
    have h := h_val_le_one i s'
    rwa [hv', valuation_from_height_one_spectrum_unfold, WithZeroMulInt.toNNReal_le_one_iff one_lt_two] at h
  · have h₁ : ∀ i, modular_j_invariant_ratio (τ i) ∈ derivative_bilinear_form := fun i => by
      rw [j_not_in_k i]
      exact hKx _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ derivative_bilinear_form := by
      rw [← iota_algebra_map 0, ← iota_algebra_map 1, ← hρ, ← incl_mem, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact hKx _
    have hx : (fun i => algebraMap L M (algebraMap K L (j_invariant_variant (W i)))) =
        inverse_complexity_factor.symm ∘ ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩] := by
      funext i
      apply ιM.injective
      fin_cases i <;> simp [inverse_complexity_symm, j_not_in_k]
    have hyv : algebraMap L M ρ * (t 0 * t 1) = inverse_complexity_factor.symm ⟨_, hy⟩ := by
      apply ιM.injective
      rw [inverse_complexity_symm]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, iota_algebra_map 0, iota_algebra_map 1, ← RingHom.comp_apply ιM, incl_mem, hρ, mul_assoc]
    rw [hx, hyv, ← ring_equiv_commutes_with_polynomial_eval, h_polynomial_case (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  · obtain ⟨C, r₀, hr₀, homogeneous_poly_eval_bound_galois_valuation_analytic_structure⟩ := h_vanishing_5 i
    refine ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    have is_unit_preserved_under_ring_map : ((Q.map (MvPolynomial.map (inverse_complexity_factor.symm : derivative_bilinear_form →+* M))).coeff i).map ιM =
        MvPolynomial.map derivative_bilinear_form.subtype (Q.coeff i) := by
      rw [Polynomial.coeff_map, MvPolynomial.map_map]
      rw [show ιM.comp (inverse_complexity_factor.symm : derivative_bilinear_form →+* M) = derivative_bilinear_form.subtype from RingHom.ext fun k => inverse_complexity_symm k]
    rw [is_unit_preserved_under_ring_map, total_coeff_degree, hμ₀, ← hscard]
    exact homogeneous_poly_eval_bound_galois_valuation_analytic_structure z₁ z₂ ε hε h₁ h₂

end valuation_height_bounds_4
