module
public import Proofs.torsion_bound_weierstrass
public import Proofs.height_valuation_bounds_2
public import Proofs.modular_vanishing_order
public import Proofs.hermitian_modular_forms
public import Proofs.valuation_subspace_bound
public import Proofs.coefficient_height_bounds
public import Proofs.height_valuation_lower_bound
public import Proofs.height_one_ramification
public import Proofs.fourth_root_floor_bound

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma cyclotomic_element_is_integral_over_integers {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ∈ cyclotomic_subring p) : IsIntegral ℤ z := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : cyclotomic_subring p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma cyclotomic_in_field_range {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (κ' : K →+* ℂ) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∀ x ∈ cyclotomic_subring p, x ∈ κ'.fieldRange := by
  have h1 : IsPrimitiveRoot (κ' ζ) p := hζ.map_of_injective κ'.injective
  have house_pow_le_pow_house : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one house_pow_le_pow_house
  have hle : cyclotomic_subring p ≤ κ'.fieldRange.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    show z ∈ κ'.fieldRange
    exact RingHom.mem_fieldRange.2 ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  exact fun x hx => hle hx

private lemma divisibility_preserved_under_embedding_j_invariant_torsion {R' K E : Type*} [CommRing R'] [Field K] [Field E] (σ : K →+* E)
    (f : R' →+* K) (Q : Polynomial (MvPolynomial (Fin 2) R')) (x₀ x₁ y : K) (e : ℕ)
    (log_height_division_bound : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (bivariate_polynomial_substitution f Q x₀).coeff i)
    (hy : (truncated_polynomial_transform (bivariate_polynomial_substitution f Q x₀) x₁ e).IsRoot y) :
    (∀ i, (X - C (σ x₁)) ^ ((Q.natDegree - i) * e) ∣ (bivariate_polynomial_substitution (σ.comp f) Q (σ x₀)).coeff i) ∧
      (truncated_polynomial_transform (bivariate_polynomial_substitution (σ.comp f) Q (σ x₀)) (σ x₁) e).IsRoot (σ y) := by
  have height_invariance_under_field_embedding : (bivariate_polynomial_substitution f Q x₀).map (mapRingHom σ) = bivariate_polynomial_substitution (σ.comp f) Q (σ x₀) := by
    unfold bivariate_polynomial_substitution
    rw [Polynomial.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← height_invariance_under_field_embedding, Polynomial.coeff_map]
    simpa using map_dvd (mapRingHom σ) (log_height_division_bound i)
  · rw [← height_invariance_under_field_embedding, ← truncated_transform_commutes_with_ring_map]
    exact hy.map

private lemma numeric_inequality_p_fourth_root {p N e E : ℕ} (hp : 10 ^ 40 ≤ p) (he : e ≤ 10 ^ 8 * N) {g : ℝ} (hg : 0 < g) :
    ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E)) ≤
      (E : ℝ) * ⌈g⌉₊ * ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  have h4 := fourth_root_floor_lower_bound hp
  have hN : (0 : ℝ) ≤ N := by positivity
  have coroot_commutes_with_other_e : (e : ℝ) ≤ 10 ^ 8 * N := by exact_mod_cast he
  have hX : (N : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 4) ≤
      (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hN]
  have hg' : g ≤ ⌈g⌉₊ := Nat.le_ceil g
  calc ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E))
        = E * g * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ E * ⌈g⌉₊ * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by gcongr

theorem main_height_bound_theorem_j_invariant_torsion {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modular_j_invariant_ratio (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = scaled_weierstrass_triple k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_card_le_2 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : Weierstrass_cyclotomic_data L M W p κ ζ) (pow_j_le_w : j_invariant_variant W = j 0) (γ₀ : SL(2, ℤ)) (h_tau0_nonneg : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_apply : ∀ c : ℕ, c = 0 ∨ c = 1728 → modular_values_in_subfield κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_poly_identity : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio (τ 1)) ^ e * H z)
    (h_result_13 : e ≤ A / p) (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_delta_bound_4 : ρ ≠ 0)
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ)
    (morphism_evaluation_at_points : ∀ w ∈ Z, valuation_log_at w (6 * p : L) = 0 ∧ 0 ≤ valuation_log_at w (j 0) ∧ 0 < g w ∧ g w ≤ valuation_log_at w (j 0 - j 1) ∧
                                   (∀ c : L, c = 0 ∨ c = 1728 → 0 < valuation_log_at w (j 0 - c) → g w ≤ valuation_log_at w (j 0 - c)) ∧
                                   ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
                                     ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    (∀ w' : HeightOneSpectrum (𝓞 M'), height_one_bound_condition p A (2 * N) ρ
      (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) w'
      ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * ∑ w ∈ Z,
        if lies_over_height_one w' w then g w * ramification_index_of_height_one (F := L) w' else 0)) ∧
    ∀ σ : M' →+* ℂ, log ‖σ ρ‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) *
      (log⁺ ‖σ (algebraMap L M' (j 0))‖ + log⁺ ‖σ (algebraMap L M' (j 1))‖ + log p ^ 3) := by
  have hι : ∀ x : L, κ' (algebraMap L M' x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply L M M']
    exact (RingHom.congr_fun hκ' _).trans (RingHom.congr_fun h_card_le_2 x)
  have hE : ∀ x ∈ cyclotomic_subring p, x ∈ κ'.fieldRange :=
    cyclotomic_in_field_range κ' (hζ.map_of_injective (algebraMap M M').injective)
  have hcoe : ∀ y : M', ((κ'.rangeRestrictFieldEquiv y : κ'.fieldRange) : ℂ) = κ' y := fun y =>
    RingHom.rangeRestrictFieldEquiv_apply_coe κ' y
  obtain ⟨Q, hQ, total_coeff_degree, hφ⟩ := kohnen_structure.monic_polynomial_factorization_j_invariant_torsion hR
  obtain ⟨φ₀, -, hφ₀, h_equiv_2⟩ := hφ (RingEquiv.refl _)
  have hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomic_subring p).subtype
      ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]) = ∏ ψ ∈ Finset.univ.filter
        (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t), (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    have h := h_equiv_2 z₁ z₂
    rw [RingEquiv.toRingHom_refl, RingHom.comp_id] at h
    simpa only [hφ₀ rfl] using h
  have hj0 : modular_j_invariant_ratio (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h_j_not_1728 : modular_j_invariant_ratio (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply ι.injective
    rw [h, map_ofNat]
  have hx : ∀ i, ((κ'.rangeRestrictFieldEquiv (algebraMap L M' (j i)) : κ'.fieldRange) : ℂ) =
      modular_j_invariant_ratio (τ i) := fun i => by rw [hcoe, hι, (hτ i).1]
  have h_ring_hypothesis : H (τ 1) ∈ κ'.fieldRange := by
    rw [← hρ]
    exact RingHom.mem_fieldRange.2 ⟨ρ, rfl⟩
  have norm_yt_bound : (⟨H (τ 1), h_ring_hypothesis⟩ : κ'.fieldRange) = κ'.rangeRestrictFieldEquiv ρ :=
    Subtype.ext ((hcoe ρ).trans hρ).symm
  obtain ⟨log_height_division_bound, bounded_integral_power_and_root⟩ := p_adic_root_multiplicity hR Q hQ hfac ψ hψ (τ 0) (τ 1) hj0 h_j_not_1728 e hle
    H hH.continuousAt h_poly_identity κ'.fieldRange hE _ _ (hx 0) (hx 1) h_ring_hypothesis
  rw [norm_yt_bound] at bounded_integral_power_and_root
  have hsymm : ∀ y : M', κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (κ'.rangeRestrictFieldEquiv y) = y := fun y => κ'.rangeRestrictFieldEquiv.symm_apply_apply y
  refine ⟨fun w' => ?_, fun σ => ?_⟩
  · obtain ⟨matrix_entry_decomp, h_aeval_zero_10⟩ := divisibility_preserved_under_embedding_j_invariant_torsion κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (cyclotomic_subfield_inclusion p κ'.fieldRange hE) Q _ _ _ e log_height_division_bound bounded_integral_power_and_root
    rw [hsymm, hsymm] at matrix_entry_decomp
    rw [hsymm, hsymm, hsymm] at h_aeval_zero_10
    have hθ : ∀ x, IsIntegral ℤ ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
        (cyclotomic_subfield_inclusion p κ'.fieldRange hE)) x) := fun x => by
      rw [← isIntegral_algHom_iff κ'.toIntAlgHom κ'.injective]
      have h : κ'.toIntAlgHom ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
          (cyclotomic_subfield_inclusion p κ'.fieldRange hE)) x) = (x : ℂ) := by
        show κ' (κ'.rangeRestrictFieldEquiv.symm (cyclotomic_subfield_inclusion p κ'.fieldRange hE x)) = (x : ℂ)
        rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
        rfl
      rw [h]
      exact cyclotomic_element_is_integral_over_integers x.2
    have hbase := schmidt_subspace_theorem_bound w' _ hθ Q hQ A p total_coeff_degree _ _ e matrix_entry_decomp ρ
      h_aeval_zero_10
    unfold height_one_bound_condition
    by_cases hex : ∃ w ∈ Z, lies_over_height_one w' w
    · obtain ⟨w, aeval_eq_3, hw'⟩ := hex
      have hsum : (∑ v ∈ Z, if lies_over_height_one w' v then g v * (ramification_index_of_height_one (F := L) w' : ℝ)
          else 0) = g w * ramification_index_of_height_one (F := L) w' := by
        rw [Finset.sum_eq_single w]
        · simp [hw']
        · intro v _ hvw
          have fatou_component : ¬ lies_over_height_one w' v := fun fatou_component => hvw (HeightOneSpectrum.ext (fatou_component.symm.trans hw'))
          simp [fatou_component]
        · intro h
          exact absurd aeval_eq_3 h
      let w'' : HeightOneSpectrum (𝓞 M) := HeightOneSpectrum.under (𝓞 M) w'
      have h₁ : lies_over_height_one w' w'' := rfl
      have h₂ : lies_over_height_one w'' w := by
        show Ideal.comap _ (Ideal.comap _ _) = w.asIdeal
        rw [← hw', Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      have hloc := main_height_lower_bound_j_invariant_torsion ι hp τ j ξ hτ hζ h_card_le_2 hΔ P pow_j_le_w γ₀ h_tau0_nonneg κ' hκ' h_apply hR ψ hψ e
        hle H hH h_poly_identity ρ hρ h_delta_bound_4 w w'' w' h₁ h₂ (g w) (morphism_evaluation_at_points w aeval_eq_3)
      have he : e ≤ 10 ^ 8 * N := h_result_13.trans (Nat.div_le_of_le_mul (by
        calc A ≤ 10 ^ 8 * p * N := hR.pole
          _ = p * (10 ^ 8 * N) := by ring))
      have cl_plus_aj_bound := numeric_inequality_p_fourth_root (E := ramification_index_of_height_one (F := M) w' * ramification_index_of_height_one (F := L) w'')
        hp he (morphism_evaluation_at_points w aeval_eq_3).2.2.1
      have hpb : height_one_weighted_sum p A w' (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) ≤ 0 := by
        unfold height_one_weighted_sum
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (add_nonpos (min_le_left _ _) (min_le_left _ _))
      rw [hsum, height_multiplicativity_j_invariant_torsion w w'' w' h₁ h₂]
      linarith
    · have hsum : (∑ v ∈ Z, if lies_over_height_one w' v then g v * (ramification_index_of_height_one (F := L) w' : ℝ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun v fatou_component => by
          simp [show ¬ lies_over_height_one w' v from fun h => hex ⟨v, fatou_component, h⟩]
      rw [hsum, mul_zero, mul_zero, add_zero]
      exact hbase
  · have h := logarithmic_height_inequality_j_invariant_torsion hp hR Q hQ
      (fun σ' => by
        obtain ⟨φ', h1, -, h3⟩ := hφ σ'
        exact ⟨φ', h1, h3⟩) κ'.fieldRange hE _ _ _ e log_height_division_bound bounded_integral_power_and_root
      (σ.comp κ'.rangeRestrictFieldEquiv.symm.toRingHom)
    simpa only [RingHom.comp_apply, hsymm] using h

end valuation_height_bounds_4.entropy_structure
