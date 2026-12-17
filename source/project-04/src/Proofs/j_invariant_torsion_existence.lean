module
public import Proofs.torsion_bound_weierstrass
public import Proofs.height_valuation_bounds_2
public import Proofs.modular_vanishing_order
public import Proofs.hermitian_modular_forms
public import Proofs.elliptic_j_invariant_torsion
public import Proofs.number_field_embedding_torsion
import Proofs.modular_construction_holds
import Mathlib.FieldTheory.AlgebraicClosure

@[expose] public section

namespace valuation_height_bounds_4.entropy_structure

open diophantine_approximation_height_bounds IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma eval_map_commutes_j_invariant_torsion {R K E : Type*} [CommRing R] [Field K] [Field E] (f : R →+* K)
    (σ : K →+* E) (Q : Polynomial (MvPolynomial (Fin 2) R)) (a : K) :
    (bivariate_polynomial_substitution f Q a).map (mapRingHom σ) = bivariate_polynomial_substitution (σ.comp f) Q (σ a) := by
  unfold bivariate_polynomial_substitution
  rw [Polynomial.map_map, MvPolynomial.comp_eval₂Hom]
  congr 2
  · ext x
    simp
  · funext i
    fin_cases i <;> simp

private lemma additive_character_is_algebraic (p : ℕ) [Fact p.Prime] :
    IsAlgebraic ℚ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
  refine (IsIntegral.of_pow (Fact.out : p.Prime).pos ?_).isAlgebraic
  rw [← AddChar.map_nsmul_eq_pow, show p • (1 : ZMod p) = 0 by simp, AddChar.map_zero_eq_one]
  exact isIntegral_one

private lemma number_field_embedding_is_algebraic_j_invariant_torsion {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (x : L) :
    IsAlgebraic ℚ (ι x) :=
  ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map ι.toRatAlgHom).isAlgebraic

private lemma analytic_value_is_algebraic {p : ℕ} [Fact p.Prime] {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (τ₀ τ₁ : ℍ) (h0 : modular_j_invariant_ratio τ₁ ≠ 0)
    (h_1728_ne_zero : modular_j_invariant_ratio τ₁ ≠ 1728) (e : ℕ)
    (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' τ₀ (ofComplex z)) τ₁ ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' τ₀ (ofComplex z)) τ₁)
    (H : ℂ → ℂ) (hH : ContinuousAt H τ₁)
    (h_poly_identity : ∀ᶠ z in nhds (τ₁ : ℂ), R ψ τ₀ (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio τ₁) ^ e * H z)
    (ha₀ : IsAlgebraic ℚ (modular_j_invariant_ratio τ₀)) (ha₁ : IsAlgebraic ℚ (modular_j_invariant_ratio τ₁)) :
    IsAlgebraic ℚ (H τ₁) := by
  obtain ⟨Q, hQ, -, hσ⟩ := kohnen_structure.monic_polynomial_factorization_j_invariant_torsion hR
  obtain ⟨φ, -, fiber_product_construction, hfac⟩ := hσ (RingEquiv.refl _)
  have h_adjoin_divisibility : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (cyclotomic_subring p).subtype
      ![modular_j_invariant_ratio z₁, modular_j_invariant_ratio z₂]) =
      ∏ ψ ∈ Finset.univ.filter (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t),
        (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    simpa [fiber_product_construction rfl] using hfac z₁ z₂
  set K := algebraicClosure ℚ ℂ
  have hcyc : ∀ x ∈ cyclotomic_subring p, x ∈ K := fun x hx =>
    (Subring.closure_le (t := K.toSubalgebra.toSubring)).2
      (by simpa [K, mem_algebraicClosure_iff] using additive_character_is_algebraic p) hx
  let exponential_growth_bound_height_bound_thue_siegel : cyclotomic_subring p →+* K := RingHom.codRestrict (cyclotomic_subring p).subtype K
    fun x => hcyc x.1 x.2
  let σ : K →+* (⊤ : Subfield ℂ) := RingHom.codRestrict K.val.toRingHom ⊤
    fun _ => Subfield.mem_top _
  have hE : ∀ x ∈ cyclotomic_subring p, x ∈ (⊤ : Subfield ℂ) := fun _ _ => Subfield.mem_top _
  let a₀ : K := ⟨modular_j_invariant_ratio τ₀, mem_algebraicClosure_iff.2 ha₀⟩
  let a₁ : K := ⟨modular_j_invariant_ratio τ₁, mem_algebraicClosure_iff.2 ha₁⟩
  have bounded_integral_power_and_root := (p_adic_root_multiplicity hR Q hQ h_adjoin_divisibility ψ hψ τ₀ τ₁ h0 h_1728_ne_zero e hle H hH h_poly_identity ⊤ hE
    (σ a₀) (σ a₁) rfl rfl (Subfield.mem_top _)).2
  have h_diff_on : bivariate_polynomial_substitution (cyclotomic_subfield_inclusion p ⊤ hE) Q (σ a₀) = (bivariate_polynomial_substitution exponential_growth_bound_height_bound_thue_siegel Q a₀).map (mapRingHom σ) := by
    rw [eval_map_commutes_j_invariant_torsion]
    rfl
  rw [h_diff_on, ← truncated_transform_commutes_with_ring_map, IsRoot.def, eval_map] at bounded_integral_power_and_root
  have h_nat_degree_bound_2 : (truncated_polynomial_transform (bivariate_polynomial_substitution exponential_growth_bound_height_bound_thue_siegel Q a₀) a₁ e).Monic :=
    truncated_transform_preserves_monic (hQ.map _) a₁ e
  have complex_sign_to_zmod2 := congrArg (fun y : (⊤ : Subfield ℂ) => (y : ℂ)) bounded_integral_power_and_root
  simp only [Subfield.coe_zero] at complex_sign_to_zmod2
  refine (IsIntegral.isAlgebraic ⟨_, h_nat_degree_bound_2, ?_⟩).restrictScalars ℚ
  rw [← complex_sign_to_zmod2]
  change _ = (⊤ : Subfield ℂ).subtype (eval₂ σ _ _)
  rw [hom_eval₂]
  rfl

theorem main_existence_theorem_j_invariant_torsion {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) {p : ℕ}
    [Fact p.Prime] (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modular_j_invariant_ratio (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = scaled_weierstrass_triple k p v (τ i))
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → cyclotomic_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → cyclotomic_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : kohnen_structure t N A r b β n m R)
    (effective_transfer_hyp : analytic_order_comparison t R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t)
    (hmo : modular_matrix_vanishing ψ (τ 0) (τ 1)) :
    ∃ (e : ℕ) (H : ℂ → ℂ) (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M)
      (W : WeierstrassCurve L) (P : Weierstrass_cyclotomic_data L M W p κ ζ) (γ₀ : SL(2, ℤ)) (M' : Type)
      (_ : Field M') (_ : NumberField M') (_ : Algebra M M') (κ' : M' →+* ℂ) (ρ : M'),
      IsPrimitiveRoot ζ p ∧ κ.comp (algebraMap L M) = ι ∧ W.Δ ≠ 0 ∧ j_invariant_variant W = j 0 ∧
      P.τ = γ₀ • τ 0 ∧ κ'.comp (algebraMap M M') = κ ∧
      (∀ c : ℕ, c = 0 ∨ c = 1728 → modular_values_in_subfield κ'.fieldRange p c) ∧
      κ' ρ = H (τ 1) ∧ ρ ≠ 0 ∧ AnalyticAt ℂ H (τ 1) ∧
      (∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
        R ψ (τ 0) (ofComplex z) = (modular_j_invariant_ratio (ofComplex z) - modular_j_invariant_ratio (τ 1)) ^ e * H z) ∧
      (∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
        AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
          (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1)) ∧
      e ≤ A / p := by
  have hp' : 1000 ≤ p := le_trans (by norm_num) hp
  have h0 : modular_j_invariant_ratio (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h_1728_ne_zero : modular_j_invariant_ratio (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1, ← map_ofNat ι 1728]
    exact ι.injective.ne (hτ 1).2.2.1
  obtain ⟨e, H, h_analytic_on_nhd_2, h_alg_indep_apply, h_poly_identity, hle, he⟩ :=
    modular_vanishing_factorization hR effective_transfer_hyp ψ hψ (τ 0) (τ 1) hmo h0 h_1728_ne_zero
  obtain ⟨M, _, _, _, _, _, κ, ζ, W, P, γ₀, hκ, hζ, hΔ, hj, hP⟩ :=
    existence_of_elliptic_point_for_j ι p hp' (τ 0) (j 0) (hτ 0).1 (hτ 0).2.1 (hτ 0).2.2.1
  have h_log_height_le_t : IsAlgebraic ℚ (H (τ 1)) := by
    refine analytic_value_is_algebraic hR ψ hψ (τ 0) (τ 1) h0 h_1728_ne_zero e hle H h_analytic_on_nhd_2.continuousAt h_poly_identity
      ?_ ?_
    · rw [← (hτ 0).1]
      exact number_field_embedding_is_algebraic_j_invariant_torsion ι (j 0)
    · rw [← (hτ 1).1]
      exact number_field_embedding_is_algebraic_j_invariant_torsion ι (j 1)
  have hW := seven_theta_modular_properties_conjunction
  obtain ⟨S₀, h_s0_prop, h_special_j, h_regulator_bound⟩ := finite_algebraic_set_for_special_j_values hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 symmetric_function_factorization_holds vector_q_expansion_conjecture_valuation_height_bounds_5_2 j_invariant_two_definitions_agree p
    (c := 0) (Or.inl rfl)
  obtain ⟨S₁, h_alg_set, special_j_set, hS₁⟩ := finite_algebraic_set_for_special_j_values hW.2.1 hW.2.2.1
    hW.2.2.2.2.2.1 symmetric_function_factorization_holds vector_q_expansion_conjecture_valuation_height_bounds_5_2 j_invariant_two_definitions_agree p
    (c := 1728) (Or.inr rfl)
  obtain ⟨M', _, _, _, κ', hκ', hS⟩ := number_field_embedding_extension_j_invariant_torsion κ
    (insert (H (τ 1)) (S₀ ∪ S₁)) ((h_s0_prop.union h_alg_set).insert _)
    (by
      rintro s (rfl | hs | hs)
      · exact h_log_height_le_t
      · exact h_special_j s hs
      · exact special_j_set s hs)
  obtain ⟨ρ, hρ⟩ := hS (Set.mem_insert _ _)
  have hmem : ∀ s ∈ S₀ ∪ S₁, s ∈ κ'.fieldRange := fun s hs =>
    RingHom.mem_fieldRange.2 (hS (Set.mem_insert_of_mem _ hs))
  refine ⟨e, H, M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, κ, ζ,
    W, P, γ₀, M', inferInstance, inferInstance, inferInstance, κ', ρ, hζ, hκ, hΔ, hj, hP, hκ',
    ?_, hρ, ?_, h_analytic_on_nhd_2, h_poly_identity, hle, he⟩
  · rintro c (rfl | rfl) γ k a b
    · exact ⟨hmem _ (Or.inl (h_regulator_bound γ k a b).1), hmem _ (Or.inl (h_regulator_bound γ k a b).2)⟩
    · exact ⟨hmem _ (Or.inr (hS₁ γ k a b).1), hmem _ (Or.inr (hS₁ γ k a b).2)⟩
  · rintro rfl
    exact h_alg_indep_apply (by rw [← hρ, map_zero])

end valuation_height_bounds_4.entropy_structure
