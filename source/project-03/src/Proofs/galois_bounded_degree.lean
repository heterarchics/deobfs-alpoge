module
public import Proofs.height_discriminant_bounds

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open IntermediateField Polynomial Module

private lemma conjugate_fixes_prime_ideal {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {γ δ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hδ : ∀ x : K, δ x = x)
    (hγ : geometrically_integral_proper_over_spec.has_good_galois_action w γ) :
    geometrically_integral_proper_over_spec.has_good_galois_action w ((δ.trans γ).trans δ.symm) := by
  obtain ⟨p, hp, e, he, h_gamma_remainder⟩ := hγ
  refine ⟨p, hp, e.comp (δ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun z => ?_,
    fun z hz => ?_⟩
  · simpa [hδ] using he z
  · have h := h_gamma_remainder (δ z) hz
    simpa using h

private lemma automorphism_fixes_adjoin_pointwise {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x = x) :
    ∀ x ∈ adjoin K S, γ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hγ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma automorphism_preserves_adjoin {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x ∈ adjoin K S) :
    ∀ x ∈ adjoin K S, γ x ∈ adjoin K S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x =>
    rw [show (algebraMap K (AlgebraicClosure ℚ)) x = (x : AlgebraicClosure ℚ) from rfl, hγ x]
    exact IntermediateField.algebraMap_mem _ x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma factorial_mul_le_factorial_mul {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    a * m.factorial ≤ (a * m).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h1 : m.factorial ≤ (a * m).factorial := Nat.factorial_le (Nat.le_mul_of_pos_left m ha)
    have h2 : (a * m + 1).factorial ≤ ((a + 1) * m).factorial := Nat.factorial_le (by nlinarith)
    have h3 : 2 ≤ a * m + 1 := by nlinarith
    rw [Nat.factorial_succ] at h2
    nlinarith

public theorem galois_extension_with_bounded_degree_exists : exists_galois_extension_statement := by
  intro K L _ hKL
  classical
  set frobenius_lift_framework : IntermediateField K (AlgebraicClosure ℚ) := extendScalars hKL
  have : FiniteDimensional ℚ frobenius_lift_framework := inferInstanceAs (FiniteDimensional ℚ L)
  have : FiniteDimensional K frobenius_lift_framework := FiniteDimensional.right ℚ K frobenius_lift_framework
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K frobenius_lift_framework
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K frobenius_lift_framework
  set a : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have h_a_le_l : a ∈ L := α.2
  have hai : IsIntegral K a := (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K frobenius_lift_framework _)
  set f := minpoly K a
  have hfα : minpoly K α = f := IntermediateField.minpoly_eq α
  have rational_in_zmultiples_implies_zero : f ≠ 0 := minpoly.ne_zero hai
  have hsep : f.Separable := (minpoly.irreducible hai).separable
  have hsplit : (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  set E := adjoin K (f.rootSet (AlgebraicClosure ℚ))
  have h_root_set : a ∈ f.rootSet (AlgebraicClosure ℚ) := mem_rootSet.2 ⟨rational_in_zmultiples_implies_zero, minpoly.aeval K a⟩
  have frobenius_lift_eq : frobenius_lift_framework = K⟮a⟯ := by
    have h := congrArg (IntermediateField.map frobenius_lift_framework.val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, eq_comm] at h
  have hm : finrank K frobenius_lift_framework = f.natDegree := by
    rw [← finrank_top', ← hα, adjoin.finrank (IsIntegral.of_finite K α), hfα]
  have : FiniteDimensional K E :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have finrank_bound_3 : finrank K E ≤ f.natDegree.factorial := by
    have : Fact (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := ⟨hsplit⟩
    have : f.IsSplittingField K E := adjoin_rootSet_isSplittingField hsplit
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsep,
      ← card_rootSet_eq_natDegree hsep hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f (AlgebraicClosure ℚ))
  refine ⟨E.restrictScalars ℚ, ?_, inferInstanceAs (FiniteDimensional ℚ E), ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ frobenius_lift_framework := hx
    rw [frobenius_lift_eq] at hx'
    exact adjoin_simple_le_iff.2 (subset_adjoin _ _ h_root_set) hx'
  · have h1 : finrank ℚ (E.restrictScalars ℚ) = finrank ℚ K * finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    have h2 : finrank ℚ L = finrank ℚ K * finrank K frobenius_lift_framework := (Module.finrank_mul_finrank ℚ K frobenius_lift_framework).symm
    have hK : 1 ≤ finrank ℚ K := Module.finrank_pos
    have finrank_pos_7 : 1 ≤ finrank K frobenius_lift_framework := Module.finrank_pos
    rw [h1, h2]
    calc finrank ℚ K * finrank K E ≤ finrank ℚ K * (finrank K frobenius_lift_framework).factorial := by
          rw [hm]; exact Nat.mul_le_mul_left _ finrank_bound_3
      _ ≤ _ := factorial_mul_le_factorial_mul hK finrank_pos_7
  · intro σ hσ x hx
    refine automorphism_preserves_adjoin σ hσ (fun r hr => subset_adjoin _ _ ?_) x hx
    let alg_closure_automorphism : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure ℚ :=
      { (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) with commutes' := fun x => hσ x }
    refine mem_rootSet.2 ⟨rational_in_zmultiples_implies_zero, ?_⟩
    have h := Polynomial.aeval_algHom_apply alg_closure_automorphism r f
    rw [(mem_rootSet.1 hr).2, map_zero] at h
    exact h
  · intro w hw γ h_intro_3 h_intro_var_51 x hx
    refine automorphism_fixes_adjoin_pointwise γ h_intro_3 (fun r hr => ?_) x hx
    have hr' : minpoly K r = minpoly K a :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) (mem_rootSet.1 hr).2
        (minpoly.monic hai)).symm
    have : IsAlgClosure K (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
    obtain ⟨δ, hδ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (AlgebraicClosure ℚ)).1 hr'
    set restricted_x := δ.restrictScalars ℚ
    have h_delta_lower_bound : ∀ x : K, restricted_x x = x := fun x => δ.commutes x
    have h_trans_self_inv : ∀ x : K, ((restricted_x.trans γ).trans restricted_x.symm) x = x := by
      intro x
      simp only [AlgEquiv.trans_apply, h_delta_lower_bound, h_intro_3]
      exact restricted_x.symm_apply_eq.2 (h_delta_lower_bound x).symm
    have hfix := hw _ h_trans_self_inv (conjugate_fixes_prime_ideal h_delta_lower_bound h_intro_var_51) a h_a_le_l
    simp only [AlgEquiv.trans_apply] at hfix
    have h := (restricted_x.symm_apply_eq.1 hfix).symm
    rw [← show restricted_x a = r from hδ]
    exact h.symm
end bounded_height_framework.gaussian_theta_transformations
