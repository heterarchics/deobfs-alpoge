import Proofs.quotient_ring_lift

namespace abelian_variety_computability.torque_structure

open CategoryTheory AlgebraicGeometry MonObj MvPolynomial valuation_height_bounds_3.derivation_height_main

noncomputable section

namespace scheme_lifts_and_open_cover

variable {K : setup_hypotheses_bundle} {r : ℕ} {κ : Type} {ρ : κ → MvPolynomial (Fin (r + 1)) K} {G : torque_structure K}
  {T : functor_structure ρ}
  {ψ : ∀ (R : Type) [CommRing R] [Algebra K R], T.tree_truncation_data R ≃+ Additive (Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K R)) ⟶ G.X)}

private theorem aeval_homogeneous_scaling_valuation_subring_evaluation_bounds {L : Type} [CommRing L] [Algebra K L] {p : MvPolynomial (Fin (r + 1)) K}
    {n : ℕ} (h : p.IsHomogeneous n) (a : L) (x : Fin (r + 1) → L) : aeval (a • x) p = a ^ n * aeval x p := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

private def homogenize_by_variable (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) : MvPolynomial (Fin (r + 1)) K :=
  ∑ k ∈ Finset.range (q.totalDegree + 1), X o ^ (q.totalDegree - k) * homogeneousComponent k q

private theorem homogenized_is_homogeneous_derivation_height_main (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) :
    (homogenize_by_variable o q).IsHomogeneous q.totalDegree :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    convert (isHomogeneous_X_pow (R := K) o (q.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k q) using 1
    exact (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm

private theorem aeval_homogenized_scaling (o : Fin (r + 1)) (q : MvPolynomial (Fin (r + 1)) K) {L : Type} [Field L]
    [Algebra K L] (y : Fin (r + 1) → L) (hy : y o ≠ 0) :
    aeval y (homogenize_by_variable o q) = y o ^ q.totalDegree * aeval ((y o)⁻¹ • y) q := by
  set x := (y o)⁻¹ • y
  have hy' : y = y o • x := by rw [smul_smul, mul_inv_cancel₀ hy, one_smul]
  have e : ∀ k, aeval y (homogeneousComponent k q) = y o ^ k * aeval x (homogeneousComponent k q) := fun k => by
    rw [← aeval_homogeneous_scaling_valuation_subring_evaluation_bounds (homogeneousComponent_isHomogeneous k q), ← hy']
  calc aeval y (homogenize_by_variable o q)
      = ∑ k ∈ Finset.range (q.totalDegree + 1), y o ^ q.totalDegree * aeval x (homogeneousComponent k q) := by
        rw [homogenize_by_variable, map_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [map_mul, map_pow, aeval_X, e, ← _root_.mul_assoc, ← pow_add,
          Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ = y o ^ q.totalDegree * aeval x q := by
        rw [← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]

private theorem closed_set_finite_polynomial_char (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) (X : Set G.X.left) (hX : IsClosed X) {o : Fin (r + 1)}
    (ho : T.good_parametrization_structure o) : ∃ Q : Finset (MvPolynomial (Fin (r + 1)) K), ∀ (P : T.tree_truncation_data hypothesis_bundle_discriminant_height_main) x, T.solution_point_data P o x →
      (Set.range (ψ hypothesis_bundle_discriminant_height_main P).toMul.left ⊆ X ↔ ∀ q ∈ Q, aeval x q = 0) := by
  classical
  let Z : Set (PrimeSpectrum (section_map_from_spec_open ρ o)) := away_to_function_field_ring_hom ψ ho ⁻¹' X
  have morphism_evaluation_at_points : IsClosed Z := hX.preimage (away_to_function_field_ring_hom ψ ho).continuous
  let J' : Ideal (MvPolynomial (Fin (r + 1)) K) := (PrimeSpectrum.vanishingIdeal Z).comap (Ideal.Quotient.mk _)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian J'
  refine ⟨s, fun P x h => ?_⟩
  set φ := lift_chart_to_prime x (T.valuation_condition_equiv_invariance h).1 (T.valuation_condition_equiv_invariance h).2
  have hP := psi_left_factors_through_spec_map ho hψ h
  obtain ⟨x₀⟩ : Nonempty (Spec (.of hypothesis_bundle_discriminant_height_main)) := inferInstanceAs (Nonempty (PrimeSpectrum hypothesis_bundle_discriminant_height_main))
  have hsub : Subsingleton (Spec (.of hypothesis_bundle_discriminant_height_main)) := inferInstanceAs (Subsingleton (PrimeSpectrum hypothesis_bundle_discriminant_height_main))
  have hrange : Set.range (ψ hypothesis_bundle_discriminant_height_main P).toMul.left ⊆ X ↔ (ψ hypothesis_bundle_discriminant_height_main P).toMul.left x₀ ∈ X :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨z, hz⟩ => hz ▸ Subsingleton.elim x₀ z ▸ H⟩
  have hx0 : x₀.asIdeal = ⊥ := (Ideal.eq_bot_or_top x₀.asIdeal).resolve_right x₀.2.ne_top
  have e1 : Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set _) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, morphism_evaluation_at_points.closure_eq]
  have hx : (ψ hypothesis_bundle_discriminant_height_main P).toMul.left x₀ =
      away_to_function_field_ring_hom ψ ho (PrimeSpectrum.comap (φ : section_map_from_spec_open ρ o →+* hypothesis_bundle_discriminant_height_main) x₀) := by
    rw [hP]; rfl
  have key : ∀ b : section_map_from_spec_open ρ o,
      b ∈ (PrimeSpectrum.comap (φ : section_map_from_spec_open ρ o →+* hypothesis_bundle_discriminant_height_main) x₀).asIdeal ↔ φ b = 0 := fun b => by
    change b ∈ Ideal.comap (φ : section_map_from_spec_open ρ o →+* hypothesis_bundle_discriminant_height_main) x₀.asIdeal ↔ _
    rw [Ideal.mem_comap, hx0, Ideal.mem_bot]; rfl
  have hφ : ∀ q, φ (Ideal.Quotient.mk _ q) = aeval x q := fun q => Ideal.Quotient.lift_mk _ _ _
  rw [hrange, hx]
  change PrimeSpectrum.comap (φ : section_map_from_spec_open ρ o →+* hypothesis_bundle_discriminant_height_main) x₀ ∈ Z ↔ _
  rw [e1, PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro H q hq
    have hq' : q ∈ J' := hs ▸ Submodule.subset_span hq
    rw [← hφ, ← key]
    exact H hq'
  · intro H b hb
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [SetLike.mem_coe, key, hφ]
    have hq : q ∈ J' := hb
    have hle := (Submodule.span_le (p := RingHom.ker (aeval x : MvPolynomial (Fin (r + 1)) K →ₐ[K] hypothesis_bundle_discriminant_height_main))).2
      fun q hq => RingHom.mem_ker.2 (H q hq)
    rw [← hs] at hq
    exact RingHom.mem_ker.1 (hle hq)

theorem closed_set_polynomial_characterization_scheme_lifts_and_open_cover (hψ : commutes_with_ring_map_linear_recurrence_and_polynomial_bounds T ψ) (X : Set G.X.left) (hX : IsClosed X) :
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), abelian_function_data σ ∧
      ∀ P y, T.compatibility_condition_extension_data_boundedness P y → (Set.range (ψ hypothesis_bundle_discriminant_height_main P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0) := by
  classical
  have h_log_height_nonneg_2 : ∀ o, T.good_parametrization_structure o → ∃ Q : Finset (MvPolynomial (Fin (r + 1)) K), ∀ (P : T.tree_truncation_data hypothesis_bundle_discriminant_height_main) x,
      T.solution_point_data P o x → (Set.range (ψ hypothesis_bundle_discriminant_height_main P).toMul.left ⊆ X ↔ ∀ q ∈ Q, aeval x q = 0) :=
    fun o ho => closed_set_finite_polynomial_char hψ X hX ho
  choose Q hQ using h_log_height_nonneg_2
  let Q' : Fin (r + 1) → Finset (MvPolynomial (Fin (r + 1)) K) := fun o => if ho : T.good_parametrization_structure o then Q o ho else ∅
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma Q'
  let e := S.equivFin
  refine ⟨S.card, fun i => MvPolynomial.X (e.symm i).1.1 * homogenize_by_variable (e.symm i).1.1 (e.symm i).1.2,
    fun i => ⟨_, (isHomogeneous_X K _).mul (homogenized_is_homogeneous_derivation_height_main _ _)⟩, ?_⟩
  rintro P y ⟨j₀, h₀, sieve_bound⟩
  have hat : ∀ o, T.good_parametrization_structure o → y o ≠ 0 → T.solution_point_data P o ((y o)⁻¹ • y) := fun o ho hyo => by
    have hu : y j₀ * (y o)⁻¹ * ((y j₀)⁻¹ • y) o = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
    have := T.smul ho sieve_bound hu
    rwa [smul_smul, show y j₀ * (y o)⁻¹ * (y j₀)⁻¹ = (y o)⁻¹ by field_simp] at this
  have eval : ∀ o (q : MvPolynomial (Fin (r + 1)) K), y o ≠ 0 → aeval y (MvPolynomial.X o * homogenize_by_variable o q) =
      y o * (y o ^ q.totalDegree * aeval ((y o)⁻¹ • y) q) := fun o q hyo => by
    rw [map_mul, aeval_X, aeval_homogenized_scaling o q y hyo]
  have hc := T.affine_open_contains_evaluation_range sieve_bound
  constructor
  · intro H i
    have hq : (e.symm i).1.2 ∈ Q' (e.symm i).1.1 := (Finset.mem_sigma.1 (e.symm i).2).2
    rcases eq_or_ne (y (e.symm i).1.1) 0 with h0 | h0
    · simp [h0]
    · by_cases ho : T.good_parametrization_structure (e.symm i).1.1
      · simp only [Q', dif_pos ho] at hq
        rw [eval _ _ h0, (hQ _ ho P _ (hat _ ho h0)).1 H _ hq]
        simp
      · simp [Q', dif_neg ho] at hq
  · intro H
    refine (hQ j₀ hc P _ (hat j₀ hc h₀)).2 fun q hq => ?_
    have hmem : (⟨j₀, q⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, by simpa [Q', dif_pos hc] using hq⟩
    have := H (e ⟨_, hmem⟩)
    simp only [Equiv.symm_apply_apply] at this
    rw [eval j₀ q h₀] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h₀)).resolve_left (pow_ne_zero _ h₀)

end scheme_lifts_and_open_cover

end

end abelian_variety_computability.torque_structure
