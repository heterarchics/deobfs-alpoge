import Proofs.scheme_sections_uniqueness

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MvPolynomial valuation_height_bounds_3.derivation_height_main

namespace homogeneous_eval_and_closed_set_polynomials

theorem eval2_homogeneous_scaling_kahler_differential_scheme_theory {S R ι : Type} [CommRing S] [CommRing R] (e : S →+* R) {n : ℕ}
    {p : MvPolynomial ι S} (h : p.IsHomogeneous n) (a : R) (x : ι → R) :
    eval₂ e (fun i => a * x i) p = a ^ n * eval₂ e x p := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    h.degree_eq_sum_deg_support hm]
  ring

variable {K : setup_hypotheses_bundle} {A : proper_integral_group_scheme K} {m : ℕ}

theorem closed_set_finite_polynomial_char (c : A.chart_data_matrix_quadratic_forms m) (X : Set A.X.left) (hX : IsClosed X) (j : Fin m) :
    ∃ Q : Finset (MvPolynomial (Fin m) K), ∀ (P : A.pointed_stalk_hom (algebraMap K hypothesis_bundle_discriminant_height_main))
      (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain j), Set.range P.left ⊆ X ↔ ∀ q ∈ Q, eval_sum_hom_to_A h (c.eval_chart_hom j q) = 0 := by
  classical
  have hU := c.affine j
  let Z : Set (PrimeSpectrum Γ(A.X.left, c.domain j)) := hU.fromSpec ⁻¹' X
  have morphism_evaluation_at_points : IsClosed Z := hX.preimage hU.fromSpec.continuous
  haveI : IsNoetherianRing Γ(A.X.left, c.domain j) :=
    isNoetherianRing_of_surjective _ _ (c.eval_chart_hom j) (c.eval_chart_hom_surjective j)
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (PrimeSpectrum.vanishingIdeal Z)
  choose g hg using c.eval_chart_hom_surjective j
  refine ⟨s.image g, fun P h => ?_⟩
  obtain ⟨x₀⟩ : Nonempty (Spec (.of hypothesis_bundle_discriminant_height_main)) := inferInstanceAs (Nonempty (PrimeSpectrum hypothesis_bundle_discriminant_height_main))
  have hsub : Subsingleton (Spec (.of hypothesis_bundle_discriminant_height_main)) := inferInstanceAs (Subsingleton (PrimeSpectrum hypothesis_bundle_discriminant_height_main))
  have hrange : Set.range P.left ⊆ X ↔ P.left x₀ ∈ X :=
    ⟨fun H => H ⟨x₀, rfl⟩, fun H _ ⟨x, hx⟩ => hx ▸ Subsingleton.elim x₀ x ▸ H⟩
  have hx0 : x₀.asIdeal = ⊥ := (Ideal.eq_bot_or_top x₀.asIdeal).resolve_right x₀.2.ne_top
  have e1 : Z = PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal Z : Set _) := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, morphism_evaluation_at_points.closure_eq]
  have hx : P.left x₀ = hU.fromSpec (PrimeSpectrum.comap (eval_sum_hom_to_A h) x₀) :=
    (congrArg (fun f => f x₀) (sections_roundtrip hU h)).symm
  rw [hrange, hx]
  change PrimeSpectrum.comap (eval_sum_hom_to_A h) x₀ ∈ Z ↔ _
  rw [e1, PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe, ← hs, Submodule.span_le,
    Finset.forall_mem_image]
  constructor
  · intro H t ht
    have : eval_sum_hom_to_A h t ∈ x₀.asIdeal := H ht
    rw [hx0, Ideal.mem_bot] at this
    rw [hg]
    exact this
  · intro H t ht
    change eval_sum_hom_to_A h t ∈ x₀.asIdeal
    rw [hx0, Ideal.mem_bot]
    have := H ht
    rwa [hg] at this

end homogeneous_eval_and_closed_set_polynomials

open homogeneous_eval_and_closed_set_polynomials

theorem closed_set_finite_polynomial_characterization_restated : homogeneous_eval_and_closed_set_polynomials := by
  classical
  intro K A r c X hX
  choose Q hQ using closed_set_finite_polynomial_char c X hX
  let hom : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) → MvPolynomial (Fin (r + 1)) K := fun a =>
    Classical.choose (exists_homogeneous_component_matching_at_coordinate a.2 a.1 a.2.totalDegree le_rfl)
  have hhom := fun a : (Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) =>
    Classical.choose_spec (exists_homogeneous_component_matching_at_coordinate a.2 a.1 a.2.totalDegree le_rfl)
  let S := (Finset.univ : Finset (Fin (r + 1))).sigma Q
  let e := S.equivFin
  refine ⟨S.card, fun i => MvPolynomial.X (e.symm i).1.1 * hom (e.symm i).1,
    fun i => ⟨_, (isHomogeneous_X K _).mul (hhom _).1⟩, ?_⟩
  rintro P y ⟨j₀, h₀, h_u0_le_u, hy⟩
  have h_top_le_domain : ∀ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ↔ y j ≠ 0 := fun j => by
    rw [c.domain_containment_iff_unit_ratio h₀ j, hy j, isUnit_iff_ne_zero, mul_ne_zero_iff,
      and_iff_right h_u0_le_u.ne_zero]
  have eval : ∀ (a : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) (h : ⊤ ≤ P.left ⁻¹ᵁ c.domain a.1),
      aeval y (MvPolynomial.X a.1 * hom a) = y a.1 * (y a.1 ^ a.2.totalDegree * eval_sum_hom_to_A h (c.eval_chart_hom a.1 a.2)) := by
    intro a h
    let w : Fin (r + 1) → hypothesis_bundle_discriminant_height_main := fun i => gen_element_of_index_schanuel_main_existence P.left _ (c.ratio a.1 i)
    have hyw : y = fun i => y a.1 * w i := funext fun i => by
      rw [hy i, hy a.1, c.ratio_mul hypothesis_bundle_discriminant_height_main P.left a.1 j₀ i h h₀, _root_.mul_assoc]
    have hw : w a.1 = 1 := c.ratio_diagonal_is_unit h
    have e2 : aeval y (hom a) = aeval (fun i => y a.1 * w i) (hom a) :=
      congrArg (fun z => aeval z (hom a)) hyw
    rw [map_mul, aeval_X, e2, aeval_def, eval2_homogeneous_scaling_kahler_differential_scheme_theory _ (hhom a).1, ← aeval_def,
      (hhom a).2 hypothesis_bundle_discriminant_height_main w hw, ← sections_eq_ring_hom h, c.eval_chart_hom_factorization P h, aeval_def]
  constructor
  · intro H i
    rcases eq_or_ne (y (e.symm i).1.1) 0 with h0 | h0
    · simp [h0]
    · have h := (h_top_le_domain _).2 h0
      have hq : (e.symm i).1.2 ∈ Q (e.symm i).1.1 := (Finset.mem_sigma.1 (e.symm i).2).2
      rw [eval _ h, ((hQ _ P h).1 H) _ hq]
      simp
  · intro H
    refine (hQ j₀ P h₀).2 fun q hq => ?_
    have hmem : (⟨j₀, q⟩ : Σ _ : Fin (r + 1), MvPolynomial (Fin (r + 1)) K) ∈ S :=
      Finset.mem_sigma.2 ⟨Finset.mem_univ _, hq⟩
    have := H (e ⟨_, hmem⟩)
    simp only [Equiv.symm_apply_apply] at this
    rw [eval ⟨j₀, q⟩ h₀] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h_u0_le_u.ne_zero)).resolve_left
      (pow_ne_zero _ h_u0_le_u.ne_zero)

end abelian_variety_computability
