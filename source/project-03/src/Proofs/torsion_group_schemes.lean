import Proofs.spec_frobenius_torsion

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

namespace torsion_points_finiteness

instance comm_mon_obj_pullback_instance {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : finite_etale_group_over_spec R) [IsCommMonObj G.X] : IsCommMonObj (map_graded_complex e G).X :=
  ((Over.pullback (Spec.map (CommRingCat.ofHom e))).mapCommMon.obj (CommMon.mk G.X)).comm

lemma torsion_preserved_under_ring_hom {R S : Type} [CommRing R] [CommRing S] (e : R →+* S)
    (G : finite_etale_group_over_spec R) (h : locally_finite_type_quasi_compact G.X) : locally_finite_type_quasi_compact (map_graded_complex e G).X := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨inferInstanceAs (LocallyOfFiniteType (pullback.snd G.X.hom _)),
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom _))⟩

lemma finite_torsion_points_over_finite_field (bp : ring_hom_group_scheme_pullback_iso) {R : Type} [CommRing R] (G : finite_etale_group_over_spec R)
    (k : Type) [Field k] (e : R →+* k) (n : ℕ) (hT : finite_n_torsion_points (map_graded_complex e G) n)
    (Ω : Type) [Field Ω] (h_iso_2 : R →+* Ω) (ψ : k →+* Ω) (h : ψ.comp e = h_iso_2) :
    {P : Over.mk (Spec.map (CommRingCat.ofHom h_iso_2)) ⟶ G.X | P ^ n = 1}.Finite := by
  subst h
  let := ψ.toAlgebra
  obtain ⟨φ, -⟩ := bp R k e G (Spec (.of Ω)) (Spec.map (CommRingCat.ofHom ψ))
    (Spec.map (CommRingCat.ofHom (ψ.comp e))) (by rw [CommRingCat.ofHom_comp, Spec.map_comp])
  refine ((hT Ω).image φ).subset ?_
  intro P hP
  refine ⟨φ.symm P, ?_, by simp⟩
  simp only [Set.mem_ofPred_eq] at hP ⊢
  rw [← map_pow, hP, map_one]

lemma finite_fiber_under_restriction (bp : ring_hom_group_scheme_pullback_iso) (pt : comm_mon_finite_torsion) (amf_construction : finite_field_group_frobenius_all_n) {K : Type} [Field K]
    [NumberField K] (G : finite_etale_group_over_spec (𝓞 K)) [IsCommMonObj G.X] (hG : locally_finite_type_quasi_compact G.X)
    (last_component_2 : ∀ (κ : Type) [Field κ] (e : 𝓞 K →+* κ), Surjective e →
      has_open_immersion_cover (map_graded_complex e G))
    (n : ℕ) (hn : 0 < n) (Ω : Type) [Field Ω] (q : Spec (.of Ω) ⟶ Spec (.of (𝓞 K))) :
    {P : Over.mk q ⟶ G.X | P ^ n = 1}.Finite := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ : 𝓞 K →+* Ω, Spec.map (CommRingCat.ofHom ψ) = q :=
    ⟨(Spec.preimage q).hom, by simp⟩
  by_cases h0 : RingHom.ker ψ = ⊥
  · have hψ : Injective ψ := (RingHom.injective_iff_ker_eq_bot ψ).mpr h0
    refine finite_torsion_points_over_finite_field bp G K (algebraMap (𝓞 K) K) n ?_ Ω ψ (IsFractionRing.lift hψ)
      (RingHom.ext fun x => IsFractionRing.lift_algebraMap hψ x)
    exact pt K _ n (torsion_preserved_under_ring_hom _ G hG) (by exact_mod_cast hn.ne')
  · have hmax : (RingHom.ker ψ).IsMaximal := (RingHom.ker_isPrime ψ).isMaximal h0
    let := Ideal.Quotient.field (RingHom.ker ψ)
    let e := Ideal.Quotient.mk (RingHom.ker ψ)
    refine finite_torsion_points_over_finite_field bp G (𝓞 K ⧸ RingHom.ker ψ) e n ?_ Ω ψ
      (Ideal.Quotient.lift _ ψ fun a ha => (RingHom.mem_ker).mp ha)
      (Ideal.Quotient.lift_comp_mk (RingHom.ker ψ) ψ _)
    exact amf_construction _ _ n (torsion_preserved_under_ring_hom _ G hG) (last_component_2 _ e Ideal.Quotient.mk_surjective)
      hn.ne'

end torsion_points_finiteness

open torsion_points_finiteness in
theorem torsion_points_finiteness : five_hypothesis_chain_to_locally_quasi_finite := by
  intro bp pt amf_construction lc qp K _ _ A 𝒩 ⟨law, analyticity_hyp_2, last_component_2⟩
  obtain ⟨hcomm, hgen⟩ := lc K (𝓞 K) A 𝒩 law (IsFractionRing.injective (𝓞 K) K) analyticity_hyp_2
  have hft : locally_finite_type_quasi_compact (Over.mk 𝒩.hom) := by
    have := 𝒩.smooth
    have := 𝒩.quasi_compact_hyp
    exact ⟨inferInstanceAs (LocallyOfFiniteType 𝒩.hom), inferInstanceAs (QuasiCompact 𝒩.hom)⟩
  refine ⟨?_, fun n hn => ⟨(𝟙 (Over.mk 𝒩.hom) ^ n).left, ?_, Over.w _, hgen n⟩⟩
  · have h : (η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom = 𝟙 _ := Over.w η[Over.mk 𝒩.hom]
    have : AlgebraicGeometry.Surjective ((η[Over.mk 𝒩.hom]).left ≫ 𝒩.hom) := by
      rw [h]; infer_instance
    exact AlgebraicGeometry.Surjective.of_comp (η[Over.mk 𝒩.hom]).left 𝒩.hom
  · set f := 𝟙 (Over.mk 𝒩.hom) ^ n
    have hfl : f.left ≫ 𝒩.hom = 𝒩.hom := Over.w f
    refine qp _ _ f.left ?_ ?_
    · have : LocallyOfFiniteType (f.left ≫ 𝒩.hom) := by rw [hfl]; exact hft.1
      exact locallyOfFiniteType_of_comp f.left 𝒩.hom
    intro Ω _ Q
    have hT := finite_fiber_under_restriction bp pt amf_construction (Grp.mk (Over.mk 𝒩.hom)) hft last_component_2 n hn Ω (Q ≫ 𝒩.hom)
    by_cases kernel_nonzero : {P | P ≫ f.left = Q}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.mp kernel_nonzero]; exact Set.finite_empty
    obtain ⟨P₀, hP₀ : P₀ ≫ f.left = Q⟩ := kernel_nonzero
    have over_field : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q → P ≫ 𝒩.hom = Q ≫ 𝒩.hom :=
      fun P hP => by rw [← hP, Category.assoc, hfl]
    let nonvanishing_specialization_derivation_wronskian_galois_invarian : ∀ P : Spec (.of Ω) ⟶ 𝒩.left, P ≫ f.left = Q →
        (Over.mk (Q ≫ 𝒩.hom) ⟶ Over.mk 𝒩.hom) := fun P hP => Over.homMk P (over_field P hP)
    have house_pow_le_pow_house : ∀ P hP, nonvanishing_specialization_derivation_wronskian_galois_invarian P hP ^ n = Over.homMk Q rfl := by
      intro P hP
      calc nonvanishing_specialization_derivation_wronskian_galois_invarian P hP ^ n = (nonvanishing_specialization_derivation_wronskian_galois_invarian P hP ≫ 𝟙 _) ^ n := by rw [Category.comp_id]
        _ = nonvanishing_specialization_derivation_wronskian_galois_invarian P hP ≫ f := (MonObj.comp_pow _ _ _).symm
        _ = Over.homMk Q rfl := by ext; simpa [nonvanishing_specialization_derivation_wronskian_galois_invarian] using hP
    have := hT.to_subtype
    refine Set.finite_coe_iff.mp (Finite.of_injective
      (fun P : {P | P ≫ f.left = Q} =>
        (⟨nonvanishing_specialization_derivation_wronskian_galois_invarian P.1 P.2 / nonvanishing_specialization_derivation_wronskian_galois_invarian P₀ hP₀, by
          simp only [Set.mem_ofPred_eq]; rw [div_pow, house_pow_le_pow_house P.1 P.2, house_pow_le_pow_house P₀ hP₀, div_self']⟩ :
          {R : Over.mk (Q ≫ 𝒩.hom) ⟶ (Grp.mk (Over.mk 𝒩.hom)).X | R ^ n = 1})) ?_)
    intro a b hab
    have h := congrArg (fun R => (R.1 * nonvanishing_specialization_derivation_wronskian_galois_invarian P₀ hP₀).left) hab
    simp only [div_mul_cancel] at h
    exact Subtype.ext h

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
