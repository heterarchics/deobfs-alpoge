import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace proper_smooth_transfer

open CategoryTheory AlgebraicGeometry

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

lemma spec_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  simp only [spec, ← Spec.map_comp]
  rfl

lemma spec_injective_valuative_criterion_lift {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spec f = spec g) :
    f = g := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

lemma lift_through_injective {C V L : Type} [CommRing C] [CommRing V] [CommRing L] (i : V →+* L)
    (hi : Function.Injective i) (g : C →+* L) (hg : ∀ c, ∃ v, i v = g c) :
    ∃ h : C →+* V, i.comp h = g := by
  choose f hf using hg
  let h : C →+* V :=
    { toFun := f
      map_one' := hi (by simp [hf])
      map_mul' := fun a b => hi (by simp [hf])
      map_zero' := hi (by simp [hf])
      map_add' := fun a b => hi (by simp [hf]) }
  refine ⟨h, ?_⟩
  ext c
  exact hf c

lemma adjoin_le_localization (ψ : K) : Algebra.adjoin R {ψ} ≤ convex_closure R ψ := by
  intro x hx
  show IsIntegral (Algebra.adjoin R {ψ}) x
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin R {ψ}))

lemma mem_localization (ψ : K) : ψ ∈ convex_closure R ψ := adjoin_le_localization ψ (Algebra.subset_adjoin rfl)


lemma valuative_square_has_lift_localization {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ : K)
    (c : Spec (.of (convex_closure R ψ)) ⟶ X) (hc : c ≫ t = spec (algebraMap R (convex_closure R ψ)))
    (S : ValuativeCommSq t) (χ : convex_closure R ψ →+* S.K) (hi : S.i₁ = spec χ ≫ c)
    (hψ : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, mem_localization ψ⟩) : S.commSq.HasLift := by
  set σ : R →+* S.R := (Spec.preimage S.i₂).hom with sigma_def
  have hσ : S.i₂ = spec σ := by simp [spec, σ]
  have hR : χ.comp (algebraMap R (convex_closure R ψ)) = (algebraMap S.R S.K).comp σ := by
    apply spec_injective_valuative_criterion_lift
    rw [← spec_comp, ← spec_comp, ← hc, ← Category.assoc, ← hi, ← hσ]
    exact S.commSq.w
  have hinj : Function.Injective (algebraMap S.R S.K) := IsFractionRing.injective S.R S.K
  have hT : ∀ y (hy : y ∈ Algebra.adjoin R {ψ}),
      ∃ v, algebraMap S.R S.K v = χ ⟨y, adjoin_le_localization ψ hy⟩ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hψ
    | algebraMap r =>
      exact ⟨σ r, (congrArg (fun g => g r) hR).symm⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨v, frame_derivative_formula⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v + w, ?_⟩
      rw [map_add, frame_derivative_formula, hw, ← map_add]
      rfl
    | mul x y hx hy ihx ihy =>
      obtain ⟨v, frame_derivative_formula⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v * w, ?_⟩
      rw [map_mul, frame_derivative_formula, hw, ← map_mul]
      rfl
  let componentwise_lift : Algebra.adjoin R {ψ} →+* convex_closure R ψ :=
    (Subalgebra.inclusion (adjoin_le_localization ψ)).toRingHom
  obtain ⟨τ, hτ⟩ := lift_through_injective (algebraMap S.R S.K) hinj (χ.comp componentwise_lift) (fun y => hT y.1 y.2)
  have hA : ∀ x : convex_closure R ψ, ∃ v, algebraMap S.R S.K v = χ x := by
    intro x
    obtain ⟨q, hq, q_pair⟩ := (x.2 : IsIntegral (Algebra.adjoin R {ψ}) (x : K))
    have h0 : q.eval₂ componentwise_lift x = 0 := by
      apply Subtype.val_injective
      have := Polynomial.hom_eval₂ q componentwise_lift (convex_closure R ψ).val.toRingHom x
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
      rw [this]
      exact q_pair
    have hint : IsIntegral S.R (χ x) := by
      refine ⟨q.map τ, hq.map τ, ?_⟩
      rw [Polynomial.eval₂_map, hτ, ← Polynomial.hom_eval₂, h0, map_zero]
    exact (IsIntegrallyClosed.isIntegral_iff.mp hint)
  obtain ⟨ρ, hρ⟩ := lift_through_injective (algebraMap S.R S.K) hinj χ hA
  refine ⟨⟨{ l := spec ρ ≫ c, fac_left := ?_, fac_right := ?_ }⟩⟩
  · change spec (algebraMap S.R S.K) ≫ spec ρ ≫ c = S.i₁
    rw [← Category.assoc, spec_comp, hρ, hi]
  · rw [Category.assoc, hc, spec_comp, hσ]
    congr 1
    apply RingHom.ext
    intro r
    apply hinj
    have := congrArg (fun g => g r) hR
    simp only [RingHom.comp_apply] at this ⊢
    rw [← this, ← hρ]
    rfl

lemma extend_hom_invertible_element {X : Scheme.{0}} {A B D : Subalgebra R K} (hA : A ≤ D) (hB : B ≤ D)
    (mv_poly_add_coeff : Spec (.of A) ⟶ X) (tuple_x : Spec (.of B) ⟶ X)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ mv_poly_add_coeff =
      spec (Subalgebra.inclusion hB).toRingHom ≫ tuple_x)
    (ψ ψ' : K) (hψ : ψ ∈ A) (hψ' : ψ' ∈ B) (hpp : ψ * ψ' = 1)
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ A)
    {L : Type} [Field L] (χ : A →+* L) (hχ : χ ⟨ψ, hψ⟩ ≠ 0) (i : Spec (.of L) ⟶ X)
    (hi : i = spec χ ≫ mv_poly_add_coeff) :
    ∃ χ' : B →+* L, i = spec χ' ≫ tuple_x ∧ χ' ⟨ψ', hψ'⟩ * χ ⟨ψ, hψ⟩ = 1 := by
  let : Algebra A D := (Subalgebra.inclusion hA).toRingHom.toAlgebra
  have hunit : IsUnit (algebraMap A D ⟨ψ, hψ⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨ψ', hB hψ'⟩, Subtype.ext hpp⟩
  have hloc : IsLocalization (Submonoid.powers (⟨ψ, hψ⟩ : A)) D := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [map_pow]
      exact hunit.pow n
    · intro z
      obtain ⟨n, hn⟩ := (hD z).mp z.2
      refine ⟨(⟨ψ ^ n * z, hn⟩, ⟨⟨ψ, hψ⟩ ^ n, n, rfl⟩), ?_⟩
      apply Subtype.ext
      change (z : K) * (ψ ^ n) = ψ ^ n * z
      ring
    · intro x y hxy
      exact ⟨1, by rw [Subalgebra.inclusion_injective hA hxy]⟩
  have hg : ∀ y : Submonoid.powers (⟨ψ, hψ⟩ : A), IsUnit (χ y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hχ).pow n
  let η : D →+* L := IsLocalization.lift hg
  have hη : η.comp (algebraMap A D) = χ := IsLocalization.lift_comp hg
  refine ⟨η.comp (Subalgebra.inclusion hB).toRingHom, ?_, ?_⟩
  · rw [hi, ← spec_comp, Category.assoc, ← w, ← Category.assoc, spec_comp]
    congr 2
    exact hη.symm
  · have h1 :
        (Subalgebra.inclusion hB).toRingHom ⟨ψ', hψ'⟩ * algebraMap A D ⟨ψ, hψ⟩ = 1 :=
      Subtype.ext (by rw [mul_comm]; exact hpp)
    rw [← hη, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h1, map_one]

lemma valuative_lift_via_open_immersion {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ ψ' : K) (hpp : ψ * ψ' = 1)
    (c : Spec (.of (convex_closure R ψ)) ⟶ X) (c' : Spec (.of (convex_closure R ψ')) ⟶ X)
    [IsOpenImmersion c]
    (hc : c ≫ t = spec (algebraMap R (convex_closure R ψ)))
    (hc' : c' ≫ t = spec (algebraMap R (convex_closure R ψ')))
    {D : Subalgebra R K} (hA : convex_closure R ψ ≤ D) (hB : convex_closure R ψ' ≤ D)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ c =
      spec (Subalgebra.inclusion hB).toRingHom ≫ c')
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ convex_closure R ψ)
    (S : ValuativeCommSq t) (hS : S.i₁ default ∈ Set.range c) : S.commSq.HasLift := by
  have hsub : Set.range S.i₁ ⊆ Set.range c := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y default]
  set f := IsOpenImmersion.lift c S.i₁ hsub with hf
  set χ := (Spec.preimage f).hom with hχ
  have hi : S.i₁ = spec χ ≫ c := by
    rw [← IsOpenImmersion.lift_fac c S.i₁ hsub, ← hf]
    simp [spec, χ]
  by_cases frame_derivative_formula : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, mem_localization ψ⟩
  · exact valuative_square_has_lift_localization t ψ c hc S χ hi frame_derivative_formula
  · have kernel_nonzero : χ ⟨ψ, mem_localization ψ⟩ ≠ 0 := fun h0 => frame_derivative_formula ⟨0, by rw [map_zero, h0]⟩
    obtain ⟨χ', hi', h1⟩ :=
      extend_hom_invertible_element hA hB c c' w ψ ψ' (mem_localization ψ) (mem_localization ψ') hpp hD χ kernel_nonzero S.i₁ hi
    refine valuative_square_has_lift_localization t ψ' c' hc' S χ' hi' ?_
    rcases ValuationRing.isInteger_or_isInteger S.R (χ ⟨ψ, mem_localization ψ⟩) with h | h
    · obtain ⟨v, hv'⟩ := h
      exact absurd ⟨v, hv'⟩ frame_derivative_formula
    · obtain ⟨v, hv'⟩ := h
      refine ⟨v, ?_⟩
      rw [hv']
      exact (eq_inv_of_mul_eq_one_left h1).symm

end proper_smooth_transfer

open CategoryTheory AlgebraicGeometry

theorem main_prop_implication_chain_p_result : integral_closure_implies_cover_separated := by
  intro h_r h_last_4 R K _ _ _ φ G hφ
  have := G.is_open_immersion_2
  have := G.is_open_immersion
  let 𝒰 : G.X.OpenCover := Scheme.Cover.mkOfCovers Bool
    (fun i => cond i (Spec (.of (convex_closure R φ))) (Spec (.of (convex_closure R φ⁻¹))))
    (fun i => match i with
      | true => G.a
      | false => G.b)
    (by
      intro x
      have hx : x ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩)
    (by intro i; cases i <;> assumption)
  have hmem : φ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert _ _
  have tau_maps_into_o : φ⁻¹ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert_of_mem _ rfl
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨fun hfin => ?_, fun aeval_homogeneous_scaling_span_integrality_transcendence => ?_⟩
  · have hft : ∀ ψ : K,
        Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K) →
          RingHom.FiniteType (algebraMap R (convex_closure R ψ)) := by
      intro ψ h
      have h1 : RingHom.FiniteType (algebraMap R (Algebra.adjoin R {ψ})) :=
        RingHom.finiteType_algebraMap.mpr
          (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ψ))
      have h2 : RingHom.FiniteType
          (algebraMap (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) :=
        RingHom.finiteType_algebraMap.mpr inferInstance
      exact h2.comp h1
    have hsep := h_last_4 R K φ G
    have h_intro_135 : LocallyOfFiniteType G.t := by
      refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 (fun i => ?_)
      cases i
      · change LocallyOfFiniteType (G.b ≫ G.t)
        rw [G.b_factors_through_t, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ tau_maps_into_o))
      · change LocallyOfFiniteType (G.a ≫ G.t)
        rw [G.commuting_matrix_entry_bound_lie_lattice_entry_bounds, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ hmem))
    have h_compact_2 : CompactSpace G.X := by
      refine ⟨?_⟩
      rw [← G.cover]
      exact (isCompact_range G.a.continuous).union (isCompact_range G.b.continuous)
    have hqc : QuasiCompact G.t :=  inferInstance
    have huc : UniversallyClosed G.t := by
      refine UniversallyClosed.of_valuativeCriterion G.t (fun S => ?_)
      have hA := (h_r R K φ hφ).1
      have hB := (h_r R K φ⁻¹ (inv_ne_zero hφ)).1
      rw [inv_inv, sup_comm] at hB
      have hx : S.i₁ default ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with h | h
      · exact proper_smooth_transfer.valuative_lift_via_open_immersion G.t φ φ⁻¹ (mul_inv_cancel₀ hφ) G.a G.b G.commuting_matrix_entry_bound_lie_lattice_entry_bounds G.b_factors_through_t
          le_sup_left le_sup_right G.meet.w hA S h
      · exact proper_smooth_transfer.valuative_lift_via_open_immersion G.t φ⁻¹ φ (inv_mul_cancel₀ hφ) G.b G.a G.b_factors_through_t G.commuting_matrix_entry_bound_lie_lattice_entry_bounds
          le_sup_right le_sup_left G.meet.w.symm hB S h
    exact { toIsSeparated := hsep, toUniversallyClosed := huc, toLocallyOfFiniteType := h_intro_135 }
  · refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) 𝒰 (fun i => ?_)
    cases i
    · change Smooth (G.b ≫ G.t)
      rw [G.b_factors_through_t, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (aeval_homogeneous_scaling_span_integrality_transcendence _ tau_maps_into_o))
    · change Smooth (G.a ≫ G.t)
      rw [G.commuting_matrix_entry_bound_lie_lattice_entry_bounds, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (aeval_homogeneous_scaling_span_integrality_transcendence _ hmem))

end bounded_height_framework.smooth_proper_integral_curve
