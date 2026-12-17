import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_pullback_existence

open CategoryTheory Limits AlgebraicGeometry

variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}

def has_rational_expansion (R : Subalgebra O K) (S : Subalgebra F K) : Prop :=
  R ≤ S.restrictScalars O ∧ ∀ x ∈ S, ∃ c : O, c ≠ 0 ∧ algebraMap O K c * x ∈ R

def hahn_series_algebra_map_eventual_arithmetic_properties {R : Subalgebra O K} {S : Subalgebra F K} (h : has_rational_expansion R S) : R →+* S :=
  (Subalgebra.inclusion h.1).toRingHom

theorem adjoin_instance_setup {R : Subalgebra O K} {S : Subalgebra F K} (h : has_rational_expansion R S) :
    @IsLocalization R _ (Algebra.algebraMapSubmonoid R (nonZeroDivisors O)) S _
      (hahn_series_algebra_map_eventual_arithmetic_properties h).toAlgebra := by
  let _ : Algebra R S := (hahn_series_algebra_map_eventual_arithmetic_properties h).toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, c, hc, rfl⟩
    have hc0 : (c : F) ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hc (Subtype.ext h0)
    refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap F K (c : F)⁻¹, S.algebraMap_mem _⟩, ?_⟩
    apply Subtype.ext
    change algebraMap O K c * algebraMap F K (c : F)⁻¹ = 1
    rw [IsScalarTower.algebraMap_apply O F K, ← map_mul]
    change algebraMap F K ((c : F) * (c : F)⁻¹) = 1
    rw [mul_inv_cancel₀ hc0, map_one]
  · intro z
    obtain ⟨c, hc, hz⟩ := h.2 z z.2
    refine ⟨⟨⟨_, hz⟩, ⟨algebraMap O R c, c, mem_nonZeroDivisors_of_ne_zero hc, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    change (z : K) * algebraMap O K c = algebraMap O K c * z
    ring
  · intro x y hxy
    refine ⟨1, ?_⟩
    have : (x : K) = y := congrArg (fun z : S => (z : K)) hxy
    rw [Subtype.ext this]

theorem sub_fin_succ {R : Subalgebra O K} {S : Subalgebra F K} (h : has_rational_expansion R S) :
    @IsScalarTower R S K (hahn_series_algebra_map_eventual_arithmetic_properties h).toAlgebra.toSMul _ _ :=
  let _ : Algebra R S := (hahn_series_algebra_map_eventual_arithmetic_properties h).toAlgebra
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem spec_pullback_localization {R : Subalgebra O K} {S : Subalgebra F K} (h : has_rational_expansion R S) :
    IsPullback (spec (hahn_series_algebra_map_eventual_arithmetic_properties h)) (spec (algebraMap F S)) (spec (algebraMap O R))
      (spec O.subtype) := by
  let _ : Algebra R S := (hahn_series_algebra_map_eventual_arithmetic_properties h).toAlgebra
  have : IsScalarTower O R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have := adjoin_instance_setup h
  have : Algebra.IsPushout O R F S :=
    Algebra.isPushout_of_isLocalization (nonZeroDivisors O) F R S
  exact isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_of_isPushout O R F S)



theorem adjoin_satisfies_localization (ψ : K) : has_rational_expansion (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := by
  refine ⟨Algebra.adjoin_le (by
    rw [Set.singleton_subset_iff, Subalgebra.coe_restrictScalars]
    exact Algebra.subset_adjoin (Set.mem_singleton ψ)), ?_⟩
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    exact ⟨1, one_ne_zero, by rw [map_one, one_mul]; exact Algebra.subset_adjoin hy⟩
  | algebraMap f =>
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors O) f
    refine ⟨b, nonZeroDivisors.coe_ne_zero b, ?_⟩
    have : algebraMap O K b * algebraMap F K f = algebraMap O K a := by
      rw [IsScalarTower.algebraMap_apply O F K, IsScalarTower.algebraMap_apply O F K a, ← map_mul,
        mul_comm, hab]
    rw [this]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x + y) =
        algebraMap O K d * (algebraMap O K c * x) + algebraMap O K c * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact add_mem (mul_mem (Subalgebra.algebraMap_mem _ d) hcx)
      (mul_mem (Subalgebra.algebraMap_mem _ c) hdy)
  | mul x y _ _ hx hy =>
    obtain ⟨c, hc, hcx⟩ := hx
    obtain ⟨d, hd, hdy⟩ := hy
    refine ⟨c * d, mul_ne_zero hc hd, ?_⟩
    have : algebraMap O K (c * d) * (x * y) = (algebraMap O K c * x) * (algebraMap O K d * y) := by
      rw [map_mul]; ring
    rw [this]
    exact mul_mem hcx hdy

theorem zero_set_dense_in_open {R : Type} [CommRing R] [Algebra R K] (ψ x : K) :
    x ∈ convex_closure R ψ ↔ IsIntegral (Algebra.adjoin R {ψ}) x := by
  rw [convex_closure, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem integral_relation_O_F (ψ : K) : has_rational_expansion (convex_closure O ψ) (convex_closure F ψ) := by
  have hs := adjoin_satisfies_localization (O := O) ψ
  let _ : Algebra (Algebra.adjoin O {ψ}) (Algebra.adjoin F {ψ}) := (hahn_series_algebra_map_eventual_arithmetic_properties hs).toAlgebra
  have := sub_fin_succ hs
  have := adjoin_instance_setup hs
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [zero_set_dense_in_open] at hx
    change x ∈ convex_closure F ψ
    rw [zero_set_dense_in_open]
    exact hx.tower_top
  · rw [zero_set_dense_in_open] at hx
    obtain ⟨⟨_, c, hc, rfl⟩, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
      (Algebra.algebraMapSubmonoid (Algebra.adjoin O {ψ}) (nonZeroDivisors O)) x hx
    refine ⟨c, nonZeroDivisors.ne_zero hc, ?_⟩
    rw [Submonoid.smul_def, Algebra.smul_def] at hm
    rw [zero_set_dense_in_open, IsScalarTower.algebraMap_apply O (Algebra.adjoin O {ψ}) K]
    exact hm

theorem integral_relation_O_F_with_inverse (hA : integral_closure_sup_open_immersion) (φ : K) (hφ : φ ≠ 0) :
    has_rational_expansion (convex_closure O φ ⊔ convex_closure O φ⁻¹) (convex_closure F φ ⊔ convex_closure F φ⁻¹) := by
  have hO := (hA O K φ hφ).1
  have hF := (hA F K φ hφ).1
  have hs := integral_relation_O_F (O := O) φ
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨n, hn⟩ := (hO x).1 hx
    exact (hF x).2 ⟨n, hs.1 hn⟩
  · obtain ⟨n, hn⟩ := (hF x).1 hx
    obtain ⟨c, hc, hcx⟩ := hs.2 _ hn
    refine ⟨c, hc, (hO _).2 ⟨n, ?_⟩⟩
    rwa [mul_left_comm]



theorem spec_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp, CommRingCat.ofHom_comp]

theorem spec_inclusion_left_algebra_map {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₁) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [spec_comp]; rfl

theorem spec_inclusion_right_algebra_map {A : Type} [CommRing A] [Algebra A K] (S₁ S₂ : Subalgebra A K) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫
      spec (algebraMap A S₂) = spec (algebraMap A ↥(S₁ ⊔ S₂)) := by
  rw [spec_comp]; rfl

theorem spec_square_left_O_F {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₁ : has_rational_expansion R₁ S₁)
    (hW : has_rational_expansion (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_left (a := S₁) (b := S₂))).toRingHom ≫ spec (hahn_series_algebra_map_eventual_arithmetic_properties h₁) =
      spec (hahn_series_algebra_map_eventual_arithmetic_properties hW) ≫
        spec (Subalgebra.inclusion (le_sup_left (a := R₁) (b := R₂))).toRingHom := by
  rw [spec_comp, spec_comp]; rfl

theorem spec_square_right_O_F {R₁ R₂ : Subalgebra O K} {S₁ S₂ : Subalgebra F K} (h₂ : has_rational_expansion R₂ S₂)
    (hW : has_rational_expansion (R₁ ⊔ R₂) (S₁ ⊔ S₂)) :
    spec (Subalgebra.inclusion (le_sup_right (a := S₁) (b := S₂))).toRingHom ≫ spec (hahn_series_algebra_map_eventual_arithmetic_properties h₂) =
      spec (hahn_series_algebra_map_eventual_arithmetic_properties hW) ≫
        spec (Subalgebra.inclusion (le_sup_right (a := R₁) (b := R₂))).toRingHom := by
  rw [spec_comp, spec_comp]; rfl

theorem local_deriv_bound {X : Scheme.{0}} (t : X ⟶ Spec (.of O)) {R : Subalgebra O K} {S : Subalgebra F K}
    (h : has_rational_expansion R S) (c : Spec (.of R) ⟶ X) (hc : c ≫ t = spec (algebraMap O R)) :
    ∃ c' : Spec (.of S) ⟶ pullback t (spec O.subtype),
      IsPullback c' (spec (hahn_series_algebra_map_eventual_arithmetic_properties h)) (pullback.fst _ _) c ∧
        c' ≫ pullback.snd _ _ = spec (algebraMap F S) := by
  have hp := spec_pullback_localization h
  refine ⟨pullback.lift (spec (hahn_series_algebra_map_eventual_arithmetic_properties h) ≫ c) (spec (algebraMap F S))
    (by rw [Category.assoc, hc]; exact hp.w), ?_, pullback.lift_snd _ _ _⟩
  refine IsPullback.of_right (h₁₂ := pullback.snd _ _) (h₂₂ := t) ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback t _).flip
  rw [pullback.lift_snd, hc]
  exact hp.flip

theorem h_vanishes_on_U (hA : integral_closure_sup_open_immersion) (φ : K) (G : affine_line_cover_data O φ) (hφ : φ ≠ 0) :
    ∃ (G' : affine_line_cover_data F φ) (i : G'.X ⟶ G.X), IsPullback i G'.t G.t (spec O.subtype) := by
  have sc_from_ack_two := integral_relation_O_F (O := O) φ
  have filter_bilinear_form_step := integral_relation_O_F (O := O) φ⁻¹
  have sigma_mem_W_iff := integral_relation_O_F_with_inverse (O := O) hA φ hφ
  obtain ⟨a', ha, ha'⟩ := local_deriv_bound G.t sc_from_ack_two G.a G.commuting_matrix_entry_bound_lie_lattice_entry_bounds
  obtain ⟨b', hb, hb'⟩ := local_deriv_bound G.t filter_bilinear_form_step G.b G.b_factors_through_t
  have w_is := spec_pullback_localization sigma_mem_W_iff
  have pullback_right := IsPullback.of_right (h₁₂ := spec (algebraMap F (convex_closure F φ)))
    (h₂₂ := spec (algebraMap O (convex_closure O φ)))
    (by rw [spec_inclusion_left_algebra_map, spec_inclusion_left_algebra_map]; exact w_is.flip) (spec_square_left_O_F sc_from_ack_two sigma_mem_W_iff) (spec_pullback_localization sc_from_ack_two).flip
  have box_set := pullback_right.paste_vert G.meet
  have hw : spec (Subalgebra.inclusion
        (le_sup_right (a := convex_closure F φ) (b := convex_closure F φ⁻¹))).toRingHom ≫ b' =
      spec (Subalgebra.inclusion
        (le_sup_left (a := convex_closure F φ) (b := convex_closure F φ⁻¹))).toRingHom ≫ a' := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hb.w, ha.w, ← Category.assoc, ← Category.assoc,
        spec_square_left_O_F sc_from_ack_two sigma_mem_W_iff, spec_square_right_O_F filter_bilinear_form_step sigma_mem_W_iff, Category.assoc, Category.assoc, G.meet.w]
    · rw [Category.assoc, Category.assoc, hb', ha', spec_inclusion_left_algebra_map, spec_inclusion_right_algebra_map]
  have top := IsPullback.of_right (h₁₂ := spec (hahn_series_algebra_map_eventual_arithmetic_properties filter_bilinear_form_step)) (h₂₂ := pullback.fst G.t (spec O.subtype))
    (by rw [spec_square_right_O_F filter_bilinear_form_step sigma_mem_W_iff, ha.w]; exact box_set.flip) hw hb.flip
  refine ⟨⟨pullback G.t (spec O.subtype), pullback.snd _ _, a', b',
    MorphismProperty.of_isPullback ha.flip G.is_open_immersion_2,
    MorphismProperty.of_isPullback hb.flip G.is_open_immersion,
    ?_, ha', hb', top.flip⟩, pullback.fst _ _, IsPullback.of_hasPullback _ _⟩
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : pullback.fst G.t (spec O.subtype) x ∈ Set.range G.a ∪ Set.range G.b := by
    rw [G.cover]; trivial
  rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback ha x y hy.symm
    exact Or.inl ⟨p, hp⟩
  · obtain ⟨p, hp, -⟩ := Scheme.exists_preimage_of_isPullback hb x y hy.symm
    exact Or.inr ⟨p, hp⟩

end valuation_pullback_existence

theorem implication_to_integral_closure_result : integral_closure_implies_valuation_pullback := by
  intro hA F K _ _ _ O φ G hφ
  exact valuation_pullback_existence.h_vanishes_on_U hA φ G hφ

end bounded_height_framework.smooth_proper_integral_curve
