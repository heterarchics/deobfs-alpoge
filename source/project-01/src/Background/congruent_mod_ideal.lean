import Mathlib
import Background.blowup_scheme_morphism
import Background.scheme_ideal_sheaf_2
import Background.ideal_sheaf_spec
import Background.spec_section_hom
import Background.rees_algebra_graded
import Background.normalized_blowup_sequence

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace ideal_sheaf_smooth_resolution

universe u

section section_name_63

variable {B A : Type u} [CommRing B] [CommRing A]

def congruent_mod_ideal_set (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem congruent_mod_ideal_set_mem_iff (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ congruent_mod_ideal_set f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem congruent_mod_ideal_one_mem (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ congruent_mod_ideal_set f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem congruent_mod_ideal_zero_mem (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ congruent_mod_ideal_set f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem congruent_mod_ideal_add (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ congruent_mod_ideal_set f g J) (hy : y ∈ congruent_mod_ideal_set f g J) : x + y ∈ congruent_mod_ideal_set f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem congruent_mod_ideal_neg (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ congruent_mod_ideal_set f g J) : -x ∈ congruent_mod_ideal_set f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem congruent_mod_ideal_mul (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ congruent_mod_ideal_set f g J) (hy : y ∈ congruent_mod_ideal_set f g J) : x * y ∈ congruent_mod_ideal_set f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def congruent_mod_ideal_subring (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := congruent_mod_ideal_set f g J
  one_mem' := congruent_mod_ideal_one_mem f g J
  zero_mem' := congruent_mod_ideal_zero_mem f g J
  add_mem' := congruent_mod_ideal_add f g J
  neg_mem' := congruent_mod_ideal_neg f g J
  mul_mem' := congruent_mod_ideal_mul f g J

theorem congruent_mod_ideal_closure_extension (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ congruent_mod_ideal_subring f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end section_name_63

private theorem comm_ring_x_eq_x_mul_c_pow_zero {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem comm_ring_distrib_helper {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem comm_ring_sub_self {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem localization_mk_div_helper {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section localization_away_quotient_monomial

variable {R : Type u} [CommRing R]

private theorem val_eq_localization_mk (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (away_localization_ring_hom I a t)
      = Localization.mk (↑(rees_algebra_degree_zero_ring_equiv I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (rees_algebra_of_ideal_elem I a))) := by
  rw [away_localization_ring_hom_eval]
  rfl

private theorem ideal_factorization_identity (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * away_localization_ring_hom I a (a : R) ^ n = away_localization_ring_hom I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = rees_algebra_of_ideal_elem I a ^ m := hm.symm
  have h_den_poly : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, rees_algebra_of_ideal_elem_coe, Polynomial.monomial_pow, one_mul]
  have house_pow_le_pow_house : (away_localization_ring_hom I a) ((a : R) ^ m) = (away_localization_ring_hom I a) (a : R) ^ m :=
    map_pow (away_localization_ring_hom I a) (a : R) m
  by_cases total_coeff_degree : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ reesAlgebra_degree_component I m := by
      rw [← total_coeff_degree]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (mem_degree_component_iff_monomial I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(rees_algebra_degree_zero_ring_equiv I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(rees_algebra_degree_zero_ring_equiv I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, h_den_poly, rees_algebra_ring_equiv_to_polynomial]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← house_pow_le_pow_house]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (rees_algebra_of_ideal_elem I a))
    rw [HomogeneousLocalization.val_mul, val_eq_localization_mk, val_eq_localization_mk,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact localization_mk_div_helper _ _ _ _ key
  · have house_zero_eq_zero_house_function_and_theta_polynomials : (a : R) ^ m = 0 := by
      have h1 := (mem_degree_component_iff_coeff I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => total_coeff_degree h.symm)
      rw [h_den_poly] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← house_pow_le_pow_house, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]
    exact mul_zero z

private theorem val_r_in_subring_closure (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(away_localization_ring_hom I a) ∪ Set.range (transition_fraction I a)),
      away_localization_ring_hom I a r = w * away_localization_ring_hom I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨away_localization_ring_hom I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact comm_ring_x_eq_x_mul_c_pow_zero (M := HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, h_eval_eq_20⟩ := ih s hs
      have h_place_height_2 : away_localization_ring_hom I a b
          = transition_fraction I a ⟨b, hb⟩ * away_localization_ring_hom I a (a : R) :=
        ring_hom_b_equals_transition_times_a I a ⟨b, hb⟩
      refine ⟨w * transition_fraction I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, h_eval_eq_20, h_place_height_2]
      ring
    · rintro x y ⟨relation_to_sigma_equivariant_maps_and_constructible_functions_2, hwx, hx⟩ ⟨weight_value_nonzero_at, hwy, hy⟩
      refine ⟨relation_to_sigma_equivariant_maps_and_constructible_functions_2 + weight_value_nonzero_at, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact comm_ring_distrib_helper relation_to_sigma_equivariant_maps_and_constructible_functions_2 weight_value_nonzero_at _

theorem subring_closure_val_t_is_top (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(away_localization_ring_hom I a) ∪ Set.range (transition_fraction I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := ideal_factorization_identity I a z
  obtain ⟨w, hw, h_eval_eq_20⟩ := val_r_in_subring_closure I a n r hr
  have e1 : (z - w) * away_localization_ring_hom I a (a : R) ^ n
      = z * away_localization_ring_hom I a (a : R) ^ n - w * away_localization_ring_hom I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * away_localization_ring_hom I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← h_eval_eq_20]
    exact comm_ring_sub_self
      (M := HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) _
  have hnzd : away_localization_ring_hom I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :=
    pow_mem (away_image_is_non_zero_divisor I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem phi_diff_in_ideal {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (away_localization_ring_hom I a r) = σ r)
    (hφ' : ∀ r : R, φ' (away_localization_ring_hom I a r) = σ' r)
    (jacobian_eq_2 : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (transition_fraction I a b) - φ' (transition_fraction I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, h_mem_span_3⟩ := Ideal.mem_span_singleton_mul.mp (jacobian_eq_2 (a : R))
  obtain ⟨d, hd, h_mem_8⟩ := Ideal.mem_span_singleton_mul.mp (jacobian_eq_2 (b : R))
  have house_one_le_one_house_function_and_theta_polynomials : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := h_mem_span_3.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (transition_fraction I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, ring_hom_b_equals_transition_times_a I a b]
  have hb2 : σ' (b : R) = φ' (transition_fraction I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, ring_hom_b_equals_transition_times_a I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := h_mem_8.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (transition_fraction I a b) - u * φ' (transition_fraction I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (transition_fraction I a b) - φ' (transition_fraction I a b)
      = d - (1 - u) * φ' (transition_fraction I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ house_one_le_one_house_function_and_theta_polynomials)

end localization_away_quotient_monomial

section Geometry

variable {R : Type u} [CommRing R]

private theorem scheme_appLE_compatibility {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    spec_section_ring_hom (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (spec_section_ring_hom ρ V r) := by
  rw [spec_section_ring_hom_unfold, spec_section_ring_hom_unfold]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem ideal_sheaf_data_vanishing {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem ideal_sheaf_data_implies_vanishing {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem appLE_top_eq_appTop_morphism {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem appLE_congr_of_eq_morphism_3 {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem rho_diff_in_ideal_sheaf {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (h_log_height_bound_16 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    spec_section_ring_hom ρ (V : W.Opens) r - spec_section_ring_hom ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply ideal_sheaf_data_vanishing
  have h1 : spec_section_ring_hom (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = spec_section_ring_hom (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [h_log_height_bound_16]
  rw [scheme_appLE_compatibility 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    scheme_appLE_compatibility 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem appTop_lift_eq_appLE (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ proj_scheme_of_ideal I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(blowup_away_open_immersion I a).base)
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (blowup_away_open_immersion I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (scheme_mor_away_ring_hom I k a V hk z) := by
  have top_spec : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).Opens)
      ≤ (Opens.map (blowup_away_open_immersion I a).base).obj
        ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have cone_witt_cond : (CommRingCat.Hom.hom (Scheme.Hom.appLE (blowup_away_open_immersion I a)
        ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) ⊤ top_spec))
        ((CommRingCat.Hom.hom (away_localization_iso_to_section I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).inv) z := by
    rw [hom_element_level_factorization, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (blowup_away_open_immersion I a)
          ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) ⊤ top_spec
        = (Scheme.Hom.appIso (blowup_away_open_immersion I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (blowup_away_open_immersion I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (blowup_away_open_immersion I a) (p ≫ k) hrange
  have top_open : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (blowup_away_open_immersion I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have log_bound : Scheme.Hom.appLE (blowup_away_open_immersion I a)
        ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) ⊤ top_spec
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (blowup_away_open_immersion I a) (p ≫ k) hrange) ⊤ ⊤ top_open
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_of_eq_morphism_3 hlift _ _ _ _
  rw [appLE_top_eq_appTop_morphism _ top_open] at log_bound
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (away_localization_iso_to_section I a).hom) z)) log_bound
  simp only [CommRingCat.comp_apply] at happ
  rw [cone_witt_cond, ← scheme_mor_away_ring_hom_eval] at happ
  exact happ

theorem h_eq_h_prime_on_subscheme (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ proj_scheme_of_ideal I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤))
    (jacobian_eq_2 : ∀ z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a),
      scheme_mor_away_ring_hom I h a (V : W.Opens) hV z - scheme_mor_away_ring_hom I h' a (V : W.Opens) hV' z
        ∈ 𝔟.ideal V) :
    Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h' := by
  rw [← Category.assoc, ← Category.assoc]
  have hψ : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
            ≫ 𝔟.subschemeι).base).obj (V : W.Opens) := by
    intro x _
    simp
  have hι : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).base).obj
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) := by
    intro x _
    simp
  have hrange : ∀ (k : W ⟶ proj_scheme_of_ideal I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(blowup_away_open_immersion I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (blowup_away_open_immersion I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have h_forall_b_y : ∀ x ∈ 𝔟.ideal V,
      (CommRingCat.Hom.hom (Scheme.Hom.appLE
        (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
        (V : W.Opens) ⊤ hψ)) x = 0 := by
    intro x hx
    have hcomp : Scheme.Hom.appLE 𝔟.subschemeι (V : W.Opens)
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) le_rfl
        ≫ Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)))
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ⊤ hι
        = Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
            (V : W.Opens) ⊤ hψ := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h2 := congrArg (fun m : _ ⟶ _ => (CommRingCat.Hom.hom m) x) hcomp
    simp only [CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.appLE_eq_app, ideal_sheaf_data_implies_vanishing 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (blowup_away_open_immersion I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (blowup_away_open_immersion I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [appTop_lift_eq_appLE I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      appTop_lift_eq_appLE I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := h_forall_b_y _ (jacobian_eq_2 z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (blowup_away_open_immersion I a) _ (hrange h hV)
      = IsOpenImmersion.lift (blowup_away_open_immersion I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (blowup_away_open_immersion I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).toSpecΓ
        = IsOpenImmersion.lift (blowup_away_open_immersion I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (blowup_away_open_immersion I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (blowup_away_open_immersion I a) _ (hrange h' hV'), hfin]

private theorem rho_diff_in_span_times_ideal (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 ideal_sheaf_data : W.IdealSheafData) (V : W.affineOpens)
    (h_log_height_bound_16 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (ideal_sheaf_data_of_ideal I).comap ρ * ideal_sheaf_data = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (h_deformation : ((ideal_sheaf_data_of_ideal I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    spec_section_ring_hom ρ (V : W.Opens) r - spec_section_ring_hom ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * ideal_sheaf_data.ideal V := by
  have h1 := rho_diff_in_ideal_sheaf ρ ρ' 𝔞 h_log_height_bound_16 V r
  rw [← hfac] at h1
  rw [← h_deformation]
  exact h1

private theorem section_diff_in_ideal_sheaf (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ proj_scheme_of_ideal I) (ideal_sheaf_data : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤))
    (hnzd : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)
      = u * spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R))
    (jacobian_eq_2 : ∀ r : R, spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) r
        - spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) r
      ∈ Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)}
          * ideal_sheaf_data.ideal V)
    (z : HomogeneousLocalization.Away (reesAlgebra_degree_component I) (rees_algebra_of_ideal_elem I a)) :
    scheme_mor_away_ring_hom I h a (V : W.Opens) hV z - scheme_mor_away_ring_hom I h' a (V : W.Opens) hV' z
      ∈ ideal_sheaf_data.ideal V := by
  refine congruent_mod_ideal_closure_extension (scheme_mor_away_ring_hom I h a (V : W.Opens) hV)
    (scheme_mor_away_ring_hom I h' a (V : W.Opens) hV') (ideal_sheaf_data.ideal V)
    (Set.range ⇑(away_localization_ring_hom I a) ∪ Set.range (transition_fraction I a))
    (subring_closure_val_t_is_top I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨index_three, rfl⟩)
  · rw [scheme_mor_away_ring_hom_on_mk, scheme_mor_away_ring_hom_on_mk]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (jacobian_eq_2 r))).2
  · exact phi_diff_in_ideal I a (scheme_mor_away_ring_hom I h a (V : W.Opens) hV)
      (scheme_mor_away_ring_hom I h' a (V : W.Opens) hV')
      (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens))
      (spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens)) (ideal_sheaf_data.ideal V)
      (scheme_mor_away_ring_hom_on_mk I h a (V : W.Opens) hV)
      (scheme_mor_away_ring_hom_on_mk I h' a (V : W.Opens) hV')
      jacobian_eq_2 hnzd u hu index_three

theorem h_eq_h_prime_via_factorization (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ proj_scheme_of_ideal I) (𝔞 ideal_sheaf_data : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (h_log_height_bound_16 : 𝔞.subschemeι ≫ (h ≫ blowup_to_spec_2.blowup_to_spec I)
      = 𝔞.subschemeι ≫ (h' ≫ blowup_to_spec_2.blowup_to_spec I))
    (pullback_pos_def_instance : (ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)
      = (ideal_sheaf_data_of_ideal I).comap (h' ≫ blowup_to_spec_2.blowup_to_spec I))
    (hfac : (ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I) * ideal_sheaf_data = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤))
    (hnzd : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (h_deformation : ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal V
      = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map ideal_sheaf_data.subschemeι.base).obj (V : W.Opens)) ≫ ideal_sheaf_data.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map ideal_sheaf_data.subschemeι.base).obj (V : W.Opens)) ≫ ideal_sheaf_data.subschemeι ≫ h' := by
  have hmem : spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)
      ∈ Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)} := by
    rw [← h_deformation, pullback_pos_def_instance, blowup_ideal_on_affine_open I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine h_eq_h_prime_on_subscheme I h h' a ideal_sheaf_data V hV hV' (fun z => ?_)
  refine section_diff_in_ideal_sheaf I h h' ideal_sheaf_data a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact rho_diff_in_span_times_ideal I (h ≫ blowup_to_spec_2.blowup_to_spec I) (h' ≫ blowup_to_spec_2.blowup_to_spec I) 𝔞 ideal_sheaf_data V
    h_log_height_bound_16 hfac (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)) h_deformation r

theorem existence_local_generator_for_blowup_lift (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ proj_scheme_of_ideal I) (𝔞 ideal_sheaf_data : W.IdealSheafData)
    (h_log_height_bound_16 : 𝔞.subschemeι ≫ (h ≫ blowup_to_spec_2.blowup_to_spec I)
      = 𝔞.subschemeι ≫ (h' ≫ blowup_to_spec_2.blowup_to_spec I))
    (pullback_pos_def_instance : (ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)
      = (ideal_sheaf_data_of_ideal I).comap (h' ≫ blowup_to_spec_2.blowup_to_spec I))
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)))
    (hfac : (ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I) * ideal_sheaf_data = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map ideal_sheaf_data.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map ideal_sheaf_data.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) ∧
      spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal V'
        = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, h_divisor_nonzero, h_nonzero_divisor_2⟩ := exists_affine_open_with_nonzero_divisor I h h_locally_principal_4 w
  have ideal_comap_mem : ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal V
      = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)} :=
    blowup_ideal_on_affine_open I h a V h_divisor_nonzero
  have hsub := rho_diff_in_ideal_sheaf (h ≫ blowup_to_spec_2.blowup_to_spec I)
    (h' ≫ blowup_to_spec_2.blowup_to_spec I) 𝔞 h_log_height_bound_16 V (a : R)
  have hmul : ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I) * ideal_sheaf_data).ideal V
      = ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal V * ideal_sheaf_data.ideal V := rfl
  rw [← hfac, hmul, ideal_comap_mem] at hsub
  obtain ⟨c, hc, nu_sum_eq_m⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with hf_def
  have hf'' : spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)
      = spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R) * f := by
    rw [hf_def]
    linear_combination nu_sum_eq_m
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have normalized_ratio_eq_p : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have h_basic_open_subset_2 : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (blowup_away_open_immersion I a)).obj ⊤) := le_trans hle h_divisor_nonzero
  have homogeneous_submodule_as_span : ((ideal_sheaf_data_of_ideal I).comap (h ≫ blowup_to_spec_2.blowup_to_spec I)).ideal
        ⟨W.basicOpen f, normalized_ratio_eq_p⟩
      = Ideal.span {spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen f) (a : R)} :=
    blowup_ideal_on_affine_open I h a ⟨W.basicOpen f, normalized_ratio_eq_p⟩ h_basic_open_subset_2
  have spec_section_hom : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)) :=
    spec_section_compat_restriction (h ≫ blowup_to_spec_2.blowup_to_spec I) hle (a : R)
  have h_spec_section : spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R)) :=
    spec_section_compat_restriction (h' ≫ blowup_to_spec_2.blowup_to_spec I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have h_algebra_map_sheaf : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap h_nonzero_divisor_2
  have spec_section_ring_hom_val : spec_section_ring_hom (h ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [spec_section_hom]
    exact h_algebra_map_sheaf
  have h_locally_principal_5 : locally_principal_ideal
      ((ideal_sheaf_data_of_ideal I).comap (h' ≫ blowup_to_spec_2.blowup_to_spec I)) := by
    rw [← pullback_pos_def_instance]
    exact h_locally_principal_4
  have h_ideal_sheaf_comap : ((ideal_sheaf_data_of_ideal I).comap (h' ≫ blowup_to_spec_2.blowup_to_spec I)).ideal
        ⟨W.basicOpen f, normalized_ratio_eq_p⟩
      = Ideal.span {spec_section_ring_hom (h' ≫ blowup_to_spec_2.blowup_to_spec I) (W.basicOpen f) (a : R)} := by
    rw [← pullback_pos_def_instance, homogeneous_submodule_as_span, spec_section_hom, h_spec_section, hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map ideal_sheaf_data.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map ideal_sheaf_data.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app ideal_sheaf_data.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app ideal_sheaf_data.subschemeι (V : W.Opens))) f = 1
      rw [hf_def, map_sub, map_one, ideal_sheaf_data_implies_vanishing ideal_sheaf_data V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, normalized_ratio_eq_p⟩, hwV, hpre, h_basic_open_subset_2, ?_, spec_section_ring_hom_val, homogeneous_submodule_as_span⟩
  intro x hx
  have base_point_in_range := base_point_in_opens_range_from_ideal_condition I h' h_locally_principal_5 x a
    ⟨⟨W.basicOpen f, normalized_ratio_eq_p⟩, hx, h_ideal_sheaf_comap⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at base_point_in_range
  exact base_point_in_range

theorem lift_uniqueness_after_composition (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 ideal_sheaf_data : W.IdealSheafData)
    (h h' : W ⟶ proj_scheme_of_ideal I)
    (h_log_height_bound_16 : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (pullback_pos_def_instance : (ideal_sheaf_data_of_ideal I).comap ρ = (ideal_sheaf_data_of_ideal I).comap ρ')
    (h_locally_principal_4 : locally_principal_ideal ((ideal_sheaf_data_of_ideal I).comap ρ))
    (hfac : (ideal_sheaf_data_of_ideal I).comap ρ * ideal_sheaf_data = 𝔞)
    (hh : h ≫ blowup_to_spec_2.blowup_to_spec I = ρ)
    (hh' : h' ≫ blowup_to_spec_2.blowup_to_spec I = ρ') :
    ideal_sheaf_data.subschemeι ≫ h = ideal_sheaf_data.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre poly_exists h_extra_9 hn hs using
    existence_local_generator_for_blowup_lift I h h' 𝔞 ideal_sheaf_data h_log_height_bound_16 pullback_pos_def_instance h_locally_principal_4 hfac
  have hcov : ∀ z : ↥(ideal_sheaf_data.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map ideal_sheaf_data.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map ideal_sheaf_data.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨ideal_sheaf_data.subschemeι.base z, ⟨z, hw (ideal_sheaf_data.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map ideal_sheaf_data.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map ideal_sheaf_data.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map ideal_sheaf_data.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (ideal_sheaf_data.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map ideal_sheaf_data.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (ideal_sheaf_data.subschemeι ≫ h')
  rw [← hpre w]
  exact h_eq_h_prime_via_factorization I h h' 𝔞 ideal_sheaf_data (a w) (V' w) h_log_height_bound_16 pullback_pos_def_instance hfac
    (poly_exists w) (h_extra_9 w) (hn w) (hs w)

end Geometry

end ideal_sheaf_smooth_resolution
