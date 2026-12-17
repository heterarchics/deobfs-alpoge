import Proofs.modular_form_axioms

namespace bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
open CategoryTheory AlgebraicGeometry derivation_interpolation_data geometric_setup_field_extension_valuation Filter

namespace modular_form_implication_main
variable {X : Scheme.{0}} [IsIntegral X] {y : X} {f g : X.functionField}

theorem property_closed_under_division (h : regular_and_invertible y f) (h' : regular_and_invertible y g) : regular_and_invertible y (f / g) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem quotient_formally_unramified_five_adic_dvr_construction {A B S : Type} [CommRing A] [CommRing B] [CommRing S] [Algebra A B] (φ : B →+* S)
    (hφ : Function.Surjective φ) (h : (φ.comp (algebraMap A B)).FormallyUnramified) (p : Ideal B) [p.IsPrime] (a : B)
    (k : ∀ b, φ b = 0 → ∃ s ∉ p, ∃ r, s * b = r * a) : Algebra.FormallyUnramified A
      (Localization.AtPrime p ⧸ Ideal.span {algebraMap B (Localization.AtPrime p) a}) := by
  let I := Ideal.span {algebraMap B (Localization.AtPrime p) a}
  let ρ := (Ideal.Quotient.mk I).comp (algebraMap B _)
  have le : RingHom.ker φ ≤ RingHom.ker ρ := fun b hb => by
    obtain ⟨s, hs, r, e⟩ := k b hb
    refine Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.unit_mul_mem_iff_mem I
      (IsLocalization.map_units (M := p.primeCompl) _ ⟨s, hs⟩)).1 ?_)
    exact Ideal.mem_span_singleton'.2 ⟨algebraMap B _ r, by rw [← map_mul, ← map_mul, e]⟩
  have e := φ.liftOfSurjective_comp hφ ⟨ρ, le⟩
  have u : ρ.FormallyUnramified := (RingHom.FormallyUnramified.holdsForLocalization _ p.primeCompl).comp
    (.of_surjective Ideal.Quotient.mk_surjective)
  have := h.comp (RingHom.FormallyUnramified.of_comp (e.symm.subst u))
  rw [← RingHom.comp_assoc, e] at this
  exact RingHom.formallyUnramified_algebraMap.1 this

theorem system_eval_scaled (l : valuation_ring_axioms_integral_scheme) (I : X.IdealSheafData) (U V : X.affineOpens) (hU : y ∈ U.1) (hV : y ∈ V.1) (prob_ind_bounds g_in_v)
    {a : Γ(X, U.1)} (k : I.ideal U = Ideal.span {a}) {b : Γ(X, V.1)} (hb : b ∈ I.ideal V) : ∃ c ∈ stalk_image_subring y,
      c * X.presheaf.germ U.1 (genericPoint X) prob_ind_bounds a = X.presheaf.germ V.1 (genericPoint X) g_in_v b := by
  obtain ⟨W, hW, m, le⟩ := exists_isAffineOpen_mem_and_subset (U := U.1 ⊓ V.1) ⟨hU, hV⟩
  have l1 : W ≤ U.1 := fun _ h => (le h).1
  have q_times_H1_times_exp_le_H1_pi : W ≤ V.1 := fun _ h => (le h).2
  have inverse_and_lift_in_subring : genericPoint X ∈ W := (genericPoint_specializes y).mem_open W.2 m
  have := Ideal.mem_map_of_mem (X.presheaf.map (homOfLE q_times_H1_times_exp_le_H1_pi).op).hom hb
  rw [(I.map_ideal' (U := ⟨W, hW⟩) (homOfLE q_times_H1_times_exp_le_H1_pi).op).trans (I.map_ideal' (U := ⟨W, hW⟩) (homOfLE l1).op).symm, k,
    Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at this
  obtain ⟨c, e⟩ := this
  refine ⟨_, ((l X).2.2 W inverse_and_lift_in_subring c y m).1, ?_⟩
  rw [← X.presheaf.germ_res_apply (homOfLE l1) _ inverse_and_lift_in_subring, ← X.presheaf.germ_res_apply (homOfLE q_times_H1_times_exp_le_H1_pi) _ inverse_and_lift_in_subring, ← e, map_mul]

end modular_form_implication_main
open modular_form_implication_main

theorem modular_form_implication_main : prop_implication_l_modular_axioms_implications := by
  intro b T E Φ χ a y hy m u
  have l := (b.val_ring_axioms Φ.X).2.2 χ.U χ.mem
  let γ : χ.B →+* Φ.X.presheaf.stalk y := (Φ.X.presheaf.germ χ.U y hy).hom
  let p : Ideal χ.B := (IsLocalRing.maximalIdeal _).comap γ
  have hp : ∀ s : χ.B, s ∉ p ↔ regular_and_invertible y (χ.ι s) := fun s =>
    IsLocalRing.notMem_maximalIdeal.trans ((Scheme.mem_basicOpen _ _ y hy).symm.trans (l s y hy).2.symm)
  obtain ⟨n, n'⟩ := div_ne_zero_iff.1 u.1
  refine (hp _).1 (T _ _ χ.δ χ.derivation_is_jacobian_2 p a (by_contra fun h => ?_) (quotient_formally_unramified_five_adic_dvr_construction (B := χ.B)
    (S := Γ(Φ.Z, Φ.z ⁻¹ᵁ χ.U)) (Φ.z.app χ.U).hom (Φ.z.app_surjective _ χ.affine) ?_ p a fun c hc => ?_))
  · have := property_closed_under_division ((hp a).1 h) u
    rw [div_div_cancel₀ n] at this
    exact ((E Φ).2.2 y).2.1 this m
  · have := ((Φ.z ≫ Φ.π).etale_appLE χ.is_affine_open_3 (χ.affine.preimage Φ.z) fun _ h => χ.le h).formallyUnramified
    rw [← Scheme.Hom.appLE_comp_appLE Φ.z Φ.π χ.V χ.U _ χ.le le_rfl, Scheme.Hom.appLE_eq_app] at this
    exact this
  · obtain ⟨U, h, a', m', k, u'⟩ := Φ.eqn_poly y
    obtain ⟨d, hd, e⟩ := system_eval_scaled b.val_ring_axioms Φ.z.ker U ⟨χ.U, χ.affine⟩ m' hy h χ.mem k (b := c)
      ((Φ.z.ker_apply ⟨χ.U, χ.affine⟩).ge hc)
    have r : χ.ι c / χ.ι a ∈ stalk_image_subring y := by
      have := mul_mem hd (property_closed_under_division (u' y m') u).2.1
      rwa [div_div_div_cancel_right₀ n', ← mul_div_assoc, e] at this
    obtain ⟨_, ⟨_, s, rfl⟩, s0, s1, _, r, e'⟩ :=
      ((b.sections' ℚ Φ.X (Φ.π ≫ Φ.b) χ.U χ.mem).2.2 χ.affine).1 y hy _ r
    have inj : Function.Injective χ.ι := germ_injective_of_isIntegral Φ.X _ χ.mem
    have e'' : χ.ι r = χ.ι s * (χ.ι c / χ.ι a) := e'
    exact ⟨s, (hp s).2 ⟨s0, (l s y hy).1, s1⟩, r, inj ((χ.ι.map_mul s c).trans (.trans (by
      rw [e'', mul_assoc, div_mul_cancel₀ _ n]) (χ.ι.map_mul r a).symm))⟩

end bounded_height_framework.smooth_proper_integral_curve.extended_curve_data
