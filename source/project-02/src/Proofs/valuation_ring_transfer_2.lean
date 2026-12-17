import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace transfer_finite_formally_unramified

theorem transfer {R R' A A' : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing A']
    [Algebra R A] [Algebra R' A'] (e : R ≃+* R') (ψ : A ≃+* A')
    (h : ∀ r, ψ (algebraMap R A r) = algebraMap R' A' (e r)) :
    (Module.Finite R' A' → Module.Finite R A) ∧
      (Algebra.FormallyUnramified R' A' → Algebra.FormallyUnramified R A) := by
  let : Algebra R R' := e.toRingHom.toAlgebra
  let : Algebra R A' := ((algebraMap R' A').comp e.toRingHom).toAlgebra
  have : IsScalarTower R R' A' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ψ' : A ≃ₐ[R] A' := { ψ with commutes' := h }
  have hs : Function.Surjective (algebraMap R R') := e.surjective
  constructor
  · intro _
    have : Module.Finite R R' := Module.Finite.of_surjective (Algebra.linearMap R R') hs
    have : Module.Finite R A' := Module.Finite.trans R' A'
    exact Module.Finite.equiv ψ'.symm.toLinearEquiv
  · intro _
    have : Algebra.FormallyUnramified R R' :=
      Algebra.FormallyUnramified.of_surjective (Algebra.ofId R R') hs
    have : Algebra.FormallyUnramified R A' := Algebra.FormallyUnramified.comp R R' A'
    exact Algebra.FormallyUnramified.of_equiv ψ'.symm

end transfer_finite_formally_unramified

theorem transfer_finite_formally_unramified : prop_implication_i_field_extension_valuation := by
  intro b h_ring h_finite_dim F K _ _ _ _ g w O j hO hg ht hg0 T I hI hD
  obtain ⟨ι, μ, O', B, hdisc, h_comap_bound, hB, h_deformation, aeval_homogeneous_scaling_span_integrality_transcendence, hfin, h_product_bound_7⟩ := hD
  have e : O' = O.toSubring := Subring.ext fun a => (h_comap_bound a).trans (hO a).symm
  subst e
  obtain ⟨V, φ, hfoc, hV⟩ := h_finite_dim F K g w O j hO hg ht hg0 ι μ B hdisc hB h_deformation aeval_homogeneous_scaling_span_integrality_transcendence
  obtain ⟨nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat, -, -, -⟩ := h_ring F K g w O j hO hg ht V φ hfoc
  have hreg := (b.main_hypotheses_bundle F K g j hg ht).1
  refine ⟨V, φ, hfoc, ?_⟩
  have hmem : ∀ c : convex_closure O φ.1, j c.1 ∈ valuation_adjoin_subalgebra j := fun c =>
    (hreg _).2 ⟨c.1, ((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c.1).1 c.2).1, rfl⟩
  have quotient_mv_poly_prop : ∀ c : convex_closure O φ.1, (⟨j c.1, hmem c⟩ : valuation_adjoin_subalgebra j) ∈ B := fun c =>
    (hV c.1 _ rfl).2 ((nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat c.1).1 c.2).2
  let combined_map_first_component : convex_closure O φ.1 →+* B :=
    { toFun := fun c => ⟨⟨j c.1, hmem c⟩, quotient_mv_poly_prop c⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  have hinj : Function.Injective combined_map_first_component := fun x y hxy => by
    have := congrArg (fun z : B => z.1.1) hxy
    exact Subtype.ext (j.toRingHom.injective this)
  have hsurj : Function.Surjective combined_map_first_component := by
    intro z
    obtain ⟨f, hf, hfz⟩ := (hreg z.1.1).1 z.1.2
    have h_f_property : f ∈ V := (hV f z.1 hfz).1 z.2
    exact ⟨⟨f, (nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat f).2 ⟨hf, h_f_property⟩⟩, Subtype.ext (Subtype.ext hfz)⟩
  let ψ := RingEquiv.ofBijective combined_map_first_component ⟨hinj, hsurj⟩
  let J : Ideal (convex_closure O φ.1) := (I.comap B.val).comap (ψ : convex_closure O φ.1 →+* B)
  have left_kernel_of_one_minus_eps : I.comap B.val = J.map (ψ : convex_closure O φ.1 →+* B) :=
    (Ideal.map_comap_of_surjective (ψ : convex_closure O φ.1 →+* B) ψ.surjective _).symm
  let Q := Ideal.quotientEquiv J (I.comap B.val) ψ left_kernel_of_one_minus_eps
  let e : O ≃+* O.toSubring :=
    { toFun := fun a => ⟨a.1, a.2⟩, invFun := fun a => ⟨a.1, a.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  have hc : ∀ r, Q (algebraMap O _ r) = algebraMap O.toSubring _ (e r) := by
    intro r
    show Q (Ideal.Quotient.mk J (algebraMap O _ r)) =
      Ideal.Quotient.mk (I.comap B.val) (algebraMap O.toSubring B (e r))
    rw [Ideal.quotientEquiv_mk]
    congr 1
    apply Subtype.ext
    apply Subtype.ext
    show j (algebraMap F K r.1) = algebraMap F _ r.1
    exact j.commutes r.1
  exact ⟨J, fun c => hI c.1 (ψ c).1 rfl, (transfer_finite_formally_unramified.transfer e Q hc).1 hfin,
    (transfer_finite_formally_unramified.transfer e Q hc).2 h_product_bound_7⟩

end bounded_height_framework.smooth_proper_integral_curve
