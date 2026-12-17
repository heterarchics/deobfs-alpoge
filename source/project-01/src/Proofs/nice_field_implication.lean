import Proofs.definable_valuation_fields
set_option autoImplicit false

noncomputable section

open IntermediateField Cardinal

namespace derivation_frame_existence

namespace nice_field_intermediate_property

theorem mvpoly_eq_sum_monomials_from_support (up : property_transfer_finite_extension) {A B : Type} [Field A] [CharZero A] [Field B] (e : A →+* B) (s : Function.Surjective e)
    (h : existence_of_contracting_extension A) : existence_of_contracting_extension B := by
  let _ := e.toAlgebra
  have : Module.Finite A B := Module.Finite.of_surjective (Algebra.linearMap A B) s
  exact up A B h

def frame_structure_lift_frame_transfer (K : Type) [Field K] : Prop := existence_of_contracting_extension K ∧ Countable K ∧ Nonempty (K →+* ℂ)

theorem hensel_derivative_val_one_factorization (up : property_transfer_finite_extension) (st : property_preserved_under_rational_function) (k E : Type) [Field k] [Field E] [Algebra k E] (x : E) (h : frame_structure_lift_frame_transfer k) :
    frame_structure_lift_frame_transfer k⟮x⟯ := by
  obtain ⟨sum_is_type_fn, co, ⟨φ⟩⟩ := h
  let _ := φ.toAlgebra
  have : CharZero k := φ.charZero
  have c : Countable k⟮x⟯ := by
    rw [← mk_le_aleph0_iff]
    refine (cardinalMk_adjoin_le k {x}).trans (sup_le (sup_le (mk_le_aleph0_iff.2 co) ?_) le_rfl)
    exact mk_le_aleph0_iff.2 (Set.countable_singleton x)
  by_cases a : IsAlgebraic k x
  · have := adjoin.finiteDimensional a.isIntegral
    exact ⟨up k k⟮x⟯ sum_is_type_fn, c, ⟨(IsAlgClosed.lift : k⟮x⟯ →ₐ[k] ℂ).toRingHom⟩⟩
  · obtain ⟨z, hz⟩ : ∃ z : ℂ, Transcendental k z := by
      by_contra n
      refine not_countable_complex ((Algebraic.countable k ℂ).mono fun z _ => ?_)
      by_contra m
      exact n ⟨z, m⟩
    let e := RatFunc.algEquivOfTranscendental x a
    let f := RatFunc.algEquivOfTranscendental z hz
    exact ⟨mvpoly_eq_sum_monomials_from_support up e.toAlgHom.toRingHom e.surjective (st k sum_is_type_fn), c,
      ⟨(k⟮z⟯.val.comp (f.toAlgHom.comp e.symm.toAlgHom)).toRingHom⟩⟩

end nice_field_intermediate_property

theorem main_implication_chain_derivation_frame_existence_3 : bounded_finite_dim_over_rationals → property_transfer_finite_extension → property_preserved_under_rational_function → property_from_finitely_generated_over_q := by
  intro q up st K _ _ fg
  have h : nice_field_intermediate_property.frame_structure_lift_frame_transfer (⊤ : IntermediateField ℚ K) := by
    refine induction_on_adjoin_fg (fun L : IntermediateField ℚ K => nice_field_intermediate_property.frame_structure_lift_frame_transfer L) ?_ (fun L x h => nice_field_intermediate_property.hensel_derivative_val_one_factorization up st L K x h) ⊤ fg
    let e := (botEquiv ℚ K).symm
    exact ⟨nice_field_intermediate_property.mvpoly_eq_sum_monomials_from_support up e.toAlgHom.toRingHom e.surjective q, e.surjective.countable,
      ⟨(algebraMap ℚ ℂ).comp e.symm.toAlgHom.toRingHom⟩⟩
  exact nice_field_intermediate_property.mvpoly_eq_sum_monomials_from_support up (⊤ : IntermediateField ℚ K).val.toRingHom (fun x => ⟨⟨x, trivial⟩, rfl⟩) h.1

end derivation_frame_existence
