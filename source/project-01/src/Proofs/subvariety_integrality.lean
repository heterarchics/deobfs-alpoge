import Proofs.transcendence_bounded_freeness_7
import Proofs.ideal_homogeneous_separation
set_option autoImplicit false

namespace transcendence_bounded_freeness.weighted_family
open MvPolynomial IntermediateField reduction_valuation_roth

theorem rel_iff_char_equiv : coefficient_field_descent := fun k Q _ _ _ _ E M δ I F Y hp hI hF nd hY h => by
  obtain ⟨c, F', c0, h1, h2⟩ := reduction_map_lift_addMonoidHom hp hI hF nd hY h
  exact ⟨c, F', c0, h1, h2, le_antisymm Ideal.map_comap_le fun P hP => mem_ideal_of_all_linear_maps (E := E) fun φ => Ideal.mem_map_of_mem _
    (ideal_membership_via_linear_maps_on_set hI hY (fun x hx => ⟨(h x hx).1, (h x hx).2.1⟩) φ hP)⟩

variable {Q L ι : Type} [Field Q] [Field L] [Algebra Q L] [Fintype ι] {I : Ideal (MvPolynomial ι Q)} {F : ι → MvPolynomial ι Q} {δ : ℕ}
theorem adjoin_algebraic_of_algebraically_independent (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0) {N : ι → ℕ} {g : ι → ι → MvPolynomial ι Q}
    (h : ∀ i, X i ^ N i - ∑ j, g i j * F j ∈ I) {x : ι → L} (hx : I ≤ witt_ideal Q x) (i : ι) :
    IsIntegral (adjoin Q (Set.range (term_app F x))) (x i) := by
  refine (D.integral_iff_valuation_subring (adjoin Q (Set.range (term_app F x))).toSubalgebra (x i)).2 fun O hO => ?_
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_mem _
  have o a ha := (O.valuation_le_one_iff _).2 (hO a ha)
  have := (valuation_log_sup hI hF h O (fun _ _ _ => o _ (Subalgebra.algebraMap_mem _ _)) hx h0).trans
    (mul_le_one' le_rfl (Finset.sup_le fun j _ => o _ (subset_adjoin Q _ ⟨j, rfl⟩)))
  exact (O.valuation_le_one_iff _).1 ((each_coord_bounded_by_max O x i).trans ((pow_le_one_iff hδ).1 this))
theorem affine_set [IsAlgClosed Q] (hp : I.IsPrime) (hI : Hom I) (hF : ∀ j, (F j).IsHomogeneous δ) (hδ : δ ≠ 0)
    (maps : ∀ P ∈ I, bind₁ F P ∈ I) (nd : ∀ x : ι → Q, I ≤ witt_ideal Q x → term_app F x = 0 → x = 0) {G : MvPolynomial ι Q}
    (h : bind₁ F G ∈ I) : G ∈ I := by_contra fun n => by
  obtain ⟨L, _, _, -, x, rfl⟩ := D.evaluation_2 hp
  obtain ⟨N, g, hg⟩ := dependent_result nd
  have e (P) (q : bind₁ F P ∈ witt_ideal Q x) : P ∈ witt_ideal Q (term_app F x) := (aeval_bind₁ x F P).symm.trans q
  have : (witt_ideal Q (term_app F x)).IsPrime := RingHom.ker_isPrime _
  have l := graded_system.trdeg_mvpoly_quotient_strict_antitone (P := witt_ideal Q x) (Q := witt_ideal Q (term_app F x))
    (lt_of_le_of_ne (fun P q => e P (maps P q)) fun q => n (q ▸ e G h))
  rw [← D.eq_trdeg_quotient, ← D.eq_trdeg_quotient] at l
  refine l.not_ge (independence_number_le_trdeg_of_intermediate _ ?_)
  rintro _ ⟨i, rfl⟩
  exact (adjoin_algebraic_of_algebraically_independent hI hF hδ hg le_rfl i).isAlgebraic

end transcendence_bounded_freeness.weighted_family
