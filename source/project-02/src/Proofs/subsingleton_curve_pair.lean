import Proofs.field_extension_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace trivial_implication_4

theorem subsingleton_algebra_finite_and_formally_unramified {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Subsingleton S] :
    Module.Finite R S ∧ Algebra.FormallyUnramified R S :=
  ⟨⟨⟨∅, Subsingleton.elim _ _⟩⟩, ⟨Module.subsingleton S _⟩⟩

abbrev prod_mk_2 {F : Type} [Field F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) : Pair F :=
  ⟨C, x, ∅, by simp, by simp⟩

theorem condition_on_complement_places {F : Type} [Field F] (C : smooth_proper_integral_curve F) (x : C.pointed_stalk_hom) (O : ValuationSubring F) :
    (prod_mk_2 C x).exists_good_base_change O ↔ C.smooth_proper_model_condition {x.sequence_term} O := by
  simp [Pair.exists_good_base_change]

end trivial_implication_4

open trivial_implication_4 in
theorem trivial_implication_4 : implies_multi_hypothesis_g := by
  intro b edge_point intro_valuation_ring valuation_ring_pair_statement_theorem F _ _ C x w O hO
  have first : C.has_smooth_proper_model O ↔ C.smooth_proper_model_condition {x.sequence_term} O := by
    constructor
    · intro h
      obtain ⟨V, κ, L, _, _, _, ρ, φ, hk⟩ := (b.valuation_framework F C w O hO).1 h
      obtain ⟨j, hj⟩ := (b.valuation_subring_coatom_2 F C).1 x
      have hg := (b.words' F C).2.2.1
      obtain ⟨μ, Φ, -, -, hn⟩ :=
        edge_point F C.field C.genus_2 w O j hO hg hj.1 V φ ⟨κ, L, _, _, _, ρ, hk⟩
      obtain ⟨f, -, -, -, hf⟩ := hn (2 * C.genus_2 + 1) (by omega)
      have hw : exists_specialization_with_unramified_quotient C.genus_2 w.1 O j (existence_valuation_subring_bundle ((prod_mk_2 C x).Δ : Set C.X)) := by
        have : Subsingleton (convex_closure O f.1 ⧸ (⊤ : Ideal (convex_closure O f.1))) :=
          Ideal.Quotient.subsingleton_iff.2 rfl
        refine ⟨V, f, hf (by omega), ⊤, fun _ => ?_, subsingleton_algebra_finite_and_formally_unramified.1, subsingleton_algebra_finite_and_formally_unramified.2⟩
        simp [existence_valuation_subring_bundle]
      exact (condition_on_complement_places C x O).1 (intro_valuation_ring F (prod_mk_2 C x) w O j hO hj hw)
    · rintro ⟨𝒳, Z, t, i, z, hs, hp, hpb, -, -, -⟩
      exact ⟨𝒳, t, i, hs, hp, hpb⟩
  refine ⟨first, fun j hg hj => ?_⟩
  have hI : (prod_mk_2 C x).ideal_membership_via_integrality j ⊤ := by
    intro f a _
    simp
  rw [first, ← condition_on_complement_places, (valuation_ring_pair_statement_theorem F (prod_mk_2 C x) w O hO).1 j ⊤ hg hj hI]
  constructor
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5, -, -⟩
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
  · rintro ⟨ι, μ, O', B, h1, h2, h3, h4, h5⟩
    have : Subsingleton (B ⧸ (⊤ : Ideal (valuation_adjoin_subalgebra j)).comap B.val) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.comap_top)
    exact ⟨ι, μ, O', B, h1, h2, h3, h4, h5, subsingleton_algebra_finite_and_formally_unramified.1, subsingleton_algebra_finite_and_formally_unramified.2⟩

end bounded_height_framework.smooth_proper_integral_curve
