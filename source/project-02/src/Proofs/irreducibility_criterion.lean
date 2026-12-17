import Proofs.height_one_spectrum_bound
import Proofs.height_bound_transcendence

namespace bounded_height_framework.smooth_proper_integral_curve
open height_bound_conjectures_2 height_bound_transcendence MvPolynomial IntermediateField

def irreducibility_criterion_prop : Prop := ∀ G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic, good_polynomial_height_bound_transcendence G ↔ Irreducible G ∧
  ∃ (C : smooth_proper_integral_curve algebraic_closure_Q_galois_stabilizer_arithmetic) (x y : C.field), Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x ∧ algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus_2

theorem frame_dimension_equivalence {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] (g : ℕ) : height_bound_transcendence.integral_covering_and_lifting Ω g ↔ valuation_derivation_degree.V.integral_covering_and_lifting algebraic_closure_Q_galois_stabilizer_arithmetic Ω g :=
  exists_congr fun _ => forall₂_congr fun D _ => by
    rw [show Submodule.span algebraic_closure_Q_galois_stabilizer_arithmetic {f : Ω | ∀ v : valuation_subring_data_reduced_basis_valuation Ω, v.1 f ≤ WithZero.exp (D v)} = valuation_derivation_degree.V.bounded_element_submodule (k := algebraic_closure_Q_galois_stabilizer_arithmetic) D from
      (valuation_derivation_degree.V.bounded_element_submodule (k := algebraic_closure_Q_galois_stabilizer_arithmetic) D).span_eq]
    rfl

theorem transcendental_aeval_nonzero_field_extension_valuation {Ω : Type} [Field Ω] [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic Ω] {G : MvPolynomial (Fin 2) algebraic_closure_Q_galois_stabilizer_arithmetic} {x y : Ω} (ne : G ≠ 0)
    (tr : Transcendental algebraic_closure_Q_galois_stabilizer_arithmetic x) (top : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x, y⟯ = ⊤) (zero : aeval ![x, y] G = 0) : transcendental_extension_field_extension_valuation algebraic_closure_Q_galois_stabilizer_arithmetic Ω := by
  have alg : IsAlgebraic algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯ y := by
    by_contra h
    have one : AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic ![x] := algebraicIndependent_iff_transcendental.2 tr
    have h' : Transcendental (Algebra.adjoin algebraic_closure_Q_galois_stabilizer_arithmetic (Set.range ![x])) y := by
      rw [← transcendental_adjoin_iff, Matrix.range_cons_empty]
      exact h
    have two := (one.option_iff_transcendental y).2 h'
    have three : AlgebraicIndependent algebraic_closure_Q_galois_stabilizer_arithmetic ![x, y] := by
      convert two.comp ![some 0, none] (by decide) using 1
      ext i
      fin_cases i <;> rfl
    exact ne (algebraicIndependent_iff.1 three G zero)
  have := adjoin.finiteDimensional alg.isIntegral
  have e : algebraic_closure_Q_galois_stabilizer_arithmetic⟮x⟯⟮y⟯ = ⊤ := restrictScalars_injective algebraic_closure_Q_galois_stabilizer_arithmetic (by rw [adjoin_simple_adjoin_simple, top]; rfl)
  exact ⟨x, tr, ((equivOfEq e).trans topEquiv).toLinearEquiv.finiteDimensional⟩

theorem constructible_set_zero_set_cardinality_bound (T : constructible_set_conclusion_bundle) : irreducibility_criterion_prop := fun G => and_congr_right fun irreducible_of_monic_mod_maximal => by
  constructor
  · rintro ⟨Ω, _, _, x, y, g, tr, top, zero, two, gen⟩
    have fn : purely_transcendental algebraic_closure_Q_galois_stabilizer_arithmetic Ω := ⟨transcendental_aeval_nonzero_field_extension_valuation irreducible_of_monic_mod_maximal.ne_zero tr top zero, fun a ha =>
      minpoly.mem_range_of_degree_eq_one algebraic_closure_Q_galois_stabilizer_arithmetic a
        (IsAlgClosed.degree_eq_one_of_irreducible algebraic_closure_Q_galois_stabilizer_arithmetic (minpoly.irreducible ha.isIntegral))⟩
    obtain ⟨C, ⟨e⟩⟩ := T.curve_existence_property algebraic_closure_Q_galois_stabilizer_arithmetic Ω fn
    have h := (T.transport algebraic_closure_Q_galois_stabilizer_arithmetic _ _ e.symm _).1 (T.feasible_set_def algebraic_closure_Q_galois_stabilizer_arithmetic C).2.2.1
    have := alg_closed_extension_implies_bound h
    refine ⟨C, e.symm x, e.symm y, fun a => tr (by simpa using a.algHom (e : _ →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] Ω)), ?_, e.injective ?_,
      two.trans (((frame_dimension_equivalence g).1 gen).eq.trans (alg_closed_degree_equals_g T.standard h)).le⟩
    · have := congrArg (IntermediateField.map (e.symm : Ω →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] C.field)) top
      rw [adjoin_map, Set.image_pair, ← AlgHom.fieldRange_eq_map] at this
      exact this.trans (AlgHom.fieldRange_eq_top.2 e.symm.surjective)
    · have : (e : _ →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] Ω).comp (aeval ![e.symm x, e.symm y]) = aeval ![x, y] := by
        ext i
        fin_cases i <;> simp
      exact ((AlgHom.congr_fun this G).trans zero).trans (map_zero e).symm
  · rintro ⟨C, x, y, tr, top, zero, two⟩
    have h := (T.feasible_set_def algebraic_closure_Q_galois_stabilizer_arithmetic C).2.2.1
    have := alg_closed_extension_implies_bound h
    exact ⟨_, _, _, x, y, _, tr, top, zero, two, (frame_dimension_equivalence _).2 (alg_closed_degree_equals_g T.standard h ▸ valuation_derivation_degree.V.canonical_galois_element_satisfies_property)⟩

end bounded_height_framework.smooth_proper_integral_curve
