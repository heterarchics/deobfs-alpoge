import Proofs.adic_valuation_chain

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.automorphism_preservation
open coefficient_bundle

theorem automorphism_preserves_order_automorphism_preservation {R : Type} [CommRing R] {Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΨ : graded_automorphism 1 Ψ) {j : ℕ}
    {y : R⸨X⸩} (hy : leading_term_at_k j y) : leading_term_at_k j (Ψ y) := by
  obtain ⟨h1, h2⟩ := hΨ (-(j : ℤ)) y hy.2
  refine ⟨?_, h1⟩
  rw [h2, hy.1]
  simp

theorem relation_preserved_under_map_curve_point_valuation_bounds {R : Type} [CommRing R] {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (Ψ : R⸨X⸩ →ₐ[R] R⸨X⸩) (h : bivariate_vanishing_with_weighted_degree_bound a b y z F) : bivariate_vanishing_with_weighted_degree_bound a b (Ψ y) (Ψ z) F := by
  refine ⟨?_, h.2⟩
  have e : (![Ψ y, Ψ z] : Fin 2 → R⸨X⸩) = fun i => Ψ (![y, z] i) := by
    ext i
    fin_cases i <;> rfl
  rw [e, ← MvPolynomial.comp_aeval_apply, h.1, map_zero]

theorem coeff_integrality_under_valuation (cells : pair_with_step_bound) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ}
    (D' : step_function_structure_matrix_step_filtration_foundations L g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hD' : D'.good_hypotheses) (hN : D'.sub_equiv_mapped_inductive)
    (hdisc : ∀ p ∈ tail_index_range g, O.valuation (D'.c p.1 p.2) < 1) (j : ℕ) (hj : j ∈ Set.Icc (2 * g) (4 * g + 1)) :
    ∀ n, (D'.f j).coeff n ∈ O := by
  have interleaved_element_construction := cells.height_with_iff.ring_span_char L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hchain : good_sequence_definition g D'.ring D'.f := ⟨hN.1, fun i hi => ⟨hmem i, interleaved_element_construction.2.1 i hi.1⟩⟩
  have hw : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1),
      coeffs_in_set_up_to_degree (O.toSubring : Set L) i ((4 * g + 2) ^ 2) (D'.f i) := by
    intro i hi w h_bound_67
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · simp only [Nat.cast_zero, zero_sub]
      rw [(interleaved_element_construction.2.1 i hi.1).1]
      exact O.toSubring.one_mem
    · have hp : ((i, (w : ℤ)) : ℕ × ℤ) ∈ tail_index_range g :=
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi, Finset.mem_Icc.mpr ⟨show (1 : ℤ) ≤ w by exact_mod_cast hw0,
          show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ) by exact_mod_cast h_bound_67⟩⟩
      exact (O.valuation_le_one_iff _).mp (hdisc _ hp).le
  exact fun n => ((cells.height_with_iff.generate L O.toSubring g D' hg hs hD').1 D'.f hchain hw).1 j hj n

theorem frame_ring_membership_under_conjugation (cells : pair_with_step_bound) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : step_function_structure_matrix_step_filtration_foundations O g)
    (D' : step_function_structure_matrix_step_filtration_foundations L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hD' : D'.good_hypotheses) (hiso : (D.map O.subtype).matroid_isomorphism D' 1 Φ)
    (j : ℕ) (hj : 2 * g ≤ j) :
    leading_term_at_k j (D'.f j) ∧ D'.f j ∈ D'.ring ∧ Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧
      leading_term_at_k j (Φ.symm (D'.f j)) := by
  have hmono := (cells.height_with_iff.ring_span_char L g D' hD').2.1 j hj
  have hmem : D'.f j ∈ D'.ring := Algebra.subset_adjoin (Set.mem_range_self j)
  have hsymm : graded_automorphism 1 Φ.symm := by
    have := (((cells.height_with_iff.jacobian_groupoid_props L).2 1).2 Φ hiso.1).1
    rwa [inv_one] at this
  refine ⟨hmono, hmem, ?_, automorphism_preserves_order_automorphism_preservation hsymm hmono⟩
  have tau_maps_into_o := hmem
  rw [← hiso.2] at tau_maps_into_o
  obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.mp tau_maps_into_o
  have hx' : Φ.symm (D'.f j) = x := by
    rw [← hxe]
    simp
  rw [hx']
  exact hx

theorem algebraic_element_satisfies_polynomial (cells : pair_with_step_bound) {L : Type} [Field L] {g : ℕ} (D' : step_function_structure_matrix_step_filtration_foundations L g) (hg : 0 < g)
    (hD' : D'.good_hypotheses) (Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩) (j : ℕ) (hj : 2 * g ≤ j) :
    ∃ F : MvPolynomial (Fin 2) L, bivariate_vanishing_with_weighted_degree_bound j (j + 1) (D'.f j) (D'.f (j + 1)) F ∧
      bivariate_vanishing_with_weighted_degree_bound j (j + 1) (Ψ (D'.f j)) (Ψ (D'.f (j + 1))) F := by
  have interleaved_element_construction := cells.height_with_iff.ring_span_char L g D' hD'
  have hmem : ∀ i, D'.f i ∈ D'.ring := fun i => Algebra.subset_adjoin (Set.mem_range_self i)
  have hcop : j.Coprime (j + 1) := by simp
  obtain ⟨F, hF⟩ := (cells.height_with_iff.relation L j (j + 1) (D'.f j) (D'.f (j + 1)) (by omega) (by omega) hcop
    (interleaved_element_construction.2.1 j hj) (interleaved_element_construction.2.1 (j + 1) (by omega))).2.2.2 g D' inferInstance hD' (hmem j) (hmem (j + 1))
  exact ⟨F, hF, relation_preserved_under_map_curve_point_valuation_bounds Ψ hF⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.zeta_function_structure.automorphism_preservation
