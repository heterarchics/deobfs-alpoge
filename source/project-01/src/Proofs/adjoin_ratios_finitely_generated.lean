import Proofs.valuation_ring_derivations

noncomputable section

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.valuation_ring_ideal_equivalence transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace ideal_saturation_main_theorems.G

theorem zero_counting_strip.FG_preserved_under_equiv {N : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R}
    (h : IntermediateField.adjoin K {w | ∃ i j, w = x i / x j} = ⊤) : (⊤ : IntermediateField K R).FG :=
  h ▸ IntermediateField.fg_adjoin_of_finite ((Set.finite_range fun q : Fin N × Fin N => x q.1 / x q.2).subset
    fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)

open eval_subst_valuation fourier_series_properties in
theorem theorem_chain : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_monotonicity_property → valuation_ring_inclusion_valuation_subalgebra_implications := by
  intro _ loc_additive mv_poly_add_coeff cr N n r r' K R _ _ _ _ x x' ψ ψ' v v' g ⟨z, D, m, tb, du, m0, m_theorem, ge⟩ sum_is_type_fn O fiber_over_set
  have f := G_composition (zero_counting_strip.FG_preserved_under_equiv v.choose_spec.choose_spec.2.2.2) tb du
  obtain ⟨⟨u, c, h⟩, -⟩ := mv_poly_add_coeff N n K R x z D O v f fiber_over_set
  obtain ⟨⟨u', c', -⟩, -⟩ := mv_poly_add_coeff N n K R x' z D O v' f fiber_over_set
  obtain ⟨i, hi⟩ := ge O fiber_over_set
  have ring_int_embedding := pow_ne_zero m c.2.1
  have k : O.valuation (wronskian_2x2 D u ^ m) ≤ O.valuation (ψ' i) := ((map_pow _ _ _).trans_le
    (pow_le_pow_left' (cr N n K R x' z D O v' f fiber_over_set N r x ψ u' u g c' c.1) m)).trans (hi u' c'.1)
  have i0 : ψ' i ≠ 0 := (Valuation.pos_iff _).1 (((Valuation.pos_iff _).2 ring_int_embedding).trans_le k)
  obtain ⟨B, e, d, -⟩ := loc_additive N K R x O (map_ne_zero_2 (h m _ (m_theorem i))) fiber_over_set
  obtain ⟨B', e', -, -, le⟩ := loc_additive r' K R ψ' O (Function.ne_iff.2 ⟨i, i0⟩) fiber_over_set
  have a : ∀ j, ψ' j / wronskian_2x2 D u ^ m ∈ B := fun j => by
    have := h m _ (m_theorem j)
    rwa [← e] at this
  rw [sum_is_type_fn O fiber_over_set, ← e, ← e']
  refine (le i i0).2 B d fun j => ?_
  rw [← div_div_div_cancel_right₀ ring_int_embedding, div_eq_mul_inv]
  exact B.mul_mem (a j) ((d _ (a i)).2 ((div_valuation_eq_one ring_int_embedding).2 (((adjugate_times_eval ring_int_embedding).1 (d _ (a i)).1).antisymm k)))

end ideal_saturation_main_theorems.G
