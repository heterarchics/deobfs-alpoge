import Proofs.valuation_subalgebra_property
import Proofs.valuation_subalgebra_construction

noncomputable section

open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.valuation_ring_ideal_equivalence transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J

namespace ideal_saturation_main_theorems.G

namespace fourier_series_properties

variable {N n : ℕ} {K R : Type} [Field K] [Field R] [Algebra K R] {x : Fin N → R} {O : ValuationSubring R} {a : R}

theorem map_ne_zero_2 (h : a ∈ modular_action_structure K x O) : x ≠ 0 := by
  obtain ⟨-, -, -, l, -, -, n, -⟩ := h
  exact Function.ne_iff.2 ⟨l, n⟩

theorem implies_loc (loc_additive : adapted_step_submodule_bounds) (o : Over K O) (h : a ∈ modular_action_structure K x O) : a ∈ O := by
  obtain ⟨B, e, d, -⟩ := loc_additive N K R x O (map_ne_zero_2 h) o
  rw [← e] at h
  exact (d a h).1

theorem G_composition {z : Fin n → R} {D : Fin n → Derivation K R R} (fg : (⊤ : IntermediateField K R).FG)
    (tb : IsTranscendenceBasis K z) (du : (Matrix.of fun i j => D i (z j)) = 1) : derivation_approximation_framework.tangent_space_structure z D :=
  ⟨fg, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩

end fourier_series_properties

open eval_subst_valuation fourier_series_properties in
theorem valuation_subalgebra_implication_chain : extended_hypothesis_structure → adapted_step_submodule_bounds → integral_closure_and_intersection_property → valuation_monotonicity_property := by
  intro o loc_additive mv_poly_add_coeff N n K R _ _ _ _ x z D O v f fiber_over_set N' r x' ψ u u' ⟨z', D', m, tb, du, m0, m_theorem, ge⟩ ch hu
  have f' := G_composition f.fg tb du
  have e := ((o.main_result_6_2 K R f.fg (Fin n) z' tb).2 z D f).2 D' f'
  obtain ⟨⟨u₀, c₀, h₀⟩, -⟩ := mv_poly_add_coeff N n K R x z' D' O v f' fiber_over_set
  obtain ⟨i, hi⟩ := ge O fiber_over_set
  have k : O.valuation (wronskian_2x2 D' u') ^ m ≤ O.valuation (wronskian_2x2 D' u₀) ^ m := (hi u' hu).trans
    (((adjugate_times_eval (pow_ne_zero m c₀.2.1)).1 (implies_loc loc_additive fiber_over_set (h₀ m _ (m_theorem i)))).trans_eq (map_pow _ _ _))
  refine le_trans ?_ (ch.2.2 u₀ c₀.1)
  rw [e u', e u₀, map_mul, map_mul]
  exact mul_le_mul' le_rfl (exists_root_extending_independent_tuple m0 k)

end ideal_saturation_main_theorems.G
