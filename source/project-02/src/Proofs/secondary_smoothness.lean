import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem secondary_smoothness_conclusion : prop_implies_lattice_reduction_valuation_main_results_10 := by
  intro c k F _ _ _ hc X
  have : CharZero k := hc.char_zero_k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨G, _, _, _, _, _, _, hG, hE⟩ := c.alg_closed_ext k F (AlgebraicClosure F)
  obtain ⟨hD, hA⟩ := c.derivation_ext_reduced k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨hP, hU⟩ := c.place_correspondence_2 k F (AlgebraicClosure F) G hc hG hE
  obtain ⟨D', hD'⟩ := hD X.D
  have key : ∀ (P : valuation_subring_data_reduced_basis_valuation k F) (P' : valuation_subring_data_reduced_basis_valuation (AlgebraicClosure F) G),
      (∀ f, P'.to_fin_conversion (algebraMap F G f) = P.to_fin_conversion f) ↔ P'.R.comap (algebraMap F G) = P.R := by
    intro P P'
    constructor
    · intro h
      ext f
      rw [ValuationSubring.mem_comap, c.valuation_ring_char _ _ P', c.valuation_ring_char _ _ P]
      unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup
      rw [h f, map_eq_zero]
    · intro h
      rcases hP P' with ⟨P₀, h₀, h₁⟩ | h₀
      · obtain rfl : P₀ = P := eq_of_radius_eq (h₀.symm.trans h)
        exact h₁
      · refine absurd ?_ P.ne_top
        rw [← h, eq_top_iff]
        intro f _
        rw [ValuationSubring.mem_comap, c.valuation_ring_char _ _ P']
        exact h₀ f
  refine ⟨{ Φ := AlgebraicClosure F, G := G, i := IsScalarTower.toAlgHom k F _, j := IsScalarTower.toAlgHom k F G
            Y := ⟨algebraMap F G X.x, D', by rw [hD', X.hD, map_one]⟩
            integral_over_F_implies_algebraic_over_O := fun e => ?_
            v_rank_eq_g := c.base_field_invariance_2 k F (AlgebraicClosure F) G hc hG hE
            inj := hE.2
            frame := ⟨rfl, hD'⟩
            nonempty_extension_existence_valuation_ideal_multiplicative_properties := fun P' => (hP P').imp (fun ⟨P, _, h⟩ => ⟨P, h⟩) id
            above := fun P => ?_
            shift_deriv := fun d a h => ?_ }⟩
  · obtain ⟨p, hp, he⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) e
    exact ⟨p, hp, he⟩
  · obtain ⟨P', h, hu⟩ := hU P
    exact ⟨P', (key P P').2 h, fun P'' h'' => hu P'' ((key P P'').1 h'')⟩
  · obtain ⟨a', ha', -⟩ := c.unique_derivation_ext F (AlgebraicClosure F) a
    obtain ⟨A, h₁, h₂⟩ := hA a a' d h fun e => by
      rw [IsScalarTower.algebraMap_apply k F (AlgebraicClosure F), ha', h e, ← IsScalarTower.algebraMap_apply]
    exact ⟨a', A, h₂, ha', h₁⟩

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
