module
public import Proofs.witt_frobenius_endomorphism

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework_2
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem null_ideal_monotonicity_bounded_height_framework_2 : null_ideal_monotonicity_bounded_height_framework_3 := by
  intro p _ K _ ν κ κ' φ n k k' s ψ r r' τ τ' γ γ' U U' hD hB h0 hU
  have key : ∀ j, j ≤ s →
      (null p K n k r τ γ U j).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp [null]
    | succ j ih =>
      intro hj
      have hjs : j < s := hj
      have ih' := ih (Nat.le_of_succ_le hj)
      rw [null, null, Submodule.map_sup]
      refine sup_le_sup ih' ?_
      refine (Submodule.map_inf_le _).trans (inf_le_inf (hB j hjs) ?_)
      refine le_iInf fun f => (Submodule.map_mono (iInf_le _ f)).trans ?_
      rw [Submodule.map_mul, Submodule.map_sup, Submodule.map_sup]
      have h_deformation : (Submodule.span K {U j f}).map ψ.toLinearMap ≤ Submodule.span K {U' j f} := by
        rw [Submodule.map_span, Set.image_singleton]
        exact Submodule.span_le.2 (by simpa using hU j hjs f)
      exact mul_le_mul' (sup_le_sup (sup_le_sup h_deformation h0) ih') hD
  exact key s le_rfl

end bounded_height_framework_2
