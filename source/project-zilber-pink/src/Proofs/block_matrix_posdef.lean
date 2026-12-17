import Proofs.cartan_subalgebra_variety
import Proofs.lie_algebra_bilinear_form

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_ideal_dimension_bounds
open matrix_quadratic_form_bounds Matrix
variable {g r : ℕ}

theorem block_matrix_symm_posdef : ∀ (j : ℕ) (p : Fin j → triplet_structure (g + r)), (∀ i, p i ∈ extended_siegel_domain g r) → reindex_family_via_equiv_structure_transfer_via_reindexing j p ∈ extended_siegel_domain (g * j) (r * j)
  | 0, _, _ => ⟨isSymm_zero, isSymm_zero, PosDef.of_dotProduct_mulVec_pos (Matrix.ext fun i => i.elim0)
      fun _ h => absurd (funext fun i => i.elim0) h⟩
  | j + 1, p, h => (LT.block_matrix_bilinear.mem_set_block_diag_iff (reindex_family_via_equiv_structure_transfer_via_reindexing j (Fin.init p)) (p (Fin.last j))).2 ⟨block_matrix_symm_posdef j _ fun _ => h _, h _⟩

theorem bounded_power_submodule_implies_coefficient_lift (bound_iterated : germ_valuation_axioms) : prop_forall_lambda_zero := by
  intro g r j M
  refine ⟨?_, ?_⟩
  · induction j with
    | zero =>
      refine ⟨Fin.elim0, fun p h => ⟨block_matrix_symm_posdef _ p h, fun k => ?_⟩⟩
      have e : ∀ u v : Fin (g * 0 + r * 0) → ℂ, u ⬝ᵥ v = 0 := fun u v => Finset.sum_eq_zero fun i => i.elim0
      rw [Fin.prod_univ_zero, co, filtration_matroid, tsum_eq_single 0 fun n hn => absurd (funext fun i => i.elim0) hn]
      simp only [e, zero_div, add_zero, sub_zero, ex, mul_zero, Complex.exp_zero]
    | succ j ih =>
      obtain ⟨π, hπ⟩ := ih
      obtain ⟨π₁, π₂, h1, -⟩ := (bound_iterated g r).2 (g * j) (r * j) M
      refine ⟨fun i k => Fin.lastCases (π₂ k) (fun i => π i (π₁ k)) i, fun p h => ⟨block_matrix_symm_posdef _ p h, fun k => ?_⟩⟩
      obtain ⟨a1, a2⟩ := hπ (Fin.init p) fun _ => h _
      refine (h1 _ a1 _ (h _) k).trans ?_
      simp only [a2, Fin.prod_univ_castSucc, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.init]
  · rintro _ h ⟨d, rfl⟩
    have d0 : 0 < d := Nat.pos_of_mul_pos_left h
    refine ⟨fun k => (k.1, fun i => ⟨k.2 i * d, Nat.mul_lt_mul_of_pos_right (k.2 i).2 d0⟩), fun T k => ?_⟩
    simp only [co, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ) ≠ 0)]

end theta_series_lie_algebra.lie_ideal_dimension_bounds
