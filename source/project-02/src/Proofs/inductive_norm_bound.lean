module
public import Proofs.power_basis_height_bound

@[expose] public section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition

open NumberField

variable {K : Type*} [Field K] [NumberField K] {E : Type*} [AddCommGroup E] [Module K E]

private theorem norm_structure_quotient_norm_decomposition.witt_map_zero (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) :
    N.toFun w 0 = 0 := by
  simpa using N.smul w 0 0

private theorem norm_structure_quotient_norm_decomposition.nonneg_order_subring (N : norm_structure_quotient_norm_decomposition K E) (w : InfinitePlace K) (s : E) :
    0 ≤ N.toFun w s := by
  have h := N.add_le w s ((-1 : K) • s)
  rw [N.smul, show s + (-1 : K) • s = 0 by simp, norm_structure_quotient_norm_decomposition.witt_map_zero] at h
  have hw : w (-1 : K) = 1 := by
    rw [← InfinitePlace.norm_embedding_eq, map_neg, map_one, norm_neg, norm_one]
  rw [hw, one_mul] at h
  linarith

theorem main_result_instance_inductive_step_norm_bound : inductive_step_norm_bound := by
  intro K _ _ E _ _ _ _ N M Q f lam hQ hf hfl exists_orthogonal_nilpotent_element s hs approximation_bound_transfer t
  obtain ⟨q, integral_valued_implies_bounded_denominator, h_mem_2, α, hα⟩ := hQ t
  have h_extra_71 : (q : 𝓞 K) • s - α • f ∈ M := M.sub_mem (M.smul_mem _ hs) (M.smul_mem _ hf)
  have hxK : (q : 𝓞 K) • s - α • f = (q : K) • s - (α : K) • f := by
    rw [← algebraMap_smul K (q : 𝓞 K) s, ← algebraMap_smul K α f, map_natCast]
  have hx0 : (q : 𝓞 K) • s - α • f ≠ 0 := by
    intro h0
    rw [hxK, sub_eq_zero] at h0
    have hq : (q : K) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    refine approximation_bound_transfer (Submodule.mem_span_singleton.mpr ⟨(q : K)⁻¹ * α, ?_⟩)
    rw [mul_smul, ← h0, smul_smul, inv_mul_cancel₀ hq, one_smul]
  obtain ⟨w, hw⟩ := exists_orthogonal_nilpotent_element _ h_extra_71 hx0
  refine ⟨w, ?_⟩
  have hsplit : (q : 𝓞 K) • s - α • f =
      (q : K) • (s - t w • f) + ((q : K) * t w - α) • f := by
    rw [hxK, smul_sub, sub_smul, smul_smul]
    abel
  have h_q_le_q : (q : ℝ) ≤ Q := by exact_mod_cast h_mem_2
  have hbound : N.toFun w ((q : 𝓞 K) • s - α • f) ≤
      q * N.toFun w (s - t w • f) + 1 / 4 * lam := by
    rw [hsplit]
    refine (N.add_le _ _ _).trans ?_
    rw [N.smul, N.smul, InfinitePlace.map_natCast]
    gcongr
    · exact norm_structure_quotient_norm_decomposition.nonneg_order_subring N w f
    · exact hα w
    · exact hfl w
  have hd := norm_structure_quotient_norm_decomposition.nonneg_order_subring N w (s - t w • f)
  nlinarith

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.quotient_norm_decomposition
