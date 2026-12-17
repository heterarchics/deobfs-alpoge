import Proofs.valuation_size_bounds

noncomputable section

namespace bounded_height_framework.definable_field_height_frame.valuation_implication_chain

open reduced_basis_valuation IntermediateField Module Set
open scoped NNReal Classical

namespace scaled_power_adjoin_integral

variable {F M : Type} [Field F] [Field M] [Algebra F M] (A : Finset M)

theorem up {c c' : ℕ} (h : c ≤ c') : bounded_set_by_valuation_function F (c • norm_of_finset id A) ⊆ bounded_set_by_valuation_function F (c' • norm_of_finset id A) :=
  bounded_set_by_valuation_function.mono (nsmul_le_nsmul_left (log_size_nonneg id A) h)

theorem product_ball {z : M} (h : z ∈ Algebra.adjoin F (A : Set M)) : ∃ c : ℕ, z ∈ bounded_set_by_valuation_function F (c • norm_of_finset id A) := by
  induction h using Algebra.adjoin_induction with
  | mem a ha => exact ⟨1, by simpa using bounded_set_by_valuation_function.norm_of_finset id ha⟩
  | algebraMap c => exact ⟨0, by simpa using bounded_set_by_valuation_function.const c⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', (submodule_4 F _).add_mem (up A (by omega) ha) (up A (by omega) hb)⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, ha⟩ := ha
    obtain ⟨c', hb⟩ := hb
    exact ⟨c + c', add_nsmul (norm_of_finset id A) c c' ▸ bounded_set_by_valuation_function.mul ha hb⟩

theorem int {z : M} (h : IsIntegral (Algebra.adjoin F (A : Set M)) z) : ∃ c : ℕ, z ∈ bounded_set_by_valuation_function F (c • norm_of_finset id A) := by
  obtain ⟨p, hp, h0⟩ := h
  choose c hc using fun i => product_ball A (p.coeff i).2
  refine ⟨(Finset.range p.natDegree).sup c, fun v frame_derivative_formula => not_lt.1 fun h => ?_⟩
  have h1 : 1 < v z := by exact_mod_cast (Real.one_le_exp (nsmul_nonneg (log_size_nonneg id A) _ v)).trans_lt h
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
    add_eq_zero_iff_eq_neg] at h0
  refine absurd (v.map_sum_lt (g := v z ^ p.natDegree) (by positivity) fun i hi => ?_) (by rw [h0]; simp)
  have h2 : v (p.coeff i) < v z := by exact_mod_cast (up A (Finset.le_sup hi) (hc i) v frame_derivative_formula).trans_lt h
  rw [map_mul, map_pow]
  refine (mul_lt_mul_of_pos_right h2 (by positivity)).trans_le ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ h1.le (Finset.mem_range.1 hi)

end scaled_power_adjoin_integral

open scaled_power_adjoin_integral in
theorem valuation_dominance_holds : valuation_dominance_alias := by
  intro F M _ _ _ A B hA
  simp only [algebraic_independence_bounding, mem_setOf_eq, bounded_set_by_valuation_function.mul_inverse_iff, id]
  induction B using Finset.induction_on with
  | empty => exact ⟨0, 1, one_ne_zero, by simpa using bounded_set_by_valuation_function.multiset_nil⟩
  | insert b B _ ih =>
    obtain ⟨c, f, pair_zero_eq_encode_decode_state, hf, hB⟩ := ih
    obtain ⟨y, residual_vector, hy⟩ := (isAlgebraic_adjoin_iff.1 (hA.1 b)).exists_integral_multiple
    obtain ⟨c₁, h1⟩ := product_ball A y.2
    obtain ⟨c₂, h2⟩ := int A hy
    have h3 := up A (c₁.le_add_right c₂) h1
    refine ⟨c + (c₁ + c₂), f * y, mul_ne_zero pair_zero_eq_encode_decode_state fun e => residual_vector (Subtype.ext e), ?_⟩
    rw [add_nsmul, Finset.forall_mem_insert, mul_assoc]
    exact ⟨bounded_set_by_valuation_function.mul hf h3, bounded_set_by_valuation_function.mul hf (up A (c₂.le_add_left c₁) h2), fun a ha =>
      mul_right_comm f a y ▸ bounded_set_by_valuation_function.mul (hB a ha) h3⟩

end bounded_height_framework.definable_field_height_frame.valuation_implication_chain
