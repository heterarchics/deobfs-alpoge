import Proofs.tensor_norm_box_property
import Proofs.tensor_box_submodule_filtration

namespace bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence

open Module TensorProduct
open scoped NNReal Classical

theorem main_result_49 : long_chain_implies_uniform_derivation_witness := by
  intro c hA hB hI hT h_mem_4 hS hL L Ω F _ _ _ _ _ _ t ht hg C p hp h_mul_le_mul_15 a a' n α α' ha' ha hF hN hN'
  have ad : ∀ m : ℤ, 2 ≤ m → admissible_norm (C.ν m) (C.X.R m 0) := fun m hm => (hB L Ω F t ht hg C m hm).1
  have h1 := ad a (by omega)
  have h2 := ad a' (by omega)
  have hτ := h_mem_4 Ω F F L t ht _ _ _ _ h1 h2
  have e0 : box_kernel_intersection C.X a a' 0 = box (C.X.R a 0) (C.X.R a' 0) := by rw [box_kernel_intersection, valuation_ge_zero_of_zero_poly, inf_top_eq]
  have h_decomp_12 := (hA.degree L Ω t ht F F (F ⊗[Ω] F)).tensor _ _ _ (TensorProduct.mk Ω F F) _ _ α α' h1 h2 hτ
    (fun b v frame_derivative_formula v' hv' => (hT Ω F F b.1 _ _ _ _ (h1.1 b) (h2.1 b)).2.2 v frame_derivative_formula v' hv') hN hN'
  have := hS Ω (F ⊗[Ω] F) F L t ht _ (fun i => C.ν (a + a' + i)) (box_kernel_intersection C.X a a') (iterated_derivation_tensor_map C.X.D) p
    (fun i => ((i * (i - a) : ℕ) : ℝ) / 2) (α + α') n (e0 ▸ hτ) (fun i => by rw [box_kernel_intersection, iterated_derivation_succ_kernel, box_kernel_intersection, inf_assoc])
    (e0 ▸ h_decomp_12) hp fun i hi => by
      rw [hF i hi]
      exact ⟨ad _ (by omega), fun b => hL L Ω F t ht C.X b hg _ (h_mul_le_mul_15 b) a a' i ha' ha (hF i hi)⟩
  refine this.trans (add_le_add (le_of_eq (Finset.sum_congr rfl fun i hi => ?_))
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)))
  · rw [hF i (Finset.mem_range.1 hi)]
  · have rk : ∀ m : ℕ, 2 ≤ m → (finrank Ω (C.X.R m 0) : ℝ) ≤ 2 * genus_2 Ω F * m := by
      intro m hm
      have hd : ((m : ℤ) • C.X.K + 0).degree_2 = m * (2 * genus_2 Ω F - 2) := by rw [add_zero, degree_smul, c.rank_formula_3]
      have hg' : (2 : ℤ) ≤ genus_2 Ω F := by exact_mod_cast hg
      have hm' : (2 : ℤ) ≤ m := by exact_mod_cast hm
      have := c.finrank_degree Ω F _ (by rw [hd]; nlinarith)
      rw [hd] at this
      have h' : (finrank Ω (C.X.R m 0) : ℤ) ≤ 2 * genus_2 Ω F * m := by
        unfold Frame.R
        nlinarith
      exact_mod_cast h'
    rw [e0, ((hI Ω F F _).2 _).1]
    push_cast
    refine (mul_le_mul (rk a (by omega)) (rk a' (by omega)) (by positivity) (by positivity)).trans (le_of_eq ?_)
    ring

end bounded_height_framework.reduced_basis_valuation.integral_closure_condition_integral_closure_valuation_correspondence
