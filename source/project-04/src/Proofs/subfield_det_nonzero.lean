import Proofs.vanishing_factorization
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace canonical_height_and_annihilator_conjectures.growth_param_conditions.monomial_basis_wronskian_transcendence
open MvPolynomial Module reduction_valuation_roth height_chain_conjectures canonical_height_and_annihilator_conjectures.growth_param_conditions
noncomputable section
variable {L : Type} [Field L] {N : ℕ}

theorem det_mem_valuation_subring_intermediate_field_integral_subalgebra {k : ℕ} (E : Subfield L) (M : Matrix (Fin k) (Fin k) L)
    (hM : ∀ i j, M i j ∈ E) : M.det ∈ E := by
  have hE : M = (E.subtype : E →+* L).mapMatrix (Matrix.of fun i j => (⟨M i j, hM i j⟩ : E)) := by
    ext i j; rfl
  rw [hE, ← RingHom.map_det]
  exact SetLike.coe_mem _

theorem eval_matrix_determinant_nonzero {n m : ℕ} (g : Fin n → birational_change L N) (hg : LinearIndependent L g) (hm : ∀ a, (g a).IsHomogeneous m)
    (E : Fin n → Subfield L) (z : Fin n → finsupp_zmod_p L N) (hc : ∀ i a α, (g a).coeff α ∈ E i) (hz : ∀ i j, j < i → ∀ a, z j a ∈ E i)
    (h : ∀ i, no_vanishing_over_subfield (E i) (z i)) : (Matrix.of fun a i => eval (z i) (g a)).det ≠ 0 := by
  revert g hg hm E z hc hz h
  induction n with
  | zero =>
    intro g hg hm E z hc hz h
    simp [Matrix.det_isEmpty]
  | succ n ih =>
    intro g hg hm E z hc hz h det_bound_divisibility
    set M : Matrix (Fin (n + 1)) (Fin (n + 1)) L := Matrix.of fun a i => eval (z i) (g a) with matrix_def_proof
    rw [Matrix.det_succ_column _ (Fin.last n)] at det_bound_divisibility
    set c : Fin (n + 1) → L := fun a =>
      (-1) ^ (a + Fin.last n : ℕ) * (M.submatrix a.succAbove (Fin.last n).succAbove).det with h_c_def_4
    have exists_orthogonal_nilpotent_element : ∀ a, c a ∈ E (Fin.last n) := by
      intro a
      refine mul_mem (pow_mem (neg_mem (one_mem _)) _) (det_mem_valuation_subring_intermediate_field_integral_subalgebra _ _ ?_)
      intro b j
      simp only [M, Matrix.submatrix_apply, Matrix.of_apply]
      refine MvPolynomial.eval_mem (fun α _ => hc _ _ α) (fun t => hz _ _ ?_ t)
      rw [Fin.succAbove_last]
      exact Fin.castSucc_lt_last j
    set G : birational_change L N := ∑ a, c a • g a with h_zero
    have h_min_spec : G = 0 := by
      apply h (Fin.last n) G m
      · have hmem : G ∈ homogeneousSubmodule (Fin (N + 1)) L m :=
          Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ ((mem_homogeneousSubmodule _ _).2 (hm a))
        exact (mem_homogeneousSubmodule _ _).1 hmem
      · intro α
        simp only [G, coeff_sum, coeff_smul, smul_eq_mul]
        exact sum_mem fun a _ => mul_mem (exists_orthogonal_nilpotent_element a) (hc _ _ _)
      · rw [← det_bound_divisibility, h_zero, map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [c, M, smul_eval, Matrix.of_apply]
        ring
    have house_zero_eq_zero_house_function_and_theta_polynomials := (Fintype.linearIndependent_iff.1 hg) c h_min_spec (Fin.last n)
    have kernel_nonzero : c (Fin.last n) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      have ih_result_4 := ih (g ∘ Fin.castSucc) (hg.comp _ (Fin.castSucc_injective n)) (fun a => hm _)
        (E ∘ Fin.castSucc) (z ∘ Fin.castSucc) (fun i a α => hc _ _ α)
        (fun i j hij a => hz _ _ (Fin.castSucc_lt_castSucc_iff.2 hij) a) (fun i => h _)
      convert ih_result_4 using 2
      ext a i
      simp [M, Fin.succAbove_last]
    exact kernel_nonzero house_zero_eq_zero_house_function_and_theta_polynomials

end
end canonical_height_and_annihilator_conjectures.growth_param_conditions.monomial_basis_wronskian_transcendence
