import Proofs.abelian_variety_heights
import Proofs.integral_nullstellensatz
set_option autoImplicit false
open MvPolynomial
open Sum (inl inr elim)

theorem theta_abelian_variety_heights.P.is_toric_image_set.one_2 (r_log_bound : theta_abelian_variety_heights.height_inequality_from_valuation_bound_theta_abelian_variety_heights) {σ ι : Type} [Fintype σ] [Fintype ι] (u : ι → σ) (G : σ → ι → MvPolynomial σ theta_abelian_variety_heights.Q) : ∃ C : ℝ, ∀ p : σ → theta_abelian_variety_heights.Q, p ∘ u ≠ 0 →
    (∀ k c, c * p k = 1 → ∑ i, eval (c • p) (G k i) * (c • p) (u i) = 1) → theta_abelian_variety_heights.ht p ≤ C + theta_abelian_variety_heights.ht (p ∘ u) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Finset (σ →₀ ℕ), ∀ k i, (G k i).support ⊆ D :=
    ⟨Finset.univ.biUnion fun x : σ × ι => (G x.1 x.2).support, fun k i => Finset.subset_biUnion_of_mem (fun x : σ × ι => (G x.1 x.2).support) (Finset.mem_univ (k, i))⟩
  refine ⟨Real.log ((Fintype.card (ι × D) + 1 : ℕ) : ℝ) + theta_abelian_variety_heights.ht (theta_abelian_variety_heights.one_2 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2), fun p hp h => ?_⟩
  have := r_log_bound σ ι (Option (σ × ι × D)) p (p ∘ u) (theta_abelian_variety_heights.one_2 fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) 1 1 1 (Fintype.card (ι × D) + 1) one_ne_zero hp
    (fun h0 => one_ne_zero (congrFun h0 none)) (Nat.succ_pos _) fun v => by
      rw [map_one, one_mul, pow_one, pow_one]
      exact theta_abelian_variety_heights.P.is_toric_image_set.monoid_inequality_bound v u G D hD (Real.iSup_nonneg fun _ => v.nonneg _)
        (fun k i m => le_ciSup (f := fun o => v (theta_abelian_variety_heights.one_2 (fun x : σ × ι × D => (G x.1 x.2.1).coeff x.2.2) o)) (Finite.bddAbove_range _) (some (k, i, m))) p
        (fun h0 => hp (by rw [h0]; rfl)) h
  rw [Nat.cast_one, one_mul, one_mul] at this
  linarith

theorem theta_abelian_variety_heights.P.resolution_transfer_to_subfield (hk : theta_abelian_variety_heights.tensor_extension_with_matrix_compatibility) (r_log_bound : theta_abelian_variety_heights.height_inequality_from_valuation_bound_theta_abelian_variety_heights) : theta_abelian_variety_heights.subgroup_bound_via_pairing := by
  intro ι κ _ _ e S hh h0
  let := e.toAlgebra
  obtain ⟨G, hG⟩ := theta_abelian_variety_heights.P.is_toric_image_set.index_type_constructor (K := theta_abelian_variety_heights.Q) S hh h0
  obtain ⟨C1, h1⟩ := theta_abelian_variety_heights.P.is_toric_image_set.one_2 r_log_bound (inl : ι → ι ⊕ κ) fun k i => G k (inl i)
  obtain ⟨main_rank_bound, h2⟩ := theta_abelian_variety_heights.P.is_toric_image_set.one_2 r_log_bound (inr : κ → ι ⊕ κ) fun k i => G k (inr i)
  refine ⟨max C1 main_rank_bound, fun a b s t hs hS => ?_⟩
  obtain ⟨l, integral_operator_analytic, a0, index_three, h⟩ := hG a b s t hs hS
  have a1 : theta_abelian_variety_heights.ht (elim a (l • b)) ≤ C1 + theta_abelian_variety_heights.ht a := h1 (elim a (l • b)) a0 fun k c hc => (h k c hc).1
  have a2 : theta_abelian_variety_heights.ht (elim a (l • b)) ≤ main_rank_bound + theta_abelian_variety_heights.ht (l • b) := h2 (elim a (l • b)) (smul_ne_zero integral_operator_analytic index_three) fun k c hc => (h k c hc).2
  have a3 : theta_abelian_variety_heights.ht a ≤ theta_abelian_variety_heights.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) a).2.2.2.2.2.1 fun j => Or.inr ⟨inl j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have a_le_t_minus_invR_times_J_with_Q : theta_abelian_variety_heights.ht (l • b) ≤ theta_abelian_variety_heights.ht (elim a (l • b)) := (hk _ _ (elim a (l • b)) (l • b)).2.2.2.2.2.1 fun j => Or.inr ⟨inr j, 1, IsOfFinOrder.one, (one_mul _).symm⟩
  have iterated_double_bound_ackermann_five : theta_abelian_variety_heights.ht (l • b) = theta_abelian_variety_heights.ht b := (hk _ _ (l • b) b).2.1 b ⟨l, integral_operator_analytic, rfl⟩
  rw [abs_le]
  constructor <;> linarith [le_max_left C1 main_rank_bound, le_max_right C1 main_rank_bound]
