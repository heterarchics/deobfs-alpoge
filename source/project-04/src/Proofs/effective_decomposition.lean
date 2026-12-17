import Proofs.bounded_degree_implications
import Proofs.covering_transfer_bounds
import Proofs.interpolation_degree_bounds
set_option autoImplicit false

namespace transcendence_main_conjectures.delta_integrality_discriminant.Y
open MvPolynomial Set transcendence_main_conjectures.W transcendence_main_conjectures.valuation_approximation_interpolation.W
theorem mv_poly_valuation_diff_bound {σ : Type} {g : ℕ} (o : 2 ≤ g) (i j : σ) : effective_complexity_bounds.monomial_product_eval_multilinear_expansion_and_weighted_bounds g (X i - X j : MvPolynomial σ E291425.dual_algebraic_closure_Q) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => ?_⟩
  rw [coeff_sub, coeff_X', coeff_X']
  split_ifs
  · simpa using effective_complexity_bounds.zero_valuation_bound (g := g) (by omega)
  · simpa using effective_complexity_bounds.one_valuation_bound o
  · simpa using effective_complexity_bounds.int_natAbs_lt_implies_valuation (q := -1) (g := g) (by simp; omega)
  · simpa using effective_complexity_bounds.zero_valuation_bound (g := g) (by omega)
theorem alg_closed_preservation (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property) (vanishing_ideal : effective_complexity_bounds.effective_vanishing_ideal) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (u : Uncountable k) {N M σ : ℕ} (l : N ≤ σ) (l' : M ≤ σ) (o : 0 < σ) (π : Fin M → Fin N) {X : Set (Fin N → k)}
    (c : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate σ X) : derivation_approximation_framework.span_relation_weighted_sum_generators.main_sieve_estimate (effective_complexity_bounds.U 9 (effective_complexity_bounds.U 9 (S_bound σ))) (epsilon_closure (· ∘ π) X) := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, seq_q_param_toM, hg⟩ := transcendence_main_conjectures.degree_bound_algebraic_dependence.adjoin_trdeg_dependence T d
  choose a ha using fun i => basis_enum (d _ (seq_q_param_toM i))
  have : Algebra.IsAlgebraic ℚ E291425.dual_algebraic_closure_Q := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra E291425.dual_algebraic_closure_Q k := (IsAlgClosed.lift (R := ℚ) (S := E291425.dual_algebraic_closure_Q) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have two_pow_le_ack_three := Nat.le_mul_self ((σ + 1) ^ σ)
  have pow_four_le_two_pow := Nat.mul_le_mul_right σ l
  have substitution_hom : ∀ i : Fin n, effective_complexity_bounds.monomial_product_eval_multilinear_expansion_and_weighted_bounds (S_bound σ) (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((interpolation_polynomial_degree_bound_valuation_approximation_and_interpolation i).trans (by unfold S_bound; omega)), fun m => by
      rw [coeff_map]
      exact effective_complexity_bounds.int_natAbs_lt_implies_valuation ((interpolation_polynomial_coeff_bound i m).trans_lt (by unfold S_bound; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) = eval x (g i) := fun i x => by
    rw [ha, phi_eq_card_pow_g]
    simp
  have primrec2_const_second := Nat.le_mul_self σ
  have h_nonneg_product_18 := effective_complexity_bounds.U_lower_bound 9 (S_bound σ)
  have cd : Fintype.card (Fin n × (Fin N → Fin (σ + 1))) + M + N + 1 ≤ S_bound σ ∧ 2 ≤ S_bound σ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold S_bound
    omega
  have h := (vanishing_ideal k (Fin M) (Fin n × (Fin N → Fin (σ + 1))) (effective_complexity_bounds.U 9 (S_bound σ)) (by rw [Fintype.card_fin]; omega) inferInstance).1
    {w | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) = 0) ∧ ∀ j, z (π j) = w (.inr j)} (fun q => a q.1 q.2) u fun w w' s ⟨z, h, h'⟩ => by
      obtain ⟨z', t⟩ := (arbitrary_element_extension k _ (Fin N) (S_bound σ) (by rw [Fintype.card_sum, Fintype.card_fin M, Fintype.card_fin N]; omega) inferInstance).1 k w w' z s
      refine ⟨z', fun i => ?_, fun j => by simpa [sub_eq_zero] using (t _ (mv_poly_valuation_diff_bound cd.2 (.inr (π j)) (.inl (.inr j)))).1 (by simp [h' j])⟩
      have v := t _ ((substitution_hom i).multi_poly_index_map (by omega) (Sum.inl_injective.sumMap Function.injective_id))
      rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at v
      exact v.1 (h i)
  have e : {y | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) y ∈ {w : _ ⊕ Fin M → k | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom E291425.dual_algebraic_closure_Q) (teichm_ller_lift N σ i)) = 0) ∧
      ∀ j, z (π j) = w (.inr j)}} = (· ∘ π) '' X :=
    Set.ext fun y => exists_congr fun x => and_congr ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (seq_q_param_toM i))⟩ funext_iff.symm
  rw [e] at h
  refine ⟨{P ∈ vanishingIdeal k ((· ∘ π) '' X) | P.totalDegree ≤ _}, fun _ r => r.2, Eq.trans (Set.ext fun y => forall_congr' fun P => imp_congr_left ?_)
    ((congrArg (zeroLocus k) (h.2 _ (.inl rfl)).1).trans (zeroLocus_span _))⟩
  exact (mem_vanishingIdeal_iff.trans forall_mem_image).symm
theorem decomposition_and_linear_preservation_from_effective_bounds (arbitrary_element_extension : effective_complexity_bounds.effective_transfer_property) (sigma_tendsto_at_top : effective_complexity_bounds.height_reduction_statement) (vanishing_ideal : effective_complexity_bounds.effective_vanishing_ideal) : transcendence_main_conjectures.Y.prop_decomposition_and_linear_preservation := by
  refine ⟨fun s => effective_complexity_bounds.U 9 (effective_complexity_bounds.U 9 (S_bound (s + s + 1))), fun s => (bounded_by_m.ack_le_add_iter (U_bound_by 9 _) (bounded_by_m.ack_le_add_iter (c_bound _) (bounded_by_m.step_succ (j := 1) (.add .le_of_le_R .le_of_le_R)))).mono, fun s k _ _ _ N l X c => ?_⟩
  obtain ⟨K, _, _, _, u⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K), Uncountable K := let ⟨K, a, b, e, _, _, u, _⟩ := sigma_tendsto_at_top k k; ⟨K, a, b, e, u⟩
  have := derivation_approximation_framework.char_zero_extension k K
  have m := effective_complexity_bounds.U_lower_bound 9 (effective_complexity_bounds.U 9 (S_bound (s + s + 1)))
  exact ⟨y_cover_transfer (K := K) c fun Y y => (variety_decomposition_main vanishing_ideal u (by omega) (monotone_covering_transfer_prime_ideals y (by omega))).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 m), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, monotone_covering_transfer_prime_ideals (p.2.2 Z z).2 m⟩⟩,
    fun M l' f => proj (K := K) c f fun Y y => alg_closed_preservation arbitrary_element_extension vanishing_ideal u (by omega) (by omega) (by omega) _ (monotone_covering_transfer_prime_ideals y (by omega))⟩
end transcendence_main_conjectures.delta_integrality_discriminant.Y
