import Proofs.valuation_separating_element
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace height_chain_conjectures.K
open MvPolynomial Module Set
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open IntermediateField (adjoin)
noncomputable section
variable {k Ω Ω' ι σ τ : Type} [Field k] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k Ω']

variable [Fintype ι] {S : Set (MvPolynomial ι k)} {T : ℕ}

theorem lattice_reindexing_linear_maps.mul {z : ι → Ω} {D D' : ℕ} {a b : Ω} (h : lattice_reindexing_linear_maps k z D a) (h' : lattice_reindexing_linear_maps k z D' b) : lattice_reindexing_linear_maps k z (D + D') (a * b) := fun O o => by
  rw [map_mul, pow_add]; exact mul_le_mul' (h O o) (h' O o)
theorem lattice_reindexing_linear_maps.mono {z : ι → Ω} {D D' : ℕ} {a : Ω} (h : lattice_reindexing_linear_maps k z D a) (e : D ≤ D') : lattice_reindexing_linear_maps k z D' a := fun O o =>
  (h O o).trans (pow_le_pow_right' (le_max_left _ _) e)
theorem root_norm_bound_monic {O : ValuationSubring Ω} {p : Polynomial Ω} {a : Ω} {M} (e : p.eval a = 0)
    (h : ∀ i, O.valuation (p.coeff i) ≤ M) : O.valuation (p.leadingCoeff * a) ≤ M := by
  rcases le_or_gt (O.valuation a) 1 with h1 | h1
  · rw [map_mul]; exact (mul_le_of_le_one_right' h1).trans (h _)
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_neg_eq] at e
  refine le_of_mul_le_mul_right (a := O.valuation a ^ p.natDegree) ?_ (pow_pos (one_pos.trans h1) _)
  rw [← map_pow, ← map_mul, mul_right_comm, Polynomial.leadingCoeff, ← e, neg_mul, Valuation.map_neg, Finset.sum_mul]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [mul_assoc, ← pow_succ, map_mul, map_pow, map_pow]
  exact mul_le_mul' (h i) (pow_le_pow_right' h1.le (Finset.mem_range.1 hi))
theorem norm_le_one_clears_denominator [CharZero k] [Fintype σ] (hT : 2 ≤ T) (hS : filtered_ring_structure_witt_verschiebung_filtration S T) {z : ι → Ω} (hz : Top S z) (e : σ → ι)
    (ha : ∀ i, polynomial_data_structure k (z ∘ e) (z i)) {g : MvPolynomial ι k} (hg : g.totalDegree ≤ T) {a : Ω}
    (h : a = aeval z g ∨ a = (aeval z g)⁻¹) : ∃ r : MvPolynomial σ k, r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧
      aeval (z ∘ e) r ≠ 0 ∧ lattice_reindexing_linear_maps k (z ∘ e) (T ^ (2 * Fintype.card ι)) (aeval (z ∘ e) r * a) := by
  obtain ⟨J, -, aeval_ring_hom_transcendence_composite_result, j_cusp_form_discriminant_decay⟩ := alg_indep_extend_to_maximal (k := k) (z ∘ e) (J := ∅) algebraicIndependent_empty_type
  obtain ⟨R, r1, r2, real_inequality_convexity⟩ := existence_of_irreducible_defining_polynomial (by omega) hS (fun o : Option J => o.elim g fun j => X (e j)) (by
    rintro (_ | j); exacts [hg, (totalDegree_X _).trans_le (by omega)]) hz (by simp only [Option.elim_some, aeval_X]; exact aeval_ring_hom_transcendence_composite_result)
    fun i => by simp only [Option.elim_some, aeval_X]; exact (ha i).trans j_cusp_form_discriminant_decay
  obtain ⟨p, p0, p1, p2⟩ : ∃ p : Polynomial Ω, p ≠ 0 ∧ p.eval (aeval z g) = 0 ∧ ∀ i, ∃ r : MvPolynomial σ k,
      r.totalDegree ≤ T ^ (2 * Fintype.card ι) ∧ aeval (z ∘ e) r = p.coeff i := by
    refine ⟨(optionEquivLeft k J R).map (aeval fun j : J => (z ∘ e) j : _ →ₐ[k] Ω).toRingHom,
      (Polynomial.map_ne_zero_iff aeval_ring_hom_transcendence_composite_result).2 ((map_ne_zero_iff _ (AlgEquiv.injective _)).2 r1.ne_zero), Eq.trans ?_ ((real_inequality_convexity R).2 dvd_rfl),
      fun i => ⟨rename (↑) ((optionEquivLeft k J R).coeff i), (totalDegree_rename_le _ _).trans
        ((totalDegree_coeff_optionEquivLeft_le _ _ _ _).trans (r2.trans (two_pow_q_le_C hT _))), by
          rw [aeval_rename, Polynomial.coeff_map]; rfl⟩⟩
    clear r1 r2 real_inequality_convexity
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q a b => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, a, b]
    | mul_X p o a =>
      simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, a]
      cases o <;> simp
  obtain ⟨p', q0, field_extension_valuation_closure, existence_of_t_and_pi⟩ : ∃ p' : Polynomial Ω, p' ≠ 0 ∧ p'.eval a = 0 ∧ ∀ i, ∃ j, p'.coeff i = p.coeff j := by
    by_cases h0 : a = aeval z g
    · exact ⟨p, p0, h0 ▸ p1, fun i => ⟨i, rfl⟩⟩
    · have h1 := h.resolve_left h0
      letI := invertibleOfNonzero (show aeval z g ≠ 0 from fun e => h0 (by rw [h1, e, inv_zero]))
      exact ⟨p.reverse, mt Polynomial.reverse_eq_zero.1 p0, h1 ▸ (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id Ω) _ p).2 p1,
        fun i => ⟨_, p.coeff_reverse i⟩⟩
  choose r d1 d2 using p2
  obtain ⟨j, hj⟩ := existence_of_t_and_pi p'.natDegree
  refine ⟨r j, d1 j, by rw [d2, ← hj]; exact Polynomial.leadingCoeff_ne_zero.2 q0, fun O o => ?_⟩
  rw [d2, ← hj]
  refine root_norm_bound_monic field_extension_valuation_closure fun i => ?_
  obtain ⟨l, hl⟩ := existence_of_t_and_pi i
  rw [hl, ← d2]
  exact aeval_bounded_by_degree_algebraic_independence_heights_3 _ (d1 l) O o
theorem level_raising_quartic_identity_algebraic_independence_heights_3 : zilber_pink_proof := fun ι κ _ _ => ⟨2 * (2 * (Fintype.card ι + 1)), fun T S Ω _ _ z e q hT hS hz ha hq _ => by
  classical
  choose r r1 r2 real_inequality_convexity using fun o : Option ι => norm_le_one_clears_denominator hT hS hz e ha (g := o.elim q X) (a := o.elim (aeval z q)⁻¹ z)
    (by cases o; exacts [hq, (totalDegree_X _).trans_le (by omega)]) (by cases o <;> simp)
  have d : ∀ s : Finset (Option ι), (∏ o ∈ s, r o).totalDegree + T ^ (2 * Fintype.card ι) ≤ T ^ (2 * (2 * (Fintype.card ι + 1))) :=
    fun s => (Nat.add_le_add_right ((totalDegree_finsetProd _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun o _ => r1 o)) _).trans (by
      have := s.card_le_univ
      rw [Fintype.card_option] at this
      rw [smul_eq_mul, ← Nat.succ_mul]
      exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))).trans (two_pow_q_le_C hT _))
  have h : ∀ o : Option ι, lattice_reindexing_linear_maps dual_algebraic_closure_Q (z ∘ e) _ (aeval (z ∘ e) (∏ o, r o) * o.elim (aeval z q)⁻¹ z) := fun o => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ o), map_mul, mul_assoc]
    exact ((aeval_bounded_by_degree_algebraic_independence_heights_3 _ le_rfl).mul (real_inequality_convexity o)).mono (d _)
  exact ⟨∏ o, r o, (Nat.le_add_right _ _).trans (d _), by rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun o _ => r2 o,
    fun i => h (some i), by rw [div_eq_mul_inv]; exact h none⟩⟩
theorem implication_chain_5_algebraic_independence_heights_3 : property_with_bound := fun N => ⟨Fintype.card (Fin N ⊕ Fin N), fun T S Ω _ _ ξ hT hS _ => by
  refine le_trans (encard_le_encard_of_injOn (f := Sum.elim ξ) (fun _ h => ?_) fun _ _ _ _ h => funext fun l => congrFun h (.inr l))
    (main_assembly (by omega) hS (fun a => X (.inl a)) (fun a => (totalDegree_X _).trans_le (by omega)) ξ)
  exact ⟨h.1, by simp only [aeval_X, Sum.elim_inl], Sum.forall.2 ⟨alg_indep_at_element ξ, h.2⟩⟩⟩
theorem bounded_nonvanishing_pair_for_split_system_algebraic_independence_heights_3_3 : bounded_nonvanishing_pair_for_split_system_algebraic_independence_heights_3_2 := fun N => by
  obtain ⟨c, hc⟩ := deriv_ideal_of_power_series_namespace_K (Fin N ⊕ Fin N) (Fin N)
  refine ⟨2 * Fintype.card (Fin N ⊕ Fin N) + c, fun T S hT hS => ?_⟩
  have key : ∀ e : Fin N → Fin N ⊕ Fin N, ∃ q : poly_q N, q ≠ 0 ∧ q.totalDegree ≤ T ^ (2 * Fintype.card (Fin N ⊕ Fin N) + c) ∧
      ∀ Q ∈ (Ideal.span S).minimalPrimes, rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0 := fun e => by
    have : ∀ Q ∈ (Ideal.span S).minimalPrimes, ∃ q : poly_q N, q ≠ 0 ∧ q.totalDegree ≤ T ^ c ∧
        (rename e q ∉ Q → ∀ P, rename e P ∈ Q → P = 0) := fun Q hQ => by
      obtain ⟨L, _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
      simp only [mem_kernel_iff_aeval_zero, aeval_rename]
      by_cases i : period_lift_condition (z ∘ e)
      · exact ⟨1, one_ne_zero, by simp, fun _ => algebraicIndependent_iff.1 i⟩
      · obtain ⟨q, a, b, d⟩ := hc T S L z (fun a => X (e a)) hT hS (top_iff_adjoin_eq_top.2 hQ)
          (fun a => (totalDegree_X _).trans_le (by omega)) (by simp only [aeval_X]; exact i)
        simp only [aeval_X] at d
        exact ⟨q, a, b, fun n => (n d).elim⟩
    choose! q field_extension_valuation_closure existence_of_t_and_pi ev_negation_identity using this
    have f := (Ideal.span S).finite_minimalPrimes_of_isNoetherianRing _
    refine ⟨∏ Q ∈ f.toFinset, q Q, Finset.prod_ne_zero_iff.2 fun Q hQ => field_extension_valuation_closure Q (f.mem_toFinset.1 hQ), (totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun Q hQ => existence_of_t_and_pi Q (f.mem_toFinset.1 hQ)).trans ?_), fun Q hQ n => ev_negation_identity Q hQ fun m => n ?_⟩
    · rw [pow_add]; exact Nat.mul_le_mul_right _ (minimal_primes_card_bound hT hS _ (by simp))
    · rw [map_prod]; exact Ideal.prod_mem _ (f.mem_toFinset.2 hQ) m
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := key .inl
  obtain ⟨q', h_q_exists_2, h_q_prime_prop, h_q_prime_2⟩ := key .inr
  refine ⟨q, q', field_extension_valuation_closure, h_q_exists_2, existence_of_t_and_pi, h_q_prime_prop, fun a b h ha hb => ?_⟩
  haveI : (witt_ideal dual_algebraic_closure_Q (Sum.elim a b)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, hQ, le⟩ := Ideal.exists_minimalPrimes_le (J := witt_ideal dual_algebraic_closure_Q (Sum.elim a b)) (Ideal.span_le.2 h)
  obtain ⟨L, _, _, _, z, rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
  refine ⟨L, _, _, ‹_›, z ∘ .inl, z ∘ .inr, algebraicIndependent_iff.2 fun P hP => ev_negation_identity _ hQ (fun m => ha ?_) P ?_,
    algebraicIndependent_iff.2 fun P hP => h_q_prime_2 _ hQ (fun m => hb ?_) P ?_, ?_⟩
  · have := mem_kernel_iff_aeval_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_kernel_iff_aeval_zero, aeval_rename]
  · have := mem_kernel_iff_aeval_zero.1 (le m)
    rwa [aeval_rename] at this
  · rwa [mem_kernel_iff_aeval_zero, aeval_rename]
  · rw [Sum.elim_comp_inl_inr]; exact ⟨(top_iff_adjoin_eq_top.2 hQ).1, le⟩
theorem parametric_integral_closure_bound_algebraic_independence_heights_3 : extension_rank_statement := fun N Ω Ω' _ _ _ _ _ ξ index_map_x η' i i' h => by
  obtain ⟨z, a, rfl, -⟩ := sum_map_id_inl (z := Sum.elim index_map_x η') .inl i' (Sum.forall.2 ⟨alg_indep_at_element index_map_x, h⟩) i
  exact ⟨z ∘ .inr, by rwa [Sum.elim_comp_inl_inr]⟩

end
end height_chain_conjectures.K
