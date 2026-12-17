import Proofs.algebraic_independence_height_3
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

omit [Fintype ι] in
theorem total_degree_aeval_bound_algebraic_independence_heights_3 {q : σ → MvPolynomial ι k} (hq : ∀ a, (q a).totalDegree ≤ T) (χ : MvPolynomial σ k) :
    (aeval q χ).totalDegree ≤ χ.totalDegree * T := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun a _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (hq a))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)
omit [Fintype ι] in
theorem valuation_subring_reduction_2 [IsAlgClosed Ω] {y' : σ → Ω'} {y : σ → Ω} (h : witt_ideal k y' ≤ witt_ideal k y) : ∃ (O : ValuationSubring Ω') (r : Ω' → Ω),
    Over k O ∧ reduction_valuation_roth.zeta_theta_valuation_subring.ring_hom_on_valuation_subring k O r ∧ ∀ a, y' a ∈ O ∧ r (y' a) = y a := by
  classical
  let φ := (aeval y' : MvPolynomial σ k →ₐ[k] Ω').toRingHom
  obtain ⟨ξ, hξ⟩ : ∃ ξ : φ.range →+* Ω, ∀ P, ξ (φ.rangeRestrict P) = aeval y P :=
    ⟨φ.rangeRestrict.liftOfSurjective φ.rangeRestrict_surjective ⟨(aeval y : _ →ₐ[k] Ω).toRingHom, fun P hP =>
      h (mem_kernel_iff_aeval_zero.2 (congrArg Subtype.val (RingHom.mem_ker.1 hP)))⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ _⟩
  obtain ⟨O, hle, ρ, h1, h2⟩ := reduction_valuation_roth.valuation_subring_extension_alg_closed φ.range ξ
  have e : ∀ (P : MvPolynomial σ k) {a} (_ : aeval y' P = a), ∃ ha : a ∈ O, ρ ⟨a, ha⟩ = aeval y P := by
    rintro P _ rfl
    exact ⟨hle ⟨P, rfl⟩, (h1 (φ.rangeRestrict P)).trans (hξ P)⟩
  exact ⟨O, fun a => if h : a ∈ O then ρ ⟨a, h⟩ else 0, fun c => (e _ (aeval_C _ c)).1, reduction_valuation_roth.zeta_theta_valuation_subring.ring_hom_on_subring_is_valid _ ρ
    (fun c => (e _ (aeval_C _ c)).2.trans (aeval_C _ c)) h2 fun a ha => dif_pos ha, fun a => ⟨(e _ (aeval_X _ a)).1,
      (dif_pos (e _ (aeval_X _ a)).1).trans ((e _ (aeval_X _ a)).2.trans (aeval_X _ a))⟩⟩
theorem step_indicator_diff_orthogonal_pair_lattice_steps [CharZero k] [IsAlgClosed Ω] (hT : 2 ≤ T) (hS : filtered_ring_structure_witt_verschiebung_filtration S T) {z' : ι → Ω'} (hz : Top S z') {z : ι → Ω}
    (hn : ¬ witt_ideal k z' ≤ witt_ideal k z) : ∃ r ∈ witt_ideal k z', r ∉ witt_ideal k z ∧ r.totalDegree ≤ T ^ (2 * Fintype.card ι) := by
  obtain ⟨I, -, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := alg_indep_extend_to_maximal (k := k) z' (J := ∅) algebraicIndependent_empty_type
  obtain ⟨c, hc⟩ := transdegree_power_decomposition (k := k) ((fun i : I => z' i) ∘ (Fintype.equivFin I).symm) z' fun i => by
    rw [polynomial_data_structure, (Equiv.surjective _).range_comp]; exact choice_alpha_exponential_bound i
  obtain ⟨lin, l1, sum_type_cardinality_bound, H1_pi_plus_terms_le_exp_T⟩ : ∃ lin : (ι → k) → MvPolynomial ι k, (∀ c, (lin c).totalDegree ≤ 1) ∧
      (∀ c (x : ι → Ω), aeval x (lin c) = ∑ i, c i • x i) ∧ ∀ c, ∑ i, c i • z' i = aeval z' (lin c) :=
    ⟨fun c => ∑ i, c i • X i, fun c => totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le _ _).trans (totalDegree_X i).le,
      fun c x => by simp, fun c => by simp⟩
  simp only [H1_pi_plus_terms_le_exp_T] at hc
  have int : ∀ i, IsIntegral (Algebra.adjoin k (range fun a => aeval z' (lin (c a)))) (z' i) := fun i => integrality_transfer_by_norm hc
    (isIntegral_algebraMap (x := (⟨z' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (range z'))))
  have valuation_prime_not_dvd : AlgebraicIndependent k fun a => aeval z' (lin (c a)) := alg_indep_iff_rank_eq_card.2 ((Nat.cast_le.2 (Fintype.card_fin _).le).trans
    ((alg_indep_iff_rank_eq_card.1 choice_I2_lower_bound).trans (alg_indep_rank_monotone (t := fun a => aeval z' (lin (c a))) fun i => (int i.1).isAlgebraic)))
  obtain ⟨d, hd⟩ := reduction_valuation_roth.D.separation_valuation_existence (k := k) _ ((finite_of_encard_le_coe (reduction_valuation_roth.D.preimage_under_shift_ncard_bound z' (fun a => lin (c a)) (normal_form valuation_prime_not_dvd)
    int Ω fun a => aeval z (lin (c a)))).insert z)
  obtain ⟨Y, residual_vector, parameter_y_at_least_one, y2⟩ : ∃ Y : Option (Fin (Fintype.card I)) → MvPolynomial ι k, (∀ o, (Y o).totalDegree ≤ 1) ∧ Y none = lin d ∧
    ∀ a, lin (c a) = Y (some a) := ⟨fun o => lin (o.elim d c), fun _ => l1 _, rfl, fun _ => rfl⟩
  simp only [y2] at hc valuation_prime_not_dvd hd
  obtain ⟨R, -, r2, real_inequality_convexity⟩ := existence_of_irreducible_defining_polynomial (by omega) hS Y (fun o => (residual_vector o).trans (by omega)) hz valuation_prime_not_dvd fun i => by
    simp only [← y2]; exact (int i).isAlgebraic
  refine ⟨aeval Y R, mem_kernel_iff_aeval_zero.2 ((comp_aeval_apply Y (aeval z') R).trans ((real_inequality_convexity R).2 dvd_rfl)), fun h => hn ?_,
    (total_degree_aeval_bound_algebraic_independence_heights_3 residual_vector R).trans ((mul_one _).trans_le (r2.trans (two_pow_q_le_C hT _)))⟩
  obtain ⟨O, r, o, hr, e⟩ := valuation_subring_reduction_2 (k := k) (y' := fun o => aeval z' (Y o)) (y := fun o => aeval z (Y o)) fun P hP =>
    Ideal.mem_of_dvd _ ((real_inequality_convexity P).1 (mem_kernel_iff_aeval_zero.1 hP)) (mem_kernel_iff_aeval_zero.2 ((comp_aeval_apply Y (aeval z) R).symm.trans (mem_kernel_iff_aeval_zero.1 h)))
  have ev := hr.aeval o (membership_from_norm_bound (hc O o) fun a => (e (some a)).1)
  have le : witt_ideal k z' ≤ witt_ideal k (r ∘ z') := fun P hP =>
    mem_kernel_iff_aeval_zero.2 (by rw [ev, mem_kernel_iff_aeval_zero.1 hP, ← map_zero (aeval (R := k) z'), ← ev, map_zero])
  have e0 := (ev (Y none)).trans (e none).2
  rw [parameter_y_at_least_one, sum_type_cardinality_bound, sum_type_cardinality_bound] at e0
  rwa [hd (Or.inr ⟨le, fun a => (ev (Y (some a))).trans (e (some a)).2⟩) (Or.inl rfl) e0] at le
theorem special_submonoid_holds : ideal_dimension_formula := fun ι _ => ⟨2 * Fintype.card ι + 2 * Fintype.card ι, fun T S Ω _ _ z hT hS hz => by
  obtain ⟨s, r, s1, s2, main_theorem_chain_2_main_implication_chains, main_theorem_chain_3_main_implication_chains⟩ := separation_two_valuations (top_iff_adjoin_eq_top.1 hz) (fun r => r.totalDegree ≤ T ^ (2 * Fintype.card ι)) fun Q hQ hn => by
    obtain ⟨L, _, _, _, z', rfl⟩ := reduction_valuation_roth.D.evaluation_2 hQ.1.1
    rw [← reduction_valuation_roth.zeta_theta_valuation_subring.transcendence_degree_comap_rename (IsScalarTower.toAlgHom dual_algebraic_closure_Q Ω (AlgebraicClosure Ω)) z] at hn ⊢
    exact step_indicator_diff_orthogonal_pair_lattice_steps hT hS (top_iff_adjoin_eq_top.2 hQ) hn
  refine ⟨_, (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ _ s2).trans ?_), mt mem_kernel_iff_aeval_zero.2 main_theorem_chain_2_main_implication_chains,
    fun a ha h => main_theorem_chain_3_main_implication_chains _ (RingHom.ker_isPrime _) (Ideal.span_le.2 ha) (mt mem_kernel_iff_aeval_zero.1 h)⟩
  rw [pow_add]
  exact Nat.mul_le_mul_right _ (minimal_primes_card_bound hT hS s s1)⟩

end
end height_chain_conjectures.K
