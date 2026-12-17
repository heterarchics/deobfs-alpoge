import Proofs.bounded_equiv_instance
import Proofs.bounded_eval_height_span

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.arithmetical_definability
open Set tower_exp_and_integral_bounds MvPolynomial
attribute [local irreducible] nat_poly_bound_growth_bound_predicates
variable {K : Type} [Field K] [CharZero K] {R : ℕ} {T : section_retraction_structure K} {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] {w : T.W} (a : α)
variable (ρ : ∀ w, respects_quadratic_scaling (T.r w)) (c : ∀ w w', Core (T.r w) (T.r w'))
include ρ c
theorem lift (o : 2 ≤ R) (p : to_lex_ordering K α ≤ R) (q : to_lex_ordering K β ≤ R) (b : β) (j) {z : K}
    (h : Eqv T ((ack 4)^[7 * to_lex_ordering K β + 14] R) w (a, derivation_basis_structure.e (K := K) b j) w (a, z)) : ∃ b' : β, Eqv T R w (a, b) w (a, b') ∧
      derivation_basis_structure.e b' j = z ∧ ∀ i, derivation_basis_structure.e (K := K) b i ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 R a) → derivation_basis_structure.e (K := K) b' i ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 R a) := by
  have l : to_lex_ordering K (α × K) ≤ 2 * R := Fintype.card_sum.trans_le ((add_le_add p (show to_lex_ordering K K ≤ R from
    Fintype.card_unit.trans_le (by omega))).trans (two_mul R).ge)
  rw [show 7 * to_lex_ordering K β + 14 = 9 + (7 * to_lex_ordering K β + 5) by omega, Function.iterate_add_apply] at h
  have := lift_verification_with_data ρ o (a_le_t_minus_invR_times_J_with_Q le_rfl _) (a_le_t_minus_invR_times_J_with_Q (y := ack 4 R) (l.trans (le_trans (by omega) (a_le_t_minus_invR_times_J le_rfl))) (7 * to_lex_ordering K β + 4)) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := step_family (ρ w) (ρ w) (c w w) (((root_set_finite_in_char_zero R).image _).union (finite_range _)) (derivation_basis_structure.e b) Finset.univ _ this
  obtain ⟨b', rfl⟩ := (derivation_basis_structure.e (K := K) (α := β)).surjective b'
  refine ⟨b', equiv_from_data ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (mulSet_mono ?_)), sub_eq_zero.1
    ((t.z (ρ w) (ρ w) c_i_nonzero _ (up (sub_2 (k := 0) (lift_to_extended_index (.inr ⟨j, by simp, rfl⟩)) (lift_to_extended_index (.inl (.inr ⟨.inr (), rfl⟩)))) (a_le_t_minus_invR_times_J_with_Q o _))).1 (sub_self _)),
    fun i ⟨_, ⟨P, u, e⟩, v, s⟩ => ⟨_, ⟨P, u, e⟩, v, ?_⟩⟩
  · rintro _ (m | ⟨i | i, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩]
  have g : Eqv T R w (a, derivation_basis_structure.e (K := K) b i) w (a, derivation_basis_structure.e (K := K) b' i) := equiv_from_data l (t.mono (mulSet_mono (by
    rintro _ (m | ⟨i | _, rfl⟩)
    exacts [.inl (.inl m), .inl (.inr ⟨.inl i, rfl⟩), .inr ⟨i, by simp, rfl⟩])))
  have z := constant_polynomial_valuation (σ := derivation_basis_structure.ι K (α × K)) (zero_bounded_tower_exp_and_integral_bounds (K := K) (show 1 ≤ R by omega))
  have := (g P _ u z).and (g _ P z u)
  simp only [fast_growing_bounds_algebraic.ev, eval_C, ← (ρ w).zero] at this
  rw [← e, mv_polynomial_eval_equals_subst_at_pair] at s ⊢
  exact this.1 s
theorem one_instance_implies_K_property (o : ∀ w, One (T.r w)) : fast_growing_bounds_algebraic.K.loc_global_hypotheses T := fun α β _ _ R l p q S d w a b h => by
  classical
  replace l : 65536 ≤ R := l
  have on := fun R' (u : R ≤ R') => one_2 (x := (ack 4)^[7 * to_lex_ordering K β + 14] R') a (o w) (a_le_t_minus_invR_times_J_with_Q (by omega) _)
    (a_le_t_minus_invR_times_J_with_Q (x := to_lex_ordering K α + 1) (y := ack 4 R') (le_trans (by omega) (a_le_t_minus_invR_times_J u)) (7 * to_lex_ordering K β + 13))
  have e' : ∀ k R', ack 4 (ack 4 ((ack 4)^[k] R')) = (ack 4)^[k + 2] R' := fun k R' =>
    (Function.iterate_add_apply _ 2 k R').symm.trans (by rw [add_comm])
  have e : ∀ R', ack 4 (ack 4 ((ack 4)^[7 * to_lex_ordering K β + 14] R')) = (ack 4)^[7 * to_lex_ordering K β + 16] R' := e' _
  have rr := Nat.le_mul_self R
  have n : ∀ k, k ≤ 99 * (R * R) → (ack 4)^[k] R ≤ A 2 R := fun k u =>
    have := (a_le_t_minus_invR_times_J_general (le_refl R) le_rfl).trans (iterate_ack_four_le_ack_six (R := R) (c := 2) (by omega) (by omega))
    have := lt_ack_right 6 R
    ((ack_mono_right 4).iterate k this.le).trans (iterate_ack_four_le_ack_six (by omega) (by omega))
  simp only [e] at on
  refine ⟨?_, fun f => ?_⟩
  · suffices ∀ s : Finset (derivation_basis_structure.ι K β), ∃ b', S w (a, b') ∧ ∀ j ∈ s, derivation_basis_structure.e (K := K) b' j ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 ((ack 4)^[(7 * to_lex_ordering K β + 16) * s.card] R) a)
      from (this .univ).imp fun b' t => ⟨t.1, bounded_polynomial_root_bound a fun j => bounded_eval_set_monotone (n _ ((Nat.mul_le_mul (show _ ≤ 99 * R by omega) q).trans
        (mul_assoc _ _ _).le)) (t.2 j (by simp))⟩
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨b, h, by simp⟩
    | insert j s m t =>
      obtain ⟨b, h, t⟩ := t
      obtain ⟨z, u, v⟩ := (on _ (a_le_t_minus_invR_times_J_with_Q le_rfl ((7 * to_lex_ordering K β + 16) * s.card)) (derivation_basis_structure.e b j)).2
      obtain ⟨b', v1, rfl, v3⟩ := lift a ρ c (a_le_t_minus_invR_times_J_with_Q (by omega) _) (a_le_t_minus_invR_times_J_with_Q p _) (a_le_t_minus_invR_times_J_with_Q q _) b j v
      rw [Finset.card_insert_of_notMem m, mul_add_one, add_comm (_ * _), Function.iterate_add_apply]
      exact ⟨b', d _ _ _ _ (eqv_monotone v1 (a_le_t_minus_invR_times_J_with_Q le_rfl _)) h, Finset.forall_mem_insert _ _ _ |>.2
        ⟨u, fun i r => bounded_eval_set_monotone (a_le_t_minus_invR_times_J_with_Q le_rfl _) (v3 i (t i r))⟩⟩
  have t : ∀ b ∈ {b' | S w (a, b')}, ∀ j, derivation_basis_structure.e (K := K) b j ∈ exists_root_at_places (valuation_structure_valuation_growth_bounds_2 ((ack 4)^[7 * to_lex_ordering K β + 16] R) a) := fun b h j =>
    (on R le_rfl _).1.resolve_right (not_not.2 ((f.image fun b => derivation_basis_structure.e (K := K) b j).mono fun z v =>
      (lift a ρ c (by omega) p q b j v).imp fun b' v => ⟨d _ _ _ _ v.1 h, v.2.1⟩))
  obtain ⟨u, v⟩ := bounded_eval_set_finite_and_card (K := K) a (a_le_t_minus_invR_times_J_with_Q p (7 * to_lex_ordering K β + 16))
  have g := a_le_t_minus_invR_times_J_with_Q l (7 * to_lex_ordering K β + 16)
  exact ⟨bounded_polynomial_root_bound a fun j => bounded_eval_set_monotone (n _ (by omega)) (t b h j), (finsupp_of_tuple (zero_set_finite_degree_bound u).1 _ t (derivation_basis_structure.e (K := K) (α := β)).injective.injOn).2.trans
    ((two_pow_q_leq_C (v.trans (Nat.le_add_right _ 2)) ((a_le_t_minus_invR_times_J_with_Q q _).trans ((R_le_iterated_F 5 _).trans (Nat.le_add_right _ 2)))).trans ((iterate_finrank_span_bound_by_ackermann 6 _).trans
      ((ack_mono_right 4 (le_trans (by omega) (a_le_t_minus_invR_times_J (le_refl ((ack 4)^[7 * to_lex_ordering K β + 16] R))))).trans
        ((e' _ R).trans_le (n _ (by omega))))))⟩
omit ρ c in
theorem main_K_tensor_ranking_instance : fast_growing_bounds_algebraic.K.tensor_ranking_instance_1 := one_instance_implies_K_property (T := base_scale_factor) (fun _ => relation_functional) (fun _ _ => eq_relation_core_property) fun _ => one_instance_complex
end fast_growing_bounds_algebraic.arithmetical_definability
