import Proofs.bounded_complex_properties
import Proofs.bounded_predicate_tower
import Proofs.ackermann_growth_bounds_5

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.arithmetical_definability
open Set tower_exp_and_integral_bounds
variable {K : Type} [Field K] {R k : ℕ}
theorem root_set_finite_in_char_zero [CharZero K] (R : ℕ) : {z : K | vanishing_ideal_cone_geometry R z}.Finite := by
  classical
  refine (Polynomial.bUnion_roots_finite (algebraMap ℤ K) R (finite_Icc (-R : ℤ) R)).subset fun z ⟨P, o, d, c, e⟩ => ?_
  exact mem_biUnion (show P ∈ {f : Polynomial ℤ | _ ∧ ∀ i, _} from ⟨d, fun i => abs_le.1 (c i)⟩) (Multiset.mem_toFinset.2
    (Polynomial.mem_aroots.2 ⟨o, e⟩))
theorem iterated_root_set_structure_property (h : 2 ≤ R) : filtration_structure_valuation_eval_degree_root_set fun c => {z : K | vanishing_ideal_cone_geometry (power_2^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → vanishing_ideal_cone_geometry (power_2^[c] R) (z : K) := fun c z a =>
    have := h.trans (A_iterate_increasing c R); int_abs_le_implies_bounded (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨complex_ball_monotone p (A_iterate_increasing 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using bounded_mul_tower_exp_and_integral_bounds (i _ (-1) (by simp)) p (h.trans (A_iterate_increasing _ R)),
    fun b q => ⟨bounded_add_tower_exp_and_integral_bounds p q (h.trans (A_iterate_increasing _ R)), bounded_mul_tower_exp_and_integral_bounds p q (h.trans (A_iterate_increasing _ R))⟩⟩
variable {T : relation_data_fast_growing_bounds_algebraic K} {α β : Type} [FiniteDimAlgebraicClosure K α] [FiniteDimAlgebraicClosure K β] {w w' : T.W} {a a' : α}
theorem equivalence_monotone_in_parameter {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (valuation_monotone_tower_exp_and_integral_bounds p l) (valuation_monotone_tower_exp_and_integral_bounds q l)
theorem equivalence_from_ackermann_bound (c : to_lex_ordering K α ≤ 2 * R) (h : valid_encoding_structure_conditional_midpoint_protocol (T.r w) (T.r w') (epsilon_closure ((ack 4)^[5] R) (pair_weight_bounded_finset {z | vanishing_ideal_cone_geometry R z} (FiniteDimAlgebraicClosure.e a) (FiniteDimAlgebraicClosure.e a')))) :
    Eqv T R w a w' a' := fun P Q p q => by
  have l : R + to_lex_ordering K α + 1 + (R + 1) ^ to_lex_ordering K α ≤ ack 4 (ack 4 (ack 4 (ack 4 (ack 4 R)))) := by
    have b := a_le_t_minus_invR_times_J (le_refl R)
    have := (Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self R)) (to_lex_ordering K α)).trans ((pow_mul 2 _ _).ge.trans
      (a_le_t_minus_invR_times_J_t_eq_one (a_le_t_minus_invR_times_J_general (y := ack 4 R) (by omega) (by omega))))
    have := a_le_t_minus_invR_times_J (a_le_t_minus_invR_times_J (a_le_t_minus_invR_times_J b))
    have := a_le_t_minus_invR_times_J (le_refl (ack 4 (ack 4 (ack 4 (ack 4 R)))))
    simp only [Nat.succ_eq_add_one] at *
    omega
  exact h _ (up (eval_pair_in _ _ p.1 p.2) l) _ (up (eval_pair_in _ _ q.1 q.2) l)
variable (ρ : ∀ w, respects_quadratic_scaling (T.r w))
include ρ
theorem equivalence_implies_root_set_bound (o : 2 ≤ R) (l : R ≤ k) (c : to_lex_ordering K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    valid_encoding_structure_conditional_midpoint_protocol (T.r w) (T.r w') (epsilon_closure k (pair_weight_bounded_finset {z | vanishing_ideal_cone_geometry R z} (FiniteDimAlgebraicClosure.e a) (FiniteDimAlgebraicClosure.e a'))) := by
  have b := a_le_t_minus_invR_times_J (le_refl k)
  have e := a_le_t_minus_invR_times_J_t_eq_one (a_le_t_minus_invR_times_J_general (x := 2 * k + 2 + 1) (z := to_lex_ordering K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (FiniteDimAlgebraicClosure.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, vanishing_ideal_cone_geometry (power_2^[4 * 2 ^ ((2 * k + 2 + 1) * (to_lex_ordering K α + 2))] R)
      (P.coeff m)) → monomial_product_eval_multilinear_expansion_and_weighted_bounds ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (a_le_t_minus_invR_times_J_with_Q (a_le_t_minus_invR_times_J_t_eq_one (y := ack 4 k) (by omega)) 7), fun m => complex_ball_monotone (p.2 m)
        ((iterate_finrank_span_bound_by_ackermann _ R).trans (ack_mono_right 4 (le_trans (by
          have : _ ≤ ack 4 (ack 4 (ack 4 (ack 4 k))) := a_le_t_minus_invR_times_J_with_Q l 4
          omega) (a_le_t_minus_invR_times_J (a_le_t_minus_invR_times_J (a_le_t_minus_invR_times_J (a_le_t_minus_invR_times_J (le_refl (ack 4 (ack 4 (ack 4 (ack 4 k))))))))))))⟩
  refine core_relation_from_graded_eval _ _ (ρ w) (ρ w') (iterated_root_set_structure_property o) ?_
  rintro _ ⟨P, p, rfl⟩ _ ⟨Q, q, rfl⟩
  exact h P Q (t P p) (t Q q)
variable [CharZero K] (c : ∀ w w', Core (T.r w) (T.r w'))
include c
theorem equivalence_extension (o : 2 ≤ R) (p : to_lex_ordering K α ≤ R) (q : to_lex_ordering K β ≤ R) (h : Eqv T ((ack 4)^[7 * to_lex_ordering K β + 14] R) w a w' a') (b : β) :
    ∃ b', Eqv T R w (a, b) w' (a', b') := by
  rw [show 7 * to_lex_ordering K β + 14 = 9 + (7 * to_lex_ordering K β + 5) by omega, Function.iterate_add_apply] at h
  have := equivalence_implies_root_set_bound ρ o (a_le_t_minus_invR_times_J_with_Q le_rfl _) (a_le_t_minus_invR_times_J_with_Q p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := step_family (ρ w) (ρ w') (c w w') (((root_set_finite_in_char_zero R).image _).union (finite_range _)) (FiniteDimAlgebraicClosure.e b) Finset.univ _ this
  refine ⟨FiniteDimAlgebraicClosure.e.symm b', equivalence_from_ackermann_bound ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (mulSet_mono ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (FiniteDimAlgebraicClosure.e.apply_symm_apply b').symm i)⟩]
theorem main_result_effective_bounds_proofs : fast_growing_bounds_algebraic.K.effective_transfer_property T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  equivalence_extension ρ c (by omega) p q (equivalence_monotone_in_parameter h (iterate_ack_four_le_ack_six (by omega) (by omega)))
end fast_growing_bounds_algebraic.arithmetical_definability
