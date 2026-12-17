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
theorem iterated_root_set_structure_property (h : 2 ≤ R) : filtration_structure_valuation_eval_degree_root_set fun c => {z : K | vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4 * c] R) z} := by
  have i : ∀ c, ∀ z : ℤ, |z| ≤ 1 → vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[c] R) (z : K) := fun c z a =>
    have := h.trans (R_le_iterated_F c R); alpha_k_is_integer (a.trans (by omega)) (by omega)
  refine ⟨⟨by simpa using i 0 0 (by simp), by simpa using i 0 1 (by simp)⟩, fun c a p => ?_⟩
  simp only [mul_add, add_comm (4 * c), mul_one, Function.iterate_add_apply, mem_setOf_eq]
  exact ⟨denominator_monotone p (R_le_iterated_F 4 _), by simpa only [Int.cast_neg, Int.cast_one, neg_one_mul] using set_closed_under_mul_representation_galois_scaled_hom (i _ (-1) (by simp)) p (h.trans (R_le_iterated_F _ R)),
    fun b q => ⟨bounded_add_tower_exp_and_integral_bounds p q (h.trans (R_le_iterated_F _ R)), set_closed_under_mul_representation_galois_scaled_hom p q (h.trans (R_le_iterated_F _ R))⟩⟩
variable {T : section_retraction_structure K} {α β : Type} [derivation_basis_structure K α] [derivation_basis_structure K β] {w w' : T.W} {a a' : α}
theorem eqv_monotone {R' : ℕ} (h : Eqv T R' w a w' a') (l : R ≤ R') : Eqv T R w a w' a' := fun P Q p q => h P Q (mv_poly_height_bound_mono p l) (mv_poly_height_bound_mono q l)
theorem equiv_from_data (c : to_lex_ordering K α ≤ 2 * R) (h : base_change_data (T.r w) (T.r w') (definable_x ((ack 4)^[5] R) (projected_sym_set {z | vanishing_ideal_cone_geometry R z} (derivation_basis_structure.e a) (derivation_basis_structure.e a')))) :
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
theorem lift_verification_with_data (o : 2 ≤ R) (l : R ≤ k) (c : to_lex_ordering K α ≤ k) (h : Eqv T ((ack 4)^[9] k) w a w' a') :
    base_change_data (T.r w) (T.r w') (definable_x k (projected_sym_set {z | vanishing_ideal_cone_geometry R z} (derivation_basis_structure.e a) (derivation_basis_structure.e a'))) := by
  have b := a_le_t_minus_invR_times_J (le_refl k)
  have e := a_le_t_minus_invR_times_J_t_eq_one (a_le_t_minus_invR_times_J_general (x := 2 * k + 2 + 1) (z := to_lex_ordering K α + 2) b (by omega))
  have t : ∀ P : MvPolynomial (derivation_basis_structure.ι K α) K, P.totalDegree ≤ 2 ^ (2 * k + 2) ∧ (∀ m, vanishing_ideal_cone_geometry (nat_poly_bound_growth_bound_predicates^[4 * 2 ^ ((2 * k + 2 + 1) * (to_lex_ordering K α + 2))] R)
      (P.coeff m)) → analytic_path_structure ((ack 4)^[9] k) P := fun P p => ⟨p.1.trans (a_le_t_minus_invR_times_J_with_Q (a_le_t_minus_invR_times_J_t_eq_one (y := ack 4 k) (by omega)) 7), fun m => denominator_monotone (p.2 m)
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
  have := lift_verification_with_data ρ o (a_le_t_minus_invR_times_J_with_Q le_rfl _) (a_le_t_minus_invR_times_J_with_Q p _) h
  rw [Function.iterate_add_apply] at this
  obtain ⟨b', t⟩ := step_family (ρ w) (ρ w') (c w w') (((root_set_finite_in_char_zero R).image _).union (finite_range _)) (derivation_basis_structure.e b) Finset.univ _ this
  refine ⟨derivation_basis_structure.e.symm b', equiv_from_data ((Fintype.card_sum.trans_le (add_le_add p q)).trans (two_mul R).ge) (t.mono (mulSet_mono ?_))⟩
  rintro _ (m | ⟨i | i, rfl⟩)
  exacts [.inl (.inl m), .inl (.inr ⟨i, rfl⟩), .inr ⟨i, by simp, Prod.ext rfl (congrFun (derivation_basis_structure.e.apply_symm_apply b').symm i)⟩]
theorem k_holds_valuation_eval_degree_root_set : fast_growing_bounds_algebraic.K.bounded_equivalence_extension T := fun _ _ _ _ R o p q _ _ _ _ h =>
  have : 65536 ≤ R := o
  equivalence_extension ρ c (by omega) p q (eqv_monotone h (iterate_ack_four_le_ack_six (by omega) (by omega)))
end fast_growing_bounds_algebraic.arithmetical_definability
