import Proofs.ackermann_growth_bounds_5

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.arithmetical_definability
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev A_succ2_E1 (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev grid_pair (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (A_succ2_E1 b f, grid_pair b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (definable_x k S)) (l : j ≤ k := by omega) : Z (definable_x j S) := fun u a => z u (arithmetical_definability.up a l)
theorem Z.p_adic_norm_formula {k : ℕ} (z : Z (definable_x k S)) {f} (p : f ∈ is_mvpolynomial_family d (definable_x k S)) (o : f ≠ 0) : ∃ g ∈ is_mvpolynomial_family d (definable_x (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, is_mvpolynomial_family.monotone_sub (is_mvpolynomial_family.up p) (arithmetical_definability.action_preserves_membership (p.2 f.natDegree)), z.Z_make_monic p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.action_preserves_membership (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem monic_nonzero_implies_positive_degree {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem is_mvpolynomial_family.degree_2 {f : (K × K')[X]} (p : f ∈ is_mvpolynomial_family d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem factorization_exponent_stability_result (b : K) (e : ℕ) : ∀ k, ∀ h ∈ is_mvpolynomial_family d (definable_x k S), h ≠ 0 → h.degree < e → A_succ2_E1 b h = 0 → Z (definable_x (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' is_mvpolynomial_family d (definable_x 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ is_mvpolynomial_family d (definable_x (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ A_succ2_E1 b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.p_adic_norm_formula p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ is_mvpolynomial_family d (definable_x j S), f.degree < g.degree → A_succ2_E1 b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, is_mvpolynomial_family.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : grid_pair b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (monic_nonzero_implies_positive_degree m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have exists_derivative_operator : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ is_mvpolynomial_family d (definable_x j S), u.degree < n →
        u.degree < g.degree → grid_pair b' u = 0 → A_succ2_E1 b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j ring_int_embedding delta_x_expansion_sum u p' l1 choice_q_H_pi_bound s
        rw [mul_add_one] at delta_x_expansion_sum
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.p_adic_norm_formula p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, q_bracket_bound, x, x1, f, m_divisible_by_three⟩ := is_mvpolynomial_family.bounded_div_instance m' _ _ g p' (is_mvpolynomial_family.up p) (is_mvpolynomial_family.degree_2 p)
        have x0 := t _ (by omega) (by omega) x x1 ((m_divisible_by_three.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((m_divisible_by_three.trans_le l').trans choice_q_H_pi_bound) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q q_bracket_bound ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, m_divisible_by_three⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (monic_nonzero_implies_positive_degree m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((m_divisible_by_three.trans_le l').trans choice_q_H_pi_bound).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, m_divisible_by_three⟩ := is_mvpolynomial_family.bounded_div_instance m _ _ f p (is_mvpolynomial_family.up p') (is_mvpolynomial_family.degree_2 p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c exists_derivative_operator
    exact ⟨fun s => by rw [c _ (by omega) x x1 m_divisible_by_three s, map_zero], exists_derivative_operator d _ (by omega) (by omega) x x1
      (m_divisible_by_three.trans_le (degree_le_of_natDegree_le p.1)) m_divisible_by_three⟩
theorem lift_at_bounded_level (f : S.Finite) (z : Z (definable_x (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' is_mvpolynomial_family d (definable_x 0 S)) := by
  by_cases c : ∃ h ∈ is_mvpolynomial_family d (definable_x 0 S), h ≠ 0 ∧ A_succ2_E1 b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact factorization_exponent_stability_result b _ 0 h p o (is_mvpolynomial_family.degree_2 p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((is_mvpolynomial_family.fin (d := d) (mulSet_finite (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.p_adic_norm_formula p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem relation_functional : respects_quadratic_scaling fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem eq_relation_core_property : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((two_pow_le_ack_three _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((ack_succ_iterate_lemma 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (a_le_t_minus_invR_times_J (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (lift_at_bounded_level (d := d) (mulSet_finite (k := 2) f) (fun u a => h u (up (limit_height_le_a subset_rfl a) l) 0 c_i_nonzero) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, is_mvpolynomial_family.mono (is_mvpolynomial_family.sub_2 a a') (fun _ => lift_to_extended_index) le_rfl, rfl⟩
end fast_growing_bounds_algebraic.arithmetical_definability
