import Proofs.ackermann_growth_bounds_5

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.arithmetical_definability
open Polynomial Set
variable {K K' : Type} [Field K] [Field K'] {S : Set (K × K')} {d : ℕ}
abbrev eval_fst_ring_hom (b : K) : (K × K')[X] →+* K := eval₂RingHom (.fst K K') b
abbrev euclidean_plane (b : K') : (K × K')[X] →+* K' := eval₂RingHom (.snd K K') b
theorem ev (f : (K × K')[X]) (b : K) (b' : K') : f.eval (b, b') = (eval_fst_ring_hom b f, euclidean_plane b' f) :=
  Prod.ext (eval₂_hom (p := f) (.fst K K') (b, b')).symm (eval₂_hom (p := f) (.snd K K') (b, b')).symm
theorem Z.up {j k : ℕ} (z : Z (epsilon_closure k S)) (l : j ≤ k := by omega) : Z (epsilon_closure j S) := fun u a => z u (arithmetical_definability.up a l)
theorem Z.norm_from_origin {k : ℕ} (z : Z (epsilon_closure k S)) {f} (p : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S)) (o : f ≠ 0) : ∃ g ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + 2) S), g.Monic ∧ g.degree ≤ f.degree ∧
    ∀ {L : Type} [Field L] (φ : (K × K')[X] →+* L), φ g = 0 ↔ φ f = 0 :=
  ⟨_, poly_bounded_coeff_valuation_eval_degree_root_set.const_mul_mem_succ (poly_bounded_coeff_valuation_eval_degree_root_set.up p) (arithmetical_definability.inv_2 (p.2 f.natDegree)), z.pad_with_N p o, C_mul' _ f ▸ degree_smul_le _ f, fun φ => by
    rw [map_mul]
    exact (((IsUnit.of_mul_eq_one _ (z.inv_2 (p.2 _) (leadingCoeff_ne_zero.2 o))).map C).map φ).mul_right_eq_zero⟩
theorem volume_positive {L : Type} [Field L] {φ : (K × K')[X] →+* L} {g} (m : g.Monic) (e : φ g = 0) : 0 < g.degree :=
  m.degree_pos.2 fun o => by simp [o] at e
theorem poly_bounded_coeff_valuation_eval_degree_root_set.max_fiber_cardinality {f : (K × K')[X]} (p : f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d S) : f.degree < (d + 1 : ℕ) :=
  (degree_le_of_natDegree_le p.1).trans_lt (by exact_mod_cast d.lt_succ_self)
variable [IsAlgClosed K']
theorem complex_e_root (b : K) (e : ℕ) : ∀ k, ∀ h ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure k S), h ≠ 0 → h.degree < e → eval_fst_ring_hom b h = 0 → Z (epsilon_closure (k + (4 * d + 6) * (d + 1) * e) S) →
    ∃ b' : K', Z (eval (b, b') '' poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure 0 S)) := by
  induction e with
  | zero => exact fun k h _ o l => absurd l (zero_le_degree_iff.2 o).not_gt
  | succ e t =>
    intro k h p o l r z
    rw [mul_add_one, add_comm (_ * e), ← add_assoc] at z
    by_cases c : ∃ h' ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure (k + (4 * d + 6) * (d + 1)) S), h' ≠ 0 ∧ h'.degree < h.degree ∧ eval_fst_ring_hom b h' = 0
    · obtain ⟨h', p, o, l', r⟩ := c
      exact t _ h' p o (l'.trans_le (Order.le_of_lt_succ (by exact_mod_cast l))) r z
    obtain ⟨g, p, m, l, a⟩ := z.up.norm_from_origin p o
    replace r := (a _).2 r
    replace c : ∀ j, j ≤ k + (4 * d + 6) * (d + 1) → ∀ f ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure j S), f.degree < g.degree → eval_fst_ring_hom b f = 0 → f = 0 :=
      fun j u f p v r => by_contra fun o => c ⟨f, poly_bounded_coeff_valuation_eval_degree_root_set.up p, o, v.trans_le l, r⟩
    obtain ⟨b', r' : euclidean_plane b' g = 0⟩ := (IsAlgClosed.exists_root _ ((m.degree_map (.snd K K')).trans_ne (volume_positive m r).ne')).imp
      fun _ a => (eval_map _ _).symm.trans a
    have exists_derivative_operator : ∀ (n : ℕ) j, k ≤ j → j + (4 * d + 6) * n ≤ k + (4 * d + 6) * (d + 1) → ∀ u ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure j S), u.degree < n →
        u.degree < g.degree → euclidean_plane b' u = 0 → eval_fst_ring_hom b u = 0 := fun n => by
      induction n with
      | zero => exact fun j _ _ u _ l _ _ => by rw [degree_eq_bot.1 (Nat.WithBot.lt_zero_iff.1 l), map_zero]
      | succ n t =>
        intro j ring_int_embedding aeval_ring_hom_transcendence_composite_result u p' l1 q_times_H1_times_exp_le_H1_pi s
        rw [mul_add_one] at aeval_ring_hom_transcendence_composite_result
        by_contra s'
        obtain ⟨v, p', m', l', a⟩ := z.up.norm_from_origin p' fun o => s' (by rw [o, map_zero])
        obtain ⟨q, q_bracket_bound, x, x1, f, H1_pi_plus_terms_le_exp_T⟩ := poly_bounded_coeff_valuation_eval_degree_root_set.log_level_div m' _ _ g p' (poly_bounded_coeff_valuation_eval_degree_root_set.up p) (poly_bounded_coeff_valuation_eval_degree_root_set.max_fiber_cardinality p)
        have x0 := t _ (by omega) (by omega) x x1 ((H1_pi_plus_terms_le_exp_T.trans_le l').trans_le (Order.le_of_lt_succ (by exact_mod_cast l1)))
          ((H1_pi_plus_terms_le_exp_T.trans_le l').trans q_times_H1_times_exp_le_H1_pi) (by rwa [f, map_add, map_mul, (a _).2 s, zero_mul, zero_add] at r')
        have := c _ (by omega) q q_bracket_bound ((div_modByMonic_unique q x m' ⟨(add_comm _ _).trans f.symm, H1_pi_plus_terms_le_exp_T⟩).1 ▸
          degree_divByMonic_lt g v m.ne_zero (volume_positive m' ((a _).2 s))) (by
            rw [f, map_add, map_mul, x0, add_zero] at r; exact (mul_eq_zero.1 r).resolve_left (mt (a _).1 s'))
        rw [this, mul_zero, zero_add] at f
        exact ((H1_pi_plus_terms_le_exp_T.trans_le l').trans q_times_H1_times_exp_le_H1_pi).ne (congrArg _ f.symm)
    refine ⟨b', ?_⟩
    rintro _ ⟨f, p', rfl⟩
    obtain ⟨q, -, x, x1, rfl, H1_pi_plus_terms_le_exp_T⟩ := poly_bounded_coeff_valuation_eval_degree_root_set.log_level_div m _ _ f p (poly_bounded_coeff_valuation_eval_degree_root_set.up p') (poly_bounded_coeff_valuation_eval_degree_root_set.max_fiber_cardinality p')
    simp only [ev, map_add, map_mul, r, r', zero_mul, zero_add]
    rw [mul_add_one] at c exists_derivative_operator
    exact ⟨fun s => by rw [c _ (by omega) x x1 H1_pi_plus_terms_le_exp_T s, map_zero], exists_derivative_operator d _ (by omega) (by omega) x x1
      (H1_pi_plus_terms_le_exp_T.trans_le (degree_le_of_natDegree_le p.1)) H1_pi_plus_terms_le_exp_T⟩
theorem lift_at_bounded_level (f : S.Finite) (z : Z (epsilon_closure (6 * (d + 1) ^ 3) S)) (b : K) : ∃ b' : K', Z (eval (b, b') '' poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure 0 S)) := by
  by_cases c : ∃ h ∈ poly_bounded_coeff_valuation_eval_degree_root_set d (epsilon_closure 0 S), h ≠ 0 ∧ eval_fst_ring_hom b h = 0
  · obtain ⟨h, p, o, r⟩ := c
    exact complex_e_root b _ 0 h p o (poly_bounded_coeff_valuation_eval_degree_root_set.max_fiber_cardinality p) r (z.up (by nlinarith [Nat.zero_le (d * (d + 1) ^ 2)]))
  obtain ⟨b', n⟩ := ((poly_bounded_coeff_valuation_eval_degree_root_set.fin (d := d) (mulSet_finite (k := 2) f)).biUnion fun g _ => (g.map (.snd K K')).rootSet_finite K').exists_notMem
  refine ⟨b', ?_⟩
  rintro _ ⟨h, p, rfl⟩
  obtain rfl | o := eq_or_ne h 0
  · simp
  obtain ⟨g, p', m, -, a⟩ := z.up.norm_from_origin p o
  rw [ev]
  exact iff_of_false (fun r => c ⟨h, p, o, r⟩) fun r => n (mem_biUnion p' (mem_rootSet.2 ⟨(m.map _).ne_zero,
    (eval_map _ _).trans ((a _).2 r)⟩))
omit [IsAlgClosed K'] in
theorem eq_relation_is_equivalence : respects_quadratic_scaling fun x y : K => x = y := ⟨fun _ => by simp [eq_comm], fun _ _ _ o => mul_left_inj' (pow_ne_zero 2 o)⟩
theorem eq_relation_core_property : Core (fun x y : K => x = y) fun x y : K' => x = y := fun d S f h b => by
  have l : 2 + 6 * (d + 1) ^ 3 ≤ ack 4 (ack 4 d) := by
    have := Nat.pow_le_pow_left (Nat.succ_le_of_lt (@Nat.lt_two_pow_self d)) 3
    have := Nat.two_pow_pos (d * 3)
    have := (pow_add 2 (d * 3) 3).ge.trans ((two_pow_le_ack_three _).trans ((ack_mono_right 3 (show d * 3 + 3 ≤ ack 3 (2 * d) by
      rw [ack_three, pow_add]; have := @Nat.lt_two_pow_self (2 * d); omega)).trans ((ack_succ_eq_iterate 3 2 _).trans
        (ack_mono_right 4 (le_trans (by omega) (a_le_t_minus_invR_times_J (le_refl d)))))))
    simp only [← pow_mul, Nat.succ_eq_add_one] at *
    omega
  refine (lift_at_bounded_level (d := d) (mulSet_finite (k := 2) f) (fun u a => h u (up (limit_height_le_a subset_rfl a) l) 0 linear_bound_13b_plus_1) b).imp fun b' z => ?_
  rintro _ ⟨p, a, rfl⟩ _ ⟨q, a', rfl⟩
  simpa [sub_eq_zero] using z _ ⟨_, poly_bounded_coeff_valuation_eval_degree_root_set.mono (poly_bounded_coeff_valuation_eval_degree_root_set.sub_2 a a') (fun _ => pair_def) le_rfl, rfl⟩
end fast_growing_bounds_algebraic.arithmetical_definability
