import Proofs.valuation_dichotomy_permutation_2

namespace bounded_height_framework.valuation_dichotomy_main
open bounded_height_framework.derivation_valuation_complex Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem J_integral_formula {w : Valuation F Γ} {a b : F} (h : w (a + b) < w a) : w b = w a := by
  rw [← w.map_neg a] at h ⊢; exact w.map_eq_of_sub_lt (by rwa [sub_neg_eq_add, add_comm])

theorem sub_equiv_inductive.all_four_holds {u : Fin 4 → F} (s : sub_equiv_inductive D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using s.eq

theorem valuation_dichotomy_valuation_dichotomy_main {u : Fin 4 → F} (s : sub_equiv_inductive D u) {w : Valuation F Γ} (h : w (u 0 + u 1) < norm_sup w u) :
    (w (u 0) = norm_sup w u ∧ w (u 1) = norm_sup w u) ∨
      (w (u 0) < norm_sup w u ∧ w (u 1) < norm_sup w u ∧ w (u 2) = norm_sup w u ∧ w (u 3) = norm_sup w u) := by
  obtain ⟨n, hn⟩ := valuation_min_exists_fin4 w u
  have le := fun i => (valuation_min_char_fin4.1 hn i).trans_eq hn
  by_cases a : w (u 0) = norm_sup w u
  · exact .inl ⟨a, (J_integral_formula (a ▸ h)).trans a⟩
  by_cases b : w (u 1) = norm_sup w u
  · exact absurd ((J_integral_formula (by rwa [add_comm, b])).trans b) a
  rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination s.all_four_holds, w.map_neg] at h
  refine .inr ⟨(le 0).lt_of_ne a, (le 1).lt_of_ne b, ?_⟩
  fin_cases n
  · exact absurd hn a
  · exact absurd hn b
  · exact ⟨hn, (J_integral_formula (h.trans_eq hn.symm)).trans hn⟩
  · exact ⟨(J_integral_formula (by rw [add_comm]; exact h.trans_eq hn.symm)).trans hn, hn⟩

def with_gamma_self_bound (w : Valuation F Γ) (v : Fin 4 → F) : Prop := w (v 0) < w (v 3) ∧ w (v 1) < w (v 3)
theorem with_gamma_self_bound.stdBasis_x {v : Fin 4 → F} (s : sub_equiv_inductive D v) {w : Valuation F Γ} (h : with_gamma_self_bound w v) :
    w (v 2) = w (v 3) ∧ w (v 3) = norm_sup w v := by
  have e : w (v 2) = w (v 3) := J_integral_formula (by
    rw [show v 3 + v 2 = -(v 0 + v 1) by linear_combination s.all_four_holds, w.map_neg]; exact w.map_add_lt h.1 h.2)
  refine ⟨e, valuation_min_char_fin4.2 fun j => ?_⟩
  fin_cases j
  exacts [h.1.le, h.2.le, e.le, le_rfl]

theorem case_split_valuation_conditions [IsAlgClosed K] [CharZero K] (hA : seventh_power_product_identity) (hB : valuation_ordering_transfer) (hC : valuation_equality_and_ratio_bound) (hD : valuation_sum_and_ratio_property) (hL : Loc)
    {v : Fin 4 → F} (s : sub_equiv_inductive D v) {w : Valuation F Γ} {δ q : F → F} (h2 : w 2 < 1) (ap : approximation_sequence 2 w δ)
    (fr : q_add_mul_structure w δ q) (r : ∀ k, perm_invariant_valuation_property D w δ q v k ↔ k = 0 ∨ k = 1) :
    (with_gamma_self_bound w v → (w (pp_element D v 0 1 3) * w (pp_element D v 1 3 3)) ^ 7 = total_rank_sum D w δ v ∧ w (pp_element D v 0 3 3) = w (pp_element D v 1 3 3)) ∧
    (¬ with_gamma_self_bound w v → w (v 0) = norm_sup w v ∧ w (v 1) = norm_sup w v ∧
      (w (v 2) = norm_sup w v → w (v 3) = norm_sup w v → w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) < w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)))) := by
  have cross_term_matrix := hL.2.1 K F D v s w δ q h2 ap fr
  refine ⟨fun o => ?_, fun o => ?_⟩
  · have degree_triple := (o.stdBasis_x s).2
    have a := hA hL K F D v s w δ q h2 ap fr (degree_triple ▸ o.1) (degree_triple ▸ o.2) ((r 0).2 (.inl rfl))
    have b := hA hL K F D _ (s.bounded_equiv (Equiv.swap 0 1)) w δ q h2 ap fr (by rw [perm_invariance_of, ← degree_triple]; exact o.2)
      (by rw [perm_invariance_of, ← degree_triple]; exact o.1) ((perm_invariance_of_valuation_dichotomy_main _ (cross_term_matrix.2.1 _) 0).2 ((r _).2 (by decide)))
    rw [pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main, cross_term_matrix.2.1, ← a] at b
    change (pp D w v 1 0 * pp D w v 0 3) ^ 7 = _ at b
    rw [pp_symmetric_valuation_dichotomy_main w s.ne 1 0] at b
    simp only [valuation_of_pp_element degree_triple] at a b
    exact ⟨a, mul_left_cancel₀ (fun z => cross_term_matrix.1 (by rw [← a, z]; simp)) ((pow_left_inj₀ zero_le' zero_le' (by norm_num)).1 b)⟩
  have kill : ∀ a b c d : Fin 4, (∃ τ : Equiv.Perm (Fin 4), τ 0 = a ∧ τ 1 = b ∧ τ 2 = c ∧ τ 3 = d) →
      max (pp D w v a b) (pp D w v c d) < pair_sup D w v → (w (v a) = norm_sup w v → a = 0 ∨ a = 1 → b = 0 ∨ b = 1) ∧
        (w (v a) = norm_sup w v ∨ w (v c) = norm_sup w v ∧ w (v d) = norm_sup w v) := by
    rintro a b c d ⟨τ, rfl, rfl, rfl, rfl⟩ z
    have z' : cross_pair_norm D w (v ∘ τ) < pair_sup D w (v ∘ τ) := by rwa [derivation_symmetric_fn_perm_invariant, cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main]
    have p := valuation_dichotomy_valuation_dichotomy_main (s.bounded_equiv τ) (hD K F D _ (s.bounded_equiv τ) w z').1
    rw [perm_invariance_of] at p
    exact ⟨fun n c => (r _).1 ((perm_invariance_of_valuation_dichotomy_main τ (cross_term_matrix.2.1 τ) 1).1 (hB hL K F D _ (s.bounded_equiv τ) w δ q h2 ap fr z'
      (by rwa [perm_invariance_of]) ((perm_invariance_of_valuation_dichotomy_main τ (cross_term_matrix.2.1 τ) 0).2 ((r _).2 c)))), p.imp (·.1) (·.2.2)⟩
  by_cases z : exists_small_pair D w v
  swap
  · exact hC hL K F D v s w δ q h2 ap fr z ((r 0).2 (.inl rfl)) ((r 1).2 (.inr rfl)) (by rw [r]; decide)
      (by rw [r]; decide)
  obtain ⟨i, z⟩ := z
  rw [good_tuple_drop, cross_pair_norm, pp_permutation_equivariance_valuation_dichotomy_main, pp_permutation_equivariance_valuation_dichotomy_main] at z
  fin_cases i
  · obtain ⟨d1, d2⟩ := hD K F D v s w z
    rcases valuation_dichotomy_valuation_dichotomy_main s d1 with p | p
    · exact ⟨p.1, p.2, fun a b => d2 fun i => by fin_cases i; exacts [p.1, p.2, a, b]⟩
    · exact absurd ⟨p.2.2.2 ▸ p.1, p.2.2.2 ▸ p.2.1⟩ o
  · obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm | product_le_c_m_sq_one_le_cm⟩ := kill 0 2 1 3 (by decide) z
    · exact absurd (product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm (.inl rfl)) (by decide)
    · exact absurd ((kill 1 3 0 2 (by decide) (by rw [max_comm]; exact z)).1 product_le_c_m_sq_one_le_cm.1 (.inr rfl)) (by decide)
  · obtain ⟨product_le_c_m_sq_both_le_m, product_le_c_m_sq_one_le_cm | product_le_c_m_sq_one_le_cm⟩ := kill 0 3 2 1 (by decide) z
    · exact absurd (product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm (.inl rfl)) (by decide)
    · exact absurd ((kill 1 2 0 3 (by decide) (by rw [max_comm, pp_symmetric_valuation_dichotomy_main w s.ne 1 2]; exact z)).1 product_le_c_m_sq_one_le_cm.2 (.inr rfl))
        (by decide)

theorem complex_structure_derivation_valuation_complex.valuation_of_algebra_map_eq (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := by
  rcases eq_or_ne (algebraMap K F c) 0 with z | n
  · simp [z]
  exact valuation_injective_on_positive (by simpa using n) (by simpa using n) (S.size _ _) (by rw [S.const, S.valuation_int_zero])

theorem valuation_bound_for_eta [CharZero K] (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {η e : F} (he : ∀ d, S.w d e = 1) (h1 : S.w d η < 1)
    (h2 : ¬ S.base_valuation η < 1) : S.base_valuation η = 1 ∧ S.w d (1 - η) = 1 ∧ S.w d η ^ 2 ≤ S.w d (1 - e * (1 - η) ^ 6) ∧
      S.w d (1 - e * (1 - η) ^ 6) ≤ 1 := by
  have p1 := (S.w d).map_one_sub_of_lt h1
  have e0 : S.base_valuation η = 1 := le_antisymm (by simpa using complex_structure_derivation_valuation_complex.valuation_min_monotone S d (h := 1) (by simpa using h1.le)) (not_lt.1 h2)
  refine ⟨e0, p1, ?_, (S.w d).map_sub_le (by simp) (by simp [he, p1])⟩
  obtain ⟨c, hc⟩ := S.regular e fun d => (he d).le
  have char_coeff_map_range : ∀ g, S.base_valuation g < 1 → S.w d g < S.w d η ^ 2 := fun g hg => by
    rw [← map_pow]; exact complex_structure_derivation_valuation_complex.valuation_order_respects_height S d (by simpa [e0] using hg)
  have s1 : S.w d η ^ 2 < 1 := pow_lt_one₀ zero_le' h1 (by norm_num)
  have c1 : S.w d (algebraMap K F c) = 1 := by
    rw [← he d]; exact (S.w d).map_eq_of_sub_lt (by rw [he, Valuation.map_sub_swap]; exact (char_coeff_map_range _ hc).trans s1)
  have a2 : S.w d (η - 2) = S.w d η := (S.w d).map_eq_of_sub_lt (by
    simpa using complex_structure_derivation_valuation_complex.valuation_order_respects_height S d (g := 2) (h := η) (e0 ▸ (S_valuations_of_two_are_unit S).1))
  have q_bracket_bound : S.w d (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)) = 1 := (S.w d).map_one_add_of_lt (by
    rw [map_mul, map_pow, p1, one_pow, one_mul]
    exact (S.w d).map_add_lt (by rw [map_mul, a2, ← sq]; exact s1) ((S_valuations_of_two_are_unit S).2 d))
  set M := algebraMap K F c * (η * (η - 2) * (1 + (1 - η) ^ 2 * (η * (η - 2) + 2)))
  have m : S.w d M = S.w d η ^ 2 := by simp only [M, map_mul, c1, a2, q_bracket_bound, one_mul, mul_one]; rw [sq]
  have t : S.w d ((e - algebraMap K F c) * (1 - η) ^ 6) < S.w d η ^ 2 := by simpa [p1] using char_coeff_map_range _ hc
  have eq : 1 - e * (1 - η) ^ 6 = algebraMap K F (1 - c) - M - (e - algebraMap K F c) * (1 - η) ^ 6 := by
    simp only [M, map_sub, map_one]; ring
  by_cases k : S.base_valuation (algebraMap K F (1 - c)) < 1
  · refine (m.symm.trans (((S.w d).map_neg M).symm.trans ((S.w d).map_eq_of_sub_lt ?_).symm)).le
    rw [Valuation.map_neg, m]
    convert (S.w d).map_sub_lt (char_coeff_map_range _ k) t using 2
    rw [eq]; ring
  · have product_le_c_m_sq_both_le_m : 1 ≤ S.w d (algebraMap K F (1 - c)) := complex_structure_derivation_valuation_complex.valuation_of_algebra_map_eq S d _ ▸ not_lt.1 k
    refine (s1.le.trans product_le_c_m_sq_both_le_m).trans ((S.w d).map_eq_of_sub_lt ?_).ge
    refine lt_of_lt_of_le ?_ product_le_c_m_sq_both_le_m
    rw [Valuation.map_sub_swap]
    convert (S.w d).map_add_lt (m ▸ s1) (t.trans s1) using 2
    rw [eq]; ring

end bounded_height_framework.valuation_dichotomy_main
