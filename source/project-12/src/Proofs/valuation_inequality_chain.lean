import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace valuation_inequality_chain_main

def setup_data {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (q0 : F → F) (q : S.Dir → F → F) : Prop :=
  Loc ∧ sub_equiv_inductive D u ∧ (∃ t, alg_indep_data_algebraic_independence_bounding S t) ∧ q_add_mul_structure S.base_valuation S.δ0 q0 ∧ (∀ d, q_add_mul_structure (S.w d) (S.δ d) (q d)) ∧
    main_arithmetic_geometry_results D S.base_valuation S.δ0 q0 u ∧ ¬ exists_small_pair D S.base_valuation u ∧ all_sums_small S.base_valuation u

def sup_swap_valuation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
    (δ : F → F) (u : Fin 4 → F) : Γ :=
  Finset.univ.sup fun k : Fin 4 => product_weight D w δ (u ∘ Equiv.swap 0 k)

def ball_data_sign {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D)
    (τ : F) (d : S.Dir) : ℤ :=
  max (max 0 (valuation_int_part (S.w d τ))) (max (valuation_int_part (S.w d (τ + 1))) (-valuation_int_part (S.w d τ)))

def tau_normalization_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F)
    (S : complex_structure_derivation_valuation_complex 2 K F D) (τ : F) : Prop :=
  derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 ∧
    S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ∧
    S.base_valuation τ = 1 ∧ S.base_valuation (τ + 1) = 1

theorem valuation_of_each_component_equals_max {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : ∀ i j, w (u i + u j) < bounded_height_framework.derivation_valuation_complex.norm_sup w u) (i : Fin 4) :
    w (u i) = bounded_height_framework.derivation_valuation_complex.norm_sup w u := by
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hk' : bounded_height_framework.derivation_valuation_complex.norm_sup w u = w (u k) := hk
  have hle : w (u i) ≤ bounded_height_framework.derivation_valuation_complex.norm_sup w u :=
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  rw [hk'] at hlt
  have h := hO i k
  rw [w.map_add_eq_of_lt_right hlt, hk'] at h
  exact lt_irrefl _ h

theorem max_valuation_permutation_invariant_valuation_inequality_chain_main {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : bounded_height_framework.derivation_valuation_complex.norm_sup w (u ∘ σ) = bounded_height_framework.derivation_valuation_complex.norm_sup w u := by
  unfold bounded_height_framework.derivation_valuation_complex.norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem perm_invariant_valuation_inequality_chain_main_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    bounded_height_framework.valuation_dichotomy_main.pair_sup D w (u ∘ σ) = bounded_height_framework.valuation_dichotomy_main.pair_sup D w u := by
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup bounded_height_framework.valuation_dichotomy_main.pp
  rw [max_valuation_permutation_invariant_valuation_inequality_chain_main w u σ]
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    exact Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w (u c.1 * u c.2 * derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2) ^ 7) /
        bounded_height_framework.derivation_valuation_complex.norm_sup w u ^ 2) (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup
      (f := fun c : Fin 4 × Fin 4 => w ((u ∘ σ) c.1 * (u ∘ σ) c.2 *
        derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) c.1 / (u ∘ σ) c.2) ^ 7) / bounded_height_framework.derivation_valuation_complex.norm_sup w u ^ 2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa using h

theorem power_identity_a4_a2 (a x : Γ) (ha : a ≠ 0) : (a ^ 4) ^ 2 * (x / a) ^ 7 / a = x ^ 7 := by
  rw [div_eq_iff ha, div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero 7 ha), ← pow_mul,
    mul_assoc, ← pow_succ', mul_comm]

theorem seventh_power_bound_main {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) :
    S.base_valuation (specific_cross_term D S.δ0 q0 u) ^ 7 < max (pair_sup D S.base_valuation u) (sup_swap_valuation D S.base_valuation S.δ0 u) ^ 2 := by
  obtain ⟨_, hu, _, _, _, h_last_component_3, morphism_evaluation_at_points, hO⟩ := hS
  have cubic_diophantine_bound_for_helper_fn := valuation_of_each_component_equals_max S.base_valuation u hO
  have hnot : ∀ i, ¬ witt_congruence_pair D S.base_valuation (good_tuple_drop i u) := fun i h =>
    morphism_evaluation_at_points ⟨i, lt_of_lt_of_eq h.1 (by exact perm_invariant_valuation_inequality_chain_main_2 D S.base_valuation u (Equiv.swap 1 i.succ))⟩
  have h1 := h_last_component_3 (Equiv.refl _) (specific_cross_term D S.δ0 q0 u / u 0)
  simp only [Equiv.coe_refl, Function.comp_id] at h1
  have h2 := h1 (Or.inr ⟨hnot, Or.inl ⟨cubic_diophantine_bound_for_helper_fn 0, rfl⟩⟩)
  have ha : bounded_height_framework.derivation_valuation_complex.norm_sup S.base_valuation u ≠ 0 := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]
    exact (Valuation.ne_zero_iff _).mpr (hu.ne 0)
  have H_product_rule : S.base_valuation (∏ i, u i) = bounded_height_framework.derivation_valuation_complex.norm_sup S.base_valuation u ^ 4 := by
    rw [map_prod, Fin.prod_univ_four, cubic_diophantine_bound_for_helper_fn 0, cubic_diophantine_bound_for_helper_fn 1, cubic_diophantine_bound_for_helper_fn 2, cubic_diophantine_bound_for_helper_fn 3]
    simp only [pow_succ, pow_zero, one_mul]
  have norm_sq_eq_x : valuation_lt_r S.base_valuation u (specific_cross_term D S.δ0 q0 u / u 0) = (S.base_valuation (specific_cross_term D S.δ0 q0 u) ^ 7) ^ 7 := by
    unfold valuation_lt_r
    rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, H_product_rule, cubic_diophantine_bound_for_helper_fn 0,
      power_identity_a4_a2 _ _ ha]
  have hR : total_rank_sum D S.base_valuation S.δ0 u =
      (max (pair_sup D S.base_valuation u) (sup_swap_valuation D S.base_valuation S.δ0 u) ^ 2) ^ 7 := by
    rw [total_rank_sum, dif_neg morphism_evaluation_at_points, ← pow_mul]
    rfl
  rw [norm_sq_eq_x, hR] at h2
  refine lt_of_not_ge fun hc => ?_
  exact absurd (pow_le_pow_left' hc 7) (not_le.mpr h2)

theorem valuation_sum_seventh_le {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 ≤ M) (hy : w y ^ 7 ≤ M) : w (x + y) ^ 7 ≤ M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact (pow_le_pow_left' h 7).trans hx
  · exact (pow_le_pow_left' h 7).trans hy

theorem valuation_sum_seventh_lt {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (x y : F)
    (hx : w x ^ 7 < M) (hy : w y ^ 7 < M) : w (x + y) ^ 7 < M := by
  rcases le_max_iff.mp (w.map_add x y) with h | h
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hx
  · exact lt_of_le_of_lt (pow_le_pow_left' h 7) hy

theorem valuation_product_seventh_lt {F : Type} [Field F] (w : Valuation F Γ) (M : Γ) (k y z : F)
    (hk : w k < 1) (hy : w y ^ 7 ≤ M) (hz : w z ^ 7 ≤ M) (hM : 0 < M) :
    w (k * y * z) ^ 7 < M ^ 2 := by
  have h_ratio_bound_2 : w k ^ 7 < 1 := pow_lt_one₀ zero_le hk (by norm_num)
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM.ne'
  rw [map_mul, map_mul, mul_pow, mul_pow, mul_assoc]
  calc w k ^ 7 * (w y ^ 7 * w z ^ 7) ≤ w k ^ 7 * M ^ 2 := by
        rw [sq]; exact mul_le_mul' le_rfl (mul_le_mul' hy hz)
    _ < 1 * M ^ 2 := mul_lt_mul_of_pos_right h_ratio_bound_2 (zero_lt_iff.mpr hM2)
    _ = M ^ 2 := one_mul _

theorem decompose_qg_over_g2 {F : Type} [Field F] (w : Valuation F Γ) (δ q : F → F) (h2 : w 2 < 1)
    (h_pow_le_pow_6 : (2 : F) ≠ 0) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (g : F) (hg : w (g - 1) < 1) :
    ∃ s r : F, q g / g ^ 2 = s ^ 2 + r ∧ w s ≤ 1 ∧ w r < 1 := by
  set e := g - 1 with he
  have independent_on_Z : g = 1 + e := by rw [he]; ring
  have h_weight_eq_4 : w g = 1 := by
    rw [independent_on_Z, Valuation.map_add_eq_of_lt_left w (by rwa [w.map_one])]; exact w.map_one
  have hg0 : g ≠ 0 := by intro h; rw [h, w.map_zero] at h_weight_eq_4; exact zero_ne_one h_weight_eq_4
  have h_w2_ne_zero : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h_pow_le_pow_6
  have hmax : max (w 1) (w e) = 1 := by rw [w.map_one]; exact max_eq_left hg.le
  have moller_column_decomposition : w (δ 1) ≤ w 2 := by
    have := hA.mul 1 1
    simp only [mul_one, one_mul, w.map_one, Nat.cast_ofNat] at this
    rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this
  have hΔ : w (δ (1 + e) - δ 1 - δ e) ≤ w 2 := by
    have := hA.add 1 e
    rwa [hmax, Nat.cast_ofNat, mul_one] at this
  have integral_valued_implies_bounded_denominator : w (q 1 + (δ 1 / 2) ^ 2) ≤ w 2 := by
    have := hF.mul 1 1
    simp only [mul_one, one_mul, one_pow, w.map_one] at this
    rwa [show q 1 - q 1 - q 1 - ((δ 1 - δ 1 - δ 1) / 2) ^ 2 = -(q 1 + (δ 1 / 2) ^ 2) by ring,
      Valuation.map_neg] at this
  have hqa : w (q (1 + e) - q 1 - q e - 1 * e - ((δ (1 + e) - δ 1 - δ e) / 2) ^ 2) ≤ w 2 := by
    have := hF.add 1 e
    rwa [hmax, one_pow, mul_one] at this
  have h_approx_2 : w (q e) < 1 := lt_of_le_of_lt (hF.bound e) (pow_lt_one₀ zero_le hg (by norm_num))
  set Δ := δ (1 + e) - δ 1 - δ e with delta_def
  set s0 := (Δ + δ 1) / 2 with hs0
  have quad_eq_three_q : w s0 ≤ 1 := by
    have h : w (Δ + δ 1) ≤ w 2 := (w.map_add _ _).trans (max_le hΔ moller_column_decomposition)
    have h' : s0 * 2 = Δ + δ 1 := by rw [hs0]; field_simp
    have h'' : w s0 * w 2 ≤ 1 * w 2 := by rw [← map_mul, h', one_mul]; exact h
    by_contra hc
    rw [not_le] at hc
    exact absurd h'' (not_le.mpr (mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h_w2_ne_zero)))
  set sum_three_permuted_u_equals_one := q g - s0 ^ 2 with hr0
  have h_r_lt_poly_f : sum_three_permuted_u_equals_one = (q (1 + e) - q 1 - q e - 1 * e - (Δ / 2) ^ 2) + (q 1 + (δ 1 / 2) ^ 2) +
      q e + e + (-(δ 1 * s0)) := by
    rw [hr0, hs0, independent_on_Z]; field_simp; ring
  have hds : w (-(δ 1 * s0)) < 1 := by
    rw [Valuation.map_neg, map_mul]
    calc w (δ 1) * w s0 ≤ w 2 * 1 := mul_le_mul' moller_column_decomposition quad_eq_three_q
      _ < 1 := by rwa [mul_one]
  have h_r_in_interval : w sum_three_permuted_u_equals_one < 1 := by
    rw [h_r_lt_poly_f]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hds)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ hg)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ h_approx_2)
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ (lt_of_le_of_lt integral_valued_implies_bounded_denominator h2))
    exact lt_of_le_of_lt hqa h2
  refine ⟨s0 / g, sum_three_permuted_u_equals_one / g ^ 2, ?_, ?_, ?_⟩
  · rw [show q g = s0 ^ 2 + sum_three_permuted_u_equals_one by rw [hr0]; ring]; field_simp
  · rw [map_div₀, h_weight_eq_4, div_one]; exact quad_eq_three_q
  · rw [map_div₀, map_pow, h_weight_eq_4, one_pow, div_one]; exact h_r_in_interval

theorem main_triple_inequality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : sub_equiv_inductive D u) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hO : all_sums_small w u) :
    w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 ≤ pair_sup D w u ^ 2 ∧
    ∃ X : F, w (specific_cross_term D δ q u - X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 <
        max (pair_sup D w u) (w X ^ 7) ^ 2 ∧
      w (delta_symbol_half D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7 ≤ max (pair_sup D w u) (w X ^ 7) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := two_ne_zero
  have hN : ∀ i, w (u i) = norm_sup w u := by
    intro i
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    have hle : w (u i) ≤ norm_sup w u :=
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    have hj' : w (u i) < w (u j) := by rw [← hj]; exact hc
    have := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hj', ← hj] at this
    exact lt_irrefl _ (this.trans_le le_rfl)
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by rw [← hN 0]; exact (Valuation.ne_zero_iff w).mpr (hu.ne 0)
  have hpp : ∀ i j, pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, hN i, hN j, ← sq]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)
  have hle : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≤ pair_sup D w u := by
    intro i j
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have h_pow_pos_2 : 0 < pair_sup D w u := by
    obtain ⟨i, j, hij⟩ := hu.coprime_quadruple_derivative_nonzero
    have hx : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
    have ho : derivative_ratio_valuation_dichotomy_main D (u i / u j) ≠ 0 := div_ne_zero hij hx
    have : w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 ≠ 0 := pow_ne_zero 7 ((Valuation.ne_zero_iff w).mpr ho)
    exact lt_of_lt_of_le (zero_lt_iff.mpr this) (hle i j)
  have hom : ∀ i, derivative_ratio_valuation_dichotomy_main D (-u i / u 3) = derivative_ratio_valuation_dichotomy_main D (u i / u 3) := by
    intro i
    unfold derivative_ratio_valuation_dichotomy_main
    rw [neg_div, map_neg, neg_div_neg_eq]
  have h_decomp_5 : ∀ i, w (-u i / u 3 - 1) < 1 := by
    intro i
    have e1 : -u i / u 3 - 1 = -((u i + u 3) / u 3) := by field_simp [hu.ne 3]; ring
    rw [e1, Valuation.map_neg, map_div₀, hN 3]
    by_contra hc
    rw [not_lt] at hc
    have h1 := mul_le_mul' hc (le_refl (norm_sup w u))
    rw [one_mul, div_mul_cancel₀ _ valuation_bound_submodule_2] at h1
    exact absurd (hO i 3) (not_lt.mpr h1)
  obtain ⟨sg, m_theorem, hsg, h_iterate_bound_14, witness_second⟩ := decompose_qg_over_g2 w δ q h2 h_pow_le_pow_6 hA hF _ (h_decomp_5 1)
  obtain ⟨sh, residue_ring_hom_residue_ring_homomorphism, h_approx_cond_2, h_shift_bound_2, h_residue_map⟩ := decompose_qg_over_g2 w δ q h2 h_pow_le_pow_6 hA hF _ (h_decomp_5 2)
  have h_shifted_eval : specific_cross_term D δ q u = delta_symbol_half D δ (-u 1 / u 3) (-u 2 / u 3) ^ 2 +
      (sg ^ 2 + m_theorem) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 2 + (sh ^ 2 + residue_ring_hom_residue_ring_homomorphism) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    unfold specific_cross_term submodule_x
    rw [hsg, h_approx_cond_2, hom 1, hom 2]
  set a := derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) with ha
  set c := derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) with hc
  set n := delta_symbol_half D δ (-u 1 / u 3) (-u 2 / u 3) with hn
  have a_le_seven : w a ^ 7 ≤ pair_sup D w u := hle 1 3
  have h_cost_monotone : w c ^ 7 ≤ pair_sup D w u := hle 2 3
  refine ⟨?_, n + sg * c + sh * a, ?_⟩
  · rw [map_mul, mul_pow, sq]
    exact mul_le_mul' a_le_seven h_cost_monotone
  set X := n + sg * c + sh * a with hX
  set M := max (pair_sup D w u) (w X ^ 7) with hM
  have omega1_relation : 0 < M := lt_of_lt_of_le h_pow_pos_2 (le_max_left _ _)
  have haM : w a ^ 7 ≤ M := a_le_seven.trans (le_max_left _ _)
  have hcM : w c ^ 7 ≤ M := h_cost_monotone.trans (le_max_left _ _)
  have block_action_eq : w X ^ 7 ≤ M := le_max_right _ _
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ s y : F, w s ≤ 1 → w y ^ 7 ≤ M → w (-(s * y)) ^ 7 ≤ M := by
    intro s y hs hy
    rw [Valuation.map_neg, map_mul]
    exact (pow_le_pow_left' (mul_le_of_le_one_left' hs) 7).trans hy
  have hm_root : w n ^ 7 ≤ M := by
    have e2 : n = X + -(sg * c) + -(sh * a) := by rw [hX]; ring
    rw [e2]
    exact valuation_sum_seventh_le w M _ _ (valuation_sum_seventh_le w M _ _ block_action_eq (aeval_homogeneous_scaling_span_integrality_transcendence _ _ h_iterate_bound_14 hcM))
      (aeval_homogeneous_scaling_span_integrality_transcendence _ _ h_shift_bound_2 haM)
  refine ⟨?_, hm_root⟩
  have h2s : ∀ s : F, w s ≤ 1 → w (-(2 * s)) < 1 := by
    intro s hs
    rw [Valuation.map_neg, map_mul]
    calc w 2 * w s ≤ w 2 * 1 := mul_le_mul' le_rfl hs
      _ < 1 := by rwa [mul_one]
  have h_w_lt_one_2 : w (-(2 * sg * sh)) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul]
    calc w 2 * w sg * w sh ≤ w 2 * 1 * 1 := mul_le_mul' (mul_le_mul' le_rfl h_iterate_bound_14) h_shift_bound_2
      _ < 1 := by rwa [mul_one, mul_one]
  have ratio_bilinear_derivation_difference : specific_cross_term D δ q u - X ^ 2 - a * c = m_theorem * c * c + residue_ring_hom_residue_ring_homomorphism * a * a + (-(2 * sg)) * n * c +
      (-(2 * sh)) * n * a + (-(2 * sg * sh)) * a * c := by
    rw [h_shifted_eval, hX]; ring
  rw [ratio_bilinear_derivation_difference]
  refine valuation_sum_seventh_lt w _ _ _ ?_ (valuation_product_seventh_lt w M _ _ _ h_w_lt_one_2 haM hcM omega1_relation)
  refine valuation_sum_seventh_lt w _ _ _ ?_ (valuation_product_seventh_lt w M _ _ _ (h2s _ h_shift_bound_2) hm_root haM omega1_relation)
  refine valuation_sum_seventh_lt w _ _ _ ?_ (valuation_product_seventh_lt w M _ _ _ (h2s _ h_iterate_bound_14) hm_root hcM omega1_relation)
  exact valuation_sum_seventh_lt w _ _ _ (valuation_product_seventh_lt w M _ _ _ witness_second hcM hcM omega1_relation)
    (valuation_product_seventh_lt w M _ _ _ h_residue_map haM haM omega1_relation)

theorem delta_zero_is_zero_valuation_inequality_chain_main {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} {p : ℕ}
    (hA : approximation_sequence p w δ) : δ 0 = 0 := by
  have h := hA.mul 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at h
  simpa using h

theorem delta_neg_one_bound_valuation_inequality_chain_main {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := delta_zero_is_zero_valuation_inequality_chain_main hA
  have h1 := hA.mul 1 1
  have h2 := hA.add 1 (-1)
  simp only [mul_one, one_mul, map_one, Valuation.map_neg, max_self, add_neg_cancel, h0,
    Nat.cast_ofNat] at h1 h2
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) + (δ 1 - δ 1 - δ 1) := by ring
  rw [e]
  exact Valuation.map_add_le w (by rwa [Valuation.map_neg]) h1

theorem valuation_triangle_sub {F : Type} [Field F] (w : Valuation F Γ) {x y : F} {M : Γ}
    (h : w (x - y) ≤ M) (hy : w y ≤ M) : w x ≤ M := by
  simpa using Valuation.map_add_le w h hy

theorem neg_eq_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  simp [derivative_ratio_valuation_dichotomy_main, neg_div_neg_eq]

theorem antisymmetric_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  simp only [delta_symbol_half, symbol]
  ring

theorem product_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (h_9 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have hm := hA.mul g g'
  simp only [Nat.cast_ofNat] at hm
  obtain ⟨A, ha_def_2⟩ : ∃ A, A = δ (g * g') - g * δ g' - g' * δ g := ⟨_, rfl⟩
  rw [← ha_def_2] at hm
  have e : delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h = A * derivative_ratio_valuation_dichotomy_main D h / (g * g' * 2) := by
    have hd : δ (g * g') = A + g * δ g' + g' * δ g := by rw [ha_def_2]; ring
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, hd, Derivation.leibniz, smul_eq_mul]
    field_simp
    ring
  rw [e, map_div₀, map_mul, map_mul, map_mul]
  have hpos : 0 < w g * w g' * w 2 := by
    simp only [zero_lt_iff, ne_eq, mul_eq_zero, Valuation.zero_iff, not_or]
    exact ⟨⟨hg, hg'⟩, h_9⟩
  rw [div_le_iff₀ hpos]
  calc w A * w (derivative_ratio_valuation_dichotomy_main D h) ≤ w 2 * (w g * w g') * w (derivative_ratio_valuation_dichotomy_main D h) := mul_le_mul_left hm _
    _ = w (derivative_ratio_valuation_dichotomy_main D h) * (w g * w g' * w 2) := by ac_rfl

theorem neg_first_arg_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (h_9 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have h1 := product_inequality D w δ hA h_9 (neg_ne_zero.mpr one_ne_zero) hg hh
  rw [neg_one_mul] at h1
  have h0 : w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
    have hn := delta_neg_one_bound_valuation_inequality_chain_main hA
    have e : delta_symbol_half D δ (-1) h = -(δ (-1) * derivative_ratio_valuation_dichotomy_main D h / 2) := by
      simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main, map_neg, Derivation.map_one_eq_zero, neg_zero, mul_zero,
        sub_zero]
      field_simp
    rw [e, Valuation.map_neg, map_div₀, map_mul]
    have hp : 0 < w 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr h_9)
    rw [div_le_iff₀ hp]
    calc w (δ (-1)) * w (derivative_ratio_valuation_dichotomy_main D h) ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) := mul_le_mul_left hn _
      _ = w (derivative_ratio_valuation_dichotomy_main D h) * w 2 := mul_comm _ _
  have e2 : delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h =
      (delta_symbol_half D δ (-g) h - delta_symbol_half D δ (-1) h - delta_symbol_half D δ g h) + delta_symbol_half D δ (-1) h := by ring
  rw [e2]
  exact Valuation.map_add_le w h1 h0

theorem neg_second_arg_inequality {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ)
    (h_9 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ g (-h) - delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D g) := by
  have e : delta_symbol_half D δ g (-h) - delta_symbol_half D δ g h = -(delta_symbol_half D δ (-h) g - delta_symbol_half D δ h g) := by
    rw [antisymmetric_valuation_inequality_chain_main D δ g (-h), antisymmetric_valuation_inequality_chain_main D δ g h]
    ring
  rw [e, Valuation.map_neg]
  exact neg_first_arg_inequality D w δ hA h_9 hh hg

theorem derivation_quotient_subvaluation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ)
    (h_9 : (2 : F) ≠ 0) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (g / g') h - (delta_symbol_half D δ g h - delta_symbol_half D δ g' h)) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have h1 := product_inequality D w δ hA h_9 (div_ne_zero hg hg') hg' hh
  rw [div_mul_cancel₀ g hg'] at h1
  have e : delta_symbol_half D δ (g / g') h - (delta_symbol_half D δ g h - delta_symbol_half D δ g' h) =
      -(delta_symbol_half D δ g h - delta_symbol_half D δ (g / g') h - delta_symbol_half D δ g' h) := by ring
  rw [e, Valuation.map_neg]
  exact h1

theorem derivation_quotient_valuation_bound_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ)
    (h_9 : (2 : F) ≠ 0) {g h h' : F} (hg : g ≠ 0) (hh : h ≠ 0) (hh' : h' ≠ 0) :
    w (delta_symbol_half D δ g (h / h') - (delta_symbol_half D δ g h - delta_symbol_half D δ g h')) ≤ w (derivative_ratio_valuation_dichotomy_main D g) := by
  have e : delta_symbol_half D δ g (h / h') - (delta_symbol_half D δ g h - delta_symbol_half D δ g h') =
      -(delta_symbol_half D δ (h / h') g - (delta_symbol_half D δ h g - delta_symbol_half D δ h' g)) := by
    rw [antisymmetric_valuation_inequality_chain_main D δ g (h / h'), antisymmetric_valuation_inequality_chain_main D δ g h, antisymmetric_valuation_inequality_chain_main D δ g h']
    ring
  rw [e, Valuation.map_neg]
  exact derivation_quotient_subvaluation_bound D w δ hA h_9 hh hh' hg

theorem valuation_linear_combination_bound_valuation_inequality_chain_main {F : Type} [Field F] (w : Valuation F Γ) {x y z X Y Z : F} {M : Γ}
    (hx : w x = w z) (hy : w y = w z) (hz : z ≠ 0) (hk : w (y * X + x * Y) ≤ w (z * Z))
    (hX : w X ≤ M) (morphism_evaluation_at_points : w Z ≤ M) : w Y ≤ M := by
  have norm_nonneg_z : 0 < w z := zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hz)
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact norm_nonneg_z.ne hx
  have e : Y = ((y * X + x * Y) - y * X) / x := by
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hx0]
  rw [e, map_div₀, hx, div_le_iff₀ norm_nonneg_z]
  refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
  · refine hk.trans ?_
    rw [map_mul, mul_comm]
    exact mul_le_mul_left morphism_evaluation_at_points _
  · rw [map_mul, hy, mul_comm]
    exact mul_le_mul_left hX _

theorem permutation_invariance_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem main_valuation_upper_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (w : Valuation F Γ) (δ q : F → F) (hL : Loc)
    (hu : sub_equiv_inductive D u) (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hF : q_add_mul_structure w δ q) (hO : all_sums_small w u) :
    sup_swap_valuation D w δ u ≤ max (pair_sup D w u) (w (delta_symbol_half D δ (-u 1 / u 3) (-u 2 / u 3)) ^ 7) := by
  have h_9 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  obtain ⟨⟨-, -, many_hyp_implies, -⟩, -⟩ := hL
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have cubic_diophantine_bound_for_helper_fn : ∀ i, w (u i) = norm_sup w u := by
    intro i
    have hle : w (u i) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (u i))
    by_contra hne'
    have hlt : w (u i) < w (u j) := lt_of_lt_of_eq (lt_of_le_of_ne hle hne') hj
    have h := hO i j
    rw [Valuation.map_add_eq_of_lt_right w hlt] at h
    exact (lt_irrefl _) (lt_of_lt_of_eq h hj)
  have valuation_bound_submodule_2 : norm_sup w u ≠ 0 := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]
    exact (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 0)
  have hnA : ∀ v : Fin 4 → F, (∀ i, w (v i) = norm_sup w u) → norm_sup w v = norm_sup w u := by
    intro v boolean_component_weight
    refine le_antisymm (Finset.sup_le fun i _ => (boolean_component_weight i).le) ?_
    rw [← boolean_component_weight 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)
  have hjk : ∀ v : Fin 4 → F, (∀ i, w (v i) = norm_sup w u) →
      product_weight D w δ v = w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
    intro v boolean_component_weight
    unfold product_weight
    rw [hnA v boolean_component_weight, map_mul, map_pow, map_prod]
    simp only [boolean_component_weight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_div_cancel_left₀ _ (pow_ne_zero 4 valuation_bound_submodule_2)
  obtain ⟨E, h_e_def⟩ : ∃ E, E = Finset.univ.sup fun c : Fin 4 × Fin 4 =>
      w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) := ⟨_, rfl⟩
  have hE : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ E := fun i j => by
    rw [h_e_def]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
      (Finset.mem_univ (i, j))
  have h_e_pow_le_poly : E ^ 7 ≤ pair_sup D w u := by
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun c : Fin 4 × Fin 4 => w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)))
    have hc' : E = w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) := h_e_def.trans hc
    have hp : pp D w u c.1 c.2 = w (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ^ 7 := by
      unfold pp
      rw [map_mul, map_mul, map_pow, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← sq]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)
    rw [hc', ← hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ c)
  obtain ⟨M, matrix_def_proof⟩ : ∃ M, M = max E (w (delta_symbol_half D δ (-u 1 / u 3) (-u 2 / u 3))) := ⟨_, rfl⟩
  have hom : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ M := fun i j => by
    rw [matrix_def_proof]
    exact le_max_of_le_left (hE i j)
  have h3 : u 3 ≠ 0 := kernel_nonzero_3 3
  have hq : ∀ i j, u i / u j ≠ 0 := fun i j => div_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  have s0 : w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ≤ M := by
    have left_kernel_of_one_minus_eps : w (delta_symbol_half D δ (-(u 1 / u 3)) (-(u 2 / u 3))) ≤ M := by
      rw [matrix_def_proof, ← neg_div, ← neg_div]
      exact le_max_right _ _
    have hA1 := neg_first_arg_inequality D w δ hA h_9 (hq 1 3) (neg_ne_zero.mpr (hq 2 3))
    rw [neg_eq_valuation_inequality_chain_main, Valuation.map_sub_swap] at hA1
    have hB := valuation_triangle_sub w (hA1.trans (hom 2 3)) left_kernel_of_one_minus_eps
    have hA2 := neg_second_arg_inequality D w δ hA h_9 (hq 1 3) (hq 2 3)
    rw [Valuation.map_sub_swap] at hA2
    exact valuation_triangle_sub w (hA2.trans (hom 1 3)) hB
  have transition_matrix_existence := (many_hyp_implies K F D u hu w δ q h2 hA hF (cubic_diophantine_bound_for_helper_fn 3)).1
  have s1 : w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 3)) ≤ M :=
    valuation_linear_combination_bound_valuation_inequality_chain_main w ((cubic_diophantine_bound_for_helper_fn 0).trans (cubic_diophantine_bound_for_helper_fn 3).symm) ((cubic_diophantine_bound_for_helper_fn 1).trans (cubic_diophantine_bound_for_helper_fn 3).symm) h3 transition_matrix_existence
      s0 (hom 2 3)
  have h_val_eq_one_2 : ∀ i, w ((u ∘ Equiv.swap 1 2) i) = norm_sup w u := fun i => cubic_diophantine_bound_for_helper_fn _
  have transfer_prop_a := (many_hyp_implies K F D (u ∘ Equiv.swap 1 2) (permutation_invariance_valuation_inequality_chain_main hu _) w δ q h2 hA hF
    (by rw [hnA _ h_val_eq_one_2]; exact h_val_eq_one_2 3)).1
  have e0 : Equiv.swap (1 : Fin 4) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have e1 : Equiv.swap (1 : Fin 4) 2 1 = 2 := Equiv.swap_apply_left _ _
  have e2 : Equiv.swap (1 : Fin 4) 2 2 = 1 := Equiv.swap_apply_right _ _
  have ratio_bilinear_derivation_difference : Equiv.swap (1 : Fin 4) 2 3 = 3 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [Function.comp_apply, e0, e1, e2, ratio_bilinear_derivation_difference] at transfer_prop_a
  have s2 : w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ M := by
    have hX : w (delta_symbol_half D δ (u 2 / u 3) (u 1 / u 3)) ≤ M := by
      rw [antisymmetric_valuation_inequality_chain_main, Valuation.map_neg]
      exact s0
    have h' := valuation_linear_combination_bound_valuation_inequality_chain_main w ((cubic_diophantine_bound_for_helper_fn 0).trans (cubic_diophantine_bound_for_helper_fn 3).symm) ((cubic_diophantine_bound_for_helper_fn 2).trans (cubic_diophantine_bound_for_helper_fn 3).symm)
      h3 transfer_prop_a hX (hom 1 3)
    rw [antisymmetric_valuation_inequality_chain_main, Valuation.map_neg]
    exact h'
  have hba : (u 1 / u 3) / (u 0 / u 3) = u 1 / u 0 := by field_simp
  have hca : (u 2 / u 3) / (u 0 / u 3) = u 2 / u 0 := by field_simp
  have main_theorem_chain_2_main_implication_chains : w (delta_symbol_half D δ (u 1 / u 0) (u 2 / u 0)) ≤ M := by
    have t1 := derivation_quotient_subvaluation_bound D w δ hA h_9 (hq 1 3) (hq 0 3)
      (div_ne_zero (hq 2 3) (hq 0 3))
    rw [hba, hca] at t1
    have t2 := derivation_quotient_valuation_bound_valuation_inequality_chain_main D w δ hA h_9 (hq 1 3) (hq 2 3) (hq 0 3)
    rw [hca] at t2
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := derivation_quotient_valuation_bound_valuation_inequality_chain_main D w δ hA h_9 (hq 0 3) (hq 2 3) (hq 0 3)
    rw [hca] at bound_on_bind_one_pow_lie_lattice_entry_bounds
    have h_idempotent_3 : delta_symbol_half D δ (u 0 / u 3) (u 0 / u 3) = 0 := by simp [delta_symbol_half, symbol]
    rw [h_idempotent_3, sub_zero] at bound_on_bind_one_pow_lie_lattice_entry_bounds
    have g23_has_valuation_one : w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 0)) ≤ M :=
      valuation_triangle_sub w (t2.trans (hom 1 3)) (Valuation.map_sub_le w s0 s2)
    have product_le_exponential : w (delta_symbol_half D δ (u 0 / u 3) (u 2 / u 0)) ≤ M := valuation_triangle_sub w (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans (hom 0 3)) s1
    exact valuation_triangle_sub w (t1.trans (hom 2 0)) (Valuation.map_sub_le w g23_has_valuation_one product_le_exponential)
  unfold sup_swap_valuation
  refine Finset.sup_le fun k _ => ?_
  rw [hjk (u ∘ Equiv.swap 0 k) fun i => cubic_diophantine_bound_for_helper_fn _]
  have hb : w (delta_symbol_half D δ ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ M := by
    fin_cases k <;> simp [Equiv.swap_apply_def] <;> assumption
  rw [matrix_def_proof] at hb
  rcases le_max_iff.mp hb with h | h
  · exact le_max_of_le_left ((pow_le_pow_left' h 7).trans h_e_pow_le_poly)
  · exact le_max_of_le_right (pow_le_pow_left' h 7)

theorem valuation_inequality_chain_valuation_inequality_chain_main {F : Type} [Field F] (w : Valuation F Γ) (H X P : F) (e J n : Γ)
    (hP : w P ^ 7 ≤ e ^ 2) (hX : w (H - X ^ 2 - P) ^ 7 < max e (w X ^ 7) ^ 2)
    (hn : n ≤ max e (w X ^ 7)) (left_kernel_of_one_minus_eps : J ≤ max e n) (hH : w H ^ 7 < max e J ^ 2) :
    J ≤ e ∧ w H ^ 7 < e ^ 2 := by
  have j_le_exp_t : J ≤ e := by
    by_contra hc
    push Not at hc
    have lift_zeros_mod_nilpotent : e < n := by
      rcases lt_max_iff.1 (lt_of_lt_of_le hc left_kernel_of_one_minus_eps) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    have h_j_le_pow_n : J ≤ n := by rwa [max_eq_right lift_zeros_mod_nilpotent.le] at left_kernel_of_one_minus_eps
    have h_vanishing_4 : e < w X ^ 7 := by
      rcases lt_max_iff.1 (lt_of_lt_of_le lift_zeros_mod_nilpotent hn) with h | h
      · exact absurd h (lt_irrefl e)
      · exact h
    rw [max_eq_right h_vanishing_4.le] at hX hn
    have hsq : (w X ^ 7) ^ 2 = w (X ^ 2) ^ 7 := by
      simp only [w.map_pow, ← pow_mul]
    have hP2 : w P < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rw [← hsq]
      exact lt_of_le_of_lt hP (pow_lt_pow_left₀ h_vanishing_4 zero_le two_ne_zero)
    have hR : w (H - X ^ 2 - P) < w (X ^ 2) := by
      apply lt_of_pow_lt_pow_left' 7
      rwa [← hsq]
    have h_j_bound_2 : w (P + (H - X ^ 2 - P)) < w (X ^ 2) := w.map_add_lt hP2 hR
    have h_continuous_on_3 : w H = w (X ^ 2) := by
      have hsplit : H = X ^ 2 + (P + (H - X ^ 2 - P)) := by ring
      rw [hsplit, w.map_add_eq_of_lt_left h_j_bound_2]
    have h_det_norm_lower_bound : max e J ^ 2 ≤ w H ^ 7 := by
      rw [max_eq_right hc.le, h_continuous_on_3, ← hsq]
      exact pow_le_pow_left' (h_j_le_pow_n.trans hn) 2
    exact absurd hH (not_lt.2 h_det_norm_lower_bound)
  refine ⟨j_le_exp_t, ?_⟩
  rwa [max_eq_left j_le_exp_t] at hH

theorem equal_valuation_implies_eq {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ)
    (boolean_component_weight : ∀ k, w (v k) = c) : norm_sup w v = c := by
  apply le_antisymm
  · exact Finset.sup_le fun k _ => (boolean_component_weight k).le
  · rw [← boolean_component_weight 0]
    exact Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ 0)

theorem pp_equals_seventh_power {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) (c : Γ) (boolean_component_weight : ∀ k, w (v k) = c) (hc : c ≠ 0)
    (i j : Fin 4) : pp D w v i j = w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 := by
  unfold pp
  rw [equal_valuation_implies_eq w v c boolean_component_weight, map_mul, map_mul, map_pow, boolean_component_weight, boolean_component_weight,
    show c * c * w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 = w (derivative_ratio_valuation_dichotomy_main D (v i / v j)) ^ 7 * c ^ 2 by
      rw [sq, mul_comm]]
  exact mul_div_cancel_right₀ _ (pow_ne_zero _ hc)

theorem quotient_rule_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold derivative_ratio_valuation_dichotomy_main
  rw [h]
  field_simp
  ring

theorem implies_equal_valuations {F : Type} [Field F] {w : Valuation F Γ} {u : Fin 4 → F}
    (hO : all_sums_small w u) (k : Fin 4) : w (u k) = norm_sup w u := by
  obtain ⟨drop_first_var_aeval, -, transition_matrix_existence⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (u i)
  have hle : w (u k) ≤ norm_sup w u := Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h1 : w (u drop_first_var_aeval) = norm_sup w u := transition_matrix_existence.symm
  have h2 := hO drop_first_var_aeval k
  rw [Valuation.map_add_eq_of_lt_left w (h1 ▸ hlt), h1] at h2
  exact lt_irrefl _ h2

theorem from_valuation_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) (X : F)
    (hX : S.base_valuation (specific_cross_term D S.δ0 q0 u - X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 <
      max (pair_sup D S.base_valuation u) (S.base_valuation X ^ 7) ^ 2)
    (hH : S.base_valuation (specific_cross_term D S.δ0 q0 u) ^ 7 < pair_sup D S.base_valuation u ^ 2) :
    tau_normalization_condition u S (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, morphism_evaluation_at_points, hO⟩ := hS
  have hN : ∀ k, S.base_valuation (u k) = norm_sup S.base_valuation u := implies_equal_valuations hO
  have valuation_bound_submodule_2 : norm_sup S.base_valuation u ≠ 0 := by
    rw [← hN 0]
    exact (map_ne_zero S.base_valuation).2 (hu.ne 0)
  have hpp : ∀ i j, pp D S.base_valuation u i j = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 :=
    pp_equals_seventh_power D S.base_valuation u _ hN valuation_bound_submodule_2
  have fin_three_bound : ∀ (t : Fin 3) i j,
      pp D S.base_valuation (good_tuple_drop t u) i j = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (good_tuple_drop t u i / good_tuple_drop t u j)) ^ 7 :=
    fun t => pp_equals_seventh_power D S.base_valuation (good_tuple_drop t u) _ (fun k => hN _) valuation_bound_submodule_2
  have hx : ∀ k, u k / u 3 ≠ 0 := fun k => div_ne_zero (hu.ne k) (hu.ne 3)
  have hdiff : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i / u 3) - derivative_ratio_valuation_dichotomy_main D (u j / u 3) := by
    intro i j
    rw [← quotient_rule_valuation_inequality_chain_main D (hx i) (hx j)]
    congr 1
    field_simp [hu.ne i, hu.ne j, hu.ne 3]
  have h_inter_prop : derivative_ratio_valuation_dichotomy_main D (u 3 / u 3) = 0 := by
    rw [div_self (hu.ne 3)]
    simp [derivative_ratio_valuation_dichotomy_main]
  obtain ⟨M, hM⟩ : ∃ M, M = max (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))
      (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := ⟨_, rfl⟩
  have haM : ∀ k, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k <;> simp [hM, h_inter_prop]
  have hom : ∀ i j, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ M := fun i j => by
    rw [hdiff]
    exact (S.base_valuation.map_sub _ _).trans (max_le (haM i) (haM j))
  have h_poly_range : pair_sup D S.base_valuation u ≤ M ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    exact Finset.sup_le fun c _ => by
      rw [hpp]
      exact pow_le_pow_left₀ zero_le (hom _ _) 7
  have h_kronecker_delta_bound_2 : ∀ k, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 3)) ^ 7 ≤ pair_sup D S.base_valuation u := fun k => by
    rw [← hpp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
      (Finset.mem_univ (k, 3))
  have hMk : ∃ k, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 3)) = M := by
    rcases le_total (max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))
      (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with h | h
    · exact ⟨2, by rw [hM, max_eq_right h]⟩
    · rcases le_total (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) with h' | h'
      · exact ⟨1, by rw [hM, max_eq_left h, max_eq_right h']⟩
      · exact ⟨0, by rw [hM, max_eq_left h, max_eq_left h']⟩
  have pow_le_range : M ^ 7 ≤ pair_sup D S.base_valuation u := by
    obtain ⟨k, hk⟩ := hMk
    rw [← hk]
    exact h_kronecker_delta_bound_2 k
  have omega1_relation : M ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hu.coprime_quadruple_derivative_nonzero
    intro h0
    have h1 := hom i j
    rw [h0] at h1
    have h2 := (map_eq_zero S.base_valuation).1 (le_antisymm h1 zero_le)
    exact div_ne_zero hij (div_ne_zero (hu.ne i) (hu.ne j)) h2
  have h_max_pos : 0 < M := zero_lt_iff.2 omega1_relation
  have hsum : u 0 / u 3 + u 1 / u 3 + u 2 / u 3 = -1 := by
    have h := hu.eq
    simp only [Fin.sum_univ_four] at h
    field_simp [hu.ne 3]
    linear_combination h
  have hDs : D (u 0 / u 3) + D (u 1 / u 3) + D (u 2 / u 3) = 0 := by
    rw [← map_add, ← map_add, hsum]
    simp
  have hR : derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
      derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) * (u 0 / u 3 + 1) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (u 1 / u 3 + 1) +
        derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) * (u 2 / u 3 + 1) := by
    have e : ∀ k, derivative_ratio_valuation_dichotomy_main D (u k / u 3) * (u k / u 3) = D (u k / u 3) :=
      fun k => div_mul_cancel₀ _ (hx k)
    linear_combination -(e 0) - e 1 - e 2 - hDs
  have hη : ∀ k, S.base_valuation (u k / u 3 + 1) < 1 := fun k => by
    rw [show u k / u 3 + 1 = (u k + u 3) / u 3 by field_simp [hu.ne 3], map_div₀, hN 3]
    exact (div_lt_one₀ (zero_lt_iff.2 valuation_bound_submodule_2)).2 (hO k 3)
  have log_height_bound : ∀ k, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 3) * (u k / u 3 + 1)) < M := fun k => by
    rw [map_mul]
    calc _ ≤ M * S.base_valuation (u k / u 3 + 1) := by gcongr; exact haM k
      _ < M * 1 := mul_lt_mul_of_pos_left (hη     k) h_max_pos
      _ = M := mul_one M
  have h_intro_11 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) < M := by
    rw [hR]
    exact S.base_valuation.map_add_lt (S.base_valuation.map_add_lt (log_height_bound 0) (log_height_bound 1)) (log_height_bound 2)
  have h2 : S.base_valuation 2 < 1 := by
    have h := S.small
    simpa using h
  have two_dvd_m : ∀ y, S.base_valuation y ≤ M → S.base_valuation (2 * y) < M := fun y hy => by
    rw [map_mul]
    calc S.base_valuation 2 * S.base_valuation y ≤ S.base_valuation 2 * M := by gcongr
      _ < 1 * M := mul_lt_mul_of_pos_right h2               h_max_pos
      _ = M := one_mul M
  have hz : ∀ t, pair_sup D S.base_valuation u ≤ cross_pair_norm D S.base_valuation (good_tuple_drop t u) := fun t => not_lt.1 fun h => morphism_evaluation_at_points ⟨t, h⟩
  have key : ∀ y z : F, S.base_valuation y < M → S.base_valuation z < M →
      ¬ pair_sup D S.base_valuation u ≤ max (S.base_valuation y ^ 7) (S.base_valuation z ^ 7) := by
    intro y z hy hz' h
    have h7 := h.trans_lt (max_lt (pow_lt_pow_left₀ hy zero_le (by norm_num))
      (pow_lt_pow_left₀ hz' zero_le (by norm_num)))
    exact lt_irrefl _ (pow_le_range.trans_lt h7)
  have n0 : cross_pair_norm D S.base_valuation (good_tuple_drop 0 u) =
      max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [fin_three_bound, fin_three_bound]
    rfl
  have n1 : cross_pair_norm D S.base_valuation (good_tuple_drop 1 u) =
      max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2)) ^ 7) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [fin_three_bound, fin_three_bound]
    rfl
  have norm_of_two_eq_half : cross_pair_norm D S.base_valuation (good_tuple_drop 2 u) =
      max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) ^ 7) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [fin_three_bound, fin_three_bound]
    rfl
  have hc' : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = M := by
    by_contra kernel_nonzero_3
    have hlt := lt_of_le_of_ne (haM 2) kernel_nonzero_3
    refine key (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ?_ hlt (n0 ▸ hz 0)
    rw [show derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) = (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) -
      2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt h_intro_11 (two_dvd_m _ (haM 1))) hlt
  have ha' : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = M := by
    by_contra kernel_nonzero_3
    have hlt := lt_of_le_of_ne (haM 1) kernel_nonzero_3
    refine key (derivative_ratio_valuation_dichotomy_main D (u 0 / u 2)) (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ?_ hlt (n1 ▸ hz 1)
    rw [show derivative_ratio_valuation_dichotomy_main D (u 0 / u 2) = (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) -
      derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) - 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) by rw [hdiff]; ring]
    exact S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt h_intro_11 hlt) (two_dvd_m _ (haM 2))
  have ha0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) = M := by
    by_contra kernel_nonzero_3
    have hlt := lt_of_le_of_ne (haM 0) kernel_nonzero_3
    refine key (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) hlt ?_ (norm_of_two_eq_half ▸ hz 2)
    rw [show derivative_ratio_valuation_dichotomy_main D (u 2 / u 1) = (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) -
      derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) - 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) by rw [hdiff]; ring]
    exact S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt h_intro_11 hlt) (two_dvd_m _ (haM 1))
  have hac : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = M := by
    rw [show derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = -derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) +
      (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) by ring,
      S.base_valuation.map_add_eq_of_lt_left, S.base_valuation.map_neg, ha0]
    rw [S.base_valuation.map_neg, ha0]
    exact h_intro_11
  have hP : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = M ^ 2 := by
    rw [map_mul, ha', hc', sq]
  have h_iterate_le : S.base_valuation X ^ 7 ≤ pair_sup D S.base_valuation u := by
    by_contra hgt
    rw [not_le] at hgt
    rw [max_eq_right hgt.le, show (S.base_valuation X ^ 7) ^ 2 = (S.base_valuation X ^ 2) ^ 7 by
      rw [← pow_mul, ← pow_mul]] at hX
    have hE := lt_of_pow_lt_pow_left₀ 7 zero_le hX
    have h_apply_3 : S.base_valuation (specific_cross_term D S.δ0 q0 u) < S.base_valuation X ^ 2 := by
      refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans ?_)
      rw [show (S.base_valuation X ^ 2) ^ 7 = (S.base_valuation X ^ 7) ^ 2 by rw [← pow_mul, ← pow_mul]]
      exact pow_lt_pow_left₀ hgt zero_le two_ne_zero
    have hP' : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) < S.base_valuation X ^ 2 := by
      rw [hP]
      exact pow_lt_pow_left₀ (lt_of_pow_lt_pow_left₀ 7 zero_le (pow_le_range.trans_lt hgt)) zero_le
        two_ne_zero
    have h3 : S.base_valuation (X ^ 2) < S.base_valuation X ^ 2 := by
      rw [show X ^ 2 = specific_cross_term D S.δ0 q0 u - (specific_cross_term D S.δ0 q0 u - X ^ 2 -
        derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) by ring]
      exact S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt h_apply_3 hE) hP'
    rw [map_pow] at h3
    exact lt_irrefl _ h3
  have hmax : max (pair_sup D S.base_valuation u) (S.base_valuation X ^ 7) ≤ M ^ 7 := max_le h_poly_range (h_iterate_le.trans h_poly_range)
  have pow_swap_x : (M ^ 7) ^ 2 = (M ^ 2) ^ 7 := by rw [← pow_mul, ← pow_mul]
  have hE : S.base_valuation (specific_cross_term D S.δ0 q0 u - X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hX.trans_le ?_)
    rw [← pow_swap_x]
    exact pow_le_pow_left₀ zero_le hmax 2
  have h_coeff_vanishes_4 : S.base_valuation (specific_cross_term D S.δ0 q0 u) < M ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 7 zero_le (hH.trans_le ?_)
    rw [← pow_swap_x]
    exact pow_le_pow_left₀ zero_le h_poly_range 2
  have hY : S.base_valuation (X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) < M ^ 2 := by
    rw [show X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = specific_cross_term D S.δ0 q0 u -
      (specific_cross_term D S.δ0 q0 u - X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) -
      2 * (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) by ring]
    refine S.base_valuation.map_sub_lt (S.base_valuation.map_sub_lt h_coeff_vanishes_4 hE) ?_
    rw [map_mul, hP]
    exact mul_lt_of_lt_one_left (pow_pos h_max_pos 2) h2
  have hX2 : S.base_valuation X ^ 2 = M ^ 2 := by
    rw [← map_pow, ← hP]
    exact S.base_valuation.map_eq_of_sub_lt (by rw [hP]; exact hY)
  have as_ideal_in_x : S.base_valuation X = M :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hX2.ge)
  have imaginary_part_inequality : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 := fun h => omega1_relation (by rw [← ha', h, map_zero])
  have hτ : S.base_valuation (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = 1 := by
    rw [map_div₀, as_ideal_in_x, ha', div_self omega1_relation]
  refine ⟨imaginary_part_inequality, ?_, hτ, ?_⟩
  · rw [show derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) =
      -(X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) by
        field_simp
        ring, map_div₀, Valuation.map_neg, ha']
    exact (div_lt_iff₀ h_max_pos).2 (by rw [← sq]; exact hY)
  · have e : (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + 1) ^ 2 =
        (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) +
          ((X ^ 2 - derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 +
            2 * (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
      field_simp
      ring
    have h1 : S.base_valuation ((derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = 1 := by
      rw [map_div₀, hac, ha', div_self omega1_relation]
    have hsq : S.base_valuation ((X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + 1) ^ 2) = 1 := by
      rw [e, S.base_valuation.map_add_eq_of_lt_left, h1]
      rw [h1]
      refine S.base_valuation.map_add_lt ?_ ?_
      · rw [map_div₀, map_pow, ha']
        exact (div_lt_one₀ (pow_pos h_max_pos 2)).2 hY
      · rw [map_mul, hτ, mul_one]
        exact h2
    rw [map_pow] at hsq
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le (by rw [hsq, one_pow]))

theorem gamma_decomposition_valuation_inequality_chain_main {a : Γ} (ha : a ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ, a = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ∧
      log_cubed_bound a = r ∧ valuation_int_part a = -n := by
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  refine ⟨(ofLex (Multiplicative.toAdd b)).1, (ofLex (Multiplicative.toAdd b)).2, ?_, ?_, ?_⟩
  · rfl
  · simp [log_cubed_bound, ha]
  · simp [valuation_int_part, ha]

theorem gamma_order_characterization_valuation_inequality_chain_main (r s : ℝ) (n m : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) <
      ((Multiplicative.ofAdd (toLex (s, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔
      r < s ∨ r = s ∧ n < m := by
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem gamma_one_representation :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem gamma_one_integer_component_zero : valuation_int_part (1 : Γ) = 0 := by
  have h1 := gamma_one_representation
  rw [h1]; simp [valuation_int_part]

theorem gamma_integer_component_multiplicative {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨r, n, rfl, -, hn⟩ := gamma_decomposition_valuation_inequality_chain_main ha
  obtain ⟨s, m, rfl, -, hm⟩ := gamma_decomposition_valuation_inequality_chain_main hb
  rw [hn, hm, ← WithZero.coe_mul, ← ofAdd_add]
  have h : ((Multiplicative.ofAdd (toLex (r, n) + toLex (s, m)) :
      Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≠ 0 :=
    WithZero.coe_ne_zero
  simp only [valuation_int_part, h, dite_false, WithZero.unzero_coe, toAdd_ofAdd]
  show -(n + m) = -n + -m
  ring

theorem order_hom_pow {a : Γ} (ha : a ≠ 0) (k : ℕ) : valuation_int_part (a ^ k) = k * valuation_int_part a := by
  induction k with
  | zero => rw [pow_zero, gamma_one_integer_component_zero]; simp
  | succ k ih =>
    rw [pow_succ, gamma_integer_component_multiplicative (pow_ne_zero _ ha) ha, ih]
    push_cast; ring

theorem order_hom_max_one (x : Γ) (hx : log_cubed_bound x = 0) : valuation_int_part (max 1 x) = min 0 (valuation_int_part x) := by
  by_cases h0 : x = 0
  · subst h0; rw [max_eq_left zero_le, gamma_one_integer_component_zero]; simp [valuation_int_part]
  obtain ⟨r, n, rfl, hr, hn⟩ := gamma_decomposition_valuation_inequality_chain_main h0
  have hr0 : r = 0 := by rw [← hr, hx]
  subst hr0
  have h1 := gamma_one_representation
  rw [hn]
  rcases le_or_gt n 0 with quadratic_form_real_part_nonnegativity | quadratic_form_real_part_nonnegativity
  · have : ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤ 1 := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, quadratic_form_real_part_nonnegativity⟩
    rw [max_eq_left this, gamma_one_integer_component_zero]; omega
  · have : (1 : Γ) ≤
        ((Multiplicative.ofAdd (toLex ((0 : ℝ), n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
      rw [h1, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
      right; exact ⟨rfl, quadratic_form_real_part_nonnegativity.le⟩
    rw [max_eq_right this, ← hn]; omega

theorem valuation_strict_mono_on_vanishing {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ha0 : valuation_int_part a = 0) (corollary_Q : valuation_int_part b = 0)
    (h : a < b) : log_cubed_bound a < log_cubed_bound b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := gamma_decomposition_valuation_inequality_chain_main ha
  obtain ⟨s, m, rfl, hs, hm⟩ := gamma_decomposition_valuation_inequality_chain_main hb
  rw [gamma_order_characterization_valuation_inequality_chain_main] at h
  rw [hr, hs]
  rcases h with h | ⟨-, h⟩
  · exact h
  · omega

theorem valuation_lt_implies_order_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  obtain ⟨r, n, rfl, hr, hn⟩ := gamma_decomposition_valuation_inequality_chain_main ha
  obtain ⟨s, m, rfl, hs, hm⟩ := gamma_decomposition_valuation_inequality_chain_main hb
  rw [gamma_order_characterization_valuation_inequality_chain_main]; left; rwa [← hr, ← hs]

theorem valuation_one_maps_to_zero_valuation_inequality_chain_main : log_cubed_bound (1 : Γ) = 0 := by
  have h1 := gamma_one_representation
  rw [h1]; simp [log_cubed_bound]

theorem derivation_valuation_quotient_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem valuation_weight_equality_under_strict_lt {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {p : ℕ} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) {x y : F} (h : S.base_valuation (x - y) < S.base_valuation y) :
    S.w d x = S.w d y := by
  by_cases hxy : x - y = 0
  · rw [sub_eq_zero.mp hxy]
  have hy : y ≠ 0 := by
    intro hy; rw [hy, map_zero] at h; exact absurd h (not_lt.mpr zero_le)
  have h1 := valuation_strict_mono_on_vanishing ((S.base_valuation.ne_zero_iff).mpr hxy) ((S.base_valuation.ne_zero_iff).mpr hy)
    (S.valuation_int_zero _) (S.valuation_int_zero _) h
  rw [← S.size d (x - y), ← S.size d y] at h1
  have h2 := valuation_lt_implies_order_lt (((S.w d).ne_zero_iff).mpr hxy) (((S.w d).ne_zero_iff).mpr hy) h1
  have : x = y + (x - y) := by ring
  rw [this, Valuation.map_add_eq_of_lt_left _ h2]

theorem valuation_mul_bound_valuation_inequality_chain_main {F : Type} [Field F] (v : Valuation F Γ) {s x : F} {N α : Γ}
    (hs : v s < N) (hx : v x ≤ α) (hα : α ≠ 0) : v (s * x) < N * α := by
  rw [map_mul]
  calc v s * v x ≤ v s * α := mul_le_mul_right hx _
    _ < N * α := (mul_lt_mul_iff_left₀ (zero_lt_iff.mpr hα)).mpr hs

theorem order_hom_formula {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) (d : S.Dir) :
    valuation_int_part (pair_sup D (S.w d) u) = 7 * (valuation_int_part (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) + 2 * min 0 (valuation_int_part (S.w d τ))) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_poly_coeff_nonneg, hCA, hτ1, h_tau_bound_2⟩ := hτ
  have kernel_nonzero_3 := hu.ne
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have hN : ∀ j, S.base_valuation (u j) = norm_sup S.base_valuation u := by
    intro j
    apply le_antisymm (Finset.le_sup (f := fun i => S.base_valuation (u i)) (Finset.mem_univ j))
    obtain ⟨k, -, hk⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.base_valuation (u i))
    have hk' : norm_sup S.base_valuation u = S.base_valuation (u k) := hk
    by_contra hlt
    rw [not_le, hk] at hlt
    have := hO k j
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hk'] at this
    exact lt_irrefl _ this
  have hU : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    rw [← Valuation.map_neg (S.w d) (u 3)]
    apply valuation_weight_equality_under_strict_lt
    rw [Valuation.map_neg, sub_neg_eq_add, hN 3]
    exact hO i 3
  have h_det_nonzero : norm_sup (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hU i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hu3 : S.w d (u 3) ≠ 0 := ((S.w d).ne_zero_iff).mpr (kernel_nonzero_3 3)
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = fun i => derivative_ratio_valuation_dichotomy_main D (u i) := ⟨_, rfl⟩
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = E i - E j := fun i j => by
    rw [hE]; exact derivation_valuation_quotient_valuation_inequality_chain_main D (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  have he : ∀ i, u i * E i = D (u i) := fun i => by
    rw [hE]; simp only [derivative_ratio_valuation_dichotomy_main]; field_simp [kernel_nonzero_3 i]
  rw [hom] at h_poly_coeff_nonneg hCA
  rw [hom] at hCA
  rw [hom]
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rwa [Fin.sum_univ_four] at this
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    have := congrArg D hsum; simpa [map_add] using this
  have hrel : u 0 * (E 0 - E 3) + u 1 * (E 1 - E 3) + u 2 * (E 2 - E 3) = 0 := by
    linear_combination he 0 + he 1 + he 2 + he 3 + hD - E 3 * hsum
  set A := E 1 - E 3 with ha_def_2
  set B := E 0 - E 3 with b_def
  set C := E 2 - E 3 with h_c_def_3
  set α := S.base_valuation A with hα
  have hα0 : α ≠ 0 := (S.base_valuation.ne_zero_iff).mpr h_poly_coeff_nonneg
  have h_alpha_ne_zero : (0 : Γ) < α := zero_lt_iff.mpr hα0
  have theta_nonvanishing : S.base_valuation (u 3) ≠ 0 := (S.base_valuation.ne_zero_iff).mpr (kernel_nonzero_3 3)
  have hQ : S.base_valuation (τ ^ 2 * A) = α := by rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hP : S.base_valuation ((τ + 1) ^ 2 * A) = α := by rw [map_mul, map_pow, h_tau_bound_2, one_pow, one_mul]
  have h_result_3 : S.base_valuation (τ * A) = α := by rw [map_mul, hτ1, one_mul]
  have hC : S.base_valuation C = α := by
    rw [← hQ]; apply Valuation.map_eq_of_sub_lt; rw [hQ]; exact hCA
  have hB : S.base_valuation B ≤ α := by
    have e1 : u 0 * B = -(u 1 * A + u 2 * C) := by linear_combination hrel
    have e2 : S.base_valuation (u 0 * B) ≤ S.base_valuation (u 3) * α := by
      rw [e1, Valuation.map_neg]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hN 1, hN 3]
      · rw [map_mul, hN 2, hN 3, hC]
    rw [map_mul, hN 0, ← hN 3] at e2
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr theta_nonvanishing)).mp e2
  have h_d2_x_zero : ∀ x : F, S.base_valuation x ≤ α → S.base_valuation (2 * x) < α := fun x hx => by
    rw [map_mul]
    calc S.base_valuation 2 * S.base_valuation x ≤ S.base_valuation 2 * α := mul_le_mul_right hx _
      _ < α := mul_lt_of_lt_one_left h_alpha_ne_zero h2
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ i x, S.base_valuation x ≤ α → S.base_valuation ((u i + u 3) * x) < S.base_valuation (u 3) * α := fun i x hx =>
    valuation_mul_bound_valuation_inequality_chain_main _ (by rw [hN 3]; exact hO i 3) hx hα0
  have kronecker_delta_lt : S.base_valuation (B + A + C) < α := by
    have e1 : u 3 * (B + A + C) = (u 0 + u 3) * B + (u 1 + u 3) * A + (u 2 + u 3) * C := by
      linear_combination -hrel
    have e2 : S.base_valuation (u 3 * (B + A + C)) < S.base_valuation (u 3) * α := by
      rw [e1]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (aeval_homogeneous_scaling_span_integrality_transcendence 0 B hB) (aeval_homogeneous_scaling_span_integrality_transcendence 1 A le_rfl))
        (aeval_homogeneous_scaling_span_integrality_transcendence 2 C hC.le)
    rw [map_mul] at e2
    exact (mul_lt_mul_iff_right₀ (zero_lt_iff.mpr theta_nonvanishing)).mp e2
  have theta_diff_in_valuation_subring : S.w d C = S.w d (τ ^ 2 * A) := by
    apply valuation_weight_equality_under_strict_lt; rw [hQ]; exact hCA
  have auxiliary_expr_a23 : S.w d B = S.w d ((τ + 1) ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) B]
    apply valuation_weight_equality_under_strict_lt
    rw [hP, show -B - (τ + 1) ^ 2 * A = -(B + A + C) + (C - τ ^ 2 * A) + -(2 * (τ * A)) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ hCA) ?_
    · rw [Valuation.map_neg]; exact kronecker_delta_lt
    · rw [Valuation.map_neg]; exact h_d2_x_zero _ h_result_3.le
  have h_weight_eq_8 : S.w d (A - C) = S.w d ((τ + 1) ^ 2 * A) := by
    apply valuation_weight_equality_under_strict_lt
    rw [hP, show A - C - (τ + 1) ^ 2 * A = -(C - τ ^ 2 * A) + -(2 * (τ * A)) + -(2 * (τ ^ 2 * A))
      by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
    · rw [Valuation.map_neg]; exact hCA
    · rw [Valuation.map_neg]; exact h_d2_x_zero _ h_result_3.le
    · rw [Valuation.map_neg]; exact h_d2_x_zero _ hQ.le
  have weight_eq_scaled : S.w d (B - A) = S.w d (τ ^ 2 * A) := by
    rw [← Valuation.map_neg (S.w d) (B - A)]
    apply valuation_weight_equality_under_strict_lt
    rw [hQ, show -(B - A) - τ ^ 2 * A = -(B + A + C) + 2 * A + (C - τ ^ 2 * A) by ring]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ (h_d2_x_zero _ le_rfl)) hCA
    rw [Valuation.map_neg]; exact kronecker_delta_lt
  have weight_diff_eq : S.w d (B - C) = S.w d A := by
    rw [← Valuation.map_neg (S.w d) (B - C)]
    apply valuation_weight_equality_under_strict_lt
    rw [show -(B - C) - A = -(B + A + C) + 2 * C by ring]
    refine Valuation.map_add_lt _ ?_ (h_d2_x_zero _ hC.le)
    rw [Valuation.map_neg]; exact kronecker_delta_lt
  set M := max 1 (S.w d τ) with hM
  set T := M ^ 2 * S.w d A with hT
  have hM1 : 1 ≤ M := le_max_left _ _
  have A_j_is_valid_bound : S.w d A ≤ T := by
    calc S.w d A = 1 * S.w d A := (one_mul _).symm
      _ ≤ T := mul_le_mul_left (one_le_pow_of_one_le' hM1 2) _
  have bQ : S.w d (τ ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    exact mul_le_mul_left (pow_le_pow_left' (le_max_right _ _) 2) _
  have conditional_selector : S.w d ((τ + 1) ^ 2 * A) ≤ T := by
    rw [map_mul, map_pow]
    refine mul_le_mul_left (pow_le_pow_left' ?_ 2) _
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_max_right _ _) ?_)
    rw [map_one]; exact le_max_left _ _

  have indicator_divisor_bounds : S.w d (E 0 - E 1) ≤ T := by
    rw [show E 0 - E 1 = B - A by rw [b_def, ha_def_2]; ring, weight_eq_scaled]; exact bQ
  have h_in_lattice : S.w d (E 0 - E 2) ≤ T := by
    rw [show E 0 - E 2 = B - C by rw [b_def, h_c_def_3]; ring, weight_diff_eq]; exact A_j_is_valid_bound
  have h_product_set_component : S.w d (E 0 - E 3) ≤ T := auxiliary_expr_a23.le.trans conditional_selector
  have h_pow_le_7 : S.w d (E 1 - E 2) ≤ T := by
    rw [show E 1 - E 2 = A - C by rw [ha_def_2, h_c_def_3]; ring, h_weight_eq_8]; exact conditional_selector
  have h_lattice_component : S.w d (E 1 - E 3) ≤ T := A_j_is_valid_bound
  have h_binom_double_le : S.w d (E 2 - E 3) ≤ T := theta_diff_in_valuation_subring.le.trans bQ
  have weight_bound_via_dp_holds : S.w d (E 1 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact indicator_divisor_bounds
  have h_level11_struct : S.w d (E 2 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_in_lattice
  have h_val_diff_eq_m : S.w d (E 3 - E 0) ≤ T := by rw [Valuation.map_sub_swap]; exact h_product_set_component
  have level12_prop : S.w d (E 2 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact h_pow_le_7
  have h_v_diff_eq_m : S.w d (E 3 - E 1) ≤ T := by rw [Valuation.map_sub_swap]; exact h_lattice_component
  have h_is_coprime : S.w d (E 3 - E 2) ≤ T := by rw [Valuation.map_sub_swap]; exact h_binom_double_le
  have hV : ∀ i j, S.w d (E i - E j) ≤ T := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | (rw [sub_self, map_zero]; exact zero_le)
      | exact indicator_divisor_bounds | exact h_in_lattice | exact h_product_set_component | exact weight_bound_via_dp_holds | exact h_pow_le_7 | exact h_lattice_component
      | exact h_level11_struct | exact level12_prop | exact h_binom_double_le | exact h_val_diff_eq_m | exact h_v_diff_eq_m | exact h_is_coprime
  have hpp : ∀ i j, pp D (S.w d) u i j = S.w d (E i - E j) ^ 7 := by
    intro i j
    show S.w d (u i * u j * derivative_ratio_valuation_dichotomy_main D (u i / u j) ^ 7) / norm_sup (S.w d) u ^ 2 = _
    rw [map_mul, map_mul, map_pow, hU i, hU j, h_det_nonzero, hom, pow_two]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hu3 hu3)
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D (S.w d) u = T ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by rw [hpp]; exact pow_le_pow_left' (hV c.1 c.2) 7
    · rcases le_total (S.w d τ) 1 with h | h
      · have h_one_le_t_pow : T = S.w d (E 1 - E 3) := by
          show M ^ 2 * S.w d A = S.w d A
          rw [show M = 1 from max_eq_left h, one_pow, one_mul]
        rw [h_one_le_t_pow, ← hpp 1 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (1, 3))
      · have h_one_le_t_pow : T = S.w d (E 2 - E 3) := by
          show M ^ 2 * S.w d A = S.w d C
          rw [show M = S.w d τ from max_eq_right h, theta_diff_in_valuation_subring, map_mul, map_pow]
        rw [h_one_le_t_pow, ← hpp 2 3]
        exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
          (Finset.mem_univ (2, 3))
  have omega1_relation : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hM1)
  have pair_fst : S.w d A ≠ 0 := ((S.w d).ne_zero_iff).mpr h_poly_coeff_nonneg
  have valuation_subring_integral_2 : T ≠ 0 := mul_ne_zero (pow_ne_zero 2 omega1_relation) pair_fst
  have hlg : log_cubed_bound (S.w d τ) = 0 := by rw [S.size d τ, hτ1, valuation_one_maps_to_zero_valuation_inequality_chain_main]
  rw [hep, order_hom_pow valuation_subring_integral_2 7, hT, gamma_integer_component_multiplicative (pow_ne_zero 2 omega1_relation) pair_fst,
    order_hom_pow omega1_relation 2, hM, order_hom_max_one _ hlg]
  push_cast
  ring

theorem gamma_surjection_from_real_int {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem of_real_int_pair_valuation_inequality_chain_main_2 (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [log_cubed_bound]

theorem of_real_int_pair_valuation_inequality_chain_main_3 (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [valuation_int_part]

theorem gamma_mul_of_real_int_pairs (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem order_hom_mul {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : valuation_int_part (γ * η) = valuation_int_part γ + valuation_int_part η := by
  obtain ⟨r, n, rfl⟩ := gamma_surjection_from_real_int hγ
  obtain ⟨r', n', rfl⟩ := gamma_surjection_from_real_int hη
  rw [gamma_mul_of_real_int_pairs, of_real_int_pair_valuation_inequality_chain_main_3, of_real_int_pair_valuation_inequality_chain_main_3, of_real_int_pair_valuation_inequality_chain_main_3]
  ring

theorem valuation_mul_valuation_inequality_chain_main {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : log_cubed_bound (γ * η) = log_cubed_bound γ + log_cubed_bound η := by
  obtain ⟨r, n, rfl⟩ := gamma_surjection_from_real_int hγ
  obtain ⟨r', n', rfl⟩ := gamma_surjection_from_real_int hη
  rw [gamma_mul_of_real_int_pairs, of_real_int_pair_valuation_inequality_chain_main_2, of_real_int_pair_valuation_inequality_chain_main_2, of_real_int_pair_valuation_inequality_chain_main_2]

theorem order_anti_on_equal_valuation {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : log_cubed_bound γ = log_cubed_bound η) :
    γ ≤ η ↔ valuation_int_part η ≤ valuation_int_part γ := by
  obtain ⟨r, n, rfl⟩ := gamma_surjection_from_real_int hγ
  obtain ⟨r', n', rfl⟩ := gamma_surjection_from_real_int hη
  rw [of_real_int_pair_valuation_inequality_chain_main_2, of_real_int_pair_valuation_inequality_chain_main_2] at h
  subst h
  rw [of_real_int_pair_valuation_inequality_chain_main_3, of_real_int_pair_valuation_inequality_chain_main_3, WithZero.coe_le_coe, Multiplicative.ofAdd_le,
    Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem valuation_strict_order_from_lt {γ η : Γ} (hη : η ≠ 0) (h : log_cubed_bound γ < log_cubed_bound η) : γ < η := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact pos_iff_ne_zero.2 hη
  obtain ⟨r, n, rfl⟩ := gamma_surjection_from_real_int hγ
  obtain ⟨r', n', rfl⟩ := gamma_surjection_from_real_int hη
  rw [of_real_int_pair_valuation_inequality_chain_main_2, of_real_int_pair_valuation_inequality_chain_main_2] at h
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl h

theorem valuation_and_degree_of_one : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  have h : (1 : Γ) =
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
  rw [h, of_real_int_pair_valuation_inequality_chain_main_2, of_real_int_pair_valuation_inequality_chain_main_3]
  simp

theorem valuation_monotone_valuation_inequality_chain_main {γ η : Γ} (hγ : γ ≠ 0) (h : γ ≤ η) : log_cubed_bound γ ≤ log_cubed_bound η := by
  by_contra hlt
  exact absurd h (not_le.mpr (valuation_strict_order_from_lt hγ (lt_of_not_ge hlt)))

theorem valuation_inv_valuation_inequality_chain_main {γ : Γ} (h : γ ≠ 0) : log_cubed_bound γ⁻¹ = -log_cubed_bound γ := by
  have e := valuation_mul_valuation_inequality_chain_main h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, valuation_and_degree_of_one.1] at e
  linarith

theorem degree_pow_valuation_inequality_chain_main {γ : Γ} (h : γ ≠ 0) (n : ℕ) : valuation_int_part (γ ^ n) = n * valuation_int_part γ := by
  induction n with
  | zero => simp [valuation_and_degree_of_one.2]
  | succ n ih =>
    rw [pow_succ, order_hom_mul (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem valuation_max_valuation_inequality_chain_main {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (max a b) = max (log_cubed_bound a) (log_cubed_bound b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (valuation_monotone_valuation_inequality_chain_main ha h)]
  · rw [max_eq_left h, max_eq_left (valuation_monotone_valuation_inequality_chain_main hb h)]


def same_valuation_and_zero (a b : Γ) : Prop := (a = 0 ↔ b = 0) ∧ log_cubed_bound a = log_cubed_bound b

theorem same_valuation_mul_valuation_inequality_chain_main {a a' b b' : Γ} (ha : same_valuation_and_zero a a')
    (hb : same_valuation_and_zero b b') : same_valuation_and_zero (a * b) (a' * b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [same_valuation_and_zero, h0, e]
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    simp [same_valuation_and_zero, h1, e]
  have k_nonneg : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_coeff_eq_9 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨by simp [h0, h1, k_nonneg, h_coeff_eq_9], ?_⟩
  rw [valuation_mul_valuation_inequality_chain_main h0 h1, valuation_mul_valuation_inequality_chain_main k_nonneg h_coeff_eq_9, ha.2, hb.2]

theorem same_valuation_inv_valuation_inequality_chain_main {a a' : Γ} (ha : same_valuation_and_zero a a') :
    same_valuation_and_zero a⁻¹ a'⁻¹ := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    simp [same_valuation_and_zero, h0, e]
  have k_nonneg : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  refine ⟨by simp [h0, k_nonneg], ?_⟩
  rw [valuation_inv_valuation_inequality_chain_main h0, valuation_inv_valuation_inequality_chain_main k_nonneg, ha.2]

theorem same_valuation_div_valuation_inequality_chain_main {a a' b b' : Γ} (ha : same_valuation_and_zero a a')
    (hb : same_valuation_and_zero b b') : same_valuation_and_zero (a / b) (a' / b') := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact same_valuation_mul_valuation_inequality_chain_main ha (same_valuation_inv_valuation_inequality_chain_main hb)

theorem same_valuation_pow_valuation_inequality_chain_main {a a' : Γ} (ha : same_valuation_and_zero a a') (n : ℕ) :
    same_valuation_and_zero (a ^ n) (a' ^ n) := by
  induction n with
  | zero => exact ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact same_valuation_mul_valuation_inequality_chain_main ih ha

theorem same_valuation_max_valuation_inequality_chain_main {a a' b b' : Γ} (ha : same_valuation_and_zero a a')
    (hb : same_valuation_and_zero b b') : same_valuation_and_zero (max a b) (max a' b') := by
  by_cases h0 : a = 0
  · have e : a' = 0 := ha.1.1 h0
    rw [h0, e, max_eq_right zero_le, max_eq_right zero_le]
    exact hb
  by_cases h1 : b = 0
  · have e : b' = 0 := hb.1.1 h1
    rw [h1, e, max_eq_left zero_le, max_eq_left zero_le]
    exact ha
  have k_nonneg : a' ≠ 0 := fun h => h0 (ha.1.2 h)
  have h_coeff_eq_9 : b' ≠ 0 := fun h => h1 (hb.1.2 h)
  refine ⟨⟨fun h => absurd h ?_, fun h => absurd h ?_⟩, ?_⟩
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _))
  · exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 k_nonneg) (le_max_left _ _))
  · rw [valuation_max_valuation_inequality_chain_main h0 h1, valuation_max_valuation_inequality_chain_main k_nonneg h_coeff_eq_9, ha.2, hb.2]

theorem same_valuation_finset_sup_valuation_inequality_chain_main {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, same_valuation_and_zero (f i) (g i)) : same_valuation_and_zero (s.sup f) (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact same_valuation_max_valuation_inequality_chain_main (h i) ih

theorem derivation_w_same_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) : same_valuation_and_zero (S.w d g) (S.base_valuation g) :=
  ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩

theorem derivation_same_valuation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    same_valuation_and_zero (norm_sup (S.w d) v) (norm_sup S.base_valuation v) :=
  same_valuation_finset_sup_valuation_inequality_chain_main _ _ _ fun i => derivation_w_same_valuation S d (v i)

theorem derivation_same_valuation_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (v : Fin 4 → F) :
    same_valuation_and_zero (pair_sup D (S.w d) v) (pair_sup D S.base_valuation v) :=
  same_valuation_finset_sup_valuation_inequality_chain_main _ _ _ fun _ =>
    same_valuation_div_valuation_inequality_chain_main (derivation_w_same_valuation S d _)
      (same_valuation_pow_valuation_inequality_chain_main (derivation_same_valuation S d v) 2)

theorem derivation_valuation_ratio_bound_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (δ : F → F) (v : Fin 4 → F) :
    same_valuation_and_zero (product_weight D (S.w d) δ v)
      (S.base_valuation ((∏ i, v i) * delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / norm_sup S.base_valuation v ^ 4) :=
  same_valuation_div_valuation_inequality_chain_main (derivation_w_same_valuation S d _)
    (same_valuation_pow_valuation_inequality_chain_main (derivation_same_valuation S d v) 4)

theorem max_pow_valuation_bound {a a0 b index_three : Γ} (ha : same_valuation_and_zero a a0)
    (hb : same_valuation_and_zero b index_three) (hba : index_three ≤ a0) (ha0 : a0 ≠ 0) :
    valuation_int_part (max a b ^ 14) ≤ 14 * valuation_int_part a := by
  have ha' : a ≠ 0 := fun h => ha0 (ha.1.1 h)
  rcases le_total b a with h | h
  · rw [max_eq_left h, degree_pow_valuation_inequality_chain_main ha']
    norm_num
  · have hb' : b ≠ 0 := by
      rintro rfl
      exact ha' (le_antisymm h zero_le)
    have corollary_Q : index_three ≠ 0 := fun h' => hb' (hb.1.2 h')
    have h1 : log_cubed_bound b ≤ log_cubed_bound a := by
      rw [hb.2, ha.2]
      exact valuation_monotone_valuation_inequality_chain_main corollary_Q hba
    have h2 : log_cubed_bound a ≤ log_cubed_bound b := valuation_monotone_valuation_inequality_chain_main ha' h
    have h3 := (order_anti_on_equal_valuation ha' hb' (le_antisymm h2 h1)).1 h
    rw [max_eq_right h, degree_pow_valuation_inequality_chain_main hb']
    push_cast
    omega


theorem derivation_approximation_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ' g h) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) := by
  have h_9 : (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).1 h2
  have hx : w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hg))]
    exact hc g
  have hy : w ((δ' h - δ h - φ * D h) / h) ≤ w 2 := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hh))]
    exact hc h
  have he : delta_symbol_half D δ' g h = delta_symbol_half D δ g h + ((δ' g - δ g - φ * D g) / g * derivative_ratio_valuation_dichotomy_main D h -
      (δ' h - δ h - φ * D h) / h * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  have hb : w (((δ' g - δ g - φ * D g) / g * derivative_ratio_valuation_dichotomy_main D h -
      (δ' h - δ h - φ * D h) / h * derivative_ratio_valuation_dichotomy_main D g) / 2) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.2 h2)]
    refine le_trans (Valuation.map_sub _ _ _) ?_
    rw [map_mul, map_mul]
    refine max_le ?_ ?_
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hx _) (mul_le_mul_right (le_max_right _ _) _)
    · rw [mul_comm (max _ _)]
      exact le_trans (mul_le_mul_left hy _) (mul_le_mul_right (le_max_left _ _) _)
  rw [he]
  exact le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl hb)

theorem product_over_power_bound {a b Q N : Γ} (ha : a ≤ N) (hb : b ≤ N) (hN : N ≠ 0) :
    a * b * Q / N ^ 4 ≤ Q / N ^ 2 := by
  calc a * b * Q / N ^ 4 ≤ N * N * Q / N ^ 4 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_left (mul_le_mul_left (mul_le_mul' ha hb) Q) _
    _ = Q / N ^ 2 := by
        rw [← sq, show N ^ 4 = N ^ 2 * N ^ 2 by rw [← pow_add],
          mul_div_mul_left _ _ (pow_ne_zero 2 hN)]

theorem monotone_power_ratio {a x y N : Γ} (h : x ≤ y) : a * x ^ 7 / N ≤ a * y ^ 7 / N := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left' h 7) a) _

theorem valuation_product_perm_invariant {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have e : u i = (u ∘ σ) (σ.symm i) := by simp
    rw [e]
    exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem permuted_derivation_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 ≠ 0)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (σ : Equiv.Perm (Fin 4)) (hk : product_weight D w δ (u ∘ σ) ≤ pair_sup D w u) :
    w ((∏ i, (u ∘ σ) i) * delta_symbol_half D δ' ((u ∘ σ) 1 / (u ∘ σ) 3) ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) /
      norm_sup w (u ∘ σ) ^ 4 ≤ pair_sup D w u := by
  set v := u ∘ σ with boolean_component_weight
  have cons_le_sum_pairs : ∀ i, v i ≠ 0 := fun i => kernel_nonzero_3 (σ i)
  have hle : ∀ i, w (v i) ≤ norm_sup w v := fun i =>
    Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ i)
  have hN : norm_sup w v ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (cons_le_sum_pairs 0))) (hle 0))
  have hpp : ∀ i j, pp D w v i j ≤ pair_sup D w u := fun i j => by
    show w (v i * v j * derivative_ratio_valuation_dichotomy_main D (v i / v j) ^ 7) / norm_sup w v ^ 2 ≤ _
    rw [boolean_component_weight, valuation_product_perm_invariant]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ i, σ j))
  have j_eq_j_prime := derivation_approximation_valuation_bound D w δ δ' φ h2 hc (div_ne_zero (cons_le_sum_pairs 1) (cons_le_sum_pairs 3))
    (div_ne_zero (cons_le_sum_pairs 2) (cons_le_sum_pairs 3))
  have hom : ∀ i, w (∏ i, v i) * w (derivative_ratio_valuation_dichotomy_main D (v i / v 3)) ^ 7 / norm_sup w v ^ 4 ≤ pp D w v i 3 →
      w (∏ i, v i) * w (derivative_ratio_valuation_dichotomy_main D (v i / v 3)) ^ 7 / norm_sup w v ^ 4 ≤ pair_sup D w u :=
    fun i h => le_trans h (hpp i 3)
  rw [map_mul, map_pow]
  rcases le_max_iff.1 j_eq_j_prime with h | h
  · refine le_trans (monotone_power_ratio h) (le_trans (le_of_eq ?_) hk)
    show _ = w ((∏ i, v i) * delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3) ^ 7) / norm_sup w v ^ 4
    rw [map_mul, map_pow]
  rcases le_max_iff.1 h with h | h
  · refine le_trans (monotone_power_ratio h) (hom 1 ?_)
    show _ ≤ w (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7) / norm_sup w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / norm_sup w v ^ 4
        = w (v 0) * w (v 2) * (w (v 1) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7) / norm_sup w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := product_over_power_bound (hle 0) (hle 2) hN
  · refine le_trans (monotone_power_ratio h) (hom 2 ?_)
    show _ ≤ w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7) / norm_sup w v ^ 2
    simp only [Fin.prod_univ_four, map_mul, map_pow]
    calc w (v 0) * w (v 1) * w (v 2) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7 / norm_sup w v ^ 4
        = w (v 0) * w (v 1) * (w (v 2) * w (v 3) * w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) ^ 7) / norm_sup w v ^ 4 := by
          congr 1
          ac_rfl
      _ ≤ _ := product_over_power_bound (hle 0) (hle 1) hN

theorem nonzero_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) : pair_sup D w u ≠ 0 := by
  obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
  have hq : u i / u j ≠ 0 := div_ne_zero (hu.ne i) (hu.ne j)
  have hN : norm_sup w u ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (hu.ne 0)))
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 0)))
  have hp : pp D w u i j ≠ 0 := by
    refine div_ne_zero ?_ (pow_ne_zero _ hN)
    rw [Valuation.ne_zero_iff]
    exact mul_ne_zero (mul_ne_zero (hu.ne i) (hu.ne j)) (pow_ne_zero _ (div_ne_zero h hq))
  exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 hp)
    (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))))


theorem bound_by_valuation {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir)
    (hd : ¬ exists_small_pair D (S.w d) u) :
    ratio_mod_p u S d ≤ 14 * valuation_int_part (pair_sup D (S.w d) u) := by
  have hu : sub_equiv_inductive D u := hS.2.1
  obtain ⟨φ, hφ⟩ := S.compat d
  have h_9 : (2 : F) ≠ 0 := by
    have e := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at e
  have h2 : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h_9
  have hc : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := by
    intro g
    simpa using hφ g
  show valuation_int_part (total_rank_sum D (S.w d) (S.δ d) u) ≤ _
  rw [bounded_height_framework.valuation_dichotomy_main.total_rank_sum, dif_neg hd]
  refine max_pow_valuation_bound (derivation_same_valuation_2 S d u)
    (same_valuation_finset_sup_valuation_inequality_chain_main _ _ _ fun k => derivation_valuation_ratio_bound_valuation_inequality_chain_main S d (S.δ d) (u ∘ Equiv.swap 0 k))
    (Finset.sup_le fun k _ => permuted_derivation_ratio_bound D S.base_valuation S.δ0 (S.δ d) φ h2 hc u hu.ne
      (Equiv.swap 0 k) (le_trans ?_ left_kernel_of_one_minus_eps)) (nonzero_valuation_inequality_chain_main D S.base_valuation u hu)
  exact Finset.le_sup (f := fun k => product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ k)

namespace log_valuation_height_properties

theorem log_lt_of_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff]
  exact Or.inl hl

theorem equal_log_lt_implies_log_lt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = valuation_int_part γ')
    (hlt : γ < γ') : log_cubed_bound γ < log_cubed_bound γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe] at ho ⊢
  rw [WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, Prod.Lex.lt_iff] at hlt
  rcases hlt with hl | ⟨_, h2⟩
  · exact hl
  · omega

theorem log_mul_additive_log_valuation_height_properties {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe,
    toAdd_mul]
  rfl

theorem valuation_strict_lt_product {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y z : F} (h : S.base_valuation x < S.base_valuation y) (hz : z ≠ 0)
    (norm_nonneg_z : log_cubed_bound (S.w d z) = 0) :
    S.w d x < S.w d (y * z) := by
  by_cases hx : x = 0
  · subst hx
    have hy : y ≠ 0 := by
      rintro rfl
      exact lt_irrefl _ h
    rw [map_zero, map_mul]
    exact zero_lt_iff.mpr (mul_ne_zero ((S.w d).ne_zero_iff.mpr hy) ((S.w d).ne_zero_iff.mpr hz))
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [map_zero] at h
      exact not_lt_zero h
    have h_directed : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
    have h_extra_28 : S.w d z ≠ 0 := (S.w d).ne_zero_iff.mpr hz
    apply log_lt_of_lt ((S.w d).ne_zero_iff.mpr hx)
      (by rw [map_mul]; exact mul_ne_zero h_directed h_extra_28)
    rw [map_mul, log_mul_additive_log_valuation_height_properties h_directed h_extra_28, norm_nonneg_z, add_zero, S.size, S.size]
    exact equal_log_lt_implies_log_lt ((S.base_valuation).ne_zero_iff.mpr hx) ((S.base_valuation).ne_zero_iff.mpr hy)
      (by rw [S.valuation_int_zero, S.valuation_int_zero]) h

theorem lt_one_iff_log_characterization (γ : Γ) (h : γ ≠ 0) : γ < 1 ↔ log_cubed_bound γ < 0 ∨ (log_cubed_bound γ = 0 ∧ 0 < valuation_int_part γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  have h1 : ((x : Γ) < 1) ↔ x < 1 := by
    rw [← WithZero.coe_one, WithZero.coe_lt_coe]
  rw [h1]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  rw [← Multiplicative.toAdd_lt, toAdd_one, Prod.Lex.lt_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, neg_pos]

theorem equal_valuation_under_orthogonality {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} (hO : all_sums_small S.base_valuation u) (i : Fin 4) :
    S.base_valuation (u i) = norm_sup S.base_valuation u := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.base_valuation (u k))
  have hm' : norm_sup S.base_valuation u = S.base_valuation (u m) := hm
  apply le_antisymm (Finset.le_sup (f := fun k => S.base_valuation (u k)) (Finset.mem_univ i))
  by_contra hle
  have hlt : S.base_valuation (u i) < S.base_valuation (u m) := hm ▸ not_le.mp hle
  have h := hO i m
  rw [S.base_valuation.map_add_eq_of_lt_right hlt, hm'] at h
  exact lt_irrefl _ h

theorem ratio_nonzero_and_negative_log {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} (hu : sub_equiv_inductive D u) (hO : all_sums_small S.base_valuation u)
    (i j k : Fin 4) :
    (u i + u j) / u k ≠ 0 ∧ log_cubed_bound (S.base_valuation ((u i + u j) / u k)) < 0 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : u i + u j ≠ 0 := by
    by_cases hij : i = j
    · subst hij
      rw [← two_mul]
      exact mul_ne_zero two_ne_zero (hu.ne i)
    · exact hu.off i j hij
  have kernel_nonzero_3 : (u i + u j) / u k ≠ 0 := div_ne_zero hs (hu.ne k)
  refine ⟨kernel_nonzero_3, ?_⟩
  have hk : 0 < S.base_valuation (u k) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hu.ne k))
  have h3 : S.base_valuation ((u i + u j) / u k) < 1 := by
    rw [map_div₀, div_lt_one₀ hk, equal_valuation_under_orthogonality hO k]
    exact hO i j
  rcases (lt_one_iff_log_characterization _ ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3)).mp h3 with h | h
  · exact h
  · exact absurd h.2 (by rw [S.valuation_int_zero]; exact lt_irrefl 0)

theorem valuation_ratio_and_sum_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) (d : S.Dir) (i j : Fin 4) :
    S.w d (u i / u j) = 1 ∧ log_cubed_bound (S.w d ((u i + u j) / u 3)) < 0 := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  refine ⟨?_, ?_⟩
  · obtain ⟨kernel_nonzero_3, hlg⟩ := ratio_nonzero_and_negative_log hu hO i j j
    have h1 : S.w d ((u i + u j) / u j) < 1 := by
      refine (lt_one_iff_log_characterization _ ((Valuation.ne_zero_iff _).mpr kernel_nonzero_3)).mpr (Or.inl ?_)
      rw [S.size]
      exact hlg
    have he : (u i + u j) / u j = u i / u j + 1 := by
      rw [add_div, div_self (hu.ne j)]
    rw [he, ← (S.w d).map_one] at h1
    have h2 := Valuation.map_sub_eq_of_lt_right (S.w d) h1
    rwa [add_sub_cancel_right, (S.w d).map_one] at h2
  · rw [S.size]
    exact (ratio_nonzero_and_negative_log hu hO i j 3).2

theorem height_of_lex_multiplicative (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 := by
  simp [log_cubed_bound]

theorem height_mul_log_valuation_height_properties {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul, height_of_lex_multiplicative, height_of_lex_multiplicative, height_of_lex_multiplicative,
    toAdd_mul, ofLex_add, Prod.fst_add]

theorem height_pow_log_valuation_height_properties {a : Γ} (ha : a ≠ 0) (n : ℕ) : log_cubed_bound (a ^ n) = n * log_cubed_bound a := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul,
      show (1 : Γ) = ((1 : Multiplicative (ℝ ×ₗ ℤ)) : Γ) from rfl, height_of_lex_multiplicative]
    rfl
  | succ n ih =>
    rw [pow_succ, height_mul_log_valuation_height_properties (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem height_monotone_log_valuation_height_properties {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : a ≤ b) :
    log_cubed_bound a ≤ log_cubed_bound b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [height_of_lex_multiplicative, height_of_lex_multiplicative]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem valuation_quotient_sub {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem valuation_deriv_of_unit_val {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) {x : F} (h1 : w x = 1) :
    w (D x) = w (derivative_ratio_valuation_dichotomy_main D x) := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_div₀, h1, div_one]

theorem pp_equals_val_deriv_pow_seven {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (u : Fin 4 → F) {c : Γ} (hc : c ≠ 0)
    (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
  have hn : norm_sup w u = c := by
    unfold norm_sup
    simp only [h]
    exact Finset.sup_const Finset.univ_nonempty c
  unfold pp
  rw [map_mul, map_mul, map_pow, h, h, hn, sq, mul_comm (c * c)]
  exact mul_div_cancel_right₀ _ (mul_ne_zero hc hc)

theorem valuation_formula {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) :
    pair_sup D S.base_valuation u = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ∧ ∀ d, pair_sup D (S.w d) u ≠ 0 ∧
      log_cubed_bound (pair_sup D (S.w d) u) = 7 * log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
  have hS' := hS
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS'
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.base_valuation (u i))
  have h_not_in_ideal : norm_sup S.base_valuation u = S.base_valuation (u i0) := by
    unfold norm_sup
    exact kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hw : ∀ i, S.base_valuation (u i) = S.base_valuation (u i0) := by
    intro i
    have hlt : S.base_valuation (u i + u i0) < S.base_valuation (-u i0) := by
      rw [Valuation.map_neg, ← h_not_in_ideal]
      exact hO i i0
    have e : u i = -u i0 + (u i + u i0) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ hlt, Valuation.map_neg]
  have h0 : S.base_valuation (u i0) ≠ 0 := (_root_.map_ne_zero _).mpr (kernel_nonzero_3 i0)
  have hq : ∀ i, S.base_valuation (u i / u 3) = 1 := fun i => by rw [map_div₀, hw i, hw 3, div_self h0]
  have h_kronecker_zero_2 := pp_equals_val_deriv_pow_seven D S.base_valuation u h0 hw
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i / u 3) - derivative_ratio_valuation_dichotomy_main D (u j / u 3) := by
    intro i j
    rw [← valuation_quotient_sub D (div_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 3)) (div_ne_zero (kernel_nonzero_3 j) (kernel_nonzero_3 3))]
    congr 1
    exact (div_div_div_cancel_right₀ (kernel_nonzero_3 3) _ _).symm
  obtain ⟨ha0, hlt, hτ1, -⟩ := hτ
  have hypotheses_imply_all_satisfying : S.base_valuation (τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [map_mul, map_pow, hτ1, one_pow, one_mul]
  have hc : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have e : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
        τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rwa [hypotheses_imply_all_satisfying]), hypotheses_imply_all_satisfying]
  have h3 : derivative_ratio_valuation_dichotomy_main D (u 3 / u 3) = 0 := by
    rw [div_self (kernel_nonzero_3 3)]
    unfold derivative_ratio_valuation_dichotomy_main
    simp
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have e := hu.eq
    rw [Fin.sum_univ_four] at e
    have h_g3_fixed := kernel_nonzero_3 3
    field_simp
    linear_combination e
  have hw0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have scaled_product_param : D (-(u 1 / u 3) - u 2 / u 3 - 1) = -D (u 1 / u 3) - D (u 2 / u 3) := by
      rw [map_sub D, map_sub D, map_neg D, Derivation.map_one_eq_zero, sub_zero]
    rw [← valuation_deriv_of_unit_val D S.base_valuation (hq 0), hsum, scaled_product_param]
    calc S.base_valuation (-D (u 1 / u 3) - D (u 2 / u 3))
        ≤ max (S.base_valuation (-D (u 1 / u 3))) (S.base_valuation (D (u 2 / u 3))) := Valuation.map_sub _ _ _
      _ = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
        rw [Valuation.map_neg, valuation_deriv_of_unit_val D S.base_valuation (hq 1),
          valuation_deriv_of_unit_val D S.base_valuation (hq 2), hc, max_self]
  have hk : ∀ k, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · exact hw0
    · exact le_rfl
    · exact hc.le
    · show S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 3 / u 3)) ≤ _
      rw [h3, map_zero]
      exact zero_le
  have hb : ∀ i j, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    intro i j
    rw [hom]
    exact (Valuation.map_sub _ _ _).trans (max_le (hk i) (hk j))
  have h_pow_pos_2 : pair_sup D S.base_valuation u = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
    unfold pair_sup
    apply le_antisymm
    · exact Finset.sup_le fun c _ => by
        show pp D S.base_valuation u c.1 c.2 ≤ _
        rw [h_kronecker_zero_2]
        exact pow_le_pow_left' (hb _ _) 7
    · rw [← h_kronecker_zero_2 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D S.base_valuation u c.1 c.2)
        (Finset.mem_univ (1, 3))
  refine ⟨h_pow_pos_2, fun d => ?_⟩
  have term_fmmkwo : S.w d (u 3) ≠ 0 := (_root_.map_ne_zero _).mpr (kernel_nonzero_3 3)
  have boolean_component_weight : ∀ i, S.w d (u i) = S.w d (u 3) := fun i => by
    have e := (valuation_ratio_and_sum_bound hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq term_fmmkwo] at e
    exact e
  have h_diag_zero := pp_equals_val_deriv_pow_seven D (S.w d) u term_fmmkwo boolean_component_weight
  have h_coord_nonzero : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have hle : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ≤ pair_sup D (S.w d) u := by
    rw [← h_diag_zero 1 3]
    unfold pair_sup
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
      (Finset.mem_univ (1, 3))
  have s_w_pow_ne_zero : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ≠ 0 := pow_ne_zero 7 h_coord_nonzero
  have h_poly_range_ne_zero : pair_sup D (S.w d) u ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr s_w_pow_ne_zero) hle)
  refine ⟨h_poly_range_ne_zero, ?_⟩
  obtain ⟨c, -, cq_ne_zero⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D (S.w d) u c.1 c.2)
  have poly_range_eq_2 : pair_sup D (S.w d) u = S.w d (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ^ 7 := by
    rw [← h_diag_zero]
    exact cq_ne_zero
  have h_eq_bound : S.w d (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ≠ 0 := fun h =>
    h_poly_range_ne_zero (by rw [poly_range_eq_2, h, zero_pow (by norm_num)])
  have hm0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ≠ 0 :=
    (_root_.map_ne_zero _).mpr ((_root_.map_ne_zero (S.w d)).mp h_eq_bound)
  have h_a_zero : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have h1 : log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2))) ≤ log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [S.size, S.size]
    exact height_monotone_log_valuation_height_properties hm0 h_a_zero (hb _ _)
  have h2 : log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) ≤ log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ^ 7) := by
    rw [← poly_range_eq_2]
    exact height_monotone_log_valuation_height_properties s_w_pow_ne_zero h_poly_range_ne_zero hle
  rw [height_pow_log_valuation_height_properties h_coord_nonzero, height_pow_log_valuation_height_properties h_eq_bound] at h2
  rw [poly_range_eq_2, height_pow_log_valuation_height_properties h_eq_bound]
  push_cast at h2 ⊢
  linarith

theorem height_of_lex_multiplicative_v2 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [log_cubed_bound]

theorem height_mul_v2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_mul, height_of_lex_multiplicative_v2, height_of_lex_multiplicative_v2, height_of_lex_multiplicative_v2,
    toAdd_mul]
  rfl

theorem height_div_log_valuation_height_properties {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x / y) = log_cubed_bound x - log_cubed_bound y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [← WithZero.coe_div, height_of_lex_multiplicative_v2, height_of_lex_multiplicative_v2, height_of_lex_multiplicative_v2,
    toAdd_div]
  rfl

theorem height_pow_v2 (x : Γ) (n : ℕ) : log_cubed_bound (x ^ n) = n * log_cubed_bound x := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, ← WithZero.coe_one, height_of_lex_multiplicative_v2]
    rfl
  | succ n ih =>
    by_cases hx : x = 0
    · subst hx
      simp [log_cubed_bound]
    · rw [pow_succ, height_mul_v2 (pow_ne_zero n hx) hx, ih]
      push_cast
      ring

theorem height_monotone_v2 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  have hy : y ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.2 hx) h).ne'
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.1 hy
  rw [height_of_lex_multiplicative_v2, height_of_lex_multiplicative_v2]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := WithZero.coe_le_coe.1 h
  rcases Prod.Lex.le_iff.1 h' with h1 | h1
  · exact h1.le
  · exact h1.1.le

theorem height_max_log_valuation_height_properties {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (max x y) = max (log_cubed_bound x) (log_cubed_bound y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (height_monotone_v2 hx h)]
  · rw [max_eq_left h, max_eq_left (height_monotone_v2 hy h)]

theorem height_max_congruence {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ log_cubed_bound (max x y) = log_cubed_bound (max x' y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, max_eq_right zero_le, max_eq_right zero_le]
    exact hy
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, max_eq_left zero_le, max_eq_left zero_le]
    exact hx
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false ?_ ?_, ?_⟩
  · exact (lt_of_lt_of_le (zero_lt_iff.2 h0) (le_max_left _ _)).ne'
  · exact (lt_of_lt_of_le (zero_lt_iff.2 k_nonneg) (le_max_left _ _)).ne'
  · rw [height_max_log_valuation_height_properties h0 h1, height_max_log_valuation_height_properties k_nonneg h_coeff_eq_9, hx.2, hy.2]

theorem sup_zero_iff_and_val_eq {ι : Type} (s : Finset ι) (f g : ι → Γ)
    (h : ∀ i, (f i = 0 ↔ g i = 0) ∧ log_cubed_bound (f i) = log_cubed_bound (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ log_cubed_bound (s.sup f) = log_cubed_bound (s.sup g) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Iff.rfl, rfl⟩
  | @insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    exact height_max_congruence (h a) ih

theorem mul_zero_iff_and_val_eq {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ log_cubed_bound (x * y) = log_cubed_bound (x' * y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_mul, zero_mul]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, mul_zero, mul_zero]
    exact ⟨Iff.rfl, rfl⟩
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (mul_ne_zero h0 h1) (mul_ne_zero k_nonneg h_coeff_eq_9), ?_⟩
  rw [height_mul_v2 h0 h1, height_mul_v2 k_nonneg h_coeff_eq_9, hx.2, hy.2]

theorem div_zero_iff_and_val_eq {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x')
    (hy : (y = 0 ↔ y' = 0) ∧ log_cubed_bound y = log_cubed_bound y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ log_cubed_bound (x / y) = log_cubed_bound (x' / y') := by
  by_cases h0 : x = 0
  · rw [h0, hx.1.1 h0, zero_div, zero_div]
    exact ⟨Iff.rfl, rfl⟩
  by_cases h1 : y = 0
  · rw [h1, hy.1.1 h1, div_zero, div_zero]
    exact ⟨Iff.rfl, rfl⟩
  have k_nonneg : x' ≠ 0 := fun h => h0 (hx.1.2 h)
  have h_coeff_eq_9 : y' ≠ 0 := fun h => h1 (hy.1.2 h)
  refine ⟨iff_of_false (div_ne_zero h0 h1) (div_ne_zero k_nonneg h_coeff_eq_9), ?_⟩
  rw [height_div_log_valuation_height_properties h0 h1, height_div_log_valuation_height_properties k_nonneg h_coeff_eq_9, hx.2, hy.2]

theorem pow_zero_iff_and_val_eq {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ log_cubed_bound x = log_cubed_bound x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ log_cubed_bound (x ^ n) = log_cubed_bound (x' ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact ⟨Iff.rfl, rfl⟩
  | succ n ih => rw [pow_succ, pow_succ]; exact mul_zero_iff_and_val_eq ih hx

theorem derivation_w_zero_iff_and_val_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (u : Fin 4 → F) (d : S.Dir) :
    (pair_sup D (S.w d) u = 0 ↔ pair_sup D S.base_valuation u = 0) ∧ log_cubed_bound (pair_sup D (S.w d) u) = log_cubed_bound (pair_sup D S.base_valuation u) := by
  have hw : ∀ g, (S.w d g = 0 ↔ S.base_valuation g = 0) ∧ log_cubed_bound (S.w d g) = log_cubed_bound (S.base_valuation g) := fun g =>
    ⟨by rw [Valuation.zero_iff, Valuation.zero_iff], S.size d g⟩
  have hA : (norm_sup (S.w d) u = 0 ↔ norm_sup S.base_valuation u = 0) ∧ log_cubed_bound (norm_sup (S.w d) u) = log_cubed_bound (norm_sup S.base_valuation u) :=
    sup_zero_iff_and_val_eq _ _ _ fun i => hw (u i)
  unfold bounded_height_framework.valuation_dichotomy_main.pair_sup bounded_height_framework.valuation_dichotomy_main.pp
  exact sup_zero_iff_and_val_eq _ _ _ fun c =>
    div_zero_iff_and_val_eq (hw _) (pow_zero_iff_and_val_eq hA 2)

theorem valuation_of_eq_14_mul {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir) :
    log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = 14 * log_cubed_bound (pair_sup D (S.w d) u) := by
  obtain ⟨hL, hu, hB, hF0, hF, -, morphism_evaluation_at_points, -⟩ := hS
  have h1 := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have h0 : total_rank_sum D S.base_valuation S.δ0 u = pair_sup D S.base_valuation u ^ 14 := by
    unfold bounded_height_framework.valuation_dichotomy_main.total_rank_sum
    rw [dite_cond_eq_false (eq_false morphism_evaluation_at_points)]
    show max (pair_sup D S.base_valuation u) (sup_swap_valuation D S.base_valuation S.δ0 u) ^ 14 = _
    rw [max_eq_left left_kernel_of_one_minus_eps]
  rw [h1, h0, height_pow_v2, (derivation_w_zero_iff_and_val_eq S u d).2]
  push_cast
  ring

theorem neg_val_implies_lt_one_log_valuation_height_properties {γ : Γ} (h : log_cubed_bound γ < 0) : γ < 1 := by
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_one
  · obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
    unfold log_cubed_bound at h
    rw [dif_neg h0, WithZero.unzero_coe] at h
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
    exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem lt_one_and_zero_signum_implies_neg_val {γ : Γ} (h0 : γ ≠ 0) (h : γ < 1) (ho : valuation_int_part γ = 0) : log_cubed_bound γ < 0 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  unfold log_cubed_bound
  unfold valuation_int_part at ho
  rw [dif_neg h0, WithZero.unzero_coe] at ho ⊢
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one] at h
  rcases Prod.Lex.lt_iff.mp h with h1 | ⟨-, h2⟩
  · exact h1
  · exfalso
    simp at h2
    omega

theorem valuation_bound_for {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 0 u) < pair_sup D (S.w d) u) :
    pair_sup D (S.w d) u ^ 6 *
        S.w d ((u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 56 ≤
      total_rank_sum D (S.w d) (S.δ d) u := by
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hS.2.1.ne
  have h_int_exists : good_tuple_drop 0 u = u := by
    funext i
    simp [good_tuple_drop]
  rw [h_int_exists] at hd
  have hw0 : S.base_valuation 2 < 1 := by simpa using S.small
  have h2 : S.w d 2 < 1 := by
    apply neg_val_implies_lt_one_log_valuation_height_properties
    rw [S.size]
    have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (_root_.map_ne_zero _).mpr two_ne_zero
    exact lt_one_and_zero_signum_implies_neg_val ((_root_.map_ne_zero _).mpr h_pow_le_pow_6) hw0 (S.valuation_int_zero 2)
  have h_im_bound := hS.1.2.1 K F D u hS.2.1 (S.w d) (S.δ d) (q d) h2 (S.ap d) (hS.2.2.2.2.1 d)
  rw [h_im_bound.2.2 hd]
  have hw1 : S.w d (u 1) ≠ 0 := (_root_.map_ne_zero _).mpr (kernel_nonzero_3 1)
  have heq : ∀ i, S.w d (u i) = S.w d (u 1) := fun i => by
    have h := (valuation_ratio_and_sum_bound hS d i 1).1
    rwa [map_div₀, div_eq_one_iff_eq hw1] at h
  have hnA : bounded_height_framework.derivation_valuation_complex.norm_sup (S.w d) u = S.w d (u 1) := by
    unfold bounded_height_framework.derivation_valuation_complex.norm_sup
    simp_rw [heq]
    exact Finset.sup_const Finset.univ_nonempty _
  have eval2_homogeneous_scaling_compatible_embedding_lifting : bounded_height_framework.derivation_valuation_complex.min_pair_ratio (S.w d) u = 1 := by
    unfold bounded_height_framework.derivation_valuation_complex.min_pair_ratio
    rw [heq 0, heq 2, heq 3, max_self, min_self, hnA, div_self hw1]
  have hlt : S.w d ((u 0 + u 1) / u 3) < 1 :=
    neg_val_implies_lt_one_log_valuation_height_properties (valuation_ratio_and_sum_bound hS d 0 1).2
  have h3 : S.w d (u 0 + u 1) < S.w d (u 3) := by
    have e : u 0 + u 1 = (u 0 + u 1) / u 3 * u 3 := (div_mul_cancel₀ _ (kernel_nonzero_3 3)).symm
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr (kernel_nonzero_3 3))) hlt
  have h_last_intro_2 : bounded_height_framework.valuation_dichotomy_main.witt_congruence_pair D (S.w d) u := ⟨hd, heq 3 ▸ h3, h3⟩
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D (S.w d) (S.δ d) u =
      S.w d ((u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound
    rw [if_pos h_last_intro_2]
    have e : (∏ i, u i) * bounded_height_framework.valuation_dichotomy_main.sum_ratio_term D (S.δ d) u ^ 7 =
        ((u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 *
          (u 0 / u 1 * (u 2 / u 1) * (u 3 / u 1) / u 1 ^ 3) := by
      unfold bounded_height_framework.valuation_dichotomy_main.sum_ratio_term
      rw [Fin.prod_univ_four]
      field_simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 2, kernel_nonzero_3 3]
    rw [e, map_mul, map_div₀, map_mul, map_mul, (valuation_ratio_and_sum_bound hS d 0 1).1,
      (valuation_ratio_and_sum_bound hS d 2 1).1, (valuation_ratio_and_sum_bound hS d 3 1).1, map_pow,
      map_pow (S.w d) (u 1) 3, hnA, one_mul, one_mul,
      mul_assoc, one_div, inv_mul_cancel₀ (pow_ne_zero 3 hw1), mul_one]
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hjs, one_mul]
  refine le_trans (le_of_eq ?_) (le_max_of_le_right (le_max_left _ _))
  rw [← pow_mul]

theorem valuation_decomposition_of_lex_multiplicative (x : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      valuation_int_part (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  simp [log_cubed_bound, valuation_int_part]

theorem valuation_and_signum_mul_additive {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    log_cubed_bound (a * b) = log_cubed_bound a + log_cubed_bound b ∧ valuation_int_part (a * b) = valuation_int_part a + valuation_int_part b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [← WithZero.coe_mul]
  simp only [valuation_decomposition_of_lex_multiplicative, toAdd_mul, ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨trivial, by ring⟩

theorem valuation_and_signum_one_eq_zero : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  have h := valuation_decomposition_of_lex_multiplicative 1
  simpa using h

theorem valuation_and_signum_pow_linear {a : Γ} (ha : a ≠ 0) (n : ℕ) :
    log_cubed_bound (a ^ n) = n * log_cubed_bound a ∧ valuation_int_part (a ^ n) = n * valuation_int_part a := by
  induction n with
  | zero => simpa using valuation_and_signum_one_eq_zero
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := valuation_and_signum_mul_additive (pow_ne_zero n ha) ha
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem valuation_signum_injective {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : log_cubed_bound a = log_cubed_bound b)
    (h2 : valuation_int_part a = valuation_int_part b) : a = b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  rw [(valuation_decomposition_of_lex_multiplicative x).1, (valuation_decomposition_of_lex_multiplicative y).1] at h1
  rw [(valuation_decomposition_of_lex_multiplicative x).2, (valuation_decomposition_of_lex_multiplicative y).2, neg_inj] at h2
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext h1 h2

theorem signum_tau_positive {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 0 u) < pair_sup D (S.w d) u)
    (hF : valuation_int_part (pair_sup D (S.w d) u) = 7 * (valuation_int_part (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) + 2 * min 0 (valuation_int_part (S.w d τ)))) :
    0 < valuation_int_part (S.w d τ) := by
  by_contra h_not_ge
  have hneg := not_lt.mp h_not_ge
  have hu : sub_equiv_inductive D u := hS.2.1
  obtain ⟨hom, hlt, hτ1, hτ2⟩ := hτ
  have g_nonzero_tau : τ ≠ 0 := by
    intro h
    rw [h, map_zero] at hτ1
    exact zero_ne_one hτ1
  have log_cubed_zero_3 : log_cubed_bound (S.w d τ) = 0 := by rw [S.size, hτ1]; exact valuation_and_signum_one_eq_zero.1
  have h_mid : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr g_nonzero_tau
  have h_directed : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have norm_nonneg_z : log_cubed_bound (S.w d (τ ^ 2)) = 0 := by
    rw [map_pow, (valuation_and_signum_pow_linear h_mid 2).1, log_cubed_zero_3, mul_zero]
  have hA := valuation_strict_lt_product S d hlt (pow_ne_zero 2 g_nonzero_tau) norm_nonneg_z
  have hc : S.w d (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ ^ 2 := by
    have e : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
        (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * τ ^ 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ hA, map_mul, map_pow]
  have hc0 : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ ^ 2 ≠ 0 := mul_ne_zero h_directed (pow_ne_zero 2 h_mid)
  obtain ⟨-, hC⟩ := valuation_formula hS ⟨hom, hlt, hτ1, hτ2⟩
  obtain ⟨h_e_eq_zero, h_pair⟩ := hC d
  have exists_orthogonal_nilpotent_element : min 0 (valuation_int_part (S.w d τ)) = valuation_int_part (S.w d τ) := min_eq_right hneg
  rw [exists_orthogonal_nilpotent_element] at hF
  have hE : pair_sup D (S.w d) u = S.w d (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 := by
    rw [hc]
    apply valuation_signum_injective h_e_eq_zero (pow_ne_zero 7 hc0)
    · rw [h_pair, (valuation_and_signum_pow_linear hc0 7).1, (valuation_and_signum_mul_additive h_directed (pow_ne_zero 2 h_mid)).1,
        (valuation_and_signum_pow_linear h_mid 2).1, log_cubed_zero_3]
      push_cast
      ring
    · rw [hF, (valuation_and_signum_pow_linear hc0 7).2, (valuation_and_signum_mul_additive h_directed (pow_ne_zero 2 h_mid)).2,
        (valuation_and_signum_pow_linear h_mid 2).2]
      push_cast
      ring
  have hu3 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hui : ∀ i, S.w d (u i) = S.w d (u 3) := by
    intro i
    have h1 := (valuation_ratio_and_sum_bound hS d i 3).1
    rw [map_div₀, div_eq_one_iff_eq hu3] at h1
    exact h1
  have hnA : norm_sup (S.w d) u = S.w d (u 3) := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hui i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ 3)
  have hpp : pp D (S.w d) u 2 3 = pair_sup D (S.w d) u := by
    rw [hE, pp, hnA, map_mul, map_mul, map_pow, hui 2, div_eq_iff (pow_ne_zero 2 hu3), sq]
    exact mul_comm _ _
  have h_int_exists : good_tuple_drop 0 u = u := by
    funext i
    simp [good_tuple_drop]
  rw [h_int_exists] at hd
  have hle : pair_sup D (S.w d) u ≤ cross_pair_norm D (S.w d) u := by
    rw [← hpp]
    exact le_max_right _ _
  exact absurd hd (not_lt.mpr hle)

theorem valuation_bound_difference_log_valuation_height_properties {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ g h : F) (h2 : (2 : F) ≠ 0) (hg : g ≠ 0) (hh : h ≠ 0)
    (hbg : w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (b_is_homogeneous : w (δ' h - δ h - φ * D h) ≤ w 2 * w h) :
    w (delta_symbol_half D δ' g h - delta_symbol_half D δ g h) ≤ max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) := by
  have key : delta_symbol_half D δ' g h - delta_symbol_half D δ g h =
      (δ' g - δ g - φ * D g) / (2 * g) * derivative_ratio_valuation_dichotomy_main D h - (δ' h - δ h - φ * D h) / (2 * h) * derivative_ratio_valuation_dichotomy_main D g := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  have hA : w ((δ' g - δ g - φ * D g) / (2 * g)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' g - δ g - φ * D g) * w ((2 * g)⁻¹) ≤ w (2 * g) * w ((2 * g)⁻¹) := by
          rw [map_mul w (2 : F) g]
          exact mul_le_mul_of_nonneg_right hbg zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hg), map_one]
  have hB : w ((δ' h - δ h - φ * D h) / (2 * h)) ≤ 1 := by
    rw [div_eq_mul_inv, map_mul]
    calc w (δ' h - δ h - φ * D h) * w ((2 * h)⁻¹) ≤ w (2 * h) * w ((2 * h)⁻¹) := by
          rw [map_mul w (2 : F) h]
          exact mul_le_mul_of_nonneg_right b_is_homogeneous zero_le
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero h2 hh), map_one]
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hA).trans (le_max_right _ _)
  · rw [map_mul]
    exact (mul_le_of_le_one_left' hB).trans (le_max_left _ _)

theorem negation_symmetry_of_bilinear_op {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ (-g) (-h) = delta_symbol_half D (fun x => -δ (-x)) g h := by
  simp only [delta_symbol_half, symbol, map_neg, neg_mul_neg]
  ring

theorem valuation_bound_on_delta_expression {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) (g : F) :
    w (-δ (-g) - δ g - 0 * g) ≤ w 2 * w g := by
  have h0 : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have := hA.add g (-g)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at this
  have e : -δ (-g) - δ g - 0 * g = 0 - δ g - δ (-g) := by ring
  rw [e]
  simpa using this

theorem valuation_ratio_inequality_log_valuation_height_properties {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {τ : F} (hτ : tau_normalization_condition u S τ) :
    S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  have e : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
      (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) + τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by ring
  rw [e]
  refine (Valuation.map_add _ _ _).trans (max_le hτ.2.1.le ?_)
  rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]

theorem all_components_equal_valuation {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (hO : all_sums_small w u) (j : Fin 4) : w (u j) = norm_sup w u := by
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have e : norm_sup w u = w (u i0) := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have hlt : w (u j + u i0) < w (u i0) := e ▸ hO j i0
  have : u j = -u i0 + (u j + u i0) := by ring
  rw [e, this, Valuation.map_add_eq_of_lt_left _ (by rwa [Valuation.map_neg]),
    Valuation.map_neg]

theorem valuation_bounds_for_negated_ratios {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) :
    S.base_valuation (delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ∧
      ∀ d, S.base_valuation (delta_symbol_half D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := id hS
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have ha : u 1 / u 3 ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have hb : u 2 / u 3 ≠ 0 := div_ne_zero (hu.ne 2) (hu.ne 3)
  have c_lt_two_pow : S.base_valuation ((2 : ℕ) : F) = S.base_valuation 2 := by norm_num
  have hba := valuation_ratio_inequality_log_valuation_height_properties hτ
  have hnA := all_components_equal_valuation S.base_valuation u hO
  have hjk : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
    have h1 : product_weight D S.base_valuation S.δ0 u ≤ sup_swap_valuation D S.base_valuation S.δ0 u := by
      unfold sup_swap_valuation
      have := Finset.le_sup (f := fun k : Fin 4 => product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ 0)
      simpa using this
    have h3 := h1.trans left_kernel_of_one_minus_eps
    rw [(valuation_formula hS hτ).1] at h3
    have hn : norm_sup S.base_valuation u ≠ 0 := by
      rw [← hnA 0]
      exact (_root_.map_ne_zero _).mpr (hu.ne 0)
    have e : product_weight D S.base_valuation S.δ0 u = S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
      unfold product_weight
      rw [map_mul, map_prod, Fin.prod_univ_four, hnA 0, hnA 1, hnA 2, hnA 3, map_pow,
        show norm_sup S.base_valuation u * norm_sup S.base_valuation u * norm_sup S.base_valuation u * norm_sup S.base_valuation u = norm_sup S.base_valuation u ^ 4 by
          simp only [pow_succ, pow_zero, one_mul]]
      exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hn)
    rwa [e] at h3
  have hj1 : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) :=
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hjk
  have hmax : max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) =
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := max_eq_left hba
  have h_poly_coeff_nonneg : S.base_valuation (delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [neg_div, neg_div, negation_symmetry_of_bilinear_op]
    have hd := valuation_bound_difference_log_valuation_height_properties D S.base_valuation S.δ0 (fun x => -S.δ0 (-x)) 0 (u 1 / u 3) (u 2 / u 3)
      h2 ha hb (by have := valuation_bound_on_delta_expression S.base_valuation S.δ0 S.alpha_idempotent_on_projection (u 1 / u 3); simpa using this)
      (by have := valuation_bound_on_delta_expression S.base_valuation S.δ0 S.alpha_idempotent_on_projection (u 2 / u 3); simpa using this)
    rw [hmax] at hd
    have e : delta_symbol_half D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) =
        (delta_symbol_half D (fun x => -S.δ0 (-x)) (u 1 / u 3) (u 2 / u 3) - delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) +
          delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hd hj1)
  refine ⟨h_poly_coeff_nonneg, fun d => ?_⟩
  obtain ⟨φ, hφ⟩ := S.compat d
  have hd := valuation_bound_difference_log_valuation_height_properties D S.base_valuation S.δ0 (S.δ d) φ (-u 1 / u 3) (-u 2 / u 3) h2
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3))
    (div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3))
    (by rw [← c_lt_two_pow]; exact hφ _) (by rw [← c_lt_two_pow]; exact hφ _)
  have hom : ∀ i, derivative_ratio_valuation_dichotomy_main D (-u i / u 3) = derivative_ratio_valuation_dichotomy_main D (u i / u 3) := by
    intro i
    simp only [derivative_ratio_valuation_dichotomy_main, neg_div, map_neg, div_neg, neg_neg]
  rw [hom, hom, hmax] at hd
  have e : delta_symbol_half D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) =
      (delta_symbol_half D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) - delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) +
        delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 2 / u 3) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hd h_poly_coeff_nonneg)


theorem strict_valuation_bound_power_seven {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (hA : S.base_valuation (specific_cross_term D S.δ0 q0 u) ^ 7 < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 14)
    (hj : S.base_valuation (delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (d : S.Dir) :
    S.base_valuation (specific_cross_term D (S.δ d) (q d) u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
  obtain ⟨hL, hu, hB, hF0, h_exists_f, -⟩ := hS
  have hU := hL.1.2.2.2
  have h3 : u 3 ≠ 0 := hu.ne 3
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have hg' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) h3
  have key := hU K F D u hu S q0 q hB hF0 h_exists_f d _ _ hg hg'
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
    intro x
    simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]
  set A := S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) with ha_def_2
  have h_poly_coeff_nonneg : A ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have h_num_ne_zero : 0 < A ^ 2 := pow_pos (zero_lt_iff.mpr h_poly_coeff_nonneg) 2
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have comm_cond : S.base_valuation (τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = A := by
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hc : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = A := by
    rw [← comm_cond]
    exact Valuation.map_eq_of_sub_lt _ (by rw [comm_cond]; exact hτ.2.1)
  have hsize : size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ A := by
    unfold size
    refine max_le hj (max_le ?_ ?_)
    · rw [neg_div, hom]
    · rw [neg_div, hom, hc]
  have hdiff : S.base_valuation (specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u) < A ^ 2 := by
    refine lt_of_le_of_lt key ?_
    calc S.base_valuation 2 * size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 ≤ S.base_valuation 2 * A ^ 2 :=
          by gcongr
      _ < A ^ 2 := mul_lt_of_lt_one_left h_num_ne_zero h2
  have hA2 : S.base_valuation (specific_cross_term D S.δ0 q0 u) < A ^ 2 := by
    by_contra phi_vanishes_on_const
    have hcon := not_lt.mp phi_vanishes_on_const
    have h7 : A ^ 14 ≤ S.base_valuation (specific_cross_term D S.δ0 q0 u) ^ 7 := by
      calc A ^ 14 = (A ^ 2) ^ 7 := by rw [← pow_mul]
        _ ≤ _ := pow_le_pow_left' hcon 7
    exact absurd hA (not_lt.mpr h7)
  have hsplit : specific_cross_term D (S.δ d) (q d) u =
      (specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u) + specific_cross_term D S.δ0 q0 u := by ring
  rw [hsplit]
  exact Valuation.map_add_lt _ hdiff hA2

theorem negative_valued_element_less_than_one (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ < 0) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe] at hl
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    left
    exact hl
  exact key

theorem zero_first_invariant_positive_second_implies_lt_one (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe]
    at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem square_eq_implies_eq_log_valuation_height_properties (x y : Γ) (h : x ^ 2 = y ^ 2) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le two_ne_zero))

theorem valuation_product_identity_log_valuation_height_properties {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) (d : S.Dir)
    (h_mid : 0 < valuation_int_part (S.w d τ)) (hH : S.base_valuation (specific_cross_term D (S.δ d) (q d) u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2)
    (hj : S.base_valuation (delta_symbol_half D (S.δ d) (-u 1 / u 3) (-u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  have hu := hS.2.1
  have intro_hypothesis_2 := hS.1.1.2.1
  have h_exists_f := hS.2.2.2.2.1 d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h3 : u 3 ≠ 0 := hu.ne 3
  have h_coeff_sum_bound : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_infimum : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp
    linear_combination h_coeff_sum_bound
  have h_derivation_taylor : 1 + (u 0 + u 1) / u 3 = -u 2 / u 3 := by
    rw [h_infimum, neg_div]
    ring
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
    intro x
    simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]
  have g_nonzero_tau : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have norm_nonneg_z : log_cubed_bound (S.w d (τ ^ 2)) = 0 := by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [log_cubed_bound]
    rfl
  have h_d_ne_zero : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    have h2' : u 2 ≠ 0 := hu.ne 2
    rw [h_infimum, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, derivative_ratio_valuation_dichotomy_main]
    field_simp
  set v := S.w d with boolean_component_weight
  set δ := S.δ d with hδ
  set Q := q d with hQ
  set g := -u 1 / u 3 with g_def_2
  set h := (u 0 + u 1) / u 3 with h_sum_eq_8
  set a := derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) with ha_def
  set c := derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) with h_c_def_4
  have hga : derivative_ratio_valuation_dichotomy_main D g = a := by rw [g_def_2, neg_div, hom]
  have hg0 : g ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) h3
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have ha0 : a ≠ 0 := hτ.1
  have h_val_pos_3 : v a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have kronecker_ne_zero : S.base_valuation a ≠ 0 := (_root_.map_ne_zero _).mpr ha0
  have v_tau_ne_zero_2 : v τ ≠ 0 := (_root_.map_ne_zero _).mpr g_nonzero_tau
  have tr : ∀ x : F, S.base_valuation x < S.base_valuation (a ^ 2) → v x < v (a ^ 2 * τ ^ 2) :=
    fun x hx => valuation_strict_lt_product S d hx (pow_ne_zero 2 g_nonzero_tau) norm_nonneg_z
  have w_le_a_w : S.base_valuation 2 < 1 := by simpa using S.small
  have val_int_zero : v 2 < 1 := by
    have := valuation_strict_lt_product S d (x := 2) (y := 1) (z := 1) (by rw [map_one]; exact w_le_a_w)
      one_ne_zero (by rw [map_one]; simp [log_cubed_bound]; rfl)
    rwa [mul_one, map_one] at this
  have zero_one_in_off_diag := (valuation_ratio_and_sum_bound hS d 0 1).2
  have component_weight : v (u 2 / u 3) = 1 := (valuation_ratio_and_sum_bound hS d 2 3).1
  have h_tensor_table_evaluate : v h < 1 := negative_valued_element_less_than_one _ ((_root_.map_ne_zero _).mpr height_bound_with_discriminant_height_and_lattice_definitions) zero_one_in_off_diag
  have linear_map_diff : S.base_valuation h < 1 := negative_valued_element_less_than_one _ ((_root_.map_ne_zero _).mpr height_bound_with_discriminant_height_and_lattice_definitions)
    (by rw [← S.size d]; exact zero_one_in_off_diag)
  have v_one_plus_h : v (1 + h) = 1 := by rw [h_derivation_taylor, neg_div, Valuation.map_neg, component_weight]
  have h_v_tau_zero : v τ < 1 :=
    zero_first_invariant_positive_second_implies_lt_one _ v_tau_ne_zero_2 (by rw [boolean_component_weight, S.size, hτ.2.2.1]; simp [log_cubed_bound]; rfl) h_mid
  have hlt := valuation_strict_lt_product S d hτ.2.1 (pow_ne_zero 2 g_nonzero_tau) norm_nonneg_z
  have hc : v c = v (a * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    rw [show c - a * τ ^ 2 = c - τ ^ 2 * a by ring]
    exact hlt
  have h_derivative_extension : D h = -(u 2 / u 3) * c := h_d_ne_zero
  have h_v_eq : v (D h) = v (a * τ ^ 2) := by
    rw [h_derivative_extension, map_mul, Valuation.map_neg, component_weight, one_mul, hc]
  have L := (intro_hypothesis_2 K F D u hu v δ Q val_int_zero (S.ap d) h_exists_f g h g hg0 height_bound_with_discriminant_height_and_lattice_definitions hg0).2.2.2 h_tensor_table_evaluate.le v_one_plus_h
  rw [hga] at L
  set E := (1 + h) ^ 2 * submodule_x D δ Q g (1 + h) - h ^ 2 * submodule_x D δ Q g h - h * a * (derivative_ratio_valuation_dichotomy_main D h - a)
    with h_e_def
  have group_convolution_form : submodule_x D δ Q g (1 + h) = specific_cross_term D δ Q u := by
    rw [h_derivation_taylor]
    rfl
  have key : (h * delta_symbol_half D δ g h) ^ 2 = -(a * D h) + ((1 + h) ^ 2 * specific_cross_term D δ Q u + -E + h * a ^ 2 +
      -(Q g / g ^ 2 * D h ^ 2) + -(Q h * a ^ 2) + -(a * h * D h)) := by
    rw [h_e_def, group_convolution_form]
    have log_growth_eq : derivative_ratio_valuation_dichotomy_main D h = D h / h := rfl
    simp only [submodule_x, hga, log_growth_eq]
    field_simp
    ring
  set T := v (a ^ 2 * τ ^ 2) with hT
  have hM : v (-(a * D h)) = T := by
    rw [Valuation.map_neg, map_mul, h_v_eq, hT, map_mul, map_mul, map_pow, map_pow, pow_two (v a),
      mul_assoc]
  have h_a_pos : 0 < S.base_valuation (a ^ 2) := by
    rw [map_pow]
    exact pow_pos (zero_lt_iff.mpr kronecker_ne_zero) 2
  have g23_has_valuation_one : v ((1 + h) ^ 2 * specific_cross_term D δ Q u) < T := by
    rw [map_mul, map_pow, v_one_plus_h, one_pow, one_mul]
    exact tr _ (by rw [map_pow]; exact hH)
  have product_le_exponential : v (-E) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt L ?_
    rcases max_choice (v (delta_symbol_half D δ g (1 + h))) (v a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two]
      have hj' : S.base_valuation (delta_symbol_half D δ g (1 + h)) ≤ S.base_valuation a := by rw [h_derivation_taylor]; exact hj
      calc S.base_valuation 2 * S.base_valuation (delta_symbol_half D δ g (1 + h)) * S.base_valuation a ≤ S.base_valuation 2 * S.base_valuation a * S.base_valuation a := by gcongr
        _ = S.base_valuation 2 * (S.base_valuation a * S.base_valuation a) := mul_assoc _ _ _
        _ < S.base_valuation a * S.base_valuation a :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero kronecker_ne_zero kronecker_ne_zero)) w_le_a_w
    · rw [hm, ← map_mul, ← map_mul]
      apply tr
      rw [map_mul, map_mul, map_pow, pow_two, mul_assoc]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero kronecker_ne_zero kronecker_ne_zero)) w_le_a_w
  have card_le_two_pow_threshold : v (h * a ^ 2) < T := by
    apply tr
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_a_pos linear_map_diff
  have complex_expression_le_bound : v (-(Q g / g ^ 2 * D h ^ 2)) < T := by
    rw [Valuation.map_neg, map_mul, map_div₀, map_pow, map_pow, h_v_eq]
    have hq : v (Q g) / v g ^ 2 ≤ 1 := by
      have hg2 : 0 < v g ^ 2 := pow_pos (zero_lt_iff.mpr ((_root_.map_ne_zero _).mpr hg0)) 2
      rw [div_le_one₀ hg2]
      exact h_exists_f.bound g
    have aeval_homogeneous_scaling_span_integrality_transcendence : v (a * τ ^ 2) ^ 2 < T := by
      rw [hT, map_mul, map_mul, map_pow, map_pow, mul_pow, ← pow_mul]
      have hpos : 0 < v a ^ 2 * v τ ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero 2 h_val_pos_3) (pow_ne_zero 2 v_tau_ne_zero_2))
      have height_of_pair_u_one : v τ ^ 2 < 1 := pow_lt_one₀ zero_le h_v_tau_zero two_ne_zero
      calc v a ^ 2 * v τ ^ (2 * 2) = v τ ^ 2 * (v a ^ 2 * v τ ^ 2) := by
            rw [pow_mul, pow_two (v τ ^ 2)]; ac_rfl
        _ < v a ^ 2 * v τ ^ 2 := mul_lt_of_lt_one_left hpos height_of_pair_u_one
    calc v (Q g) / v g ^ 2 * v (a * τ ^ 2) ^ 2 ≤ 1 * v (a * τ ^ 2) ^ 2 := by gcongr
      _ = v (a * τ ^ 2) ^ 2 := one_mul _
      _ < T := aeval_homogeneous_scaling_span_integrality_transcendence
  have h_factor_nonzero : S.base_valuation (h ^ 2 * a ^ 2) < S.base_valuation (a ^ 2) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left h_a_pos (by rw [map_pow]; exact pow_lt_one₀ zero_le linear_map_diff two_ne_zero)
  have bound_le_two_pow_threshold : v (-(Q h * a ^ 2)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ h_factor_nonzero)
    rw [map_mul, map_mul, map_pow]
    gcongr
    rw [map_pow]
    exact h_exists_f.bound h
  have poly_struct_invariance : v (-(a * h * D h)) < T := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt ?_ (tr _ (by rw [map_mul]; exact mul_lt_of_lt_one_left h_a_pos linear_map_diff))
    rw [map_mul, map_mul, h_v_eq, map_mul, map_mul, map_pow, map_pow]
    have height_of_pair_u_one : v τ ^ 2 ≤ 1 := (pow_lt_one₀ zero_le h_v_tau_zero two_ne_zero).le
    calc v a * v h * (v a * v τ ^ 2) ≤ v a * v h * (v a * 1) := by gcongr
      _ = v h * v a ^ 2 := by rw [mul_one, pow_two]; ac_rfl
  have hB : v ((1 + h) ^ 2 * specific_cross_term D δ Q u + -E + h * a ^ 2 + -(Q g / g ^ 2 * D h ^ 2) +
      -(Q h * a ^ 2) + -(a * h * D h)) < T :=
    v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt g23_has_valuation_one product_le_exponential) card_le_two_pow_threshold) complex_expression_le_bound) bound_le_two_pow_threshold) poly_struct_invariance
  have hsq : v (h * delta_symbol_half D δ g h) ^ 2 = v (τ * a) ^ 2 := by
    rw [← map_pow, key, Valuation.map_add_eq_of_lt_left _ (by rw [hM]; exact hB), hM, hT,
      ← map_pow]
    congr 1
    ring
  exact square_eq_implies_eq_log_valuation_height_properties _ _ hsq

theorem zero_first_invariant_positive_second_implies_lt_one_v2 (γ : Γ) (h0 : γ ≠ 0) (hl : log_cubed_bound γ = 0) (ho : 0 < valuation_int_part γ) : γ < 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have key : toLex (ofLex (Multiplicative.toAdd x)) < toLex ((0 : ℝ), (0 : ℤ)) := by
    rw [Prod.Lex.lt_iff]
    right
    exact ⟨hl, by show (ofLex (Multiplicative.toAdd x)).2 < (0 : ℤ); omega⟩
  exact key

theorem sign_flip_preserves_valuation_identity {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) (d : S.Dir)
    (h_mid : 0 < valuation_int_part (S.w d τ))
    (hI : S.w d ((u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (-u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) :
    S.w d ((u 0 + u 1) / u 3 * delta_symbol_half D (S.δ d) (u 1 / u 3) ((u 0 + u 1) / u 3)) =
      S.w d (τ * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  have hu := hS.2.1
  have hA : approximation_sequence 2 (S.w d) (S.δ d) := S.ap d
  have hCF : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).mp inferInstance
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have component_weight : S.w d (u 2 / u 3) = 1 := (valuation_ratio_and_sum_bound hS d 2 3).1
  have h_coeff_sum_bound : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    exact this
  have h_infimum : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp [hu.ne 3]
    linear_combination h_coeff_sum_bound
  rw [neg_div] at hI
  set v := S.w d with boolean_component_weight
  set δ := S.δ d with hδ
  set g := u 1 / u 3 with hg
  set h := (u 0 + u 1) / u 3 with hh
  have hg0 : g ≠ 0 := div_ne_zero (hu.ne 1) (hu.ne 3)
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) (hu.ne 3)
  have h_delta_nonneg : δ 0 = 0 := by
    have := hA.mul 0 0
    simpa using this
  have hsum : v (δ g + δ (-g)) ≤ v 2 * v g := by
    have := hA.add g (-g)
    rw [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    calc v (δ g + δ (-g)) = v (0 - δ g - δ (-g)) := by
          rw [← Valuation.map_neg]; congr 1; ring
      _ ≤ _ := this
  have fiber_product_construction : h * delta_symbol_half D δ g h - h * delta_symbol_half D δ (-g) h = (δ g + δ (-g)) * D h / (2 * g) := by
    simp only [delta_symbol_half, symbol, map_neg]
    field_simp
    ring
  have h_derivative_extension : v (D h) = v (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
    rw [h_infimum, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero, Valuation.map_neg, derivative_ratio_valuation_dichotomy_main,
      map_div₀ v, component_weight, div_one]
  have hdiff : v (h * delta_symbol_half D δ g h - h * delta_symbol_half D δ (-g) h) ≤ v (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by
    rw [fiber_product_construction, ← h_derivative_extension, map_div₀, map_mul, map_mul]
    have kernel_nonzero_3 : v 2 * v g ≠ 0 := mul_ne_zero ((_root_.map_ne_zero _).mpr h2)
      ((_root_.map_ne_zero _).mpr hg0)
    rw [div_le_iff₀ (zero_lt_iff.mpr kernel_nonzero_3), mul_comm (v (D h))]
    exact mul_le_mul_of_nonneg_right hsum zero_le
  have g_nonzero_tau : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have hlt := valuation_strict_lt_product S d hτ.2.1 (pow_ne_zero 2 g_nonzero_tau) (by
    rw [S.size, map_pow, hτ.2.2.1, one_pow]
    simp [log_cubed_bound]
    rfl)
  have hc : v (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = v (derivative_ratio_valuation_dichotomy_main D g * τ ^ 2) := by
    apply Valuation.map_eq_of_sub_lt
    calc v (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - derivative_ratio_valuation_dichotomy_main D g * τ ^ 2) = v (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D g) := by
          rw [mul_comm (derivative_ratio_valuation_dichotomy_main D g)]
      _ < _ := hlt
  have h_v_tau_zero : v τ < 1 := zero_first_invariant_positive_second_implies_lt_one_v2 _ ((_root_.map_ne_zero _).mpr g_nonzero_tau)
    (by rw [boolean_component_weight, S.size, hτ.2.2.1]; simp [log_cubed_bound]; rfl) h_mid
  have ha0 : v (derivative_ratio_valuation_dichotomy_main D g) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have v_tau_ne_zero : v τ ≠ 0 := (_root_.map_ne_zero _).mpr g_nonzero_tau
  have h_j_bound_2 : v (derivative_ratio_valuation_dichotomy_main D g * τ ^ 2) < v (τ * derivative_ratio_valuation_dichotomy_main D g) := by
    rw [map_mul, map_mul, map_pow, pow_two]
    calc v (derivative_ratio_valuation_dichotomy_main D g) * (v τ * v τ) = v τ * (v τ * v (derivative_ratio_valuation_dichotomy_main D g)) := by
          rw [mul_comm, mul_assoc]
      _ < 1 * (v τ * v (derivative_ratio_valuation_dichotomy_main D g)) :=
          mul_lt_mul_of_pos_right h_v_tau_zero (zero_lt_iff.mpr (mul_ne_zero v_tau_ne_zero ha0))
      _ = v τ * v (derivative_ratio_valuation_dichotomy_main D g) := one_mul _
  rw [← hI]
  apply Valuation.map_eq_of_sub_lt
  rw [hI]
  exact lt_of_le_of_lt (hdiff.trans hc.le) h_j_bound_2


theorem gamma_decomposition_exists_log_valuation_height_properties (x : Γ) (hx : x ≠ 0) :
    ∃ (r : ℝ) (n : ℤ),
      x = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  exact ⟨(ofLex (Multiplicative.toAdd y)).1, (ofLex (Multiplicative.toAdd y)).2, rfl⟩

theorem first_invariant_of_embedding (r : ℝ) (n : ℤ) :
    log_cubed_bound ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [log_cubed_bound]

theorem second_invariant_of_embedding (r : ℝ) (n : ℤ) :
    valuation_int_part ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [valuation_int_part]

theorem embedding_multiplication_rule (a b : ℝ) (m k : ℤ) :
    ((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
        ((Multiplicative.ofAdd (toLex (b, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (a + b, m + k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rfl

theorem valuation_additive_on_product_log_valuation_height_properties (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, m, rfl⟩ := gamma_decomposition_exists_log_valuation_height_properties x hx
  obtain ⟨b, k, rfl⟩ := gamma_decomposition_exists_log_valuation_height_properties y hy
  rw [embedding_multiplication_rule]
  constructor
  · simp only [first_invariant_of_embedding]
  · simp only [second_invariant_of_embedding]
    ring

theorem valuation_additive_on_power_log_valuation_height_properties (x : Γ) (hx : x ≠ 0) (n : ℕ) :
    log_cubed_bound (x ^ n) = n * log_cubed_bound x ∧ valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero =>
    have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
        Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl
    simp only [pow_zero, h1, first_invariant_of_embedding, second_invariant_of_embedding]
    simp
  | succ n ih =>
    rw [pow_succ, (valuation_additive_on_product_log_valuation_height_properties _ _ (pow_ne_zero _ hx) hx).1,
      (valuation_additive_on_product_log_valuation_height_properties _ _ (pow_ne_zero _ hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem valuation_order_anti_monotone_log_valuation_height_properties (x y : Γ) (hx : x ≠ 0) (h : x ≤ y) (hl : log_cubed_bound x = log_cubed_bound y) :
    y ≠ 0 ∧ valuation_int_part y ≤ valuation_int_part x := by
  have hy : y ≠ 0 := ne_of_gt ((zero_lt_iff.mpr hx).trans_le h)
  refine ⟨hy, ?_⟩
  obtain ⟨a, m, rfl⟩ := gamma_decomposition_exists_log_valuation_height_properties x hx
  obtain ⟨b, k, rfl⟩ := gamma_decomposition_exists_log_valuation_height_properties y hy
  simp only [first_invariant_of_embedding] at hl
  simp only [second_invariant_of_embedding]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | h
  · exact absurd hl (ne_of_lt h)
  · simp only at h
    omega

theorem valuation_bound_on_polynomial_expression (e t α R : Γ) (he : e ≠ 0) (ht : t ≠ 0) (hα : α ≠ 0)
    (hX : e ^ 6 * (t * α) ^ 56 ≤ R) (hR : log_cubed_bound R = 14 * log_cubed_bound e) (slope_eq_lambda : log_cubed_bound e = 7 * log_cubed_bound α)
    (main_result_with_hypotheses_padic_matrix_lie_algebra : log_cubed_bound t = 0) (specialized_chart_implication : valuation_int_part e = 7 * valuation_int_part α) :
    valuation_int_part R ≤ 14 * valuation_int_part e + 56 * valuation_int_part t := by
  have hypotheses_imply_all_satisfying : t * α ≠ 0 := mul_ne_zero ht hα
  have h1 := valuation_additive_on_product_log_valuation_height_properties t α ht hα
  have h2 := valuation_additive_on_power_log_valuation_height_properties e he 6
  have h3 := valuation_additive_on_power_log_valuation_height_properties (t * α) hypotheses_imply_all_satisfying 56
  have h4 := valuation_additive_on_product_log_valuation_height_properties (e ^ 6) ((t * α) ^ 56) (pow_ne_zero _ he) (pow_ne_zero _ hypotheses_imply_all_satisfying)
  have hY : e ^ 6 * (t * α) ^ 56 ≠ 0 := mul_ne_zero (pow_ne_zero _ he) (pow_ne_zero _ hypotheses_imply_all_satisfying)
  have hl : log_cubed_bound (e ^ 6 * (t * α) ^ 56) = log_cubed_bound R := by
    rw [h4.1, h2.1, h3.1, h1.1, hR, slope_eq_lambda, main_result_with_hypotheses_padic_matrix_lie_algebra]
    push_cast
    ring
  have h5 := (valuation_order_anti_monotone_log_valuation_height_properties _ _ hY hX hl).2
  rw [h4.2, h2.2, h3.2, h1.2] at h5
  push_cast at h5
  omega

end log_valuation_height_properties

theorem derivation_valuation_bound_valuation_inequality_chain_main {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 0 u) < pair_sup D (S.w d) u) :
    ratio_mod_p u S d ≤ 14 * valuation_int_part (pair_sup D (S.w d) u) + 56 * ball_data_sign S τ d := by
  open log_valuation_height_properties in
  obtain ⟨valuation_compat_2, h_finrank_bound_2⟩ := valuation_formula hS hτ
  have h_poly_coeff_nonneg := seventh_power_bound_main hS
  rw [max_eq_left left_kernel_of_one_minus_eps, valuation_compat_2, ← pow_mul] at h_poly_coeff_nonneg
  obtain ⟨hj0, h_j_def⟩ := log_valuation_height_properties.valuation_bounds_for_negated_ratios hS hτ left_kernel_of_one_minus_eps
  have hH := log_valuation_height_properties.strict_valuation_bound_power_seven hS hτ h_poly_coeff_nonneg hj0 d
  have h_exists_f := order_hom_formula hS hτ d
  have h_mid := log_valuation_height_properties.signum_tau_positive hS hτ d hd h_exists_f
  have hI := log_valuation_height_properties.valuation_product_identity_log_valuation_height_properties hS hτ d h_mid hH (h_j_def d)
  have hJ2 := log_valuation_height_properties.sign_flip_preserves_valuation_identity hS hτ d h_mid hI
  have hE := log_valuation_height_properties.valuation_bound_for hS d hd
  rw [hJ2, map_mul] at hE
  have hD := log_valuation_height_properties.valuation_of_eq_14_mul hS left_kernel_of_one_minus_eps d
  obtain ⟨kernel_nonzero_3, hlg⟩ := h_finrank_bound_2 d
  have g_nonzero_tau : τ ≠ 0 := by
    rintro rfl
    have h1 := hτ.2.2.1
    rw [map_zero] at h1
    exact zero_ne_one h1
  have height_of_finite_family_nonneg : S.w d τ ≠ 0 := (_root_.map_ne_zero _).mpr g_nonzero_tau
  have hα : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (_root_.map_ne_zero _).mpr hτ.1
  have main_result_with_hypotheses_padic_matrix_lie_algebra : log_cubed_bound (S.w d τ) = 0 := by
    rw [S.size, hτ.2.2.1]
    simp [log_cubed_bound]
    rfl
  have specialized_chart_implication : valuation_int_part (pair_sup D (S.w d) u) = 7 * valuation_int_part (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [h_exists_f, min_eq_left h_mid.le]
    ring
  have hk := log_valuation_height_properties.valuation_bound_on_polynomial_expression _ _ _ _ kernel_nonzero_3 height_of_finite_family_nonneg hα hE hD hlg main_result_with_hypotheses_padic_matrix_lie_algebra specialized_chart_implication
  have unit_ball_eq_one : valuation_int_part (S.w d τ) ≤ ball_data_sign S τ d := le_max_of_le_left (le_max_right _ _)
  show valuation_int_part (total_rank_sum D (S.w d) (S.δ d) u) ≤ _
  omega

theorem valuation_le_iff_characterization {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y ≤ valuation_int_part x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, dif_neg hx, dif_neg hy, WithZero.unzero_coe, WithZero.coe_le_coe,
    ← Multiplicative.toAdd_le, Prod.Lex.le_iff, neg_le_neg_iff]

theorem strict_lt_of_primary_valuation_lt {x y : Γ} (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  refine not_le.mp fun hle => ?_
  rcases (valuation_le_iff_characterization hy hx).mp hle with h' | ⟨h', _⟩ <;> linarith

theorem equal_primary_valuation_reverses_secondary {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hle : x ≤ y) (h : log_cubed_bound x = log_cubed_bound y) :
    valuation_int_part y ≤ valuation_int_part x := by
  rcases (valuation_le_iff_characterization hx hy).mp hle with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem valuation_multiplicative_lemma {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  have hxy : ((a : Γ) * (b : Γ)) ≠ 0 := mul_ne_zero hx hy
  rw [← WithZero.coe_mul] at hxy ⊢
  simp only [log_cubed_bound, valuation_int_part, dif_neg hx, dif_neg hy, dif_neg hxy, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem valuation_of_one_is_zero_valuation_inequality_chain_main_2 : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  simp only [log_cubed_bound, valuation_int_part, dif_neg h]
  constructor <;> rfl

theorem valuation_of_power_lemma {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    log_cubed_bound (x ^ n) = n * log_cubed_bound x ∧ valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simpa using valuation_of_one_is_zero_valuation_inequality_chain_main_2
  | succ n ih =>
    rw [pow_succ, (valuation_multiplicative_lemma (pow_ne_zero n hx) hx).1,
      (valuation_multiplicative_lemma (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast; constructor <;> ring

theorem valuation_of_inverse_valuation_inequality_chain_main {x : Γ} (hx : x ≠ 0) : log_cubed_bound x⁻¹ = -log_cubed_bound x ∧ valuation_int_part x⁻¹ = -valuation_int_part x := by
  have h := valuation_multiplicative_lemma hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, valuation_of_one_is_zero_valuation_inequality_chain_main_2.1, valuation_of_one_is_zero_valuation_inequality_chain_main_2.2] at h
  constructor <;> linarith [h.1, h.2]

theorem derivation_weight_strict_monotone {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hgh : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have moller_character_formula : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · subst hg; simpa [zero_lt_iff] using moller_character_formula
  apply strict_lt_of_primary_valuation_lt moller_character_formula
  rw [S.size, S.size]
  have hg0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((valuation_le_iff_characterization h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.valuation_int_zero, S.valuation_int_zero]⟩

theorem derivation_weight_equal_when_dominant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hgh : S.base_valuation (g - h) < S.base_valuation h) : S.w d g = S.w d h := by
  have := derivation_weight_strict_monotone S d hgh
  have e : g = h + (g - h) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ this]

theorem derivation_uniform_weight_properties {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) :
    (∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u) ∧ (∀ d i, S.w d (u i) = norm_sup (S.w d) u) ∧
      ∀ d i j, S.w d (u i + u j) < S.w d (u j) := by
  have hO : all_sums_small S.base_valuation u := hS.2.2.2.2.2.2.2
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.base_valuation (u i))
  have hnA : norm_sup S.base_valuation u = S.base_valuation (u k) := hk
  have h0 : ∀ i, S.base_valuation (u i) = S.base_valuation (u k) := by
    intro i
    have h1 : S.base_valuation (u i + u k) < S.base_valuation (u k) := by rw [← hnA]; exact hO i k
    have e : u i = (u i + u k) - u k := by ring
    rw [e, Valuation.map_sub_eq_of_lt_right _ h1]
  have hd : ∀ d i, S.w d (u i) = S.w d (u k) := by
    intro d i
    have h1 : S.base_valuation (u i - -u k) < S.base_valuation (-u k) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hnA]; exact hO i k
    rw [derivation_weight_equal_when_dominant S d h1, Valuation.map_neg]
  have hnd : ∀ d, norm_sup (S.w d) u = S.w d (u k) := by
    intro d
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (hd d i).le
    · exact Finset.le_sup (f := fun i => S.w d (u i)) (Finset.mem_univ k)
  refine ⟨fun i => (h0 i).trans hnA.symm, fun d i => (hd d i).trans (hnd d).symm, ?_⟩
  intro d i j
  apply derivation_weight_strict_monotone S d
  rw [h0 j, ← hnA]
  exact hO i j

theorem finset_sup_perm_invariant_valuation_inequality_chain_main {ι : Type} [Fintype ι] (f : ι → Γ) (σ : Equiv.Perm ι) :
    (Finset.univ.sup fun i => f (σ i)) = Finset.univ.sup f := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
    (Finset.sup_le fun i _ => ?_)
  have := Finset.le_sup (f := fun i => f (σ i)) (Finset.mem_univ (σ.symm i))
  simpa using this

theorem shift_preserves_condition_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) : sub_equiv_inductive D (good_tuple_drop 1 u) := by
  have e : ∀ i, good_tuple_drop 1 u i = u (Equiv.swap 1 2 i) := fun i => rfl
  refine ⟨?_, fun i => by rw [e]; exact hu.ne _, fun i j hij => by
    rw [e, e]; exact hu.off _ _ ((Equiv.swap 1 2).injective.ne hij), ?_⟩
  · rw [show (∑ i, good_tuple_drop 1 u i) = ∑ i, u (Equiv.swap 1 2 i) from rfl,
      Equiv.sum_comp (Equiv.swap 1 2) u]
    exact hu.eq
  · obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    refine ⟨Equiv.swap 1 2 i, Equiv.swap 1 2 j, ?_⟩
    rw [e, e, Equiv.swap_apply_self, Equiv.swap_apply_self]
    exact h

theorem shift_invariance_of_norm_and_f {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) :
    norm_sup w (good_tuple_drop 1 u) = norm_sup w u ∧ pair_sup D w (good_tuple_drop 1 u) = pair_sup D w u := by
  have hA : norm_sup w (good_tuple_drop 1 u) = norm_sup w u :=
    finset_sup_perm_invariant_valuation_inequality_chain_main (fun i => w (u i)) (Equiv.swap 1 2)
  refine ⟨hA, ?_⟩
  show Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w (good_tuple_drop 1 u) c.1 c.2) =
    Finset.univ.sup (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  rw [← finset_sup_perm_invariant_valuation_inequality_chain_main (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Equiv.prodCongr (Equiv.swap 1 2) (Equiv.swap 1 2))]
  congr 1
  funext c
  show pp D w (good_tuple_drop 1 u) c.1 c.2 = pp D w u (Equiv.swap 1 2 c.1) (Equiv.swap 1 2 c.2)
  unfold pp
  rw [hA]
  rfl


theorem derivation_quotient_rule_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    derivative_ratio_valuation_dichotomy_main D (g / h) = derivative_ratio_valuation_dichotomy_main D g - derivative_ratio_valuation_dichotomy_main D h := by
  have e : D g = g / h * D h + h * D (g / h) := by
    have := D.leibniz (g / h) h
    rw [div_mul_cancel₀ g hh] at this
    simpa [smul_eq_mul] using this
  have e' : D (g / h) = (D g - g / h * D h) / h := by
    rw [eq_div_iff hh]
    linear_combination (-1 : F) * e
  simp only [derivative_ratio_valuation_dichotomy_main]
  rw [e']
  field_simp

theorem f_bound_via_ratios {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (w : Valuation F Γ) (hu : sub_equiv_inductive D u) (hU : ∀ i, w (u i) = norm_sup w u) :
    pair_sup D w u = max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) ^ 7 ∧
      w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ≤ cross_pair_norm D w (good_tuple_drop 1 u) := by
  have kernel_nonzero_3 := hu.ne
  have quadratic_form_real_part_nonnegativity : norm_sup w u ≠ 0 := by rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0)
  have hpp : ∀ i j, pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
    intro i j
    simp only [pp, Valuation.map_mul, Valuation.map_pow, hU]
    rw [div_eq_iff (pow_ne_zero 2 quadratic_form_real_part_nonnegativity), sq]
    ac_rfl
  have hx : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = derivative_ratio_valuation_dichotomy_main D (u i / u 3) - derivative_ratio_valuation_dichotomy_main D (u j / u 3) := by
    intro i j
    rw [derivation_quotient_rule_valuation_inequality_chain_main D (kernel_nonzero_3 i) (kernel_nonzero_3 j), derivation_quotient_rule_valuation_inequality_chain_main D (kernel_nonzero_3 i) (kernel_nonzero_3 3),
      derivation_quotient_rule_valuation_inequality_chain_main D (kernel_nonzero_3 j) (kernel_nonzero_3 3)]
    ring
  have hx3 : derivative_ratio_valuation_dichotomy_main D (u 3 / u 3) = 0 := by simp [derivative_ratio_valuation_dichotomy_main, div_self (kernel_nonzero_3 3)]
  have hq : ∀ k, w (u k / u 3) = 1 := by
    intro k
    rw [Valuation.map_div, hU, hU, div_self quadratic_form_real_part_nonnegativity]
  have coord_proj_log_growth : ∀ k, u k / u 3 * derivative_ratio_valuation_dichotomy_main D (u k / u 3) = D (u k / u 3) := by
    intro k
    have : u k / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 k) (kernel_nonzero_3 3)
    simp only [derivative_ratio_valuation_dichotomy_main]
    exact mul_div_cancel₀ _ this
  have hsum : u 0 / u 3 = -(u 1 / u 3) - u 2 / u 3 - 1 := by
    have h4 := hu.eq
    rw [Fin.sum_univ_four] at h4
    field_simp [kernel_nonzero_3 3]
    linear_combination h4
  have hD0 : u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) =
      -(u 1 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) - u 2 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    rw [coord_proj_log_growth, coord_proj_log_growth, coord_proj_log_growth, hsum]
    simp [Derivation.map_one_eq_zero]
  set M := max (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with hM
  have omega1_relation : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ≤ M := by
    have : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) = w (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) := by
      rw [Valuation.map_mul, hq, one_mul]
    rw [this, hD0]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · rw [Valuation.map_neg, Valuation.map_mul, hq, one_mul]; exact le_max_left _ _
    · rw [Valuation.map_mul, hq, one_mul]; exact le_max_right _ _
  have hMk : ∀ k, w (derivative_ratio_valuation_dichotomy_main D (u k / u 3)) ≤ M := by
    intro k
    fin_cases k
    · exact omega1_relation
    · exact le_max_left _ _
    · exact le_max_right _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [hx3, Valuation.map_zero]; exact zero_le
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · refine Finset.sup_le fun c _ => ?_
    rw [hpp, hx]
    exact pow_le_pow_left₀ zero_le
      (le_trans (Valuation.map_sub _ _ _) (max_le (hMk _) (hMk _))) 7
  · have h13 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
    have h23 := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
    rw [hpp] at h13 h23
    rcases le_total (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) with h | h
    · rw [hM, max_eq_right h]; exact h23
    · rw [hM, max_eq_left h]; exact h13
  · have norm_sq_le_bound : norm_sup w (good_tuple_drop 1 u) = norm_sup w u := (shift_invariance_of_norm_and_f D u w).1
    have e2 : good_tuple_drop 1 u 2 = u 1 := by
      show u (Equiv.swap 1 (Fin.succ 1) 2) = u 1
      congr 1
    have ratio_bilinear_derivation_difference : good_tuple_drop 1 u 3 = u 3 := by
      show u (Equiv.swap 1 (Fin.succ 1) 3) = u 3
      congr 1
    have h_selector_def : pp D w (good_tuple_drop 1 u) 2 3 = pp D w u 1 3 := by
      simp only [pp, e2, ratio_bilinear_derivation_difference, norm_sq_le_bound]
    rw [← hpp, ← h_selector_def]
    exact le_max_right _ _

theorem delta_diff_bounded_by_derivation_h {F : Type} [Field F] (K : Type) [Field K] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : w (delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have h_delta_nonneg : δ 0 = 0 := by
    have := hA.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, le_zero_iff, Valuation.zero_iff] at this
    linear_combination -this
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hA.add g (-g)
    simp only [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, max_self, Nat.cast_ofNat] at this
    have e : δ (-g) + δ g = -(0 - δ g - δ (-g)) := by ring
    rw [e, Valuation.map_neg]
    exact this
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have h_weight_eq_4 : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hg' : -g ≠ 0 := neg_ne_zero.mpr hg
  have key : delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h = -((δ (-g) + δ g) * D h) / (2 * g * h) := by
    simp only [delta_symbol_half, symbol, map_neg]
    field_simp
    ring
  rw [key, Valuation.map_div, Valuation.map_neg, Valuation.map_mul, Valuation.map_mul,
    Valuation.map_mul, derivative_ratio_valuation_dichotomy_main, Valuation.map_div, div_eq_mul_inv, div_eq_mul_inv]
  calc w (δ (-g) + δ g) * w (D h) * (w 2 * w g * w h)⁻¹
      ≤ (w 2 * w g) * w (D h) * (w 2 * w g * w h)⁻¹ := by
        exact mul_le_mul_left (mul_le_mul_left he _) _
    _ = w (D h) * (w h)⁻¹ := by
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, mul_div_mul_left _ _ (mul_ne_zero exists_lift_with_decomposition h_weight_eq_4)]

theorem dir_delta_diff_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (h2 : (2 : F) ≠ 0) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    S.base_valuation (delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h) ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D g)) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have exists_lift_with_decomposition : S.base_valuation (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  have hb : ∀ x : F, x ≠ 0 → S.base_valuation ((S.δ d x - S.δ0 x - φ * D x) / (2 * x)) ≤ 1 := by
    intro x hx
    have := hφ x
    simp only [Nat.cast_ofNat] at this
    have hx' : S.base_valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
    rw [Valuation.map_div, Valuation.map_mul, div_eq_mul_inv]
    calc S.base_valuation (S.δ d x - S.δ0 x - φ * D x) * (S.base_valuation 2 * S.base_valuation x)⁻¹
        ≤ (S.base_valuation 2 * S.base_valuation x) * (S.base_valuation 2 * S.base_valuation x)⁻¹ := mul_le_mul_left this _
      _ = 1 := mul_inv_cancel₀ (mul_ne_zero exists_lift_with_decomposition hx')
  have key : delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / (2 * g) * derivative_ratio_valuation_dichotomy_main D h -
        (S.δ d h - S.δ0 h - φ * D h) / (2 * h) * derivative_ratio_valuation_dichotomy_main D g := by
    simp only [delta_symbol_half, symbol, derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  rw [key]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb g hg)).trans (le_max_right _ _)
  · rw [Valuation.map_mul]
    exact (mul_le_of_le_one_left' (hb h hh)).trans (le_max_left _ _)


theorem equals_f_power_14 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) :
    total_rank_sum D S.base_valuation S.δ0 u = pair_sup D S.base_valuation u ^ 14 := by
  have morphism_evaluation_at_points : ¬ exists_small_pair D S.base_valuation u := hS.2.2.2.2.2.2.1
  rw [bounded_height_framework.valuation_dichotomy_main.total_rank_sum, dif_neg morphism_evaluation_at_points]
  have hm : max (pair_sup D S.base_valuation u) (Finset.univ.sup fun k => product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k)) =
      pair_sup D S.base_valuation u := max_eq_left left_kernel_of_one_minus_eps
  rw [hm]

theorem ratio_relations_under_S {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) (d : S.Dir) :
    S.w d (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ∧ log_cubed_bound (S.w d τ) = 0 ∧
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  obtain ⟨_, hlt, h1, _⟩ := hτ
  have e0 : S.base_valuation (τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h1, one_pow, one_mul]
  rw [← e0] at hlt
  have e : τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) =
      derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by ring
  have hc0 := Valuation.map_add_eq_of_lt_left S.base_valuation hlt
  rw [e] at hc0
  refine ⟨?_, ?_, hc0.trans e0⟩
  · rw [derivation_weight_equal_when_dominant S d hlt, Valuation.map_mul, Valuation.map_pow]
  · rw [S.size, h1]
    exact valuation_of_one_is_zero_valuation_inequality_chain_main_2.1

theorem neg_ratio_bound_valuation_inequality_chain_main {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) :
    S.base_valuation (delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  have hu : sub_equiv_inductive D u := hS.2.1
  have hU := (derivation_uniform_weight_properties hS).1
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have h' : algebraMap K F 2 = algebraMap K F 0 := by rw [map_ofNat, map_zero]; exact h
    exact two_ne_zero ((algebraMap K F).injective h')
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have hg : u 1 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have hh : u 2 / u 3 ≠ 0 := div_ne_zero (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have hc : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have h1 : S.base_valuation (τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      rw [Valuation.map_mul, Valuation.map_pow, hτ.2.2.1, one_pow, one_mul]
    have h3 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) <
        S.base_valuation (τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      rw [h1]; exact hτ.2.1
    have h4 := Valuation.map_add_eq_of_lt_left S.base_valuation h3
    have e : τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) =
        derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by ring
    rw [e] at h4
    rw [h4, h1]
  have hep : pair_sup D S.base_valuation u = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
    rw [(f_bound_via_ratios D u S.base_valuation hu hU).1, hc, max_self]
  have hnA : norm_sup S.base_valuation u ≠ 0 := by
    rw [← hU 0]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0)
  have hk : product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 0) ≤ sup_swap_valuation D S.base_valuation S.δ0 u :=
    Finset.le_sup (f := fun k : Fin 4 => product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k)) (Finset.mem_univ 0)
  rw [Equiv.swap_self, Equiv.coe_refl, Function.comp_id] at hk
  have hjk : product_weight D S.base_valuation S.δ0 u = S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    unfold product_weight
    rw [Valuation.map_mul, Valuation.map_pow, map_prod]
    simp only [hU, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm, mul_div_assoc, div_self (pow_ne_zero 4 hnA), mul_one]
  have j_eq_j_prime : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have h7 : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ^ 7 ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
      rw [← hjk, ← hep]; exact hk.trans left_kernel_of_one_minus_eps
    by_contra hlt
    exact absurd h7 (not_le.mpr (pow_lt_pow_left₀ (not_le.mp hlt) zero_le' (by norm_num)))
  have hanti : ∀ g h : F, delta_symbol_half D S.δ0 g h = -delta_symbol_half D S.δ0 h g := by
    intro g h; unfold delta_symbol_half symbol; ring
  have hom_neg : ∀ g : F, derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
    intro g; unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]
  rw [neg_div, neg_div]
  set g := u 1 / u 3 with g_def_2
  set h := u 2 / u 3 with h_sum_eq_8
  have d1 := delta_diff_bounded_by_derivation_h K D S.base_valuation S.δ0 S.alpha_idempotent_on_projection h2 hg (neg_ne_zero.mpr hh)
  have d2 := delta_diff_bounded_by_derivation_h K D S.base_valuation S.δ0 S.alpha_idempotent_on_projection h2 hh hg
  rw [hom_neg] at d1
  have ratio_bilinear_derivation_difference : delta_symbol_half D S.δ0 (-g) (-h) = delta_symbol_half D S.δ0 g h + (delta_symbol_half D S.δ0 (-g) (-h) - delta_symbol_half D S.δ0 g (-h)) -
      (delta_symbol_half D S.δ0 (-h) g - delta_symbol_half D S.δ0 h g) := by
    rw [hanti g (-h), hanti g h]; ring
  rw [ratio_bilinear_derivation_difference, sub_eq_add_neg]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ j_eq_j_prime ?_) ?_
  · exact d1.trans hc.le
  · rw [Valuation.map_neg]; exact d2

theorem strict_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir) :
    S.base_valuation (specific_cross_term D (S.δ d) (q d) u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
  have hA := seventh_power_bound_main hS
  have hU := (derivation_uniform_weight_properties hS).1
  have hj := neg_ratio_bound_valuation_inequality_chain_main hS hτ left_kernel_of_one_minus_eps
  have hc := (ratio_relations_under_S hS hτ d).2.2
  obtain ⟨hL, hu, hB, hF0, hF, -, -, -⟩ := id hS
  obtain ⟨⟨-, -, -, abelian_variety_unique⟩, -⟩ := hL
  have hep := (f_bound_via_ratios D u S.base_valuation hu hU).1
  rw [hc, max_self] at hep
  have ha0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h0 : S.base_valuation (specific_cross_term D S.δ0 q0 u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    rw [max_eq_left left_kernel_of_one_minus_eps, hep] at hA
    by_contra hc'
    push_neg at hc'
    have h7 := pow_le_pow_left₀ zero_le' hc' 7
    rw [pow_right_comm] at h7
    exact absurd (lt_of_le_of_lt h7 hA) (lt_irrefl _)
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := fun x => by
    simp only [derivative_ratio_valuation_dichotomy_main, map_neg, neg_div_neg_eq]
  have e1 : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by rw [neg_div, hom]
  have e2 : derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by rw [neg_div, hom]
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have neg_log_finite_place : S.base_valuation (specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u) ≤
      S.base_valuation 2 * size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 :=
    abelian_variety_unique K F D u hu S q0 q hB hF0 hF d _ _ hg hh'
  have log_height_upper_bound_height_bounds_and_monotonicity : size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    simp only [size, e1, e2, hc, max_self]
    exact max_le hj le_rfl
  have hdiff : S.base_valuation (specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 :=
    calc _ ≤ S.base_valuation 2 * size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2 := neg_log_finite_place
      _ ≤ S.base_valuation 2 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 :=
        mul_le_mul_right (pow_le_pow_left₀ zero_le' log_height_upper_bound_height_bounds_and_monotonicity 2) _
      _ < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 :=
        mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero 2 ha0)) h2
  have e : specific_cross_term D (S.δ d) (q d) u = specific_cross_term D S.δ0 q0 u + (specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u) := by
    ring
  rw [e]
  exact Valuation.map_add_lt _ h0 hdiff

theorem gamma_eq_from_invariants {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y)
    (ho : valuation_int_part x = valuation_int_part y) : x = y :=
  le_antisymm ((valuation_le_iff_characterization hx hy).mpr (Or.inr ⟨hl, ho.ge⟩))
    ((valuation_le_iff_characterization hy hx).mpr (Or.inr ⟨hl.symm, ho.le⟩))

theorem gamma_order_from_invariants {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y)
    (ho : valuation_int_part y < valuation_int_part x) : x < y :=
  not_le.mp fun h => by
    rcases (valuation_le_iff_characterization hy hx).mp h with h | ⟨_, h⟩ <;> linarith

theorem monotone_valuation_inequality_chain_main {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  rcases (valuation_le_iff_characterization hx hy).mp h with h | ⟨h, _⟩ <;> linarith

theorem S_valuation_strict_order_preservation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) {g h : F} (hg : g ≠ 0) (hgh : S.base_valuation g < S.base_valuation h) :
    log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
  have hh : h ≠ 0 := by rintro rfl; simp at hgh
  have hg0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_contra hc
  rw [not_lt] at hc
  refine absurd hgh (not_lt.mpr ((valuation_le_iff_characterization h0 hg0).mpr ?_))
  rcases hc.lt_or_eq with hc | hc
  · exact Or.inl hc
  · exact Or.inr ⟨hc, by rw [S.valuation_int_zero, S.valuation_int_zero]⟩

theorem S_w_product_formula {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir) (ht : 1 < S.w d τ) :
    S.w d ((u 0 + u 2) / u 3 * delta_symbol_half D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) =
      S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ := by
  have hu : sub_equiv_inductive D u := hS.2.1
  have hO : all_sums_small S.base_valuation u := hS.2.2.2.2.2.2.2
  have h_exists_f : q_add_mul_structure (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  obtain ⟨h_bound_26, pairwise_disjoint_x, h_lift_preserves_pair⟩ := derivation_uniform_weight_properties hS
  obtain ⟨hct, hlt, hc0⟩ := ratio_relations_under_S hS hτ d
  have h_9 : (2 : F) ≠ 0 := by
    have : (algebraMap K F) 2 ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hu1 := hu.ne 1
  have hu2 := hu.ne 2
  have hu3 := hu.ne 3
  have h_v_pos : 0 < S.w d (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have delta_index_pos : 0 < S.base_valuation (u 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hu3)
  have h13 : S.w d (u 1 / u 3) = 1 := by
    rw [Valuation.map_div, pairwise_disjoint_x d 1, pairwise_disjoint_x d 3, div_self]
    rw [← pairwise_disjoint_x d 3]; exact h_v_pos.ne'
  obtain ⟨b, hb⟩ : ∃ b, b = (u 0 + u 2) / u 3 := ⟨_, rfl⟩
  rw [← hb]
  have corollary_Q : b ≠ 0 := by rw [hb]; exact div_ne_zero (hu.off 0 2 (by decide)) hu3
  have rank_composition_eq : b = -(u 1 / u 3) - 1 := by
    rw [hb, show u 0 + u 2 = -u 1 - u 3 by linear_combination hsum, sub_div, neg_div,
      div_self hu3]
  have h1b : 1 + b = -u 1 / u 3 := by rw [rank_composition_eq, neg_div]; ring
  have h_param_power_bound : D b = -(u 1 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [rank_composition_eq, map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, sub_zero, derivative_ratio_valuation_dichotomy_main,
      mul_div_cancel₀ _ (div_ne_zero hu1 hu3)]
  have h_w_deriv_eq : S.w d (D b) = S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [h_param_power_bound, Valuation.map_neg, Valuation.map_mul, h13, one_mul]
  have h_s_w_one : S.w d (1 + b) = 1 := by
    rw [h1b, neg_div, Valuation.map_neg, h13]
  have hbv : S.w d b < 1 := by
    rw [hb, Valuation.map_div, div_lt_one₀ h_v_pos, pairwise_disjoint_x d 3, ← pairwise_disjoint_x d 2]
    exact h_lift_preserves_pair d 0 2
  have h_log_cubed_neg_4 : log_cubed_bound (S.w d b) < 0 := by
    rw [S.size]
    have h0 : S.base_valuation b < S.base_valuation 1 := by
      rw [Valuation.map_one, hb, Valuation.map_div, div_lt_one₀ delta_index_pos, h_bound_26 3]
      exact hO 0 2
    have := S_valuation_strict_order_preservation S corollary_Q h0
    rwa [Valuation.map_one, valuation_of_one_is_zero_valuation_inequality_chain_main_2.1] at this
  have h_pow_le_pow_6 : S.base_valuation 2 < S.base_valuation 1 := by
    rw [Valuation.map_one]; simpa using S.small
  have h_derivation_kernel : S.w d 2 < 1 := by
    simpa using derivation_weight_strict_monotone S d h_pow_le_pow_6
  have log_cubed_neg : log_cubed_bound (S.w d 2) < 0 := by
    rw [S.size]
    have := S_valuation_strict_order_preservation S h_9 h_pow_le_pow_6
    rwa [Valuation.map_one, valuation_of_one_is_zero_valuation_inequality_chain_main_2.1] at this
  have ha0 : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 := hτ.1
  have hx0 : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have height_of_finite_family_nonneg : S.w d τ ≠ 0 := (lt_trans zero_lt_one ht).ne'
  have h_val_int_part_2 : valuation_int_part (S.w d τ) < 0 := by
    by_contra hc
    rw [not_lt] at hc
    have : S.w d τ ≤ 1 := (valuation_le_iff_characterization height_of_finite_family_nonneg one_ne_zero).mpr
      (Or.inr ⟨by rw [hlt, valuation_of_one_is_zero_valuation_inequality_chain_main_2.1], by rw [valuation_of_one_is_zero_valuation_inequality_chain_main_2.2]; exact hc⟩)
    exact absurd ht (not_lt.mpr this)
  have hU : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu2) hu3
  have h_sum_le_l : derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    simp only [derivative_ratio_valuation_dichotomy_main, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have hom1 : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    simp only [derivative_ratio_valuation_dichotomy_main, neg_div, Derivation.map_neg, div_neg, neg_neg]
  have h_weight_eq_9 : S.w d (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)) = S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by rw [h_sum_le_l, hct]
  have h_sw_ne_zero_2 : S.w d (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)) ≠ 0 := by
    rw [h_weight_eq_9]; exact mul_ne_zero (pow_ne_zero 2 height_of_finite_family_nonneg) hx0
  have h_remaining_14 : log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3))) = log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [h_weight_eq_9, (valuation_multiplicative_lemma (pow_ne_zero 2 height_of_finite_family_nonneg) hx0).1, (valuation_of_power_lemma height_of_finite_family_nonneg 2).1, hlt]; ring
  have b_zero_eq : S.w d b ≠ 0 := (Valuation.ne_zero_iff _).mpr corollary_Q
  have h_val_ne_zero_6 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr h_9
  have intro_hypothesis_2 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) h_exists_f (-u 2 / u 3) b 1
    hU corollary_Q one_ne_zero
  have hE := intro_hypothesis_2.2.2.2 hbv.le h_s_w_one
  have h_approximation_4 : D b = b * derivative_ratio_valuation_dichotomy_main D b := by rw [derivative_ratio_valuation_dichotomy_main, mul_div_cancel₀ _ corollary_Q]
  have hX : b ^ 2 * (q d b / b ^ 2) = q d b := mul_div_cancel₀ _ (pow_ne_zero 2 corollary_Q)
  have fiber_product_construction : (b * delta_symbol_half D (S.δ d) (-u 2 / u 3) b) ^ 2 =
      -(derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) * D b) +
      ((1 + b) ^ 2 * submodule_x D (S.δ d) (q d) (-u 2 / u 3) (1 + b) + -((1 + b) ^ 2
          * submodule_x D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * submodule_x D (S.δ d) (q d) (-u 2 / u 3) b -
          b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3))) + b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) ^ 2 +
              -(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2) +
        -(q d b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) ^ 2) + -(b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) * D b)) := by
    simp only [submodule_x]
    linear_combination (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) + q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * (D b + b
        * derivative_ratio_valuation_dichotomy_main D b) +
      b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)) * h_approximation_4 - derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) ^ 2 * hX
  have hM : S.w d (-(derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) * D b)) = S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, h_weight_eq_9, h_w_deriv_eq]
  have valuation_subring_integral_2 : S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 height_of_finite_family_nonneg) hx0) hx0
  have h_t : log_cubed_bound (S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) = 2
      * log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [(valuation_multiplicative_lemma (mul_ne_zero (pow_ne_zero 2 height_of_finite_family_nonneg) hx0) hx0).1,
      (valuation_multiplicative_lemma (pow_ne_zero 2 height_of_finite_family_nonneg) hx0).1, (valuation_of_power_lemma height_of_finite_family_nonneg 2).1, hlt]
    ring
  have h_is_open_t : valuation_int_part (S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) = 2
      * valuation_int_part (S.w d τ) + 2 * valuation_int_part (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [(valuation_multiplicative_lemma (mul_ne_zero (pow_ne_zero 2 height_of_finite_family_nonneg) hx0) hx0).2,
      (valuation_multiplicative_lemma (pow_ne_zero 2 height_of_finite_family_nonneg) hx0).2, (valuation_of_power_lemma height_of_finite_family_nonneg 2).2]
    push_cast; ring
  have hx2 : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 < S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    refine gamma_order_from_invariants (pow_ne_zero 2 hx0) valuation_subring_integral_2 ?_ ?_
    · rw [h_t, (valuation_of_power_lemma hx0 2).1]; push_cast; ring
    · rw [h_is_open_t, (valuation_of_power_lemma hx0 2).2]; push_cast; omega
  have h_div_case : S.w d (specific_cross_term D (S.δ d) (q d) u) < S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    have h := strict_bound hS hτ left_kernel_of_one_minus_eps d
    rw [← Valuation.map_pow] at h
    have h' := derivation_weight_strict_monotone S d h
    rwa [Valuation.map_pow] at h'
  have h_submodule_eq : submodule_x D (S.δ d) (q d) (-u 2 / u 3) (1 + b) = specific_cross_term D (S.δ d) (q d) u := by
    rw [h1b]; simp only [specific_cross_term, submodule_x, delta_symbol_half, symbol]; ring
  have ta : S.w d ((1 + b) ^ 2 * submodule_x D (S.δ d) (q d) (-u 2 / u 3) (1 + b)) < S.w d τ ^ 2
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow, h_s_w_one, one_pow, one_mul, h_submodule_eq]
    exact lt_trans h_div_case hx2
  have matrix_j_def : S.w d (delta_symbol_half D (S.δ d) (-u 2 / u 3) (1 + b)) = 0 ∨
      log_cubed_bound (S.w d (delta_symbol_half D (S.δ d) (-u 2 / u 3) (1 + b))) ≤ log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    by_cases hz : delta_symbol_half D (S.δ d) (-u 2 / u 3) (1 + b) = 0
    · left; rw [hz, Valuation.map_zero]
    right
    rw [S.size, S.size]
    have hle : S.base_valuation (delta_symbol_half D (S.δ d) (-u 2 / u 3) (1 + b)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      rw [h1b]
      have e1 : delta_symbol_half D (S.δ d) (-u 2 / u 3) (-u 1 / u 3) =
          -delta_symbol_half D (S.δ d) (-u 1 / u 3) (-u 2 / u 3) := by
        simp only [delta_symbol_half, symbol]; ring
      rw [e1, Valuation.map_neg]
      have hc := dir_delta_diff_bound S d h_9 (div_ne_zero (neg_ne_zero.mpr hu1) hu3) hU
      rw [hom1, h_sum_le_l, hc0, max_self] at hc
      have hj := neg_ratio_bound_valuation_inequality_chain_main hS hτ left_kernel_of_one_minus_eps
      rw [← sub_add_cancel (delta_symbol_half D (S.δ d) (-u 1 / u 3) (-u 2 / u 3))
        (delta_symbol_half D S.δ0 (-u 1 / u 3) (-u 2 / u 3))]
      exact Valuation.map_add_le _ hc hj
    exact monotone_valuation_inequality_chain_main ((Valuation.ne_zero_iff _).mpr hz)
      ((Valuation.ne_zero_iff _).mpr ha0) hle
  have tb : S.w d (-((1 + b) ^ 2 * submodule_x D (S.δ d) (q d) (-u 2 / u 3) (1 + b) -
          b ^ 2 * submodule_x D (S.δ d) (q d) (-u 2 / u 3) b -
          b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) * (derivative_ratio_valuation_dichotomy_main D b - derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)))) < S.w d τ ^ 2
              * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_neg]
    refine lt_of_le_of_lt hE ?_
    have hm0 : max (S.w d (delta_symbol_half D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3))) ≠ 0 :=
      (lt_of_lt_of_le (zero_lt_iff.mpr h_sw_ne_zero_2) (le_max_right _ _)).ne'
    have hlm : log_cubed_bound (max (S.w d (delta_symbol_half D (S.δ d) (-u 2 / u 3) (1 + b))) (S.w d (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3))))
        ≤ log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
      rcases le_total (S.w d (delta_symbol_half D (S.δ d) (-u 2 / u 3) (1 + b)))
          (S.w d (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3))) with h | h
      · rw [max_eq_right h, h_remaining_14]
      · rw [max_eq_left h]
        rcases matrix_j_def with h' | h'
        · rw [h'] at h; exact absurd (le_antisymm h zero_le) h_sw_ne_zero_2
        · exact h'
    apply strict_lt_of_primary_valuation_lt valuation_subring_integral_2
    rw [(valuation_multiplicative_lemma (mul_ne_zero h_val_ne_zero_6 hm0) h_sw_ne_zero_2).1, (valuation_multiplicative_lemma h_val_ne_zero_6 hm0).1, h_remaining_14, h_t]
    linarith
  have matrix_product_identity_implication : S.w d (b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) ^ 2) < S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_mul, Valuation.map_pow]
    apply strict_lt_of_primary_valuation_lt valuation_subring_integral_2
    rw [(valuation_multiplicative_lemma b_zero_eq (pow_ne_zero 2 h_sw_ne_zero_2)).1, (valuation_of_power_lemma h_sw_ne_zero_2 2).1, h_remaining_14, h_t]
    push_cast; linarith
  have specialized_dimension : S.w d (-(q d (-u 2 / u 3) / (-u 2 / u 3) ^ 2 * D b ^ 2)) < S.w d τ ^ 2
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow, h_w_deriv_eq]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' ?_) hx2
    rw [Valuation.map_div, Valuation.map_pow]
    exact (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 2 ((Valuation.ne_zero_iff _).mpr hU)))).mpr
      (h_exists_f.bound _)
  have cartan_element_bracket_action : S.w d (-(q d b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) ^ 2)) < S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_pow]
    refine lt_of_le_of_lt (mul_le_mul' (h_exists_f.bound b) le_rfl) ?_
    apply strict_lt_of_primary_valuation_lt valuation_subring_integral_2
    rw [(valuation_multiplicative_lemma (pow_ne_zero 2 b_zero_eq) (pow_ne_zero 2 h_sw_ne_zero_2)).1, (valuation_of_power_lemma b_zero_eq 2).1,
      (valuation_of_power_lemma h_sw_ne_zero_2 2).1, h_remaining_14, h_t]
    push_cast; linarith
  have top_degree_univariate_eval : S.w d (-(b * derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3) * D b)) < S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [Valuation.map_neg, Valuation.map_mul, Valuation.map_mul, h_w_deriv_eq]
    apply strict_lt_of_primary_valuation_lt valuation_subring_integral_2
    rw [(valuation_multiplicative_lemma (mul_ne_zero b_zero_eq h_sw_ne_zero_2) hx0).1, (valuation_multiplicative_lemma b_zero_eq h_sw_ne_zero_2).1, h_remaining_14, h_t]
    linarith
  have hR := Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ta tb) matrix_product_identity_implication) specialized_dimension) cartan_element_bracket_action) top_degree_univariate_eval
  rw [← hM] at hR
  have hsq : S.w d (b * delta_symbol_half D (S.δ d) (-u 2 / u 3) b) ^ 2 = S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
      * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [← Valuation.map_pow, fiber_product_construction, Valuation.map_add_eq_of_lt_left _ hR, hM]
  have h_b_eq_2 : S.w d (b * delta_symbol_half D (S.δ d) (-u 2 / u 3) b) ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq; exact valuation_subring_integral_2 hsq.symm
  have weight_nonzero : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hx0 height_of_finite_family_nonneg
  have hbj : S.w d (b * delta_symbol_half D (S.δ d) (-u 2 / u 3) b) = S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ := by
    have hl := congrArg log_cubed_bound hsq
    have ho := congrArg valuation_int_part hsq
    rw [(valuation_of_power_lemma h_b_eq_2 2).1, h_t] at hl
    rw [(valuation_of_power_lemma h_b_eq_2 2).2, h_is_open_t] at ho
    refine gamma_eq_from_invariants h_b_eq_2 weight_nonzero ?_ ?_
    · rw [(valuation_multiplicative_lemma hx0 height_of_finite_family_nonneg).1, hlt]; push_cast at hl; linarith
    · rw [(valuation_multiplicative_lemma hx0 height_of_finite_family_nonneg).2]; push_cast at ho; omega
  have hneg := delta_diff_bounded_by_derivation_h K D (S.w d) (S.δ d) (S.ap d) h_9 (div_ne_zero hu2 hu3) corollary_Q
  rw [← neg_div] at hneg
  have h_j_bound_2 : S.w d (b * (delta_symbol_half D (S.δ d) (-u 2 / u 3) b - delta_symbol_half D (S.δ d) (u 2 / u 3) b)) <
      S.w d (b * delta_symbol_half D (S.δ d) (-u 2 / u 3) b) := by
    rw [hbj, Valuation.map_mul]
    calc S.w d b * S.w d (delta_symbol_half D (S.δ d) (-u 2 / u 3) b - delta_symbol_half D (S.δ d) (u 2 / u 3) b)
        ≤ S.w d b * S.w d (derivative_ratio_valuation_dichotomy_main D b) := mul_le_mul' le_rfl hneg
      _ = S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by rw [← Valuation.map_mul, ← h_approximation_4, h_w_deriv_eq]
      _ < S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ := gamma_order_from_invariants hx0 weight_nonzero
          (by rw [(valuation_multiplicative_lemma hx0 height_of_finite_family_nonneg).1, hlt, add_zero])
          (by rw [(valuation_multiplicative_lemma hx0 height_of_finite_family_nonneg).2]; omega)
  have e2 : b * delta_symbol_half D (S.δ d) (u 2 / u 3) b = b * delta_symbol_half D (S.δ d) (-u 2 / u 3) b -
      b * (delta_symbol_half D (S.δ d) (-u 2 / u 3) b - delta_symbol_half D (S.δ d) (u 2 / u 3) b) := by ring
  rw [e2, Valuation.map_sub_eq_of_lt_left _ h_j_bound_2, hbj]

theorem power_seven_and {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) (d : S.Dir) (hd : cross_pair_norm D (S.w d) (good_tuple_drop 1 u) < pair_sup D (S.w d) u) :
    case_bound D (S.w d) (S.δ d) (good_tuple_drop 1 u) =
      S.w d ((u 0 + u 2) / u 3 * delta_symbol_half D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 ∧
      min_pair_ratio (S.w d) (good_tuple_drop 1 u) = 1 := by
  have hu : sub_equiv_inductive D u := hS.2.1
  obtain ⟨-, hU, hP⟩ := derivation_uniform_weight_properties hS
  have hU' := hU d
  obtain ⟨hnA, hep⟩ := shift_invariance_of_norm_and_f D u (S.w d)
  have e0 : good_tuple_drop 1 u 0 = u 0 := rfl
  have e1 : good_tuple_drop 1 u 1 = u 2 := rfl
  have e2 : good_tuple_drop 1 u 2 = u 1 := rfl
  have ratio_bilinear_derivation_difference : good_tuple_drop 1 u 3 = u 3 := rfl
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hN : norm_sup (S.w d) u ≠ 0 := by rw [← hU' 0]; exact (Valuation.ne_zero_iff _).mpr h0
  have h_last_intro_2 : witt_congruence_pair D (S.w d) (good_tuple_drop 1 u) := by
    refine ⟨hep ▸ hd, ?_, ?_⟩
    · rw [e0, e1]; exact hP d 0 2
    · rw [e0, e1, ratio_bilinear_derivation_difference, hU' 3, ← hU' 2]; exact hP d 0 2
  constructor
  · rw [bounded_height_framework.valuation_dichotomy_main.case_bound, if_pos h_last_intro_2, hnA, ← hU' 3, ← Valuation.map_pow (S.w d) (u 3) 3,
      ← Valuation.map_mul (S.w d)]
    have hA : (∏ i, good_tuple_drop 1 u i) * sum_ratio_term D (S.δ d) (good_tuple_drop 1 u) ^ 7 * u 3 ^ 3 =
        ((u 0 + u 2) / u 3 * delta_symbol_half D (S.δ d) (u 2 / u 3) ((u 0 + u 2) / u 3)) ^ 7 *
          (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) := by
      simp only [sum_ratio_term, Fin.prod_univ_four, e0, e1, e2, ratio_bilinear_derivation_difference]
      field_simp
    have house_one_le_one_house_function_and_theta_polynomials : S.w d (u 0 * u 1 * u 3 ^ 4 / u 2 ^ 6) = 1 := by
      rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow,
        Valuation.map_pow, hU' 0, hU' 1, hU' 3, hU' 2, ← pow_two, ← pow_add,
        div_self (pow_ne_zero _ hN)]
    rw [hA, Valuation.map_mul, house_one_le_one_house_function_and_theta_polynomials, mul_one, Valuation.map_pow]
  · rw [min_pair_ratio, hnA, e0, e1, e2, ratio_bilinear_derivation_difference, hU' 0, hU' 1, hU' 2, hU' 3, max_self, min_self, div_self hN]

theorem valuation_bound_under_derivations {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 1 u) < pair_sup D (S.w d) u) :
    ratio_mod_p u S d ≤ 14 * valuation_int_part (pair_sup D (S.w d) u) + 56 * ball_data_sign S τ d := by
  have hu : sub_equiv_inductive D u := hS.2.1
  have h_derivation_kernel : S.w d 2 < 1 := by
    have h := derivation_weight_strict_monotone S d (g := (2 : F)) (h := 1) (by simpa using S.small)
    simpa using h
  have h_exists_f : q_add_mul_structure (S.w d) (S.δ d) (q d) := hS.2.2.2.2.1 d
  have hsy := hS.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) h_exists_f
  have h_main_result_3 := hS.1.2.1 K F D (good_tuple_drop 1 u) (shift_preserves_condition_valuation_inequality_chain_main hu) (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) h_exists_f
  obtain ⟨_, poly_range_eq_3⟩ := shift_invariance_of_norm_and_f D u (S.w d)
  have h_matrix_eq : total_rank_sum D (S.w d) (S.δ d) u = key_bound D (S.w d) (S.δ d) (good_tuple_drop 1 u) := by
    rw [← hsy.2.1 (Equiv.swap (1 : Fin 4) 2)]
    exact h_main_result_3.2.2 (by rw [poly_range_eq_3]; exact hd)
  obtain ⟨h_bound_26, pairwise_disjoint_x, -⟩ := derivation_uniform_weight_properties hS
  obtain ⟨hc', hlt, hc0⟩ := ratio_relations_under_S hS hτ d
  have hxd : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have ht : 1 < S.w d τ := by
    by_contra hc
    rw [not_lt] at hc
    obtain ⟨he, hn⟩ := f_bound_via_ratios D u (S.w d) hu (pairwise_disjoint_x d)
    have hle : pair_sup D (S.w d) u ≤ cross_pair_norm D (S.w d) (good_tuple_drop 1 u) := by
      rw [he]
      refine le_trans (le_of_eq ?_) hn
      congr 1
      apply max_eq_left
      rw [hc']
      calc S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≤ 1 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) :=
            mul_le_mul_left (pow_le_one' hc 2) _
        _ = _ := one_mul _
    exact absurd hd (not_lt.mpr hle)
  have htd : S.w d τ ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  have h_poly_range_eq_6 : pair_sup D (S.w d) u = (S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 7 := by
    rw [(f_bound_via_ratios D u (S.w d) hu (pairwise_disjoint_x d)).1, hc']
    congr 1
    exact max_eq_right (le_mul_of_one_le_left' (one_le_pow_of_one_le' ht.le 2))
  have h_pow_pos_2 : pair_sup D S.base_valuation u = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
    rw [(f_bound_via_ratios D u S.base_valuation hu h_bound_26).1, hc0, max_self]
  have hcont := hS.1.2.2.1 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d
  have h_threshold_count_nonneg := equals_f_power_14 hS left_kernel_of_one_minus_eps
  obtain ⟨hjs, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := power_seven_and hS d hd
  have construction_bound := S_w_product_formula hS hτ left_kernel_of_one_minus_eps d ht
  have hC : (min_pair_ratio (S.w d) (good_tuple_drop 1 u) * pair_sup D (S.w d) (good_tuple_drop 1 u)) ^ 6 *
      case_bound D (S.w d) (S.δ d) (good_tuple_drop 1 u) ^ 8 ≤ total_rank_sum D (S.w d) (S.δ d) u := by
    rw [h_matrix_eq]
    unfold bounded_height_framework.valuation_dichotomy_main.key_bound
    exact le_max_of_le_right (le_max_left _ _)
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul, poly_range_eq_3, h_poly_range_eq_6, hjs, construction_bound] at hC
  have hA : S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ htd) hxd
  have hB : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ ≠ 0 := mul_ne_zero hxd htd
  have h_indep : (S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 7 ≠ 0 := pow_ne_zero _ hA
  have h_p_adic_completion : (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ) ^ 7 ≠ 0 := pow_ne_zero _ hB
  have index_membership := valuation_multiplicative_lemma (pow_ne_zero 6 h_indep) (pow_ne_zero 8 h_p_adic_completion)
  have h_a_pow_bound := valuation_of_power_lemma h_indep 6
  have h_valuation_lift := valuation_of_power_lemma h_p_adic_completion 8
  have hA' := valuation_of_power_lemma hA 7
  have hB' := valuation_of_power_lemma hB 7
  have h_key_result := valuation_multiplicative_lemma (pow_ne_zero 2 htd) hxd
  have b_le_approximation := valuation_multiplicative_lemma hxd htd
  have height_of_pair_u_one := valuation_of_power_lemma htd 2
  have r_exists_2 : total_rank_sum D (S.w d) (S.δ d) u ≠ 0 := hsy.1
  have hx0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_log_cubed_eq_3 : log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = 98 * log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [hcont, h_threshold_count_nonneg, h_pow_pos_2, ← pow_mul, (valuation_of_power_lemma hx0 _).1, S.size]
    push_cast; ring
  have specialized_chart_implication := equal_primary_valuation_reverses_secondary (mul_ne_zero (pow_ne_zero 6 h_indep) (pow_ne_zero 8 h_p_adic_completion)) r_exists_2 hC (by
    rw [h_log_cubed_eq_3, index_membership.1, h_a_pow_bound.1, h_valuation_lift.1, hA'.1, hB'.1, h_key_result.1, b_le_approximation.1, height_of_pair_u_one.1, hlt]
    push_cast; ring)
  rw [index_membership.2, h_a_pow_bound.2, h_valuation_lift.2, hA'.2, hB'.2, h_key_result.2, b_le_approximation.2, height_of_pair_u_one.2] at specialized_chart_implication
  have h_val_int_part_2 : valuation_int_part (S.w d τ) < 0 := by
    have h1 := equal_primary_valuation_reverses_secondary one_ne_zero htd ht.le (by rw [valuation_of_one_is_zero_valuation_inequality_chain_main_2.1, hlt])
    rw [valuation_of_one_is_zero_valuation_inequality_chain_main_2.2] at h1
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso
      have : S.w d τ ≤ 1 := (valuation_le_iff_characterization htd one_ne_zero).mpr
        (Or.inr ⟨by rw [hlt, valuation_of_one_is_zero_valuation_inequality_chain_main_2.1], by rw [valuation_of_one_is_zero_valuation_inequality_chain_main_2.2, h1]⟩)
      exact absurd ht (not_lt.mpr this)
  have height_eq_one_when_in_ring : S.w d (τ + 1) = S.w d τ :=
    Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact ht)
  have hk : ball_data_sign S τ d = -valuation_int_part (S.w d τ) := by
    unfold ball_data_sign
    rw [height_eq_one_when_in_ring]
    omega
  have eventually_near_zero_2 : ratio_mod_p u S d = valuation_int_part (total_rank_sum D (S.w d) (S.δ d) u) := rfl
  rw [eventually_near_zero_2, hk, h_poly_range_eq_6, (valuation_of_power_lemma hA 7).2, h_key_result.2, height_of_pair_u_one.2]
  push_cast at specialized_chart_implication ⊢
  linarith

theorem le_iff_valued_comparison {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ≤ y ↔ log_cubed_bound x < log_cubed_bound y ∨ (log_cubed_bound x = log_cubed_bound y ∧ valuation_int_part y ≤ valuation_int_part x) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  rw [← Multiplicative.toAdd_le]
  exact Prod.Lex.le_iff

theorem valuation_mul_additive_valuation_inequality_chain_main {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log_cubed_bound (x * y) = log_cubed_bound x + log_cubed_bound y ∧ valuation_int_part (x * y) = valuation_int_part x + valuation_int_part y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
  exact ⟨rfl, neg_add _ _⟩

theorem valuation_one_trivial_valuation_inequality_chain_main : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  have h : (1 : Γ) ≠ 0 := one_ne_zero
  have := valuation_mul_additive_valuation_inequality_chain_main h h
  rw [one_mul] at this
  constructor <;> linarith [this.1, this.2]

theorem valuation_pow_additive_valuation_inequality_chain_main {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    log_cubed_bound (x ^ n) = n * log_cubed_bound x ∧ valuation_int_part (x ^ n) = n * valuation_int_part x := by
  induction n with
  | zero => simpa using valuation_one_trivial_valuation_inequality_chain_main
  | succ n ih =>
    rw [pow_succ]
    obtain ⟨h1, h2⟩ := valuation_mul_additive_valuation_inequality_chain_main (pow_ne_zero n hx) hx
    rw [h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem strict_lt_of_first_val_smaller {x y : Γ} (hy : y ≠ 0) (h : log_cubed_bound x < log_cubed_bound y) : x < y := by
  by_cases hx : x = 0
  · subst hx; exact zero_lt_iff.mpr hy
  · refine lt_of_not_ge fun hyx => ?_
    rcases (le_iff_valued_comparison hy hx).mp hyx with h' | ⟨h', _⟩ <;> linarith

theorem strict_lt_of_equal_second_val {x y : Γ} (hx : x ≠ 0) (hxo : valuation_int_part x = 0) (hyo : valuation_int_part y = 0) (h : x < y) :
    log_cubed_bound x < log_cubed_bound y := by
  have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rcases (le_iff_valued_comparison hx hy).mp h.le with h' | ⟨h', _⟩
  · exact h'
  · exact absurd h (not_lt.mpr ((le_iff_valued_comparison hy hx).mpr (Or.inr ⟨h'.symm, by omega⟩)))

theorem second_val_anti_mono {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : log_cubed_bound x = log_cubed_bound y) (h : x ≤ y) :
    valuation_int_part y ≤ valuation_int_part x := by
  rcases (le_iff_valued_comparison hx hy).mp h with h' | ⟨_, h'⟩
  · linarith
  · exact h'

theorem derivation_preserves_val_order {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) {x y : F} (h : S.base_valuation x < S.base_valuation y) (d : S.Dir) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have h_directed : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr h_directed
  apply strict_lt_of_first_val_smaller h_directed
  rw [S.size d x, S.size d y]
  exact strict_lt_of_equal_second_val ((Valuation.ne_zero_iff _).mpr hx) (S.valuation_int_zero x) (S.valuation_int_zero y) h

theorem derivation_equal_val_on_close {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) {x y : F} (h : S.base_valuation (x - y) < S.base_valuation y) (d : S.Dir) : S.w d x = S.w d y := by
  have h' := derivation_preserves_val_order S h d
  calc S.w d x = S.w d ((x - y) + y) := by rw [sub_add_cancel]
    _ = S.w d y := Valuation.map_add_eq_of_lt_right _ h'

theorem equal_valuation_tuple_uniform {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) {u : Fin 4 → F} (hO : all_sums_small S.base_valuation u) :
    (∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u) ∧ ∀ d i, S.w d (u i) = S.w d (u 3) := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty (fun i => S.base_valuation (u i))
  have hj' : norm_sup S.base_valuation u = S.base_valuation (u j) := hj
  have h1 : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u := by
    intro i
    have h : S.base_valuation (u i - -u j) < S.base_valuation (-u j) := by
      rw [sub_neg_eq_add, Valuation.map_neg, ← hj']; exact hO i j
    rw [Valuation.map_eq_of_sub_lt S.base_valuation h, Valuation.map_neg, hj']
  refine ⟨h1, fun d i => ?_⟩
  have h : S.base_valuation (u i - -u 3) < S.base_valuation (-u 3) := by
    rw [sub_neg_eq_add, Valuation.map_neg, h1 3]; exact hO i 3
  rw [derivation_equal_val_on_close S h d, Valuation.map_neg]

theorem min_valuation_of_constant_tuple {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ)
    (h : ∀ i, w (u i) = c) : norm_sup w u = c := by
  show Finset.univ.sup (fun i => w (u i)) = c
  rw [show (fun i => w (u i)) = fun _ => c from funext h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem special_tuple_perm_invariant {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : valuation_dichotomy_main.sub_equiv_inductive D u) (σ : Perm (Fin 4)) : valuation_dichotomy_main.sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem pairwise_ratio_valuation_formula {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (c : Γ) (hc : c ≠ 0) (h : ∀ i, w (u i) = c) (i j : Fin 4) :
    valuation_dichotomy_main.pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
  unfold valuation_dichotomy_main.pp
  rw [min_valuation_of_constant_tuple w u c h, map_mul, map_mul, map_pow, h i, h j, ← sq, mul_div_right_comm,
    div_self (pow_ne_zero 2 hc), one_mul]

theorem perm_invariant_valuation_inequality_chain_main_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (hn : norm_sup w (u ∘ σ) = norm_sup w u) :
    valuation_dichotomy_main.pair_sup D w (u ∘ σ) = valuation_dichotomy_main.pair_sup D w u := by
  have hp : ∀ i j, valuation_dichotomy_main.pp D w (u ∘ σ) i j = valuation_dichotomy_main.pp D w u (σ i) (σ j) := by
    intro i j; unfold valuation_dichotomy_main.pp; rw [hn]; rfl
  unfold valuation_dichotomy_main.pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [hp] using this

theorem quotient_subtractive_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold derivative_ratio_valuation_dichotomy_main
  rw [h]
  field_simp
  ring

theorem valuation_of_ratio_to_seventh_power {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {τ : F} (hu : valuation_dichotomy_main.sub_equiv_inductive D u)
    (valuation_bound_submodule_2 : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u) (hτ : tau_normalization_condition u S τ) :
    valuation_dichotomy_main.pair_sup D S.base_valuation u = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
  have hnA : norm_sup S.base_valuation u ≠ 0 := by rw [← valuation_bound_submodule_2 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hg : ∀ k, S.base_valuation (u k / u 3) = 1 := fun k => by rw [map_div₀, valuation_bound_submodule_2 k, valuation_bound_submodule_2 3, div_self hnA]
  have hom : ∀ k, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 3)) = S.base_valuation (D (u k / u 3)) := fun k => by
    unfold derivative_ratio_valuation_dichotomy_main; rw [map_div₀, hg k, div_one]
  have hc : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have h := hτ.2.1
    have e : derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) =
        (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) + τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le h.le ?_)
    rw [map_mul, map_pow, hτ.2.2.1, one_pow, one_mul]
  have hsum : D (u 0 / u 3) = -(D (u 1 / u 3) + D (u 2 / u 3)) := by
    have h3 := hu.ne 3
    have e : u 0 / u 3 = -1 - u 1 / u 3 - u 2 / u 3 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_sub, map_neg, Derivation.map_one_eq_zero]
    ring
  have hb : ∀ k, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u k / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    intro k
    fin_cases k
    · show S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ≤ _
      rw [hom 0, hsum, Valuation.map_neg]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [← hom 1]
      · rw [← hom 2]; exact hc
    · exact le_rfl
    · exact hc
    · show S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 3 / u 3)) ≤ _
      rw [div_self (hu.ne 3)]
      unfold derivative_ratio_valuation_dichotomy_main
      rw [Derivation.map_one_eq_zero, zero_div, Valuation.map_zero]
      exact zero_le
  have hle : valuation_dichotomy_main.pp D S.base_valuation u 1 3 ≤ valuation_dichotomy_main.pair_sup D S.base_valuation u :=
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2) (Finset.mem_univ (1, 3))
  rw [pairwise_ratio_valuation_formula D S.base_valuation u _ hnA valuation_bound_submodule_2] at hle
  refine le_antisymm ?_ hle
  unfold valuation_dichotomy_main.pair_sup
  refine Finset.sup_le fun c _ => ?_
  show valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2 ≤ _
  rw [pairwise_ratio_valuation_formula D S.base_valuation u _ hnA valuation_bound_submodule_2]
  refine pow_le_pow_left' ?_ 7
  rw [← div_div_div_cancel_right₀ (hu.ne 3) (u c.1) (u c.2),
    quotient_subtractive_valuation_inequality_chain_main D (div_ne_zero (hu.ne _) (hu.ne 3)) (div_ne_zero (hu.ne _) (hu.ne 3)),
    sub_eq_add_neg]
  exact (Valuation.map_add _ _ _).trans (max_le (hb _) (by rw [Valuation.map_neg]; exact hb _))

namespace symbol_valuation_bounds

theorem valuation_monotone_symbol_valuation_bounds {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : log_cubed_bound x ≤ log_cubed_bound y := by
  rcases (le_iff_valued_comparison hx hy).mp h with h' | ⟨h', _⟩
  · exact h'.le
  · exact h'.le

theorem valuation_bound_seventh_power {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {τ : F} (hu : valuation_dichotomy_main.sub_equiv_inductive D u)
    (valuation_bound_submodule_2 : ∀ i, S.base_valuation (u i) = norm_sup S.base_valuation u) (h_det_nonzero : ∀ d i, S.w d (u i) = S.w d (u 3))
    (hτ : tau_normalization_condition u S τ) (d : S.Dir) (kernel_nonzero_3 : valuation_dichotomy_main.pair_sup D (S.w d) u ≠ 0) :
    log_cubed_bound (valuation_dichotomy_main.pair_sup D (S.w d) u) ≤ 7 * log_cubed_bound (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
  have h_val_ne_zero_2 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hnA : norm_sup S.base_valuation u ≠ 0 := by rw [← valuation_bound_submodule_2 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D (S.w d) u c.1 c.2)
  have he : valuation_dichotomy_main.pair_sup D (S.w d) u = S.w d (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ^ 7 := by
    rw [← pairwise_ratio_valuation_formula D (S.w d) u _ h_val_ne_zero_2 (h_det_nonzero d)]; exact hc
  have hom : derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2) ≠ 0 := by
    intro h; rw [he, h, Valuation.map_zero, zero_pow (by norm_num)] at kernel_nonzero_3; exact kernel_nonzero_3 rfl
  have hw0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hom
  have ha0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hle : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u c.1 / u c.2)) ^ 7 ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 := by
    rw [← pairwise_ratio_valuation_formula D S.base_valuation u _ hnA valuation_bound_submodule_2, ← valuation_of_ratio_to_seventh_power hu valuation_bound_submodule_2 hτ]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2)
      (Finset.mem_univ c)
  have h7 := valuation_monotone_symbol_valuation_bounds (pow_ne_zero 7 hw0) (pow_ne_zero 7 ha0) hle
  rw [(valuation_pow_additive_valuation_inequality_chain_main hw0 7).1, (valuation_pow_additive_valuation_inequality_chain_main ha0 7).1] at h7
  rw [he, (valuation_pow_additive_valuation_inequality_chain_main ((Valuation.ne_zero_iff _).mpr hom) 7).1, S.size d]
  exact_mod_cast h7

theorem valuation_strict_inequality_and_ratio_identity {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 2 u) < pair_sup D (S.w d) u) :
    S.w d (τ + 1) < 1 ∧
      S.w d (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  obtain ⟨valuation_bound_submodule_2, h_det_nonzero⟩ := equal_valuation_tuple_uniform S hS.2.2.2.2.2.2.2
  have hu : valuation_dichotomy_main.sub_equiv_inductive D u := hS.2.1
  have h_val_ne_zero_2 : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_fderiv2_bound : S.base_valuation ((τ - 1) - (τ + 1)) < S.base_valuation (τ + 1) := by
    rw [hτ.2.2.2, show (τ - 1) - (τ + 1) = -(2 : F) by ring, Valuation.map_neg]
    have := S.small
    simpa using this
  have result_component : S.w d (τ - 1) = S.w d (τ + 1) := derivation_equal_val_on_close S h_fderiv2_bound d
  have hom : derivative_ratio_valuation_dichotomy_main D (u 2 / u 1) =
      (τ + 1) * (τ - 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) + (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [← div_div_div_cancel_right₀ (hu.ne 3) (u 2) (u 1),
      quotient_subtractive_valuation_inequality_chain_main D (div_ne_zero (hu.ne 2) (hu.ne 3)) (div_ne_zero (hu.ne 1) (hu.ne 3))]
    ring
  have hE : S.w d (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) <
      S.w d ((τ + 1) * (τ - 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have h0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) <
        S.base_valuation ((τ + 1) * (τ - 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      rw [map_mul, map_mul, Valuation.map_eq_of_sub_lt _ h_fderiv2_bound, hτ.2.2.2, one_mul, one_mul]
      exact hτ.2.1
    exact derivation_preserves_val_order S h0 d
  have cone_witt_cond : S.w d (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) = S.w d (τ + 1) ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [hom, Valuation.map_add_eq_of_lt_left _ hE, map_mul, map_mul, result_component, sq]
  refine ⟨?_, cone_witt_cond⟩
  by_contra hlt
  rw [not_lt] at hlt
  have hτ1 : S.w d (τ + 1) ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hlt)
  have ha : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h_log_cubed_zero : log_cubed_bound (S.w d (τ + 1)) = 0 := by rw [S.size, hτ.2.2.2]; exact valuation_one_trivial_valuation_inequality_chain_main.1
  have h_val_ge_one : valuation_int_part (S.w d (τ + 1)) ≤ 0 := by
    have := second_val_anti_mono one_ne_zero hτ1 (by rw [h_log_cubed_zero, valuation_one_trivial_valuation_inequality_chain_main.1]) hlt
    rwa [valuation_one_trivial_valuation_inequality_chain_main.2] at this
  have valuation_decreasing : valuation_int_part (S.w d (τ + 1)) ≤ min 0 (valuation_int_part (S.w d τ)) := by
    refine le_min h_val_ge_one ?_
    by_cases hneg : valuation_int_part (S.w d τ) < 0
    · have g_nonzero_tau : S.w d τ ≠ 0 := by intro h; rw [h] at hneg; simp [valuation_int_part] at hneg
      have hgt : S.w d 1 < S.w d τ :=   by
        rw [Valuation.map_one]
        refine lt_of_not_ge fun hle     => ?_
        rcases (le_iff_valued_comparison g_nonzero_tau         one_ne_zero).mp hle with h | ⟨_, h'⟩
        · rw [S.size, hτ.2.2.1, valuation_one_trivial_valuation_inequality_chain_main.1] at h; exact lt_irrefl _ h
        · rw [valuation_one_trivial_valuation_inequality_chain_main.2] at h';         omega
      exact (congrArg valuation_int_part (Valuation.map_add_eq_of_lt_left _ hgt)).le
    · rw [not_lt] at hneg; exact h_val_ge_one.trans hneg
  have h_log_height_nonneg_3 : S.w d (τ + 1) ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hτ1) ha
  have hnn : (S.w d (τ + 1) ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 7 ≤
      valuation_dichotomy_main.cross_pair_norm D (S.w d) (good_tuple_drop 2 u) := by
    refine le_trans ?_ (le_max_right _ _)
    rw [pairwise_ratio_valuation_formula D (S.w d) (good_tuple_drop 2 u) (S.w d (u 3)) h_val_ne_zero_2 (fun i => h_det_nonzero d _), ← cone_witt_cond]
    exact le_of_eq (by simp [good_tuple_drop, Equiv.swap_apply_def])
  have kernel_nonzero_3 : valuation_dichotomy_main.pair_sup D (S.w d) u ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have h_val_bound_16 := valuation_bound_seventh_power hu valuation_bound_submodule_2 h_det_nonzero hτ d kernel_nonzero_3
  have order_hom_formula_2 := order_hom_formula hS hτ d
  obtain ⟨hm1, exponential_inverse_for_level_two⟩ := valuation_mul_additive_valuation_inequality_chain_main (pow_ne_zero 2 hτ1) ha
  obtain ⟨integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one⟩ := valuation_pow_additive_valuation_inequality_chain_main hτ1 2
  obtain ⟨hp1, hp2⟩ := valuation_pow_additive_valuation_inequality_chain_main h_log_height_nonneg_3 7
  have hla : log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) = log_cubed_bound (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := S.size d _
  have hep : valuation_dichotomy_main.pair_sup D (S.w d) u ≤ (S.w d (τ + 1) ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 7 := by
    rw [le_iff_valued_comparison kernel_nonzero_3 (pow_ne_zero 7 h_log_height_nonneg_3), hp1, hp2, hm1, exponential_inverse_for_level_two, integral_valued_implies_bounded_denominator, norm_inv_two_rat_le_one, h_log_cubed_zero]
    push_cast at h_val_bound_16 order_hom_formula_2 ⊢
    rcases lt_or_eq_of_le h_val_bound_16 with h | h
    · left; linarith
    · right; constructor
      · linarith
      · rw [order_hom_formula_2]; nlinarith [valuation_decreasing]
  exact absurd (lt_of_lt_of_le hd (hep.trans hnn)) (lt_irrefl _)

theorem symbol_product_rule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    symbol D δ (g * g') h - symbol D δ g h - symbol D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * derivative_ratio_valuation_dichotomy_main D h := by
  unfold symbol derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem symbol_neg_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {h : F} (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    symbol D δ (-1) h = -δ (-1) * derivative_ratio_valuation_dichotomy_main D h := by
  unfold symbol derivative_ratio_valuation_dichotomy_main
  rw [map_neg, Derivation.map_one_eq_zero]
  field_simp
  ring

theorem valuation_delta_neg_one_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h0 := hA.mul 0 0
  have h1 := hA.mul 1 1
  have hs := hA.add 1 (-1)
  simp only [Nat.cast_ofNat, mul_zero, zero_mul, sub_zero, Valuation.map_zero,
    Valuation.map_one, mul_one, one_mul, add_neg_cancel, Valuation.map_neg, max_self] at h0 h1 hs
  have moller_character_formula : δ 0 = 0 := by simpa using h0
  rw [moller_character_formula, zero_sub] at hs
  have h_coeff_eq_9 : w (δ 1) ≤ w 2 := by
    have e : δ 1 = -(δ 1 - δ 1 - δ 1) := by ring
    rw [e, Valuation.map_neg]; exact h1
  have e : δ (-1) = -(-δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ h_coeff_eq_9)
  rw [Valuation.map_neg]; exact hs

theorem valuation_div_two_bound_symbol_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (h2 : (2 : F) ≠ 0)
    (a x : F) (ha : w a ≤ w 2) : w (a * x / 2) ≤ w x := by
  have ht : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr h2
  rw [map_div₀, map_mul, div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm (w x)]
  gcongr

theorem symbol_valuation_bounds_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) {g g' h : F} (hg : g ≠ 0) (hg' : g' ≠ 0)
    (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) ∧
      w (delta_symbol_half D δ (-1) h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  by_cases h2 : (2 : F) = 0
  · simp [delta_symbol_half, h2]
  have e1 : delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * derivative_ratio_valuation_dichotomy_main D h / 2 := by
    rw [← symbol_product_rule D δ hg hg' height_bound_with_discriminant_height_and_lattice_definitions]; unfold delta_symbol_half; ring
  have e2 : delta_symbol_half D δ (-1) h = -δ (-1) * derivative_ratio_valuation_dichotomy_main D h / 2 := by
    unfold delta_symbol_half; rw [symbol_neg_one D δ height_bound_with_discriminant_height_and_lattice_definitions]
  rw [e1, e2]
  refine ⟨valuation_div_two_bound_symbol_valuation_bounds w h2 _ _ ?_, valuation_div_two_bound_symbol_valuation_bounds w h2 _ _ ?_⟩
  · have hm := hA.mul g g'
    rw [Nat.cast_ofNat] at hm
    have hgg : w (g * g') ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hg hg')
    rw [map_div₀, div_le_iff₀ (zero_lt_iff.mpr hgg), map_mul w g g']
    exact hm
  · rw [Valuation.map_neg]; exact valuation_delta_neg_one_bound w δ hA

theorem symbol_difference_valuation_bound_symbol_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    S.base_valuation (delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h) ≤ max (S.base_valuation (derivative_ratio_valuation_dichotomy_main D g)) (S.base_valuation (derivative_ratio_valuation_dichotomy_main D h)) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have c_lt_two_pow : ((2 : ℕ) : F) = 2 := by norm_num
  simp only [c_lt_two_pow] at hφ
  have hsym : symbol D (S.δ d) g h - symbol D S.δ0 g h =
      (S.δ d g - S.δ0 g - φ * D g) / g * derivative_ratio_valuation_dichotomy_main D h - (S.δ d h - S.δ0 h - φ * D h) / h * derivative_ratio_valuation_dichotomy_main D g := by
    simp only [symbol, derivative_ratio_valuation_dichotomy_main]
    field_simp
    ring
  have v_le_bound_expr : delta_symbol_half D (S.δ d) g h - delta_symbol_half D S.δ0 g h =
      ((S.δ d g - S.δ0 g - φ * D g) / g * derivative_ratio_valuation_dichotomy_main D h -
        (S.δ d h - S.δ0 h - φ * D h) / h * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
    simp only [delta_symbol_half]
    rw [← sub_div, hsym]
  rw [v_le_bound_expr]
  by_cases h2 : (2 : F) = 0
  · rw [h2, div_zero, Valuation.map_zero]
    exact zero_le
  have exists_lift_with_decomposition : S.base_valuation 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hq : ∀ x : F, x ≠ 0 → S.base_valuation ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.base_valuation 2 := by
    intro x hx
    have hwx : S.base_valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 hwx)]
    exact hφ x
  rw [Valuation.map_div, div_le_iff₀ (zero_lt_iff.2 exists_lift_with_decomposition)]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) (hq g hg)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) (hq h height_bound_with_discriminant_height_and_lattice_definitions)

theorem power_seven_monotone {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_pow_le_pow_left₀ (by norm_num) zero_le h

theorem valuation_unit_mul_invariant_symbol_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {s : F} (hs : s ^ 2 = 1) (x : F) : derivative_ratio_valuation_dichotomy_main D (s * x) = derivative_ratio_valuation_dichotomy_main D x := by
  have h : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h with h | h
  · rw [sub_eq_zero.mp h, one_mul]
  · rw [eq_neg_of_add_eq_zero_left h]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [neg_one_mul, map_neg, neg_div_neg_eq]

theorem symbol_antisymmetric {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  simp only [delta_symbol_half, symbol]
  ring

theorem symbol_self_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  simp only [delta_symbol_half, symbol, sub_self, zero_div]

theorem symbol_one_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) {h : F}
    (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) : w (delta_symbol_half D δ 1 h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e := (symbol_valuation_bounds_2 D w δ hA one_ne_zero one_ne_zero height_bound_with_discriminant_height_and_lattice_definitions).1
  rwa [one_mul, show delta_symbol_half D δ 1 h - delta_symbol_half D δ 1 h - delta_symbol_half D δ 1 h = -delta_symbol_half D δ 1 h by ring,
    Valuation.map_neg] at e

theorem symbol_product_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) {A : Γ} (hom : w (derivative_ratio_valuation_dichotomy_main D h) ≤ A)
    (h1 : w (delta_symbol_half D δ g h) ≤ A) (h2 : w (delta_symbol_half D δ g' h) ≤ A) : w (delta_symbol_half D δ (g * g') h) ≤ A := by
  have e := (symbol_valuation_bounds_2 D w δ hA hg hg' height_bound_with_discriminant_height_and_lattice_definitions).1
  rw [show delta_symbol_half D δ (g * g') h =
      (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) + delta_symbol_half D δ g h + delta_symbol_half D δ g' h by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le ((Valuation.map_add _ _ _).trans (max_le (e.trans hom) h1)) h2)

theorem valuation_bound_inverse_element {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) {g h : F}
    (hg : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) {A : Γ} (hom : w (derivative_ratio_valuation_dichotomy_main D h) ≤ A) (h1 : w (delta_symbol_half D δ g h) ≤ A) :
    w (delta_symbol_half D δ g⁻¹ h) ≤ A := by
  have e := (symbol_valuation_bounds_2 D w δ hA hg (inv_ne_zero hg) height_bound_with_discriminant_height_and_lattice_definitions).1
  rw [mul_inv_cancel₀ hg] at e
  have e1 := symbol_one_valuation_bound D w δ hA height_bound_with_discriminant_height_and_lattice_definitions
  rw [show delta_symbol_half D δ g⁻¹ h =
      delta_symbol_half D δ 1 h - (delta_symbol_half D δ 1 h - delta_symbol_half D δ g h - delta_symbol_half D δ g⁻¹ h) - delta_symbol_half D δ g h by ring]
  exact (Valuation.map_sub _ _ _).trans
    (max_le ((Valuation.map_sub _ _ _).trans (max_le (e1.trans hom) (e.trans hom))) h1)

theorem valuation_bound_sign_element {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) {s h : F}
    (hs : s ^ 2 = 1) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) : w (delta_symbol_half D δ s h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have h' : (s - 1) * (s + 1) = 0 := by linear_combination hs
  rcases mul_eq_zero.mp h' with h' | h'
  · rw [sub_eq_zero.mp h']
    exact symbol_one_valuation_bound D w δ hA height_bound_with_discriminant_height_and_lattice_definitions
  · rw [eq_neg_of_add_eq_zero_left h']
    exact (symbol_valuation_bounds_2 D w δ hA one_ne_zero one_ne_zero height_bound_with_discriminant_height_and_lattice_definitions).2

theorem valuation_bound_ratio_sign_element {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) {s a b h : F}
    (hs : s ^ 2 = 1) (ha : a ≠ 0) (hb : b ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) {A : Γ} (hom : w (derivative_ratio_valuation_dichotomy_main D h) ≤ A)
    (h1 : w (delta_symbol_half D δ a h) ≤ A) (h2 : w (delta_symbol_half D δ b h) ≤ A) : w (delta_symbol_half D δ (s * (a / b)) h) ≤ A := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  rw [div_eq_mul_inv]
  refine symbol_product_valuation_bound D w δ hA hs0 (mul_ne_zero ha (inv_ne_zero hb)) height_bound_with_discriminant_height_and_lattice_definitions hom
    ((valuation_bound_sign_element D w δ hA hs height_bound_with_discriminant_height_and_lattice_definitions).trans hom) ?_
  exact symbol_product_valuation_bound D w δ hA ha (inv_ne_zero hb) height_bound_with_discriminant_height_and_lattice_definitions hom h1
    (valuation_bound_inverse_element D w δ hA hb height_bound_with_discriminant_height_and_lattice_definitions hom h2)

theorem equal_valuation_power_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) (c : Γ) (hc : c ≠ 0)
    (h : ∀ i, w (v i) = c) : valuation_dichotomy_main.product_weight D w δ v = w (delta_symbol_half D δ (v 1 / v 3) (v 2 / v 3)) ^ 7 := by
  unfold valuation_dichotomy_main.product_weight
  rw [min_valuation_of_constant_tuple w v c h, map_mul, map_pow, map_prod]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_div_cancel_left₀ _ (pow_ne_zero 4 hc)

theorem valuation_ratio_and_sign_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) :
    (∀ i j, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ∧
      ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
        S.base_valuation (delta_symbol_half D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ∧
          ∀ d, S.base_valuation (delta_symbol_half D (S.δ d) (s * (u i / u j)) (t * (u k / u l))) ≤
            S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
  have hu : valuation_dichotomy_main.sub_equiv_inductive D u := hS.2.1
  obtain ⟨valuation_bound_submodule_2, -⟩ := equal_valuation_tuple_uniform S hS.2.2.2.2.2.2.2
  have hnA : norm_sup S.base_valuation u ≠ 0 := by rw [← valuation_bound_submodule_2 3]; exact (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have hep := valuation_of_ratio_to_seventh_power hu valuation_bound_submodule_2 hτ
  have hom : ∀ i j, S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    intro i j
    have hle : valuation_dichotomy_main.pp D S.base_valuation u i j ≤ valuation_dichotomy_main.pair_sup D S.base_valuation u :=
      Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D S.base_valuation u c.1 c.2)
        (Finset.mem_univ (i, j))
    rw [pairwise_ratio_valuation_formula D S.base_valuation u _ hnA valuation_bound_submodule_2, hep] at hle
    exact power_seven_monotone hle
  have hk : ∀ k : Fin 4, S.base_valuation (delta_symbol_half D S.δ0 ((u ∘ Equiv.swap 0 k) 1 / (u ∘ Equiv.swap 0 k) 3)
      ((u ∘ Equiv.swap 0 k) 2 / (u ∘ Equiv.swap 0 k) 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    intro k
    have h1 : valuation_dichotomy_main.product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k) ≤ sup_swap_valuation D S.base_valuation S.δ0 u :=
      Finset.le_sup (f := fun k : Fin 4 => valuation_dichotomy_main.product_weight D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k))
        (Finset.mem_univ k)
    rw [equal_valuation_power_identity D S.base_valuation S.δ0 (u ∘ Equiv.swap 0 k) _ hnA (fun i => valuation_bound_submodule_2 _)] at h1
    exact power_seven_monotone ((h1.trans left_kernel_of_one_minus_eps).trans_eq hep)
  have sum_three_permuted_u_equals_one : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    simpa using hk 0
  have r1 : S.base_valuation (delta_symbol_half D S.δ0 (u 0 / u 3) (u 2 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 1
  have r2 : S.base_valuation (delta_symbol_half D S.δ0 (u 1 / u 3) (u 0 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    simpa [Equiv.swap_apply_of_ne_of_ne] using hk 2
  have hr : ∀ a, u a / u 3 ≠ 0 := fun a => div_ne_zero (hu.ne a) (hu.ne 3)
  have swap_flag : ∀ g h : F, S.base_valuation (delta_symbol_half D S.δ0 g h) = S.base_valuation (delta_symbol_half D S.δ0 h g) := fun g h => by
    rw [symbol_antisymmetric, Valuation.map_neg]
  have base : ∀ a b : Fin 4, S.base_valuation (delta_symbol_half D S.δ0 (u a / u 3) (u b / u 3)) ≤
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have h_inter_prop : u 3 / u 3 = 1 := div_self (hu.ne 3)
    have zero : ∀ g, S.base_valuation (delta_symbol_half D S.δ0 g g) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := fun g => by
      rw [symbol_self_zero, Valuation.map_zero]; exact zero_le
    have one : ∀ b, S.base_valuation (delta_symbol_half D S.δ0 (u 3 / u 3) (u b / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) :=
      fun b => by
        rw [h_inter_prop]; exact (symbol_one_valuation_bound D S.base_valuation S.δ0 S.alpha_idempotent_on_projection (hr b)).trans (hom b 3)
    have one' : ∀ a, S.base_valuation (delta_symbol_half D S.δ0 (u a / u 3) (u 3 / u 3)) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) :=
      fun a => (swap_flag _ _).trans_le (one a)
    intro a b
    match a, b with
    | 0, 0 => exact zero _
    | 0, 1 => exact (swap_flag _ _).trans_le r2
    | 0, 2 => exact r1
    | 0, 3 => exact one' _
    | 1, 0 => exact r2
    | 1, 1 => exact zero _
    | 1, 2 => exact sum_three_permuted_u_equals_one
    | 1, 3 => exact one' _
    | 2, 0 => exact (swap_flag _ _).trans_le r1
    | 2, 1 => exact (swap_flag _ _).trans_le sum_three_permuted_u_equals_one
    | 2, 2 => exact zero _
    | 2, 3 => exact one' _
    | 3, 0 => exact one _
    | 3, 1 => exact one _
    | 3, 2 => exact one _
    | 3, 3 => exact zero _
  have gen : ∀ s t : F, s ^ 2 = 1 → t ^ 2 = 1 → ∀ i j k l,
      S.base_valuation (delta_symbol_half D S.δ0 (s * (u i / u j)) (t * (u k / u l))) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    intro s t hs ht i j k l
    have q : ∀ a b, u a / u b = (u a / u 3) / (u b / u 3) := fun a b =>
      (div_div_div_cancel_right₀ (hu.ne 3) _ _).symm
    have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; norm_num at ht
    have hh : t * (u k / u l) ≠ 0 := mul_ne_zero height_of_finite_family_nonneg (div_ne_zero (hu.ne k) (hu.ne l))
    have log_growth_eq : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (t * (u k / u l))) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      rw [valuation_unit_mul_invariant_symbol_valuation_bounds D ht]; exact hom k l
    have transitive_from_structure : ∀ a, S.base_valuation (delta_symbol_half D S.δ0 (u a / u 3) (t * (u k / u l))) ≤
        S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      intro a
      rw [swap_flag, q k l]
      exact valuation_bound_ratio_sign_element D S.base_valuation S.δ0 S.alpha_idempotent_on_projection ht (hr k) (hr l) (hr a) (hom a 3)
        (base k a) (base l a)
    rw [q i j]
    exact valuation_bound_ratio_sign_element D S.base_valuation S.δ0 S.alpha_idempotent_on_projection hs (hr i) (hr j) hh log_growth_eq (transitive_from_structure i) (transitive_from_structure j)
  refine ⟨hom, fun s t hs ht i j k l => ⟨gen s t hs ht i j k l, fun d => ?_⟩⟩
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; norm_num at ht
  have hC := symbol_difference_valuation_bound_symbol_valuation_bounds S d (mul_ne_zero hs0 (div_ne_zero (hu.ne i) (hu.ne j)))
    (mul_ne_zero height_of_finite_family_nonneg (div_ne_zero (hu.ne k) (hu.ne l)))
  rw [valuation_unit_mul_invariant_symbol_valuation_bounds D hs, valuation_unit_mul_invariant_symbol_valuation_bounds D ht] at hC
  rw [show delta_symbol_half D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) =
      (delta_symbol_half D (S.δ d) (s * (u i / u j)) (t * (u k / u l)) -
        delta_symbol_half D S.δ0 (s * (u i / u j)) (t * (u k / u l))) +
        delta_symbol_half D S.δ0 (s * (u i / u j)) (t * (u k / u l)) by ring]
  exact (Valuation.map_add _ _ _).trans
    (max_le (hC.trans (max_le (hom i j) (hom k l))) (gen s t hs ht i j k l))

theorem derivation_expression_valuation_strict_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir) :
    S.base_valuation (specific_cross_term D (S.δ d) (q d) u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
  have hu : valuation_dichotomy_main.sub_equiv_inductive D u := hS.2.1
  have valuation_bound_submodule_2 := (equal_valuation_tuple_uniform S hS.2.2.2.2.2.2.2).1
  have hep := valuation_of_ratio_to_seventh_power (S := S) hu valuation_bound_submodule_2 hτ
  have ha0 : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have h0 : S.base_valuation (specific_cross_term D S.δ0 q0 u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    have hA := seventh_power_bound_main hS
    rw [max_eq_left left_kernel_of_one_minus_eps, hep, ← pow_mul, mul_comm 7 2, pow_mul] at hA
    exact lt_of_pow_lt_pow_left' 7 hA
  have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 1)) (hu.ne 3)
  have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hu.ne 2)) (hu.ne 3)
  have hU := hS.1.1.2.2.2 K F D u hu S q0 q hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 d _ _ hg hh'
  obtain ⟨hD1, local_cont_diff_congruence_2⟩ := valuation_ratio_and_sign_bounds hS hτ left_kernel_of_one_minus_eps
  have hneg : ∀ x : F, -x = (-1) * x := fun x => by ring
  have hom : ∀ x : F, derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
    intro x; unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]
  have hs : size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    unfold size
    refine max_le ?_ (max_le ?_ ?_)
    · rw [neg_div (u 3) (u 1), neg_div (u 3) (u 2), hneg (u 1 / u 3), hneg (u 2 / u 3)]
      exact (local_cont_diff_congruence_2 (-1) (-1) (by norm_num) (by norm_num) 1 3 2 3).1
    · rw [neg_div, hom]
    · rw [neg_div, hom]; exact hD1 2 3
  have h2 : S.base_valuation 2 < 1 := by have := S.small; simpa using this
  have hpos : 0 < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 ha0)
  have hdiff : S.base_valuation (specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    refine lt_of_le_of_lt hU ?_
    calc S.base_valuation 2 * size D S.base_valuation S.δ0 (-u 1 / u 3) (-u 2 / u 3) ^ 2
        ≤ S.base_valuation 2 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := mul_le_mul_right (pow_le_pow_left' hs 2) _
      _ < 1 * S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := mul_lt_mul_of_pos_right h2 hpos
      _ = S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := one_mul _
  calc S.base_valuation (specific_cross_term D (S.δ d) (q d) u)
      = S.base_valuation ((specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u) + specific_cross_term D S.δ0 q0 u) := by rw [sub_add_cancel]
    _ ≤ max (S.base_valuation (specific_cross_term D (S.δ d) (q d) u - specific_cross_term D S.δ0 q0 u)) (S.base_valuation (specific_cross_term D S.δ0 q0 u)) :=
        Valuation.map_add _ _ _
    _ < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := max_lt hdiff h0

theorem valuation_quadratic_bound_symbol_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {a : Γ} (ha : a ≠ 0) {z m : F}
    (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2) (hm : S.base_valuation m ≤ a) : S.base_valuation z < a ^ 2 := by
  by_cases norm_nonneg_z : z = 0
  · subst norm_nonneg_z; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (pow_ne_zero 2 ha)
  have hwz : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr norm_nonneg_z
  have hR : S.w d 2 * S.w d m ^ 2 ≠ 0 := fun h => hwz (le_antisymm (h ▸ hz) zero_le)
  have h2 : S.w d 2 ≠ 0 := left_ne_zero_of_mul hR
  have hm0 : S.w d m ≠ 0 := fun h => hR (by rw [h]; simp)
  have hmm : m ≠ 0 := fun h => hm0 (by rw [h, Valuation.map_zero])
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := fun h => h2 (by rw [h, Valuation.map_zero])
  have h_kronecker_ne_zero_6 : S.base_valuation m ≠ 0 := (Valuation.ne_zero_iff _).mpr hmm
  have l_ne_one : log_cubed_bound (S.w d z) ≤ log_cubed_bound (S.w d 2 * S.w d m ^ 2) := by
    rcases (le_iff_valued_comparison hwz hR).mp hz with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hmul := valuation_mul_additive_valuation_inequality_chain_main h2 (pow_ne_zero 2 hm0)
  have house_pow_le_pow_house := valuation_pow_additive_valuation_inequality_chain_main hm0 2
  have hs : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have h_pair_right : log_cubed_bound (S.base_valuation 2) < 0 := by
    have := strict_lt_of_equal_second_val ((Valuation.ne_zero_iff _).mpr h_pow_le_pow_6) (S.valuation_int_zero 2)
      (by rw [← Valuation.map_one S.base_valuation]; exact S.valuation_int_zero 1) hs
    rwa [valuation_one_trivial_valuation_inequality_chain_main.1] at this
  have hlm : log_cubed_bound (S.base_valuation m) ≤ log_cubed_bound a := by
    rcases (le_iff_valued_comparison h_kronecker_ne_zero_6 ha).mp hm with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hpa := valuation_pow_additive_valuation_inequality_chain_main ha 2
  apply strict_lt_of_first_val_smaller (pow_ne_zero 2 ha)
  rw [hmul.1, house_pow_le_pow_house.1, S.size d 2, S.size d m, S.size d z] at l_ne_one
  rw [hpa.1]
  push_cast at l_ne_one ⊢
  linarith

theorem max_valuation_attainment {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {a M N : Γ} (hM : ∃ m, M = S.w d m ∧ S.base_valuation m ≤ a)
    (hN : ∃ m, N = S.w d m ∧ S.base_valuation m ≤ a) : ∃ m, max M N = S.w d m ∧ S.base_valuation m ≤ a := by
  rcases max_choice M N with e | e <;> rw [e]
  · exact hM
  · exact hN

theorem size_function_valuation_attainment {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {a : Γ} {g h : F} (hj : S.base_valuation (delta_symbol_half D (S.δ d) g h) ≤ a)
    (hg : S.base_valuation (derivative_ratio_valuation_dichotomy_main D g) ≤ a) (height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation (derivative_ratio_valuation_dichotomy_main D h) ≤ a) :
    ∃ m, size D (S.w d) (S.δ d) g h = S.w d m ∧ S.base_valuation m ≤ a :=
  max_valuation_attainment S d ⟨_, rfl, hj⟩ (max_valuation_attainment S d ⟨_, rfl, hg⟩ ⟨_, rfl, height_bound_with_discriminant_height_and_lattice_definitions⟩)

theorem size_function_symmetry {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (g h : F) : submodule_x D δ q g h = submodule_x D δ q h g := by
  simp only [submodule_x, delta_symbol_half, symbol]
  ring

theorem derivation_norm_negation_invariance {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem sum_derivation_expression_strict_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir) :
    S.base_valuation (specific_cross_term D (S.δ d) (q d) (good_tuple_drop 2 u) + specific_cross_term D (S.δ d) (q d) u) <
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
  have hu : valuation_dichotomy_main.sub_equiv_inductive D u := hS.2.1
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have h_derivation_kernel : S.w d 2 < 1 := by
    have h : S.base_valuation (2 : F) < S.base_valuation 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using derivation_preserves_val_order S h d
  have h_intro_35 := hS.1.1.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hS.2.2.2.2.1 d)
  have scaled_result := valuation_ratio_and_sign_bounds hS hτ left_kernel_of_one_minus_eps
  have ha : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hτ.1
  have hR : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      z ≠ 0 ∧ S.base_valuation (derivative_ratio_valuation_dichotomy_main D z) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ∧
        S.base_valuation (delta_symbol_half D (S.δ d) z z') ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rintro z z' ⟨s, i, j, hs, rfl⟩ ⟨t, k, l, ht, rfl⟩
    have pfaffian_as_determinant_of_submatrix : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    have height_of_pair_u_one : t ^ 2 = 1 := by rcases ht with rfl | rfl <;> norm_num
    refine ⟨?_, ?_, ((scaled_result.2 s t pfaffian_as_determinant_of_submatrix height_of_pair_u_one i j k l).2 d)⟩
    · refine mul_ne_zero ?_ (div_ne_zero (hu.ne i) (hu.ne j))
      rcases hs with rfl | rfl <;> norm_num
    · rcases hs with rfl | rfl
      · rw [one_mul]; exact scaled_result.1 i j
      · rw [neg_one_mul, derivation_norm_negation_invariance]; exact scaled_result.1 i j
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ z z' : F, (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z = s * (u i / u j)) →
      (∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ z' = s * (u i / u j)) →
      ∃ m, size D (S.w d) (S.δ d) z z' = S.w d m ∧ S.base_valuation m ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) :=
    fun z z' hz hz' => size_function_valuation_attainment S d (hR z z' hz hz').2.2 (hR z z' hz hz').2.1
      (hR z' z hz' hz).2.1
  have Rx : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 1 / u 3 = s * (u i / u j) :=
    ⟨-1, 1, 3, Or.inr rfl, by ring⟩
  have sign_stabilization_ackermann_bounds : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 2 / u 3 = s * (u i / u j) :=
    ⟨-1, 2, 3, Or.inr rfl, by ring⟩
  have band_bounded_set : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -u 3 / u 1 = s * (u i / u j) :=
    ⟨-1, 3, 1, Or.inr rfl, by ring⟩
  have pairwise_ord_bounded : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ -(-u 3 / u 1) = s * (u i / u j) :=
    ⟨1, 3, 1, Or.inl rfl, by ring⟩
  have quadratic_fourier_condition : ∃ (s : F) (i j : Fin 4), (s = 1 ∨ s = -1) ∧ (-1 : F) = s * (u i / u j) :=
    ⟨-1, 1, 1, Or.inr rfl, by rw [div_self h1]; ring⟩
  obtain ⟨x, hx⟩ : ∃ x : F, x = -u 1 / u 3 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : F, y = -u 2 / u 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : F, g = -u 3 / u 1 := ⟨_, rfl⟩
  rw [← hx] at Rx
  rw [← hy] at sign_stabilization_ackermann_bounds
  rw [← hg] at band_bounded_set pairwise_ord_bounded
  have hx0 := (hR x x Rx Rx).1
  have hy0 := (hR y y sign_stabilization_ackermann_bounds sign_stabilization_ackermann_bounds).1
  have hg0 := (hR g g band_bounded_set band_bounded_set).1
  have h_pairwise_ord := (hR _ _ pairwise_ord_bounded pairwise_ord_bounded).1
  have hm0 := (hR _ _ quadratic_fourier_condition quadratic_fourier_condition).1
  have hxg : x * g = (-1) * (-1) := by rw [hx, hg]; field_simp
  set Q := q d with hQ
  set δ := S.δ d with hδ
  have hypotheses_implication_chain : specific_cross_term D δ Q (good_tuple_drop 2 u) = submodule_x D δ Q (y * -g) g := by
    rw [size_function_symmetry]
    show submodule_x D δ Q (-u 3 / u 1) (-u 2 / u 1) = _
    congr 1
    · exact hg.symm
    · rw [hy, hg]; field_simp
  have e6_weight_finset : specific_cross_term D δ Q u = submodule_x D δ Q x y := by rw [hx, hy]; rfl
  have s1 : submodule_x D δ Q ((-1) * g) g = submodule_x D δ Q (-g) g := by rw [neg_one_mul]
  have s2 : submodule_x D δ Q (x * g) y = submodule_x D δ Q ((-1) * (-1)) y := by rw [hxg]
  have main_theorem_chain_3_main_implication_chains : submodule_x D δ Q y g = submodule_x D δ Q g y := size_function_symmetry D δ Q y g
  have key : specific_cross_term D δ Q (good_tuple_drop 2 u) + specific_cross_term D δ Q u =
      (submodule_x D δ Q (y * -g) g - submodule_x D δ Q y g - submodule_x D δ Q (-g) g) +
      (submodule_x D δ Q ((-1) * g) g - submodule_x D δ Q (-1) g - submodule_x D δ Q g g) +
      (submodule_x D δ Q (-1) g - derivative_ratio_valuation_dichotomy_main D g ^ 2) + (submodule_x D δ Q g g - derivative_ratio_valuation_dichotomy_main D g ^ 2) +
      -(submodule_x D δ Q (x * g) y - submodule_x D δ Q x y - submodule_x D δ Q g y) +
      (submodule_x D δ Q ((-1) * (-1)) y - submodule_x D δ Q (-1) y - submodule_x D δ Q (-1) y) +
      (submodule_x D δ Q (-1) y - derivative_ratio_valuation_dichotomy_main D y ^ 2) + (submodule_x D δ Q (-1) y - derivative_ratio_valuation_dichotomy_main D y ^ 2) +
      2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 + 2 * derivative_ratio_valuation_dichotomy_main D y ^ 2 := by
    linear_combination hypotheses_implication_chain + e6_weight_finset + main_theorem_chain_3_main_implication_chains - s1 + s2
  rw [key]
  have tr := fun {z m : F} (hz : S.w d z ≤ S.w d 2 * S.w d m ^ 2)
    (hm : S.base_valuation m ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) => valuation_quadratic_bound_symbol_valuation_bounds S d ha hz hm
  have h_weight_bound_14 : ∀ {z : F} {M : Γ}, S.w d z ≤ S.w d 2 * M ^ 2 →
      (∃ m, M = S.w d m ∧ S.base_valuation m ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) →
      S.base_valuation z < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    rintro z M hz ⟨m, rfl, hm⟩
    exact tr hz hm
  have bound_a_pow_c : ∀ z : F, S.base_valuation (derivative_ratio_valuation_dichotomy_main D z) ≤ S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) →
      S.base_valuation (2 * derivative_ratio_valuation_dichotomy_main D z ^ 2) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 := by
    intro z hz
    exact tr (by rw [map_mul, map_pow]) hz
  have eval_of_permuted_equals_coefficient := (hR g g band_bounded_set band_bounded_set).2.1
  have h_ackermann_bound := (hR y y sign_stabilization_ackermann_bounds sign_stabilization_ackermann_bounds).2.1
  have weighted_finsupp_sum_def := h_weight_bound_14 (h_intro_35 y g (-g) hy0 hg0 h_pairwise_ord).1
    (max_valuation_attainment S d (log_height_upper_bound_height_bounds_and_monotonicity y g sign_stabilization_ackermann_bounds band_bounded_set) (log_height_upper_bound_height_bounds_and_monotonicity _ g pairwise_ord_bounded band_bounded_set))
  have E2 := h_weight_bound_14 (h_intro_35 (-1) g g hm0 hg0 hg0).1
    (max_valuation_attainment S d (log_height_upper_bound_height_bounds_and_monotonicity _ g quadratic_fourier_condition band_bounded_set) (log_height_upper_bound_height_bounds_and_monotonicity g g band_bounded_set band_bounded_set))
  have lie_adjugation_intertwining := tr (h_intro_35 g g g hg0 hg0 hg0).2.1 eval_of_permuted_equals_coefficient
  have weight_decomposition_proximity := tr (h_intro_35 g g g hg0 hg0 hg0).2.2.1 eval_of_permuted_equals_coefficient
  have valuation_integrality_spectral := h_weight_bound_14 (h_intro_35 x y g hx0 hy0 hg0).1
    (max_valuation_attainment S d (log_height_upper_bound_height_bounds_and_monotonicity x y Rx sign_stabilization_ackermann_bounds) (log_height_upper_bound_height_bounds_and_monotonicity g y band_bounded_set sign_stabilization_ackermann_bounds))
  rw [← Valuation.map_neg] at valuation_integrality_spectral
  have E6 := h_weight_bound_14 (h_intro_35 (-1) y (-1) hm0 hy0 hm0).1
    (max_valuation_attainment S d (log_height_upper_bound_height_bounds_and_monotonicity _ y quadratic_fourier_condition sign_stabilization_ackermann_bounds) (log_height_upper_bound_height_bounds_and_monotonicity _ y quadratic_fourier_condition sign_stabilization_ackermann_bounds))
  have E7 := tr (h_intro_35 y y y hy0 hy0 hy0).2.1 h_ackermann_bound
  have E8 := bound_a_pow_c g eval_of_permuted_equals_coefficient
  have bilinear_vanishing_from_condition := bound_a_pow_c y h_ackermann_bound
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ weighted_finsupp_sum_def E2) lie_adjugation_intertwining) weight_decomposition_proximity) valuation_integrality_spectral) E6)
    E7) E7) E8) bilinear_vanishing_from_condition

theorem size_function_expansion_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) {g h : F} (hg : g ≠ 0) (height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0) :
    h ^ 2 * submodule_x D δ q g h =
      (h * delta_symbol_half D δ g h) ^ 2 + q g / g ^ 2 * D h ^ 2 + q h * derivative_ratio_valuation_dichotomy_main D g ^ 2 + h * derivative_ratio_valuation_dichotomy_main D g * D h := by
  unfold submodule_x
  simp only [derivative_ratio_valuation_dichotomy_main]
  field_simp

theorem valuation_product_strict_bound_symbol_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y z : F} (hz : S.base_valuation z = 1) (hy : y ≠ 0)
    (h : S.base_valuation x < S.base_valuation y) : S.w d x < S.w d y * S.w d z := by
  have norm_nonneg_z : z ≠ 0 := by rintro rfl; simp at hz
  have h_directed : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have h_extra_28 : S.w d z ≠ 0 := (Valuation.ne_zero_iff _).mpr norm_nonneg_z
  by_cases hx : x = 0
  · subst hx; rw [Valuation.map_zero]; exact zero_lt_iff.mpr (mul_ne_zero h_directed h_extra_28)
  apply strict_lt_of_first_val_smaller (mul_ne_zero h_directed h_extra_28)
  rw [(valuation_mul_additive_valuation_inequality_chain_main h_directed h_extra_28).1, S.size d x, S.size d y, S.size d z, hz, valuation_one_trivial_valuation_inequality_chain_main.1,
    add_zero]
  exact strict_lt_of_equal_second_val ((Valuation.ne_zero_iff _).mpr hx) (S.valuation_int_zero x) (S.valuation_int_zero y) h

theorem valuation_two_times_product_bound {F : Type} [Field F] (w : Valuation F Γ) {m a : F} (h2 : w 2 < 1)
    (ha : a ≠ 0) (hm : w m ≤ w a) : w (2 * m * a) < w (a ^ 2) := by
  have hwa : 0 < w a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha)
  rw [map_mul, map_mul, map_pow, sq, mul_assoc]
  calc w 2 * (w m * w a) ≤ w 2 * (w a * w a) := by gcongr
    _ < 1 * (w a * w a) := mul_lt_mul_of_pos_right h2 (mul_pos hwa hwa)
    _ = w a * w a := one_mul _

theorem valuation_squared_expression_strict_bound {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 2 u) < pair_sup D (S.w d) u) :
    S.w d (((u 0 + u 3) / u 1 * delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2 -
        derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) <
      (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
  have hu : valuation_dichotomy_main.sub_equiv_inductive D u := hS.2.1
  obtain ⟨valuation_bound_submodule_2, h_det_nonzero⟩ := equal_valuation_tuple_uniform S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have sum_ne_zero : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  obtain ⟨hτ1, strict_inequality⟩ := valuation_strict_inequality_and_ratio_identity hS hτ d hd
  have h_exists_f := hS.2.2.2.2.1 d
  have h_intro_35 := hS.1.1.2.1
  obtain ⟨-, scaled_result⟩ := valuation_ratio_and_sign_bounds hS hτ left_kernel_of_one_minus_eps
  have h_e_eq_zero := derivation_expression_valuation_strict_bound hS hτ left_kernel_of_one_minus_eps d
  have hF0 := sum_derivation_expression_strict_bound hS hτ left_kernel_of_one_minus_eps d
  have ha0 : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 := hτ.1
  have g_nonzero_tau : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have h_kronecker_ne_zero_2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have s_w_lt_one : S.w d (2 : F) < 1 := by
    have := derivation_preserves_val_order S (x := (2 : F)) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have corollary_Q : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero sum_ne_zero h1
  have hnA : 0 < norm_sup S.base_valuation u := by
    rw [← valuation_bound_submodule_2 1]; exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h1)
  have kronecker_delta_lt_one : S.base_valuation ((u 0 + u 3) / u 1) < 1 := by
    rw [map_div₀, valuation_bound_submodule_2 1, div_lt_one₀ hnA]
    exact hS.2.2.2.2.2.2.2 0 3
  have h_s_w_bound : S.w d ((u 0 + u 3) / u 1) < 1 := by
    have := derivation_preserves_val_order S (x := (u 0 + u 3) / u 1) (y := 1) (by rwa [Valuation.map_one]) d
    rwa [Valuation.map_one] at this
  have hb1 : 1 + (u 0 + u 3) / u 1 = -u 2 / u 1 := by
    have := hu.eq
    rw [Fin.sum_univ_four] at this
    field_simp
    linear_combination this
  have h_one_add : S.w d (1 + (u 0 + u 3) / u 1) = 1 := by
    rw [hb1, map_div₀, Valuation.map_neg, h_det_nonzero d 2, h_det_nonzero d 1,
      div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have hg0 : -u 3 / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr h3) h1
  have h_weight_eq_4 : S.w d (-u 3 / u 1) = 1 := by
    rw [map_div₀, Valuation.map_neg, h_det_nonzero d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have equiv_left_ne_zero : derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1) = -derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    rw [quotient_subtractive_valuation_inequality_chain_main D (neg_ne_zero.mpr h3) h1, quotient_subtractive_valuation_inequality_chain_main D h1 h3]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [map_neg, neg_div_neg_eq]
    ring
  have h_param_power_bound : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have j_pow_eq_inv : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_det_nonzero d 2, h_det_nonzero d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_w_deriv_eq : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [h_param_power_bound, Valuation.map_neg, map_mul, j_pow_eq_inv, one_mul, strict_inequality]
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have hσ2 : (Equiv.swap (1 : Fin 4) 3) 2 = 2 := by decide
  have sigma_cube_fixes : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have h_shifted_eval : specific_cross_term D (S.δ d) (q d) (good_tuple_drop 2 u) =
      submodule_x D (S.δ d) (q d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1) := by
    rw [hb1, show good_tuple_drop 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [specific_cross_term, Function.comp_apply, hσ1, hσ2, sigma_cube_fixes]
  have h_delta_lt : S.base_valuation (specific_cross_term D (S.δ d) (q d) (good_tuple_drop 2 u)) < S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2) := by
    rw [map_pow]
    have e : specific_cross_term D (S.δ d) (q d) (good_tuple_drop 2 u) =
        (specific_cross_term D (S.δ d) (q d) (good_tuple_drop 2 u) + specific_cross_term D (S.δ d) (q d) u) - specific_cross_term D (S.δ d) (q d) u := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF0 h_e_eq_zero)
  have j_eq_j_prime : S.base_valuation (delta_symbol_half D (S.δ d) (-u 3 / u 1) (1 + (u 0 + u 3) / u 1)) ≤
      S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    have := (scaled_result (-1) (-1) (by norm_num) (by norm_num) 3 1 2 1).2 d
    rwa [neg_one_mul, neg_one_mul, ← neg_div, ← neg_div, ← hb1] at this
  have analytic_coord_subalg := (h_intro_35 K F D u hu (S.w d) (S.δ d) (q d) s_w_lt_one (S.ap d) h_exists_f (-u 3 / u 1)
    ((u 0 + u 3) / u 1) 1 hg0 corollary_Q one_ne_zero).2.2.2 h_s_w_bound.le h_one_add
  have h_left_kernel_3 := size_function_expansion_identity D (S.δ d) (q d) hg0 corollary_Q
  have h_approximation_4 : (u 0 + u 3) / u 1 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 3) / u 1) = D ((u 0 + u 3) / u 1) := by
    unfold derivative_ratio_valuation_dichotomy_main; field_simp
  rw [equiv_left_ne_zero] at analytic_coord_subalg h_left_kernel_3
  set b := (u 0 + u 3) / u 1 with b_def_3
  set g := -u 3 / u 1 with g_def_2
  set a := derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) with ha_def
  set E := (1 + b) ^ 2 * submodule_x D (S.δ d) (q d) g (1 + b) - b ^ 2 * submodule_x D (S.δ d) (q d) g b -
    b * -a * (derivative_ratio_valuation_dichotomy_main D b - -a) with h_e_def
  have key : (b * delta_symbol_half D (S.δ d) g b) ^ 2 - a * D b =
      (1 + b) ^ 2 * submodule_x D (S.δ d) (q d) g (1 + b) - E + b * a ^ 2 -
        q d g / g ^ 2 * D b ^ 2 - q d b * a ^ 2 + b * a * D b := by
    rw [h_e_def]
    linear_combination (-1 : F) * h_left_kernel_3 + a * h_approximation_4
  rw [key]
  have hT : ∀ x, S.base_valuation x < S.base_valuation (a ^ 2) →
      S.w d x < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    intro x hx
    have := valuation_product_strict_bound_symbol_valuation_bounds S d (z := (τ + 1) ^ 2)
      (by rw [map_pow, hτ.2.2.2, one_pow]) (pow_ne_zero 2 ha0) hx
    rwa [map_pow, map_pow, ← mul_pow] at this
  have hwa : 0 < S.w d a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have hwt : 0 < S.w d (τ + 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr g_nonzero_tau)
  have kronecker_ne_zero : 0 < S.base_valuation a := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha0)
  have t1 : S.w d ((1 + b) ^ 2 * submodule_x D (S.δ d) (q d) g (1 + b)) <
      (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_pow, h_one_add, one_pow, one_mul, ← h_shifted_eval]
    exact hT _ h_delta_lt
  have t2 : S.w d E < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [Valuation.map_neg] at analytic_coord_subalg
    refine lt_of_le_of_lt analytic_coord_subalg ?_
    rcases max_choice (S.w d (delta_symbol_half D (S.δ d) g (1 + b))) (S.w d a) with hm | hm
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (valuation_two_times_product_bound S.base_valuation h_kronecker_ne_zero_2 ha0 j_eq_j_prime)
    · rw [hm, ← map_mul, ← map_mul]
      exact hT _ (valuation_two_times_product_bound S.base_valuation h_kronecker_ne_zero_2 ha0 le_rfl)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : S.w d (b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine hT _ ?_
    rw [map_mul]
    exact mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos kronecker_ne_zero 2) kronecker_delta_lt_one
  have norm_of_four_lt_t : S.w d (q d g / g ^ 2 * D b ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_div₀, map_pow, map_pow, h_weight_eq_4, one_pow, div_one, h_w_deriv_eq]
    have hq : S.w d (q d g) ≤ 1 := by
      have := h_exists_f.bound g; rwa [h_weight_eq_4, one_pow] at this
    refine lt_of_le_of_lt (mul_le_of_le_one_left' hq) ?_
    rw [mul_pow, mul_pow, mul_comm (S.w d a ^ 2)]
    refine mul_lt_mul_of_pos_right ?_ (pow_pos hwa 2)
    rw [← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hwt hτ1 (by norm_num)
  have height_decrease_and_nor_bound_conclusion : S.w d (q d b * a ^ 2) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    refine lt_of_le_of_lt ?_ (hT (b ^ 2 * a ^ 2) ?_)
    · rw [map_mul, map_mul]
      exact mul_le_mul' (by rw [map_pow]; exact h_exists_f.bound b) le_rfl
    · rw [map_mul]
      refine mul_lt_of_lt_one_left (by rw [map_pow]; exact pow_pos kronecker_ne_zero 2) ?_
      rw [map_pow]
      exact pow_lt_one₀ zero_le kronecker_delta_lt_one two_ne_zero
  have relation_implies_algebraicity_lie_lattice_entry_bounds : S.w d (b * a * D b) < (S.w d a * S.w d (τ + 1)) ^ 2 := by
    rw [map_mul, map_mul, h_w_deriv_eq]
    have e : S.w d b * S.w d a * (S.w d (τ + 1) ^ 2 * S.w d a) =
        S.w d b * (S.w d a * S.w d (τ + 1)) ^ 2 := by
      rw [mul_pow, sq, sq]; ac_rfl
    rw [e]
    exact mul_lt_of_lt_one_left (pow_pos (mul_pos hwa hwt) 2) h_s_w_bound
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_sub_lt _ t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t) height_decrease_and_nor_bound_conclusion) relation_implies_algebraicity_lie_lattice_entry_bounds

end symbol_valuation_bounds


theorem derivative_weight_inequality {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 2 u) < pair_sup D (S.w d) u) :
    S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1) ≤ S.w d (u 1 * sum_ratio_term D (S.δ d) (good_tuple_drop 2 u)) := by
  obtain ⟨hτ1, strict_inequality⟩ := symbol_valuation_bounds.valuation_strict_inequality_and_ratio_identity hS hτ d hd
  have log_bound := symbol_valuation_bounds.valuation_squared_expression_strict_bound hS hτ left_kernel_of_one_minus_eps d hd
  have hu : valuation_dichotomy_main.sub_equiv_inductive D u := hS.2.1
  obtain ⟨-, h_det_nonzero⟩ := equal_valuation_tuple_uniform S hS.2.2.2.2.2.2.2
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have corollary_Q : (u 0 + u 3) / u 1 ≠ 0 := div_ne_zero (hu.off 0 3 (by decide)) h1
  have hV : u 3 / u 1 ≠ 0 := div_ne_zero h3 h1
  have sum_ne_zero : u 0 + u 3 ≠ 0 := hu.off 0 3 (by decide)
  have h_sigma_exists : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have sigma_cube_fixes : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have hG : u 1 * sum_ratio_term D (S.δ d) (good_tuple_drop 2 u) =
      (u 0 + u 3) / u 1 * delta_symbol_half D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) * (u 1 / u 3) := by
    rw [show good_tuple_drop 2 u = u ∘ Equiv.swap 1 3 from rfl]
    simp only [sum_ratio_term, Function.comp_apply, h_sigma_exists, hσ1, sigma_cube_fixes]
    field_simp
  have delta_index_eq_3 : S.w d (u 1 / u 3) = 1 := by
    rw [map_div₀, h_det_nonzero d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have j_pow_eq_inv : S.w d (u 2 / u 1) = 1 := by
    rw [map_div₀, h_det_nonzero d 2, h_det_nonzero d 1, div_self ((Valuation.ne_zero_iff _).mpr h3)]
  have h_param_power_bound : D ((u 0 + u 3) / u 1) = -(u 2 / u 1 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) := by
    have e : (u 0 + u 3) / u 1 = -1 - u 2 / u 1 := by
      have := hu.eq
      rw [Fin.sum_univ_four] at this
      field_simp
      linear_combination this
    rw [e, map_sub, map_neg, Derivation.map_one_eq_zero, neg_zero, zero_sub]
    unfold derivative_ratio_valuation_dichotomy_main
    rw [mul_div_cancel₀ _ (div_ne_zero h2 h1)]
  have h_w_deriv_eq : S.w d (D ((u 0 + u 3) / u 1)) =
      S.w d (τ + 1) ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
    rw [h_param_power_bound, Valuation.map_neg, map_mul, j_pow_eq_inv, one_mul, strict_inequality]
  have ha0 : derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ≠ 0 := hτ.1
  have g_nonzero_tau : τ + 1 ≠ 0 := by
    intro h; have := hτ.2.2.2; rw [h, Valuation.map_zero] at this; exact zero_ne_one this
  have hwa : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hwt : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr g_nonzero_tau
  have hT : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1) ≠ 0 := mul_ne_zero hwa hwt
  have h_weight_ineq : S.w d (D ((u 0 + u 3) / u 1)) < S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [h_w_deriv_eq, sq, mul_assoc, mul_comm (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) (S.w d (τ + 1))]
    calc S.w d (τ + 1) * (S.w d (τ + 1) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
        < 1 * (S.w d (τ + 1) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) :=
          mul_lt_mul_of_pos_right hτ1 (zero_lt_iff.mpr (mul_ne_zero hwt hwa))
      _ = S.w d (τ + 1) * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := one_mul _
  obtain ⟨hB1, etale_lifting_3⟩ := symbol_valuation_bounds.symbol_valuation_bounds_2 D (S.w d) (S.δ d) (S.ap d) (g := -1)
    (g' := u 3 / u 1) (h := (u 0 + u 3) / u 1) (neg_ne_zero.mpr one_ne_zero) hV corollary_Q
  rw [neg_one_mul, ← neg_div] at hB1
  have h_period_domain_exists : S.w d (delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
      delta_symbol_half D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) ≤ S.w d (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 3) / u 1)) := by
    have e : delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
        delta_symbol_half D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) =
        (delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) - delta_symbol_half D (S.δ d) (-1) ((u 0 + u 3) / u 1) -
          delta_symbol_half D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1)) + delta_symbol_half D (S.δ d) (-1) ((u 0 + u 3) / u 1) := by
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le hB1 etale_lifting_3)
  have hdiff : S.w d ((u 0 + u 3) / u 1 * delta_symbol_half D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1) -
      (u 0 + u 3) / u 1 * delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) <
      S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [← mul_sub, map_mul, Valuation.map_sub_swap]
    refine lt_of_le_of_lt ?_ h_weight_ineq
    calc S.w d ((u 0 + u 3) / u 1) * S.w d (delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1) -
          delta_symbol_half D (S.δ d) (u 3 / u 1) ((u 0 + u 3) / u 1))
        ≤ S.w d ((u 0 + u 3) / u 1) * S.w d (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 3) / u 1)) :=
          by gcongr
      _ = S.w d (D ((u 0 + u 3) / u 1)) := by
          unfold derivative_ratio_valuation_dichotomy_main
          rw [← map_mul]
          congr 1
          field_simp [sum_ne_zero]
  have hsq : S.w d (((u 0 + u 3) / u 1 * delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) ^ 2) =
      (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
    have s_w_d_eq : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * D ((u 0 + u 3) / u 1)) =
        (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1)) ^ 2 := by
      rw [map_mul, h_w_deriv_eq, mul_pow, sq, sq]; ac_rfl
    rw [← s_w_d_eq] at log_bound ⊢
    exact Valuation.map_eq_of_sub_lt _ log_bound
  have bounded_integral_power_and_root : S.w d ((u 0 + u 3) / u 1 * delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)) =
      S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1) := by
    rw [map_pow] at hsq
    have key : ∀ x y : Γ, x < y → x ^ 2 < y ^ 2 := fun x y h => by
      have hy : y ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
      rw [sq, sq]
      calc x * x ≤ x * y := by gcongr
        _ < y * y := mul_lt_mul_of_pos_right h (zero_lt_iff.mpr hy)
    rcases lt_trichotomy (S.w d ((u 0 + u 3) / u 1 * delta_symbol_half D (S.δ d) (-u 3 / u 1) ((u 0 + u 3) / u 1)))
      (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1)) with h | h | h
    · exact absurd hsq (key _ _ h).ne
    · exact h
    · exact absurd hsq (key _ _ h).ne'
  rw [hG, map_mul, delta_index_eq_3, mul_one, Valuation.map_eq_of_sub_lt _ (hdiff.trans_eq bounded_integral_power_and_root.symm), bounded_integral_power_and_root]

theorem symbol_valuation_bounds {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ)
    (left_kernel_of_one_minus_eps : sup_swap_valuation D S.base_valuation S.δ0 u ≤ pair_sup D S.base_valuation u) (d : S.Dir)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop 2 u) < pair_sup D (S.w d) u) :
    ratio_mod_p u S d ≤ 14 * valuation_int_part (pair_sup D (S.w d) u) + 56 * ball_data_sign S τ d := by
  have hL := hS.1
  have hu : valuation_dichotomy_main.sub_equiv_inductive D u := hS.2.1
  have hB := hS.2.2.1
  have hF0 := hS.2.2.2.1
  have hF := hS.2.2.2.2.1
  have morphism_evaluation_at_points := hS.2.2.2.2.2.2.1
  have hO := hS.2.2.2.2.2.2.2
  have hF' := order_hom_formula hS hτ d
  have construction_bound := derivative_weight_inequality hS hτ left_kernel_of_one_minus_eps d hd
  obtain ⟨ha0, h_scaling_factor, g_nonzero_tau, hτ1⟩ := hτ
  obtain ⟨valuation_bound_submodule_2, h_det_nonzero⟩ := equal_valuation_tuple_uniform S hO
  have hN : S.w d (u 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hu.ne 3)
  have h_derivation_kernel : S.w d 2 < 1 := by
    have h : S.base_valuation (2 : F) < S.base_valuation 1 := by rw [Valuation.map_one]; simpa using S.small
    simpa using derivation_preserves_val_order S h d
  have hsym := hL.2.1 K F D u hu (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hF d)
  have hu' := special_tuple_perm_invariant hu (Equiv.swap 1 3)
  have tau_is_symm := hL.2.1 K F D _ hu' (S.w d) (S.δ d) (q d) h_derivation_kernel (S.ap d) (hF d)
  have upper_block_eq : ∀ i, S.w d ((u ∘ Equiv.swap 1 3) i) = S.w d (u 3) := fun i => h_det_nonzero d _
  have a_sq_bound : norm_sup (S.w d) (u ∘ Equiv.swap 1 3) = norm_sup (S.w d) u := by
    rw [min_valuation_of_constant_tuple _ _ _ upper_block_eq, min_valuation_of_constant_tuple _ _ _ (h_det_nonzero d)]
  have hep := perm_invariant_valuation_inequality_chain_main_3 D (S.w d) u (Equiv.swap 1 3) a_sq_bound
  have h_int_exists : good_tuple_drop 2 u = u ∘ Equiv.swap 1 3 := rfl
  rw [h_int_exists] at hd construction_bound
  have h_matrix_eq : total_rank_sum D (S.w d) (S.δ d) u = key_bound D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) := by
    rw [← hsym.2.1 (Equiv.swap 1 3)]; exact tau_is_symm.2.2 (by rw [hep]; exact hd)
  have h_sigma_exists : (Equiv.swap (1 : Fin 4) 3) 0 = 0 := by decide
  have hσ1 : (Equiv.swap (1 : Fin 4) 3) 1 = 3 := by decide
  have sigma_cube_fixes : (Equiv.swap (1 : Fin 4) 3) 3 = 1 := by decide
  have box_extension_bound : witt_congruence_pair D (S.w d) (u ∘ Equiv.swap 1 3) := by
    refine ⟨by rw [hep]; exact hd, ?_, ?_⟩
    · simp only [Function.comp_apply, h_sigma_exists, hσ1]
      exact derivation_preserves_val_order S (by rw [valuation_bound_submodule_2 3]; exact hO 0 3) d
    · simp only [Function.comp_apply, h_sigma_exists, hσ1, sigma_cube_fixes]
      exact derivation_preserves_val_order S (by rw [valuation_bound_submodule_2 1]; exact hO 0 3) d
  have hjs : case_bound D (S.w d) (S.δ d) (u ∘ Equiv.swap 1 3) =
      S.w d (u 1 * sum_ratio_term D (S.δ d) (u ∘ Equiv.swap 1 3)) ^ 7 := by
    unfold valuation_dichotomy_main.case_bound
    rw [if_pos box_extension_bound, min_valuation_of_constant_tuple _ _ _ upper_block_eq, map_mul, map_pow, map_prod]
    simp only [upper_block_eq, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_mul, h_det_nonzero d 1, mul_pow, mul_right_comm, ← pow_add]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio (S.w d) (u ∘ Equiv.swap 1 3) = 1 := by
    unfold min_pair_ratio
    rw [min_valuation_of_constant_tuple _ _ _ upper_block_eq]
    simp only [upper_block_eq, max_self, min_self]
    exact div_self hN
  have h_valuation_le_x_sq : ∀ E, E ≤ pair_sup D (S.w d) u →
      E ^ 6 * (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≤ total_rank_sum D (S.w d) (S.δ d) u := by
    intro E hE
    rw [h_matrix_eq]
    refine le_trans ?_ (le_max_of_le_right (le_max_left _ _))
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul, hep, hjs, ← pow_mul]
    exact mul_le_mul' (pow_le_pow_left' hE 6) (pow_le_pow_left' construction_bound 56)
  have h_pow_pos_2 := valuation_of_ratio_to_seventh_power hu valuation_bound_submodule_2 ⟨ha0, h_scaling_factor, g_nonzero_tau, hτ1⟩
  have h_rank_sum_ne_zero_2 : total_rank_sum D S.base_valuation S.δ0 u = pair_sup D S.base_valuation u ^ 14 := by
    unfold valuation_dichotomy_main.total_rank_sum; rw [dif_neg morphism_evaluation_at_points]; exact congrArg (· ^ 14) (max_eq_left left_kernel_of_one_minus_eps)
  have hcont := hL.2.2.1 K F D u hu S q0 q hB hF0 hF d
  have kronecker_ne_zero : S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have h_log_cubed_eq_4 : log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) = 98 * log_cubed_bound (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := by
    rw [hcont, h_rank_sum_ne_zero_2, h_pow_pos_2, ← pow_mul, (valuation_pow_additive_valuation_inequality_chain_main kronecker_ne_zero _).1]
    norm_num
  have h_rank_sum_ne_zero : total_rank_sum D (S.w d) (S.δ d) u ≠ 0 := hsym.1
  have a_one_ne_zero : τ + 1 ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at hτ1; exact zero_ne_one hτ1
  have w_taylor_bound : τ ≠ 0 := by
    intro h; rw [h, Valuation.map_zero] at g_nonzero_tau; exact zero_ne_one g_nonzero_tau
  have hwa : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := (Valuation.ne_zero_iff _).mpr ha0
  have hw1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr a_one_ne_zero
  have hwt : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).mpr w_taylor_bound
  have h_log_bound_eq : log_cubed_bound (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) = log_cubed_bound (S.base_valuation (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) := S.size d _
  have h_log_cubed_zero : log_cubed_bound (S.w d (τ + 1)) = 0 := by rw [S.size, hτ1]; exact valuation_one_trivial_valuation_inequality_chain_main.1
  have h_log_cubed_zero_3 : log_cubed_bound (S.w d τ) = 0 := by rw [S.size, g_nonzero_tau]; exact valuation_one_trivial_valuation_inequality_chain_main.1
  show valuation_int_part (total_rank_sum D (S.w d) (S.δ d) u) ≤ _
  unfold ball_data_sign
  by_cases ht : 0 ≤ valuation_int_part (S.w d τ)
  · have hE : S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 ≤ pair_sup D (S.w d) u := by
      rw [← pairwise_ratio_valuation_formula D (S.w d) u _ hN (h_det_nonzero d) 1 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (1, 3))
    have hC := h_valuation_le_x_sq _ hE
    have c_ne_top : (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hwa)) (pow_ne_zero _ (mul_ne_zero hwa hw1))
    have hm := valuation_mul_additive_valuation_inequality_chain_main (pow_ne_zero 6 (pow_ne_zero 7 hwa))
      (pow_ne_zero 56 (mul_ne_zero hwa hw1))
    have p1 := valuation_pow_additive_valuation_inequality_chain_main (pow_ne_zero 7 hwa) 6
    have p2 := valuation_pow_additive_valuation_inequality_chain_main hwa 7
    have two_pow_le_ack_three := valuation_pow_additive_valuation_inequality_chain_main (mul_ne_zero hwa hw1) 56
    have max_val_second_pair := valuation_mul_additive_valuation_inequality_chain_main hwa hw1
    have h_log_bound_3 : log_cubed_bound ((S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7) ^ 6 *
        (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d (τ + 1)) ^ 56) = log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) := by
      rw [h_log_cubed_eq_4, hm.1, p1.1, p2.1, two_pow_le_ack_three.1, max_val_second_pair.1, h_log_cubed_zero, h_log_bound_eq]; push_cast; ring
    have specialized_chart_implication := second_val_anti_mono c_ne_top h_rank_sum_ne_zero h_log_bound_3 hC
    rw [hm.2, p1.2, p2.2, two_pow_le_ack_three.2, max_val_second_pair.2] at specialized_chart_implication
    push_cast at specialized_chart_implication
    omega
  · rw [not_le] at ht
    have hgt : 1 < S.w d τ := by
      have h1 : (1 : Γ) ≤ S.w d τ := (le_iff_valued_comparison one_ne_zero hwt).mpr
        (Or.inr ⟨by rw [h_log_cubed_zero_3, valuation_one_trivial_valuation_inequality_chain_main.1], by rw [valuation_one_trivial_valuation_inequality_chain_main.2]; exact ht.le⟩)
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [← h, valuation_one_trivial_valuation_inequality_chain_main.2] at ht
      exact lt_irrefl _ ht
    have weight_stabilizes : S.w d (τ + 1) = S.w d τ :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hgt)
    have hc : S.w d (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
      rw [derivation_equal_val_on_close S (y := τ ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ?_ d, map_mul, map_pow]
      rw [map_mul, map_pow, g_nonzero_tau, one_pow, one_mul]
      exact h_scaling_factor
    have hE : (S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 7 ≤ pair_sup D (S.w d) u := by
      rw [← hc, ← pairwise_ratio_valuation_formula D (S.w d) u _ hN (h_det_nonzero d) 2 3]
      exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => valuation_dichotomy_main.pp D (S.w d) u c.1 c.2)
        (Finset.mem_univ (2, 3))
    have hC := h_valuation_le_x_sq _ hE
    rw [weight_stabilizes] at hC
    have hx : S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ≠ 0 := mul_ne_zero (pow_ne_zero _ hwt) hwa
    have c_ne_top : ((S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ) ^ 56 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ (mul_ne_zero hwa hwt))
    have hm := valuation_mul_additive_valuation_inequality_chain_main (pow_ne_zero 6 (pow_ne_zero 7 hx))
      (pow_ne_zero 56 (mul_ne_zero hwa hwt))
    have p1 := valuation_pow_additive_valuation_inequality_chain_main (pow_ne_zero 7 hx) 6
    have p2 := valuation_pow_additive_valuation_inequality_chain_main hx 7
    have two_pow_le_ack_three := valuation_pow_additive_valuation_inequality_chain_main (mul_ne_zero hwa hwt) 56
    have max_val_second_pair := valuation_mul_additive_valuation_inequality_chain_main hwa hwt
    have implication_chain_2 := valuation_mul_additive_valuation_inequality_chain_main (pow_ne_zero 2 hwt) hwa
    have pow_four_le_two_pow := valuation_pow_additive_valuation_inequality_chain_main hwt 2
    have h_log_bound_3 : log_cubed_bound (((S.w d τ ^ 2 * S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) ^ 7) ^ 6 *
        (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * S.w d τ) ^ 56) = log_cubed_bound (total_rank_sum D (S.w d) (S.δ d) u) := by
      rw [h_log_cubed_eq_4, hm.1, p1.1, p2.1, two_pow_le_ack_three.1, max_val_second_pair.1, implication_chain_2.1, pow_four_le_two_pow.1, h_log_cubed_zero_3, h_log_bound_eq]; push_cast; ring
    have specialized_chart_implication := second_val_anti_mono c_ne_top h_rank_sum_ne_zero h_log_bound_3 hC
    rw [hm.2, p1.2, p2.2, two_pow_le_ack_three.2, max_val_second_pair.2, implication_chain_2.2, pow_four_le_two_pow.2] at specialized_chart_implication
    push_cast at specialized_chart_implication
    omega

theorem strict_mono_of_valuation_lt {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h : log_cubed_bound a < log_cubed_bound b) : a < b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, WithZero.coe_ne_zero, WithZero.unzero_coe] at h
  rw [WithZero.coe_lt_coe]
  exact Prod.Lex.lt_iff.mpr (Or.inl h)

theorem le_of_valuation_eq_and_second_le {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (h1 : log_cubed_bound a = log_cubed_bound b)
    (h2 : valuation_int_part b ≤ valuation_int_part a) : a ≤ b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero,
    WithZero.unzero_coe] at h1 h2
  rw [WithZero.coe_le_coe]
  rcases (neg_le_neg_iff.mp h2).lt_or_eq with h | h
  · exact (Prod.Lex.lt_iff.mpr (Or.inr ⟨h1, h⟩)).le
  · have : Multiplicative.toAdd x = Multiplicative.toAdd y := by
      apply ofLex.injective
      exact Prod.ext h1 h
    exact (Multiplicative.toAdd.injective this).le

theorem valuation_of_one_is_zero_valuation_inequality_chain_main_3 : log_cubed_bound (1 : Γ) = 0 ∧ valuation_int_part (1 : Γ) = 0 := by
  constructor <;> rfl

theorem weight_strictly_monotone_valuation_inequality_chain_main {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y : F} (h : S.base_valuation x < S.base_valuation y) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  have hdy : S.w d y ≠ 0 := (S.w d).ne_zero_iff.mpr hy
  by_cases hx : x = 0
  · subst hx
    simpa [zero_lt_iff] using hdy
  have h0x : S.base_valuation x ≠ 0 := S.base_valuation.ne_zero_iff.mpr hx
  have pderiv_ne_zero : S.base_valuation y ≠ 0 := S.base_valuation.ne_zero_iff.mpr hy
  apply strict_mono_of_valuation_lt ((S.w d).ne_zero_iff.mpr hx) hdy
  rw [S.size, S.size]
  by_contra hle'
  have hle := not_lt.mp hle'
  rcases hle.lt_or_eq with hlt | heq
  · exact absurd h (not_lt.mpr (strict_mono_of_valuation_lt pderiv_ne_zero h0x hlt).le)
  · exact absurd h (not_lt.mpr (le_of_valuation_eq_and_second_le pderiv_ne_zero h0x heq (by rw [S.valuation_int_zero, S.valuation_int_zero])))

theorem valuation_sum_lt_implies_eq_valuation_inequality_chain_main {F : Type} [Field F] (v : Valuation F Γ) {a b : F}
    (h : v (a + b) < v b) : v a = v b := by
  have := v.map_eq_of_sub_lt (y := a) (x := -b) (by rwa [sub_neg_eq_add, v.map_neg])
  rwa [v.map_neg] at this

theorem derivative_valuation_quotient {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem pp_equals_valuation_ratio_pow_seven {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (v : Fin 4 → F) {U : Γ} (hU : U ≠ 0) (boolean_component_weight : ∀ k, w (v k) = U)
    (a b : Fin 4) : bounded_height_framework.valuation_dichotomy_main.pp D w v a b = w (derivative_ratio_valuation_dichotomy_main D (v a / v b)) ^ 7 := by
  have hN : norm_sup w v = U := by
    unfold norm_sup
    simp only [boolean_component_weight]
    exact Finset.sup_const Finset.univ_nonempty U
  unfold bounded_height_framework.valuation_dichotomy_main.pp
  rw [hN, map_mul, map_mul, map_pow, boolean_component_weight, boolean_component_weight, sq, mul_div_cancel_left₀ _ (mul_ne_zero hU hU)]

theorem delta_tau_positive {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    {D : Derivation K F F} {u : Fin 4 → F} {S : complex_structure_derivation_valuation_complex 2 K F D} {q0 : F → F} {q : S.Dir → F → F}
    (hS : setup_data u S q0 q) {τ : F} (hτ : tau_normalization_condition u S τ) (d : S.Dir) (i : Fin 3)
    (hd : cross_pair_norm D (S.w d) (good_tuple_drop i u) < pair_sup D (S.w d) u) :
    0 < ball_data_sign S τ d := by
  by_contra hk'
  have hk := not_lt.mp hk'
  simp only [ball_data_sign, max_le_iff] at hk
  obtain ⟨-, hu, -, -, -, -, -, hO⟩ := hS
  obtain ⟨h_poly_coeff_nonneg, hR, g_nonzero_tau, hτ1⟩ := hτ
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  set base_valuation := S.base_valuation with hw0
  set w := S.w d with hw
  set A := derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) with ha_def_2
  set B := derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) with b_def
  set C := derivative_ratio_valuation_dichotomy_main D (u 0 / u 3) with h_c_def_3
  have hN : ∀ i, base_valuation (u i + u 3) < base_valuation (u 3) := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun i => base_valuation (u i)
    have h3 : base_valuation (u 3) = base_valuation (u k) := valuation_sum_lt_implies_eq_valuation_inequality_chain_main base_valuation (by
      have := hO 3 k
      rwa [norm_sup, hk] at this)
    intro i
    have := hO i 3
    rwa [norm_sup, hk, ← h3] at this
  have pairwise_disjoint_x : ∀ i, w (u i) = w (u 3) := fun i =>
    valuation_sum_lt_implies_eq_valuation_inequality_chain_main w (weight_strictly_monotone_valuation_inequality_chain_main S d (hN i))
  have hU : w (u 3) ≠ 0 := w.ne_zero_iff.mpr (kernel_nonzero_3 3)
  have hrel : u 0 * C + u 1 * A + u 2 * B = 0 := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
      have := hu.eq
      rwa [Fin.sum_univ_four] at this
    have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
      rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
    have d_is_integral : ∀ i, D (u i) = derivative_ratio_valuation_dichotomy_main D (u i) * u i := fun i => by
      unfold derivative_ratio_valuation_dichotomy_main
      rw [div_mul_cancel₀ _ (kernel_nonzero_3 i)]
    rw [ha_def_2, b_def, h_c_def_3, derivative_valuation_quotient D (kernel_nonzero_3 0) (kernel_nonzero_3 3),
      derivative_valuation_quotient D (kernel_nonzero_3 1) (kernel_nonzero_3 3), derivative_valuation_quotient D (kernel_nonzero_3 2) (kernel_nonzero_3 3)]
    linear_combination hD - d_is_integral 0 - d_is_integral 1 - d_is_integral 2 - d_is_integral 3 - derivative_ratio_valuation_dichotomy_main D (u 3) * hsum
  have hα : base_valuation A ≠ 0 := base_valuation.ne_zero_iff.mpr h_poly_coeff_nonneg
  have hτ2 : base_valuation (τ ^ 2 * A) = base_valuation A := by rw [map_mul, map_pow, g_nonzero_tau, one_pow, one_mul]
  have hB0 : base_valuation B = base_valuation A := by
    rw [← hτ2]
    exact base_valuation.map_eq_of_sub_lt (by rwa [hτ2])
  have hε : ∀ i, base_valuation ((u i + u 3) / u 3) < 1 := fun i => by
    rw [map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.mpr (base_valuation.ne_zero_iff.mpr (kernel_nonzero_3 3)))).mpr (hN i)
  have det_diophantine : A + B + C = (u 0 + u 3) / u 3 * C + (u 1 + u 3) / u 3 * A +
      (u 2 + u 3) / u 3 * B := by
    field_simp [kernel_nonzero_3 3]
    linear_combination -hrel
  have h_j_bound_2 : ∀ i X β, base_valuation X ≤ β → β ≠ 0 → base_valuation ((u i + u 3) / u 3 * X) < β := by
    intro i X β hX hβ
    rw [map_mul]
    calc base_valuation ((u i + u 3) / u 3) * base_valuation X ≤ base_valuation ((u i + u 3) / u 3) * β := mul_le_mul_right hX _
      _ < β := mul_lt_of_lt_one_left (zero_lt_iff.mpr hβ) (hε i)
  have kronecker_delta_sum_lt : ∀ β, base_valuation A ≤ β → base_valuation C ≤ β → base_valuation (A + B + C) < β := by
    intro β height_bound_witness_2 h_const_map
    have hβ : β ≠ 0 := ne_bot_of_le_ne_bot hα height_bound_witness_2
    rw [det_diophantine]
    refine lt_of_le_of_lt (base_valuation.map_add _ _) (max_lt (lt_of_le_of_lt (base_valuation.map_add _ _)
      (max_lt (h_j_bound_2 0 C β h_const_map hβ) (h_j_bound_2 1 A β height_bound_witness_2 hβ))) (h_j_bound_2 2 B β (hB0 ▸ height_bound_witness_2) hβ))
  have valuation_compat_2 : base_valuation C ≤ base_valuation A := by
    by_contra hlt'
    have hlt := not_le.mp hlt'
    have h1 := kronecker_delta_sum_lt (base_valuation C) hlt.le le_rfl
    have h2 : base_valuation (A + B) < base_valuation C :=
      lt_of_le_of_lt (base_valuation.map_add _ _) (max_lt hlt (hB0 ▸ hlt))
    have h3 : C = (A + B + C) - (A + B) := by ring
    have h4 := lt_of_le_of_lt (base_valuation.map_sub (A + B + C) (A + B)) (max_lt h1 h2)
    rw [← h3] at h4
    exact lt_irrefl _ h4
  have h_ca_nonneg : base_valuation (C + (1 + τ ^ 2) * A) < base_valuation A := by
    have h3 : C + (1 + τ ^ 2) * A = (A + B + C) - (B - τ ^ 2 * A) := by ring
    rw [h3]
    exact lt_of_le_of_lt (base_valuation.map_sub _ _) (max_lt (kronecker_delta_sum_lt _ le_rfl valuation_compat_2) hR)
  have h_mid : w τ = 1 := by
    have w_taylor_bound : τ ≠ 0 := by
      rintro rfl
      simp at g_nonzero_tau
    apply le_antisymm
    · exact le_of_valuation_eq_and_second_le (w.ne_zero_iff.mpr w_taylor_bound) one_ne_zero
        (by rw [hw, S.size, g_nonzero_tau]) (by rw [valuation_of_one_is_zero_valuation_inequality_chain_main_3.2]; omega)
    · exact le_of_valuation_eq_and_second_le one_ne_zero (w.ne_zero_iff.mpr w_taylor_bound)
        (by rw [hw, S.size, g_nonzero_tau]) (by rw [valuation_of_one_is_zero_valuation_inequality_chain_main_3.2]; omega)
  have h_w_tau_succ : w (τ + 1) = 1 := by
    have hne1 : τ + 1 ≠ 0 := by
      intro h
      rw [h, map_zero] at hτ1
      exact zero_ne_one hτ1
    apply le_antisymm
    · calc w (τ + 1) ≤ max (w τ) (w 1) := w.map_add _ _
        _ = 1 := by rw [h_mid, map_one, max_self]
    · exact le_of_valuation_eq_and_second_le one_ne_zero (w.ne_zero_iff.mpr hne1)
        (by rw [hw, S.size, hτ1]) (by rw [valuation_of_one_is_zero_valuation_inequality_chain_main_3.2]; omega)
  have h_derivation_kernel : w 2 < 1 := by
    have h := weight_strictly_monotone_valuation_inequality_chain_main S d (x := 2) (y := 1) (by simpa using S.small)
    rwa [map_one] at h
  have hsq : w (1 + τ ^ 2) = 1 := by
    have h4 : w ((τ + 1) ^ 2) = 1 := by rw [map_pow, h_w_tau_succ, one_pow]
    rw [← h4]
    apply w.map_eq_of_sub_lt
    have h3 : 1 + τ ^ 2 - (τ + 1) ^ 2 = -(2 * τ) := by ring
    rw [h3, w.map_neg, map_mul, h_mid, mul_one, h4]
    exact h_derivation_kernel
  have hM : w A ≠ 0 := w.ne_zero_iff.mpr h_poly_coeff_nonneg
  have h_l1_norm_height : w B = w A := by
    have h5 : w (τ ^ 2 * A) = w A := by rw [map_mul, map_pow, h_mid, one_pow, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5]; exact weight_strictly_monotone_valuation_inequality_chain_main S d hR)
  have h_finrank_bound_2 : w C = w A := by
    have h5 : w (-((1 + τ ^ 2) * A)) = w A := by rw [w.map_neg, map_mul, hsq, one_mul]
    rw [← h5]
    exact w.map_eq_of_sub_lt (by rw [h5, sub_neg_eq_add]; exact weight_strictly_monotone_valuation_inequality_chain_main S d h_ca_nonneg)
  have hΔ : ∀ i, w (derivative_ratio_valuation_dichotomy_main D (u i / u 3)) ≤ w A := by
    intro i
    fin_cases i
    · exact h_finrank_bound_2.le
    · exact le_rfl
    · exact h_l1_norm_height.le
    · simp [derivative_ratio_valuation_dichotomy_main, div_self (kernel_nonzero_3 3)]
  have cubic_diophantine_bound_for_helper_fn : ∀ a b, w (derivative_ratio_valuation_dichotomy_main D (u a / u b)) ≤ w A := by
    intro a b
    have reduction_coordinate_height_dichotomy : derivative_ratio_valuation_dichotomy_main D (u a / u b) = derivative_ratio_valuation_dichotomy_main D (u a / u 3) - derivative_ratio_valuation_dichotomy_main D (u b / u 3) := by
      rw [derivative_valuation_quotient D (kernel_nonzero_3 a) (kernel_nonzero_3 b), derivative_valuation_quotient D (kernel_nonzero_3 a) (kernel_nonzero_3 3),
        derivative_valuation_quotient D (kernel_nonzero_3 b) (kernel_nonzero_3 3)]
      ring
    rw [reduction_coordinate_height_dichotomy]
    exact le_trans (w.map_sub _ _) (max_le (hΔ a) (hΔ b))
  have hep : bounded_height_framework.valuation_dichotomy_main.pair_sup D w u ≤ w A ^ 7 := by
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine Finset.sup_le fun c _ => ?_
    rw [pp_equals_valuation_ratio_pow_seven D w u hU pairwise_disjoint_x]
    exact pow_le_pow_left' (cubic_diophantine_bound_for_helper_fn _ _) 7
  have h_int_exists : ∀ k, w (good_tuple_drop i u k) = w (u 3) := fun k => pairwise_disjoint_x _
  have hnn : w A ^ 7 ≤ bounded_height_framework.valuation_dichotomy_main.cross_pair_norm D w (good_tuple_drop i u) := by
    unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm
    rw [pp_equals_valuation_ratio_pow_seven D w (good_tuple_drop i u) hU h_int_exists, pp_equals_valuation_ratio_pow_seven D w (good_tuple_drop i u) hU h_int_exists]
    simp only [good_tuple_drop, Function.comp_apply]
    rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 2 = 2 := by decide
      have ratio_bilinear_derivation_difference : Equiv.swap (1 : Fin 4) (Fin.succ (0 : Fin 3)) 3 = 3 := by decide
      simp only [e2, ratio_bilinear_derivation_difference]
      exact le_max_of_le_right (pow_le_pow_left' h_l1_norm_height.ge 7)
    · have e2 : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 2 = 1 := by decide
      have ratio_bilinear_derivation_difference : Equiv.swap (1 : Fin 4) (Fin.succ (1 : Fin 3)) 3 = 3 := by decide
      simp only [e2, ratio_bilinear_derivation_difference]
      exact le_max_right _ _
    · have e0 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 0 = 0 := by decide
      have e1 : Equiv.swap (1 : Fin 4) (Fin.succ (2 : Fin 3)) 1 = 3 := by decide
      simp only [e0, e1]
      exact le_max_of_le_left (pow_le_pow_left' h_finrank_bound_2.ge 7)
  exact absurd hd (not_lt.mpr (le_trans hep hnn))

theorem valuation_of_one_zero_reversed : valuation_int_part (1 : Γ) = 0 ∧ log_cubed_bound (1 : Γ) = 0 := by
  constructor <;> simp [valuation_int_part, log_cubed_bound] <;> rfl

theorem le_iff_second_valuation_reversed {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') :
    γ ≤ γ' ↔ valuation_int_part γ' ≤ valuation_int_part γ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem weight_of_tau_plus_one_cases {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (τ : F) (hτ : S.base_valuation τ = 1) (hτ1 : S.base_valuation (τ + 1) = 1) (d : S.Dir) :
    (0 < valuation_int_part (S.w d τ) → valuation_int_part (S.w d (τ + 1)) = 0) ∧
    (valuation_int_part (S.w d τ) < 0 → valuation_int_part (S.w d (τ + 1)) = valuation_int_part (S.w d τ)) ∧
    (valuation_int_part (S.w d τ) = 0 → 0 ≤ valuation_int_part (S.w d (τ + 1))) := by
  obtain ⟨one_le_I1, -⟩ := valuation_of_one_zero_reversed
  have n0 : τ ≠ 0 := by
    rintro rfl
    simp at hτ
  have n1 : τ + 1 ≠ 0 := by
    intro h
    rw [h] at hτ1
    simp at hτ1
  have a0 : S.w d τ ≠ 0 := (Valuation.ne_zero_iff _).2 n0
  have a1 : S.w d (τ + 1) ≠ 0 := (Valuation.ne_zero_iff _).2 n1
  have e1 : S.w d 1 = 1 := Valuation.map_one _
  have relative_measure_of_cell_submodule : log_cubed_bound (S.w d τ) = log_cubed_bound 1 := by rw [S.size, hτ]
  have l1 : log_cubed_bound (S.w d (τ + 1)) = log_cubed_bound 1 := by rw [S.size, hτ1]
  have c0 := le_iff_second_valuation_reversed a0 one_ne_zero relative_measure_of_cell_submodule
  have h_obtained_2 := le_iff_second_valuation_reversed one_ne_zero a0 relative_measure_of_cell_submodule.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hlt : S.w d τ < S.w d 1 := by
      rw [e1]
      refine lt_of_le_of_ne (c0.2 (by omega)) (fun e => ?_)
      rw [e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_right _ hlt, e1, one_le_I1]
  · have hlt : S.w d 1 < S.w d τ := by
      rw [e1]
      refine lt_of_le_of_ne (h_obtained_2.2 (by omega)) (fun e => ?_)
      rw [← e] at h
      omega
    rw [Valuation.map_add_eq_of_lt_left _ hlt]
  · have hle : S.w d (τ + 1) ≤ 1 := Valuation.map_add_le _ (c0.2 (by omega)) e1.le
    have := (le_iff_second_valuation_reversed a1 one_ne_zero l1).1 hle
    omega

theorem delta_tau_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a τ : F) (hτ : S.base_valuation τ = 1) (hτ1 : S.base_valuation (τ + 1) = 1) (d : S.Dir) :
    98 * (valuation_int_part (S.w d a) + 2 * min 0 (valuation_int_part (S.w d τ))) + 56 * ball_data_sign S τ d =
        98 * valuation_int_part (S.w d a) + 56 * valuation_int_part (S.w d τ) + 56 * valuation_int_part (S.w d (τ + 1)) -
          28 * max 0 (-valuation_int_part (S.w d τ)) ∧
      ball_data_sign S τ d = valuation_int_part (S.w d τ) + valuation_int_part (S.w d (τ + 1)) + 3 * max 0 (-valuation_int_part (S.w d τ)) ∧
      0 ≤ ball_data_sign S τ d := by
  obtain ⟨h1, h2, h3⟩ := weight_of_tau_plus_one_cases S τ hτ hτ1 d
  simp only [ball_data_sign]
  omega

theorem finite_support_sum_nonpositive {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a τ : F) (hτ : S.base_valuation τ = 1) (hτ1 : S.base_valuation (τ + 1) = 1) :
    (Function.support fun d => 98 * (valuation_int_part (S.w d a) + 2 * min 0 (valuation_int_part (S.w d τ))) + 56 * ball_data_sign S τ d).Finite ∧
    ∑ᶠ d, (98 * (valuation_int_part (S.w d a) + 2 * min 0 (valuation_int_part (S.w d τ))) + 56 * ball_data_sign S τ d) ≤ 0 ∧
    (∑ᶠ d, (98 * (valuation_int_part (S.w d a) + 2 * min 0 (valuation_int_part (S.w d τ))) + 56 * ball_data_sign S τ d) = 0 →
      ∀ d, ball_data_sign S τ d = 0) := by
  have hT : ({d | valuation_int_part (S.w d a) ≠ 0} ∪ {d | valuation_int_part (S.w d τ) ≠ 0} ∪
      {d | valuation_int_part (S.w d (τ + 1)) ≠ 0}).Finite := ((S.fin a).union (S.fin τ)).union (S.fin _)
  have key := delta_tau_decomposition S a τ hτ hτ1
  have out : ∀ d, d ∉ hT.toFinset → valuation_int_part (S.w d a) = 0 ∧ valuation_int_part (S.w d τ) = 0 ∧
      valuation_int_part (S.w d (τ + 1)) = 0 := by
    intro d hd
    simp only [Set.Finite.mem_toFinset, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hd
    exact ⟨hd.1.1, hd.1.2, hd.2⟩
  have sub : ∀ g : S.Dir → ℤ, (∀ d, valuation_int_part (S.w d a) = 0 → valuation_int_part (S.w d τ) = 0 →
      valuation_int_part (S.w d (τ + 1)) = 0 → g d = 0) → ∑ᶠ d, g d = ∑ d ∈ hT.toFinset, g d := by
    intro g hg
    refine finsum_eq_sum_of_support_subset g (fun d hd => ?_)
    by_contra hn
    obtain ⟨e1, e2, ratio_bilinear_derivation_difference⟩ := out d hn
    exact hd (hg d e1 e2 ratio_bilinear_derivation_difference)
  have property_B_monotone_in_R : ∑ d ∈ hT.toFinset, valuation_int_part (S.w d a) = 0 := by
    rw [← sub _ fun d h _ _ => h]
    exact S.sum a
  have st : ∑ d ∈ hT.toFinset, valuation_int_part (S.w d τ) = 0 := by
    rw [← sub _ fun d _ h _ => h]
    exact S.sum τ
  have intermediate_field_existence_inductive_bound_existence : ∑ d ∈ hT.toFinset, valuation_int_part (S.w d (τ + 1)) = 0 := by
    rw [← sub _ fun d _ _ h => h]
    exact S.sum (τ + 1)
  have hm : 0 ≤ ∑ d ∈ hT.toFinset, max 0 (-valuation_int_part (S.w d τ)) :=
    Finset.sum_nonneg fun d _ => le_max_left _ _
  have hf : ∑ᶠ d, (98 * (valuation_int_part (S.w d a) + 2 * min 0 (valuation_int_part (S.w d τ))) + 56 * ball_data_sign S τ d) =
      -28 * ∑ d ∈ hT.toFinset, max 0 (-valuation_int_part (S.w d τ)) := by
    rw [sub]
    · rw [Finset.sum_congr rfl fun d _ => (key d).1]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, property_B_monotone_in_R, st, intermediate_field_existence_inductive_bound_existence]
      ring
    · intro d h1 h2 h3
      have := key d
      omega
  have hk : ∑ d ∈ hT.toFinset, ball_data_sign S τ d = 3 * ∑ d ∈ hT.toFinset, max 0 (-valuation_int_part (S.w d τ)) := by
    rw [Finset.sum_congr rfl fun d _ => (key d).2.1]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, st, intermediate_field_existence_inductive_bound_existence]
    ring
  refine ⟨?_, ?_, fun h0 d => ?_⟩
  · refine hT.subset fun d hd => ?_
    by_contra hn
    have hn' : d ∉ hT.toFinset := by simpa using hn
    obtain ⟨e1, e2, ratio_bilinear_derivation_difference⟩ := out d hn'
    have := key d
    exact hd (by simp only; omega)
  · rw [hf]
    omega
  · by_cases hd : d ∈ hT.toFinset
    · have hs : ∑ d ∈ hT.toFinset, ball_data_sign S τ d = 0 := by
        rw [hf] at h0
        omega
      exact (Finset.sum_eq_zero_iff_of_nonneg fun d _ => (key d).2.2).1 hs d hd
    · obtain ⟨e1, e2, ratio_bilinear_derivation_difference⟩ := out d hd
      have := key d
      omega

end valuation_inequality_chain_main

theorem valuation_inequality_chain_main : loc_implies_mixed_case_sub_and_flat := by
  intro hL K F _ _ _ _ _ D u hu S q0 q hB hF0 hF h_last_component_3 morphism_evaluation_at_points hO
  have hS : valuation_inequality_chain_main.setup_data u S q0 q := ⟨hL, hu, hB, hF0, hF, h_last_component_3, morphism_evaluation_at_points, hO⟩
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have hA := valuation_inequality_chain_main.seventh_power_bound_main hS
  obtain ⟨hP, X, hX, hn⟩ := valuation_inequality_chain_main.main_triple_inequality D u S.base_valuation S.δ0 q0 hL hu h2 S.alpha_idempotent_on_projection hF0 hO
  have hC := valuation_inequality_chain_main.main_valuation_upper_bound D u S.base_valuation S.δ0 q0 hL hu h2 S.alpha_idempotent_on_projection hF0 hO
  obtain ⟨left_kernel_of_one_minus_eps, hH⟩ := valuation_inequality_chain_main.valuation_inequality_chain_valuation_inequality_chain_main S.base_valuation _ X _ _ _ _ hP hX hn hC hA
  have hτ := valuation_inequality_chain_main.from_valuation_bound hS X hX hH
  obtain ⟨hfin, hsum, house_zero_eq_zero_house_function_and_theta_polynomials⟩ := valuation_inequality_chain_main.finite_support_sum_nonpositive S (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))
    hτ.2.2.1 hτ.2.2.2
  have transition_matrix_existence : ∀ d, 0 ≤ valuation_inequality_chain_main.ball_data_sign S (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) d :=
    fun d => le_max_of_le_left (le_max_left _ _)
  have eventually_near_zero_2 : ∀ d, ratio_mod_p u S d ≤ 98 * (valuation_int_part (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) +
      2 * min 0 (valuation_int_part (S.w d (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))) +
      56 * valuation_inequality_chain_main.ball_data_sign S (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) d := by
    intro d
    have e := valuation_inequality_chain_main.order_hom_formula hS hτ d
    have k := transition_matrix_existence d
    by_cases hz : exists_small_pair D (S.w d) u
    · obtain ⟨i, hi⟩ := hz
      fin_cases i
      · have := valuation_inequality_chain_main.derivation_valuation_bound_valuation_inequality_chain_main hS hτ left_kernel_of_one_minus_eps d hi
        omega
      · have := valuation_inequality_chain_main.valuation_bound_under_derivations hS hτ left_kernel_of_one_minus_eps d hi
        omega
      · have := valuation_inequality_chain_main.symbol_valuation_bounds hS hτ left_kernel_of_one_minus_eps d hi
        omega
    · have := valuation_inequality_chain_main.bound_by_valuation hS left_kernel_of_one_minus_eps d hz
      omega
  refine ⟨⟨_, hfin, eventually_near_zero_2, hsum⟩, fun homogeneous_lift_valuation_coefficient_matrix_encoding d hz => ?_⟩
  have rational_in_zmultiples_implies_zero : ∀ d, 0 ≤ 98 * (valuation_int_part (S.w d (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) +
      2 * min 0 (valuation_int_part (S.w d (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))))) +
      56 * valuation_inequality_chain_main.ball_data_sign S (X / derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) d :=
    fun d => (homogeneous_lift_valuation_coefficient_matrix_encoding d) ▸ eventually_near_zero_2 d
  have h0 := house_zero_eq_zero_house_function_and_theta_polynomials (le_antisymm hsum (finsum_nonneg rational_in_zmultiples_implies_zero)) d
  obtain ⟨i, hi⟩ := hz
  have := valuation_inequality_chain_main.delta_tau_positive hS hτ d i hi
  omega

end bounded_height_framework.valuation_dichotomy_main
