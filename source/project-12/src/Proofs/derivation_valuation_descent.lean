import Proofs.polynomial_valuation_dichotomy

noncomputable section

namespace bounded_height_framework.valuation_dichotomy_main

open bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework Polynomial Equiv
open Classical

namespace derivation_valuation_descent

theorem derivation_log_quotient_rule_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  unfold derivative_ratio_valuation_dichotomy_main
  rw [h]
  field_simp
  ring

theorem bound_product_seventh_power {B A N c a b a' o one_le_I1 : Γ} (h : B * o ≤ a' * one_le_I1)
    (h1 : a' * a * one_le_I1 ^ 7 * c ≤ N) (hb : b ≤ A) (ha' : a' ≤ A) :
    B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  calc B ^ 7 * (a * b * o ^ 7 * c) = b * (a * (B * o) ^ 7 * c) := by
        rw [mul_pow]; simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ b * (a * (a' * one_le_I1) ^ 7 * c) :=
        mul_le_mul' le_rfl
          (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) le_rfl)
    _ = (b * a' ^ 6) * (a' * a * one_le_I1 ^ 7 * c) := by
        rw [mul_pow, show a' ^ 7 = a' ^ 6 * a' by rw [← pow_succ]]
        simp only [mul_comm, mul_left_comm, mul_assoc]
    _ ≤ (A * A ^ 6) * N := mul_le_mul' (mul_le_mul' hb (pow_le_pow_left₀ zero_le ha' 6)) h1
    _ = A ^ 7 * N := by rw [← pow_succ']

theorem bound_product_seventh_power_max {B A N c a b a' b' o one_le_I1 three_le_two_pow_I1 : Γ} (h : B * o ≤ max (a' * one_le_I1) (b' * three_le_two_pow_I1))
    (h1 : a' * a * one_le_I1 ^ 7 * c ≤ N) (h2 : b' * b * three_le_two_pow_I1 ^ 7 * c ≤ N) (ha : a ≤ A) (hb : b ≤ A)
    (ha' : a' ≤ A) (hb' : b' ≤ A) : B ^ 7 * (a * b * o ^ 7 * c) ≤ A ^ 7 * N := by
  rcases max_choice (a' * one_le_I1) (b' * three_le_two_pow_I1) with hm | hm <;> rw [hm] at h
  · exact bound_product_seventh_power h h1 hb ha'
  · rw [mul_comm a b]
    exact bound_product_seventh_power h h2 ha hb'

theorem valuation_seventh_power_inequality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) :
    w (u 0 + u 1) ^ 7 * pair_sup D w u ≤ norm_sup w u ^ 7 * cross_pair_norm D w u := by
  have kernel_nonzero_3 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  obtain ⟨l, hl⟩ : ∃ l : Fin 4 → F, ∀ i, derivative_ratio_valuation_dichotomy_main D (u i) = l i := ⟨fun i => derivative_ratio_valuation_dichotomy_main D (u i), fun _ => rfl⟩
  have hD : u 0 * l 0 + u 1 * l 1 + u 2 * l 2 + u 3 * l 3 = 0 := by
    have e : ∀ i, u i * l i = D (u i) := fun i => by
      rw [← hl i, derivative_ratio_valuation_dichotomy_main, mul_div_cancel₀ _ (kernel_nonzero_3 i)]
    rw [e, e, e, e, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = l i - l j := fun i j => by
    rw [derivation_log_quotient_rule_derivation_valuation_descent D (kernel_nonzero_3 i) (kernel_nonzero_3 j), hl, hl]
  set A := norm_sup w u with ha_def_2
  have hle : ∀ i, w (u i) ≤ A := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (l i - l j) ^ 7 * (A ^ 2)⁻¹ := by
    intro i j
    simp only [pp]
    rw [hom, map_mul, map_mul, map_pow, div_eq_mul_inv]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j
    rw [hpp, hpp, Valuation.map_sub_swap w (l i) (l j), mul_comm (w (u i))]
  have height_zero_one_bound : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
  have h23 : pp D w u 2 3 ≤ cross_pair_norm D w u := le_max_right _ _
  have eval_sum_result : pp D w u 1 0 ≤ cross_pair_norm D w u := hsym 0 1 ▸ height_zero_one_bound
  have h32 : pp D w u 3 2 ≤ cross_pair_norm D w u := hsym 2 3 ▸ h23
  have hdiag : ∀ i, pp D w u i i ≤ cross_pair_norm D w u := fun i => by
    rw [hpp, sub_self, map_zero, zero_pow (by norm_num), mul_zero, zero_mul]
    exact zero_le
  have hB : w (u 0 + u 1) ≤ A := le_trans (Valuation.map_add w _ _) (max_le (hle 0) (hle 1))
  have h_j_bound_2 : ∀ i j, pp D w u i j ≤ cross_pair_norm D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * cross_pair_norm D w u := fun i j h =>
    mul_le_mul' (pow_le_pow_left₀ zero_le hB 7) h
  have h_shift_degree_eq : ∀ i i' j j' : Fin 4, u i + u i' = u 0 + u 1 →
      u i * l i + u i' * l i' + u j * l j + u j' * l j' = 0 →
      u i + u i' + u j + u j' = 0 →
      pp D w u i' i ≤ cross_pair_norm D w u → pp D w u j' j ≤ cross_pair_norm D w u →
      w (u 0 + u 1) ^ 7 * pp D w u i j ≤ A ^ 7 * cross_pair_norm D w u := by
    intro i i' j j' hb h_analytic_2 hs hi hj
    have fiber_product_construction : (u 0 + u 1) * (l i - l j) = -(u i' * (l i' - l i) + u j' * (l j' - l j)) := by
      rw [← hb]; linear_combination h_analytic_2 - l j * hs
    have boolean_component_weight : w (u 0 + u 1) * w (l i - l j) ≤
        max (w (u i') * w (l i' - l i)) (w (u j') * w (l j' - l j)) := by
      rw [← map_mul, ← map_mul, ← map_mul, fiber_product_construction, Valuation.map_neg]
      exact Valuation.map_add w _ _
    rw [hpp] at hi hj ⊢
    exact bound_product_seventh_power_max boolean_component_weight hi hj (hle i) (hle j) (hle i') (hle j')
  have h_lattice_component := h_shift_degree_eq 1 0 3 2 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    height_zero_one_bound h23
  have h_product_set_component := h_shift_degree_eq 0 1 3 2 rfl (by linear_combination hD) (by linear_combination hsum) eval_sum_result h23
  have h_pow_le_7 := h_shift_degree_eq 1 0 2 3 (add_comm _ _) (by linear_combination hD) (by linear_combination hsum)
    height_zero_one_bound h32
  have h_in_lattice := h_shift_degree_eq 0 1 2 3 rfl (by linear_combination hD) (by linear_combination hsum) eval_sum_result h32
  have key : ∀ c : Fin 4 × Fin 4, w (u 0 + u 1) ^ 7 * pp D w u c.1 c.2 ≤ A ^ 7 * cross_pair_norm D w u := by
    rintro ⟨i, j⟩
    have h4 : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases h4 i with rfl | rfl | rfl | rfl <;> rcases h4 j with rfl | rfl | rfl | rfl
    · exact h_j_bound_2 _ _ (hdiag 0)
    · exact h_j_bound_2 _ _ height_zero_one_bound
    · exact h_in_lattice
    · exact h_product_set_component
    · exact h_j_bound_2 _ _ eval_sum_result
    · exact h_j_bound_2 _ _ (hdiag 1)
    · exact h_pow_le_7
    · exact h_lattice_component
    · rw [hsym 2 0]; exact h_in_lattice
    · rw [hsym 2 1]; exact h_pow_le_7
    · exact h_j_bound_2 _ _ (hdiag 2)
    · exact h_j_bound_2 _ _ h23
    · rw [hsym 3 0]; exact h_product_set_component
    · rw [hsym 3 1]; exact h_lattice_component
    · exact h_j_bound_2 _ _ h32
    · exact h_j_bound_2 _ _ (hdiag 3)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
  have hep : pair_sup D w u = pp D w u c.1 c.2 := hc
  rw [hep]
  exact key c

theorem derivation_log_derivative_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x : F} (hx : x ≠ 0) : D x = x * derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main; field_simp

theorem derivation_log_quotient_rule_dup {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem log_derivative_neg_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]

theorem descent_inequality_conclusion {s β N L B J E n : Γ} (hs1 : s < 1) (hβ : 0 < β) (h_graded_ring_cond : β < s)
    (hB : B ≤ max (s * N) (β * L)) (hE : E = s * L ^ 7) (hn : n = max (s * s * N ^ 7) (B ^ 7))
    (n_le_e : n < E) (hpos : 0 < E * n) (height_eq_one_when_in_ring : β ^ 7 * E ^ 2 / s ^ 5 ≤ E * n)
    (hjs : (J ^ 7 / s ^ 5) ^ 2 ≤ E * n) :
    n = s * s * N ^ 7 ∧ 0 < L ∧ 0 < N ∧ J ^ 2 < L * s * N ∧ B ^ 2 < L * s * N ∧
      β ^ 2 * L ^ 2 < L * s * N ∧ β * L * B < L * s * N := by
  have hs0 : 0 < s := hβ.trans h_graded_ring_cond
  have hsne : s ≠ 0 := hs0.ne'
  have h_beta : β ≠ 0 := hβ.ne'
  have h_sym : E * n ≠ 0 := hpos.ne'
  have h_e_eq_zero : E ≠ 0 := left_ne_zero_of_mul h_sym
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := right_ne_zero_of_mul h_sym
  have l_pos : L ≠ 0 := by
    rintro rfl
    exact h_e_eq_zero (by rw [hE]; simp)
  have hLp : 0 < L := zero_lt_iff.2 l_pos
  have one_le_exp_beta : β < 1 := h_graded_ring_cond.trans hs1
  have product_le_c_m_sq_both_le_m : β ^ 7 * E ≤ s ^ 5 * n := by
    rw [div_le_iff₀ (pow_pos hs0 5)] at height_eq_one_when_in_ring
    have e1 : β ^ 7 * E ^ 2 = (β ^ 7 * E) * E := by field_simp
    have e2 : E * n * s ^ 5 = (s ^ 5 * n) * E := by field_simp
    rw [e1, e2] at height_eq_one_when_in_ring
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 h_e_eq_zero)).1 height_eq_one_when_in_ring
  have h_degree_triple_prop : s ^ 5 < s := by
    have : s ^ 5 = s * s ^ 4 := by field_simp
    rw [this]
    calc s * s ^ 4 < s * 1 := mul_lt_mul_of_pos_left (pow_lt_one₀ zero_le (hs1) (by norm_num)) hs0
      _ = s := mul_one s
  have hnn : n = s * s * N ^ 7 := by
    rw [hn]
    refine max_eq_left ?_
    rcases le_max_iff.1 hB with hB1 | hB1
    ·
      have a1 : B ^ 7 ≤ (s * N) ^ 7 := pow_le_pow_left₀ zero_le hB1 7
      have a2 : (s * N) ^ 7 = (s * s * N ^ 7) * s ^ 5 := by field_simp
      rw [a2] at a1
      exact a1.trans (mul_le_of_le_one_right' (pow_le_one₀ zero_le hs1.le))
    ·
      by_contra h
      have h' : n = B ^ 7 := by rw [hn, max_eq_right (le_of_not_ge h)]
      have a1 : n ≤ (β * L) ^ 7 := by rw [h']; exact pow_le_pow_left₀ zero_le hB1 7
      have a2 : β ^ 7 * E ≤ β ^ 7 * (s ^ 5 * L ^ 7) := by
        calc β ^ 7 * E ≤ s ^ 5 * n := product_le_c_m_sq_both_le_m
          _ ≤ s ^ 5 * (β * L) ^ 7 := mul_le_mul' le_rfl a1
          _ = β ^ 7 * (s ^ 5 * L ^ 7) := by field_simp
      have a3 : E ≤ s ^ 5 * L ^ 7 := (mul_le_mul_iff_of_pos_left (pow_pos hβ 7)).1 a2
      rw [hE] at a3
      have a_le_t_minus_invR_times_J_with_Q : s ^ 5 * L ^ 7 < s * L ^ 7 := mul_lt_mul_of_pos_right h_degree_triple_prop (pow_pos hLp 7)
      exact absurd a3 (not_le.2 a_le_t_minus_invR_times_J_with_Q)
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rintro rfl
    exact quadratic_form_real_part_nonnegativity (by rw [hnn]; simp)
  have h_intro_14 : 0 < N := zero_lt_iff.2 valuation_bound_submodule_2
  have hM : 0 < L * s * N := mul_pos (mul_pos hLp hs0) h_intro_14
  have product_le_c_m_sq_one_le_cm : β ^ 7 * L ^ 7 ≤ s ^ 6 * N ^ 7 := by
    have a1 : s * (β ^ 7 * L ^ 7) ≤ s * (s ^ 6 * N ^ 7) := by
      calc s * (β ^ 7 * L ^ 7) = β ^ 7 * E := by rw [hE]; field_simp
        _ ≤ s ^ 5 * n := product_le_c_m_sq_both_le_m
        _ = s * (s ^ 6 * N ^ 7) := by rw [hnn]; field_simp
    exact (mul_le_mul_iff_of_pos_left hs0).1 a1
  have h_r_prime : β ^ 2 * L ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    have growth_bound : β ^ 7 < s := (pow_le_of_le_one zero_le one_le_exp_beta.le (by norm_num)).trans_lt h_graded_ring_cond
    calc (β ^ 2 * L ^ 2) ^ 7 = (β ^ 7 * L ^ 7) * (β ^ 7 * L ^ 7) := by field_simp
      _ ≤ (s ^ 6 * N ^ 7) * (β ^ 7 * L ^ 7) := mul_le_mul' product_le_c_m_sq_one_le_cm le_rfl
      _ = (s ^ 6 * N ^ 7 * L ^ 7) * β ^ 7 := by field_simp
      _ < (s ^ 6 * N ^ 7 * L ^ 7) * s :=
          mul_lt_mul_of_pos_left growth_bound
            (mul_pos (mul_pos (pow_pos hs0 6) (pow_pos h_intro_14 7)) (pow_pos hLp 7))
      _ = (L * s * N) ^ 7 := by field_simp
  have h_alg_indep_basis : B < L := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    calc B ^ 7 ≤ n := by rw [hn]; exact le_max_right _ _
      _ < E := n_le_e
      _ = s * L ^ 7 := hE
      _ ≤ L ^ 7 := mul_le_of_le_one_left' hs1.le
  have hsN : 0 < s * N := mul_pos hs0 h_intro_14
  have etale_lifting_3 : B ^ 2 < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc B ^ 2 = B * B := pow_two B
        _ ≤ B * (s * N) := mul_le_mul' le_rfl hB1
        _ < L * (s * N) := mul_lt_mul_of_pos_right h_alg_indep_basis hsN
        _ = L * s * N := (mul_assoc _ _ _).symm
    · calc B ^ 2 ≤ (β * L) ^ 2 := pow_le_pow_left₀ zero_le hB1 2
        _ = β ^ 2 * L ^ 2 := mul_pow _ _ _
        _ < L * s * N := h_r_prime
  have left_kernel_of_one_minus_eps : J ^ 2 < L * s * N := by
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [div_pow, div_le_iff₀ (pow_pos (pow_pos hs0 5) 2), hE, hnn] at hjs
    have h_dual_pair : s ^ 6 < 1 := pow_lt_one₀ zero_le hs1 (by norm_num)
    calc (J ^ 2) ^ 7 = (J ^ 7) ^ 2 := by field_simp
      _ ≤ s * L ^ 7 * (s * s * N ^ 7) * (s ^ 5) ^ 2 := hjs
      _ = (L * s * N) ^ 7 * s ^ 6 := by field_simp
      _ < (L * s * N) ^ 7 * 1 := mul_lt_mul_of_pos_left h_dual_pair (pow_pos hM 7)
      _ = (L * s * N) ^ 7 := mul_one _
  have beta_l_b_lt_l_sn : β * L * B < L * s * N := by
    rcases le_max_iff.1 hB with hB1 | hB1
    · calc β * L * B ≤ β * L * (s * N) := mul_le_mul' le_rfl hB1
        _ = β * (L * s * N) := by field_simp
        _ < 1 * (L * s * N) := mul_lt_mul_of_pos_right one_le_exp_beta hM
        _ = L * s * N := one_mul _
    · calc β * L * B ≤ β * L * (β * L) := mul_le_mul' le_rfl hB1
        _ = β ^ 2 * L ^ 2 := by field_simp
        _ < L * s * N := h_r_prime
  exact ⟨hnn, hLp, h_intro_14, left_kernel_of_one_minus_eps, etale_lifting_3, h_r_prime, beta_l_b_lt_l_sn⟩

theorem perm_invariant_derivation_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ norm_sup w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))

theorem pp_perm_reindex_derivation_valuation_descent_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [perm_invariant_derivation_valuation_descent]; rfl

theorem perm_invariant_derivation_valuation_descent_2_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm_reindex_derivation_valuation_descent_2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [pp_perm_reindex_derivation_valuation_descent_2]; simp
      _ ≤ pair_sup D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
          (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem perm_closed {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem seventh_power_bound_via_delta_q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (h2 : (2 : F) ≠ 0)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (corollary_Q : u 0 + u 1 ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0)
    (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hN : witt_congruence_pair D w u) (h13 : w (u 1) < w (u 3))
    (hz : key_bound D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7) (hpos : 0 < pair_sup D w u * cross_pair_norm D w u)
    (hep : pair_sup D w u ≤ pp D w u 1 3) :
    (pair_sup D w u * cross_pair_norm D w u) ^ 7 ≤ valuation_lt_r w u (normalized_cross_term D δ q u / u 0) := by
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2' := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have h_decomp_5 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hbs : u 0 + u 1 = -(u 2 + u 3) := by linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [hbs, Valuation.map_neg]
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : norm_sup w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (height_zero_one_bound.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have zero_character_bounded_denominator : w (u 0 / u 3) = w (u 1 / u 3) := by rw [map_div₀, map_div₀, height_zero_one_bound]
  have norm_inv_two_rat_le_one : w (u 2 / u 3) = 1 := by rw [map_div₀, h23, div_self h_decomp_5]
  have h_int_rat_pair : w (u 0 / u 1) = 1 := by
    rw [map_div₀, height_zero_one_bound, div_self ((Valuation.ne_zero_iff w).2 h1)]
  have hs1 : w (u 1 / u 3) < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_decomp_5)]; exact h13
  have beta_ne_zero : 0 < w ((u 0 + u 1) / u 3) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (div_ne_zero corollary_Q h3))
  have h_graded_ring_cond : w ((u 0 + u 1) / u 3) < w (u 1 / u 3) := by
    rw [map_div₀, map_div₀]
    exact (div_lt_div_iff_of_pos_right (zero_lt_iff.2 h_decomp_5)).2 hN.2.1
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, derivation_log_quotient_rule_dup D (kernel_nonzero_3 i) (kernel_nonzero_3 j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hE : pair_sup D w u = w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7 := by
    apply le_antisymm
    · rw [hpp, div_self h3, map_one, mul_one] at hep; exact hep
    · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
        (Finset.mem_univ (1, 3))
      rw [hpp, div_self h3, map_one, mul_one] at this; exact this
  have hn : cross_pair_norm D w u = max (w (u 1 / u 3) * w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) ^ 7)
      (w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7) := by
    unfold cross_pair_norm; rw [hpp, hpp, zero_character_bounded_denominator, norm_inv_two_rat_le_one, div_self h3, map_one, one_mul, one_mul]
  have sum_proj_eq_zero : u 2 * derivative_ratio_valuation_dichotomy_main D (u 2) = -(u 0 * derivative_ratio_valuation_dichotomy_main D (u 0) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1) + u 3 * derivative_ratio_valuation_dichotomy_main D (u 3)) := by
    rw [← derivation_log_derivative_derivation_valuation_descent D h2', ← derivation_log_derivative_derivation_valuation_descent D h0, ← derivation_log_derivative_derivation_valuation_descent D h1,
      ← derivation_log_derivative_derivation_valuation_descent D h3]
    have : u 2 = -(u 0 + u 1 + u 3) := by linear_combination hsum
    rw [this, map_neg, map_add, map_add]
  have h_approximation_4 : derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) =
      (u 0 * derivative_ratio_valuation_dichotomy_main D (u 0) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1)) / (u 0 + u 1) - derivative_ratio_valuation_dichotomy_main D (u 3) := by
    rw [derivation_log_quotient_rule_dup D corollary_Q h3, ← derivation_log_derivative_derivation_valuation_descent D h0, ← derivation_log_derivative_derivation_valuation_descent D h1, ← map_add]
    rfl
  have h_rel_bound_3 : u 2 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) =
      -(u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1))) - (u 0 + u 1) / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) := by
    field_simp
    linear_combination sum_proj_eq_zero - derivative_ratio_valuation_dichotomy_main D (u 3) * hsum
  have h_param_power_bound : (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) =
      -(u 2 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3))) := by
    rw [h_approximation_4]
    field_simp
    linear_combination sum_proj_eq_zero - derivative_ratio_valuation_dichotomy_main D (u 3) * hsum
  have hB : w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) ≤ max (w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)))
      (w ((u 0 + u 1) / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3))) := by
    have := congrArg w h_rel_bound_3
    rw [map_mul, norm_inv_two_rat_le_one, one_mul] at this
    rw [this]
    refine (Valuation.map_sub w _ _).trans (max_le_max (le_of_eq ?_) (le_of_eq ?_))
    · rw [Valuation.map_neg, map_mul, zero_character_bounded_denominator]
    · rw [map_mul]
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 1 / u 3) := by
    unfold min_pair_ratio; rw [hnA, height_zero_one_bound, max_self, h23, max_self, min_eq_left h13.le, map_div₀]
  unfold key_bound at hz
  have height_eq_one_when_in_ring := (le_max_of_le_left (le_max_right _ _)).trans hz.le
  have hjs := (le_max_of_le_right (le_max_right _ _)).trans hz.le
  rw [pow_le_pow_iff_left₀ zero_le zero_le (by norm_num), hnA, ← map_div₀, eval2_homogeneous_scaling_compatible_embedding_lifting] at height_eq_one_when_in_ring
  rw [show case_bound D w δ u ^ 14 = (case_bound D w δ u ^ 2) ^ 7 by rw [← pow_mul],
    pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)] at hjs
  have case_bound_eq : case_bound D w δ u = w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 /
      w (u 1 / u 3) ^ 5 := by
    unfold case_bound
    simp only [hN, ↓reduceIte]
    rw [hnA, ← map_pow w (u 3), ← map_mul]
    have : (∏ i, u i) * sum_ratio_term D δ u ^ 7 * u 3 ^ 3 =
        ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 / (u 1 / u 3) ^ 5 *
          (u 0 / u 1 * (u 2 / u 3)) := by
      unfold sum_ratio_term; rw [Fin.prod_univ_four]; field_simp
    rw [this, map_mul, map_mul, h_int_rat_pair, norm_inv_two_rat_le_one, mul_one, mul_one, map_div₀, map_pow, map_pow]
  rw [case_bound_eq] at hjs
  obtain ⟨hnn, hLp, h_intro_14, left_kernel_of_one_minus_eps, etale_lifting_3, h_r_prime, beta_l_b_lt_l_sn⟩ :=
    descent_inequality_conclusion hs1 beta_ne_zero h_graded_ring_cond hB hE hn hN.1 hpos height_eq_one_when_in_ring hjs
  have l_pos : derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3) ≠ 0 := (Valuation.ne_zero_iff w).1 hLp.ne'
  have valuation_bound_submodule_2 : derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1) ≠ 0 := (Valuation.ne_zero_iff w).1 h_intro_14.ne'
  have hT : (u 0 + u 1) / u 3 * (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3))) =
      u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) := by
    rw [h_approximation_4]; field_simp; ring
  have hU : -u 1 / u 3 = -(u 1 / u 3) := neg_div _ _
  have h_val_bound_4 : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3) := by
    rw [hU, log_derivative_neg_derivation_valuation_descent, derivation_log_quotient_rule_dup D h1 h3]
  have b_ne_zero_x : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero corollary_Q h3
  have h_tensor_nonzero : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
  have hUne : -u 1 / u 3 ≠ 0 := by rw [hU]; exact neg_ne_zero.2 h_tensor_nonzero
  have h_w_deriv_eq : w ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) = w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) := by
    rw [h_param_power_bound, Valuation.map_neg, map_mul, norm_inv_two_rat_le_one, one_mul]
  have h_delta_nonneg : δ 0 = 0 := by
    have := hδ.mul 0 0
    simpa using this
  have h_local_choice : w (δ (u 1 / u 3) + δ (-(u 1 / u 3))) ≤ w 2 * w (u 1 / u 3) := by
    have := hδ.add (u 1 / u 3) (-(u 1 / u 3))
    rw [add_neg_cancel, h_delta_nonneg, Valuation.map_neg, max_self,
      show (0 : F) - δ (u 1 / u 3) - δ (-(u 1 / u 3)) = -(δ (u 1 / u 3) + δ (-(u 1 / u 3))) by ring,
      Valuation.map_neg] at this
    simpa using this
  have h_eq_9 : (u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (δ (u 1 / u 3) + δ (-(u 1 / u 3))) * D ((u 0 + u 1) / u 3) / (2 * (u 1 / u 3)) := by
    rw [hU]; unfold delta_symbol_half symbol; rw [map_neg]; field_simp; ring
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff w).2 h2
  have h_period_domain_exists : w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      max (w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
        (w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3))) := by
    rw [h_eq_9]
    refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
    rw [map_div₀, map_mul, map_mul, derivation_log_derivative_derivation_valuation_descent D b_ne_zero_x, h_w_deriv_eq,
      div_le_iff₀ (zero_lt_iff.2 (mul_ne_zero exists_lift_with_decomposition ((Valuation.ne_zero_iff w).2 h_tensor_nonzero)))]
    calc _ ≤ w 2 * w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) := mul_le_mul' h_local_choice le_rfl
      _ = w (derivative_ratio_valuation_dichotomy_main D (u 2) - derivative_ratio_valuation_dichotomy_main D (u 3)) * (w 2 * w (u 1 / u 3)) := mul_comm _ _
  set M := w (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) * w (u 1 / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) with hM
  have omega1_relation : M ≠ 0 := (mul_pos (mul_pos hLp (beta_ne_zero.trans h_graded_ring_cond)) h_intro_14).ne'
  have e1 : w (((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_pow]
    rcases le_max_iff.1 h_period_domain_exists with h | h
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt left_kernel_of_one_minus_eps
    · exact (pow_le_pow_left₀ zero_le h 2).trans_lt etale_lifting_3
  have e2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 *
      ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ^ 2) < M := by
    rw [map_mul, map_pow (w) ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)), h_w_deriv_eq]
    refine lt_of_le_of_lt ?_ etale_lifting_3
    refine mul_le_of_le_one_left' ?_
    rw [map_div₀, map_pow,
      div_le_one₀ (pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hUne)) 2)]
    exact hq.bound _
  have ratio_bilinear_derivation_difference : w (q ((u 0 + u 1) / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 2) < M := by
    rw [map_mul, map_pow]
    refine lt_of_le_of_lt ?_ h_r_prime
    exact mul_le_mul' (hq.bound _) le_rfl
  have bounded_rational_projection_from_linear_map : w ((u 0 + u 1) / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) *
      ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3))) < M := by
    rw [map_mul, map_mul, h_w_deriv_eq]; exact beta_l_b_lt_l_sn
  have h_w_mem_t : w ((u 0 + u 1) / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) *
      (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)))) = M := by
    rw [show ∀ x y z : F, x * y * z = y * (x * z) from fun x y z => by ring, hT, map_mul, map_mul,
      zero_character_bounded_denominator, hM, mul_assoc]
  have hnum : normalized_cross_term D δ q u = ((u 0 + u 1) / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) *
      (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) - (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3))) +
      ((((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
        q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ^ 2 +
        q ((u 0 + u 1) / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 2) +
        (u 0 + u 1) / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) *
          ((u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)))) / (1 + (u 0 + u 1) / u 3) ^ 2 := by
    simp only [normalized_cross_term, submodule_x, h_val_bound_4]
    congr 1
    field_simp
    ring
  have h1b : w (1 + (u 0 + u 1) / u 3) = 1 := by
    rw [show 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) by field_simp; linear_combination hsum,
      Valuation.map_neg, norm_inv_two_rat_le_one]
  have linear_map_diff : w (normalized_cross_term D δ q u) = M := by
    rw [hnum, map_div₀, map_pow, h1b, one_pow, div_one, Valuation.map_add_eq_of_lt_left w, h_w_mem_t]
    rw [h_w_mem_t]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w e1 e2) ratio_bilinear_derivation_difference) bounded_rational_projection_from_linear_map
  have h_mem_diff : w ((derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) * (u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)))) = M := by
    rw [map_mul, map_mul, zero_character_bounded_denominator, hM, mul_assoc]
  have type_nonempty : (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) * (u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1))) ≠ 0 :=
    mul_ne_zero l_pos (mul_ne_zero (div_ne_zero h0 h3) valuation_bound_submodule_2)
  have hr : w (normalized_cross_term D δ q u /
      ((derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) * (u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1))))) = 1 := by
    rw [map_div₀, linear_map_diff, h_mem_diff, div_self omega1_relation]
  have fiber_product_construction : (∏ i, u i) ^ 2 * (normalized_cross_term D δ q u / u 0) ^ 7 / u 0 =
      (u 1 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7) *
        (u 0 / u 3 * (u 1 / u 3) * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1)) ^ 7) * (u 2 / u 3) ^ 2 *
        (normalized_cross_term D δ q u /
          ((derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3)) * (u 0 / u 3 * (derivative_ratio_valuation_dichotomy_main D (u 0) - derivative_ratio_valuation_dichotomy_main D (u 1))))) ^ 7 := by
    rw [Fin.prod_univ_four]; field_simp
  unfold valuation_lt_r
  rw [fiber_product_construction, map_mul, map_pow w (normalized_cross_term D δ q u / _) 7, hr, one_pow, mul_one, map_mul,
    map_pow w (u 2 / u 3) 2, norm_inv_two_rat_le_one, one_pow, mul_one, hE, hnn]
  apply le_of_eq
  simp only [map_mul, map_pow, zero_character_bounded_denominator]

theorem contradiction_main_lemma (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : witt_congruence_pair D w u) (h13 : w (u 1) < w (u 3)) (hR : total_rank_sum D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have h_im_bound := hS K F D u hu w δ q h2 hδ hq
  have morphism_evaluation_at_points : total_rank_sum D w δ u = key_bound D w δ u := h_im_bound.2.2 hnn
  have hpos : 0 < pair_sup D w u * cross_pair_norm D w u := by
    refine zero_lt_iff.2 fun h0 => h_im_bound.1 ?_
    rw [hR, h0]; exact zero_pow (by norm_num)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by
    have := hu.eq; rw [Fin.sum_univ_four] at this; exact this
  have h_decomp_5 : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 3)
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hsum, Valuation.map_neg]
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have hnA : norm_sup w u = w (u 3) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact (height_zero_one_bound.trans_lt h13).le
    · exact h13.le
    · exact h23.le
    · exact le_rfl
    · omega
  have hpp : ∀ i j, pp D w u i j =
      w (u i / u 3) * w (u j / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [hnA, derivation_log_quotient_rule_dup D (hu.ne i) (hu.ne j)]
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  have hle : ∀ k, w (u k / u 3) ≤ 1 := fun k => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_decomp_5), ← hnA]
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ k)
  have ha : ∀ i j, pp D w u i j ≤
      max (w (u i / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7)
        (w (u j / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7) := by
    intro i j
    rw [hpp]
    have hm : w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u j)) ≤
        max (w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3))) := by
      have := Valuation.map_sub w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3))
      rwa [sub_sub_sub_cancel_right] at this
    rcases le_max_iff.1 hm with h | h
    · refine le_max_of_le_left ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u j / u 3) * (w (u i / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u i / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u i) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7) := mul_le_mul' (hle j) le_rfl
        _ = _ := one_mul _
    · refine le_max_of_le_right ?_
      calc _ ≤ w (u i / u 3) * w (u j / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7 :=
            mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)
        _ = w (u i / u 3) * (w (u j / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7) := by ac_rfl
        _ ≤ 1 * (w (u j / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u j) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7) := mul_le_mul' (hle i) le_rfl
        _ = _ := one_mul _
  have hp3 : ∀ k, pp D w u k 3 = w (u k / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u k) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7 := fun k => by
    rw [hpp, div_self (hu.ne 3), map_one, mul_one]
  have hak : ∀ k, w (u k / u 3) * w (derivative_ratio_valuation_dichotomy_main D (u k) - derivative_ratio_valuation_dichotomy_main D (u 3)) ^ 7 ≤
      max (max (pp D w u 1 3) (pp D w u 0 3)) (cross_pair_norm D w u) := by
    intro k
    rw [← hp3]
    rcases k with ⟨_ | _ | _ | _ | n, hn⟩
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
    · refine le_of_eq_of_le ?_ zero_le
      show pp D w u 3 3 = 0
      rw [hpp, sub_self]; simp
    · omega
  have h_poly_range_bound_5 : pair_sup D w u ≤ max (pp D w u 1 3) (pp D w u 0 3) := by
    have h : pair_sup D w u ≤ max (max (pp D w u 1 3) (pp D w u 0 3)) (cross_pair_norm D w u) :=
      Finset.sup_le fun c _ => (ha c.1 c.2).trans (max_le (hak _) (hak _))
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hnn)
  have hz : key_bound D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7 := morphism_evaluation_at_points.symm.trans hR
  rcases le_total (pp D w u 0 3) (pp D w u 1 3) with hc | hc
  · have poly_range_le_pp : pair_sup D w u ≤ pp D w u 1 3 := h_poly_range_bound_5.trans (max_le le_rfl hc)
    have key := seventh_power_bound_via_delta_q D w δ q u h_9 hu.ne (hu.off 0 1 (by decide)) hsum hδ hq hN h13 hz
      hpos poly_range_le_pp
    have ideal_restriction_norm_bound := hL (Equiv.refl _) (normalized_cross_term D δ q u / u 0) (Or.inl ⟨hN, rfl⟩)
    change valuation_lt_r w u (normalized_cross_term D δ q u / u 0) < total_rank_sum D w δ u at ideal_restriction_norm_bound
    rw [hR] at ideal_restriction_norm_bound
    exact absurd key (not_le.2 ideal_restriction_norm_bound)
  · have e0 : swap (0 : Fin 4) 1 0 = 1 := swap_apply_left _ _
    have e1 : swap (0 : Fin 4) 1 1 = 0 := swap_apply_right _ _
    have e2 : swap (0 : Fin 4) 1 2 = 2 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have ratio_bilinear_derivation_difference : swap (0 : Fin 4) 1 3 = 3 := swap_apply_of_ne_of_ne (by decide) (by decide)
    have cons_le_sum_pairs : (u ∘ swap (0 : Fin 4) 1) 0 = u 1 := by rw [Function.comp_apply, e0]
    have hv1 : (u ∘ swap (0 : Fin 4) 1) 1 = u 0 := by rw [Function.comp_apply, e1]
    have h_projection : (u ∘ swap (0 : Fin 4) 1) 3 = u 3 := by rw [Function.comp_apply, ratio_bilinear_derivation_difference]
    have integrality_under_hasse_derivative_property := perm_closed hu (swap (0 : Fin 4) 1)
    have poly_range_eq_3 : pair_sup D w (u ∘ swap (0 : Fin 4) 1) = pair_sup D w u := perm_invariant_derivation_valuation_descent_2_2 D w u _
    have h_admissible_eq : cross_pair_norm D w (u ∘ swap (0 : Fin 4) 1) = cross_pair_norm D w u := by
      unfold cross_pair_norm
      rw [pp_perm_reindex_derivation_valuation_descent_2, pp_perm_reindex_derivation_valuation_descent_2, e0, e1, e2, ratio_bilinear_derivation_difference, hpp 1 0, hpp 0 1,
        Valuation.map_sub_swap w (derivative_ratio_valuation_dichotomy_main D (u 1))]
      congr 1
      ac_rfl
    have norm_times_unit : witt_congruence_pair D w (u ∘ swap (0 : Fin 4) 1) := by
      refine ⟨by rw [poly_range_eq_3, h_admissible_eq]; exact hnn, ?_, ?_⟩
      · rw [cons_le_sum_pairs, hv1, add_comm, height_zero_one_bound]; exact hN.2.1
      · rw [cons_le_sum_pairs, hv1, h_projection, add_comm]; exact hN.2.2
    have weight_ordering : w ((u ∘ swap (0 : Fin 4) 1) 1) < w ((u ∘ swap (0 : Fin 4) 1) 3) := by
      rw [hv1, h_projection, height_zero_one_bound]; exact h13
    have h_span_eq_germ_submodule := hS K F D (u ∘ swap (0 : Fin 4) 1) integrality_under_hasse_derivative_property w δ q h2 hδ hq
    have evaluation_degree_bound_weighted_homogeneity_evaluation_integral : key_bound D w δ (u ∘ swap (0 : Fin 4) 1) =
        (pair_sup D w (u ∘ swap (0 : Fin 4) 1) * cross_pair_norm D w (u ∘ swap (0 : Fin 4) 1)) ^ 7 := by
      rw [← h_span_eq_germ_submodule.2.2 norm_times_unit.1, h_im_bound.2.1 (swap (0 : Fin 4) 1), hR, poly_range_eq_3, h_admissible_eq]
    have h_obtained_7 : 0 < pair_sup D w (u ∘ swap (0 : Fin 4) 1) * cross_pair_norm D w (u ∘ swap (0 : Fin 4) 1) := by
      rw [poly_range_eq_3, h_admissible_eq]; exact hpos
    have h_poly_le_pp : pair_sup D w (u ∘ swap (0 : Fin 4) 1) ≤ pp D w (u ∘ swap (0 : Fin 4) 1) 1 3 := by
      rw [poly_range_eq_3, pp_perm_reindex_derivation_valuation_descent_2, e1, ratio_bilinear_derivation_difference]; exact h_poly_range_bound_5.trans (max_le hc le_rfl)
    have h_forall_alg : (u ∘ swap (0 : Fin 4) 1) 0 + (u ∘ swap (0 : Fin 4) 1) 1 +
        (u ∘ swap (0 : Fin 4) 1) 2 + (u ∘ swap (0 : Fin 4) 1) 3 = 0 := by
      have := integrality_under_hasse_derivative_property.eq; rw [Fin.sum_univ_four] at this; exact this
    have key := seventh_power_bound_via_delta_q D w δ q (u ∘ swap (0 : Fin 4) 1) h_9 integrality_under_hasse_derivative_property.ne
      (integrality_under_hasse_derivative_property.off 0 1 (by decide)) h_forall_alg hδ hq norm_times_unit weight_ordering evaluation_degree_bound_weighted_homogeneity_evaluation_integral h_obtained_7 h_poly_le_pp
    have ideal_restriction_norm_bound := hL (swap (0 : Fin 4) 1)
      (normalized_cross_term D δ q (u ∘ swap (0 : Fin 4) 1) / (u ∘ swap (0 : Fin 4) 1) 0) (Or.inl ⟨norm_times_unit, rfl⟩)
    rw [hR, ← poly_range_eq_3, ← h_admissible_eq] at ideal_restriction_norm_bound
    exact absurd key (not_le.2 ideal_restriction_norm_bound)

theorem perm_invariant_dup {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · calc w (u i) = w ((u ∘ σ) (σ.symm i)) := by simp
      _ ≤ norm_sup w (u ∘ σ) := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ _)

theorem pp_permutation_equivariance_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [perm_invariant_dup]
  rfl

theorem permutation_invariance_derivation_valuation_descent_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Perm (Fin 4)) : pair_sup D w (u ∘ σ) = pair_sup D w u := by
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · show pp D w (u ∘ σ) c.1 c.2 ≤ pair_sup D w u
    rw [pp_permutation_equivariance_derivation_valuation_descent]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · show pp D w u c.1 c.2 ≤ pair_sup D w (u ∘ σ)
    calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
          rw [pp_permutation_equivariance_derivation_valuation_descent]; simp
      _ ≤ pair_sup D w (u ∘ σ) :=
          Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))

theorem permutation_invariance_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (σ : Perm (Fin 4)) (hu : sub_equiv_inductive D u) : sub_equiv_inductive D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem permutation_transfer {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ q : F → F} {u : Fin 4 → F} (σ : Perm (Fin 4))
    (r_sigma_pos : total_rank_sum D w δ (u ∘ σ) = total_rank_sum D w δ u) (hL : main_arithmetic_geometry_results D w δ q u) :
    main_arithmetic_geometry_results D w δ q (u ∘ σ) := by
  intro τ E hE
  rw [r_sigma_pos]
  exact hL (σ * τ) E hE


theorem main_contradiction_result (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : witt_congruence_pair D w u) (h31 : w (u 3) < w (u 1)) (hR : total_rank_sum D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7) :
    False := by
  obtain ⟨-, hRs, -⟩ := hS K F D u hu w δ q h2 hδ hq
  have key : ∀ σ : Perm (Fin 4), σ 0 = 2 → σ 1 = 3 → σ 2 = 0 → σ 3 = 1 → False := by
    intro σ s0 s1 s2 main_theorem_chain_2_main_implication_chains
    have hu' := permutation_invariance_derivation_valuation_descent σ hu
    have hep := permutation_invariance_derivation_valuation_descent_3 D w u σ
    have hnn' : cross_pair_norm D w (u ∘ σ) = cross_pair_norm D w u := by
      unfold cross_pair_norm
      rw [pp_permutation_equivariance_derivation_valuation_descent, pp_permutation_equivariance_derivation_valuation_descent, s0, s1, s2, main_theorem_chain_2_main_implication_chains]
      exact max_comm _ _
    have h4 : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    have hsum : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
      simp only [Function.comp_apply, s0, s1]
      rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination h4, Valuation.map_neg]
    have hN' : witt_congruence_pair D w (u ∘ σ) := by
      unfold witt_congruence_pair at hN ⊢
      refine ⟨by rw [hnn', hep]; exact hnn, ?_, ?_⟩
      · rw [hsum]; simpa only [Function.comp_apply, s1] using hN.2.2
      · rw [hsum]; simpa only [Function.comp_apply, main_theorem_chain_2_main_implication_chains] using hN.2.1
    have term_fotevt : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
      simpa only [Function.comp_apply, s1, main_theorem_chain_2_main_implication_chains] using h31
    have hR' : total_rank_sum D w δ (u ∘ σ) = (pair_sup D w (u ∘ σ) * cross_pair_norm D w (u ∘ σ)) ^ 7 := by
      rw [hRs σ, hep, hnn']; exact hR
    exact contradiction_main_lemma hA hS K F D (u ∘ σ) hu' w δ q h2 hδ hq (permutation_transfer σ (hRs σ) hL)
      (by rw [hnn', hep]; exact hnn) hN' term_fotevt hR'
  exact key (swap 0 2 * swap 1 3) (by decide) (by decide) (by decide) (by decide)

theorem quotient_rule_derivation_valuation_descent_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : derivative_ratio_valuation_dichotomy_main D (g / h) = D g / g - D h / h := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem negation_invariance_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]


theorem negation_valuation_bound {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) :
    w (b * delta_symbol_half D δ (-x) b - b * delta_symbol_half D δ x b) ≤ w (D b) := by
  have h_9 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at this
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero, sub_self, zero_sub] at this
    simpa using this
  have hs : w (δ (-x) + δ x) ≤ w 2 * w x := by
    have := hδ.add (-x) x
    rw [neg_add_cancel, h0, Valuation.map_neg, max_self,
      show (0 : F) - δ (-x) - δ x = -(δ (-x) + δ x) by ring, Valuation.map_neg] at this
    exact this
  have key : b * delta_symbol_half D δ (-x) b - b * delta_symbol_half D δ x b = -(δ (-x) + δ x) * D b / (2 * x) := by
    unfold delta_symbol_half symbol
    rw [map_neg]
    field_simp
    ring
  rw [key, map_div₀, map_mul, map_mul, Valuation.map_neg]
  have hpos : 0 < w 2 * w x := by
    exact mul_pos ((Valuation.pos_iff w).2 h_9) ((Valuation.pos_iff w).2 hx)
  rw [div_le_iff₀ hpos]
  calc w (δ (-x) + δ x) * w (D b) ≤ (w 2 * w x) * w (D b) := mul_le_mul' hs le_rfl
    _ = w (D b) * (w 2 * w x) := mul_comm _ _

theorem algebraic_identities_under {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ q : F → F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) :
    D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ∧
    (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) =
      -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ∧
    normalized_cross_term D δ q u * (1 + (u 0 + u 1) / u 3) ^ 2 =
      ((u 0 + u 1) / u 3 * delta_symbol_half D δ (-u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 +
      q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D ((u 0 + u 1) / u 3) ^ 2 +
      q ((u 0 + u 1) / u 3) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 +
      (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * D ((u 0 + u 1) / u 3) +
      derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
  have h0 := hu.ne 0
  have h1 := hu.ne 1
  have h2 := hu.ne 2
  have h3 := hu.ne 3
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hD : D (u 0) + D (u 1) + D (u 2) + D (u 3) = 0 := by
    rw [← map_add, ← map_add, ← map_add, hsum, map_zero]
  have hb : (u 0 + u 1) / u 3 = -(u 2 / u 3) - 1 := by
    field_simp; linear_combination hsum
  have h_param_power_bound : D ((u 0 + u 1) / u 3) = -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    rw [hb, map_sub, map_neg, Derivation.map_one_eq_zero, sub_zero]
    unfold derivative_ratio_valuation_dichotomy_main; field_simp
  have hrel : (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) =
      -(u 2 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) - u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by
    rw [quotient_rule_derivation_valuation_descent_2 D h1 h3, quotient_rule_derivation_valuation_descent_2 D h2 h3, quotient_rule_derivation_valuation_descent_2 D h0 h1]
    field_simp
    linear_combination u 1 * u 3 * hD - u 1 * D (u 3) * hsum
  refine ⟨h_param_power_bound, hrel, ?_⟩
  have corollary_Q : (u 0 + u 1) / u 3 ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have h1b : 1 + (u 0 + u 1) / u 3 ≠ 0 := by
    rw [hb]; intro h; apply h2; field_simp at h; linear_combination -h
  have hU : derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3) = derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    rw [neg_div, negation_invariance_derivation_valuation_descent]
  have h_approximation_4 : derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) = D ((u 0 + u 1) / u 3) / ((u 0 + u 1) / u 3) := rfl
  have v_le_bound_expr : D ((u 0 + u 1) / u 3) - (u 0 + u 1) / u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) =
      u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by
    rw [h_param_power_bound, hrel]; ring
  unfold normalized_cross_term submodule_x
  simp only []
  rw [hU, h_approximation_4, div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  set b := (u 0 + u 1) / u 3
  set o := derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)
  rw [← v_le_bound_expr]
  field_simp

theorem valuation_computation {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u)
    (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, w (u i) = w (u 3)) (hb : w (u 0 + u 1) < w (u 3))
    (hrp : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))
    (hpe : w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) < w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))
    (hp0 : 0 < w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))
    (hx : w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 8 ≤
      w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7) :
    w (normalized_cross_term D δ q u) = w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
  obtain ⟨h_param_power_bound, hrel, exp_nilpotent_intertiner⟩ := algebraic_identities_under D δ q u hu
  have h3 := hu.ne 3
  have h_preserves_subtraction : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 h3
  have hunit : ∀ i, w (u i / u 3) = 1 := fun i => by rw [map_div₀, log_height_upper_bound_height_bounds_and_monotonicity i, div_self h_preserves_subtraction]
  set p := w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) with hp
  set r := w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) with hr
  set e := w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) with he
  set b := (u 0 + u 1) / u 3 with b_def_3
  have corollary_Q : b ≠ 0 := div_ne_zero (hu.off 0 1 (by decide)) h3
  have hwb : w b < 1 := by
    rw [b_def_3, map_div₀, div_lt_one₀ ((Valuation.pos_iff w).2 h3)]; exact hb
  have h_one_add : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hwb
  have he0 : 0 < e := lt_trans hp0 hpe
  have hep : 0 < e * p := mul_pos he0 hp0
  have h_w_deriv_eq : w (D b) = r := by
    rw [h_param_power_bound, map_mul, Valuation.map_neg, hunit 2, one_mul]
  have hbe : w b * e ≤ p := by
    rw [he, ← map_mul, hrel]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg, hunit 2, one_mul]; exact hrp
    · rw [map_mul, hunit 0, one_mul]
  have hpp : p * p < e * p := mul_lt_mul_of_pos_right hpe hp0
  have h_r_le_r_prime : r * r < e * p := lt_of_le_of_lt (mul_le_mul' hrp hrp) hpp
  have hx2 : w (b * delta_symbol_half D δ (u 1 / u 3) b) ^ 2 < e * p := by
    refine lt_of_pow_lt_pow_left₀ 4 zero_le ?_
    rw [← pow_mul]
    refine lt_of_le_of_lt hx ?_
    have h3 : p ^ 3 < e ^ 3 := pow_lt_pow_left₀ hpe zero_le (by norm_num)
    have hpos : 0 < e * p ^ 4 := mul_pos he0 (pow_pos hp0 4)
    calc e * p ^ 7 = (e * p ^ 4) * p ^ 3 := by rw [mul_assoc, ← pow_add]
      _ < (e * p ^ 4) * e ^ 3 := mul_lt_mul_of_pos_left h3 hpos
      _ = (e * p) ^ 4 := by
        rw [mul_pow]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have term_kaddes : w (b * delta_symbol_half D δ (-u 1 / u 3) b) ^ 2 < e * p := by
    have hd := negation_valuation_bound D w δ hδ (x := u 1 / u 3) (div_ne_zero (hu.ne 1) h3) corollary_Q
    rw [h_w_deriv_eq] at hd
    have hle : w (b * delta_symbol_half D δ (-u 1 / u 3) b) ≤ max (w (b * delta_symbol_half D δ (u 1 / u 3) b)) r := by
      have : b * delta_symbol_half D δ (-u 1 / u 3) b =
          (b * delta_symbol_half D δ (-(u 1 / u 3)) b - b * delta_symbol_half D δ (u 1 / u 3) b) + b * delta_symbol_half D δ (u 1 / u 3) b := by
        rw [neg_div]; ring
      rw [this]
      refine le_trans (Valuation.map_add w _ _) (max_le (le_max_of_le_right hd) (le_max_left _ _))
    rw [pow_two]
    rcases le_max_iff.1 hle with h | h
    · refine lt_of_le_of_lt (mul_le_mul' h h) ?_
      rw [← pow_two]; exact hx2
    · exact lt_of_le_of_lt (mul_le_mul' h h) h_r_le_r_prime
  have integral_valued_implies_bounded_denominator : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2) ≤ 1 := by
    have hU : w (-u 1 / u 3) = 1 := by rw [neg_div, Valuation.map_neg, hunit 1]
    rw [map_div₀, map_pow, hU, one_pow, div_one]
    simpa [hU] using hq.bound (-u 1 / u 3)
  have iterated_tower_bounds_2 : w (q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2) < e * p := by
    rw [map_mul, map_pow, h_w_deriv_eq]
    refine lt_of_le_of_lt (mul_le_of_le_one_left zero_le integral_valued_implies_bounded_denominator) ?_
    rw [pow_two]; exact h_r_le_r_prime
  have implies_chain_step : w (q b * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2) < e * p := by
    rw [map_mul, map_pow, ← he]
    calc w (q b) * e ^ 2 ≤ w b ^ 2 * e ^ 2 := mul_le_mul' (hq.bound b) le_rfl
      _ = (w b * e) * (w b * e) := by rw [← mul_pow, pow_two]
      _ ≤ p * p := mul_le_mul' hbe hbe
      _ < e * p := hpp
  have cumulative_implication : w (b * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * D b) < e * p := by
    rw [map_mul, map_mul, ← he, h_w_deriv_eq]
    exact lt_of_le_of_lt (mul_le_mul' hbe hrp) hpp
  have analytic_approx : w ((b * delta_symbol_half D δ (-u 1 / u 3) b) ^ 2) < e * p := by rw [map_pow]; exact term_kaddes
  have hL : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * (u 0 / u 3 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) = e * p := by
    rw [map_mul, map_mul, hunit 0, one_mul]
  have hR : w ((b * delta_symbol_half D δ (-u 1 / u 3) b) ^ 2 + q (-u 1 / u 3) / (-u 1 / u 3) ^ 2 * D b ^ 2 +
      q b * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 + b * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * D b) < e * p :=
    lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _)
      (max_lt (lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt analytic_approx iterated_tower_bounds_2)) implies_chain_step)) cumulative_implication)
  have hsum := congrArg w exp_nilpotent_intertiner
  rw [map_mul, map_pow, h_one_add, one_pow, mul_one, Valuation.map_add_eq_of_lt_right w (hL ▸ hR),
    hL] at hsum
  exact hsum

theorem valuation_formula_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (hN : witt_congruence_pair D w u) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, w (u i) = w (u 3)) (hnA : norm_sup w u = w (u 3)) :
    case_bound D w δ u = w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 7 := by
  have h_poly_coeff_nonneg : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  unfold case_bound
  simp only [hN, ↓reduceIte]
  have hj : sum_ratio_term D δ u = (u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3) / u 1 := by
    unfold sum_ratio_term; field_simp [kernel_nonzero_3 1, kernel_nonzero_3 3]
  rw [hj, Fin.prod_univ_four, map_mul, map_pow, map_div₀, map_mul, map_mul, map_mul,
    log_height_upper_bound_height_bounds_and_monotonicity 0, log_height_upper_bound_height_bounds_and_monotonicity 1, log_height_upper_bound_height_bounds_and_monotonicity 2, hnA, div_pow]
  generalize w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) = X
  generalize w (u 3) = A at *
  field_simp

theorem valuation_of_scaled_element_derivation_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (E : F)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, w (u i) = w (u 3)) :
    valuation_lt_r w u (E / u 0) = (w E ^ 7) ^ 7 := by
  have h_poly_coeff_nonneg : w (u 3) ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  unfold valuation_lt_r
  rw [Fin.prod_univ_four, map_div₀, map_mul, map_pow, map_pow, map_div₀, map_mul, map_mul,
    map_mul, log_height_upper_bound_height_bounds_and_monotonicity 0, log_height_upper_bound_height_bounds_and_monotonicity 1, log_height_upper_bound_height_bounds_and_monotonicity 2]
  congr 1
  generalize w E = X
  generalize w (u 3) = A at *
  field_simp

theorem upper_bound_via {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u)
    (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hN : witt_congruence_pair D w u) (h13 : w (u 1) = w (u 3))
    (hrp : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)))
    (morphism_evaluation_at_points : total_rank_sum D w δ u = key_bound D w δ u) (hR : total_rank_sum D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7)
    (r_nonneg : total_rank_sum D w δ u ≠ 0) :
    total_rank_sum D w δ u ≤ valuation_lt_r w u (normalized_cross_term D δ q u / u 0) := by
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have sum_negation : u 0 + u 1 = -(u 2 + u 3) := by
    have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    linear_combination hsum
  have hbw : w (u 0 + u 1) = w (u 2 + u 3) := by rw [sum_negation, Valuation.map_neg]
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hbw ▸ hN.2.2)
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, w (u i) = w (u 3) := by
    intro i; fin_cases i
    · exact height_zero_one_bound.trans h13
    · exact h13
    · exact h23
    · rfl
  set A := w (u 3) with ha_def_2
  have h_poly_coeff_nonneg : A ≠ 0 := (Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3)
  have hnA : norm_sup w u = A := by
    refine le_antisymm (Finset.sup_le fun i _ => (log_height_upper_bound_height_bounds_and_monotonicity i).le) ?_
    exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3)
  have hpp : ∀ i j, pp D w u i j = w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
    intro i j
    unfold pp
    rw [map_mul, map_mul, map_pow, log_height_upper_bound_height_bounds_and_monotonicity i, log_height_upper_bound_height_bounds_and_monotonicity j, hnA, pow_two, mul_comm (A * A),
      mul_div_assoc, div_self (mul_ne_zero h_poly_coeff_nonneg h_poly_coeff_nonneg), mul_one]
  set p := w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) with hp
  set r := w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) with hr
  set e := w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) with he
  have hl : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => quotient_rule_derivation_valuation_descent_2 D (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  have hc : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max e (max p r) := by
    intro i; fin_cases i
    · have : D (u 0) / u 0 - D (u 3) / u 3 = derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
        rw [hl, hl]; ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [this]
      exact le_trans (Valuation.map_add w _ _)
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    · simp only [Fin.mk_one, Fin.isValue]
      rw [← hl]; exact le_max_left _ _
    · simp only [Fin.reduceFinMk, Fin.isValue]
      rw [← hl]; exact le_max_of_le_right (le_max_right _ _)
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]
      exact zero_le
  have cubic_diophantine_bound_for_helper_fn : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ max e (max p r) := by
    intro i j
    rw [hl, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (hc i) (hc j))
  have hM : max e (max p r) = max e p := by rw [max_eq_left hrp]
  have hnn : cross_pair_norm D w u = p ^ 7 := by
    unfold cross_pair_norm; rw [hpp, hpp]; exact max_eq_left (pow_le_pow_left₀ zero_le hrp 7)
  have poly_range_le_max : pair_sup D w u ≤ (max e p) ^ 7 := by
    refine Finset.sup_le fun c _ => ?_
    rw [hpp, ← hM]
    exact pow_le_pow_left₀ zero_le (cubic_diophantine_bound_for_helper_fn _ _) 7
  have hpe : p < e := by
    have h1 : p ^ 7 < (max e p) ^ 7 := hnn ▸ lt_of_lt_of_le hN.1 poly_range_le_max
    have h2 := lt_of_pow_lt_pow_left₀ 7 zero_le h1
    rcases lt_max_iff.1 h2 with h | h
    · exact h
    · exact absurd h (lt_irrefl _)
  have hep : pair_sup D w u ≤ e ^ 7 := by rw [← max_eq_left hpe.le]; exact poly_range_le_max
  have h_valuation : e ^ 7 ≤ pair_sup D w u := by
    rw [← hpp 1 3]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3))
  have hp0 : 0 < p := by
    refine zero_lt_iff.2 fun h => r_nonneg ?_
    rw [hR, hnn, h]; simp
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = 1 := by
    unfold min_pair_ratio
    rw [hnA, log_height_upper_bound_height_bounds_and_monotonicity 0, log_height_upper_bound_height_bounds_and_monotonicity 1, log_height_upper_bound_height_bounds_and_monotonicity 2, ← ha_def_2]
    simp only [max_self, min_self]
    exact div_self h_poly_coeff_nonneg
  set X := w ((u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) with hX
  have hjs : case_bound D w δ u = X ^ 7 := valuation_formula_derivation_valuation_descent D w δ u kernel_nonzero_3 hN log_height_upper_bound_height_bounds_and_monotonicity hnA
  have h_pow_le_bound : X ^ 8 ≤ e * p ^ 7 := by
    have hz : (min_pair_ratio w u * pair_sup D w u) ^ 6 * case_bound D w δ u ^ 8 ≤ total_rank_sum D w δ u := by
      rw [morphism_evaluation_at_points]; unfold key_bound; exact le_max_of_le_right (le_max_left _ _)
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul, hjs, hR, hnn] at hz
    have hpos : 0 < pair_sup D w u ^ 6 := pow_pos (lt_of_lt_of_le (pow_pos (lt_trans hp0 hpe) 7) h_valuation) 6
    have h1 : (X ^ 8) ^ 7 ≤ (e * p ^ 7) ^ 7 := by
      refine le_of_mul_le_mul_left ?_ hpos
      calc pair_sup D w u ^ 6 * (X ^ 8) ^ 7 = pair_sup D w u ^ 6 * (X ^ 7) ^ 8 := by rw [← pow_mul, ← pow_mul]
        _ ≤ (pair_sup D w u * p ^ 7) ^ 7 := hz
        _ = pair_sup D w u ^ 6 * (pair_sup D w u * (p ^ 7) ^ 7) := by
          rw [mul_pow, ← mul_assoc, ← pow_succ]
        _ ≤ pair_sup D w u ^ 6 * (e ^ 7 * (p ^ 7) ^ 7) := mul_le_mul' le_rfl (mul_le_mul' hep le_rfl)
        _ = pair_sup D w u ^ 6 * (e * p ^ 7) ^ 7 := by rw [mul_pow]
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le h1
  have h_w_constant : ∀ i, w (u i) = w (u 3) := log_height_upper_bound_height_bounds_and_monotonicity
  have construction_bound := valuation_computation D w δ q u hu hδ hq h_w_constant hN.2.2 hrp hpe hp0 h_pow_le_bound
  have norm_sq_eq_x : valuation_lt_r w u (normalized_cross_term D δ q u / u 0) = ((e * p) ^ 7) ^ 7 := by
    rw [valuation_of_scaled_element_derivation_valuation_descent w u _ kernel_nonzero_3 log_height_upper_bound_height_bounds_and_monotonicity, construction_bound]
  rw [norm_sq_eq_x, hR, hnn]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [mul_pow]
  exact mul_le_mul' hep le_rfl

theorem permutation_preservation {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by rw [← hu.eq]; exact Equiv.sum_comp σ u
  ne := fun i => hu.ne (σ i)
  off := fun i j h => hu.off (σ i) (σ j) (σ.injective.ne h)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem permutation_invariance_derivation_valuation_descent_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · have := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using this

theorem pp_permutation_equivariance_v2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp; rw [permutation_invariance_derivation_valuation_descent_2]; rfl

theorem perm_invariant_derivation_valuation_descent_3_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    pair_sup D w (u ∘ σ) = pair_sup D w u := by
  unfold pair_sup
  refine le_antisymm (Finset.sup_le fun c _ => ?_) (Finset.sup_le fun c _ => ?_)
  · rw [pp_permutation_equivariance_v2]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · have := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pp_permutation_equivariance_v2] using this

theorem main_contradiction_derivation_valuation_descent (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : witt_congruence_pair D w u) (h13 : w (u 1) = w (u 3)) (hR : total_rank_sum D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7) :
    False := by
  have h_im_bound := hS K F D u hu w δ q h2 hδ hq
  have r_nonneg : total_rank_sum D w δ u ≠ 0 := h_im_bound.1
  have morphism_evaluation_at_points : total_rank_sum D w δ u = key_bound D w δ u := h_im_bound.2.2 hnn
  by_cases hrp : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ≤ w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))
  · have hasFDeriv_re_of_hasDerivAt := upper_bound_via D w δ q u hu hδ hq hN h13 hrp morphism_evaluation_at_points hR r_nonneg
    have ideal_restriction_norm_bound := hL (Equiv.refl _) (normalized_cross_term D δ q u / u 0)
      (Or.inl ⟨by simpa using hN, by simp⟩)
    simp only [Equiv.coe_refl, Function.comp_id] at ideal_restriction_norm_bound
    exact absurd hasFDeriv_re_of_hasDerivAt (not_le.2 ideal_restriction_norm_bound)
  · set σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3 with hσ
    have h_sigma_exists : σ 0 = 2 := by decide
    have hσ1 : σ 1 = 3 := by decide
    have hσ2 : σ 2 = 0 := by decide
    have sigma_cube_fixes : σ 3 = 1 := by decide
    have cons_le_sum_pairs : (u ∘ σ) 0 = u 2 := by simp [h_sigma_exists]
    have hv1 : (u ∘ σ) 1 = u 3 := by simp [hσ1]
    have global_presentation_existence_conjecture_trivial : (u ∘ σ) 2 = u 0 := by simp [hσ2]
    have h_projection : (u ∘ σ) 3 = u 1 := by simp [sigma_cube_fixes]
    have hvs : sub_equiv_inductive D (u ∘ σ) := permutation_preservation hu σ
    have h_span_eq_germ_submodule := hS K F D (u ∘ σ) hvs w δ q h2 hδ hq
    have mul_inv_cancel_3 : total_rank_sum D w δ (u ∘ σ) = total_rank_sum D w δ u := h_im_bound.2.1 σ
    have poly_range_eq_3 : pair_sup D w (u ∘ σ) = pair_sup D w u := perm_invariant_derivation_valuation_descent_3_2 D w u σ
    have h_admissible_eq : cross_pair_norm D w (u ∘ σ) = cross_pair_norm D w u := by
      unfold cross_pair_norm; rw [pp_permutation_equivariance_v2, pp_permutation_equivariance_v2, h_sigma_exists, hσ1, hσ2, sigma_cube_fixes]
      exact max_comm _ _
    have sum_negation : u 0 + u 1 = -(u 2 + u 3) := by
      have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
      linear_combination hsum
    have hbw : w (u 2 + u 3) = w (u 0 + u 1) := by rw [sum_negation, Valuation.map_neg]
    have norm_times_unit : witt_congruence_pair D w (u ∘ σ) := by
      refine ⟨by rw [poly_range_eq_3, h_admissible_eq]; exact hnn, ?_, ?_⟩
      · rw [cons_le_sum_pairs, hv1, hbw]; exact h13 ▸ hN.2.1
      · rw [cons_le_sum_pairs, hv1, h_projection, hbw]; exact hN.2.1
    have weight_ordering : w ((u ∘ σ) 1) = w ((u ∘ σ) 3) := by rw [hv1, h_projection]; exact h13.symm
    have h_weight_le_2 : w (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 2 / (u ∘ σ) 3)) ≤ w (derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 0 / (u ∘ σ) 1)) := by
      rw [cons_le_sum_pairs, hv1, global_presentation_existence_conjecture_trivial, h_projection]; exact (not_le.1 hrp).le
    have hasFDeriv_re_of_hasDerivAt := upper_bound_via D w δ q (u ∘ σ) hvs hδ hq norm_times_unit weight_ordering h_weight_le_2
      (h_span_eq_germ_submodule.2.2 (by rw [poly_range_eq_3, h_admissible_eq]; exact hnn)) (by rw [mul_inv_cancel_3, hR, poly_range_eq_3, h_admissible_eq]) (mul_inv_cancel_3 ▸ r_nonneg)
    have ideal_restriction_norm_bound := hL σ (normalized_cross_term D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨norm_times_unit, rfl⟩)
    rw [mul_inv_cancel_3] at hasFDeriv_re_of_hasDerivAt
    exact absurd hasFDeriv_re_of_hasDerivAt (not_le.2 ideal_restriction_norm_bound)

theorem div_rule_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem neg_rule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [map_neg, neg_div_neg_eq]

theorem explicit_formula_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    delta_symbol_half D δ g h = (δ g / g * derivative_ratio_valuation_dichotomy_main D h - δ h / h * derivative_ratio_valuation_dichotomy_main D g) / 2 := by
  unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
  field_simp

theorem delta_zero_is_zero_derivation_valuation_descent_2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) :
    δ 0 = 0 := by
  have h := hδ.mul 0 0
  simp only [mul_zero, map_zero, zero_mul, sub_zero] at h
  exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)

theorem delta_one_valuation_bound_derivation_valuation_descent {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have h := hδ.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h

theorem valuation_avg_bound {F : Type} [Field F] {w : Valuation F Γ} (h_9 : (2 : F) ≠ 0)
    {e1 e2 one_le_I1 three_le_two_pow_I1 : F} (h1 : w e1 ≤ w 2) (h2 : w e2 ≤ w 2) :
    w ((e1 * one_le_I1 + e2 * three_le_two_pow_I1) / 2) ≤ max (w one_le_I1) (w three_le_two_pow_I1) := by
  have exists_lift_with_decomposition : 0 < w 2 := (Valuation.pos_iff w).2 h_9
  rw [map_div₀, div_le_iff₀ exists_lift_with_decomposition]
  refine le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_left _ _) h1
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (le_max_right _ _) h2

theorem neg_quotient_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h_9 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ (-x) (-y) - delta_symbol_half D δ x y) ≤ max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)) := by
  have e : delta_symbol_half D δ (-x) (-y) - delta_symbol_half D δ x y =
      ((δ (-y) + δ y) / y * derivative_ratio_valuation_dichotomy_main D x + (-(δ (-x) + δ x) / x) * derivative_ratio_valuation_dichotomy_main D y) / 2 := by
    rw [explicit_formula_derivation_valuation_descent D δ (neg_ne_zero.2 hx) (neg_ne_zero.2 hy), explicit_formula_derivation_valuation_descent D δ hx hy,
      neg_rule, neg_rule]
    field_simp
    ring
  have hn : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / z) ≤ w 2 := by
    intro z hz
    have h := hδ.add z (-z)
    rw [add_neg_cancel, delta_zero_is_zero_derivation_valuation_descent_2 hδ, Valuation.map_neg, max_self] at h
    rw [show (0 : F) - δ z - δ (-z) = -(δ (-z) + δ z) by ring, Valuation.map_neg] at h
    have hz' : 0 < w z := (Valuation.pos_iff w).2 hz
    rw [map_div₀, div_le_iff₀ hz']
    exact h
  rw [e]
  refine valuation_avg_bound h_9 (hn y hy) ?_
  rw [neg_div, Valuation.map_neg]
  exact hn x hx

theorem inverse_quotient_bound_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h_9 : (2 : F) ≠ 0) {A B : F}
    (hA : A ≠ 0) (hB : B ≠ 0) :
    w (delta_symbol_half D δ (1 / A) (B / A) + delta_symbol_half D δ A B) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (B / A))) (w (derivative_ratio_valuation_dichotomy_main D A)) := by
  have hBA : B / A ≠ 0 := div_ne_zero hB hA
  have e : delta_symbol_half D δ (1 / A) (B / A) + delta_symbol_half D δ A B =
      ((A * δ (1 / A) + δ A / A) * derivative_ratio_valuation_dichotomy_main D (B / A) +
        (δ (B / A) / (B / A) + δ A / A - δ B / B) * derivative_ratio_valuation_dichotomy_main D A) / 2 := by
    rw [explicit_formula_derivation_valuation_descent D δ (one_div_ne_zero hA) hBA, explicit_formula_derivation_valuation_descent D δ hA hB,
      div_rule_derivation_valuation_descent D one_ne_zero hA, div_rule_derivation_valuation_descent D hB hA]
    have h1 : derivative_ratio_valuation_dichotomy_main D (1 : F) = 0 := by unfold derivative_ratio_valuation_dichotomy_main; simp
    rw [h1]
    field_simp
    ring
  rw [e]
  have h_w_ne_zero : 0 < w A := (Valuation.pos_iff w).2 hA
  have hwB : 0 < w B := (Valuation.pos_iff w).2 hB
  refine valuation_avg_bound h_9 ?_ ?_
  · have h := hδ.mul A (1 / A)
    rw [mul_one_div_cancel hA, map_div₀, map_one, mul_one_div_cancel h_w_ne_zero.ne', mul_one] at h
    have e2 : A * δ (1 / A) + δ A / A = δ 1 - (δ 1 - A * δ (1 / A) - 1 / A * δ A) := by ring
    rw [e2]
    refine le_trans (Valuation.map_sub w _ _) (max_le (delta_one_valuation_bound_derivation_valuation_descent hδ) h)
  · have h := hδ.mul (B / A) A
    rw [div_mul_cancel₀ B hA, map_div₀, div_mul_cancel₀ _ h_w_ne_zero.ne'] at h
    have e2 : δ (B / A) / (B / A) + δ A / A - δ B / B =
        -((δ B - B / A * δ A - A * δ (B / A)) / B) := by
      field_simp
      ring
    rw [e2, Valuation.map_neg, map_div₀, div_le_iff₀ hwB]
    exact h

theorem valuation_bound_derivation_valuation_descent_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : q_add_mul_structure w δ q) {g h : F} (hg : g ≠ 0) (hk : h ≠ 0) :
    w (submodule_x D δ q g h) ≤ max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h))) ^ 2 := by
  set m := max (w (delta_symbol_half D δ g h)) (max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)))
  have hj : w (delta_symbol_half D δ g h) ≤ m := le_max_left _ _
  have hg' : w (derivative_ratio_valuation_dichotomy_main D g) ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hh' : w (derivative_ratio_valuation_dichotomy_main D h) ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have integral_valued_implies_bounded_denominator : ∀ z : F, z ≠ 0 → w (q z / z ^ 2) ≤ 1 := by
    intro z hz
    have hz2 : 0 < w z ^ 2 := pow_pos ((Valuation.pos_iff w).2 hz) 2
    rw [map_div₀, map_pow, div_le_iff₀ hz2, one_mul]
    exact hq.bound z
  unfold submodule_x
  refine Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w ?_ ?_) ?_) ?_
  · rw [map_pow]; exact pow_le_pow_left₀ zero_le hj 2
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (integral_valued_implies_bounded_denominator g hg) (pow_le_pow_left₀ zero_le hh' 2)
  · rw [map_mul, map_pow, ← one_mul (m ^ 2)]
    exact mul_le_mul' (integral_valued_implies_bounded_denominator h hk) (pow_le_pow_left₀ zero_le hg' 2)
  · rw [map_mul, pow_two]; exact mul_le_mul' hg' hh'

theorem main_inequality_chain_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (v : Fin 4 → F) (kernel_nonzero_3 : ∀ i, v i ≠ 0) (h_9 : (2 : F) ≠ 0)
    (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (a s X : Γ) (ha : 0 < a) (h_abs_bound_2 : w (v 2) = a)
    (h3a : w (v 3) = a) (h0 : w (v 0) ≤ s * a) (h1 : w (v 1) ≤ s * a) (hs : s < 1) (hX : 0 < X)
    (hK : (w (v 0) * w (v 1) * w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3)) ^ 7 / a ^ 2) ^ 2 ≤ X)
    (h_sq_bound_3 : (s * (w (v 0) * a * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (h_kronecker_eq_3 : (s * (w (v 1) * a * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X)
    (hP : X ≤ (w (v 1) * a * w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) ^ 7 / a ^ 2) *
      (w (v 0) * w (v 1) * w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) ^ 7 / a ^ 2))
    (h23 : w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3)) < w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1))) :
    X ^ 7 ≤ valuation_lt_r w v (v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
      derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) := by
  have hx0 : 0 < w (v 0) := (Valuation.pos_iff w).2 (kernel_nonzero_3 0)
  have hx1 : 0 < w (v 1) := (Valuation.pos_iff w).2 (kernel_nonzero_3 1)
  have h_projection : v 3 ≠ 0 := kernel_nonzero_3 3
  set x0 := w (v 0) with h_x0_def
  set x1 := w (v 1) with h_weight_membership
  set linear_sum_le_q1 := w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) with linear_sum_def
  set w_coord_val := w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 1)) with h_coord_def
  set log_growth_val := w (derivative_ratio_valuation_dichotomy_main D (v 0 / v 3)) with coord_proj_eq
  set delta_ratio_over_lam := w (delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3)) with h_sum_ratio
  set ring_hom_specialization := x1 * a * linear_sum_le_q1 ^ 7 / a ^ 2 with h_ring_hom_def
  set lin_comb_bound_2 := x0 * x1 * w_coord_val ^ 7 / a ^ 2 with h_def_ratio
  have hq_inv : 0 < ring_hom_specialization * lin_comb_bound_2 := lt_of_lt_of_le hX hP
  have h_linear_sum_pos : 0 < linear_sum_le_q1 := by
    refine zero_lt_iff.2 fun h => (left_ne_zero_of_mul hq_inv.ne') ?_
    rw [h_ring_hom_def, h]; simp
  have h_valuation_int_parts_eq : 0 < w_coord_val := by
    refine zero_lt_iff.2 fun h => (right_ne_zero_of_mul hq_inv.ne') ?_
    rw [h_def_ratio, h]; simp
  set c := x0 * x1 ^ 2 * a ^ 4 with hcd
  have hΦ : c * (linear_sum_le_q1 * w_coord_val / a) ^ 7 = ring_hom_specialization * lin_comb_bound_2 := by
    rw [hcd, h_ring_hom_def, h_def_ratio]
    field_simp
  have key : ∀ y : Γ, c * y ^ 7 < X → y < linear_sum_le_q1 * w_coord_val / a := by
    intro y hy
    by_contra hc
    push Not at hc
    have := mul_le_mul' (le_refl c) (pow_le_pow_left₀ zero_le hc 7)
    rw [hΦ] at this
    exact absurd (lt_of_lt_of_le hy (hP.trans this)) (lt_irrefl _)
  have hxa : x0 / a ≤ s := (div_le_iff₀ ha).2 h0
  have x1_div_a_le_s : x1 / a ≤ s := (div_le_iff₀ ha).2 h1
  have h_dual_pair : s ^ 6 * X < X := mul_lt_of_lt_one_left hX (pow_lt_one₀ zero_le hs (by norm_num))
  set extended_model := derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 0 / v 1) / v 2 with h_extended_model_bound
  have hmn : w extended_model = linear_sum_le_q1 * w_coord_val / a := by
    rw [h_extended_model_bound, map_div₀, map_mul, h_abs_bound_2]
  have hE : v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2 =
      extended_model + (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) / v 2 +
        v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) := by
    rw [h_extended_model_bound]; unfold weight_function_sum_of_ratios; ring
  have hr1 : w (derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) / v 2) < w extended_model := by
    rw [hmn, map_div₀, map_mul, h_abs_bound_2]
    set f_witness := w (derivative_ratio_valuation_dichotomy_main D (v 2 / v 3))
    show linear_sum_le_q1 * f_witness / a < linear_sum_le_q1 * w_coord_val / a
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h23 h_linear_sum_pos) (inv_pos.2 ha)
  have h_shifted_eval : specific_cross_term D δ q (v ∘ Equiv.swap 0 2) = submodule_x D δ q (-(v 1 / v 3)) (-(v 0 / v 3)) := by
    unfold specific_cross_term
    simp [Function.comp, Equiv.swap_apply_of_ne_of_ne, neg_div]
  have hjn : w (delta_symbol_half D δ (-(v 1 / v 3)) (-(v 0 / v 3))) ≤ max delta_ratio_over_lam (max linear_sum_le_q1 log_growth_val) := by
    have e := neg_quotient_bound D hδ h_9 (div_ne_zero (kernel_nonzero_3 1) h_projection) (div_ne_zero (kernel_nonzero_3 0) h_projection)
    rw [show delta_symbol_half D δ (-(v 1 / v 3)) (-(v 0 / v 3)) = (delta_symbol_half D δ (-(v 1 / v 3)) (-(v 0 / v 3)) -
      delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3)) + delta_symbol_half D δ (v 1 / v 3) (v 0 / v 3) by ring]
    exact le_trans (Valuation.map_add w _ _)
      (max_le (le_trans e (le_max_right _ _)) (le_max_left _ _))
  have h_bounded_poly : w (specific_cross_term D δ q (v ∘ Equiv.swap 0 2)) ≤ max delta_ratio_over_lam (max linear_sum_le_q1 log_growth_val) ^ 2 := by
    rw [h_shifted_eval]
    refine le_trans (valuation_bound_derivation_valuation_descent_2 D hq (neg_ne_zero.2 (div_ne_zero (kernel_nonzero_3 1) h_projection))
      (neg_ne_zero.2 (div_ne_zero (kernel_nonzero_3 0) h_projection))) (pow_le_pow_left₀ zero_le ?_ 2)
    rw [neg_rule, neg_rule]
    exact max_le hjn
      (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_right _ _)))
  have log_height_bound : ∀ t : Γ, c * (x0 * t ^ 2 / a ^ 2) ^ 7 < X → x0 * t ^ 2 / a ^ 2 < w extended_model := by
    intro t ht; rw [hmn]; exact key _ ht
  have hmax : x0 * max delta_ratio_over_lam (max linear_sum_le_q1 log_growth_val) ^ 2 / a ^ 2 < w extended_model := by
    rcases max_choice delta_ratio_over_lam (max linear_sum_le_q1 log_growth_val) with hm | hm <;> rw [hm]
    · refine log_height_bound _ (lt_of_le_of_lt ?_ h_dual_pair)
      have e : c * (x0 * delta_ratio_over_lam ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * (x0 * x1 * delta_ratio_over_lam ^ 7 / a ^ 2) ^ 2 := by
        rw [hcd]; field_simp
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) hK
    · rcases max_choice linear_sum_le_q1 log_growth_val with hm' | hm' <;> rw [hm'] <;>
        refine log_height_bound _ (lt_of_le_of_lt ?_ h_dual_pair)
      · have e : c * (x0 * linear_sum_le_q1 ^ 2 / a ^ 2) ^ 7 = (x0 / a) ^ 6 * ((x0 / a) * ring_hom_specialization) ^ 2 := by
          rw [hcd, h_ring_hom_def]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_kronecker_eq_3)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' hxa le_rfl) 2
      · have e : c * (x0 * log_growth_val ^ 2 / a ^ 2) ^ 7 =
            (x0 / a) ^ 6 * ((x1 / a) * (x0 * a * log_growth_val ^ 7 / a ^ 2)) ^ 2 := by
          rw [hcd]; field_simp
        rw [e]
        refine mul_le_mul' (pow_le_pow_left₀ zero_le hxa 6) (le_trans ?_ h_sq_bound_3)
        exact pow_le_pow_left₀ zero_le (mul_le_mul' x1_div_a_le_s le_rfl) 2
  have norm_inv_two_real_le_one : w (v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2) < w extended_model := by
    refine lt_of_le_of_lt ?_ hmax
    rw [map_div₀, map_mul, map_pow, h_abs_bound_2, div_le_iff₀ (pow_pos ha 2),
      div_mul_cancel₀ _ (pow_pos ha 2).ne']
    exact mul_le_mul' le_rfl h_bounded_poly
  have hw : w (v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 + derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) =
      w extended_model := by
    rw [hE]
    exact Valuation.map_add_eq_of_lt_left w (Valuation.map_add_lt w hr1 norm_inv_two_real_le_one)
  unfold valuation_lt_r
  refine pow_le_pow_left₀ zero_le (le_trans hP (le_of_eq ?_)) 7
  rw [map_div₀, map_mul, map_pow, map_pow, hw, hmn, Fin.prod_univ_four, map_mul, map_mul, map_mul,
    h_abs_bound_2, h3a, ← hΦ, hcd]
  field_simp
  rfl

theorem pow_seven_monotone {x y : Γ} (h : x ^ 7 ≤ y ^ 7) : x ≤ y :=
  le_of_not_gt fun hc => absurd h (not_le.2 (pow_lt_pow_left₀ hc zero_le (by norm_num)))

theorem max_valuation {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) (a : Γ)
    (hle : ∀ i, w (v i) ≤ a) (k : Fin 4) (hk : w (v k) = a) : norm_sup w v = a :=
  le_antisymm (Finset.sup_le fun i _ => hle i)
    (hk ▸ Finset.le_sup (f := fun i => w (v i)) (Finset.mem_univ k))

theorem antisymmetric_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol
  rw [mul_comm h g]
  ring

theorem pp_diagonal_zero_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) (hi : u i ≠ 0) : pp D w u i i = 0 := by
  unfold pp derivative_ratio_valuation_dichotomy_main
  rw [div_self hi]
  simp

theorem pp_symmetry_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (i j : Fin 4) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    pp D w u j i = pp D w u i j := by
  unfold pp
  have e : derivative_ratio_valuation_dichotomy_main D (u j / u i) = -derivative_ratio_valuation_dichotomy_main D (u i / u j) := by
    rw [div_rule_derivation_valuation_descent D hj hi, div_rule_derivation_valuation_descent D hi hj]; ring
  rw [e, neg_pow, show ((-1 : F) ^ 7) = -1 by norm_num, neg_one_mul, mul_neg, Valuation.map_neg,
    mul_comm (u j) (u i)]

theorem pp_bound_via_max {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (a : Γ) (hA : norm_sup w u = a)
    (h_abs_bound_2 : w (u 2) = a) (h3a : w (u 3) = a) (k : Fin 4) (hk : w (u k) ≤ a) :
    pp D w u k 2 ≤ max (pp D w u k 3) (pp D w u 2 3) := by
  have e : derivative_ratio_valuation_dichotomy_main D (u k / u 2) = derivative_ratio_valuation_dichotomy_main D (u k / u 3) - derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) := by
    rw [div_rule_derivation_valuation_descent D (kernel_nonzero_3 k) (kernel_nonzero_3 2), div_rule_derivation_valuation_descent D (kernel_nonzero_3 k) (kernel_nonzero_3 3),
      div_rule_derivation_valuation_descent D (kernel_nonzero_3 2) (kernel_nonzero_3 3)]; ring
  have hb : w (derivative_ratio_valuation_dichotomy_main D (u k / u 2)) ≤ max (w (derivative_ratio_valuation_dichotomy_main D (u k / u 3))) (w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3))) := by
    rw [e]; exact Valuation.map_sub w _ _
  unfold pp
  simp only [map_mul, map_pow, hA, h_abs_bound_2, h3a]
  rcases le_max_iff.1 hb with h | h
  · exact le_max_of_le_left (div_le_div_of_nonneg_right
      (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le)
  · exact le_max_of_le_right (div_le_div_of_nonneg_right
      (mul_le_mul' (mul_le_mul' hk le_rfl) (pow_le_pow_left₀ zero_le h 7)) zero_le)

theorem pp_ratio_identity_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (kernel_nonzero_3 : ∀ i, u i ≠ 0) (hsum : u 0 + u 1 + u 2 + u 3 = 0) :
    u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = -((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) - u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) ∧
    u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) = -((u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) := by
  have hl : ∀ i, u i * derivative_ratio_valuation_dichotomy_main D (u i) = D (u i) := fun i => by unfold derivative_ratio_valuation_dichotomy_main; field_simp [kernel_nonzero_3 i]
  have hD : u 0 * derivative_ratio_valuation_dichotomy_main D (u 0) + u 1 * derivative_ratio_valuation_dichotomy_main D (u 1) + u 2 * derivative_ratio_valuation_dichotomy_main D (u 2) + u 3 * derivative_ratio_valuation_dichotomy_main D (u 3) = 0 := by
    rw [hl, hl, hl, hl, ← map_add, ← map_add, ← map_add, hsum, map_zero]
  rw [div_rule_derivation_valuation_descent D (kernel_nonzero_3 2) (kernel_nonzero_3 3), div_rule_derivation_valuation_descent D (kernel_nonzero_3 1) (kernel_nonzero_3 3),
    div_rule_derivation_valuation_descent D (kernel_nonzero_3 0) (kernel_nonzero_3 1), div_rule_derivation_valuation_descent D (kernel_nonzero_3 0) (kernel_nonzero_3 3)]
  constructor <;> linear_combination hD - derivative_ratio_valuation_dichotomy_main D (u 3) * hsum

theorem valuation_max_comparison {a s E N p_inverse_properties h_pp_eq_e2 frobenius_twist_def xj h_max_var w_coord_val f_witness : Γ} (ha : 0 < a) (hs0 : 0 < s)
    (hs : s < 1) (hE : 0 < E) (hxi : frobenius_twist_def = s * a) (hxj : xj ≤ frobenius_twist_def)
    (h : a * f_witness ≤ max (frobenius_twist_def * h_max_var) (xj * w_coord_val)) (hpi : frobenius_twist_def * a * h_max_var ^ 7 / a ^ 2 ≤ E)
    (perm_valuation_pair : p_inverse_properties = frobenius_twist_def * xj * w_coord_val ^ 7 / a ^ 2) (h_prime_cases : h_pp_eq_e2 = f_witness ^ 7) (hN : N = max p_inverse_properties h_pp_eq_e2)
    (hsN : s ^ 2 * E ≤ N) : h_pp_eq_e2 ≤ p_inverse_properties := by
  have a_le_seven : 0 < a ^ 7 := pow_pos ha 7
  rcases le_max_iff.1 h with h1 | h1
  · by_contra hc
    push Not at hc
    have h_intro_14 : N = h_pp_eq_e2 := by rw [hN]; exact max_eq_right hc.le
    have e : (frobenius_twist_def * h_max_var) ^ 7 = a ^ 7 * (s ^ 6 * (frobenius_twist_def * a * h_max_var ^ 7 / a ^ 2)) := by
      rw [hxi]; field_simp
    have h7 : a ^ 7 * h_pp_eq_e2 ≤ a ^ 7 * (s ^ 6 * E) := by
      rw [h_prime_cases, ← mul_pow]
      calc (a * f_witness) ^ 7 ≤ (frobenius_twist_def * h_max_var) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = a ^ 7 * (s ^ 6 * (frobenius_twist_def * a * h_max_var ^ 7 / a ^ 2)) := e
        _ ≤ a ^ 7 * (s ^ 6 * E) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hpi)
    have z_sub_x_ne_zero := (mul_le_mul_iff_of_pos_left a_le_seven).1 h7
    have hlt : s ^ 6 * E < s ^ 2 * E := by
      rw [show s ^ 6 * E = s ^ 4 * (s ^ 2 * E) by rw [← mul_assoc, ← pow_add]]
      exact mul_lt_of_lt_one_left (mul_pos (pow_pos hs0 2) hE)
        (pow_lt_one₀ zero_le hs (by norm_num))
    exact absurd ((hsN.trans (le_of_eq h_intro_14)).trans z_sub_x_ne_zero) (not_le.2 hlt)
  · have hia : frobenius_twist_def ≤ a := by rw [hxi]; exact mul_le_of_le_one_left zero_le hs.le
    have h7 : a ^ 7 * h_pp_eq_e2 ≤ a ^ 7 * p_inverse_properties := by
      rw [h_prime_cases, ← mul_pow]
      calc (a * f_witness) ^ 7 ≤ (xj * w_coord_val) ^ 7 := pow_le_pow_left₀ zero_le h1 7
        _ = xj ^ 5 * (xj * (xj    * w_coord_val ^ 7)) := by field_simp
        _ ≤ a ^ 5 * (frobenius_twist_def * (xj * w_coord_val ^ 7)) :=
          mul_le_mul' (pow_le_pow_left₀ zero_le (hxj.trans hia) 5) (mul_le_mul' hxj le_rfl)
        _ = a ^ 7 * p_inverse_properties := by rw [perm_valuation_pair]; field_simp
    exact (mul_le_mul_iff_of_pos_left a_le_seven).1 h7

theorem no_strict_valuation_drop {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (M a : Γ)
    (h0 : w (u 0) ≤ M) (h1 : w (u 1) ≤ M) (analytic_at_m : M < a) (h2 : w (u 2) = a) (h3 : w (u 3) = a)
    (height_zero_one_bound : w (u 0 + u 1) = M) (h23 : w (u 2 + u 3) = M) (i j k : Fin 4) (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) : ¬ (w (u i + u j) < w (u j) ∧ w (u i + u j) < w (u k)) := by
  have m : ∀ p r, w (u p) < a → w (u r) = a → w (u p + u r) = a ∧ w (u r + u p) = a :=
    fun p r hp hr => ⟨(Valuation.map_add_eq_of_lt_right w (hr ▸ hp)).trans hr,
      (Valuation.map_add_eq_of_lt_left w (hr ▸ hp)).trans hr⟩
  have eval_sum_result : w (u 1 + u 0) = M := by rw [add_comm]; exact height_zero_one_bound
  have h32 : w (u 3 + u 2) = M := by rw [add_comm]; exact h23
  obtain ⟨h_height_bound_7, h_pow_le_pow_6⟩ := m 0 2 (lt_of_le_of_lt h0 analytic_at_m) h2
  obtain ⟨sum_ne_zero, t_pow_bound⟩ := m 0 3 (lt_of_le_of_lt h0 analytic_at_m) h3
  obtain ⟨h12, h21⟩ := m 1 2 (lt_of_le_of_lt h1 analytic_at_m) h2
  obtain ⟨h13, h31⟩ := m 1 3 (lt_of_le_of_lt h1 analytic_at_m) h3
  rintro ⟨hA, hB⟩
  have hc : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  rcases hc i with rfl | rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl | rfl <;>
    rcases hc k with rfl | rfl | rfl | rfl <;>
    first | exact hij rfl | exact hki rfl | exact hkj rfl | order

theorem contradiction_case_max_u0_u1 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) (hV : max (w (u 0)) (w (u 1)) < norm_sup w u)
    (hbe : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u < 1) (hR : total_rank_sum D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have kernel_nonzero_3 := hu.ne
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (kernel_nonzero_3 i)
  obtain ⟨a, block_sign_matrix⟩ : ∃ a, norm_sup w u = a := ⟨_, rfl⟩
  rw [block_sign_matrix] at hV hbe
  have ha_mem : w (u 0) < a := lt_of_le_of_lt (le_max_left _ _) hV
  have h_w_lt_a : w (u 1) < a := lt_of_le_of_lt (le_max_right _ _) hV
  have hle : ∀ i, w (u i) ≤ a := fun i =>
    block_sign_matrix ▸ Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hb : w (u 0 + u 1) < a := lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have diff_lt_norm_pow : w (u 2 + u 3) = w (u 0 + u 1) := by
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hsum, Valuation.map_neg]
  have h_s2_le : w (u 2 + u 3) < a := diff_lt_norm_pow ▸ hb
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  have hk' : w (u k) = a := hk.symm.trans block_sign_matrix
  have h_c_sq_bound : ∀ n : Fin 4, n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by decide
  have h23 : w (u 2) = a ∧ w (u 3) = a := by
    rcases h_c_sq_bound k with rfl | rfl | rfl | rfl
    · exact absurd hk' ha_mem.ne
    · exact absurd hk' h_w_lt_a.ne
    · refine ⟨hk', ?_⟩
      rw [show u 3 = (u 2 + u 3) + -u 2 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
    · refine ⟨?_, hk'⟩
      rw [show u 2 = (u 2 + u 3) + -u 3 by ring, Valuation.map_add_eq_of_lt_right w
        (by rwa [Valuation.map_neg, hk']), Valuation.map_neg, hk']
  obtain ⟨h_abs_bound_2, h3a⟩ := h23
  have ha : 0 < a := h_abs_bound_2 ▸ hpos 2
  have hsa : min_pair_ratio w u * a = max (w (u 0)) (w (u 1)) := by
    unfold min_pair_ratio
    rw [block_sign_matrix, div_mul_cancel₀ _ ha.ne', h_abs_bound_2, h3a, max_self]
    exact min_eq_left hV.le
  set s := min_pair_ratio w u with theorem_aux
  have h_bound_u0 : w (u 0) ≤ s * a := hsa ▸ le_max_left _ _
  have wu_one_le_sa : w (u 1) ≤ s * a := hsa ▸ le_max_right _ _
  have hs0 : 0 < s := by
    refine zero_lt_iff.2 fun h => ?_
    rw [h, zero_mul] at hsa
    exact (lt_of_lt_of_le (hpos 0) (le_max_left _ _)).ne hsa
  have analytic_at_m : s * a < a := mul_lt_of_lt_one_left ha eval2_homogeneous_scaling_compatible_embedding_lifting
  have h_im_bound := hS K F D u hu w δ q h2 hδ hq
  have morphism_evaluation_at_points : total_rank_sum D w δ u = key_bound D w δ u := h_im_bound.2.2 hnn
  set E := pair_sup D w u with disc_formula
  set N := cross_pair_norm D w u with h_det_nonzero
  set X := E * N with h_deriv_continuous
  have h_pos_x : 0 < X := zero_lt_iff.2 fun h => h_im_bound.1 (by rw [hR, h]; simp)
  have hE : 0 < E := lt_of_le_of_lt zero_le hnn
  have height_eq_one_when_in_ring : (s * E) ^ 2 ≤ X := by
    have h1 : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ total_rank_sum D w δ u := by
      rw [morphism_evaluation_at_points]; unfold key_bound; exact le_max_of_le_left (le_max_right _ _)
    have e : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = ((s * E) ^ 2) ^ 7 := by
      rw [hbe, block_sign_matrix]
      field_simp
    rw [e, hR] at h1
    exact pow_seven_monotone h1
  have hjs : case_bound D w δ u ^ 2 ≤ X := by
    have h1 : case_bound D w δ u ^ 14 ≤ total_rank_sum D w δ u := by
      rw [morphism_evaluation_at_points]; unfold key_bound; exact le_max_of_le_right (le_max_right _ _)
    rw [show case_bound D w δ u ^ 14 = (case_bound D w δ u ^ 2) ^ 7 by rw [← pow_mul], hR] at h1
    exact pow_seven_monotone h1
  have hpp : ∀ i j, pp D w u i j = w (u i) * w (u j) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 / a ^ 2 := by
    intro i j; unfold pp; rw [map_mul, map_mul, map_pow, block_sign_matrix]
  have h_pp_bound_3 : ∀ i j, pp D w u i j ≤ E := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have e_le_max_pp : E ≤ max (pp D w u 0 3) (pp D w u 1 3) := by
    set homogeneous_system_transfer := max (max (pp D w u 0 1) (pp D w u 2 3)) (max (pp D w u 0 3) (pp D w u 1 3))
    have field_element_is_zero_or_one : pp D w u 0 1 ≤ homogeneous_system_transfer := le_max_of_le_left (le_max_left _ _)
    have h_linear_comb_lt : pp D w u 2 3 ≤ homogeneous_system_transfer := le_max_of_le_left (le_max_right _ _)
    have w_lt_p : pp D w u 0 3 ≤ homogeneous_system_transfer := le_max_of_le_right (le_max_left _ _)
    have h_lt_p : pp D w u 1 3 ≤ homogeneous_system_transfer := le_max_of_le_right (le_max_right _ _)
    have h_weight_lt_p : pp D w u 0 2 ≤ homogeneous_system_transfer :=
      (pp_bound_via_max D w u kernel_nonzero_3 a block_sign_matrix h_abs_bound_2 h3a 0 (hle 0)).trans (max_le w_lt_p h_linear_comb_lt)
    have symmetry_instance_2 : pp D w u 1 2 ≤ homogeneous_system_transfer :=
      (pp_bound_via_max D w u kernel_nonzero_3 a block_sign_matrix h_abs_bound_2 h3a 1 (hle 1)).trans (max_le h_lt_p h_linear_comb_lt)
    have hsy : ∀ i j, pp D w u j i = pp D w u i j := fun i j =>
      pp_symmetry_derivation_valuation_descent D w u i j (kernel_nonzero_3 i) (kernel_nonzero_3 j)
    have homogeneous_component_id : ∀ i, pp D w u i i ≤ homogeneous_system_transfer := fun i =>
      (pp_diagonal_zero_derivation_valuation_descent D w u i (kernel_nonzero_3 i)).le.trans zero_le
    have h_taylor_eq : E ≤ homogeneous_system_transfer := by
      refine Finset.sup_le fun c _ => ?_
      rcases c with ⟨i, j⟩
      show pp D w u i j ≤ homogeneous_system_transfer
      rcases h_c_sq_bound i with rfl | rfl | rfl | rfl <;> rcases h_c_sq_bound j with rfl | rfl | rfl | rfl <;>
        first
          | exact homogeneous_component_id _
          | exact field_element_is_zero_or_one
          | exact h_linear_comb_lt
          | exact w_lt_p
          | exact h_lt_p
          | exact h_weight_lt_p
          | exact symmetry_instance_2
          | exact (hsy _ _).trans_le field_element_is_zero_or_one
          | exact (hsy _ _).trans_le h_linear_comb_lt
          | exact (hsy _ _).trans_le w_lt_p
          | exact (hsy _ _).trans_le h_lt_p
          | exact (hsy _ _).trans_le h_weight_lt_p
          | exact (hsy _ _).trans_le symmetry_instance_2
    exact (le_max_iff.1 h_taylor_eq).resolve_left (not_le.2 hnn)
  have hsN : s ^ 2 * E ≤ N := by
    refine (mul_le_mul_iff_of_pos_left hE).1 ?_
    rw [show E * (s ^ 2 * E) = (s * E) ^ 2 by rw [mul_pow, mul_comm, pow_two E, mul_assoc]]
    exact height_eq_one_when_in_ring
  have fiber_product_construction := pp_ratio_identity_sum_zero D u kernel_nonzero_3 hsum
  have pp_bound : pp D w u 2 3 ≤ pp D w u 0 1 := by
    have h_prime_cases : pp D w u 2 3 = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 := by
      rw [hpp, h_abs_bound_2, h3a]; field_simp
    have ratio_maps_to_one : w (u 2 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = a * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) := by rw [map_mul, h_abs_bound_2]
    rcases le_total (w (u 0)) (w (u 1)) with hl | hl
    · have hxi : w (u 1) = s * a := by rw [hsa, max_eq_right hl]
      refine valuation_max_comparison ha hs0 eval2_homogeneous_scaling_compatible_embedding_lifting hE  hxi hl ?_ ((hpp 1 3).symm.trans_le (h_pp_bound_3 1 3) |>.trans_eq'
        (by rw [h3a])) (by rw [hpp, mul_comm (w (u 0))]) h_prime_cases rfl hsN
      rw [← ratio_maps_to_one, fiber_product_construction.1]
      refine le_trans (Valuation.map_sub w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
    · have hxi : w (u 0) = s * a := by rw [hsa, max_eq_left hl]
      refine valuation_max_comparison ha hs0 eval2_homogeneous_scaling_compatible_embedding_lifting hE  hxi hl ?_ ((hpp 0 3).symm.trans_le (h_pp_bound_3 0 3) |>.trans_eq'
        (by rw [h3a])) (hpp 0 1) h_prime_cases rfl hsN
      rw [← ratio_maps_to_one, fiber_product_construction.2]
      refine le_trans (Valuation.map_add w _ _) (max_le_max ?_ ?_)
      · rw [Valuation.map_neg, map_mul, hbe, hxi]
      · rw [map_mul]
  have iterate_ideal : N = pp D w u 0 1 := max_eq_left pp_bound
  have pp_positive : 0 < pp D w u 0 1 := by
    rw [← iterate_ideal]; exact zero_lt_iff.2 fun h => h_pos_x.ne' (by rw [h_deriv_continuous, h, mul_zero])
  have h_weight_ineq_2 : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) < w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
    have h_prime_cases : pp D w u 2 3 = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) ^ 7 := by rw [hpp, h_abs_bound_2, h3a]; field_simp
    have h_valuation_int_parts_eq : 0 < w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) :=
      zero_lt_iff.2 fun h => pp_positive.ne' (by rw [hpp, h]; simp)
    have h_pp_bound_4 : pp D w u 0 1 ≤ s ^ 2 * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 := by
      have e : pp D w u 0 1 = (w (u 0) / a) * (w (u 1) / a) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 := by
        rw [hpp]; field_simp
      rw [e, pow_two]
      exact mul_le_mul' (mul_le_mul' ((div_le_iff₀ ha).2 h_bound_u0) ((div_le_iff₀ ha).2 wu_one_le_sa)) le_rfl
    refine lt_of_pow_lt_pow_left' 7 ?_
    rw [← h_prime_cases]
    exact lt_of_le_of_lt (pp_bound.trans h_pp_bound_4)
      (mul_lt_of_lt_one_left (pow_pos h_valuation_int_parts_eq 7) (pow_lt_one₀ zero_le eval2_homogeneous_scaling_compatible_embedding_lifting (by norm_num)))
  have left_kernel_of_one_minus_eps := inverse_quotient_bound_derivation_valuation_descent D hδ h_9 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)) (div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3))
  rw [one_div_div, div_div_div_cancel_right₀ (kernel_nonzero_3 3)] at left_kernel_of_one_minus_eps
  have h_is_integral_2 : w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ max (w (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) := by
    rw [show delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3) = (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1) +
      delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) - delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1) by ring]
    exact le_trans (Valuation.map_sub w _ _) (max_le (le_max_of_le_right left_kernel_of_one_minus_eps) (le_max_left _ _))
  have case_bound_eq : case_bound D w δ u = w (u 0) * w (u 1) * w (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)) ^ 7 / a ^ 2 := by
    unfold case_bound
    rw [if_neg hN, if_neg (by rw [block_sign_matrix]; exact ha_mem.ne)]
    unfold product_weight swap_last_two
    have hnA : norm_sup w ![u 2, u 3, u 0, u 1] = a := max_valuation w _ a
      (fun i => by rcases h_c_sq_bound i with rfl | rfl | rfl | rfl <;> simp [hle]) 0 (by simp [h_abs_bound_2])
    rw [hnA]
    simp [Fin.prod_univ_four, map_mul, h_abs_bound_2, h3a]
    field_simp
  have hK : (w (u 0) * w (u 1) * w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2) ^ 2 ≤ X := by
    have mono : ∀ t, w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ≤ t →
        w (u 0) * w (u 1) * w (delta_symbol_half D δ (u 1 / u 3) (u 0 / u 3)) ^ 7 / a ^ 2 ≤
          w (u 0) * w (u 1) * t ^ 7 / a ^ 2 := fun t h =>
      div_le_div_of_nonneg_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 7)) zero_le
    rcases max_choice (w (delta_symbol_half D δ (u 3 / u 1) (u 0 / u 1)))
      (max (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)))) with hm | hm <;> rw [hm] at h_is_integral_2
    · exact (pow_le_pow_left₀ zero_le ((mono _ h_is_integral_2).trans_eq case_bound_eq.symm) 2).trans hjs
    · rcases max_choice (w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1))) (w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3))) with hm' | hm' <;>
        rw [hm'] at h_is_integral_2
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_is_integral_2).trans_eq (hpp 0 1).symm) 2).trans ?_
        rw [← iterate_ideal, pow_two, h_deriv_continuous]
        exact mul_le_mul' hnn.le le_rfl
      · refine (pow_le_pow_left₀ zero_le ((mono _ h_is_integral_2).trans ?_) 2).trans height_eq_one_when_in_ring
        have e : w (u 0) * w (u 1) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 / a ^ 2 =
            (w (u 0) / a) * pp D w u 1 3 := by
          rw [hpp, h3a]; field_simp
        rw [e]
        exact mul_le_mul' ((div_le_iff₀ ha).2 h_bound_u0) (h_pp_bound_3 1 3)
  have h_pp_expand : pp D w u 0 3 = w (u 0) * a * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_pp_rewrite : pp D w u 1 3 = w (u 1) * a * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 / a ^ 2 := by rw [hpp, h3a]
  have h_sq_bound_3 : (s * (w (u 0) * a * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_pp_expand]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_pp_bound_3 0 3)) 2).trans height_eq_one_when_in_ring
  have h_kronecker_eq_3 : (s * (w (u 1) * a * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 / a ^ 2)) ^ 2 ≤ X := by
    rw [← h_pp_rewrite]; exact (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl (h_pp_bound_3 1 3)) 2).trans height_eq_one_when_in_ring
  have is_open_n : ∀ (σ : Perm (Fin 4)) (i : Fin 3), ¬ witt_congruence_pair D w (good_tuple_drop i (u ∘ σ)) := by
    intro σ i term_anbrpi
    have hg : Function.Injective (fun n => σ (Equiv.swap (1 : Fin 4) i.succ n)) :=
      σ.injective.comp (Equiv.swap _ _).injective
    exact no_strict_valuation_drop w u (s * a) a h_bound_u0 wu_one_le_sa analytic_at_m h_abs_bound_2 h3a hbe (diff_lt_norm_pow.trans hbe)
      (σ (Equiv.swap 1 i.succ 0)) (σ (Equiv.swap 1 i.succ 1)) (σ (Equiv.swap 1 i.succ 3))
      (fun h => absurd (hg h) (by decide)) (fun h => absurd (hg h) (by decide))
      (fun h => absurd (hg h) (by decide)) ⟨term_anbrpi.2.1, term_anbrpi.2.2⟩
  rcases le_max_iff.1 e_le_max_pp with lie_adj_intertwining | lie_adj_intertwining
  ·
    set v := u ∘ ⇑(Equiv.swap (0 : Fin 4) 1) with h_val_lt_one_12
    have cons_le_sum_pairs : v 0 = u 1 := by simp [h_val_lt_one_12]
    have hv1 : v 1 = u 0 := by simp [h_val_lt_one_12]
    have global_presentation_existence_conjecture_trivial : v 2 = u 2 := by simp [h_val_lt_one_12, Equiv.swap_apply_of_ne_of_ne]
    have h_projection : v 3 = u 3 := by simp [h_val_lt_one_12, Equiv.swap_apply_of_ne_of_ne]
    have h_w_coord_eq : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 0)) = w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) := by
      rw [div_rule_derivation_valuation_descent D (kernel_nonzero_3 1) (kernel_nonzero_3 0), div_rule_derivation_valuation_descent D (kernel_nonzero_3 0) (kernel_nonzero_3 1),
        ← Valuation.map_neg, neg_sub]
    have h_matrix_identity : X ≤ (w (u 0) * a * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 3)) ^ 7 / a ^ 2) *
        (w (u 1) * w (u 0) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_pp_expand, mul_comm (w (u 1)) (w (u 0)), ← hpp 0 1, ← iterate_ideal, h_deriv_continuous]
      exact mul_le_mul' lie_adj_intertwining le_rfl
    have norm_sq_eq_x := main_inequality_chain_derivation_valuation_descent D w δ q v (fun i => kernel_nonzero_3 _) h_9 hδ hq a s X ha
      (by rw [global_presentation_existence_conjecture_trivial]; exact h_abs_bound_2) (by rw [h_projection]; exact h3a) (by rw [cons_le_sum_pairs]; exact wu_one_le_sa)
      (by rw [hv1]; exact h_bound_u0) eval2_homogeneous_scaling_compatible_embedding_lifting h_pos_x
      (by rw [cons_le_sum_pairs, hv1, h_projection, antisymmetric_derivation_valuation_descent D δ (u 0 / u 3), Valuation.map_neg,
        mul_comm (w (u 1))]; exact hK)
      (by rw [cons_le_sum_pairs, h_projection]; exact h_kronecker_eq_3) (by rw [hv1, h_projection]; exact h_sq_bound_3)
      (by rw [cons_le_sum_pairs, hv1, h_projection, h_w_coord_eq]; exact h_matrix_identity) (by rw [cons_le_sum_pairs, hv1, global_presentation_existence_conjecture_trivial, h_projection, h_w_coord_eq]; exact h_weight_ineq_2)
    have hnA : norm_sup w v = a := max_valuation w v a (fun i => hle _) 2 (by rw [global_presentation_existence_conjecture_trivial]; exact h_abs_bound_2)
    have hIs : solution_form D w δ q v (v 0 * specific_cross_term D δ q (v ∘ Equiv.swap 0 2) / v 2 ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) * weight_function_sum_of_ratios D v / v 2) :=
      Or.inr ⟨fun i => is_open_n _ i, Or.inr ⟨by rw [hnA, cons_le_sum_pairs]; exact h_w_lt_a, by rw [hnA, global_presentation_existence_conjecture_trivial]; exact h_abs_bound_2,
        by rw [hnA, h_projection]; exact h3a, rfl⟩⟩
    have ideal_restriction_norm_bound := hL (Equiv.swap 0 1) _ hIs
    rw [hR] at ideal_restriction_norm_bound
    exact absurd (lt_of_le_of_lt norm_sq_eq_x ideal_restriction_norm_bound) (lt_irrefl _)
  ·
    have surj_witness : X ≤ (w (u 1) * a * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 / a ^ 2) *
        (w (u 0) * w (u 1) * w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) ^ 7 / a ^ 2) := by
      rw [← h_pp_rewrite, ← hpp 0 1, ← iterate_ideal, h_deriv_continuous]
      exact mul_le_mul' lie_adj_intertwining le_rfl
    have norm_sq_eq_x := main_inequality_chain_derivation_valuation_descent D w δ q u kernel_nonzero_3 h_9 hδ hq a s X ha h_abs_bound_2 h3a h_bound_u0 wu_one_le_sa eval2_homogeneous_scaling_compatible_embedding_lifting h_pos_x hK h_sq_bound_3
      h_kronecker_eq_3 surj_witness h_weight_ineq_2
    have hIs : solution_form D w δ q u (u 0 * specific_cross_term D δ q (u ∘ Equiv.swap 0 2) / u 2 ^ 2 +
        derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * weight_function_sum_of_ratios D u / u 2) :=
      Or.inr ⟨fun i => is_open_n 1 i, Or.inr ⟨by rw [block_sign_matrix]; exact ha_mem, by rw [block_sign_matrix]; exact h_abs_bound_2,
        by rw [block_sign_matrix]; exact h3a, rfl⟩⟩
    have ideal_restriction_norm_bound : valuation_lt_r w u _ < total_rank_sum D w δ u := hL 1 _ hIs
    rw [hR] at ideal_restriction_norm_bound
    exact absurd (lt_of_le_of_lt norm_sq_eq_x ideal_restriction_norm_bound) (lt_irrefl _)

theorem perm_le_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_sup w (u ∘ τ) ≤ norm_sup w u := by
  unfold norm_sup
  exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (τ i))

theorem perm_eq_2 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (τ : Perm (Fin 4)) : norm_sup w (u ∘ τ) = norm_sup w u := by
  refine le_antisymm (perm_le_2 w u τ) ?_
  have h := perm_le_2 w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem pp_perm_reindex_derivation_valuation_descent_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ τ) i j = pp D w u (τ i) (τ j) := by
  unfold pp
  rw [perm_eq_2 w u τ]
  rfl

theorem perm_le {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : pair_sup D w (u ∘ τ) ≤ pair_sup D w u := by
  unfold pair_sup
  refine Finset.sup_le fun c _ => ?_
  rw [pp_perm_reindex_derivation_valuation_descent_3 D w u τ c.1 c.2]
  exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
    (Finset.mem_univ (τ c.1, τ c.2))

theorem perm_eq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (τ : Perm (Fin 4)) : pair_sup D w (u ∘ τ) = pair_sup D w u := by
  refine le_antisymm (perm_le D w u τ) ?_
  have h := perm_le D w (u ∘ τ) τ.symm
  have e : (u ∘ τ) ∘ τ.symm = u := by funext i; simp
  rwa [e] at h

theorem perm_invariant_derivation_valuation_descent_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (τ : Perm (Fin 4)) (hu : sub_equiv_inductive D u) : sub_equiv_inductive D (u ∘ τ) := by
  obtain ⟨heq, kernel_nonzero_3, hoff, alg_hom_result⟩ := hu
  refine ⟨?_, fun i => kernel_nonzero_3 _, fun i j hij => hoff _ _ (τ.injective.ne hij), ?_⟩
  · show ∑ i, u (τ i) = 0
    rw [Equiv.sum_comp τ u]
    exact heq
  · obtain ⟨i, j, h⟩ := alg_hom_result
    exact ⟨τ.symm i, τ.symm j, by simpa using h⟩

theorem perm_invariant_derivation_valuation_descent_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F) (τ : Perm (Fin 4))
    (hR : total_rank_sum D w δ (u ∘ τ) = total_rank_sum D w δ u) (hL : main_arithmetic_geometry_results D w δ q u) : main_arithmetic_geometry_results D w δ q (u ∘ τ) := by
  intro σ E hE
  rw [hR]
  exact hL (τ * σ) E hE

theorem contradiction_case_max_u2_u3 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) (hV : max (w (u 2)) (w (u 3)) < norm_sup w u)
    (hbe : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u < 1) (hR : total_rank_sum D w δ u = (pair_sup D w u * cross_pair_norm D w u) ^ 7) :
    False := by
  obtain ⟨τ, e0, e1, e2, ratio_bilinear_derivation_difference⟩ : ∃ τ : Perm (Fin 4), τ 0 = 2 ∧ τ 1 = 3 ∧ τ 2 = 0 ∧ τ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have c0 : (u ∘ τ) 0 = u 2 := by rw [Function.comp_apply, e0]
  have c1 : (u ∘ τ) 1 = u 3 := by rw [Function.comp_apply, e1]
  have c2 : (u ∘ τ) 2 = u 0 := by rw [Function.comp_apply, e2]
  have matrix_divisibility_implies_subspace_preservation : (u ∘ τ) 3 = u 1 := by rw [Function.comp_apply, ratio_bilinear_derivation_difference]
  have hu' := perm_invariant_derivation_valuation_descent_2 D u τ hu
  have h_matrix_eq : total_rank_sum D w δ (u ∘ τ) = total_rank_sum D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 τ
  have hnA := perm_eq_2 w u τ
  have hep := perm_eq D w u τ
  have hnn' : cross_pair_norm D w (u ∘ τ) = cross_pair_norm D w u := by
    unfold cross_pair_norm
    rw [pp_perm_reindex_derivation_valuation_descent_3, pp_perm_reindex_derivation_valuation_descent_3, e0, e1, e2, ratio_bilinear_derivation_difference, max_comm]
  have injection_witness : min_pair_ratio w (u ∘ τ) = min_pair_ratio w u := by
    unfold min_pair_ratio
    rw [hnA, c0, c1, c2, matrix_divisibility_implies_subspace_preservation, min_comm]
  have hs : ∑ i, u i = 0 := hu.eq
  rw [Fin.sum_univ_four] at hs
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by
    rw [show u 0 + u 1 = -(u 2 + u 3) by linear_combination hs, Valuation.map_neg]
  refine contradiction_case_max_u0_u1 hA hS K F D (u ∘ τ) hu' w δ q h2 hδ hq (perm_invariant_derivation_valuation_descent_3 D w δ q u τ h_matrix_eq hL)
    (by rw [hnn', hep]; exact hnn) ?_ (by rw [c0, c1, hnA]; exact hV)
    (by rw [c0, c1, injection_witness, hnA, ← hb]; exact hbe) (by rw [injection_witness]; exact eval2_homogeneous_scaling_compatible_embedding_lifting)
    (by rw [h_matrix_eq, hep, hnn']; exact hR)
  intro hN'
  apply hN
  unfold witt_congruence_pair at hN' ⊢
  rw [c0, c1, matrix_divisibility_implies_subspace_preservation, ← hb, hnn', hep] at hN'
  exact ⟨hN'.1, hN'.2.2, hN'.2.1⟩

theorem quotient_rule_derivation_valuation_descent_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = D x / x - D y / y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem valuation_bound_derivation_valuation_descent_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {V c : F}
    (hV : V ≠ 0) (hc : c ≠ 0) :
    w (delta_symbol_half D δ (-1 / V) (c * (-1 / V)) + delta_symbol_half D δ V c) ≤ max (w (derivative_ratio_valuation_dichotomy_main D V)) (w (derivative_ratio_valuation_dichotomy_main D c)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by norm_num
  have hU : (-1 / V : F) ≠ 0 := div_ne_zero (neg_ne_zero.2 one_ne_zero) hV
  have hUV : -1 / V * V = -1 := by field_simp
  have h_mul_le_5 : D (-1 / V) = D V / V ^ 2 := by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul, map_neg,
      Derivation.map_one_eq_zero]
    field_simp
    simp
  have moller_character_formula : δ 0 = 0 := by
    have h := hδ.add 0 0
    rw [add_zero, Valuation.map_zero, max_self, mul_zero,
      show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h
    exact (Valuation.zero_iff w).1 (le_antisymm h zero_le)
  have moller_column_decomposition : w (δ 1) ≤ w 2 := by
    have h := hδ.mul 1 1
    simp only [mul_one, one_mul, Valuation.map_one, e2] at h
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h
    exact h
  have w_neg_one_le_two : w (δ (-1)) ≤ w 2 := by
    have h := hδ.add 1 (-1)
    rw [add_neg_cancel, moller_character_formula, Valuation.map_neg, Valuation.map_one, max_self, mul_one, e2] at h
    calc w (δ (-1)) = w (-(0 - δ 1 - δ (-1)) - δ 1) := congrArg w (by ring)
      _ ≤ max (w (-(0 - δ 1 - δ (-1)))) (w (δ 1)) := Valuation.map_sub w _ _
      _ ≤ w 2 := max_le (by rw [Valuation.map_neg]; exact h) moller_column_decomposition
  have key : 2 * (delta_symbol_half D δ (-1 / V) (c * (-1 / V)) + delta_symbol_half D δ V c) =
      -(D c / c) * ((-1 / V) * δ V + V * δ (-1 / V)) -
        (δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V)) *
          (D (-1 / V) / (-1 / V)) := by
    simp only [delta_symbol_half, symbol, Derivation.leibniz, smul_eq_mul, h_mul_le_5]
    field_simp
    ring
  have h_intro_25 : w (-1 / V) * w V = 1 := by
    rw [← Valuation.map_mul, hUV, Valuation.map_neg, Valuation.map_one]
  have hA2 : w ((-1 / V) * δ V + V * δ (-1 / V)) ≤ w 2 := by
    have h := hδ.mul (-1 / V) V
    rw [hUV, e2, h_intro_25, mul_one] at h
    calc _ = w (δ (-1) - (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) := congrArg w (by ring)
      _ ≤ max (w (δ (-1))) (w (δ (-1) - (-1 / V) * δ V - V * δ (-1 / V))) :=
          Valuation.map_sub w _ _
      _ ≤ w 2 := max_le w_neg_one_le_two h
  have hA1 : w ((δ (c * (-1 / V)) - c * δ (-1 / V) - (-1 / V) * δ c) / (c * (-1 / V))) ≤ w 2 := by
    have h := hδ.mul c (-1 / V)
    rw [e2] at h
    rw [map_div₀, div_le_iff₀ ((Valuation.pos_iff w).2 (mul_ne_zero hc hU)), map_mul]
    exact h
  have h_sum_le_l : w (D (-1 / V) / (-1 / V)) = w (derivative_ratio_valuation_dichotomy_main D V) := by
    rw [h_mul_le_5, show D V / V ^ 2 / (-1 / V) = -(D V / V) by field_simp, Valuation.map_neg]
    rfl
  have log_bound : w 2 * w (delta_symbol_half D δ (-1 / V) (c * (-1 / V)) + delta_symbol_half D δ V c) ≤
      w 2 * max (w (derivative_ratio_valuation_dichotomy_main D V)) (w (derivative_ratio_valuation_dichotomy_main D c)) := by
    rw [← Valuation.map_mul, key]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul, Valuation.map_neg, mul_comm]
      exact mul_le_mul' hA2 (le_max_right _ _)
    · rw [Valuation.map_mul, h_sum_le_l]
      exact mul_le_mul' hA1 (le_max_left _ _)
  by_contra hcon
  push Not at hcon
  exact absurd log_bound (not_le.2 (mul_lt_mul_of_pos_left hcon ((Valuation.pos_iff w).2 h2)))

theorem derivation_identity_sum_zero {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (hsum : u 0 + u 1 + u 2 + u 3 = 0) (kernel_nonzero_3 : ∀ i, u i ≠ 0)
    (h23 : u 2 + u 3 ≠ 0) :
    ((u 2 + u 3) / u 1) ^ 2 * submodule_x D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1) * (derivative_ratio_valuation_dichotomy_main D ((u 2 + u 3) / u 1) - derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1)) =
      -(u 0 * (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 / u 1 ^ 2) +
        (((u 2 + u 3) / u 1) ^ 2 * delta_symbol_half D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) *
            derivative_ratio_valuation_dichotomy_main D ((u 2 + u 3) / u 1) ^ 2 +
          q ((u 2 + u 3) / u 1) * derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1) ^ 2 +
          ((u 2 + u 3) / u 1) ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 +
          -(u 0 ^ 2 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / u 1 ^ 2)) := by
  have h0 : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hsum
  have quadratic_form_real_part_nonnegativity := kernel_nonzero_3 0
  have hn1 := kernel_nonzero_3 1
  have hn2 := kernel_nonzero_3 2
  have hn3 := kernel_nonzero_3 3
  have h_integral_add_log : u 1 + u 2 + u 3 ≠ 0 := fun h => quadratic_form_real_part_nonnegativity (by rw [h0, h, neg_zero])
  unfold submodule_x
  simp only [derivative_ratio_valuation_dichotomy_main, Derivation.leibniz_div, smul_eq_mul, map_add, map_neg]
  rw [h0]
  simp only [map_add, map_neg]
  field_simp
  ring

theorem power_inequality_bound_derivation_valuation_descent_2 (a c G e n : Γ) (ha : 0 < a) (hc : 0 < c) (he : 0 < e)
    (h : (e * n) ^ 7 < ((G / c) ^ 7 * e ^ 2 / (a / c) ^ 5) ^ 7) :
    n * (a ^ 5 * c ^ 2) < G ^ 7 * e := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have h1 : e * n < (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 := lt_of_pow_lt_pow_left₀ 7 zero_le h
  have h2 : (G / c) ^ 7 * e ^ 2 / (a / c) ^ 5 * (a ^ 5 * c ^ 2) = e * (G ^ 7 * e) := by
    field_simp
  have h4 := mul_lt_mul_of_pos_right h1 (mul_pos (pow_pos ha 5) (pow_pos hc 2))
  rw [h2, mul_assoc] at h4
  exact lt_of_mul_lt_mul_left' h4

theorem contradiction_from_bounds_Y (a c G e n Y : Γ) (ha : 0 < a) (hc : 0 < c) (w_analytic_at : G < a) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Y ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = a ^ 7 * Y ^ 7 := by field_simp
  have h_derivation_bounds : G ^ 7 * (a / c) ≤ a ^ 7 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le w_analytic_at.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 7 := mul_one _
  have : a ^ 7 * Y ^ 7 < a ^ 7 * Y ^ 7 := calc
    a ^ 7 * Y ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Y ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Y ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ a ^ 7 * Y ^ 7 := mul_le_mul' h_derivation_bounds le_rfl
  exact lt_irrefl _ this

theorem contradiction_from_bounds_Z (a c G e n Z : Γ) (ha : 0 < a) (hc : 0 < c) (w_analytic_at : G < a) (hac : a ≤ c)
    (hpp : c * c * Z ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e ≤ a / c * Z ^ 7) : False := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (a ^ 5 * c ^ 2) * Z ^ 7 := by field_simp
  have h_derivation_bounds : G ^ 7 * (a / c) ≤ a ^ 5 * c ^ 2 := by
    calc G ^ 7 * (a / c) ≤ a ^ 7 * 1 :=
          mul_le_mul' (pow_le_pow_left₀ zero_le w_analytic_at.le 7) ((div_le_one₀ hc).2 hac)
      _ = a ^ 5 * a ^ 2 := by rw [mul_one, ← pow_add]
      _ ≤ a ^ 5 * c ^ 2 := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hac 2)
  have : (a ^ 5 * c ^ 2) * Z ^ 7 < (a ^ 5 * c ^ 2) * Z ^ 7 := calc
    (a ^ 5 * c ^ 2) * Z ^ 7 = c * c * Z ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * (a / c * Z ^ 7) := mul_le_mul' le_rfl he
    _ = G ^ 7 * (a / c) * Z ^ 7 := (mul_assoc _ _ _).symm
    _ ≤ (a ^ 5 * c ^ 2) * Z ^ 7 := mul_le_mul' h_derivation_bounds le_rfl
  exact lt_irrefl _ this

theorem bound_Y_a_lt_G_X (a c G e n X Y : Γ) (ha : 0 < a) (hc : 0 < c) (hac : a ≤ c)
    (hpp : a * a * Y ^ 7 / c ^ 2 ≤ n) (hK : n * (a ^ 5 * c ^ 2) < G ^ 7 * e)
    (he : e = a / c * X ^ 7) : Y * a < G * X := by
  have ha' := ha.ne'
  have hc' := hc.ne'
  have e1 : a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) = (Y * a) ^ 7 := by field_simp
  have h1 : a / c * X ^ 7 ≤ X ^ 7 := by
    calc a / c * X ^ 7 ≤ 1 * X ^ 7 := mul_le_mul' ((div_le_one₀ hc).2 hac) le_rfl
      _ = X ^ 7 := one_mul _
  have : (Y * a) ^ 7 < (G * X) ^ 7 := calc
    (Y * a) ^ 7 = a * a * Y ^ 7 / c ^ 2 * (a ^ 5 * c ^ 2) := e1.symm
    _ ≤ n * (a ^ 5 * c ^ 2) := mul_le_mul' hpp le_rfl
    _ < G ^ 7 * e := hK
    _ ≤ G ^ 7 * X ^ 7 := by rw [he]; exact mul_le_mul' le_rfl h1
    _ = (G * X) ^ 7 := (mul_pow _ _ _).symm
  exact lt_of_pow_lt_pow_left₀ 7 zero_le this

theorem bound_G_w_lt_a_X_sq (a c G X eisenstein_lambert_series e s j : Γ) (ha : 0 < a) (hc : 0 < c) (hG : 0 < G) (hX : 0 < X)
    (w_analytic_at : G < a) (hs : s = a / c) (he : e = a / c * X ^ 7)
    (hj : j = a * a * c * c * (G * eisenstein_lambert_series / (a * c)) ^ 7 * c ^ 3)
    (h : (s * e) ^ 6 * j ^ 8 ≤ ((G / c) ^ 7 * e ^ 2 / s ^ 5) ^ 7) : G * eisenstein_lambert_series ^ 2 < a * X ^ 2 := by
  subst hs he hj
  have ha' := ha.ne'
  have hc' := hc.ne'
  have hG' := hG.ne'
  have hX' := hX.ne'
  have hM : 0 < G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28) :=
    div_pos (mul_pos (pow_pos hG _) (pow_pos hX _)) (mul_pos (pow_pos ha _) (pow_pos hc _))
  have e1 : (a / c * (a / c * X ^ 7)) ^ 6 * (a * a * c * c * (G * eisenstein_lambert_series / (a * c)) ^ 7 * c ^ 3) ^ 8 =
      (G * eisenstein_lambert_series ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  have e2 : ((G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5) ^ 7 =
      (a * X ^ 8) ^ 7 * (G ^ 49 * X ^ 42 / (a ^ 28 * c ^ 28)) := by field_simp
  rw [e1, e2] at h
  have h1 : G * eisenstein_lambert_series ^ 8 ≤ a * X ^ 8 := by
    by_contra hc1
    push Not at hc1
    exact absurd h (not_le.2 (mul_lt_mul_of_pos_right
      (pow_lt_pow_left₀ hc1 zero_le (by norm_num)) hM))
  by_contra left_kernel_of_one_minus_eps
  push Not at left_kernel_of_one_minus_eps
  have ratio_bilinear_derivation_difference : (G * eisenstein_lambert_series ^ 2) ^ 4 = G ^ 3 * (G * eisenstein_lambert_series ^ 8) := by field_simp
  have bounded_rational_projection_from_linear_map : (a * X ^ 2) ^ 4 = a ^ 3 * (a * X ^ 8) := by field_simp
  have h5 : a ^ 3 * (a * X ^ 8) ≤ G ^ 3 * (a * X ^ 8) := by
    calc a ^ 3 * (a * X ^ 8) = (a * X ^ 2) ^ 4 := bounded_rational_projection_from_linear_map.symm
      _ ≤ (G * eisenstein_lambert_series ^ 2) ^ 4 := pow_le_pow_left₀ zero_le left_kernel_of_one_minus_eps 4
      _ = G ^ 3 * (G * eisenstein_lambert_series ^ 8) := ratio_bilinear_derivation_difference
      _ ≤ G ^ 3 * (a * X ^ 8) := mul_le_mul' le_rfl h1
  exact absurd h5 (not_le.2 (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ w_analytic_at zero_le (by norm_num))
    (mul_pos ha (pow_pos hX 8))))

theorem four_inequality_conjunction (a G X Y analytic_function_properties : Γ) (ha : 0 < a) (hG : 0 < G) (hX : 0 < X) (w_analytic_at : G < a)
    (h_decomp_7 : Y * a < G * X) (left_kernel_of_one_minus_eps : G * analytic_function_properties ^ 2 < a * X ^ 2) :
    (G / a) ^ 2 * analytic_function_properties ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * (a * Y / G) ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      (G / a) ^ 2 * X ^ 2 < a * G * X ^ 2 / a ^ 2 ∧
      a ^ 2 * X * Y / a ^ 2 < a * G * X ^ 2 / a ^ 2 := by
  have ha' := ha.ne'
  have hG' := hG.ne'
  have hk : 0 < G / a ^ 2 := div_pos hG (pow_pos ha 2)
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : a * G * X ^ 2 / a ^ 2 = G / a ^ 2 * (a * X ^ 2) := by field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : (G / a) ^ 2 * analytic_function_properties ^ 2 = G / a ^ 2 * (G * analytic_function_properties ^ 2) := by field_simp
    rw [e1, derivation_mul_valuation_bound_valuation_quadratic_form_bounds]
    exact mul_lt_mul_of_pos_left left_kernel_of_one_minus_eps hk
  · have hYX : Y ≤ X := by
      have : Y * a < X * a :=
        lt_of_lt_of_le h_decomp_7 (by rw [mul_comm X]; exact mul_le_mul' w_analytic_at.le le_rfl)
      exact (lt_of_mul_lt_mul_right' this).le
    have e1 : (G / a) ^ 2 * (a * Y / G) ^ 2 = 1 / a * (Y * (Y * a)) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = 1 / a * (X * (G * X)) := by field_simp
    rw [e1, e2]
    refine mul_lt_mul_of_pos_left ?_ (div_pos zero_lt_one ha)
    calc Y * (Y * a) ≤ X * (Y * a) := mul_le_mul' hYX le_rfl
      _ < X * (G * X) := mul_lt_mul_of_pos_left h_decomp_7 hX
  · have e1 : (G / a) ^ 2 * X ^ 2 = G / a ^ 2 * (G * X ^ 2) := by field_simp
    rw [e1, derivation_mul_valuation_bound_valuation_quadratic_form_bounds]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right w_analytic_at (pow_pos hX 2)) hk
  · have e1 : a ^ 2 * X * Y / a ^ 2 = X / a * (Y * a) := by field_simp
    have e2 : a * G * X ^ 2 / a ^ 2 = X / a * (G * X) := by field_simp
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left h_decomp_7 (div_pos hX ha)

theorem algebraic_simplification_identity (a c G X : Γ) (ha : a ≠ 0) (hc : c ≠ 0) :
    (c * c * a * a) ^ 2 * (a * G * X ^ 2 / a ^ 2 / c) ^ 7 / c =
      (G / c) ^ 7 * (a / c * X ^ 7) ^ 2 / (a / c) ^ 5 := by
  field_simp

theorem valuation_contradiction_main {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (u : Fin 4 → F) (w : Valuation F Γ) (hL : main_arithmetic_geometry_results D w δ q u)
    (hR : total_rank_sum D w δ u = ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7)
    (hnA : norm_sup w u = w (u 3)) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 1) / w (u 3))
    (h_poly_range_eq : pair_sup D w u = w (u 1) / w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7)
    (pp_ratio_eq : pp D w u 1 3 = w (u 1) / w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7)
    (hnn : cross_pair_norm D w u < pair_sup D w u) (h_trdeg_mono : ∀ j, w (u j) ≤ w (u 3)) (hw0 : w (u 0) = w (u 1))
    (exists_lift_with_decomposition : w (u 2) = w (u 3)) (diff_lt_norm_pow : w (u 2 + u 3) = w (u 0 + u 1))
    (w_analytic_at : w (u 0 + u 1) < w (u 1)) (h13 : w (u 1) < w (u 3)) (ha : 0 < w (u 1)) (hc : 0 < w (u 3))
    (hwH : w (((u 2 + u 3) / u 1) ^ 2 * submodule_x D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1) * (derivative_ratio_valuation_dichotomy_main D ((u 2 + u 3) / u 1) - derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 2 / w (u 1) ^ 2)
    (h1b : w (1 + (u 2 + u 3) / u 1) = 1) : False := by
  set X := w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) with h_ratio_quantity_eq
  have h_pp_le_range_2 : ∀ v : Fin 4 → F, pp D w v 3 1 ≤ pair_sup D w v := fun v =>
    Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w v p.1 p.2) (Finset.mem_univ (3, 1))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 3 := by decide
  have pfaffian_as_determinant_of_submatrix : σ 2 = 0 := by decide
  have h_unit_valuation : σ 3 = 1 := by decide
  have h_sigma_exists : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hσ1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hs1]
  have hσ2 : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, pfaffian_as_determinant_of_submatrix]
  have sigma_cube_fixes : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, h_unit_valuation]
  have hH : normalized_cross_term D δ q (u ∘ σ) =
      (((u 2 + u 3) / u 1) ^ 2 * submodule_x D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1) * (derivative_ratio_valuation_dichotomy_main D ((u 2 + u 3) / u 1) - derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1))) /
        (1 + (u 2 + u 3) / u 1) ^ 2 := by
    simp only [normalized_cross_term, h_sigma_exists, hσ1, sigma_cube_fixes]
  have cross_term_eq_2 : w (normalized_cross_term D δ q (u ∘ σ)) = w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [hH, map_div₀, hwH, map_pow, h1b, one_pow, div_one]
  have h_norm_sup : norm_sup w (u ∘ σ) = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_trdeg_mono (σ j))
      (by rw [← hσ1]; exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1))
  have h_selector_def : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
    intro i j; unfold pp; rw [h_norm_sup, hnA]; rfl
  have norm_times_unit : witt_congruence_pair D w (u ∘ σ) := by
    refine ⟨?_, ?_, ?_⟩
    · have h_admissible_eq : cross_pair_norm D w (u ∘ σ) = cross_pair_norm D w u := by
        unfold bounded_height_framework.valuation_dichotomy_main.cross_pair_norm; rw [h_selector_def, h_selector_def, hs0, hs1, pfaffian_as_determinant_of_submatrix, h_unit_valuation, max_comm]
      have poly_range_eq_3 : pp D w u 1 3 ≤ pair_sup D w (u ∘ σ) := by
        rw [show pp D w u 1 3 = pp D w (u ∘ σ) 3 1 by rw [h_selector_def, h_unit_valuation, hs1]]
        exact h_pp_le_range_2 (u ∘ σ)
      rw [h_admissible_eq]
      calc cross_pair_norm D w u < pair_sup D w u := hnn
        _ = pp D w u 1 3 := by rw [h_poly_range_eq, pp_ratio_eq]
        _ ≤ _ := poly_range_eq_3
    · rw [h_sigma_exists, hσ1, diff_lt_norm_pow]; exact w_analytic_at.trans h13
    · rw [h_sigma_exists, hσ1, sigma_cube_fixes, diff_lt_norm_pow]; exact w_analytic_at
  have ideal_restriction_norm_bound := hL σ (normalized_cross_term D δ q (u ∘ σ) / (u ∘ σ) 0) (Or.inl ⟨norm_times_unit, rfl⟩)
  unfold valuation_lt_r at ideal_restriction_norm_bound
  rw [hR, hnA, eval2_homogeneous_scaling_compatible_embedding_lifting, h_poly_range_eq, Fin.prod_univ_four, h_sigma_exists, hσ1, hσ2, sigma_cube_fixes, map_div₀, map_mul, map_pow,
    map_pow, map_div₀, map_mul, map_mul, map_mul, cross_term_eq_2, hw0, exists_lift_with_decomposition,
    ← algebraic_simplification_identity (w (u 1)) (w (u 3)) (w (u 0 + u 1)) X ha.ne' hc.ne'] at ideal_restriction_norm_bound
  exact lt_irrefl _ ideal_restriction_norm_bound

theorem valuation_contradiction_case_13 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : witt_congruence_pair D w u) (h13 : w (u 1) < w (u 3)) (h_sum_bound_10 : (pair_sup D w u * cross_pair_norm D w u) ^ 7 < total_rank_sum D w δ u)
    (hR : total_rank_sum D w δ u = ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7) :
    False := by
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have kernel_nonzero_3 := hu.ne
  have quadratic_form_real_part_nonnegativity := kernel_nonzero_3 0
  have hn1 := kernel_nonzero_3 1
  have hn2 := kernel_nonzero_3 2
  have hn3 := kernel_nonzero_3 3
  have zmod_two_2 : (2 : F) ≠ 0 := by
    have h := (_root_.map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have h_shift_bound : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_off_diag : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have sum_negation : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have diff_lt_norm_pow : w (u 2 + u 3) = w (u 0 + u 1) := by rw [sum_negation, Valuation.map_neg]
  have hw0 : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have exists_lift_with_decomposition : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]
        exact Valuation.map_sub_eq_of_lt_left w (by rw [diff_lt_norm_pow]; exact hN.2.2)
  have ha : 0 < w (u 1) := (Valuation.pos_iff w).2 hn1
  have hc : 0 < w (u 3) := (Valuation.pos_iff w).2 hn3
  have hG : 0 < w (u 0 + u 1) := (Valuation.pos_iff w).2 h_shift_bound
  have w_analytic_at : w (u 0 + u 1) < w (u 1) := hN.2.1
  have h_trdeg_mono : ∀ j, w (u j) ≤ w (u 3) := by
    intro j
    match j with
    | 0 => exact (hw0.trans_lt h13).le
    | 1 => exact h13.le
    | 2 => exact exists_lift_with_decomposition.le
    | 3 => exact le_rfl
  have hnA : norm_sup w u = w (u 3) :=
    le_antisymm (Finset.sup_le fun j _ => h_trdeg_mono j)
      (Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ 3))
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 1) / w (u 3) := by
    unfold min_pair_ratio; rw [hnA, hw0, exists_lift_with_decomposition, max_self, max_self, min_eq_left h13.le]
  have hom : ∀ i j, derivative_ratio_valuation_dichotomy_main D (u i / u j) = D (u i) / u i - D (u j) / u j :=
    fun i j => quotient_rule_derivation_valuation_descent_3 D (kernel_nonzero_3 i) (kernel_nonzero_3 j)
  set X := w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) with h_ratio_quantity_eq
  set Y := w (derivative_ratio_valuation_dichotomy_main D (u 0 / u 1)) with h_y_def_2
  set Z := w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) with z_def_2
  have hm : ∀ i, w (D (u i) / u i - D (u 3) / u 3) ≤ max X (max Y Z) := by
    intro i
    match i with
    | 0 =>
      rw [show D (u 0) / u 0 - D (u 3) / u 3 = derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) by
        rw [hom, hom]; ring]
      exact (Valuation.map_add w _ _).trans
        (max_le (le_max_of_le_right (le_max_left _ _)) (le_max_left _ _))
    | 1 => rw [← hom]; exact le_max_left _ _
    | 2 => rw [← hom]; exact le_max_of_le_right (le_max_right _ _)
    | 3 => rw [sub_self, Valuation.map_zero]; exact zero_le
  have agreement_and_evaluation_property_holds_valuation_bound_substitu : ∀ i j, w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ≤ max X (max Y Z) := by
    intro i j
    rw [hom i j, show D (u i) / u i - D (u j) / u j =
      (D (u i) / u i - D (u 3) / u 3) - (D (u j) / u j - D (u 3) / u 3) by ring]
    exact (Valuation.map_sub w _ _).trans (max_le (hm i) (hm j))
  have hdiag : ∀ i, pp D w u i i = 0 := by
    intro i; unfold pp; rw [div_self (kernel_nonzero_3 i)]; simp [derivative_ratio_valuation_dichotomy_main]
  have hsym : ∀ i j, pp D w u i j = pp D w u j i := by
    intro i j; unfold pp; rw [hom i j, hom j i]; congr 1
    rw [show u j * u i * (D (u j) / u j - D (u i) / u i) ^ 7 =
      -(u i * u j * (D (u i) / u i - D (u j) / u j) ^ 7) by ring, Valuation.map_neg]
  have h_norm_sup_unique : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
      pp D w u i j = w (u 1) / w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 := by
    intro i j hij
    unfold pp
    rw [map_mul, map_mul, map_pow, hij, hnA]
    have := hc.ne'
    field_simp
  have h_poly_le_pp : pair_sup D w u ≤ max (cross_pair_norm D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
    have h_shift_degree_eq : ∀ i j, w (u i) * w (u j) = w (u 1) * w (u 3) →
        pp D w u i j ≤ max (cross_pair_norm D w u) (w (u 1) / w (u 3) * max X (max Y Z) ^ 7) := by
      intro i j hij
      rw [h_norm_sup_unique i j hij]
      exact le_max_of_le_right (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le (agreement_and_evaluation_property_holds_valuation_bound_substitu i j) 7))
    have h_n_zero : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
    have pp_le_admissible_2 : pp D w u 2 3 ≤ cross_pair_norm D w u := le_max_right _ _
    unfold bounded_height_framework.valuation_dichotomy_main.pair_sup
    refine Finset.sup_le fun p _ => ?_
    obtain ⟨i, j⟩ := p
    dsimp only
    match i, j with
    | 0, 0 => rw [hdiag]; exact zero_le
    | 1, 1 => rw [hdiag]; exact zero_le
    | 2, 2 => rw [hdiag]; exact zero_le
    | 3, 3 => rw [hdiag]; exact zero_le
    | 0, 1 => exact le_max_of_le_left h_n_zero
    | 1, 0 => rw [hsym]; exact le_max_of_le_left h_n_zero
    | 2, 3 => exact le_max_of_le_left pp_le_admissible_2
    | 3, 2 => rw [hsym]; exact le_max_of_le_left pp_le_admissible_2
    | 0, 2 => exact h_shift_degree_eq 0 2 (by rw [hw0, exists_lift_with_decomposition])
    | 0, 3 => exact h_shift_degree_eq 0 3 (by rw [hw0])
    | 1, 2 => exact h_shift_degree_eq 1 2 (by rw [exists_lift_with_decomposition])
    | 1, 3 => exact h_shift_degree_eq 1 3 rfl
    | 2, 0 => exact h_shift_degree_eq 2 0 (by rw [exists_lift_with_decomposition, hw0, mul_comm])
    | 2, 1 => exact h_shift_degree_eq 2 1 (by rw [exists_lift_with_decomposition, mul_comm])
    | 3, 0 => exact h_shift_degree_eq 3 0 (by rw [hw0, mul_comm])
    | 3, 1 => exact h_shift_degree_eq 3 1 (mul_comm _ _)
  have h_pow_pos_2 : 0 < pair_sup D w u := lt_of_le_of_lt zero_le hnn
  have poly_range_le_max : pair_sup D w u ≤ w (u 1) / w (u 3) * max X (max Y Z) ^ 7 := by
    rcases le_max_iff.1 h_poly_le_pp with h | h
    · exact absurd (lt_of_lt_of_le hnn h) (lt_irrefl _)
    · exact h
  have ratio_pow_bound : w (u 1) / w (u 3) * X ^ 7 ≤ pair_sup D w u := by
    rw [← h_norm_sup_unique 1 3 rfl]
    exact Finset.le_sup (f := fun p : Fin 4 × Fin 4 => pp D w u p.1 p.2) (Finset.mem_univ (1, 3))
  have hK : cross_pair_norm D w u * (w (u 1) ^ 5 * w (u 3) ^ 2) < w (u 0 + u 1) ^ 7 * pair_sup D w u := by
    have h := h_sum_bound_10
    rw [hR, hnA, eval2_homogeneous_scaling_compatible_embedding_lifting] at h
    exact power_inequality_bound_derivation_valuation_descent_2 _ _ _ _ _ ha hc h_pow_pos_2 h
  have h_pp_dichotomy_eq : w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 ≤ cross_pair_norm D w u := by
    have : pp D w u 0 1 = w (u 1) * w (u 1) * Y ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, hw0, hnA]
    rw [← this]; exact le_max_left _ _
  have h_valuation_dichotomy_eq : w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 ≤ cross_pair_norm D w u := by
    have : pp D w u 2 3 = w (u 3) * w (u 3) * Z ^ 7 / w (u 3) ^ 2 := by
      unfold pp; rw [map_mul, map_mul, map_pow, exists_lift_with_decomposition, hnA]
    rw [← this]; exact le_max_right _ _
  have h_poly_range_eq : pair_sup D w u = w (u 1) / w (u 3) * X ^ 7 := by
    rcases max_choice X (max Y Z) with hM | hM
    · rw [hM] at poly_range_le_max; exact le_antisymm poly_range_le_max ratio_pow_bound
    · rcases max_choice Y Z with hM' | hM'
      · rw [hM, hM'] at poly_range_le_max
        exact (contradiction_from_bounds_Y _ _ _ _ _ _ ha hc w_analytic_at h13.le h_pp_dichotomy_eq hK poly_range_le_max).elim
      · rw [hM, hM'] at poly_range_le_max
        exact (contradiction_from_bounds_Z _ _ _ _ _ _ ha hc w_analytic_at h13.le h_valuation_dichotomy_eq hK poly_range_le_max).elim
  have h_decomp_7 : Y * w (u 1) < w (u 0 + u 1) * X :=
    bound_Y_a_lt_G_X _ _ _ _ _ _ _ ha hc h13.le h_pp_dichotomy_eq hK h_poly_range_eq
  have h_log_height_nonneg_3 : 0 < X := by
    rcases (zero_le : (0 : Γ) ≤ X).lt_or_eq with h | h
    · exact h
    · rw [← h] at h_poly_range_eq; simp at h_poly_range_eq; exact absurd h_poly_range_eq h_pow_pos_2.ne'
  have h_rank_eq_key : total_rank_sum D w δ u = bounded_height_framework.valuation_dichotomy_main.key_bound D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.2 hnn
  have height_of_pair_u_one : (min_pair_ratio w u * pair_sup D w u) ^ 6 * bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u ^ 8 ≤ total_rank_sum D w δ u := by
    rw [h_rank_eq_key]; unfold bounded_height_framework.valuation_dichotomy_main.key_bound; exact le_max_of_le_right (le_max_left _ _)
  have hjs : bounded_height_framework.valuation_dichotomy_main.case_bound D w δ u = w (u 1) * w (u 1) * w (u 3) * w (u 3) *
      (w (u 0 + u 1) * w (delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) / (w (u 1) * w (u 3))) ^ 7 *
        w (u 3) ^ 3 := by
    unfold bounded_height_framework.valuation_dichotomy_main.case_bound; simp only [hN, ↓reduceIte]
    rw [hnA]
    simp only [Fin.prod_univ_four, sum_ratio_term, map_mul, map_div₀, map_pow, hw0, exists_lift_with_decomposition]
  have j_squared_eq_neg_one : w (u 0 + u 1) * w (delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ^ 2 < w (u 1) * X ^ 2 := by
    have hR' := hR
    rw [hnA] at hR'
    exact bound_G_w_lt_a_X_sq _ _ _ _ _ _ _ _ ha hc hG h_log_height_nonneg_3 w_analytic_at eval2_homogeneous_scaling_compatible_embedding_lifting h_poly_range_eq hjs (by rw [← hR']; exact height_of_pair_u_one)
  have hcc : w (derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3)) ≤ X := by
    have e : derivative_ratio_valuation_dichotomy_main D ((u 0 + u 1) / u 3) =
        u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / (u 0 + u 1) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
      rw [quotient_rule_derivation_valuation_descent_3 D h_shift_bound hn3, hom, hom, map_add]
      field_simp
      ring
    rw [e]
    refine (Valuation.map_add w _ _).trans (max_le ?_ le_rfl)
    rw [map_div₀, map_mul, hw0, div_le_iff₀ hG, mul_comm (w (u 1)), mul_comm X]
    exact h_decomp_7.le
  have hJ1 : w (delta_symbol_half D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ≤
      max (w (delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) X := by
    have nat_equiv_unit_finsupp : -u 3 / u 1 = -1 / (u 1 / u 3) := by field_simp
    have matrix_dim : (u 2 + u 3) / u 1 = (u 0 + u 1) / u 3 * (-1 / (u 1 / u 3)) := by
      rw [sum_negation]; field_simp
    have hj := valuation_bound_derivation_valuation_descent_3 D w δ hδ zmod_two_2 (div_ne_zero hn1 hn3) (div_ne_zero h_shift_bound hn3)
    rw [← matrix_dim, ← nat_equiv_unit_finsupp] at hj
    calc _ = w ((delta_symbol_half D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) - delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) :=
          congrArg w (add_sub_cancel_right _ _).symm
      _ ≤ max (w (delta_symbol_half D δ (-u 3 / u 1) ((u 2 + u 3) / u 1) +
            delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) (w (delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3))) :=
          Valuation.map_sub w _ _
      _ ≤ _ := max_le (hj.trans (max_le (le_max_right _ _) (hcc.trans (le_max_right _ _))))
          (le_max_left _ _)
  have h_goal :
      w (u 0 + u 1) * w (delta_symbol_half D δ (-u 3 / u 1) ((u 2 + u 3) / u 1)) ^ 2 < w (u 1) * X ^ 2 := by
    rcases le_max_iff.1 hJ1 with h | h
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2)) j_squared_eq_neg_one
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le h 2))
        (mul_lt_mul_of_pos_right w_analytic_at (pow_pos h_log_height_nonneg_3 2))
  obtain ⟨r1, r2, real_inequality_convexity, etale_lifting_2⟩ := four_inequality_conjunction _ _ _ _ _ ha hG h_log_height_nonneg_3 w_analytic_at h_decomp_7 h_goal
  have h_second_component_3 : w ((u 2 + u 3) / u 1) = w (u 0 + u 1) / w (u 1) := by rw [map_div₀, diff_lt_norm_pow]
  have coord_proj_log_sym : derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1) = -derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) := by
    rw [quotient_rule_derivation_valuation_descent_3 D (neg_ne_zero.2 hn3) hn1, hom, map_neg]; field_simp; ring
  have h_coord_eq_3 : derivative_ratio_valuation_dichotomy_main D ((u 2 + u 3) / u 1) = u 0 * derivative_ratio_valuation_dichotomy_main D (u 0 / u 1) / (u 0 + u 1) := by
    have hD : D (u 2 + u 3) = -D (u 0 + u 1) := by rw [sum_negation, map_neg]
    rw [quotient_rule_derivation_valuation_descent_3 D h_off_diag hn1, hD, map_add, hom, sum_negation]
    field_simp
    ring
  have w_coord_eq : w (derivative_ratio_valuation_dichotomy_main D ((u 2 + u 3) / u 1)) = w (u 1) * Y / w (u 0 + u 1) := by
    rw [h_coord_eq_3, map_div₀, map_mul, hw0]
  have u_le_u_sq : 0 < w (-u 3 / u 1) := (Valuation.pos_iff w).2 (div_ne_zero (neg_ne_zero.2 hn3) hn1)
  have integral_valued_implies_bounded_denominator : w (q (-u 3 / u 1) / (-u 3 / u 1) ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos u_le_u_sq 2)]; exact hq.bound _
  have house_degree_bound : w (-(u 0 * (u 0 + u 1) * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 2 / u 1 ^ 2)) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]
  have hwH : w (((u 2 + u 3) / u 1) ^ 2 * submodule_x D δ q (-u 3 / u 1) ((u 2 + u 3) / u 1) +
        (u 2 + u 3) / u 1 * derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1) * (derivative_ratio_valuation_dichotomy_main D ((u 2 + u 3) / u 1) - derivative_ratio_valuation_dichotomy_main D (-u 3 / u 1))) =
      w (u 1) * w (u 0 + u 1) * X ^ 2 / w (u 1) ^ 2 := by
    rw [derivation_identity_sum_zero D δ q u hsum kernel_nonzero_3 h_off_diag]
    refine (Valuation.map_add_eq_of_lt_left w ?_).trans house_degree_bound
    rw [house_degree_bound]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w ?_ ?_) ?_) ?_) ?_
    · rw [map_mul, map_pow, map_pow, h_second_component_3]; exact r1
    · refine lt_of_le_of_lt ?_ r2
      rw [map_mul, map_mul, map_pow, map_pow, h_second_component_3, w_coord_eq]
      calc _ ≤ (w (u 0 + u 1) / w (u 1)) ^ 2 * 1 * (w (u 1) * Y / w (u 0 + u 1)) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl integral_valued_implies_bounded_denominator) le_rfl
        _ = _ := by rw [mul_one]
    · refine lt_of_le_of_lt ?_ real_inequality_convexity
      rw [map_mul, map_pow, coord_proj_log_sym, Valuation.map_neg]
      calc _ ≤ w ((u 2 + u 3) / u 1) ^ 2 * X ^ 2 := mul_le_mul' (hq.bound _) le_rfl
        _ = _ := by rw [h_second_component_3]
    · rw [map_mul, map_pow, map_pow, h_second_component_3]; exact real_inequality_convexity
    · rw [Valuation.map_neg, map_div₀, map_mul, map_mul, map_pow, map_pow, hw0]; exact etale_lifting_2
  have h1b : w (1 + (u 2 + u 3) / u 1) = 1 := by
    have : 1 + (u 2 + u 3) / u 1 = -(u 0 / u 1) := by rw [sum_negation]; field_simp; ring
    rw [this, Valuation.map_neg, map_div₀, hw0, div_self ha.ne']
  exact valuation_contradiction_main D δ q u w hL hR hnA eval2_homogeneous_scaling_compatible_embedding_lifting h_poly_range_eq (h_norm_sup_unique 1 3 rfl) hnn h_trdeg_mono hw0 exists_lift_with_decomposition diff_lt_norm_pow w_analytic_at h13
    ha hc hwH h1b

theorem perm_preserves_condition {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Equiv.Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) := by
  refine ⟨?_, fun i => hu.ne _, fun i j hij => hu.off _ _ (σ.injective.ne hij), ?_⟩
  · rw [← hu.eq]
    exact Equiv.sum_comp σ u
  · obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem n_invariant_under_perm {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Equiv.Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ (σ.symm i))
    simpa using h

theorem pp_perm_index_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
  unfold pp
  rw [n_invariant_under_perm]
  rfl

theorem f_invariant_under_perm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) :
    pair_sup D w (u ∘ σ) = pair_sup D w u := by
  unfold pair_sup
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [pp_perm_index_shift]
    exact Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2)
      (Finset.mem_univ (σ c.1, σ c.2))
  · refine Finset.sup_le fun c _ => ?_
    have h := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
      (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    simpa [pp_perm_index_shift] using h

theorem valuation_contradiction_case_31 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : witt_congruence_pair D w u) (h31 : w (u 3) < w (u 1)) (h_sum_bound_10 : (pair_sup D w u * cross_pair_norm D w u) ^ 7 < total_rank_sum D w δ u)
    (hR : total_rank_sum D w δ u = ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7) :
    False := by
  obtain ⟨σ, e0, e1, e2, ratio_bilinear_derivation_difference⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
    ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
  have boolean_component_weight : sub_equiv_inductive D (u ∘ σ) := perm_preserves_condition hu σ
  have mul_inv_cancel_3 : total_rank_sum D w δ (u ∘ σ) = total_rank_sum D w δ u := (hS K F D u hu w δ q h2 hδ hq).2.1 σ
  have hA' : norm_sup w (u ∘ σ) = norm_sup w u := n_invariant_under_perm w u σ
  have h_k_exists : pair_sup D w (u ∘ σ) = pair_sup D w u := f_invariant_under_perm D w u σ
  have hN' : cross_pair_norm D w (u ∘ σ) = cross_pair_norm D w u := by
    unfold cross_pair_norm
    rw [pp_perm_index_shift, pp_perm_index_shift, e0, e1, e2, ratio_bilinear_derivation_difference, max_comm]
  have injection_witness : min_pair_ratio w (u ∘ σ) = min_pair_ratio w u := by
    unfold min_pair_ratio
    rw [hA']
    simp only [Function.comp_apply, e0, e1, e2, ratio_bilinear_derivation_difference]
    rw [min_comm]
  have hb' : w ((u ∘ σ) 0 + (u ∘ σ) 1) = w (u 0 + u 1) := by
    simp only [Function.comp_apply, e0, e1]
    have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
    rw [show u 2 + u 3 = -(u 0 + u 1) by linear_combination hs, Valuation.map_neg]
  have norm_times_unit : witt_congruence_pair D w (u ∘ σ) := by
    refine ⟨hN' ▸ h_k_exists ▸ hN.1, ?_, ?_⟩
    · rw [hb']
      simpa only [Function.comp_apply, e1] using hN.2.2
    · rw [hb']
      simpa only [Function.comp_apply, ratio_bilinear_derivation_difference] using hN.2.1
  have h13 : w ((u ∘ σ) 1) < w ((u ∘ σ) 3) := by
    simpa only [Function.comp_apply, e1, ratio_bilinear_derivation_difference] using h31
  have h_fderiv_dot : main_arithmetic_geometry_results D w δ q (u ∘ σ) := by
    intro τ E hE
    rw [mul_inv_cancel_3]
    exact hL (σ * τ) E hE
  have h_admissible_eq : cross_pair_norm D w (u ∘ σ) < pair_sup D w (u ∘ σ) := by rw [hN', h_k_exists]; exact hnn
  have h_poly_range_bound : (pair_sup D w (u ∘ σ) * cross_pair_norm D w (u ∘ σ)) ^ 7 < total_rank_sum D w δ (u ∘ σ) := by
    rw [hN', h_k_exists, mul_inv_cancel_3]; exact h_sum_bound_10
  have h_eval_result : total_rank_sum D w δ (u ∘ σ) = ((w ((u ∘ σ) 0 + (u ∘ σ) 1) / norm_sup w (u ∘ σ)) ^ 7 *
      pair_sup D w (u ∘ σ) ^ 2 / min_pair_ratio w (u ∘ σ) ^ 5) ^ 7 := by
    rw [mul_inv_cancel_3, hb', hA', h_k_exists, injection_witness]; exact hR
  exact valuation_contradiction_case_13 hA hS K F D (u ∘ σ) boolean_component_weight w δ q h2 hδ hq h_fderiv_dot h_admissible_eq norm_times_unit h13 h_poly_range_bound h_eval_result

theorem derivation_quotient_rule_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x / y) = derivative_ratio_valuation_dichotomy_main D x - derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem coordinate_projection_neg_eq_self {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x : F) : derivative_ratio_valuation_dichotomy_main D (-x) = derivative_ratio_valuation_dichotomy_main D x := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.map_neg, neg_div_neg_eq]

theorem delta_zero_is_zero_derivation_valuation_descent_3 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) : δ 0 = 0 := by
  have := hδ.mul 0 0
  simpa using this

theorem valuation_div_two_bound_derivation_valuation_descent {F : Type} [Field F] {w : Valuation F Γ} {e g : F} (h2 : (2 : F) ≠ 0)
    (hg : g ≠ 0) (he : w e ≤ w 2 * w g) : w (e / g / 2) ≤ 1 := by
  have h2' : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hg' : 0 < w g := (Valuation.pos_iff w).2 hg
  rw [map_div₀, map_div₀, div_le_one₀ h2', div_le_iff₀ hg']
  exact he

theorem bracket_neg_sub_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) : w (delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ (-g) h - delta_symbol_half D δ g h = -((δ (-g) + δ g) / g / 2) * derivative_ratio_valuation_dichotomy_main D h := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.map_neg]
    field_simp
    ring
  have he : w (δ (-g) + δ g) ≤ w 2 * w g := by
    have := hδ.add g (-g)
    rw [add_neg_cancel, delta_zero_is_zero_derivation_valuation_descent_3 hδ, Valuation.map_neg, max_self] at this
    have e2 : (0 : F) - δ g - δ (-g) = -(δ (-g) + δ g) := by ring
    rw [e2, Valuation.map_neg] at this
    simpa using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (valuation_div_two_bound_derivation_valuation_descent h2 hg he)

theorem bracket_product_leibniz_bound_derivation_valuation_descent_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x y h : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (x * y) h - delta_symbol_half D δ x h - delta_symbol_half D δ y h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ (x * y) h - delta_symbol_half D δ x h - delta_symbol_half D δ y h =
      (δ (x * y) - x * δ y - y * δ x) / (x * y) / 2 * derivative_ratio_valuation_dichotomy_main D h := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
    ring
  have he := hδ.mul x y
  rw [e, map_mul]
  refine mul_le_of_le_one_left zero_le (valuation_div_two_bound_derivation_valuation_descent h2 (mul_ne_zero hx hy) ?_)
  simpa [map_mul] using he

theorem bracket_one_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {h : F}
    (hh : h ≠ 0) : w (delta_symbol_half D δ 1 h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ 1 h = -(-δ 1 / 1 / 2) * derivative_ratio_valuation_dichotomy_main D h := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    rw [Derivation.map_one_eq_zero]
    field_simp
    ring
  have he : w (-δ 1) ≤ w 2 * w 1 := by
    have := hδ.mul 1 1
    simpa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring] using this
  rw [e, map_mul, Valuation.map_neg]
  exact mul_le_of_le_one_left zero_le (valuation_div_two_bound_derivation_valuation_descent h2 one_ne_zero he)

theorem bracket_antisymmetric {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ g h = -delta_symbol_half D δ h g := by
  unfold delta_symbol_half symbol
  rw [mul_comm h g]
  ring

theorem bracket_diagonal_zero_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  unfold delta_symbol_half symbol
  simp

theorem valuation_add_le_max_derivation_valuation_descent {F : Type} [Field F] {w : Valuation F Γ} {a b : F} {M : Γ}
    (ha : w a ≤ M) (hb : w b ≤ M) : w (a + b) ≤ M :=
  (Valuation.map_add w a b).trans (max_le ha hb)

theorem bracket_neg_scaled_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x b : F}
    (hx : x ≠ 0) (hb : b ≠ 0) : w (b * delta_symbol_half D δ (-x) b - b * delta_symbol_half D δ x b) ≤ w (D b) := by
  rw [← mul_sub, map_mul]
  calc w b * w (delta_symbol_half D δ (-x) b - delta_symbol_half D δ x b) ≤ w b * w (derivative_ratio_valuation_dichotomy_main D b) :=
        mul_le_mul_right (bracket_neg_sub_bound D hδ h2 hx hb) _
    _ = w (D b) := by rw [← map_mul]; unfold derivative_ratio_valuation_dichotomy_main; rw [mul_div_cancel₀ _ hb]

theorem bracket_inverse_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x h : F}
    (hx : x ≠ 0) (hh : h ≠ 0) :
    w (h * delta_symbol_half D δ (-x⁻¹) h + h * delta_symbol_half D δ x (-(h * x))) ≤ max (w (D h)) (w (h * derivative_ratio_valuation_dichotomy_main D x)) := by
  have hxi : x⁻¹ ≠ 0 := inv_ne_zero hx
  have hhx : h * x ≠ 0 := mul_ne_zero hh hx
  set M := max (w (derivative_ratio_valuation_dichotomy_main D h)) (w (derivative_ratio_valuation_dichotomy_main D x)) with hM
  have e1 := (bracket_neg_sub_bound D hδ h2 hxi hh).trans (le_max_left _ (w (derivative_ratio_valuation_dichotomy_main D x)))
  have e2 := (bracket_product_leibniz_bound_derivation_valuation_descent_2 D hδ h2 hx hxi hh).trans (le_max_left _ (w (derivative_ratio_valuation_dichotomy_main D x)))
  have ratio_bilinear_derivation_difference : w (delta_symbol_half D δ (x * x⁻¹) h) ≤ M := by
    rw [mul_inv_cancel₀ hx]; exact (bracket_one_bound D hδ h2 hh).trans (le_max_left _ _)
  have bounded_rational_projection_from_linear_map := (bracket_neg_sub_bound D hδ h2 hhx hx).trans (le_max_right (w (derivative_ratio_valuation_dichotomy_main D h)) _)
  have bounded_height_and_index_main_implication := (bracket_product_leibniz_bound_derivation_valuation_descent_2 D hδ h2 hh hx hx).trans (le_max_right (w (derivative_ratio_valuation_dichotomy_main D h)) _)
  have key : delta_symbol_half D δ (-x⁻¹) h + delta_symbol_half D δ x (-(h * x)) =
      (delta_symbol_half D δ (-x⁻¹) h - delta_symbol_half D δ x⁻¹ h) + delta_symbol_half D δ (x * x⁻¹) h
        + -(delta_symbol_half D δ (x * x⁻¹) h - delta_symbol_half D δ x h - delta_symbol_half D δ x⁻¹ h)
        + -(delta_symbol_half D δ (-(h * x)) x - delta_symbol_half D δ (h * x) x)
        + -(delta_symbol_half D δ (h * x) x - delta_symbol_half D δ h x - delta_symbol_half D δ x x) := by
    rw [bracket_antisymmetric D δ x (-(h * x)), bracket_antisymmetric D δ h x, bracket_diagonal_zero_derivation_valuation_descent]
    ring
  have hs : w (delta_symbol_half D δ (-x⁻¹) h + delta_symbol_half D δ x (-(h * x))) ≤ M := by
    rw [key]
    refine valuation_add_le_max_derivation_valuation_descent
      (valuation_add_le_max_derivation_valuation_descent (valuation_add_le_max_derivation_valuation_descent (valuation_add_le_max_derivation_valuation_descent e1 ratio_bilinear_derivation_difference) ?_) ?_) ?_
    · rw [Valuation.map_neg]; exact e2
    · rw [Valuation.map_neg]; exact bounded_rational_projection_from_linear_map
    · rw [Valuation.map_neg]; exact bounded_height_and_index_main_implication
  rw [← mul_add, map_mul]
  have h_derivative_extension : w (D h) = w h * w (derivative_ratio_valuation_dichotomy_main D h) := by
    rw [← map_mul]; unfold derivative_ratio_valuation_dichotomy_main; rw [mul_div_cancel₀ _ hh]
  rcases le_max_iff.1 hs with hs | hs
  · exact le_max_of_le_left (h_derivative_extension ▸ mul_le_mul_right hs _)
  · exact le_max_of_le_right (by rw [map_mul]; exact mul_le_mul_right hs _)

theorem quadratic_form_expansion_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ q : F → F) (v : Fin 4 → F) (h3 : v 3 ≠ 0) (h1 : v 1 ≠ 0) (height_zero_one_bound : v 0 + v 1 ≠ 0)
    (h1b : 1 + (v 0 + v 1) / v 3 ≠ 0) :
    normalized_cross_term D δ q v * (1 + (v 0 + v 1) / v 3) ^ 2 =
      ((v 0 + v 1) / v 3 * delta_symbol_half D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) ^ 2 +
      (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D ((v 0 + v 1) / v 3) ^ 2 +
        q ((v 0 + v 1) / v 3) * derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) ^ 2 +
        (v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) +
        derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) * D ((v 0 + v 1) / v 3) -
        (v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) ^ 2) := by
  have hb : (v 0 + v 1) / v 3 ≠ 0 := div_ne_zero height_zero_one_bound h3
  unfold normalized_cross_term
  dsimp only
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 h1b)]
  unfold submodule_x
  rw [show derivative_ratio_valuation_dichotomy_main D ((v 0 + v 1) / v 3) = D ((v 0 + v 1) / v 3) / ((v 0 + v 1) / v 3) from rfl]
  field_simp
  ring

theorem valuation_inequality_chain_derivation_valuation_descent {A c β E N Y l n : Γ} (hβ : 0 < β) (h_beta_bound_2 : β < c) (hermitian_matrix_eq : c ≤ A)
    (hl : c * l ^ 7 ≤ E * A) (hn : c ^ 2 * n ^ 7 ≤ N * A ^ 2) (cone_hypothesis : N ≤ E)
    (K1 : E * N * A ^ 4 < c ^ 4 * Y ^ 14) (K2 : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * Y ^ 14) :
    n < Y ∧ β * l < c * Y ∧ β * l ^ 2 < c * Y ^ 2 ∧ l * n < Y ^ 2 := by
  have hc : 0 < c := hβ.trans h_beta_bound_2
  have hA : 0 < A := hc.trans_le hermitian_matrix_eq
  have linear_le_tower : c ^ 2 * l ^ 14 ≤ E ^ 2 * A ^ 2 := by
    calc c ^ 2 * l ^ 14 = (c * l ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
      _ ≤ (E * A) ^ 2 := pow_le_pow_left₀ zero_le hl 2
      _ = E ^ 2 * A ^ 2 := mul_pow _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : c ^ 4 * n ^ 14 < c ^ 4 * Y ^ 14 := by
      calc c ^ 4 * n ^ 14 = (c ^ 2 * n ^ 7) ^ 2 := by simp only [mul_pow, ← pow_mul, Nat.reduceMul]
        _ ≤ (N * A ^ 2) ^ 2 := pow_le_pow_left₀ zero_le hn 2
        _ = N * N * A ^ 4 := by rw [mul_pow, ← pow_mul, sq]
        _ ≤ E * N * A ^ 4 := mul_le_mul_left (mul_le_mul_left cone_hypothesis N) _
        _ < c ^ 4 * Y ^ 14 := K1
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 4)).1 h1)
  · have h1 : c ^ 2 * (β * l) ^ 14 < c ^ 2 * (c * Y) ^ 14 := by
      calc c ^ 2 * (β * l) ^ 14 = β ^ 7 * (β ^ 7 * (c ^ 2 * l ^ 14)) := by
            simp only [mul_pow]
            rw [show β ^ 14 = β ^ 7 * β ^ 7 by rw [← pow_add]]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ β ^ 7 * (β ^ 7 * (E ^ 2 * A ^ 2)) := mul_le_mul_right (mul_le_mul_right linear_le_tower _) _
        _ = β ^ 7 * (β ^ 7 * E ^ 2 * A ^ 2) := by simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < β ^ 7 * (c ^ 9 * Y ^ 14) := mul_lt_mul_of_pos_left K2 (pow_pos hβ 7)
        _ ≤ c ^ 7 * (c ^ 9 * Y ^ 14) :=
            mul_le_mul_left (pow_le_pow_left₀ zero_le h_beta_bound_2.le 7) _
        _ = c ^ 2 * (c * Y) ^ 14 := by
            rw [mul_pow, show c ^ 14 = c ^ 5 * c ^ 9 by rw [← pow_add],
              show c ^ 7 = c ^ 2 * c ^ 5 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 14 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have h1 : c ^ 2 * (β * l ^ 2) ^ 7 < c ^ 2 * (c * Y ^ 2) ^ 7 := by
      calc c ^ 2 * (β * l ^ 2) ^ 7 = β ^ 7 * (c ^ 2 * l ^ 14) := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            simp only [mul_left_comm]
        _ ≤ β ^ 7 * (E ^ 2 * A ^ 2) := mul_le_mul_right linear_le_tower _
        _ = β ^ 7 * E ^ 2 * A ^ 2 := by simp only [mul_comm, mul_assoc]
        _ < c ^ 9 * Y ^ 14 := K2
        _ = c ^ 2 * (c * Y ^ 2) ^ 7 := by
            simp only [mul_pow, ← pow_mul, Nat.reduceMul]
            rw [show c ^ 9 = c ^ 2 * c ^ 7 by rw [← pow_add]]
            simp only [mul_assoc]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 2)).1 h1)
  · have hK : E * N * A ^ 3 < c ^ 3 * Y ^ 14 := by
      have h1 : A * (E * N * A ^ 3) < A * (c ^ 3 * Y ^ 14) := by
        calc A * (E * N * A ^ 3) = E * N * A ^ 4 := by
              rw [show A ^ 4 = A * A ^ 3 by rw [pow_succ']]
              simp only [mul_assoc, mul_left_comm]
          _ < c ^ 4 * Y ^ 14 := K1
          _ = c * (c ^ 3 * Y ^ 14) := by rw [pow_succ']; simp only [mul_assoc]
          _ ≤ A * (c ^ 3 * Y ^ 14) := mul_le_mul_left hermitian_matrix_eq _
      exact (mul_lt_mul_iff_right₀ hA).1 h1
    have h1 : c ^ 3 * (l * n) ^ 7 < c ^ 3 * (Y ^ 2) ^ 7 := by
      calc c ^ 3 * (l * n) ^ 7 = (c * l ^ 7) * (c ^ 2 * n ^ 7) := by
            rw [mul_pow, show c ^ 3 = c * c ^ 2 by rw [pow_succ']]
            simp only [mul_assoc, mul_left_comm]
        _ ≤ (E * A) * (N * A ^ 2) := mul_le_mul' hl hn
        _ = E * N * A ^ 3 := by
            rw [show A ^ 3 = A * A ^ 2 by rw [pow_succ']]
            simp only [mul_comm, mul_assoc, mul_left_comm]
        _ < c ^ 3 * Y ^ 14 := hK
        _ = c ^ 3 * (Y ^ 2) ^ 7 := by rw [← pow_mul]
    exact lt_of_pow_lt_pow_left₀ 7 zero_le ((mul_lt_mul_iff_right₀ (pow_pos hc 3)).1 h1)

theorem main_valuation_bound_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ q : F → F) (hq : q_add_mul_structure w δ q) (v : Fin 4 → F)
    (hsum : v 0 + v 1 + v 2 + v 3 = 0) (kernel_nonzero_3 : ∀ i, v i ≠ 0) (height_zero_one_bound : v 0 + v 1 ≠ 0)
    (h_growth_bound_5 : w (v 0 + v 1) < w (v 3)) (h31 : w (v 3) ≤ w (v 1)) (E N Y : Γ)
    (hl : w (v 1 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) ^ 7) ≤ E * w (v 1) ^ 2)
    (hn : w (v 2 * v 3 * derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) ^ 7) ≤ N * w (v 1) ^ 2) (cone_hypothesis : N ≤ E)
    (K1 : E * N * w (v 1) ^ 4 < w (v 3) ^ 4 * Y ^ 14)
    (K2 : w (v 0 + v 1) ^ 7 * E ^ 2 * w (v 1) ^ 2 < w (v 3) ^ 9 * Y ^ 14) :
    w (D ((v 0 + v 1) / v 3)) < Y ∧ w ((v 0 + v 1) / v 3 * derivative_ratio_valuation_dichotomy_main D (v 1 / v 3)) < Y ∧
    (w ((v 0 + v 1) / v 3 * delta_symbol_half D δ (-v 1 / v 3) ((v 0 + v 1) / v 3)) = Y →
      w (normalized_cross_term D δ q v) = Y ^ 2) := by
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have hA : 0 < w (v 1) := (Valuation.pos_iff w).2 h1
  have hc : 0 < w (v 3) := (Valuation.pos_iff w).2 h3
  have hβ : 0 < w (v 0 + v 1) := (Valuation.pos_iff w).2 height_zero_one_bound
  have exists_lift_with_decomposition : w (v 2) = w (v 3) := by
    rw [show v 2 = -((v 0 + v 1) + v 3) by linear_combination hsum, Valuation.map_neg,
      Valuation.map_add_eq_of_lt_right w h_growth_bound_5]
  have hla : derivative_ratio_valuation_dichotomy_main D (-v 1 / v 3) = derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) := by rw [neg_div, coordinate_projection_neg_eq_self]
  set la := derivative_ratio_valuation_dichotomy_main D (v 1 / v 3) with h_lam_def
  set exponential_growth_bounds_4 := derivative_ratio_valuation_dichotomy_main D (v 2 / v 3) with exp_growth_bounds
  set b := (v 0 + v 1) / v 3 with b_def_3
  have b_ne_zero_x : b ≠ 0 := div_ne_zero height_zero_one_bound h3
  have hwb : w b = w (v 0 + v 1) / w (v 3) := map_div₀ _ _ _
  have h_param_power_bound : D b = -(v 2 / v 3) * exponential_growth_bounds_4 := by
    rw [b_def_3, show (v 0 + v 1) / v 3 = -(v 2 / v 3) - 1 by field_simp; linear_combination hsum,
      map_sub, Derivation.map_neg, Derivation.map_one_eq_zero, exp_growth_bounds]
    unfold derivative_ratio_valuation_dichotomy_main
    field_simp
    ring
  have h_w_deriv_eq : w (D b) = w exponential_growth_bounds_4 := by
    rw [h_param_power_bound, map_mul, Valuation.map_neg, map_div₀, exists_lift_with_decomposition, div_self hc.ne', one_mul]
  have hl' : w (v 3) * w la ^ 7 ≤ E * w (v 1) := by
    have : w (v 1) * (w (v 3) * w la ^ 7) ≤ w (v 1) * (E * w (v 1)) := by
      calc w (v 1) * (w (v 3) * w la ^ 7) = w (v 1 * v 3 * la ^ 7) := by
            rw [map_mul, map_mul, map_pow, mul_assoc]
        _ ≤ E * w (v 1) ^ 2 := hl
        _ = w (v 1) * (E * w (v 1)) := by rw [sq]; simp only [mul_left_comm]
    exact le_of_mul_le_mul_left this hA
  have hn' : w (v 3) ^ 2 * w exponential_growth_bounds_4 ^ 7 ≤ N * w (v 1) ^ 2 := by
    calc w (v 3) ^ 2 * w exponential_growth_bounds_4 ^ 7 = w (v 2 * v 3 * exponential_growth_bounds_4 ^ 7) := by
          rw [map_mul, map_mul, map_pow, exists_lift_with_decomposition, sq]
      _ ≤ N * w (v 1) ^ 2 := hn
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound, choice_K_times_bound_choice_cardinality_bounds_2⟩ := valuation_inequality_chain_derivation_valuation_descent hβ h_growth_bound_5 h31 hl' hn' cone_hypothesis K1 K2
  have hY : 0 < Y := lt_of_le_of_lt zero_le choice_I2_lower_bound
  have h_w_lt_y : w (b * la) < Y := by
    rw [map_mul, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc, mul_comm Y]
    exact choice_alpha_exponential_bound
  refine ⟨h_w_deriv_eq ▸ choice_I2_lower_bound, h_w_lt_y, fun hM => ?_⟩
  have hb1 : w b < 1 := by rw [hwb, div_lt_one₀ hc]; exact h_growth_bound_5
  have h1b : w (1 + b) = 1 := Valuation.map_one_add_of_lt w hb1
  have h_one_add_b_ne_zero_2 : 1 + b ≠ 0 := by
    intro h0; rw [h0, map_zero] at h1b; exact zero_ne_one h1b
  have hex := quadratic_form_expansion_derivation_valuation_descent D δ q v h3 h1 height_zero_one_bound h_one_add_b_ne_zero_2
  rw [← b_def_3, hla] at hex
  have hU : -v 1 / v 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 h1) h3
  have h_bound_plus_kappa : w ((b * delta_symbol_half D δ (-v 1 / v 3) b) ^ 2) = Y ^ 2 := by rw [map_pow, hM]
  have h_le_y_prime : ∀ x y : Γ, x < Y → y ≤ Y → x * y < Y ^ 2 := fun x y hx hy =>
    calc x * y ≤ x * Y := mul_le_mul_right hy _
      _ < Y * Y := mul_lt_mul_of_pos_right hx hY
      _ = Y ^ 2 := (sq Y).symm
  have t1 : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    have tail_in_u : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) ≤ 1 := by
      rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hU) 2)]
      exact hq.bound _
    calc w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2) * w (D b) ^ 2 ≤ w (D b) ^ 2 :=
          mul_le_of_le_one_left zero_le tail_in_u
      _ < Y ^ 2 := pow_lt_pow_left₀ (h_w_deriv_eq ▸ choice_I2_lower_bound) zero_le (by norm_num)
  have t2 : w (q b * la ^ 2) < Y ^ 2 := by
    rw [map_mul, map_pow]
    calc w (q b) * w la ^ 2 ≤ w b ^ 2 * w la ^ 2 := mul_le_mul_left (hq.bound b) _
      _ = w (b * la) ^ 2 := by rw [map_mul, mul_pow]
      _ < Y ^ 2 := pow_lt_pow_left₀ h_w_lt_y zero_le (by norm_num)
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (b * la * D b) < Y ^ 2 := by
    rw [map_mul]; exact h_le_y_prime _ _ h_w_lt_y (h_w_deriv_eq ▸ choice_I2_lower_bound).le
  have norm_of_four_lt_t : w (la * D b) < Y ^ 2 := by
    rw [map_mul, h_w_deriv_eq]; exact choice_K_times_bound_choice_cardinality_bounds_2
  have height_decrease_and_nor_bound_conclusion : w (-(b * la ^ 2)) < Y ^ 2 := by
    rw [Valuation.map_neg, map_mul, map_pow, hwb, div_mul_eq_mul_div, div_lt_iff₀ hc,
      mul_comm _ (w (v 3))]
    exact choice_lower_bound
  have hR : w (q (-v 1 / v 3) / (-v 1 / v 3) ^ 2 * D b ^ 2 + q b * la ^ 2 + b * la * D b +
      la * D b - b * la ^ 2) < Y ^ 2 := by
    rw [sub_eq_add_neg]
    exact Valuation.map_add_lt w (Valuation.map_add_lt w (Valuation.map_add_lt w
      (Valuation.map_add_lt w t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t) height_decrease_and_nor_bound_conclusion
  have h_sum_eq_2 := Valuation.map_add_eq_of_lt_left w (h_bound_plus_kappa.symm ▸ hR)
  rw [← hex, map_mul, map_pow, h1b, one_pow, mul_one, h_bound_plus_kappa] at h_sum_eq_2
  exact h_sum_eq_2

theorem valuation_unit_scaling_derivation_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) {X Y r : F} (h : X = Y * r)
    (hr : w r = 1) : w X = w Y := by
  rw [h, map_mul, hr, mul_one]

theorem valuation_product_power_identity {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (kernel_nonzero_3 : ∀ i, u i ≠ 0) (height_zero_one_bound : w (u 0) = w (u 1)) (h23 : w (u 2) = w (u 3)) (a c' J : F)
    (hac : (a = u 1 ∧ c' = u 3) ∨ (a = u 3 ∧ c' = u 1)) :
    (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 = w c' ^ 4 * w (a * J) ^ 14 := by
  have hr : w ((u 0 / u 1) ^ 2 * (u 2 / u 3) ^ 2) = 1 := by
    rw [map_mul, map_pow, map_pow, map_div₀, map_div₀, height_zero_one_bound, h23,
      div_self ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 1)),
      div_self ((Valuation.ne_zero_iff w).2 (kernel_nonzero_3 3))]
    simp
  have e1 : (w ((∏ i, u i) * J ^ 7) * w a ^ 3) ^ 2 * w a ^ 4 =
      w (((∏ i, u i) * J ^ 7 * a ^ 3) ^ 2 * a ^ 4) := by simp only [map_mul, map_pow]
  have e2 : w c' ^ 4 * w (a * J) ^ 14 = w (c' ^ 4 * (a * J) ^ 14) := by
    simp only [map_mul, map_pow]
  rw [e1, e2]
  refine valuation_unit_scaling_derivation_valuation_descent w ?_ hr
  rw [Fin.prod_univ_four]
  have := kernel_nonzero_3 0
  have := kernel_nonzero_3 1
  have := kernel_nonzero_3 2
  have := kernel_nonzero_3 3
  rcases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> field_simp

theorem mul_lt_of_pow_bound {E N case_bound S T : Γ} (hjs : case_bound ^ 2 * S = T) (hS : 0 < S)
    (h : (E * N) ^ 7 < case_bound ^ 14) : E * N * S < T := by
  have h' : E * N < case_bound ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [← hjs]
  exact mul_lt_mul_of_pos_right h' hS

theorem beta_power_bound {E case_bound x s A β c T : Γ} (hA : 0 < A) (hs : 0 < s) (hβ : β = x * A)
    (hc : c = s * A) (hjs : case_bound ^ 2 * A ^ 4 = c ^ 4 * T)
    (h : (x ^ 7 * E ^ 2 / s ^ 5) ^ 7 < case_bound ^ 14) : β ^ 7 * E ^ 2 * A ^ 2 < c ^ 9 * T := by
  have h' : x ^ 7 * E ^ 2 / s ^ 5 < case_bound ^ 2 :=
    lt_of_pow_lt_pow_left₀ 7 zero_le (by rw [← pow_mul]; exact h)
  rw [div_lt_iff₀ (pow_pos hs 5)] at h'
  have h'' := mul_lt_mul_of_pos_right h' (pow_pos hA 9)
  calc β ^ 7 * E ^ 2 * A ^ 2 = x ^ 7 * E ^ 2 * A ^ 9 := by
        rw [hβ, mul_pow, show A ^ 9 = A ^ 7 * A ^ 2 by rw [← pow_add]]
        simp only [mul_assoc, mul_left_comm]
    _ < case_bound ^ 2 * s ^ 5 * A ^ 9 := h''
    _ = (s * A) ^ 5 * (case_bound ^ 2 * A ^ 4) := by
        rw [mul_pow, show A ^ 9 = A ^ 5 * A ^ 4 by rw [← pow_add]]
        simp only [mul_assoc, mul_comm, mul_left_comm]
    _ = c ^ 9 * T := by
        rw [hjs, ← hc, show c ^ 9 = c ^ 5 * c ^ 4 by rw [← pow_add], mul_assoc]

theorem valuation_power_identity_derivation_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) (P H x0 a J : F) (ha : a ≠ 0)
    (hx : w x0 = w a) (hH : w H = w ((a * J) ^ 2)) :
    w (P ^ 2 * (H / x0) ^ 7 / x0) ^ 7 = (w (P * J ^ 7) * w a ^ 3) ^ 14 := by
  have e : w (P ^ 2 * (H / x0) ^ 7 / x0) = w ((P * J ^ 7 * a ^ 3) ^ 2) := by
    calc w (P ^ 2 * (H / x0) ^ 7 / x0) = w (P ^ 2 * ((a * J) ^ 2 / a) ^ 7 / a) := by
          simp only [map_mul, map_div₀, map_pow, hx, hH]
      _ = w ((P * J ^ 7 * a ^ 3) ^ 2) := by congr 1; field_simp
  rw [e]
  simp only [map_mul, map_pow]
  rw [← pow_mul]

theorem derivation_valuation_contradiction_derivation_valuation_descent (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : witt_congruence_pair D w u) (h_sum_bound_10 : (pair_sup D w u * cross_pair_norm D w u) ^ 7 < total_rank_sum D w δ u)
    (analytic_approx : ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 < total_rank_sum D w δ u) (left_kernel_of_one_minus_eps : min_pair_ratio w u * pair_sup D w u ≤ case_bound D w δ u)
    (hR : total_rank_sum D w δ u = case_bound D w δ u ^ 14) :
    False := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h_9 : (2 : F) ≠ 0 := two_ne_zero
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have kernel_nonzero_3 := hu.ne
  have h_lc_nonzero : u 0 + u 1 ≠ 0 := hu.off 0 1 (by decide)
  have h_off_diag : u 2 + u 3 ≠ 0 := hu.off 2 3 (by decide)
  have sum_negation : u 2 + u 3 = -(u 0 + u 1) := by linear_combination hsum
  have diff_lt_norm_pow : w (u 2 + u 3) = w (u 0 + u 1) := by rw [sum_negation, Valuation.map_neg]
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    rw [show u 0 = (u 0 + u 1) - u 1 by ring]
    exact Valuation.map_sub_eq_of_lt_right w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    rw [show u 2 = (u 2 + u 3) - u 3 by ring]
    exact Valuation.map_sub_eq_of_lt_right w (diff_lt_norm_pow ▸ hN.2.2)
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have hpp : ∀ i j, pp D w u i j ≤ pair_sup D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hjs : case_bound D w δ u = w ((∏ i, u i) * sum_ratio_term D δ u ^ 7) * norm_sup w u ^ 3 := by
    unfold case_bound; simp only [hN, ↓reduceIte]
  rw [hR, hjs] at h_sum_bound_10 analytic_approx
  have cone_hypothesis : cross_pair_norm D w u ≤ pair_sup D w u := hN.1.le
  have hpos : ∀ i, 0 < w (u i) := fun i => (Valuation.pos_iff w).2 (kernel_nonzero_3 i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (u i))
  change norm_sup w u = w (u i) at hi
  have p_j_eq_two_false : norm_sup w u = w (u 1) ∨ norm_sup w u = w (u 3) := by
    fin_cases i
    · left; simpa [height_zero_one_bound] using hi
    · left; simpa using hi
    · right; simpa [h23] using hi
    · right; simpa using hi
  rcases p_j_eq_two_false with hA1 | coeff_map_2
  ·
    have h31 : w (u 3) ≤ w (u 1) := hA1 ▸ hle 3
    have hl : w (u 1 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3) ^ 7) ≤ pair_sup D w u * w (u 1) ^ 2 := by
      have := hpp 1 3
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hn : w (u 2 * u 3 * derivative_ratio_valuation_dichotomy_main D (u 2 / u 3) ^ 7) ≤ cross_pair_norm D w u * w (u 1) ^ 2 := by
      have : pp D w u 2 3 ≤ cross_pair_norm D w u := le_max_right _ _
      unfold pp at this
      rwa [hA1, div_le_iff₀ (pow_pos (hpos 1) 2)] at this
    have hsq := valuation_product_power_identity w u kernel_nonzero_3 height_zero_one_bound h23 (u 1) (u 3) (sum_ratio_term D δ u) (Or.inl ⟨rfl, rfl⟩)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 3) / w (u 1) := by
      unfold min_pair_ratio
      rw [height_zero_one_bound, h23, max_self, max_self, min_eq_right h31, hA1]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, hA1, ← map_div₀, ← map_div₀] at analytic_approx
    rw [hA1] at h_sum_bound_10
    have K1 := mul_lt_of_pow_bound hsq (pow_pos (hpos 1) 4) h_sum_bound_10
    have K2 := beta_power_bound (hpos 1) ((Valuation.pos_iff w).2 (div_ne_zero (kernel_nonzero_3 3) (kernel_nonzero_3 1)))
      (by rw [← map_mul, div_mul_cancel₀ _ (kernel_nonzero_3 1)]) (by rw [← map_mul, div_mul_cancel₀ _ (kernel_nonzero_3 1)])
      hsq analytic_approx
    obtain ⟨h_param_power_bound, -, hfin⟩ := main_valuation_bound_derivation_valuation_descent D w δ q hq u hsum kernel_nonzero_3 h_lc_nonzero hN.2.2 h31 _ _ _ hl hn cone_hypothesis
      K1 K2
    have mv_polynomial_split_var_equiv : u 1 * sum_ratio_term D δ u = (u 0 + u 1) / u 3 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3) := by
      have h1 := kernel_nonzero_3 1
      have h3 := kernel_nonzero_3 3
      unfold sum_ratio_term
      field_simp
    have hmn := bracket_neg_scaled_bound D hδ h_9 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3))
      (div_ne_zero h_lc_nonzero (kernel_nonzero_3 3))
    rw [← neg_div] at hmn
    have hM := Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt hmn (by rw [← mv_polynomial_split_var_equiv]; exact h_param_power_bound))
    rw [← mv_polynomial_split_var_equiv] at hM
    have hH := hfin hM
    have hIs : solution_form D w δ q (u ∘ ⇑(1 : Perm (Fin 4))) (normalized_cross_term D δ q u / u 0) := by
      simp only [Perm.coe_one, Function.comp_id]
      exact Or.inl ⟨hN, rfl⟩
    have ideal_restriction_norm_bound := hL 1 _ hIs
    simp only [Perm.coe_one, Function.comp_id] at ideal_restriction_norm_bound
    unfold valuation_lt_r at ideal_restriction_norm_bound
    rw [valuation_power_identity_derivation_valuation_descent w _ _ _ _ _ (kernel_nonzero_3 1) height_zero_one_bound (by rw [hH, map_pow]), hR, hjs, hA1] at ideal_restriction_norm_bound
    exact lt_irrefl _ ideal_restriction_norm_bound
  ·
    have h13 : w (u 1) ≤ w (u 3) := coeff_map_2 ▸ hle 1
    obtain ⟨σ, h_sigma_exists, hσ1, hσ2, sigma_cube_fixes⟩ : ∃ σ : Perm (Fin 4), σ 0 = 2 ∧ σ 1 = 3 ∧ σ 2 = 0 ∧ σ 3 = 1 :=
      ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide, by decide, by decide⟩
    have cons_le_sum_pairs : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, h_sigma_exists]
    have hv1 : (u ∘ σ) 1 = u 3 := by rw [Function.comp_apply, hσ1]
    have global_presentation_existence_conjecture_trivial : (u ∘ σ) 2 = u 0 := by rw [Function.comp_apply, hσ2]
    have h_projection : (u ∘ σ) 3 = u 1 := by rw [Function.comp_apply, sigma_cube_fixes]
    have hl : w ((u ∘ σ) 1 * (u ∘ σ) 3 * derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 1 / (u ∘ σ) 3) ^ 7) ≤
        pair_sup D w u * w ((u ∘ σ) 1) ^ 2 := by
      have := hpp 3 1
      unfold pp at this
      rwa [hv1, h_projection, coeff_map_2.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq coeff_map_2.symm) 2)]
    have hn : w ((u ∘ σ) 2 * (u ∘ σ) 3 * derivative_ratio_valuation_dichotomy_main D ((u ∘ σ) 2 / (u ∘ σ) 3) ^ 7) ≤
        cross_pair_norm D w u * w ((u ∘ σ) 1) ^ 2 := by
      have : pp D w u 0 1 ≤ cross_pair_norm D w u := le_max_left _ _
      unfold pp at this
      rwa [hv1, global_presentation_existence_conjecture_trivial, h_projection, coeff_map_2.symm, ← div_le_iff₀ (pow_pos (hpos 3 |>.trans_eq coeff_map_2.symm) 2)]
    have hsq := valuation_product_power_identity w u kernel_nonzero_3 height_zero_one_bound h23 (u 3) (u 1) (sum_ratio_term D δ u) (Or.inr ⟨rfl, rfl⟩)
    have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = w (u 1) / w (u 3) := by
      unfold min_pair_ratio
      rw [height_zero_one_bound, h23, max_self, max_self, min_eq_left h13, coeff_map_2]
    rw [eval2_homogeneous_scaling_compatible_embedding_lifting, coeff_map_2, ← map_div₀, ← map_div₀] at analytic_approx
    rw [coeff_map_2] at h_sum_bound_10
    have K1 := mul_lt_of_pow_bound hsq (pow_pos (hpos 3) 4) h_sum_bound_10
    have K2 := beta_power_bound (hpos 3) ((Valuation.pos_iff w).2 (div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)))
      (by rw [← map_mul, div_mul_cancel₀ _ (kernel_nonzero_3 3)]) (by rw [← map_mul, div_mul_cancel₀ _ (kernel_nonzero_3 3)])
      hsq analytic_approx
    obtain ⟨h_param_power_bound, h_w_lt_y, hfin⟩ := main_valuation_bound_derivation_valuation_descent D w δ q hq (u ∘ σ)
      (by rw [cons_le_sum_pairs, hv1, global_presentation_existence_conjecture_trivial, h_projection]; linear_combination hsum) (fun i => kernel_nonzero_3 (σ i))
      (by rw [cons_le_sum_pairs, hv1]; exact h_off_diag) (by rw [cons_le_sum_pairs, hv1, h_projection, diff_lt_norm_pow]; exact hN.2.1)
      (by rw [hv1, h_projection]; exact h13) _ _ _ hl hn cone_hypothesis (by rw [hv1, h_projection]; exact K1)
      (by rw [cons_le_sum_pairs, hv1, h_projection, diff_lt_norm_pow]; exact K2)
    rw [cons_le_sum_pairs, hv1, h_projection, sum_negation] at h_param_power_bound h_w_lt_y hfin
    have h1 := kernel_nonzero_3 1
    have h3 := kernel_nonzero_3 3
    have hx : u 1 / u 3 ≠ 0 := div_ne_zero h1 h3
    have hh : -(u 0 + u 1) / u 1 ≠ 0 := div_ne_zero (neg_ne_zero.2 h_lc_nonzero) h1
    have hmi := bracket_inverse_bound D hδ h_9 hx hh
    have matrix_dim : -(-(u 0 + u 1) / u 1 * (u 1 / u 3)) = (u 0 + u 1) / u 3 := by field_simp
    have nat_equiv_unit_finsupp : -(u 1 / u 3)⁻¹ = -u 3 / u 1 := by rw [inv_div, neg_div]
    have w_eq_val : w (-(u 0 + u 1) / u 1 * derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) =
        w (-(u 0 + u 1) / u 1 * derivative_ratio_valuation_dichotomy_main D (u 3 / u 1)) := by
      rw [derivation_quotient_rule_derivation_valuation_descent D h1 h3, derivation_quotient_rule_derivation_valuation_descent D h3 h1,
        show derivative_ratio_valuation_dichotomy_main D (u 1) - derivative_ratio_valuation_dichotomy_main D (u 3) = -(derivative_ratio_valuation_dichotomy_main D (u 3) - derivative_ratio_valuation_dichotomy_main D (u 1)) by ring, mul_neg,
        Valuation.map_neg]
    rw [matrix_dim, nat_equiv_unit_finsupp, w_eq_val] at hmi
    have mv_polynomial_split_var_equiv : u 3 * sum_ratio_term D δ u = -(-(u 0 + u 1) / u 1 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) := by
      unfold sum_ratio_term
      field_simp
    have hM := Valuation.map_eq_of_sub_lt w (y := -(u 0 + u 1) / u 1 *
        delta_symbol_half D δ (-u 3 / u 1) (-(u 0 + u 1) / u 1))
      (x := -(-(u 0 + u 1) / u 1 * delta_symbol_half D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))
      (by rw [sub_neg_eq_add, ← mv_polynomial_split_var_equiv]; exact lt_of_le_of_lt hmi (max_lt h_param_power_bound h_w_lt_y))
    rw [← mv_polynomial_split_var_equiv] at hM
    have hH := hfin hM
    have h_norm_sup : norm_sup w (u ∘ σ) = norm_sup w u := by
      refine le_antisymm (Finset.sup_le fun i _ => hle (σ i)) ?_
      rw [coeff_map_2, ← hv1]
      exact Finset.le_sup (f := fun i => w ((u ∘ σ) i)) (Finset.mem_univ 1)
    have pp_compose_sigma : ∀ i j, pp D w (u ∘ σ) i j = pp D w u (σ i) (σ j) := by
      intro i j
      unfold pp
      rw [h_norm_sup]
      rfl
    have hep : pair_sup D w u ≤ pair_sup D w (u ∘ σ) := by
      refine Finset.sup_le fun c _ => ?_
      calc pp D w u c.1 c.2 = pp D w (u ∘ σ) (σ.symm c.1) (σ.symm c.2) := by
            rw [pp_compose_sigma, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        _ ≤ pair_sup D w (u ∘ σ) := Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w (u ∘ σ) c.1 c.2)
            (Finset.mem_univ (σ.symm c.1, σ.symm c.2))
    have h_admissible_eq : cross_pair_norm D w (u ∘ σ) = cross_pair_norm D w u := by
      unfold cross_pair_norm
      rw [pp_compose_sigma, pp_compose_sigma, h_sigma_exists, hσ1, hσ2, sigma_cube_fixes, max_comm]
    have norm_times_unit : witt_congruence_pair D w (u ∘ σ) := by
      refine ⟨h_admissible_eq ▸ lt_of_lt_of_le hN.1 hep, ?_, ?_⟩
      · rw [cons_le_sum_pairs, hv1, diff_lt_norm_pow]; exact diff_lt_norm_pow ▸ hN.2.2
      · rw [cons_le_sum_pairs, hv1, h_projection, diff_lt_norm_pow]; exact hN.2.1
    have ideal_restriction_norm_bound := hL σ _ (Or.inl ⟨norm_times_unit, rfl⟩)
    unfold valuation_lt_r at ideal_restriction_norm_bound
    have H_product_rule : ∏ i, (u ∘ σ) i = ∏ i, u i := Equiv.prod_comp σ u
    rw [H_product_rule, cons_le_sum_pairs, valuation_power_identity_derivation_valuation_descent w _ _ _ _ _ h3 h23 (by rw [hH, map_pow]), hR, hjs, coeff_map_2] at ideal_restriction_norm_bound
    exact lt_irrefl _ ideal_restriction_norm_bound

theorem delta_one_neg_one_bound {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) : w (δ 1) ≤ w 2 ∧ w (δ (-1)) ≤ w 2 := by
  have h0 : δ 0 = 0 := by
    have := hδ.add 0 0
    simpa using this
  have h1 : w (δ 1) ≤ w 2 := by
    have := hδ.mul 1 1
    simpa using this
  refine ⟨h1, ?_⟩
  have := hδ.add 1 (-1)
  simp only [add_neg_cancel, h0, zero_sub, Nat.cast_ofNat, map_one, Valuation.map_neg] at this
  rw [show -δ 1 - δ (-1) = -(δ 1 + δ (-1)) by ring, Valuation.map_neg, max_self,
    mul_one] at this
  calc w (δ (-1)) = w ((δ 1 + δ (-1)) - δ 1) := by ring_nf
    _ ≤ max (w (δ 1 + δ (-1))) (w (δ 1)) := Valuation.map_sub w _ _
    _ ≤ w 2 := max_le this h1

theorem bracket_antisymmetry_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) : delta_symbol_half D δ h g = - delta_symbol_half D δ g h := by
  unfold delta_symbol_half symbol; ring

theorem bracket_self_zero_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g : F) : delta_symbol_half D δ g g = 0 := by
  unfold delta_symbol_half symbol; ring

theorem bracket_product_leibniz_bound_derivation_valuation_descent_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {g g' h : F}
    (hg : g ≠ 0) (hg' : g' ≠ 0) (hh : h ≠ 0) :
    w (delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have e : delta_symbol_half D δ (g * g') h - delta_symbol_half D δ g h - delta_symbol_half D δ g' h =
      (δ (g * g') - g * δ g' - g' * δ g) / (g * g') * derivative_ratio_valuation_dichotomy_main D h / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hm := hδ.mul g g'
  have exists_lift_with_decomposition : 0 < w 2 := (Valuation.pos_iff w).2 h2
  have hgg : 0 < w (g * g') := (Valuation.pos_iff w).2 (mul_ne_zero hg hg')
  rw [e, map_div₀, map_mul, map_div₀, div_le_iff₀ exists_lift_with_decomposition]
  have h' : w (δ (g * g') - g * δ g' - g' * δ g) / w (g * g') ≤ w 2 := by
    rw [div_le_iff₀ hgg, map_mul]; simpa using hm
  calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) := mul_le_mul_left h' _
    _ = _ := mul_comm _ _

theorem bracket_constant_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (h2 : (2 : F) ≠ 0) {c h : F} (hc : D c = 0) (hc1 : w c = 1)
    (h_local_choice : w (δ c) ≤ w 2) (hh : h ≠ 0) : w (delta_symbol_half D δ c h) ≤ w (derivative_ratio_valuation_dichotomy_main D h) := by
  have hc0 : c ≠ 0 := fun e => by simp [e] at hc1
  have e : delta_symbol_half D δ c h = δ c / c * derivative_ratio_valuation_dichotomy_main D h / 2 := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main; rw [hc]; field_simp; ring
  have exists_lift_with_decomposition : 0 < w 2 := (Valuation.pos_iff w).2 h2
  rw [e, map_div₀, map_mul, map_div₀, hc1, div_one, div_le_iff₀ exists_lift_with_decomposition]
  calc _ ≤ w 2 * w (derivative_ratio_valuation_dichotomy_main D h) := mul_le_mul_left h_local_choice _
    _ = _ := mul_comm _ _

theorem valuation_sum_bound_derivation_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) {M : Γ} {x y z t : F}
    (hx : w x ≤ M) (hy : w y ≤ M) (hz : w z ≤ M) (ht : w t ≤ M) : w (x + y - (z + t)) ≤ M :=
  le_trans (Valuation.map_sub w _ _) (max_le (le_trans (Valuation.map_add w _ _) (max_le hx hy))
    (le_trans (Valuation.map_add w _ _) (max_le hz ht)))

theorem neg_invariant_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) : derivative_ratio_valuation_dichotomy_main D (-g) = derivative_ratio_valuation_dichotomy_main D g := by
  unfold derivative_ratio_valuation_dichotomy_main; rw [map_neg, neg_div_neg_eq]

theorem inverse_invariant {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) {g : F} (hg : g ≠ 0) : w (derivative_ratio_valuation_dichotomy_main D g⁻¹) = w (derivative_ratio_valuation_dichotomy_main D g) := by
  have : derivative_ratio_valuation_dichotomy_main D g⁻¹ = - derivative_ratio_valuation_dichotomy_main D g := by
    unfold derivative_ratio_valuation_dichotomy_main; rw [Derivation.leibniz_inv, smul_eq_mul]; field_simp
  rw [this, Valuation.map_neg]

theorem bracket_neg_bilinear_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (delta_symbol_half D δ (-a) (-b) - delta_symbol_half D δ a b) ≤ max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b)) := by
  have hd := delta_one_neg_one_bound hδ
  have e1 := bracket_product_leibniz_bound_derivation_valuation_descent_3 D hδ h2 (g := -1) (g' := a) (h := -b) (by norm_num) ha
    (neg_ne_zero.2 hb)
  have e2 := bracket_product_leibniz_bound_derivation_valuation_descent_3 D hδ h2 (g := -1) (g' := b) (h := a) (by norm_num) hb ha
  have c1 := bracket_constant_bound D h2 (c := -1) (h := -b) (by simp) (by simp) hd.2
    (neg_ne_zero.2 hb)
  have c2 := bracket_constant_bound D h2 (c := -1) (h := a) (by simp) (by simp) hd.2 ha
  rw [neg_invariant_derivation_valuation_descent] at e1 c1
  rw [neg_one_mul] at e1 e2
  have s1 := bracket_antisymmetry_derivation_valuation_descent D δ (-b) a
  have s2 := bracket_antisymmetry_derivation_valuation_descent D δ a b
  have e : delta_symbol_half D δ (-a) (-b) - delta_symbol_half D δ a b =
      (delta_symbol_half D δ (-a) (-b) - delta_symbol_half D δ (-1) (-b) - delta_symbol_half D δ a (-b)) + delta_symbol_half D δ (-1) (-b) -
        ((delta_symbol_half D δ (-b) a - delta_symbol_half D δ (-1) a - delta_symbol_half D δ b a) + delta_symbol_half D δ (-1) a) := by
    linear_combination s1 - s2
  rw [e]
  exact valuation_sum_bound_derivation_valuation_descent w (e1.trans (le_max_right _ _)) (c1.trans (le_max_right _ _))
    (e2.trans (le_max_left _ _)) (c2.trans (le_max_left _ _))

theorem bracket_inverse_product_bound_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    w (delta_symbol_half D δ b⁻¹ (a * b⁻¹) - delta_symbol_half D δ a b) ≤ max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b)) := by
  have hd := delta_one_neg_one_bound hδ
  have main_hypothesis_chain_two_unconditional : b⁻¹ ≠ 0 := inv_ne_zero hb
  have ratio_bilinear_derivation_difference := bracket_product_leibniz_bound_derivation_valuation_descent_3 D hδ h2 (g := a) (g' := b⁻¹) (h := b⁻¹) ha main_hypothesis_chain_two_unconditional main_hypothesis_chain_two_unconditional
  have bounded_rational_projection_from_linear_map := bracket_product_leibniz_bound_derivation_valuation_descent_3 D hδ h2 (g := b) (g' := b⁻¹) (h := a) hb main_hypothesis_chain_two_unconditional ha
  have c := bracket_constant_bound D h2 (c := 1) (h := a) (by simp) (by simp) hd.1 ha
  rw [inverse_invariant D w hb] at ratio_bilinear_derivation_difference
  rw [mul_inv_cancel₀ hb] at bounded_rational_projection_from_linear_map
  have main_theorem_chain_2_main_implication_chains := bracket_antisymmetry_derivation_valuation_descent D δ (a * b⁻¹) b⁻¹
  have main_theorem_chain_3_main_implication_chains := bracket_antisymmetry_derivation_valuation_descent D δ b⁻¹ a
  have hypotheses_implication_chain := bracket_antisymmetry_derivation_valuation_descent D δ a b
  have z := bracket_self_zero_derivation_valuation_descent D δ b⁻¹
  have e : delta_symbol_half D δ b⁻¹ (a * b⁻¹) - delta_symbol_half D δ a b = delta_symbol_half D δ 1 a + 0 -
      ((delta_symbol_half D δ (a * b⁻¹) b⁻¹ - delta_symbol_half D δ a b⁻¹ - delta_symbol_half D δ b⁻¹ b⁻¹) +
        (delta_symbol_half D δ 1 a - delta_symbol_half D δ b a - delta_symbol_half D δ b⁻¹ a)) := by
    linear_combination main_theorem_chain_2_main_implication_chains - main_theorem_chain_3_main_implication_chains - z - hypotheses_implication_chain
  rw [e]
  exact valuation_sum_bound_derivation_valuation_descent w (c.trans (le_max_left _ _)) (by simp)
    (ratio_bilinear_derivation_difference.trans (le_max_right _ _)) (bounded_rational_projection_from_linear_map.trans (le_max_left _ _))

theorem square_identity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ q : F → F} (hq : q_add_mul_structure w δ q) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : max (w (derivative_ratio_valuation_dichotomy_main D g)) (w (derivative_ratio_valuation_dichotomy_main D h)) < w (delta_symbol_half D δ g h)) :
    w (submodule_x D δ q g h) = w (delta_symbol_half D δ g h) ^ 2 := by
  have denominator_exists : w (q g / g ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hg) 2)]
    exact hq.bound g
  have h_choose_q : w (q h / h ^ 2) ≤ 1 := by
    rw [map_div₀, map_pow, div_le_one₀ (pow_pos ((Valuation.pos_iff w).2 hh) 2)]
    exact hq.bound h
  have hY : w (q g / g ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 + q h / h ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 + derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h) <
      w (delta_symbol_half D δ g h ^ 2) := by
    rw [map_pow]
    refine lt_of_le_of_lt ?_ (pow_lt_pow_left₀ hlt zero_le two_ne_zero)
    refine le_trans (Valuation.map_add w _ _)
      (max_le (le_trans (Valuation.map_add w _ _) (max_le ?_ ?_)) ?_)
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D h) ^ 2 := mul_le_mul_left denominator_exists _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 2
    · rw [map_mul, map_pow]
      calc _ ≤ 1 * w (derivative_ratio_valuation_dichotomy_main D g) ^ 2 := mul_le_mul_left h_choose_q _
        _ ≤ _ := by rw [one_mul]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 2
    · rw [map_mul, sq]; exact mul_le_mul' (le_max_left _ _) (le_max_right _ _)
  have eval_shifted : submodule_x D δ q g h = delta_symbol_half D δ g h ^ 2 +
      (q g / g ^ 2 * derivative_ratio_valuation_dichotomy_main D h ^ 2 + q h / h ^ 2 * derivative_ratio_valuation_dichotomy_main D g ^ 2 + derivative_ratio_valuation_dichotomy_main D g * derivative_ratio_valuation_dichotomy_main D h) := by
    unfold submodule_x; ring
  rw [eval_shifted, Valuation.map_add_eq_of_lt_left w hY, map_pow]

theorem permutation_invariant_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (σ : Perm (Fin 4)) : sub_equiv_inductive D (u ∘ σ) where
  eq := by simpa using (Equiv.sum_comp σ u).trans hu.eq
  ne i := hu.ne (σ i)
  off i j hij := hu.off (σ i) (σ j) (σ.injective.ne hij)
  coprime_quadruple_derivative_nonzero := by
    obtain ⟨i, j, h⟩ := hu.coprime_quadruple_derivative_nonzero
    exact ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem norm_invariant_under_permutation_derivation_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F)
    (σ : Perm (Fin 4)) : norm_sup w (u ∘ σ) = norm_sup w u := by
  unfold norm_sup
  exact le_antisymm
    (Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ (σ i)))
    (Finset.sup_le fun i _ => by
      simpa using Finset.le_sup (f := fun j => w ((u ∘ σ) j)) (Finset.mem_univ (σ.symm i)))

theorem strict_inequality_x_lt_y {A P Q s e p J X Y : Γ} (hA : 0 < A) (left_kernel_of_one_minus_eps : s * e < J)
    (conjecture_main_2 : J * A ^ 4 = A * A * (P * Q) * Y ^ 7) (hs : Q ≤ s * A) (hp : p * A ^ 2 = P * A * X ^ 7)
    (hpe : p ≤ e) : X < Y := by
  by_contra h
  have h1 : J * A ^ 4 ≤ s * e * A ^ 4 := calc
    J * A ^ 4 = A * A * (P * Q) * Y ^ 7 := conjecture_main_2
    _ ≤ A * A * (P * Q) * X ^ 7 := mul_le_mul_right (pow_le_pow_left₀ zero_le (not_lt.1 h) 7) _
    _ = Q * (P * A * X ^ 7) * A := by ac_rfl
    _ = Q * (p * A ^ 2) * A := by rw [hp]
    _ ≤ s * A * (p * A ^ 2) * A := mul_le_mul_left (mul_le_mul_left hs _) _
    _ = s * p * A ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    _ ≤ s * e * A ^ 4 := mul_le_mul_left (mul_le_mul_right hpe _) _
  exact absurd (mul_lt_mul_of_pos_right left_kernel_of_one_minus_eps (pow_pos hA 4)) (not_lt.2 h1)

theorem derivation_valuation_max_attained {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : sub_equiv_inductive D u)
    (hV : max (w (u 0)) (w (u 1)) < norm_sup w u) : w (u 2) = norm_sup w u ∧ w (u 3) = norm_sup w u := by
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  have hb : w (u 2 + u 3) < norm_sup w u := by
    rw [hs, Valuation.map_neg]; exact lt_of_le_of_lt (Valuation.map_add w _ _) hV
  have le : ∀ i, w (u i) ≤ norm_sup w u := fun i => Finset.le_sup (f := fun i => w (u i))
    (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  change norm_sup w u = w (u i) at hi
  have h_j_lower_bound : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> simp
  rcases h_j_lower_bound with rfl | rfl | rfl | rfl
  · exact absurd hV (not_lt.2 (hi ▸ le_max_left _ _))
  · exact absurd hV (not_lt.2 (hi ▸ le_max_right _ _))
  · refine ⟨hi.symm, le_antisymm (le 3) (not_lt.1 fun h3 => ?_)⟩
    rw [Valuation.map_add_eq_of_lt_left w (hi ▸ h3), ← hi] at hb
    exact lt_irrefl _ hb
  · refine ⟨le_antisymm (le 2) (not_lt.1 fun h2 => ?_), hi.symm⟩
    rw [Valuation.map_add_eq_of_lt_right w (hi ▸ h2), ← hi] at hb
    exact lt_irrefl _ hb

theorem contradiction_from_valuation_bounds_case1 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) (hV : max (w (u 0)) (w (u 1)) < norm_sup w u)
    (hbe : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u < 1) (h_sum_bound_10 : (pair_sup D w u * cross_pair_norm D w u) ^ 7 < total_rank_sum D w δ u)
    (left_kernel_of_one_minus_eps : min_pair_ratio w u * pair_sup D w u < case_bound D w δ u) (hR : total_rank_sum D w δ u = case_bound D w δ u ^ 14) :
    False := by
  have h_9 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero ((algebraMap K F).injective (by rw [map_ofNat, h, map_zero]))
  have h_num_ne_zero : 0 < norm_sup w u := lt_of_le_of_lt zero_le hV
  obtain ⟨hu2, hu3⟩ := derivation_valuation_max_attained w hu hV
  have kernel_nonzero_3 : ∀ i, u i ≠ 0 := hu.ne
  have h_div_power_coeff_eq : min_pair_ratio w u * norm_sup w u = max (w (u 0)) (w (u 1)) := by
    unfold min_pair_ratio; rw [hu2, hu3, max_self, min_eq_left hV.le, div_mul_cancel₀ _ h_num_ne_zero.ne']
  have hs : u 2 + u 3 = -(u 0 + u 1) := by
    have := hu.eq
    simp only [Fin.sum_univ_four] at this
    linear_combination this
  set a := u 0 / u 3 with a_norm_sq
  set b := u 1 / u 3 with b_def_2
  have ha : a ≠ 0 := div_ne_zero (kernel_nonzero_3 0) (kernel_nonzero_3 3)
  have hb : b ≠ 0 := div_ne_zero (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have h_delta_pow_succ : u 3 / u 1 = b⁻¹ := by rw [b_def_2, inv_div]
  have h_upper_unipotent_apply : u 0 / u 1 = a * b⁻¹ := by
    rw [a_norm_sq, b_def_2, inv_div, div_mul_div_comm, mul_comm (u 3) (u 1),
      mul_div_mul_right _ _ (kernel_nonzero_3 3)]
  set Y := w (delta_symbol_half D δ b⁻¹ (a * b⁻¹)) with hY
  have hjs : case_bound D w δ u * norm_sup w u ^ 4 = norm_sup w u * norm_sup w u * (w (u 0) * w (u 1)) * Y ^ 7 := by
    have hnx : norm_sup w (swap_last_two u) = norm_sup w u := by
      refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
      · fin_cases i <;> simp [swap_last_two] <;>
          exact Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ _)
      · calc norm_sup w u = w (swap_last_two u 0) := by simp [swap_last_two, hu2]
          _ ≤ _ := Finset.le_sup (f := fun i      => w (swap_last_two u i)) (Finset.mem_univ 0)
    unfold case_bound
    rw [if_neg hN, if_neg (ne_of_lt (lt_of_le_of_lt (le_max_left _ _) hV))]
    unfold product_weight
    rw [hnx, div_mul_cancel₀ _ (pow_ne_zero 4 h_num_ne_zero.ne')]
    have c0 : swap_last_two u 0 = u 2 := rfl
    have c1 : swap_last_two u 1 = u 3 := rfl
    have c2 : swap_last_two u 2 = u 0 := rfl
    have matrix_divisibility_implies_subspace_preservation : swap_last_two u 3 = u 1 := rfl
    rw [Fin.prod_univ_four, c0, c1, c2, matrix_divisibility_implies_subspace_preservation, h_delta_pow_succ, h_upper_unipotent_apply, map_mul, map_pow, map_mul, map_mul,
      map_mul, hu2, hu3]
    ac_rfl
  have h_analytic_at : w (derivative_ratio_valuation_dichotomy_main D a) < Y := by
    refine strict_inequality_x_lt_y h_num_ne_zero left_kernel_of_one_minus_eps hjs (by rw [h_div_power_coeff_eq]; exact le_max_right _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (0, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_num_ne_zero.ne'), map_mul, map_mul, map_pow, hu3]
  have h_witness_32 : w (derivative_ratio_valuation_dichotomy_main D b) < Y := by
    have h_j_eq_s : case_bound D w δ u * norm_sup w u ^ 4 = norm_sup w u * norm_sup w u * (w (u 1) * w (u 0)) * Y ^ 7 := by
      rw [hjs, mul_comm (w (u 0))]
    refine strict_inequality_x_lt_y h_num_ne_zero left_kernel_of_one_minus_eps h_j_eq_s (by rw [h_div_power_coeff_eq]; exact le_max_left _ _) ?_
      (Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (1, 3)))
    unfold pp
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 h_num_ne_zero.ne'), map_mul, map_mul, map_pow, hu3]
  have hM : max (w (derivative_ratio_valuation_dichotomy_main D a)) (w (derivative_ratio_valuation_dichotomy_main D b)) < Y := max_lt h_analytic_at h_witness_32
  have hab : w (delta_symbol_half D δ a b) = Y := by
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [Valuation.map_sub_swap]
    exact lt_of_le_of_lt (bracket_inverse_product_bound_derivation_valuation_descent D hδ h_9 ha hb) hM
  have hnab : w (delta_symbol_half D δ (-a) (-b)) = Y := by
    rw [← hab]
    refine Valuation.map_eq_of_sub_lt w ?_
    rw [hab]
    exact lt_of_le_of_lt (bracket_neg_bilinear_bound D hδ h_9 ha hb) hM
  have group_convolution_form : w (submodule_x D δ q (-a) (-b)) = Y ^ 2 := by
    rw [square_identity D hq (neg_ne_zero.2 ha) (neg_ne_zero.2 hb), hnab]
    rw [neg_invariant_derivation_valuation_descent, neg_invariant_derivation_valuation_descent, hnab]
    exact hM
  let σ : Perm (Fin 4) := swap 0 1 * swap 0 2
  have hs0 : σ 0 = 2 := by decide
  have hs1 : σ 1 = 0 := by decide
  have pfaffian_as_determinant_of_submatrix : σ 2 = 1 := by decide
  have h_unit_valuation : σ 3 = 3 := by decide
  have cons_le_sum_pairs : (u ∘ σ) 0 = u 2 := by rw [Function.comp_apply, hs0]
  have hv1 : (u ∘ σ) 1 = u 0 := by rw [Function.comp_apply, hs1]
  have global_presentation_existence_conjecture_trivial : (u ∘ σ) 2 = u 1 := by rw [Function.comp_apply, pfaffian_as_determinant_of_submatrix]
  have h_projection : (u ∘ σ) 3 = u 3 := by rw [Function.comp_apply, h_unit_valuation]
  have integrality_under_hasse_derivative_property := permutation_invariant_derivation_valuation_descent hu σ
  have h_norm_sup : norm_sup w (u ∘ σ) = norm_sup w u := norm_invariant_under_permutation_derivation_valuation_descent w u σ
  have hnot : ∀ v' : Fin 4 → F, sub_equiv_inductive D v' → w (v' 0 + v' 1) = norm_sup w v' → ¬ witt_congruence_pair D w v' := by
    intro v' hv' he hN'
    have hpos : 0 < norm_sup w v' := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hv'.ne 0))
      (Finset.le_sup (f := fun i => w (v' i)) (Finset.mem_univ 0))
    have key := valuation_seventh_power_inequality D w v' hv'
    rw [he] at key
    exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hN'.1 (pow_pos hpos 7)))
  have box_extension_bound : ∀ i, ¬ witt_congruence_pair D w (good_tuple_drop i (u ∘ σ)) := by
    intro i
    have h_solution_exists : sub_equiv_inductive D (good_tuple_drop i (u ∘ σ)) := permutation_invariant_derivation_valuation_descent integrality_under_hasse_derivative_property _
    have hnt : norm_sup w (good_tuple_drop i (u ∘ σ)) = norm_sup w u := by unfold good_tuple_drop; rw [norm_invariant_under_permutation_derivation_valuation_descent, h_norm_sup]
    fin_cases i
    · refine hnot _ h_solution_exists ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 1) = norm_sup w u
      rw [cons_le_sum_pairs, hv1]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_left _ _) hV)).trans hu2
    · refine hnot _ h_solution_exists ?_
      rw [hnt]
      show w ((u ∘ σ) 0 + (u ∘ σ) 2) = norm_sup w u
      rw [cons_le_sum_pairs, global_presentation_existence_conjecture_trivial]
      exact (Valuation.map_add_eq_of_lt_left w
        (by rw [hu2]; exact lt_of_le_of_lt (le_max_right _ _) hV)).trans hu2
    · intro hN'
      have h3 := hN'.2.2
      change w ((u ∘ σ) 0 + (u ∘ σ) 3) < w ((u ∘ σ) 1) at h3
      rw [cons_le_sum_pairs, h_projection, hv1, hs, Valuation.map_neg, hbe, h_div_power_coeff_eq] at h3
      exact absurd h3 (not_lt.2 (le_max_left _ _))
  have hIs : solution_form D w δ q (u ∘ σ) (specific_cross_term D δ q (u ∘ σ) / (u ∘ σ) 0) :=
    Or.inr ⟨box_extension_bound, Or.inl ⟨by rw [h_norm_sup, cons_le_sum_pairs, hu2], rfl⟩⟩
  have ideal_restriction_norm_bound := hL σ _ hIs
  have h_shifted_eval : specific_cross_term D δ q (u ∘ σ) = submodule_x D δ q (-a) (-b) := by
    unfold specific_cross_term; rw [hv1, global_presentation_existence_conjecture_trivial, h_projection, neg_div, neg_div]
  refine absurd ideal_restriction_norm_bound (not_lt.2 ?_)
  rw [hR]
  unfold valuation_lt_r
  rw [h_shifted_eval, Fin.prod_univ_four, cons_le_sum_pairs, hv1, global_presentation_existence_conjecture_trivial, h_projection]
  rw [map_div₀, map_mul, map_pow, map_pow, map_div₀, group_convolution_form, map_mul, map_mul, map_mul, hu2, hu3]
  have key : (norm_sup w u * w (u 0) * w (u 1) * norm_sup w u) ^ 2 * (Y ^ 2 / norm_sup w u) ^ 7 / norm_sup w u =
      case_bound D w δ u ^ 2 := by
    have z_sub_x_ne_zero : norm_sup w u ^ 8 ≠ 0 := pow_ne_zero 8 h_num_ne_zero.ne'
    apply mul_right_cancel₀ z_sub_x_ne_zero
    rw [div_pow, ← mul_div_assoc, div_div, show norm_sup w u ^ 7 * norm_sup w u = norm_sup w u ^ 8 by
      rw [← pow_succ], div_mul_cancel₀ _ z_sub_x_ne_zero, show case_bound D w δ u ^ 2 * norm_sup w u ^ 8 =
      (case_bound D w δ u * norm_sup w u ^ 4) ^ 2 by rw [mul_pow, ← pow_mul], hjs]
    simp only [mul_pow, ← pow_mul]
    rw [Nat.mul_comm 2 7]
    ac_rfl
  rw [key, ← pow_mul]

theorem delta_neg_add_le_val_two_times_val {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hδ : approximation_sequence 2 w δ) (x : F) : w (δ (-x) + δ x) ≤ w 2 * w x := by
  have h0 : δ 0 = 0 := by
    have h := hδ.add 0 0
    simp only [add_zero, map_zero, max_self, mul_zero] at h
    have : δ 0 - δ 0 - δ 0 = 0 := (Valuation.zero_iff w).1 (le_antisymm h zero_le)
    linear_combination -this
  have h := hδ.add x (-x)
  rw [add_neg_cancel, h0, Valuation.map_neg, max_self] at h
  have e : δ (-x) + δ x = -(0 - δ x - δ (-x)) := by ring
  rw [e, Valuation.map_neg]
  exact h

theorem antisymmetry_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {w : Valuation F Γ} {δ : F → F} (hδ : approximation_sequence 2 w δ) (h2 : (2 : F) ≠ 0) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    w (delta_symbol_half D δ (-x) (-y) - delta_symbol_half D δ x y) ≤ max (w (derivative_ratio_valuation_dichotomy_main D x)) (w (derivative_ratio_valuation_dichotomy_main D y)) := by
  have key : delta_symbol_half D δ (-x) (-y) - delta_symbol_half D δ x y =
      (δ (-y) + δ y) / (2 * y) * derivative_ratio_valuation_dichotomy_main D x - (δ (-x) + δ x) / (2 * x) * derivative_ratio_valuation_dichotomy_main D y := by
    unfold delta_symbol_half symbol derivative_ratio_valuation_dichotomy_main
    simp only [map_neg]
    field_simp
    ring
  have hb : ∀ z : F, z ≠ 0 → w ((δ (-z) + δ z) / (2 * z)) ≤ 1 := by
    intro z hz
    have hp : 0 < w (2 * z) := (Valuation.pos_iff w).2 (mul_ne_zero h2 hz)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_mul]
    exact delta_neg_add_le_val_two_times_val hδ z
  rw [key]
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb y hy)) (le_max_left _ _)
  · rw [Valuation.map_mul]
    exact le_trans (mul_le_of_le_one_left' (hb x hx)) (le_max_right _ _)

theorem multiplicative_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : derivative_ratio_valuation_dichotomy_main D (x * y) = derivative_ratio_valuation_dichotomy_main D x + derivative_ratio_valuation_dichotomy_main D y := by
  unfold derivative_ratio_valuation_dichotomy_main
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem contradiction_from_valuation_bounds_case2 (hA : polynomial_data_structure) (hS : nonzero_symmetric_valuation) (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F) (hu : sub_equiv_inductive D u) (w : Valuation F Γ) (δ q : F → F)
    (h2 : w 2 < 1) (hδ : approximation_sequence 2 w δ) (hq : q_add_mul_structure w δ q) (hL : main_arithmetic_geometry_results D w δ q u)
    (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) (hV : max (w (u 2)) (w (u 3)) < norm_sup w u)
    (hbe : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u) (eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u < 1) (h_sum_bound_10 : (pair_sup D w u * cross_pair_norm D w u) ^ 7 < total_rank_sum D w δ u)
    (left_kernel_of_one_minus_eps : min_pair_ratio w u * pair_sup D w u < case_bound D w δ u) (hR : total_rank_sum D w δ u = case_bound D w δ u ^ 14) :
    False := by
  have hs : u 0 + u 1 + u 2 + u 3 = 0 := by simpa [Fin.sum_univ_four] using hu.eq
  have hle : ∀ i, w (u i) ≤ norm_sup w u := fun i =>
    Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
  have h_pow_pos_3 : w (u 2) < norm_sup w u := lt_of_le_of_lt (le_max_left _ _) hV
  have h_exp_le_pow : w (u 3) < norm_sup w u := lt_of_le_of_lt (le_max_right _ _) hV
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (u i))
  have h_compat : norm_sup w u = w (u i) := hi
  have h0 : w (u 0) = norm_sup w u := by
    refine le_antisymm (hle 0) (not_lt.1 fun h => ?_)
    have h1 : w (u 1) < norm_sup w u := by
      have e : u 1 = -(u 0 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_pow_pos_3) h_exp_le_pow
    have : w (u i) < norm_sup w u := by
      fin_cases i
      · exact h
      · exact h1
      · exact h_pow_pos_3
      · exact h_exp_le_pow
    exact (ne_of_lt this) h_compat.symm
  have h1 : w (u 1) = norm_sup w u := by
    refine le_antisymm (hle 1) (not_lt.1 fun h => ?_)
    have k_nonneg : w (u 0) < norm_sup w u := by
      have e : u 0 = -(u 1 + u 2 + u 3) := by linear_combination hs
      rw [e, Valuation.map_neg]
      exact Valuation.map_add_lt w (Valuation.map_add_lt w h h_pow_pos_3) h_exp_le_pow
    exact absurd h0 (ne_of_lt k_nonneg)
  have aeval_cone_gen_resultant : ∀ j, ¬ witt_congruence_pair D w (good_tuple_drop j u) := by
    intro j hj
    have h2' := hj.2.1
    fin_cases j
    · exact hN (by simpa [good_tuple_drop] using hj)
    · simp [good_tuple_drop, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_pow_pos_3)] at h2'
      exact absurd (lt_trans h2' h_pow_pos_3) (by rw [h0]; exact lt_irrefl _)
    · simp [good_tuple_drop, Equiv.swap_apply_of_ne_of_ne] at h2'
      rw [Valuation.map_add_eq_of_lt_left w (h0 ▸ h_exp_le_pow)] at h2'
      exact absurd (lt_trans h2' h_exp_le_pow) (by rw [h0]; exact lt_irrefl _)
  have hjs : case_bound D w δ u = product_weight D w δ u := by
    simp only [case_bound, hN, h0, ↓reduceIte]
  have hA : 0 < norm_sup w u := lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (hle 0)
  have h_poly_coeff_nonneg : norm_sup w u ≠ 0 := hA.ne'
  set m := max (w (u 2)) (w (u 3)) with hm
  have between_points_inequality : 0 < w (u 2) := (Valuation.pos_iff w).2 (hu.ne 2)
  have weight_vector_root_height_bounds_3_3 : 0 < w (u 3) := (Valuation.pos_iff w).2 (hu.ne 3)
  have hm0 : 0 < m := lt_of_lt_of_le between_points_inequality (le_max_left _ _)
  have injection_witness : min_pair_ratio w u = m / norm_sup w u := by
    unfold min_pair_ratio; rw [h0, h1, max_self, min_eq_right hV.le]
  have hjk : product_weight D w δ u =
      w (u 2) * w (u 3) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 / norm_sup w u ^ 2 := by
    unfold product_weight
    rw [Fin.prod_univ_four, Valuation.map_mul, Valuation.map_mul, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, h0, h1]
    field_simp
  have hpp : ∀ i j, pp D w u i j ≤ pair_sup D w u := fun i j =>
    Finset.le_sup (f := fun c : Fin 4 × Fin 4 => pp D w u c.1 c.2) (Finset.mem_univ (i, j))
  have hJ' : min_pair_ratio w u * pair_sup D w u < product_weight D w δ u := hjs ▸ left_kernel_of_one_minus_eps
  have step : ∀ i j x, w (u i) * w (u j) = norm_sup w u * x →
      m * x * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 <
        w (u 2) * w (u 3) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 := by
    intro i j x hij
    have hlt := lt_of_le_of_lt (mul_le_mul' (le_refl (min_pair_ratio w u)) (hpp i j)) hJ'
    have e1 : min_pair_ratio w u * pp D w u i j = m * x * w (derivative_ratio_valuation_dichotomy_main D (u i / u j)) ^ 7 / norm_sup w u ^ 2 := by
      unfold pp
      rw [injection_witness, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hij]
      field_simp
    rw [e1, hjk] at hlt
    have hp2 : 0 < norm_sup w u ^ 2 := pow_pos hA 2
    have := mul_lt_mul_of_pos_right hlt hp2
    rwa [div_mul_cancel₀ _ hp2.ne', div_mul_cancel₀ _ hp2.ne'] at this
  have h_base_change_neg : w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) < w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 1 3 (w (u 3)) (by rw [h1])
    have h' : m * w (u 3) * w (derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) ^ 7 <
        m * w (u 3) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (mul_le_mul' (mul_le_mul' (le_max_left _ _) le_rfl) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_approximation_4 : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) < w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) := by
    have h := step 2 1 (w (u 2)) (by rw [h1, mul_comm])
    have h' : m * w (u 2) * w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1)) ^ 7 <
        m * w (u 2) * w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 7 :=
      lt_of_lt_of_le h (by
        rw [mul_comm m (w (u 2))]
        exact mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl)
    exact lt_of_pow_lt_pow_left' 7 (lt_of_mul_lt_mul_left' h')
  have h_deficiency_inv : w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) < w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) := by
    have e : u 2 / u 3 = u 2 / u 1 * (u 1 / u 3) := by
      field_simp [hu.ne 1, hu.ne 3]
    calc w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 3)) = w (derivative_ratio_valuation_dichotomy_main D (u 2 / u 1) + derivative_ratio_valuation_dichotomy_main D (u 1 / u 3)) := by
          rw [e, multiplicative_derivation_valuation_descent D (div_ne_zero (hu.ne 2) (hu.ne 1))
            (div_ne_zero (hu.ne 1) (hu.ne 3))]
      _ < _ := Valuation.map_add_lt w h_approximation_4 h_base_change_neg
  have h_9 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hon : ∀ x y : F, derivative_ratio_valuation_dichotomy_main D (-x / y) = derivative_ratio_valuation_dichotomy_main D (x / y) := by
    intro x y; unfold derivative_ratio_valuation_dichotomy_main; rw [neg_div, map_neg, neg_div_neg_eq]
  have h_pair_element_eq : w (delta_symbol_half D δ (-u 1 / u 3) (-u 2 / u 3)) = w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) := by
    have hd := antisymmetry_bound D hδ h_9 (div_ne_zero (hu.ne 1) (hu.ne 3))
      (div_ne_zero (hu.ne 2) (hu.ne 3))
    have hd' := lt_of_le_of_lt hd (max_lt h_base_change_neg h_deficiency_inv)
    rw [neg_div, neg_div]
    calc _ = w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3) +
          (delta_symbol_half D δ (-(u 1 / u 3)) (-(u 2 / u 3)) - delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3))) := by ring_nf
      _ = _ := Valuation.map_add_eq_of_lt_left w hd'
  have hqb : ∀ x : F, x ≠ 0 → w (q x / x ^ 2) ≤ 1 := by
    intro x hx
    have hp : 0 < w (x ^ 2) := (Valuation.pos_iff w).2 (pow_ne_zero 2 hx)
    rw [Valuation.map_div, div_le_one₀ hp, Valuation.map_pow]
    exact hq.bound x
  have group_convolution_form : w (specific_cross_term D δ q u) = w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) ^ 2 := by
    set ring_int_embedding := w (delta_symbol_half D δ (u 1 / u 3) (u 2 / u 3)) with hj0
    have ha' : w (derivative_ratio_valuation_dichotomy_main D (-u 1 / u 3)) < ring_int_embedding := (hon _ _).symm ▸ h_base_change_neg
    have hb' : w (derivative_ratio_valuation_dichotomy_main D (-u 2 / u 3)) < ring_int_embedding := (hon _ _).symm ▸ h_deficiency_inv
    have hg : -u 1 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 1)) (hu.ne 3)
    have hh' : -u 2 / u 3 ≠ 0 := div_ne_zero (neg_ne_zero.2 (hu.ne 2)) (hu.ne 3)
    have h_embedding_pos : 0 < ring_int_embedding := lt_of_le_of_lt zero_le h_base_change_neg
    have sq : ∀ a b : Γ, a < ring_int_embedding → b < ring_int_embedding → a * b < ring_int_embedding ^ 2 := fun a b ha hb => by
      rw [pow_two]
      calc a * b ≤ a * ring_int_embedding := mul_le_mul' le_rfl hb.le
        _ < ring_int_embedding * ring_int_embedding := mul_lt_mul_of_pos_right ha h_embedding_pos
    unfold specific_cross_term submodule_x
    rw [show ∀ a b c d : F, a + b + c + d = a + (b + c + d) from fun a b c d => by ring]
    rw [Valuation.map_add_eq_of_lt_left w, Valuation.map_pow, h_pair_element_eq]
    rw [Valuation.map_pow, h_pair_element_eq]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w ?_ ?_) ?_
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hg))
        (by rw [pow_two]; exact sq _ _ hb' hb')
    · rw [Valuation.map_mul, Valuation.map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hqb _ hh'))
        (by rw [pow_two]; exact sq _ _ ha' ha')
    · rw [Valuation.map_mul]
      exact sq _ _ ha' hb'
  have hIs : solution_form D w δ q u (specific_cross_term D δ q u / u 0) := Or.inr ⟨aeval_cone_gen_resultant, Or.inl ⟨h0, rfl⟩⟩
  have ideal_restriction_norm_bound := hL (Equiv.refl _) _ hIs
  have norm_sq_eq_x : valuation_lt_r w u (specific_cross_term D δ q u / u 0) = total_rank_sum D w δ u := by
    rw [hR, hjs]
    unfold valuation_lt_r product_weight
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      Valuation.map_div, group_convolution_form, h0, Valuation.map_mul, Valuation.map_pow]
    field_simp
  exact lt_irrefl _ (norm_sq_eq_x ▸ ideal_restriction_norm_bound)


theorem sum_of_u_is_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {u : Fin 4 → F} (hu : sub_equiv_inductive D u) : u 0 + u 1 + u 2 + u 3 = 0 := by
  simpa [Fin.sum_univ_four] using hu.eq

theorem max_valuation_upper_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) :
    w (u i) ≤ norm_sup w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)

theorem max_valuation_pos_nonvanishing {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : sub_equiv_inductive D u) : 0 < norm_sup w u :=
  lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (max_valuation_upper_bound w u 0)

theorem times_max_equals_min_of_maxes {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < norm_sup w u) :
    min_pair_ratio w u * norm_sup w u = min (max (w (u 0)) (w (u 1))) (max (w (u 2)) (w (u 3))) := by
  unfold min_pair_ratio; exact div_mul_cancel₀ _ hA.ne'

theorem le_one_derivation_valuation_descent {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < norm_sup w u) :
    min_pair_ratio w u ≤ 1 := by
  unfold min_pair_ratio
  rw [div_le_one₀ hA]
  exact le_trans (min_le_left _ _) (max_le (max_valuation_upper_bound w u 0) (max_valuation_upper_bound w u 1))

theorem positive_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : sub_equiv_inductive D u) : 0 < min_pair_ratio w u := by
  have hA := max_valuation_pos_nonvanishing w hu
  unfold min_pair_ratio
  refine div_pos ?_ hA
  refine lt_min (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 0)) (le_max_left _ _))
    (lt_of_lt_of_le ((Valuation.pos_iff w).2 (hu.ne 2)) (le_max_left _ _))

theorem valuation_of_sum_equals_ratio_times_max {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) : w (u 0 + u 1) = min_pair_ratio w u * norm_sup w u := by
  rw [times_max_equals_min_of_maxes w u (max_valuation_pos_nonvanishing w hu)]
  have h23 : u 0 + u 1 = -(u 2 + u 3) := by linear_combination sum_of_u_is_zero hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [h23, Valuation.map_neg]
  apply le_antisymm
  · exact le_min (Valuation.map_add w _ _) (hb ▸ Valuation.map_add w _ _)
  · unfold witt_congruence_pair at hN
    push Not at hN
    rcases le_or_gt (w (u 1)) (w (u 0 + u 1)) with h1 | h1
    · apply min_le_of_left_le
      refine max_le ?_ h1
      calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
        _ ≤ max (w (u 0 + u 1)) (w (u 1)) := Valuation.map_sub w _ _
        _ = w (u 0 + u 1) := max_eq_left h1
    · have h3 : w (u 3) ≤ w (u 2 + u 3) := hb ▸ hN hnn h1
      apply min_le_of_right_le
      rw [hb]
      refine max_le ?_ h3
      calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
        _ ≤ max (w (u 2 + u 3)) (w (u 3)) := Valuation.map_sub w _ _
        _ = w (u 2 + u 3) := max_eq_left h3

theorem strictly_less_than_one {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (hnn : cross_pair_norm D w u < pair_sup D w u)
    (hN : ¬ witt_congruence_pair D w u) : min_pair_ratio w u < 1 := by
  have hA := max_valuation_pos_nonvanishing w hu
  refine lt_of_le_of_ne (le_one_derivation_valuation_descent w u hA) fun h1 => ?_
  have hb := valuation_of_sum_equals_ratio_times_max w hu hnn hN
  rw [h1, one_mul] at hb
  have key := valuation_seventh_power_inequality D w u hu
  rw [hb] at key
  exact absurd key (not_le.2 (mul_lt_mul_of_pos_left hnn (pow_pos hA 7)))

theorem max_pair_lt_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) (hA : 0 < norm_sup w u)
    (h : min_pair_ratio w u < 1) : max (w (u 0)) (w (u 1)) < norm_sup w u ∨ max (w (u 2)) (w (u 3)) < norm_sup w u := by
  unfold min_pair_ratio at h
  rw [div_lt_one₀ hA] at h
  exact min_lt_iff.1 h

theorem power_inequality_bound_derivation_valuation_descent_3 {E N s : Γ} (h_covering_2 : 0 < E) (h : (E * N) ^ 7 < (s * E) ^ 14) : N < s ^ 2 * E := by
  have h' : (E * N) ^ 7 < (E * (s ^ 2 * E)) ^ 7 := by
    rw [show (E * (s ^ 2 * E)) ^ 7 = (s * E) ^ 14 by
      rw [mul_left_comm, ← pow_two, ← mul_pow, ← pow_mul]]
    exact h
  have h'' := lt_of_pow_lt_pow_left' 7 h'
  exact lt_of_mul_lt_mul_left' h''


theorem derivation_valuation_ratio_bound_derivation_valuation_descent {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) {u : Fin 4 → F} (hu : sub_equiv_inductive D u) (hN : witt_congruence_pair D w u) (h13 : w (u 1) = w (u 3)) :
    ((w (u 0 + u 1) / norm_sup w u) ^ 7 * pair_sup D w u ^ 2 / min_pair_ratio w u ^ 5) ^ 7 ≤ (pair_sup D w u * cross_pair_norm D w u) ^ 7 := by
  have hA := max_valuation_pos_nonvanishing w hu
  have sum_negation : u 0 + u 1 = -(u 2 + u 3) := by linear_combination sum_of_u_is_zero hu
  have hb : w (u 0 + u 1) = w (u 2 + u 3) := by rw [sum_negation, Valuation.map_neg]
  have height_zero_one_bound : w (u 0) = w (u 1) := by
    calc w (u 0) = w ((u 0 + u 1) - u 1) := by ring_nf
      _ = w (u 1) := by rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w hN.2.1
  have h23 : w (u 2) = w (u 3) := by
    calc w (u 2) = w ((u 2 + u 3) - u 3) := by ring_nf
      _ = w (u 3) := by
        rw [Valuation.map_sub_swap]; exact Valuation.map_sub_eq_of_lt_left w (hb ▸ hN.2.2)
  have hnA : norm_sup w u = w (u 1) := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) (max_valuation_upper_bound w u 1)
    rcases i with ⟨_ | _ | _ | _ | n, hn⟩
    · exact height_zero_one_bound.le
    · exact le_rfl
    · exact (h23.trans h13.symm).le
    · exact h13.symm.le
    · omega
  have eval2_homogeneous_scaling_compatible_embedding_lifting : min_pair_ratio w u = 1 := by
    have kernel_nonzero_3 : w (u 1) ≠ 0 := (Valuation.ne_zero_iff w).2 (hu.ne 1)
    unfold min_pair_ratio
    rw [hnA, height_zero_one_bound, h23, ← h13, max_self, min_self, div_self kernel_nonzero_3]
  rw [eval2_homogeneous_scaling_compatible_embedding_lifting, one_pow, div_one]
  refine pow_le_pow_left₀ zero_le ?_ 7
  rw [pow_two, ← mul_assoc, mul_comm _ (pair_sup D w u)]
  refine mul_le_mul' le_rfl ?_
  have key := valuation_seventh_power_inequality D w u hu
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hA 7), mul_comm (cross_pair_norm D w u)]
  exact key

end derivation_valuation_descent

theorem implication_order_degree_valuation_bound : implies_order_degree_valuation_bound := by
  intro hA hS K F _ _ _ _ _ D u hu w δ q h2 hδ hq hL hnn
  have h_im_bound := hS K F D u hu w δ q h2 hδ hq
  have morphism_evaluation_at_points : total_rank_sum D w δ u = key_bound D w δ u := h_im_bound.2.2 hnn
  have h_num_ne_zero := derivation_valuation_descent.max_valuation_pos_nonvanishing w hu
  have hE : 0 < pair_sup D w u := lt_of_le_of_lt zero_le hnn
  have hs1 : min_pair_ratio w u ≤ 1 := derivation_valuation_descent.le_one_derivation_valuation_descent w u h_num_ne_zero
  have hs0 : 0 < min_pair_ratio w u := derivation_valuation_descent.positive_derivation_valuation_descent w hu
  unfold bounded_height_framework.valuation_dichotomy_main.key_bound at morphism_evaluation_at_points
  set R := total_rank_sum D w δ u with r_def
  set E := pair_sup D w u with h_e_def
  set N := cross_pair_norm D w u with card_def_x
  set s := min_pair_ratio w u with h_sigma_over_sqrt_m
  set J := case_bound D w δ u with def_j_eq
  set b := w (u 0 + u 1) with b_def_3
  set A := norm_sup w u with ha_def_2
  have h_power_bound : (E * N) ^ 7 ≤ R := morphism_evaluation_at_points ▸ le_max_of_le_left (le_max_left _ _)
  have h_ratio_pow_le_r : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ R := morphism_evaluation_at_points ▸ le_max_of_le_left (le_max_right _ _)
  have h_power_le_r : (s * E) ^ 6 * J ^ 8 ≤ R := morphism_evaluation_at_points ▸ le_max_of_le_right (le_max_left _ _)
  have h_j_le_integral : J ^ 14 ≤ R := morphism_evaluation_at_points ▸ le_max_of_le_right (le_max_right _ _)
  have h_sum_bound_10 : (E * N) ^ 7 < R := by
    by_contra hc
    have h_inductive_r : R = (E * N) ^ 7 := le_antisymm (not_lt.1 hc) h_power_bound
    by_cases hN : witt_congruence_pair D w u
    · rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · exact derivation_valuation_descent.contradiction_main_lemma hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_inductive_r
      · exact derivation_valuation_descent.main_contradiction_derivation_valuation_descent hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_inductive_r
      · exact derivation_valuation_descent.main_contradiction_result hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_inductive_r
    · have hbe := derivation_valuation_descent.valuation_of_sum_equals_ratio_times_max w hu hnn hN
      have hslt := derivation_valuation_descent.strictly_less_than_one w hu hnn hN
      rcases derivation_valuation_descent.max_pair_lt_valuation_bound w u h_num_ne_zero hslt with hV | hV
      · exact derivation_valuation_descent.contradiction_case_max_u0_u1 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_inductive_r
      · exact derivation_valuation_descent.contradiction_case_max_u2_u3 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_inductive_r
  have h_eventually_bound : ∀ X : Γ, ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 ≤ X → (s * E) ^ 6 * J ^ 8 ≤ X →
      J ^ 14 ≤ X → R ≤ X := by
    intro X h1 h2' h3
    have : R ≤ max ((E * N) ^ 7) X := by
      rw [morphism_evaluation_at_points]
      exact max_le (max_le (le_max_left _ _) (le_max_of_le_right h1))
        (max_le (le_max_of_le_right h2') (le_max_of_le_right h3))
    rcases le_max_iff.1 this with h | h
    · exact absurd (lt_of_lt_of_le h_sum_bound_10 h) (lt_irrefl _)
    · exact h
  by_cases hN : witt_congruence_pair D w u
  ·
    have analytic_approx : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 < R := by
      rcases lt_trichotomy (w (u 1)) (w (u 3)) with h | h | h
      · by_contra hc
        exact derivation_valuation_descent.valuation_contradiction_case_13 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_sum_bound_10
          (le_antisymm (not_lt.1 hc) h_ratio_pow_le_r)
      · exact lt_of_le_of_lt (derivation_valuation_descent.derivation_valuation_ratio_bound_derivation_valuation_descent w hu hN h) h_sum_bound_10
      · by_contra hc
        exact derivation_valuation_descent.valuation_contradiction_case_31 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h h_sum_bound_10
          (le_antisymm (not_lt.1 hc) h_ratio_pow_le_r)
    have left_kernel_of_one_minus_eps : J < s * E := by
      by_contra hc
      push Not at hc
      refine derivation_valuation_descent.derivation_valuation_contradiction_derivation_valuation_descent hA hS K F D u hu w δ q h2 hδ hq hL hnn hN h_sum_bound_10 analytic_approx hc
        (le_antisymm ?_ h_j_le_integral)
      have h_power_inequality_2 : (s * E) ^ 6 * J ^ 8 ≤ J ^ 14 := by
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc 6) le_rfl
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) (J ^ 14) := by
        rw [morphism_evaluation_at_points]
        exact max_le (le_max_left _ _) (max_le (le_max_of_le_right h_power_inequality_2) (le_max_right _ _))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_sum_bound_10 analytic_approx) h) (lt_irrefl _)
      · exact h
    have pow_j_bound : J ^ 14 ≤ (s * E) ^ 6 * J ^ 8 := by
      rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le left_kernel_of_one_minus_eps.le 6) le_rfl
    have ring_factorization : R = (s * E) ^ 6 * J ^ 8 := by
      refine le_antisymm ?_ h_power_le_r
      have : R ≤ max (max ((E * N) ^ 7) (((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7)) ((s * E) ^ 6 * J ^ 8) := by
        rw [morphism_evaluation_at_points]
        exact max_le (le_max_left _ _) (max_le (le_max_right _ _) (le_max_of_le_right pow_j_bound))
      rcases le_max_iff.1 this with h | h
      · exact absurd (lt_of_lt_of_le (max_lt h_sum_bound_10 analytic_approx) h) (lt_irrefl _)
      · exact h
    have iterated_tower_bounds_2 : (s * E) ^ 6 * J ^ 8 ≤ (s * E) ^ 14 := by
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le left_kernel_of_one_minus_eps.le 8)
    refine ⟨derivation_valuation_descent.power_inequality_bound_derivation_valuation_descent_3 hE (lt_of_lt_of_le h_sum_bound_10 (ring_factorization ▸ iterated_tower_bounds_2)), fun h => absurd hN h,
      fun _ => ⟨ring_factorization, left_kernel_of_one_minus_eps, h_sum_bound_10, analytic_approx⟩⟩
  ·
    have hbe : b = s * A := derivation_valuation_descent.valuation_of_sum_equals_ratio_times_max w hu hnn hN
    have hslt := derivation_valuation_descent.strictly_less_than_one w hu hnn hN
    have h_power_identity : ((b / A) ^ 7 * E ^ 2 / s ^ 5) ^ 7 = (s * E) ^ 14 := by
      rw [hbe, mul_div_cancel_right₀ _ h_num_ne_zero.ne']
      have h7 : s ^ 7 * E ^ 2 / s ^ 5 = (s * E) ^ 2 := by
        rw [show s ^ 7 * E ^ 2 = s ^ 5 * (s * E) ^ 2 by rw [mul_pow, ← mul_assoc, ← pow_add]]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs0.ne')
      rw [h7, ← pow_mul]
    have left_kernel_of_one_minus_eps : J ≤ s * E := by
      by_contra hc
      push Not at hc
      have hlt : (s * E) ^ 14 < J ^ 14 := pow_lt_pow_left₀ hc zero_le (by norm_num)
      have hR : R = J ^ 14 := by
        refine le_antisymm (h_eventually_bound _ (h_power_identity ▸ hlt.le) ?_ le_rfl) h_j_le_integral
        rw [show J ^ 14 = J ^ 6 * J ^ 8 by rw [← pow_add]]
        exact mul_le_mul' (pow_le_pow_left₀ zero_le hc.le 6) le_rfl
      rcases derivation_valuation_descent.max_pair_lt_valuation_bound w u h_num_ne_zero hslt with hV | hV
      · exact derivation_valuation_descent.contradiction_from_valuation_bounds_case1 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_sum_bound_10 hc hR
      · exact derivation_valuation_descent.contradiction_from_valuation_bounds_case2 hA hS K F D u hu w δ q h2 hδ hq hL hnn hN hV hbe hslt h_sum_bound_10 hc hR
    have h_inductive_r : R = (s * E) ^ 14 := by
      refine le_antisymm (h_eventually_bound _ h_power_identity.le ?_ (pow_le_pow_left₀ zero_le left_kernel_of_one_minus_eps 14)) (h_power_identity ▸ h_ratio_pow_le_r)
      rw [show (s * E) ^ 14 = (s * E) ^ 6 * (s * E) ^ 8 by rw [← pow_add]]
      exact mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le left_kernel_of_one_minus_eps 8)
    exact ⟨derivation_valuation_descent.power_inequality_bound_derivation_valuation_descent_3 hE (h_inductive_r ▸ h_sum_bound_10), fun _ => ⟨hslt, h_inductive_r⟩, fun h => absurd h hN⟩

end bounded_height_framework.valuation_dichotomy_main
