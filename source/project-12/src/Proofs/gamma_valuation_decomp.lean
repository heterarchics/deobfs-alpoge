import Proofs.diophantine_valuation_bounds

noncomputable section

namespace bounded_height_framework.valuation_family_main_theorem

open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework IntermediateField

namespace gamma_decomposition_valuation_comparison

theorem gamma_decomposition_via_lex {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (log_cubed_bound γ, -valuation_int_part γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [log_cubed_bound, valuation_int_part]

theorem gamma_order_anti_lex {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') :
    γ ≤ γ' ↔ valuation_int_part γ' ≤ valuation_int_part γ := by
  have e : γ ≤ γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) ≤ toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem gamma_injective_on_components {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound γ') (ho : valuation_int_part γ = valuation_int_part γ') :
    γ = γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', hl, ho]

theorem valuation_zero_when_nonneg {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (g : F) (h : ∀ d, 0 ≤ valuation_int_part (S.w d g)) (d : S.Dir) :
    valuation_int_part (S.w d g) = 0 := by
  by_contra kernel_nonzero_3
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm kernel_nonzero_3)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem valuation_bound_equality_gamma_decomposition_valuation_comparison {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (Y : Γ) (hY : Y ≠ 0) (specialized_chart_implication : valuation_int_part Y = 0)
    (f : S.Dir → Γ) (rational_in_zmultiples_implies_zero : ∀ d, f d ≠ 0) (hf : ∀ d, f d ≤ Y) (hlg : ∀ d, log_cubed_bound (f d) = log_cubed_bound Y)
    (g : F) (hg0 : g ≠ 0) (hgl : log_cubed_bound (S.base_valuation g) = log_cubed_bound Y) (hg : ∀ d, S.w d g ≤ f d) (d : S.Dir) :
    f d = Y := by
  have hw0 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hg0
  have hwl : ∀ d, log_cubed_bound (S.w d g) = log_cubed_bound (f d) := fun d => by rw [S.size, hgl, hlg]
  have h1 : ∀ d, 0 ≤ valuation_int_part (f d) := fun d => by
    have := (gamma_order_anti_lex (rational_in_zmultiples_implies_zero d) hY (hlg d)).mp (hf d); omega
  have h2 : ∀ d, valuation_int_part (f d) ≤ valuation_int_part (S.w d g) := fun d => (gamma_order_anti_lex (hw0 d) (rational_in_zmultiples_implies_zero d) (hwl d)).mp (hg d)
  have h3 := valuation_zero_when_nonneg S g (fun d => le_trans (h1 d) (h2 d)) d
  exact gamma_injective_on_components (rational_in_zmultiples_implies_zero d) hY (hlg d) (by have := h1 d; have := h2 d; omega)

theorem combine_hypotheses_gives_main {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hR : ∀ d, ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ q))
    (hx : ∀ d, X ^ 2 ≤ case_split_max_value D (S.w d) (S.δ d) a ζ) (d : S.Dir) :
    main_conjunction_structure D (S.w d) (S.δ d) a ζ X :=
  ⟨hR d, le_antisymm (ht.1.2.2.2 d) (hx d), ht.2.2.2 d⟩


theorem max_norm_four_elements {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp
  · have h := fun i => Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

theorem valuation_of_8th_root_of_minus_one_gamma_decomposition_valuation_comparison_2 {F : Type} [Field F] (w : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one' h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow' h1 (by norm_num)))

theorem derivation_scalar_pullout {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (z : K) (x : F) : D (algebraMap K F z * x) = algebraMap K F z * D x := by
  rw [Derivation.leibniz, Derivation.map_algebraMap]
  simp

theorem permuted_scaled_decomposition {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (c : Fin 4 → F), (∀ i, σ (τ i) = i) ∧ (∀ i, c i = 1 ∨ c i = ζ) ∧
      ∀ i, permuted_b a ζ q i = c i * a (σ i) := by
  rcases q with ⟨i, s⟩
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], ![1, 1, 1, 1], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], fun i => by fin_cases i <;> rfl,
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩

theorem norm_invariant_under_transform {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (q : Fin 3 × Bool) : norm_sup w (permuted_b a ζ q) = norm_sup w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := permuted_scaled_decomposition a ζ q
  have hw : ∀ i, w (permuted_b a ζ q i) = w (a (σ i)) := fun i => by
    rw [hb, map_mul]
    rcases hc i with h | h <;> simp [h, hζ]
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ =>
      (hw i).trans_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    rw [← hστ i, ← hw]
    exact Finset.le_sup (f := fun i => w (permuted_b a ζ q i)) (Finset.mem_univ _)

theorem derivation_norm_invariant_under_transform {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hζ : w (algebraMap K F z) = 1)
    (q : Fin 3 × Bool) : pair_sup D w (permuted_b a (algebraMap K F z) q) = pair_sup D w a := by
  obtain ⟨σ, τ, c, hστ, hc, hb⟩ := permuted_scaled_decomposition a (algebraMap K F z) q
  have hD : ∀ i, D (permuted_b a (algebraMap K F z) q i) = c i * D (a (σ i)) := fun i => by
    rw [hb]
    rcases hc i with h | h
    · simp [h]
    · rw [h, derivation_scalar_pullout]
  have hw : ∀ i j, w (pairwise_wronskian D (permuted_b a (algebraMap K F z) q) i j) = w (pairwise_wronskian D a (σ i) (σ j)) :=
    fun i j => by
    have e : pairwise_wronskian D (permuted_b a (algebraMap K F z) q) i j = c i * c j * pairwise_wronskian D a (σ i) (σ j) := by
      unfold pairwise_wronskian
      rw [hD i, hD j, hb i, hb j]
      ring
    rw [e, map_mul, map_mul]
    rcases hc i with h | h <;> rcases hc j with h' | h' <;> simp [h, h', hζ]
  unfold pair_sup
  rw [norm_invariant_under_transform w a _ hζ q]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun p _ => (hw p.1 p.2).trans_le
      (Finset.le_sup (f := fun p : Fin 4 × Fin 4 => w (pairwise_wronskian D a p.1 p.2))
        (Finset.mem_univ (σ p.1, σ p.2)))
  · refine Finset.sup_le fun p _ => ?_
    have := Finset.le_sup
      (f := fun p : Fin 4 × Fin 4 => w (pairwise_wronskian D (permuted_b a (algebraMap K F z) q) p.1 p.2))
      (Finset.mem_univ (τ p.1, τ p.2))
    calc w (pairwise_wronskian D a p.1 p.2) = w (pairwise_wronskian D (permuted_b a (algebraMap K F z) q) (τ p.1) (τ p.2)) := by
          rw [hw, hστ, hστ]
      _ ≤ _ := this

theorem antisymmetry_of_bilinear_form {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j : Fin 4) : pairwise_wronskian D b j i = - pairwise_wronskian D b i j := by
  unfold pairwise_wronskian; ring


theorem valuation_sum_bound_gamma_decomposition_valuation_comparison {F : Type} [Field F] (w : Valuation F Γ) (g A B : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B) : w A ≤ max G (w B) := by
  have h : A = g - B := by rw [e]; ring
  rw [h]
  exact (Valuation.map_sub w g B).trans (max_le_max hg le_rfl)

theorem valuation_three_term_sum_bound {F : Type} [Field F] (w : Valuation F Γ) (g A B C : F) (G : Γ)
    (hg : w g ≤ G) (e : g = A + B + C) : w B ≤ max G (max (w A) (w C)) := by
  have h : B = g - A - C := by rw [e]; ring
  rw [h]
  calc w (g - A - C) ≤ max (w (g - A)) (w C) := Valuation.map_sub w _ _
    _ ≤ max (max (w g) (w A)) (w C) := max_le_max (Valuation.map_sub w _ _) le_rfl
    _ ≤ max G (max (w A) (w C)) :=
      max_le (max_le (le_max_of_le_left hg) (le_max_of_le_right (le_max_left _ _)))
        (le_max_of_le_right (le_max_right _ _))

theorem valuation_sum_strict_bound_gamma_decomposition_valuation_comparison {F : Type} [Field F] (w : Valuation F Γ) (x y z : F) (g : Γ)
    (hx : w x < g) (hy : w y < g) (hz : w z < g) : w (x + y - z) < g := by
  rw [sub_eq_add_neg]
  exact Valuation.map_add_lt w (Valuation.map_add_lt w hx hy) (by rwa [Valuation.map_neg])

theorem derivation_valuation_uniform_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (z_sub_x_ne_zero : (8 : F) ≠ 0) (μ n m : Γ) (h0 : w (b 0) ≤ μ) (h1 : w (b 1) ≤ μ) (hμ : μ < n)
    (h2 : w (b 2) = n) (h3 : w (b 3) = n) (exponential_inverse_for_level_two : w (pairwise_wronskian D b 0 2) ≤ m) (m_ge_three : w (pairwise_wronskian D b 1 3) ≤ m)
    (i j : Fin 4) : w (pairwise_wronskian D b i j) ≤ m := by
  have hn : 0 < n := lt_of_le_of_lt zero_le hμ
  have filtration_bound : 0 < n ^ 7 := pow_pos hn 7
  have mu_pow_le_n_pow : μ ^ 7 ≤ n ^ 7 := pow_le_pow_left' hμ.le 7
  have hS : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) - b 2 ^ 7 * D (b 2) = 0 := by
    have hd := congrArg D heq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.reduceSub] at hd
    have h_eight_mul : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by
      push_cast at hd
      linear_combination hd
    exact (mul_eq_zero.mp h_eight_mul).resolve_left z_sub_x_ne_zero
  have sum_three_permuted_u_equals_one : b 3 ^ 7 * pairwise_wronskian D b 0 3 = b 1 ^ 7 * pairwise_wronskian D b 0 1 + b 2 ^ 7 * pairwise_wronskian D b 0 2 := by
    unfold pairwise_wronskian; linear_combination b 0 * hS - D (b 0) * heq
  have r1 : b 2 ^ 7 * pairwise_wronskian D b 1 2 = b 0 ^ 7 * pairwise_wronskian D b 1 0 + b 3 ^ 7 * pairwise_wronskian D b 1 3 := by
    unfold pairwise_wronskian; linear_combination -(b 1) * hS + D (b 1) * heq
  have r2 : b 3 ^ 7 * pairwise_wronskian D b 2 3 = b 1 ^ 7 * pairwise_wronskian D b 2 1 - b 0 ^ 7 * pairwise_wronskian D b 2 0 := by
    unfold pairwise_wronskian; linear_combination b 2 * hS - D (b 2) * heq
  have conditional_select : b 2 * pairwise_wronskian D b 0 1 = b 0 * pairwise_wronskian D b 2 1 - b 1 * pairwise_wronskian D b 2 0 := by
    unfold pairwise_wronskian; ring
  have hp : ∀ i j, w (pairwise_wronskian D b j i) = w (pairwise_wronskian D b i j) := fun i j => by
    rw [antisymmetry_of_bilinear_form, Valuation.map_neg]
  have hs : ∀ i j, w (pairwise_wronskian D b i j) ≤ m → w (pairwise_wronskian D b j i) ≤ m := fun i j h => by rw [hp]; exact h
  have e1 : n ^ 7 * w (pairwise_wronskian D b 1 2) ≤ max (μ ^ 7 * w (pairwise_wronskian D b 0 1)) (n ^ 7 * m) := by
    have h := congrArg w r1
    rw [map_mul, map_pow, h2] at h
    rw [h]
    refine (Valuation.map_add _ _ _).trans (max_le_max ?_ ?_)
    · rw [map_mul, map_pow, hp 0 1]; exact mul_le_mul_left (pow_le_pow_left' h0 7) _
    · rw [map_mul, map_pow, h3]; exact mul_le_mul_right m_ge_three _
  have e2 : n * w (pairwise_wronskian D b 0 1) ≤ μ * max (w (pairwise_wronskian D b 1 2)) m := by
    have h := congrArg w conditional_select
    rw [map_mul, h2] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans ?_
    rw [map_mul, map_mul, hp 1 2, hp 0 2, mul_max]
    exact max_le_max (mul_le_mul' h0 le_rfl) (mul_le_mul' h1 exponential_inverse_for_level_two)
  have height_zero_one_bound : w (pairwise_wronskian D b 0 1) ≤ m := by
    by_contra hc
    push Not at hc
    have h12 : w (pairwise_wronskian D b 1 2) ≤ w (pairwise_wronskian D b 0 1) := by
      have h : n ^ 7 * w (pairwise_wronskian D b 1 2) ≤ n ^ 7 * w (pairwise_wronskian D b 0 1) :=
        e1.trans (max_le (mul_le_mul_left mu_pow_le_n_pow _) (mul_le_mul_right hc.le _))
      exact le_of_mul_le_mul_left h filtration_bound
    have hp0 : 0 < w (pairwise_wronskian D b 0 1) := lt_of_le_of_lt zero_le hc
    have h : n * w (pairwise_wronskian D b 0 1) ≤ μ * w (pairwise_wronskian D b 0 1) :=
      e2.trans (mul_le_mul_right (max_le h12 hc.le) _)
    exact absurd h (not_le.mpr (mul_lt_mul_of_pos_right hμ hp0))
  have h12 : w (pairwise_wronskian D b 1 2) ≤ m := by
    have h : n ^ 7 * w (pairwise_wronskian D b 1 2) ≤ n ^ 7 * m :=
      e1.trans (max_le (mul_le_mul' mu_pow_le_n_pow height_zero_one_bound) le_rfl)
    exact le_of_mul_le_mul_left h filtration_bound
  have sum_ne_zero : w (pairwise_wronskian D b 0 3) ≤ m := by
    have h := congrArg w sum_three_permuted_u_equals_one
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (pairwise_wronskian D b 0 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans mu_pow_le_n_pow) height_zero_one_bound
      · rw [map_mul, map_pow, h2]; exact mul_le_mul_right exponential_inverse_for_level_two _
    exact le_of_mul_le_mul_left h' filtration_bound
  have h23 : w (pairwise_wronskian D b 2 3) ≤ m := by
    have h := congrArg w r2
    rw [map_mul, map_pow, h3] at h
    have h' : n ^ 7 * w (pairwise_wronskian D b 2 3) ≤ n ^ 7 * m := by
      rw [h]
      refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
      · rw [map_mul, map_pow, hp 1 2]; exact mul_le_mul' ((pow_le_pow_left' h1 7).trans mu_pow_le_n_pow) h12
      · rw [map_mul, map_pow, hp 0 2]; exact mul_le_mul' ((pow_le_pow_left' h0 7).trans mu_pow_le_n_pow) exponential_inverse_for_level_two
    exact le_of_mul_le_mul_left h' filtration_bound
  have hd : ∀ i, w (pairwise_wronskian D b i i) ≤ m := fun i => by simp [pairwise_wronskian]
  fin_cases i <;> fin_cases j <;>
    first
    | exact hd _ | exact height_zero_one_bound | exact h12 | exact sum_ne_zero | exact h23 | exact exponential_inverse_for_level_two | exact m_ge_three
    | exact hs _ _ height_zero_one_bound | exact hs _ _ h12 | exact hs _ _ sum_ne_zero | exact hs _ _ h23
    | exact hs _ _ exponential_inverse_for_level_two | exact hs _ _ m_ge_three

theorem valuation_arithmetic_contradiction_gamma_decomposition_valuation_comparison (t X M T p max_val_second_pair implication_chain_2 A B : Γ) (ht : t < 1) (hM : M < 1) (hX : X ≠ 0)
    (hx : max (p * T) (max_val_second_pair ^ 2) = X) (hR : ¬ (p < M * T ∧ max_val_second_pair < M * T))
    (h1 : max_val_second_pair ^ 2 ≤ max (t * X) (M * T * p)) (h2 : implication_chain_2 ^ 2 ≤ max (t * X) (M * T * p))
    (hA : A * p ≤ max (t * X) (max (M ^ 7 * implication_chain_2 ^ 2) (M ^ 9 * T ^ 2)))
    (hB : B * p ≤ max (t * X) (max (M ^ 7 * max_val_second_pair ^ 2) (M ^ 9 * T ^ 2)))
    (hT : T ≤ max A B) : False := by
  have h_log_height_nonneg_3 : 0 < X := zero_lt_iff.mpr hX
  have htX : t * X < X := mul_lt_of_lt_one_left h_log_height_nonneg_3 ht
  have hlt : ∀ (k : ℕ) (y : Γ), k ≠ 0 → y ≤ X → M ^ k * y < X := fun k y hk hy =>
    lt_of_le_of_lt (mul_le_mul_right hy _) (mul_lt_of_lt_one_left h_log_height_nonneg_3 (pow_lt_one' hM hk))
  have hpT : p * T ≤ X := hx ▸ le_max_left _ _
  have h_bound_lt : M * T * p < X := by
    have h := hlt 1 (p * T) one_ne_zero hpT
    rwa [pow_one, mul_comm p T, ← mul_assoc] at h
  have exponential_inverse_for_level_two : max_val_second_pair ^ 2 < X := lt_of_le_of_lt h1 (max_lt htX h_bound_lt)
  have m_ge_three : implication_chain_2 ^ 2 < X := lt_of_le_of_lt h2 (max_lt htX h_bound_lt)
  have hXe : p * T = X := by
    rcases max_choice (p * T) (max_val_second_pair ^ 2) with h | h
    · rw [h] at hx; exact hx
    · rw [h] at hx; exact absurd hx (ne_of_lt exponential_inverse_for_level_two)
  have hc : M ^ 9 * T ^ 2 < X := by
    rcases not_and_or.mp hR with h | h <;> push Not at h
    · have e : M ^ 9 * T ^ 2 = M ^ 8 * (M * T * T) := by
        rw [mul_assoc M, ← sq, ← mul_assoc, ← pow_succ]
      rw [e]
      exact hlt 8 _ (by norm_num) (le_trans (mul_le_mul_left h T) hpT)
    · have e : M ^ 9 * T ^ 2 = M ^ 7 * (M * T) ^ 2 := by
        rw [mul_pow, ← mul_assoc, ← pow_add]
      rw [e]
      exact lt_of_le_of_lt (mul_le_mul_right (pow_le_pow_left' h 2) _)
        (hlt 7 _ (by norm_num) exponential_inverse_for_level_two.le)
  have h_18 : p * A < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hA (max_lt htX (max_lt (hlt 7 _ (by norm_num) m_ge_three.le) hc))
  have h_not_in_ball : p * B < X := by
    rw [mul_comm]
    exact lt_of_le_of_lt hB (max_lt htX (max_lt (hlt 7 _ (by norm_num) exponential_inverse_for_level_two.le) hc))
  have h : p * T < X := by
    refine lt_of_le_of_lt (mul_le_mul_right hT p) ?_
    rw [mul_max]
    exact max_lt h_18 h_not_in_ball
  exact absurd hXe (ne_of_lt h)

theorem derivation_form_cyclic_shift {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaled_cross_difference D δ ![b 2, b 3, b 0, b 1] 0 = scaled_cross_difference D δ b 2 := by
  simp only [scaled_cross_difference]
  congr 1
  simp only [three_by_three_determinant_minor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem derivation_form_reversal_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaled_cross_difference D δ ![b 3, b 2, b 1, b 0] 0 = - scaled_cross_difference D δ b 3 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem permutation_negation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) : scaled_cross_difference D δ ![b 1, b 0, b 3, b 2] 2 = - scaled_cross_difference D δ b 3 := by
  simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem contradiction_from_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (hs : sub_equiv_inductive D b) (z_sub_x_ne_zero : (8 : F) ≠ 0) (ht : w 2 < 1) (hX : X ≠ 0) (hM : term_qmmesj w b < 1)
    (hR : ¬ def_valuation_family_main_theorem_9 D w δ b) (hx : max (def_valuation_family_main_theorem_6 D w b * pair_sup D w b) (extended_model D w δ b 2 ^ 2) = X)
    (hn : sup_of_transformed_values D w δ b ≤ w 2 * X) : False := by
  obtain ⟨heq, kernel_nonzero_3, -, -⟩ := hs
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (kernel_nonzero_3 i)
  obtain ⟨n, hnA⟩ : ∃ n, norm_sup w b = n := ⟨_, rfl⟩
  obtain ⟨μ, h_mu_prop⟩ : ∃ μ, max (w (b 0)) (w (b 1)) = μ := ⟨_, rfl⟩
  have h0 : w (b 0) ≤ μ := h_mu_prop ▸ le_max_left _ _
  have h1 : w (b 1) ≤ μ := h_mu_prop ▸ le_max_right _ _
  have h_n_ge_four := max_norm_four_elements w b
  rw [hnA, h_mu_prop] at h_n_ge_four
  have corollary_Q : w (b 0) ≤ n := h_n_ge_four ▸ le_max_of_le_left h0
  have quadratic_form_real_part_nonnegativity : 0 < n := lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) corollary_Q
  have hem : term_qmmesj w b = μ / n := by unfold term_qmmesj; rw [hnA, h_mu_prop]
  have hμ : μ < n := by
    have h := hM
    rw [hem, div_lt_iff₀ quadratic_form_real_part_nonnegativity, one_mul] at h
    exact h
  have h23 : max (w (b 2)) (w (b 3)) = n := by
    rcases max_choice μ (max (w (b 2)) (w (b 3))) with h | h
    · rw [h] at h_n_ge_four; exact absurd h_n_ge_four (ne_of_gt hμ)
    · rw [h] at h_n_ge_four; exact h_n_ge_four.symm
  have h_delta_lt_2 : ∀ i, w (b i) < n → w (b i ^ 8) < n ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have h2n : w (b 2) = n := by
    by_contra hc
    have hl : w (b 2) < n := lt_of_le_of_ne (h23 ▸ le_max_left _ _) hc
    have h3 : w (b 3) = n := by
      rcases max_choice (w (b 2)) (w (b 3)) with h | h
      · rw [h] at h23; exact absurd h23 hc
      · rw [h] at h23; exact h23
    have e : b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 - b 0 ^ 8 := by linear_combination heq
    have h := congrArg w e
    rw [map_pow, h3] at h
    exact absurd h (ne_of_gt (valuation_sum_strict_bound_gamma_decomposition_valuation_comparison w _ _ _ _ (h_delta_lt_2 1 (lt_of_le_of_lt h1 hμ))
      (h_delta_lt_2 2 hl) (h_delta_lt_2 0 (lt_of_le_of_lt h0 hμ))))
  have h_arith_eq : w (b 3) = n := by
    by_contra hc
    have hl : w (b 3) < n := lt_of_le_of_ne (h23 ▸ le_max_right _ _) hc
    have e : b 2 ^ 8 = b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 := by linear_combination -heq
    have h := congrArg w e
    rw [map_pow, h2n] at h
    exact absurd h (ne_of_gt (valuation_sum_strict_bound_gamma_decomposition_valuation_comparison w _ _ _ _ (h_delta_lt_2 0 (lt_of_le_of_lt h0 hμ))
      (h_delta_lt_2 3 hl) (h_delta_lt_2 1 (lt_of_le_of_lt h1 hμ))))
  have global_presentation_existence_conjecture_trivial : ∀ (x : F) (k : ℕ), w (x / b 2 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h2n]
  have h_projection : ∀ (x : F) (k : ℕ), w (x / b 3 ^ k) = w x / n ^ k := fun x k => by
    rw [Valuation.map_div, map_pow, h_arith_eq]
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (x : Γ) (k : ℕ), x ≤ μ ^ k → x / n ^ k ≤ (μ / n) ^ k := fun x k h => by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have pfaffian_as_determinant_of_submatrix : ∀ i, w (b i) ≤ μ → w (b i / b 2) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h2n, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have h_unit_valuation : ∀ i, w (b i) ≤ μ → w (b i / b 3) ≤ μ / n := fun i h => by
    rw [Valuation.map_div, h_arith_eq, div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _
  have w_of_ratio_eq_one : w (b 3 / b 2) = 1 := by rw [Valuation.map_div, h2n, h_arith_eq, div_self quadratic_form_real_part_nonnegativity.ne']
  have h_w_div_eq_one : w (b 2 / b 3) = 1 := by rw [Valuation.map_div, h2n, h_arith_eq, div_self quadratic_form_real_part_nonnegativity.ne']
  have hT : ∀ i j, w (pairwise_wronskian D b i j) / n ^ 2 ≤ pair_sup D w b := fun i j => by
    unfold pair_sup
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))) _
  have hp : w (pairwise_wronskian D b 0 1) / n ^ 2 = def_valuation_family_main_theorem_6 D w b := by unfold def_valuation_family_main_theorem_6; rw [hnA]
  have hp' : w (pairwise_wronskian D b 1 0) / n ^ 2 = def_valuation_family_main_theorem_6 D w b := by
    rw [antisymmetry_of_bilinear_form, Valuation.map_neg, hp]
  have exponential_inverse_for_level_two : w (scaled_cross_difference D δ b 2) / n ^ 3 = extended_model D w δ b 2 := by unfold extended_model; rw [hnA]
  have m_ge_three : w (scaled_cross_difference D δ b 3) / n ^ 3 = extended_model D w δ b 3 := by unfold extended_model; rw [hnA]
  have hbe : ∀ x y : F, w x ≤ μ → w y ≤ μ → w (x ^ 8 - y ^ 8) / n ^ 8 ≤ (μ / n) ^ 8 :=
    fun x y hx hy => aeval_homogeneous_scaling_span_integrality_transcendence _ 8 ((Valuation.map_sub w _ _).trans
      (by rw [map_pow, map_pow]; exact max_le (pow_le_pow_left' hx 8) (pow_le_pow_left' hy 8)))
  unfold sup_of_transformed_values at hn
  have hk : ∀ k, Le_one_valuation_le_one D w δ (four_permutations k b) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k b)) (Finset.mem_univ k)) hn
  have b_zero_eq : ¬ w (b 0) = n := ne_of_lt (lt_of_le_of_lt h0 hμ)
  have h_eq_6 : ¬ w (b 1) = n := ne_of_lt (lt_of_le_of_lt h1 hμ)
  have one_minus_n_le_mu : μ ≤ n := hμ.le
  have pair_zero_eq_encode_decode_state : w (b 2 * def_valuation_family_main_theorem_5 D δ b) ≤ w 2 * X := by
    have h := hk 0
    rw [show four_permutations 0 b = b from rfl] at h
    unfold Le_one_valuation_le_one at h
    rw [hnA, ite_cond_eq_false _ _ (eq_false b_zero_eq), ite_cond_eq_true _ _ (eq_true h2n)]
      at h
    rwa [map_mul, h2n]
  have f1 : w (b 3 * def_valuation_family_main_theorem_5 D δ ![b 1, b 0, b 3, b 2]) ≤ w 2 * X := by
    have h := hk 1
    rw [show four_permutations 1 b = ![b 1, b 0, b 3, b 2] from rfl] at h
    have hA : norm_sup w ![b 1, b 0, b 3, b 2] = n := by
      rw [max_norm_four_elements]
      show max (max (w (b 1)) (w (b 0))) (max (w (b 3)) (w (b 2))) = n
      rw [h2n, h_arith_eq, max_self, max_eq_right (max_le (h1.trans one_minus_n_le_mu) (h0.trans one_minus_n_le_mu))]
    unfold Le_one_valuation_le_one at h
    rw [hA,
      ite_cond_eq_false _ _ (eq_false (show ¬ w (![b 1, b 0, b 3, b 2] 0) = n from h_eq_6)),
      ite_cond_eq_true _ _ (eq_true (show w (![b 1, b 0, b 3, b 2] 2) = n from h_arith_eq))] at h
    rwa [map_mul, h_arith_eq]
  have f2 : w (b 2 * def_valuation_family_main_theorem_4 D δ ![b 2, b 3, b 0, b 1]) ≤ w 2 * X := by
    have h := hk 2
    rw [show four_permutations 2 b = ![b 2, b 3, b 0, b 1] from rfl] at h
    have hA : norm_sup w ![b 2, b 3, b 0, b 1] = n := by
      rw [max_norm_four_elements]
      show max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) = n
      rw [h2n, h_arith_eq, max_self, max_eq_left (max_le (h0.trans one_minus_n_le_mu) (h1.trans one_minus_n_le_mu))]
    unfold Le_one_valuation_le_one at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 2, b 3, b 0, b 1] 0) = n from h2n))]
      at h
    rwa [map_mul, h2n]
  have parametric_hypotheses_imply_cardinality_bound : w (b 3 * def_valuation_family_main_theorem_4 D δ ![b 3, b 2, b 1, b 0]) ≤ w 2 * X := by
    have h := hk 3
    rw [show four_permutations 3 b = ![b 3, b 2, b 1, b 0] from rfl] at h
    have hA : norm_sup w ![b 3, b 2, b 1, b 0] = n := by
      rw [max_norm_four_elements]
      show max (max (w (b 3)) (w (b 2))) (max (w (b 1)) (w (b 0))) = n
      rw [h2n, h_arith_eq, max_self, max_eq_left (max_le (h1.trans one_minus_n_le_mu) (h0.trans one_minus_n_le_mu))]
    unfold Le_one_valuation_le_one at h
    rw [hA, ite_cond_eq_true _ _ (eq_true (show w (![b 3, b 2, b 1, b 0] 0) = n from h_arith_eq))]
      at h
    rwa [map_mul, h_arith_eq]
  have hb2 := kernel_nonzero_3 2
  have h_growth_bound_5 := kernel_nonzero_3 3
  have combined_index_type_admissible_pair_data_bundle : b 2 * def_valuation_family_main_theorem_5 D δ b = (b 0 / b 2) ^ 7 * (scaled_cross_difference D δ b 2 / b 2 ^ 3) ^ 2 +
      pairwise_wronskian D b 1 3 / b 2 ^ 2 * (b 3 / b 2) * (pairwise_wronskian D b 0 1 / b 2 ^ 2) +
      diff_eighth_powers b / b 2 ^ 8 * (b 0 / b 2) * (pairwise_wronskian D b 1 3 / b 2 ^ 2) ^ 2 := by
    unfold def_valuation_family_main_theorem_5; field_simp; ring
  have full_sum_bounds_and_degree_inequality : b 3 * def_valuation_family_main_theorem_5 D δ ![b 1, b 0, b 3, b 2] =
      (b 1 / b 3) ^ 7 * (scaled_cross_difference D δ ![b 1, b 0, b 3, b 2] 2 / b 3 ^ 3) ^ 2 +
      pairwise_wronskian D b 0 2 / b 3 ^ 2 * (b 2 / b 3) * (pairwise_wronskian D b 1 0 / b 3 ^ 2) +
      diff_eighth_powers ![b 1, b 0, b 3, b 2] / b 3 ^ 8 * (b 1 / b 3) * (pairwise_wronskian D b 0 2 / b 3 ^ 2) ^ 2 := by
    rw [show def_valuation_family_main_theorem_5 D δ ![b 1, b 0, b 3, b 2] = (b 1 ^ 7 * scaled_cross_difference D δ ![b 1, b 0, b 3, b 2] 2 ^ 2 +
      pairwise_wronskian D b 0 2 * (b 3 ^ 8 * b 2 * pairwise_wronskian D b 1 0 + diff_eighth_powers ![b 1, b 0, b 3, b 2] * b 1 * pairwise_wronskian D b 0 2)) /
        b 3 ^ 14 from rfl]
    field_simp; ring
  have doubled_fin : b 2 * def_valuation_family_main_theorem_4 D δ ![b 2, b 3, b 0, b 1] = (scaled_cross_difference D δ ![b 2, b 3, b 0, b 1] 0 / b 2 ^ 3) ^ 2 +
      b 3 / b 2 * (b 0 / b 2) * (pairwise_wronskian D b 3 1 / b 2 ^ 2) * (pairwise_wronskian D b 0 1 / b 2 ^ 2) := by
    rw [show def_valuation_family_main_theorem_4 D δ ![b 2, b 3, b 0, b 1] = (scaled_cross_difference D δ ![b 2, b 3, b 0, b 1] 0 ^ 2 +
      b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) / b 2 ^ 7 from rfl]
    field_simp
  have index_type_sum_torus_fourier_theta_series : b 3 * def_valuation_family_main_theorem_4 D δ ![b 3, b 2, b 1, b 0] = (scaled_cross_difference D δ ![b 3, b 2, b 1, b 0] 0 / b 3 ^ 3) ^ 2 +
      b 2 / b 3 * (b 1 / b 3) * (pairwise_wronskian D b 2 0 / b 3 ^ 2) * (pairwise_wronskian D b 1 0 / b 3 ^ 2) := by
    rw [show def_valuation_family_main_theorem_4 D δ ![b 3, b 2, b 1, b 0] = (scaled_cross_difference D δ ![b 3, b 2, b 1, b 0] 0 ^ 2 +
      b 2 * b 1 * pairwise_wronskian D b 2 0 * pairwise_wronskian D b 1 0) / b 3 ^ 7 from rfl]
    field_simp
  have e2 : extended_model D w δ b 2 ^ 2 ≤ max (w 2 * X) (μ / n * pair_sup D w b * def_valuation_family_main_theorem_6 D w b) := by
    have g := valuation_sum_bound_gamma_decomposition_valuation_comparison w _ _ _ _ f2 doubled_fin
    rw [map_pow, global_presentation_existence_conjecture_trivial, derivation_form_cyclic_shift, exponential_inverse_for_level_two] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, w_of_ratio_eq_one, one_mul, global_presentation_existence_conjecture_trivial, global_presentation_existence_conjecture_trivial, hp]
    exact mul_le_mul_left (mul_le_mul' (pfaffian_as_determinant_of_submatrix 0 h0) (hT 3 1)) _
  have ratio_bilinear_derivation_difference : extended_model D w δ b 3 ^ 2 ≤ max (w 2 * X) (μ / n * pair_sup D w b * def_valuation_family_main_theorem_6 D w b) := by
    have g := valuation_sum_bound_gamma_decomposition_valuation_comparison w _ _ _ _ parametric_hypotheses_imply_cardinality_bound index_type_sum_torus_fourier_theta_series
    rw [map_pow, h_projection, derivation_form_reversal_negation, Valuation.map_neg, m_ge_three] at g
    refine g.trans (max_le_max le_rfl ?_)
    rw [map_mul, map_mul, map_mul, h_w_div_eq_one, one_mul, h_projection, h_projection, hp']
    exact mul_le_mul_left (mul_le_mul' (h_unit_valuation 1 h1) (hT 2 0)) _
  have h_bound_53 : ∀ x y z : Γ, x ≤ (μ / n) ^ 8 → y ≤ μ / n → z ≤ pair_sup D w b →
      x * y * z ^ 2 ≤ (μ / n) ^ 9 * pair_sup D w b ^ 2 := fun x y z hx hy hz => by
    rw [pow_succ (μ / n) 8]
    exact mul_le_mul' (mul_le_mul' hx hy) (pow_le_pow_left' hz 2)
  have eB : w (pairwise_wronskian D b 1 3) / n ^ 2 * def_valuation_family_main_theorem_6 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * extended_model D w δ b 2 ^ 2) ((μ / n) ^ 9 * pair_sup D w b ^ 2)) := by
    have g := valuation_three_term_sum_bound w _ _ _ _ _ pair_zero_eq_encode_decode_state combined_index_type_admissible_pair_data_bundle
    rw [map_mul, map_mul, w_of_ratio_eq_one, mul_one, global_presentation_existence_conjecture_trivial, global_presentation_existence_conjecture_trivial, hp] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, global_presentation_existence_conjecture_trivial, exponential_inverse_for_level_two]
      exact mul_le_mul_left (pow_le_pow_left' (pfaffian_as_determinant_of_submatrix 0 h0) 7) _
    · rw [map_mul, map_mul, map_pow, global_presentation_existence_conjecture_trivial]
      exact h_bound_53 _ _ _ (hbe _ _ h0 h1) (pfaffian_as_determinant_of_submatrix 0 h0) (by rw [global_presentation_existence_conjecture_trivial]; exact hT 1 3)
  have eA : w (pairwise_wronskian D b 0 2) / n ^ 2 * def_valuation_family_main_theorem_6 D w b ≤ max (w 2 * X)
      (max ((μ / n) ^ 7 * extended_model D w δ b 3 ^ 2) ((μ / n) ^ 9 * pair_sup D w b ^ 2)) := by
    have g := valuation_three_term_sum_bound w _ _ _ _ _ f1 full_sum_bounds_and_degree_inequality
    rw [map_mul, map_mul, h_w_div_eq_one, mul_one, h_projection, h_projection, hp'] at g
    refine g.trans (max_le_max le_rfl (max_le_max ?_ ?_))
    · rw [map_mul, map_pow, map_pow, h_projection, permutation_negation, Valuation.map_neg, m_ge_three]
      exact mul_le_mul_left (pow_le_pow_left' (h_unit_valuation 1 h1) 7) _
    · rw [map_mul, map_mul, map_pow, h_projection]
      exact h_bound_53 _ _ _ (hbe _ _ h1 h0) (h_unit_valuation 1 h1) (by rw [h_projection]; exact hT 0 2)
  have hTm : pair_sup D w b ≤ max (w (pairwise_wronskian D b 0 2) / n ^ 2) (w (pairwise_wronskian D b 1 3) / n ^ 2) := by
    unfold pair_sup
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, max_mul_mul_right]
    refine mul_le_mul_left (Finset.sup_le fun q _ => ?_) _
    exact derivation_valuation_uniform_bound D w b heq z_sub_x_ne_zero μ n _ h0 h1 hμ h2n h_arith_eq (le_max_left _ _)
      (le_max_right _ _) q.1 q.2
  unfold def_valuation_family_main_theorem_9 at hR
  rw [ite_cond_eq_true _ _ (eq_true hM), hem] at hR
  rw [hem] at hM
  exact valuation_arithmetic_contradiction_gamma_decomposition_valuation_comparison _ X (μ / n) (pair_sup D w b) (def_valuation_family_main_theorem_6 D w b) (extended_model D w δ b 2) (extended_model D w δ b 3) _ _ ht
    hM hX hx hR e2 ratio_bilinear_derivation_difference eA eB hTm

theorem no_small_valuation_of_transformed (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X) :
    ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 := by
  intro q hq
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.base_valuation (algebraMap K F z) = 1 := valuation_of_8th_root_of_minus_one_gamma_decomposition_valuation_comparison_2 _ _ hz'
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at h
  have hex : ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 := ⟨q, hq⟩
  obtain ⟨hnR, hxi, lift_zeros_mod_nilpotent⟩ := ho
  unfold case_split_max_value at hxi
  unfold case_split_companion_value at lift_zeros_mod_nilpotent
  rw [dif_neg hnR, dif_pos hex] at hxi lift_zeros_mod_nilpotent
  rw [← derivation_norm_invariant_under_transform D S.base_valuation a z hζ hex.choose] at hxi
  have h_solution_exists := (h_module_ext K F D S.base_valuation S.δ0 a (algebraMap K F z) h2 S.alpha_idempotent_on_projection hz' hs hex.choose).1
  exact contradiction_from_valuation_bounds D S.base_valuation S.δ0 _ X h_solution_exists z_sub_x_ne_zero h2 ht.1.1 hex.choose_spec
    (fun h => hnR ⟨_, h⟩) (pow_left_injective (n := 2) (by norm_num) hxi) lift_zeros_mod_nilpotent

theorem cross_relation_via_orthogonality {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b E : Fin 4 → F) (alpha_is_integral : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0)
    (disc_formula : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0) (i j : Fin 4) :
    ∃ (s t : F) (k l : Fin 4), (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
      E i * three_by_three_determinant_minor D a b j = s * (E j * three_by_three_determinant_minor D a b i) +
        t * ((E 0 * b 0 + E 1 * b 1 + E 2 * b 2 + E 3 * b 3) * pairwise_wronskian D a k l) := by
  fin_cases i <;> fin_cases j
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [pairwise_wronskian]⟩
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * alpha_is_integral + (-a 2*b 3 + a 3*b 2) * disc_formula
  · refine ⟨1, 1, 1, 3, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 3) + b 3*D (a 1)) * alpha_is_integral + (-a 1*b 3 + a 3*b 1) * disc_formula
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * alpha_is_integral + (-a 1*b 2 + a 2*b 1) * disc_formula
  · refine ⟨-1, 1, 2, 3, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 2*D (a 3) + b 3*D (a 2)) * alpha_is_integral + (-a 2*b 3 + a 3*b 2) * disc_formula
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [pairwise_wronskian]⟩
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * alpha_is_integral + (a 0*b 3 - a 3*b 0) * disc_formula
  · refine ⟨1, -1, 0, 2, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 2) - b 2*D (a 0)) * alpha_is_integral + (a 0*b 2 - a 2*b 0) * disc_formula
  · refine ⟨1, -1, 1, 3, Or.inl rfl, Or.inr rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 1*D (a 3) - b 3*D (a 1)) * alpha_is_integral + (a 1*b 3 - a 3*b 1) * disc_formula
  · refine ⟨-1, -1, 0, 3, Or.inr rfl, Or.inr rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (b 0*D (a 3) - b 3*D (a 0)) * alpha_is_integral + (a 0*b 3 - a 3*b 0) * disc_formula
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [pairwise_wronskian]⟩
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * alpha_is_integral + (-a 0*b 1 + a 1*b 0) * disc_formula
  · refine ⟨-1, 1, 1, 2, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 1*D (a 2) + b 2*D (a 1)) * alpha_is_integral + (-a 1*b 2 + a 2*b 1) * disc_formula
  · refine ⟨1, 1, 0, 2, Or.inl rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 2) + b 2*D (a 0)) * alpha_is_integral + (-a 0*b 2 + a 2*b 0) * disc_formula
  · refine ⟨-1, 1, 0, 1, Or.inr rfl, Or.inl rfl, ?_⟩
    simp [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove]
    linear_combination (-b 0*D (a 1) + b 1*D (a 0)) * alpha_is_integral + (-a 0*b 1 + a 1*b 0) * disc_formula
  · exact ⟨1, 1, 0, 0, Or.inl rfl, Or.inl rfl, by simp [pairwise_wronskian]⟩

theorem exists_involution_permutation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ σ : Fin 4 → Fin 4, σ 0 = k ∧ (∀ i, σ (σ i) = i) ∧ four_permutations k a = a ∘ σ ∧
      (scaled_cross_difference D δ (four_permutations k a) 0 = scaled_cross_difference D δ a k ∨ scaled_cross_difference D δ (four_permutations k a) 0 = -scaled_cross_difference D δ a k) := by
  fin_cases k
  · exact ⟨![0, 1, 2, 3], rfl, by decide, by funext i; fin_cases i <;> rfl,
      Or.inl (by simp [four_permutations])⟩
  · refine ⟨![1, 0, 3, 2], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaled_cross_difference, three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring
  · refine ⟨![2, 3, 0, 1], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inl ?_⟩
    simp only [scaled_cross_difference, three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, swap_last_two]
    left
    ring
  · refine ⟨![3, 2, 1, 0], rfl, by decide, by funext i; fin_cases i <;> rfl, Or.inr ?_⟩
    simp only [scaled_cross_difference, three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove]
    ring

theorem invariant_under_involution {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : ∀ i, σ (σ i) = i) : norm_sup w (a ∘ σ) = norm_sup w a := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
    simpa [hσ] using h

theorem gamma_power_identity_gamma_decomposition_valuation_comparison (N x : Γ) : N ^ 8 * (x * N ^ 2) = N ^ 7 * (x * N ^ 3) := by
  simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem square_bound_on_gamma_decomposition_valuation_comparison (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (a : Fin 4 → F) (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (hs : sub_equiv_inductive D a)
    (hlt : pair_sup D w a < def_valuation_family_main_theorem_8 D w δ a) : def_valuation_family_main_theorem_8 D w δ a ^ 2 ≤ sup_of_transformed_values D w δ a := by
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hle : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have valuation_bound_submodule_2 : norm_sup w a ≠ 0 := by
    intro h0
    have h := hle 0
    rw [h0] at h
    exact hs.ne 0 ((map_eq_zero w).mp (le_antisymm h zero_le'))
  have h_intro_14 : ∀ n : ℕ, 0 < norm_sup w a ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n valuation_bound_submodule_2)
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (a i))
  have h_not_in_ideal : w (a i0) = norm_sup w a := kernel_preservation_bounded_height_polynomials_and_eigenform_exi.symm
  obtain ⟨ring_int_embedding, -, hj0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (extended_model D w δ a)
  have h_norm_quotient : w (scaled_cross_difference D δ a ring_int_embedding) = def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3 := by
    have h : def_valuation_family_main_theorem_8 D w δ a = extended_model D w δ a ring_int_embedding := hj0
    rw [h, extended_model, div_mul_cancel₀ _ (pow_ne_zero 3 valuation_bound_submodule_2)]
  have intertwining_structured_decomposition_partition_3 : ∀ k l, w (pairwise_wronskian D a k l) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
    intro k l
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (k, l))
  obtain ⟨E, hE⟩ : ∃ E : Fin 4 → F, E = ![a 0 ^ 7, -a 1 ^ 7, -a 2 ^ 7, a 3 ^ 7] := ⟨_, rfl⟩
  have e0 : E 0 = a 0 ^ 7 := by rw [hE]; rfl
  have e1 : E 1 = -a 1 ^ 7 := by rw [hE]; rfl
  have e2 : E 2 = -a 2 ^ 7 := by rw [hE]; rfl
  have ratio_bilinear_derivation_difference : E 3 = a 3 ^ 7 := by rw [hE]; rfl
  have pow_in_set : ∀ i, w (E i) = w (a i) ^ 7 := by
    intro i; fin_cases i <;> simp [e0, e1, e2, ratio_bilinear_derivation_difference]
  have alpha_is_integral : E 0 * a 0 + E 1 * a 1 + E 2 * a 2 + E 3 * a 3 = 0 := by
    rw [e0, e1, e2, ratio_bilinear_derivation_difference]; linear_combination hs.eq
  have disc_formula : E 0 * D (a 0) + E 1 * D (a 1) + E 2 * D (a 2) + E 3 * D (a 3) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, Nat.reduceSub, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat] at h
    rw [e0, e1, e2, ratio_bilinear_derivation_difference]
    have z_sub_x_ne_zero : (8 : F) * (a 0 ^ 7 * D (a 0) + -a 1 ^ 7 * D (a 1) + -a 2 ^ 7 * D (a 2) +
        a 3 ^ 7 * D (a 3)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp z_sub_x_ne_zero with h | h
    · norm_num at h
    · exact h
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = 4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
      a 2 ^ 7 * δ (a 2)) := ⟨_, rfl⟩
  have h_lift_decomposition : ∀ i, w (a i ^ 4) ≤ norm_sup w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left' (hle i) 4
  have hQ : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ norm_sup w a ^ 8 := by
    have fiber_product_construction : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
        (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
      rw [div_eq_iff two_ne_zero]; linear_combination (-1 : F) * hs.eq
    rw [fiber_product_construction]
    have hP := w.map_sub_le (h_lift_decomposition 0) (h_lift_decomposition 1)
    have hR := w.map_sub_le (h_lift_decomposition 0) (h_lift_decomposition 2)
    have q_ge_four := w.map_sub_le (w.map_sub_le (w.map_add_le (h_lift_decomposition 0) (h_lift_decomposition 3)) (h_lift_decomposition 1)) (h_lift_decomposition 2)
    have h_derived_series_le : norm_sup w a ^ 4 * norm_sup w a ^ 4 = norm_sup w a ^ 8 := by rw [← pow_add]
    refine w.map_add_le ?_ ?_
    · rw [map_mul, ← h_derived_series_le]; exact mul_le_mul' hP hR
    · rw [map_mul, ← h_derived_series_le]; exact mul_le_mul' q_ge_four (h_lift_decomposition 3)
  have h_card_sum_bound : w Y ≤ norm_sup w a ^ 8 := by
    have h_main_apply := (polynomial_evaluation_main_result K F w δ h2 hap).1 a hs.eq
    have hsplit : Y = (Y + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) -
        (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 := by ring
    rw [hsplit]
    refine w.map_sub_le ?_ hQ
    rw [hY]
    exact le_trans h_main_apply (mul_le_of_le_one_left' h2.le)
  obtain ⟨s, t, k, l, hs1, height_eq_one_when_in_ring, fiber_product_construction⟩ := cross_relation_via_orthogonality D a (δ ∘ a) E alpha_is_integral disc_formula i0 ring_int_embedding
  have h_decomp_6 : E i0 * scaled_cross_difference D δ a ring_int_embedding = s * (E ring_int_embedding * scaled_cross_difference D δ a i0) + t * (Y * pairwise_wronskian D a k l) := by
    simp only [scaled_cross_difference]
    rw [e0, e1, e2, ratio_bilinear_derivation_difference] at fiber_product_construction
    simp only [Function.comp_apply] at fiber_product_construction
    rw [hY]
    linear_combination 4 * fiber_product_construction
  have integrality_under_hasse_derivative_property : w s = 1 := by rcases hs1 with rfl | rfl <;> simp
  have htv : w t = 1 := by rcases height_eq_one_when_in_ring with rfl | rfl <;> simp
  have hlhs : w (E i0 * scaled_cross_difference D δ a ring_int_embedding) = norm_sup w a ^ 7 * (def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3) := by
    rw [map_mul, pow_in_set, h_not_in_ideal, h_norm_quotient]
  have poly_bound_3 : w (t * (Y * pairwise_wronskian D a k l)) ≤ norm_sup w a ^ 8 * (pair_sup D w a * norm_sup w a ^ 2) := by
    rw [map_mul, htv, one_mul, map_mul]; exact mul_le_mul' h_card_sum_bound (intertwining_structured_decomposition_partition_3 k l)
  have hstrict : norm_sup w a ^ 8 * (pair_sup D w a * norm_sup w a ^ 2) <
      norm_sup w a ^ 7 * (def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3) := by
    rw [gamma_power_identity_gamma_decomposition_valuation_comparison]
    exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hlt (h_intro_14 3)) (h_intro_14 7)
  have v_le_bound_expr : def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3 ≤ w (scaled_cross_difference D δ a i0) := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : w (s * (E ring_int_embedding * scaled_cross_difference D δ a i0)) < norm_sup w a ^ 7 * (def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3) := by
      rw [map_mul, integrality_under_hasse_derivative_property, one_mul, map_mul, pow_in_set]
      calc w (a ring_int_embedding) ^ 7 * w (scaled_cross_difference D δ a i0) ≤ norm_sup w a ^ 7 * w (scaled_cross_difference D δ a i0) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (hle ring_int_embedding) 7) zero_le'
        _ < norm_sup w a ^ 7 * (def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3) := mul_lt_mul_of_pos_left hcon (h_intro_14 7)
    have h2' := w.map_add (s * (E ring_int_embedding * scaled_cross_difference D δ a i0)) (t * (Y * pairwise_wronskian D a k l))
    rw [← h_decomp_6, hlhs] at h2'
    exact absurd h2' (not_le.mpr (max_lt h1 (lt_of_le_of_lt poly_bound_3 hstrict)))
  obtain ⟨σ, h_sigma_exists, h_involution, exists_compatible_beta, hmi⟩ := exists_involution_permutation D δ a i0
  have hb : norm_sup w (four_permutations i0 a) = norm_sup w a := by rw [exists_compatible_beta]; exact invariant_under_involution w a σ h_involution
  have corollary_Q : w (four_permutations i0 a 0) = norm_sup w (four_permutations i0 a) := by
    rw [hb, exists_compatible_beta, Function.comp_apply, h_sigma_exists, h_not_in_ideal]
  have h_valuation_norm_bound : def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3 ≤ w (scaled_cross_difference D δ (four_permutations i0 a) 0) := by
    rcases hmi with h | h <;> rw [h]
    · exact v_le_bound_expr
    · rw [Valuation.map_neg]; exact v_le_bound_expr
  have hbx : ∀ i, w (four_permutations i0 a i) ≤ norm_sup w a := fun i => by rw [exists_compatible_beta]; exact hle (σ i)
  have h_linear_comb_bound : ∀ x y, w (pairwise_wronskian D (four_permutations i0 a) x y) ≤ pair_sup D w a * norm_sup w a ^ 2 := fun x y => by
    rw [exists_compatible_beta]; exact intertwining_structured_decomposition_partition_3 (σ x) (σ y)
  have h_j_bound_2 : w (four_permutations i0 a 1 * four_permutations i0 a 2 * pairwise_wronskian D (four_permutations i0 a) 1 3 * pairwise_wronskian D (four_permutations i0 a) 2 3) <
      w (scaled_cross_difference D δ (four_permutations i0 a) 0 ^ 2) := by
    rw [map_pow]
    calc w (four_permutations i0 a 1 * four_permutations i0 a 2 * pairwise_wronskian D (four_permutations i0 a) 1 3 * pairwise_wronskian D (four_permutations i0 a) 2 3)
        ≤ norm_sup w a * norm_sup w a * (pair_sup D w a * norm_sup w a ^ 2) * (pair_sup D w a * norm_sup w a ^ 2) := by
          simp only [map_mul]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' (hbx 1) (hbx 2)) (h_linear_comb_bound 1 3)) (h_linear_comb_bound 2 3)
      _ = (pair_sup D w a * norm_sup w a ^ 3) ^ 2 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3) ^ 2 :=
          pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hlt (h_intro_14 3)) zero_le' two_ne_zero
      _ ≤ w (scaled_cross_difference D δ (four_permutations i0 a) 0) ^ 2 := pow_le_pow_left' h_valuation_norm_bound 2
  have norm_sq_eq_x : def_valuation_family_main_theorem_8 D w δ a ^ 2 ≤ Le_one_valuation_le_one D w δ (four_permutations i0 a) := by
    rw [Le_one_valuation_le_one, if_pos corollary_Q, hb, def_valuation_family_main_theorem_4, map_div₀, w.map_add_eq_of_lt_left h_j_bound_2,
      map_pow (w) (four_permutations i0 a 0),
      corollary_Q, hb, ← mul_div_assoc, le_div_iff₀ (h_intro_14 7)]
    calc def_valuation_family_main_theorem_8 D w δ a ^ 2 * norm_sup w a ^ 7 = norm_sup w a * (def_valuation_family_main_theorem_8 D w δ a * norm_sup w a ^ 3) ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ norm_sup w a * w (scaled_cross_difference D δ (four_permutations i0 a) 0 ^ 2) := by
          rw [map_pow]; exact mul_le_mul' le_rfl (pow_le_pow_left' h_valuation_norm_bound 2)
  exact le_trans norm_sq_eq_x (Finset.le_sup (f := fun k => Le_one_valuation_le_one D w δ (four_permutations k a)) (Finset.mem_univ i0))

theorem X_squared_equals_fourth_power (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) :
    X ^ 2 = pair_sup D S.base_valuation a ^ 4 := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have hR := ho.1
  have hE : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hxi : case_split_max_value D S.base_valuation S.δ0 a (algebraMap K F z) =
      max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    unfold case_split_max_value; rw [dif_neg hR, dif_neg hE]
  have lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 a := by
    unfold case_split_companion_value; rw [dif_neg hR, dif_neg hE]
  have hX := ho.2.1
  rw [hxi] at hX
  rcases le_or_gt (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) (pair_sup D S.base_valuation a) with hle | hlt
  · rw [max_eq_left hle] at hX; exact hX.symm
  · exfalso
    rw [max_eq_right hlt.le] at hX
    have hn := square_bound_on_gamma_decomposition_valuation_comparison polynomial_evaluation_main_result D S.base_valuation S.δ0 a h2 S.alpha_idempotent_on_projection hs hlt
    have hN := ho.2.2
    rw [lift_zeros_mod_nilpotent] at hN
    have hj0 : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hlt)
    have h_log_height_nonneg_3 : X ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hX
      exact hj0 ((pow_eq_zero_iff (by norm_num : (4 : ℕ) ≠ 0)).mp hX)
    have h_max_lt : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ^ 2 < X :=
      lt_of_le_of_lt (hn.trans hN) (mul_lt_of_lt_one_left (zero_lt_iff.mpr h_log_height_nonneg_3) h2)
    have h4 := pow_lt_pow_left₀ h_max_lt zero_le' two_ne_zero
    rw [← hX, ← pow_mul] at h4
    exact lt_irrefl _ h4

theorem strictly_monotone {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem preserves_order {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = valuation_int_part γ')
    (hlt : γ < γ') : log_cubed_bound γ < log_cubed_bound γ' := by
  rcases lt_trichotomy (log_cubed_bound γ) (log_cubed_bound γ') with hl | hl | hl
  · exact hl
  · exact absurd (gamma_injective_on_components h h' hl ho) (ne_of_lt hlt)
  · exact absurd (strictly_monotone h' h hl) (lt_asymm hlt)

theorem valuation_of_8th_root_of_minus_one_gamma_decomposition_valuation_comparison_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) : w (algebraMap K F z) = 1 := by
  have h1 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have z_sub_x_ne_zero : w (algebraMap K F z) ^ 8 = 1 := by
    rw [← Valuation.map_pow, h1, Valuation.map_neg, Valuation.map_one]
  rcases lt_trichotomy (w (algebraMap K F z)) 1 with h | h | h
  · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem equal_valuations_under_separation {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (a : Fin 4 → F) (hs : ∀ i, a i ≠ 0)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (d : S.Dir) :
    ∃ N : Γ, N ≠ 0 ∧ ∀ i, S.w d (a i) = N := by
  obtain ⟨j, -, hj⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => S.base_valuation (a i))
  have hj' : norm_sup S.base_valuation a = S.base_valuation (a j) := hj
  refine ⟨S.w d (a j), (Valuation.ne_zero_iff _).mpr (hs j), fun i => ?_⟩
  by_cases hij : a i - a j = 0
  · rw [sub_eq_zero.mp hij]
  have h0 : S.base_valuation (a i - a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr hij
  have k_nonneg : S.base_valuation (a j) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs j)
  have h1 : S.base_valuation (a i - a j) < S.base_valuation (a j) := hj' ▸ hO i j
  have h2 : log_cubed_bound (S.base_valuation (a i - a j)) < log_cubed_bound (S.base_valuation (a j)) :=
    preserves_order h0 k_nonneg (by rw [S.valuation_int_zero, S.valuation_int_zero]) h1
  have h3 : S.w d (a i - a j) < S.w d (a j) :=
    strictly_monotone ((Valuation.ne_zero_iff _).mpr hij)
      ((Valuation.ne_zero_iff _).mpr (hs j)) (by rw [S.size, S.size]; exact h2)
  calc S.w d (a i) = S.w d ((a i - a j) + a j) := by rw [sub_add_cancel]
    _ = S.w d (a j) := Valuation.map_add_eq_of_lt_right _ h3

theorem of_equal_valuations_2 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (hb : ∀ k, w (b k) = N) : term_qmmesj w b = 1 := by
  have hA : norm_sup w b = N := by
    unfold norm_sup
    simp only [hb]
    exact Finset.sup_const Finset.univ_nonempty N
  unfold term_qmmesj
  rw [hA, hb 0, hb 1, max_self]
  exact div_self hN

theorem valuation_of_elements {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : w ζ = 1) (N : Γ) (ha : ∀ k, w (a k) = N) (q : Fin 3 × Bool) (k : Fin 4) :
    w (permuted_b a ζ q k) = N := by
  obtain ⟨i, s⟩ := q
  have hf : ∀ k, w (flat_case_split ζ i a k) = N := by
    intro k
    fin_cases i <;> fin_cases k <;> simp [flat_case_split, ha, hζ]
  cases s <;> fin_cases k <;> simp [permuted_b, conditional_swap, swap_last_two, hf]

theorem no_small_valuation_of_transformed_all_directions (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) :
    ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 := by
  intro d q
  obtain ⟨N, hN, hw⟩ := equal_valuations_under_separation S a hs.ne hO d
  rw [of_equal_valuations_2 (S.w d) _ N hN
    (valuation_of_elements (S.w d) a _ (valuation_of_8th_root_of_minus_one_gamma_decomposition_valuation_comparison_3 (S.w d) z hz) N hw q)]
  exact lt_irrefl 1

theorem valuation_strict_mono_of_nonzero {γ γ' : Γ} (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') : γ < γ' := by
  by_cases h : γ = 0
  · rw [h]; exact zero_lt_iff.mpr h'
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem valuation_strict_mono_converse {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = valuation_int_part γ')
    (hlt : γ < γ') : log_cubed_bound γ < log_cubed_bound γ' := by
  rcases lt_trichotomy (log_cubed_bound γ) (log_cubed_bound γ') with hl | hl | hl
  · exact hl
  · exact absurd (gamma_injective_on_components h h' hl ho) (ne_of_lt hlt)
  · exact absurd (valuation_strict_mono_of_nonzero h hl) (not_lt_of_gt hlt)

theorem derivation_w_of_equal_valuations {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (d : S.Dir)
    (i : Fin 4) : S.w d (a i) = norm_sup (S.w d) a := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.base_valuation (a i))
  have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
  have hak : a k ≠ 0 := by
    intro h0
    have := hO k k
    rw [hk', h0] at this
    simp at this
  have hj : ∀ j, S.w d (a j) = S.w d (a k) := by
    intro j
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : a j - a k = 0
    · rw [hz, map_zero]; exact zero_lt_iff.mpr (by simpa using hak)
    apply valuation_strict_mono_of_nonzero (by simpa using hak)
    rw [S.size, S.size]
    apply valuation_strict_mono_converse (by simpa using hz) (by simpa using hak)
      (by rw [S.valuation_int_zero, S.valuation_int_zero])
    rw [← hk']; exact hO j k
  have hs : norm_sup (S.w d) a = S.w d (a k) := by
    unfold norm_sup
    simp only [hj]
    exact Finset.sup_const Finset.univ_nonempty _
  rw [hj i, hs]

theorem derivation_w_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (ζ : F) (X : Γ) (ht : Top S a ζ X)
    (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4) (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a ζ q) < 1)
    (hR : ∀ d q, ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a ζ q)) (d : S.Dir) :
    X ^ 2 ≤ pair_sup D (S.w d) a ^ 4 := by
  have zero_in_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hle : ∀ d, pair_sup D (S.w d) a ≤ pair_sup D S.base_valuation a := by
    intro d
    have h1 := ht.1.2.2.2 d
    unfold case_split_max_value at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR d q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := le_trans (pow_le_pow_left' (le_max_left _ (def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a)) 4) h1
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h2
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
  set g := pairwise_wronskian D a q.1 q.2 / (a q.1 * a q.2) with hg
  have complex_sign_to_zmod2 : ∀ v : Valuation F Γ, (∀ i, v (a i) = norm_sup v a) → v g ≤ pair_sup D v a := by
    intro v boolean_component_weight
    rw [hg, map_div₀, map_mul, boolean_component_weight, boolean_component_weight, ← pow_two, pair_sup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ q)) _
  have hg0 : S.base_valuation g = pair_sup D S.base_valuation a := by
    rw [hg, map_div₀, map_mul, zero_in_ideal, zero_in_ideal, ← pow_two, pair_sup]
    exact congrArg (· / norm_sup S.base_valuation a ^ 2) hq.symm
  have hY : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hgne : g ≠ 0 := by
    intro h0; apply hY; rw [← hg0, h0, map_zero]
  have h_nonneg_val_3 : ∀ d, S.w d g ≠ 0 := fun d => by simpa using hgne
  have specialized_chart_implication : ∀ d, 0 ≤ valuation_int_part (S.w d g) := by
    intro d
    have h1 : S.w d g ≤ pair_sup D S.base_valuation a :=
      le_trans (complex_sign_to_zmod2 (S.w d) (derivation_w_of_equal_valuations S a hO d)) (hle d)
    have h2 := (gamma_order_anti_lex (h_nonneg_val_3 d) hY (by rw [S.size, hg0])).mp h1
    rw [← hg0, S.valuation_int_zero] at h2
    exact h2
  have heq : S.w d g = pair_sup D S.base_valuation a :=
    gamma_injective_on_components (h_nonneg_val_3 d) hY (by rw [S.size, hg0]) (by rw [valuation_zero_when_nonneg S g specialized_chart_implication d, ← hg0, S.valuation_int_zero])
  rw [hB]
  apply pow_le_pow_left'
  rw [← heq]
  exact complex_sign_to_zmod2 (S.w d) (derivation_w_of_equal_valuations S a hO d)

theorem max_valuation_of_constant_tuple_gamma_decomposition_valuation_comparison {F : Type} [Field F] (v : Valuation F Γ) (c : Fin 4 → F) (t : Γ)
    (h : ∀ i, v (c i) = t) : norm_sup v c = t := by
  unfold norm_sup
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty _

theorem wronskian_ratio_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) :
    v (![pairwise_wronskian D a 2 3, pairwise_wronskian D a 1 3, pairwise_wronskian D a 1 2] q.1) / t ^ 2 ≤ cross_pair_norm D v (permuted_b a (algebraMap K F z) q) := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hc : ∀ i, v (permuted_b a (algebraMap K F z) q i) = t := by
    obtain ⟨i, s⟩ := q
    intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, hz, ht]
  unfold cross_pair_norm
  rw [max_valuation_of_constant_tuple_gamma_decomposition_valuation_comparison v _ t hc, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_left
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;>
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian, hD, Derivation.leibniz]
  all_goals
    have e : a 2 * (algebraMap K F z * D (a 1)) - algebraMap K F z * a 1 * D (a 2) =
        -algebraMap K F z * (a 1 * D (a 2) - a 2 * D (a 1)) := by ring
    rw [e, map_mul, Valuation.map_neg, hz, one_mul]
    simp

theorem non_degeneracy_from_wronskian_bound (h_module_ext : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K)
    (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4) (d : S.Dir) (q : Fin 3 × Bool)
    (hem : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) (g : F)
    (hg : S.w d g = pair_sup D S.base_valuation a) (hgn : S.w d g ≤ cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q)) :
    ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
  intro hR
  have hR' := hR
  unfold def_valuation_family_main_theorem_9 at hR'
  rw [if_neg hem] at hR'
  obtain ⟨-, -, hnn, -⟩ := hR'
  have h2 : S.w d 2 < 1 := by
    by_cases h_pow_le_pow_6 : S.w d (2 : F) = 0
    · rw [h_pow_le_pow_6]; exact zero_lt_one
    have h0 : S.base_valuation (2 : F) < 1 := by simpa using S.small
    have left_factor_ne_zero : (2 : F) ≠ 0 := fun h => h_pow_le_pow_6 (by rw [h, map_zero])
    apply valuation_strict_mono_of_nonzero one_ne_zero
    rw [S.size]
    have := valuation_strict_mono_converse (γ := S.base_valuation (2 : F)) (γ' := S.base_valuation 1) (by simpa using left_factor_ne_zero)
      (by simp) (by rw [S.valuation_int_zero, S.valuation_int_zero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_nat := (h_module_ext K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_exists_nat.1, hB] at hb
  have hz2 : (cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) *
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q)) ^ 2 ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
    unfold def_valuation_family_main_theorem_10
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have log_height_nonneg_2 : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hY : pair_sup D S.base_valuation a ≤ cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) := hg ▸ hgn
  have hpos : 0 < cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) :=
    lt_of_lt_of_le (zero_lt_iff.mpr log_height_nonneg_2) hY
  have hm : pair_sup D S.base_valuation a * pair_sup D S.base_valuation a <
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) * pair_sup D (S.w d) (permuted_b a (algebraMap K F z) q) :=
    lt_of_le_of_lt (mul_le_mul_left hY _)
      (mul_lt_mul_of_pos_left (lt_of_le_of_lt hY hnn) hpos)
  have exponential_inverse_for_level_two := pow_lt_pow_left₀ hm zero_le two_ne_zero
  have e : (pair_sup D S.base_valuation a * pair_sup D S.base_valuation a) ^ 2 = pair_sup D S.base_valuation a ^ 4 := by
    rw [← sq, ← pow_mul]
  rw [e] at exponential_inverse_for_level_two
  exact absurd (lt_of_lt_of_le exponential_inverse_for_level_two (le_trans hz2 hb)) (lt_irrefl _)

theorem valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : v (algebraMap K F z) = 1 := by
  have z_sub_x_ne_zero : v (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v (algebraMap K F z)) 1 with h | h | h
  · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem non_degeneracy_main (h_module_ext : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (ht : Top S a (algebraMap K F z) X) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hL : ∀ d (f : Fin 3), S.w d (![pairwise_wronskian D a 2 3 / (a 2 * a 3), pairwise_wronskian D a 1 3 / (a 1 * a 3),
      pairwise_wronskian D a 1 2 / (a 1 * a 2)] f) = pair_sup D S.base_valuation a) :
    ∀ d q, ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
  intro d q
  have ht' := derivation_w_of_equal_valuations S a hO d
  have independent_on_Z := wronskian_ratio_bound D (S.w d) a z (norm_sup (S.w d) a) (valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 _ z hz) ht' q
  refine non_degeneracy_from_wronskian_bound h_module_ext D S a z X hz hs ht hB d q (hC d q) _ (hL d q.1) ?_
  refine le_trans (le_of_eq ?_) independent_on_Z
  obtain ⟨i, s⟩ := q
  fin_cases i <;> simp [map_div₀, map_mul, ht', sq]

theorem valuation_of_perturbed_element {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (g : F) (κ : K) (Y : Γ)
    (hκ : S.base_valuation (algebraMap K F κ) = Y) (hg : S.base_valuation (g - algebraMap K F κ) < Y) (d : S.Dir) :
    S.w d g = Y := by
  have hY : Y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hg)
  have hc0 : algebraMap K F κ ≠ 0 := fun h => hY (by rw [← hκ, h, map_zero])
  have h_cast_nonneg : S.w d (algebraMap K F κ) ≠ 0 := by simpa using hc0
  have hcd : S.w d (algebraMap K F κ) = Y := by
    rw [← hκ]
    exact gamma_injective_on_components h_cast_nonneg (by simpa using hc0) (S.size _ _) (by rw [S.const, S.valuation_int_zero])
  rw [← hcd]
  apply Valuation.map_eq_of_sub_lt
  by_cases hz : g - algebraMap K F κ = 0
  · rw [hz, map_zero]; exact zero_lt_iff.mpr h_cast_nonneg
  apply valuation_strict_mono_of_nonzero h_cast_nonneg
  rw [S.size, S.size]
  exact valuation_strict_mono_converse (by simpa using hz) (by simpa using hc0) (by rw [S.valuation_int_zero, S.valuation_int_zero])
    (hκ ▸ hg)

namespace wronskian_tuple_approximation_bounds

theorem sup_invariant_under_equiv_wronskian_tuple_approximation_bounds {ι : Type} [Fintype ι] (e : ι ≃ ι) (f : ι → Γ) :
    (Finset.univ.sup fun i => f (e i)) = Finset.univ.sup f := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => Finset.le_sup (f := f) (Finset.mem_univ (e i))
  · refine Finset.sup_le fun i _ => ?_
    have h := Finset.le_sup (f := fun i => f (e i)) (Finset.mem_univ (e.symm i))
    simpa using h

theorem scaled_tuple_preserves_valuation_and_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c u : Fin 4 → F) (e : Fin 4 ≃ Fin 4)
    (hu : ∀ i, D (u i) = 0) (hw : ∀ i, w (u i) = 1) (hc : ∀ i, c i = u i * a (e i)) :
    norm_sup w c = norm_sup w a ∧ pair_sup D w c = pair_sup D w a := by
  have boolean_component_weight : ∀ i, w (c i) = w (a (e i)) := fun i => by rw [hc, map_mul, hw, one_mul]
  have hp : ∀ i j, w (pairwise_wronskian D c i j) = w (pairwise_wronskian D a (e i) (e j)) := by
    intro i j
    have h : pairwise_wronskian D c i j = u i * u j * pairwise_wronskian D a (e i) (e j) := by
      simp only [pairwise_wronskian, hc, Derivation.leibniz, hu, smul_zero, add_zero, smul_eq_mul]
      ring
    rw [h, map_mul, map_mul, hw, hw, one_mul, one_mul]
  have hn : norm_sup w c = norm_sup w a := by
    unfold norm_sup
    simp only [boolean_component_weight]
    exact sup_invariant_under_equiv_wronskian_tuple_approximation_bounds e (fun i => w (a i))
  refine ⟨hn, ?_⟩
  unfold pair_sup
  rw [hn]
  congr 1
  simp only [hp]
  exact sup_invariant_under_equiv_wronskian_tuple_approximation_bounds (e.prodCongr e) (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))

theorem wronskian_tuple_preserves_valuation_and_derivation {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (q : Fin 3 × Bool) :
    norm_sup w (permuted_b a (algebraMap K F z) q) = norm_sup w a ∧ pair_sup D w (permuted_b a (algebraMap K F z) q) = pair_sup D w a := by
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hu1 : ∀ i, D ((1 : Fin 4 → F) i) = 0 := fun i => by simp
  have hw1 : ∀ i, w ((1 : Fin 4 → F) i) = 1 := fun i => by simp
  have u_ne_zero_3 : ∀ i, D (![1, algebraMap K F z, 1, algebraMap K F z] i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hwz : ∀ i, w (![1, algebraMap K F z, 1, algebraMap K F z] i) = 1 := by
    intro i; fin_cases i <;> simp [hz]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact scaled_tuple_preserves_valuation_and_derivation D w a _ 1 ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
  · exact scaled_tuple_preserves_valuation_and_derivation D w a _ 1 ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
  · exact scaled_tuple_preserves_valuation_and_derivation D w a _ 1 ⟨![0, 2, 1, 3], ![0, 2, 1, 3], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
  · exact scaled_tuple_preserves_valuation_and_derivation D w a _ 1 ⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩
      hu1 hw1 (by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
  · exact scaled_tuple_preserves_valuation_and_derivation D w a _ _ ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
      u_ne_zero_3 hwz (by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
  · exact scaled_tuple_preserves_valuation_and_derivation D w a _ _ ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      u_ne_zero_3 hwz (by intro k; fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])

theorem wronskian_expression_strict_bound (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) < pair_sup D S.base_valuation a ^ 2 := by
  have kernel_nonzero_3 := hs.ne
  have zero_in_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hnA : norm_sup S.base_valuation a ≠ 0 := by rw [← zero_in_ideal 0]; simpa using kernel_nonzero_3 0
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have h_max_bound_4 : X ≤ pair_sup D S.base_valuation a ^ 2 := by
    have h : X ^ 2 ≤ (pair_sup D S.base_valuation a ^ 2) ^ 2 := by rw [hB, ← pow_mul]
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have hY : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have h_bound_plus_kappa : 0 < pair_sup D S.base_valuation a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hY)
  have lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) = sup_of_transformed_values D S.base_valuation S.δ0 a := by
    unfold case_split_companion_value
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq)]
  have norm_sq_eq_x : Le_one_valuation_le_one D S.base_valuation S.δ0 a ≤ sup_of_transformed_values D S.base_valuation S.δ0 a := by
    unfold sup_of_transformed_values
    exact Finset.le_sup (f := fun k => Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a)) (Finset.mem_univ 0)
  have scale_selection_trivial : Le_one_valuation_le_one D S.base_valuation S.δ0 a = norm_sup S.base_valuation a * S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 a) := by
    unfold Le_one_valuation_le_one; rw [if_pos (zero_in_ideal 0)]
  have analytic_approx : S.base_valuation (def_valuation_family_main_theorem_4 D S.δ0 a * a 0) < pair_sup D S.base_valuation a ^ 2 := by
    rw [map_mul, zero_in_ideal 0, mul_comm, ← scale_selection_trivial]
    calc Le_one_valuation_le_one D S.base_valuation S.δ0 a ≤ case_split_companion_value D S.base_valuation S.δ0 a (algebraMap K F z) := lift_zeros_mod_nilpotent ▸ norm_sq_eq_x
      _ ≤ S.base_valuation 2 * X := ht.2.2.1
      _ ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2 := mul_le_mul' le_rfl h_max_bound_4
      _ < pair_sup D S.base_valuation a ^ 2 := mul_lt_of_lt_one_left h_bound_plus_kappa h2
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j / (a i * a j)) ≤ pair_sup D S.base_valuation a := by
    intro i j
    rw [map_div₀, map_mul, zero_in_ideal, zero_in_ideal, ← pow_two, pair_sup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hu : ∀ i, S.base_valuation (a i / a 0 - 1) < 1 := by
    intro i
    have e : a i / a 0 - 1 = (a i - a 0) / a 0 := by field_simp [kernel_nonzero_3 0]
    rw [e, map_div₀, zero_in_ideal 0]
    exact (div_lt_one₀ (zero_lt_iff.mpr hnA)).mpr (hO i 0)
  have hm : ∀ x y : F, S.base_valuation (x - 1) < 1 → S.base_valuation (y - 1) < 1 → S.base_valuation (x * y - 1) < 1 := by
    intro x y hx hy
    have hy1 : S.base_valuation y = 1 := by
      have := Valuation.map_eq_of_sub_lt S.base_valuation (by rwa [map_one] : S.base_valuation (y - 1) < S.base_valuation 1)
      rwa [map_one] at this
    have e : x * y - 1 = (x - 1) * y + (y - 1) := by ring
    rw [e]
    apply Valuation.map_add_lt _ _ hy
    rw [map_mul, hy1, mul_one]; exact hx
  have hr1 : S.base_valuation (a 1 * a 2 * a 3 / a 0 ^ 3 - 1) < 1 := by
    have e : a 1 * a 2 * a 3 / a 0 ^ 3 = a 1 / a 0 * (a 2 / a 0) * (a 3 / a 0) := by
      field_simp [kernel_nonzero_3 0]
    rw [e]; exact hm _ _ (hm _ _ (hu 1) (hu 2)) (hu 3)
  have norm_inv_two_real_le_one : S.base_valuation (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) < 1 := by
    rw [Valuation.map_sub_swap, sq]; exact hm _ _ hr1 hr1
  have iterated_tower_bounds_2 : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3) * (pairwise_wronskian D a 2 3 / (a 2 * a 3)) *
      (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2)) < pair_sup D S.base_valuation a ^ 2 := by
    rw [map_mul, map_mul]
    calc _ ≤ pair_sup D S.base_valuation a * pair_sup D S.base_valuation a * S.base_valuation (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) :=
          mul_le_mul' (mul_le_mul' (intertwining_structured_decomposition_partition_3 1 3) (intertwining_structured_decomposition_partition_3 2 3)) le_rfl
      _ < pair_sup D S.base_valuation a * pair_sup D S.base_valuation a := mul_lt_of_lt_one_right (by rw [← sq]; exact h_bound_plus_kappa) norm_inv_two_real_le_one
      _ = pair_sup D S.base_valuation a ^ 2 := (sq _).symm
  have e : (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + pairwise_wronskian D a 1 3 / (a 1 * a 3) * (pairwise_wronskian D a 2 3 / (a 2 * a 3)) =
      def_valuation_family_main_theorem_4 D S.δ0 a * a 0 + pairwise_wronskian D a 1 3 / (a 1 * a 3) * (pairwise_wronskian D a 2 3 / (a 2 * a 3)) *
        (1 - (a 1 * a 2 * a 3 / a 0 ^ 3) ^ 2) := by
    simp only [def_valuation_family_main_theorem_4]
    field_simp [kernel_nonzero_3 0, kernel_nonzero_3 1, kernel_nonzero_3 2, kernel_nonzero_3 3]
    ring
  rw [e]
  exact Valuation.map_add_lt _ analytic_approx iterated_tower_bounds_2

theorem explicit_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaled_cross_difference D δ b 0 = 4 * (b 1 * D (b 2) * δ (b 3) - b 1 * δ (b 2) * D (b 3) - D (b 1) * b 2 * δ (b 3)
      + D (b 1) * δ (b 2) * b 3 + δ (b 1) * b 2 * D (b 3) - δ (b 1) * D (b 2) * b 3) ∧
    scaled_cross_difference D δ b 1 = 4 * (b 0 * D (b 2) * δ (b 3) - b 0 * δ (b 2) * D (b 3) - D (b 0) * b 2 * δ (b 3)
      + D (b 0) * δ (b 2) * b 3 + δ (b 0) * b 2 * D (b 3) - δ (b 0) * D (b 2) * b 3) ∧
    scaled_cross_difference D δ b 2 = 4 * (b 0 * D (b 1) * δ (b 3) - b 0 * δ (b 1) * D (b 3) - D (b 0) * b 1 * δ (b 3)
      + D (b 0) * δ (b 1) * b 3 + δ (b 0) * b 1 * D (b 3) - δ (b 0) * D (b 1) * b 3) ∧
    scaled_cross_difference D δ b 3 = 4 * (b 0 * D (b 1) * δ (b 2) - b 0 * δ (b 1) * D (b 2) - D (b 0) * b 1 * δ (b 2)
      + D (b 0) * δ (b 1) * b 2 + δ (b 0) * b 1 * D (b 2) - δ (b 0) * D (b 1) * b 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply] <;>
    simp [Fin.succAbove] <;> ring_nf

theorem wronskian_sign_match {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) (hq : q.1 ≠ 2)
    (k : Fin 4) : ∃ j, scaled_cross_difference D δ (permuted_b a ζ q) k = scaled_cross_difference D δ a j ∨ scaled_cross_difference D δ (permuted_b a ζ q) k = -scaled_cross_difference D δ a j := by
  obtain ⟨i, s⟩ := q
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2, h3⟩ := explicit_formula D δ (permuted_b a ζ (i, s))
  obtain ⟨permuted_u_nonzero, g1, g2, unit_valuation_of_u3⟩ := explicit_formula D δ a
  rcases hi with rfl | rfl <;> cases s <;> rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3] <;>
    simp only [permuted_b, conditional_swap, flat_case_split, swap_last_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Bool.false_eq_true, ite_false, ite_true] <;>
    first
    | (refine ⟨0, Or.inl ?_⟩; rw [permuted_u_nonzero] <;> ring1)
    | (refine ⟨0, Or.inr ?_⟩; rw [permuted_u_nonzero] <;> ring1)
    | (refine ⟨1, Or.inl ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨1, Or.inr ?_⟩; rw [g1] <;> ring1)
    | (refine ⟨2, Or.inl ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨2, Or.inr ?_⟩; rw [g2] <;> ring1)
    | (refine ⟨3, Or.inl ?_⟩; rw [unit_valuation_of_u3] <;> ring1)
    | (refine ⟨3, Or.inr ?_⟩; rw [unit_valuation_of_u3] <;> ring1)

theorem valuation_pow_diff_bound {F : Type} [Field F] (v : Valuation F Γ) (x y : F) (t : Γ)
    (hx : v x ≤ t) (hy : v y ≤ t) (hxy : v (x - y) < t) (n : ℕ) (hn : n ≠ 0) :
    v (x ^ n - y ^ n) < t ^ n := by
  rw [← geom_sum₂_mul, map_mul]
  have hs : v (∑ i ∈ Finset.range n, x ^ i * y ^ (n - 1 - i)) ≤ t ^ (n - 1) := by
    apply Valuation.map_sum_le
    intro i hi
    have hi' : i ≤ n - 1 := by have := Finset.mem_range.mp hi; omega
    rw [map_mul, map_pow, map_pow]
    calc v x ^ i * v y ^ (n - 1 - i) ≤ t ^ i * t ^ (n - 1 - i) :=
          mul_le_mul' (pow_le_pow_left' hx i) (pow_le_pow_left' hy _)
      _ = t ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have ht : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hxy)
  calc _ ≤ t ^ (n - 1) * v (x - y) := mul_le_mul' hs le_rfl
    _ < t ^ (n - 1) * t := mul_lt_mul_of_pos_left hxy (zero_lt_iff.mpr (pow_ne_zero _ ht))
    _ = t ^ n := by rw [← pow_succ]; congr 1; omega

theorem derivation_octic_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
    (hx : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2)) :
    a 0 ^ 7 * scaled_cross_difference D δ a 1 - a 1 ^ 7 * scaled_cross_difference D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        pairwise_wronskian D a 2 3 ∧
    a 0 ^ 7 * scaled_cross_difference D δ a 2 + a 2 ^ 7 * scaled_cross_difference D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        pairwise_wronskian D a 1 3 ∧
    a 0 ^ 7 * scaled_cross_difference D δ a 3 + a 3 ^ 7 * scaled_cross_difference D δ a 0 =
      4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
        pairwise_wronskian D a 1 2 := by
  obtain ⟨permuted_u_nonzero, g1, g2, unit_valuation_of_u3⟩ := explicit_formula D δ a
  refine ⟨?_, ?_, ?_⟩
  · rw [permuted_u_nonzero, g1, pairwise_wronskian]
    linear_combination (4 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3))) * hx -
      (4 * (a 2 * δ (a 3) - δ (a 2) * a 3)) * hd
  · rw [permuted_u_nonzero, g2, pairwise_wronskian]
    linear_combination (4 * (D (a 1) * δ (a 3) - δ (a 1) * D (a 3))) * hx -
      (4 * (a 1 * δ (a 3) - δ (a 1) * a 3)) * hd
  · rw [permuted_u_nonzero, unit_valuation_of_u3, pairwise_wronskian]
    linear_combination (4 * (D (a 1) * δ (a 2) - δ (a 1) * D (a 2))) * hx -
      (4 * (a 1 * δ (a 2) - δ (a 1) * a 2)) * hd

theorem valuation_M_minus_M0_bound {F : Type} [Field F] (v : Valuation F Γ) (x y M M0 η P s : F)
    (N pair_sup : Γ) (hs : s = 1 ∨ s = -1) (hx : v x = N) (hy : v y = N) (hxy : v (y - x) < N)
    (hN : N ≠ 0) (hep : pair_sup ≠ 0) (h2 : v 2 < 1) (omega1_relation : v M0 ≤ pair_sup * N ^ 3) (hη : v η < N ^ 8)
    (hP : v P ≤ pair_sup * N ^ 2) (fiber_product_construction : x ^ 7 * M + s * y ^ 7 * M0 = η * P) :
    v (M - M0) < pair_sup * N ^ 3 := by
  have hE : 0 < pair_sup * N ^ 3 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have implies_euclidean_plane : 0 < pair_sup * N ^ 2 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have field_extension_transfer : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hvs : v s = 1 := by rcases hs with rfl | rfl <;> simp
  have e1 : N ^ 8 * (pair_sup * N ^ 2) = N ^ 7 * (pair_sup * N ^ 3) := by
    have a1 : N ^ 8 = N ^ 7 * N := pow_succ N 7
    have a2 : N ^ 3 = N ^ 2 * N := pow_succ N 2
    rw [a1, a2]; ac_rfl
  have hA : v (η * P) < N ^ 7 * (pair_sup * N ^ 3) := by
    rw [map_mul, ← e1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hP zero_le) (mul_lt_mul_of_pos_right hη implies_euclidean_plane)
  have hB : v (s * (y ^ 7 - x ^ 7) * M0) < N ^ 7 * (pair_sup * N ^ 3) := by
    rw [map_mul, map_mul, hvs, one_mul]
    have hd := valuation_pow_diff_bound v y x N hy.le hx.le hxy 7 (by norm_num)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left omega1_relation zero_le) (mul_lt_mul_of_pos_right hd hE)
  have hC : v (M + s * M0) < pair_sup * N ^ 3 := by
    have e2 : x ^ 7 * (M + s * M0) = η * P - s * (y ^ 7 - x ^ 7) * M0 := by
      rw [← fiber_product_construction]; ring
    have h3 : v (x ^ 7 * (M + s * M0)) < N ^ 7 * (pair_sup * N ^ 3) := by
      rw [e2]; exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hA hB)
    rw [map_mul, map_pow, hx] at h3
    exact (mul_lt_mul_iff_right₀ field_extension_transfer).mp h3
  rcases hs with rfl | rfl
  · have ratio_bilinear_derivation_difference : M - M0 = (M + 1 * M0) - 2 * M0 := by ring
    rw [ratio_bilinear_derivation_difference]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _)      (max_lt hC ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left      omega1_relation zero_le) (mul_lt_of_lt_one_left hE h2)
  · have ratio_bilinear_derivation_difference : M - M0 = M + -1 * M0 := by ring
    rw [ratio_bilinear_derivation_difference]; exact hC

theorem valuation_separation_bound_wronskian_tuple_approximation_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) q) k - scaled_cross_difference D S.δ0 a 0) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := by
  intro q hq k
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have boolean_component_weight : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hm' : norm_sup S.base_valuation a = S.base_valuation (a m) := hm
    intro i
    rw [hm']
    apply Valuation.map_eq_of_sub_lt
    rw [← hm']; exact hO i m
  have hN : norm_sup S.base_valuation a ≠ 0 := by rw [← boolean_component_weight 0]; simpa using hs.ne 0
  have hep : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0; apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hE : 0 < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 :=
    zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have h2p : 0 < S.base_valuation (2 : F) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hjm : ∀ j, S.base_valuation (scaled_cross_difference D S.δ0 a j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := by
    have hxi := ho.2.1
    unfold case_split_max_value at hxi
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at hxi
    have hmax : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ≤ pair_sup D S.base_valuation a :=
      (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp hxi.le
    intro j
    have hmn : extended_model D S.base_valuation S.δ0 a j ≤ pair_sup D S.base_valuation a :=
      le_trans (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 a) (Finset.mem_univ j))
        (le_trans (le_max_right _ _) hmax)
    unfold extended_model at hmn
    exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hmn
  obtain ⟨e, he⟩ : ∃ e : F, e = a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4 := ⟨_, rfl⟩
  have h_lift_decomposition : ∀ i j, S.base_valuation (a i ^ 4 - a j ^ 4) < norm_sup S.base_valuation a ^ 4 := fun i j =>
    valuation_pow_diff_bound S.base_valuation _ _ _ (boolean_component_weight i).le (boolean_component_weight j).le (hO i j) 4 (by norm_num)
  have nonneg_eight_m0 : ∀ i, S.base_valuation (a i ^ 4) ≤ norm_sup S.base_valuation a ^ 4 := fun i => by rw [map_pow, boolean_component_weight]
  have hc : S.base_valuation (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) ≤ norm_sup S.base_valuation a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (nonneg_eight_m0 1) (nonneg_eight_m0 2)) (nonneg_eight_m0 0)
  have fiber_product_construction : e ^ 2 = 2 * -(e * (a 1 ^ 4 + a 2 ^ 4 - a 0 ^ 4) +
      (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [he]; linear_combination hs.eq
  have e2_intertwining : S.base_valuation e ^ 2 < S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 := by
    have hb : S.base_valuation e ^ 2 ≤ S.base_valuation 2 * max (S.base_valuation e * norm_sup S.base_valuation a ^ 4)
        (S.base_valuation (a 0 ^ 4 - a 1 ^ 4) * S.base_valuation (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [← map_pow, fiber_product_construction, map_mul, Valuation.map_neg]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ (le_of_eq (map_mul _ _ _)))
      rw [map_mul]
      exact mul_le_mul_of_nonneg_left hc zero_le
    have H_product_rule : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) * S.base_valuation (a 0 ^ 4 - a 2 ^ 4) < norm_sup S.base_valuation a ^ 8 := by
      have := mul_lt_mul'' (h_lift_decomposition 0 1) (h_lift_decomposition 0 2) zero_le zero_le
      rwa [← pow_add] at this
    have n_def_eq : 0 < S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 :=
      mul_pos h2p (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rcases le_total (S.base_valuation e * norm_sup S.base_valuation a ^ 4)
        (S.base_valuation (a 0 ^ 4 - a 1 ^ 4) * S.base_valuation (a 0 ^ 4 - a 2 ^ 4)) with hm | hm
    · rw [max_eq_right hm] at hb
      exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left H_product_rule h2p)
    · rw [max_eq_left hm] at hb
      by_cases he0 : S.base_valuation e = 0
      · rw [he0, zero_pow two_ne_zero]; exact n_def_eq
      have h1 : S.base_valuation e ≤ S.base_valuation 2 * norm_sup S.base_valuation a ^ 4 := by
        have h3 : S.base_valuation e * S.base_valuation e ≤ S.base_valuation e * (S.base_valuation 2 * norm_sup S.base_valuation a ^ 4) := by
          rw [← sq, mul_left_comm]; exact hb
        by_contra hlt
        exact absurd h3
          (not_le.mpr (mul_lt_mul_of_pos_left (not_le.mp hlt) (zero_lt_iff.mpr he0)))
      have bounded_rational_projection_from_linear_map : (S.base_valuation 2 * norm_sup S.base_valuation a ^ 4) ^ 2 = S.base_valuation 2 * (S.base_valuation 2 * norm_sup S.base_valuation a ^ 8) := by
        rw [mul_pow, ← pow_mul, sq, mul_assoc]
      calc S.base_valuation e ^ 2 ≤ (S.base_valuation 2 * norm_sup S.base_valuation a ^ 4) ^ 2 := pow_le_pow_left' h1 2
        _ = S.base_valuation 2 * (S.base_valuation 2 * norm_sup S.base_valuation a ^ 8) := bounded_rational_projection_from_linear_map
        _ < S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 := mul_lt_of_lt_one_left n_def_eq h2
  obtain ⟨η, hη⟩ : ∃ η : F, η = 4 * (a 0 ^ 7 * S.δ0 (a 0) + a 3 ^ 7 * S.δ0 (a 3) -
      a 1 ^ 7 * S.δ0 (a 1) - a 2 ^ 7 * S.δ0 (a 2)) := ⟨_, rfl⟩
  have hR1 := (polynomial_evaluation_main_result K F S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection).1 a hs.eq
  rw [← hη, ← he] at hR1
  have w_valuation_lt_one : S.base_valuation η < norm_sup S.base_valuation a ^ 8 := by
    have hsplit : η = (η + e ^ 2 / 2) - e ^ 2 / 2 := by ring
    rw [hsplit]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt hR1
        (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2)
    · rw [map_div₀, map_pow, div_lt_iff₀ h2p, mul_comm]; exact e2_intertwining
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    norm_num at h
    linear_combination h
  obtain ⟨choice_I2_lower_bound, choice_alpha_exponential_bound, choice_lower_bound⟩ := derivation_octic_identity D S.δ0 a hs.eq hd
  rw [← hη] at choice_I2_lower_bound choice_alpha_exponential_bound choice_lower_bound
  have intertwining_structured_decomposition_partition_3 : ∀ r s, S.base_valuation (pairwise_wronskian D a r s) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := by
    intro r s
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (r, s))
  have h_lift_preserves_pair : ∀ j, S.base_valuation (scaled_cross_difference D S.δ0 a j - scaled_cross_difference D S.δ0 a 0) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := by
    intro j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl
    · rw [sub_self, map_zero]; exact hE
    · exact valuation_M_minus_M0_bound S.base_valuation (a 0) (a 1) _ _ _ _ (-1) _ _ (Or.inr rfl) (boolean_component_weight 0) (boolean_component_weight 1)
        (hO 1 0) hN hep h2 (hjm 0) w_valuation_lt_one (intertwining_structured_decomposition_partition_3 2 3) (by rw [← choice_I2_lower_bound]; ring)
    · exact valuation_M_minus_M0_bound S.base_valuation (a 0) (a 2) _ _ _ _ 1 _ _ (Or.inl rfl) (boolean_component_weight 0) (boolean_component_weight 2)
        (hO 2 0) hN hep h2 (hjm 0) w_valuation_lt_one (intertwining_structured_decomposition_partition_3 1 3) (by rw [← choice_alpha_exponential_bound]; ring)
    · exact valuation_M_minus_M0_bound S.base_valuation (a 0) (a 3) _ _ _ _ 1 _ _ (Or.inl rfl) (boolean_component_weight 0) (boolean_component_weight 3)
        (hO 3 0) hN hep h2 (hjm 0) w_valuation_lt_one (intertwining_structured_decomposition_partition_3 1 2) (by rw [← choice_lower_bound]; ring)
  have cubic_diophantine_bound_for_helper_fn : ∀ j, S.base_valuation (scaled_cross_difference D S.δ0 a j - scaled_cross_difference D S.δ0 a 0) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 ∧
      S.base_valuation (-scaled_cross_difference D S.δ0 a j - scaled_cross_difference D S.δ0 a 0) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := by
    intro j
    refine ⟨h_lift_preserves_pair j, ?_⟩
    have e1 : -scaled_cross_difference D S.δ0 a j - scaled_cross_difference D S.δ0 a 0 =
        -(scaled_cross_difference D S.δ0 a j - scaled_cross_difference D S.δ0 a 0) - 2 * scaled_cross_difference D S.δ0 a 0 := by ring
    rw [e1]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact h_lift_preserves_pair j
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hjm 0) zero_le)
        (mul_lt_of_lt_one_left hE h2)
  obtain ⟨j, hj | hj⟩ := wronskian_sign_match D S.δ0 a (algebraMap K F z) q hq k <;> rw [hj]
  exacts [(cubic_diophantine_bound_for_helper_fn j).1, (cubic_diophantine_bound_for_helper_fn j).2]

theorem mul_lt_of_le_lt {x y A B : Γ} (hx : x ≤ A) (hy : y < B) (hA : 0 < A) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy hA)

theorem mul_lt_of_lt_le {x y A B : Γ} (hx : x < A) (hy : y ≤ B) (hB : 0 < B) :
    x * y < A * B :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_mul_of_pos_right hx hB)

theorem sq_lt_one_imp_lt_one {γ : Γ} (h : γ ^ 2 < 1) : γ < 1 := by
  by_contra hc
  exact absurd h (not_lt.mpr (one_le_pow₀ (not_lt.mp hc)))

theorem valuation_c_near_one_implies_le_one {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) : w c ≤ 1 := by
  have h := w.map_add (c - 1) 1
  rw [sub_add_cancel, map_one] at h
  exact le_trans h (max_le hc.le le_rfl)

theorem valuation_product_near_one_wronskian_tuple_approximation_bounds {F : Type} [Field F] (w : Valuation F Γ) {c d : F}
    (hc : w (c - 1) < 1) (hd : w (d - 1) < 1) : w (c * d - 1) < 1 := by
  have e : c * d - 1 = c * (d - 1) + (c - 1) := by ring
  rw [e]
  refine w.map_add_lt ?_ hc
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_mul' (valuation_c_near_one_implies_le_one w hc) le_rfl) (by rwa [one_mul])

theorem valuation_pow_near_one {F : Type} [Field F] (w : Valuation F Γ) {c : F}
    (hc : w (c - 1) < 1) (n : ℕ) : w (c ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact valuation_product_near_one_wronskian_tuple_approximation_bounds w ih hc

theorem valuation_neg_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {c : F} (hc : w (c - 1) < 1) : w (-c - 1) < 1 := by
  have e : -c - 1 = -(c - 1) - 2 := by ring
  rw [e]
  exact w.map_sub_lt (by rwa [Valuation.map_neg]) h2

theorem valuation_cx_minus_x_bound {F : Type} [Field F] (w : Valuation F Γ) {c x : F} {E : Γ}
    (hc : w (c - 1) < 1) (hx : w x ≤ E) (hE : E ≠ 0) : w (c * x - x) < E := by
  have e : c * x - x = (c - 1) * x := by ring
  rw [e, map_mul]
  by_cases h0 : w x = 0
  · rw [h0, mul_zero]; exact zero_lt_iff.mpr hE
  · exact lt_of_lt_of_le (by simpa using mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h0)) hx

theorem valuation_div_near_one_wronskian_tuple_approximation_bounds {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w (x - y) < w y) : w (x / y - 1) < 1 := by
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, div_lt_iff₀ (zero_lt_iff.mpr (by simpa using hy)), one_mul]
  exact h

theorem valuation_root_of_unity_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {ζ : F}
    (hz : ζ ^ 8 = -1) (h1 : w ζ = 1) : w (ζ - 1) < 1 := by
  have h3 : w (ζ ^ 4 + 1) < 1 := by
    apply sq_lt_one_imp_lt_one
    have e : (ζ ^ 4 + 1) ^ 2 = 2 * ζ ^ 4 := by linear_combination hz
    rw [← map_pow, e, map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  have h4 : w (ζ ^ 2 + 1) < 1 := by
    apply sq_lt_one_imp_lt_one
    have e : (ζ ^ 2 + 1) ^ 2 = (ζ ^ 4 + 1) + 2 * ζ ^ 2 := by ring
    rw [← map_pow, e]
    refine w.map_add_lt h3 ?_
    rw [map_mul, map_pow, h1, one_pow, mul_one]
    exact h2
  apply sq_lt_one_imp_lt_one
  have e : (ζ - 1) ^ 2 = (ζ ^ 2 + 1) - 2 * ζ := by ring
  rw [← map_pow, e]
  refine w.map_sub_lt h4 ?_
  rw [map_mul, h1, mul_one]
  exact h2

theorem valuation_delta_neg_two_over_two {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : approximation_sequence 2 w δ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) : w (δ (-2) / 2 + 1) < 1 := by
  have exists_lift_with_decomposition : w (2 : F) ≠ 0 := by simpa using h_pow_le_pow_6
  have e0 : δ 0 = 0 := by simpa using hap.mul 0 0
  have e1 : w (δ 1) ≤ w 2 := by
    have h := hap.mul 1 1
    simp only [Nat.cast_ofNat, mul_one, one_mul, map_one] at h
    have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
    rwa [e, Valuation.map_neg] at h
  have h_eventually_neg_one : w (δ (-1)) ≤ w 2 := by
    have h := hap.add 1 (-1)
    rw [add_neg_cancel, e0] at h
    simp only [Nat.cast_ofNat, map_one, Valuation.map_neg, max_self, mul_one] at h
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact w.map_sub_le (by rwa [Valuation.map_neg]) e1
  have central_idempotent_axioms_conclusion : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa using hap.prime
  have weight_inequality_2 : w (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) ≤ w 2 * w 2 := by
    have h := hap.mul (-1) 2
    simp only [Nat.cast_ofNat, Valuation.map_neg, map_one, one_mul] at h
    rwa [show (-1 : F) * 2 = -2 by ring] at h
  have hsum : w (δ (-2) + 2) ≤ w 2 * w 2 := by
    have e : δ (-2) + 2 = (δ (-2) - (-1) * δ 2 - 2 * δ (-1)) - (δ 2 - 2) + 2 * δ (-1) := by
      ring
    rw [e]
    refine w.map_add_le (w.map_sub_le weight_inequality_2 central_idempotent_axioms_conclusion) ?_
    rw [map_mul]
    exact mul_le_mul' le_rfl h_eventually_neg_one
  have e : δ (-2) / 2 + 1 = (δ (-2) + 2) / 2 := by field_simp
  rw [e, map_div₀]
  exact lt_of_le_of_lt ((div_le_iff₀ (zero_lt_iff.mpr exists_lift_with_decomposition)).mpr hsum) h2

theorem valuation_four_delta_zeta_near_one (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (h_pow_le_pow_6 : (2 : F) ≠ 0) (ζ : F) (hz : ζ ^ 8 = -1) (h1 : w ζ = 1)
    (hU : w (ζ - 1) < 1) : w (4 * δ ζ - 1) < 1 := by
  have hR := (polynomial_evaluation_main_result K F w δ h2 hap).2 ζ hU
  rw [hz, show (-1 : F) - 1 = -2 by norm_num] at hR
  have threshold_bound_indexing_construction : w (ζ ^ 2 - 1) ≤ 1 := (valuation_pow_near_one w hU 2).le
  have h_algebra_map_eq : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2))) ≤ w 2 := by
    refine max_le ?_ (max_le ?_ ?_)
    · rw [map_mul]; exact (mul_le_mul' le_rfl threshold_bound_indexing_construction).trans_eq (mul_one _)
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact (mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)
    · rw [Valuation.map_neg]
  have hA := valuation_delta_neg_two_over_two w δ hap h2 h_pow_le_pow_6
  have h3 : w (4 * ζ ^ 7 * δ ζ + ζ ^ 4) < 1 := by
    have e : 4 * ζ ^ 7 * δ ζ + ζ ^ 4 =
        (δ (-2) / 2 + 1) - (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
    rw [e]
    exact w.map_sub_lt hA (lt_of_le_of_lt (le_trans hR h_algebra_map_eq) h2)
  have e : 4 * δ ζ - 1 = -ζ * (4 * ζ ^ 7 * δ ζ + ζ ^ 4) + (ζ ^ 5 - 1) := by
    linear_combination (4 * δ ζ) * hz
  rw [e]
  refine w.map_add_lt ?_ (valuation_pow_near_one w hU 5)
  rw [map_mul, Valuation.map_neg, h1, one_mul]
  exact h3

theorem valuation_approximation_sum_bound {F : Type} [Field F] (w : Valuation F Γ) {E : Γ} (hE : E ≠ 0)
    (M m m0 c1 c2 degree_bound_with_growth T R : F) (he : M = c1 * m + c2 * degree_bound_with_growth + R) (hc1 : w (c1 - 1) < 1)
    (norm_inv_two_complex_le_one : w (c2 - 1) < 1) (hm : w m ≤ E) (hmm : w (m - m0) < E) (hD : w degree_bound_with_growth ≤ E)
    (h_d_in_adjoin : w (degree_bound_with_growth - T) < E) (hR : w R < E) : w (M - (m0 + T)) < E := by
  have e : M - (m0 + T) = (c1 * m - m) + (m - m0) + (c2 * degree_bound_with_growth - degree_bound_with_growth) + (degree_bound_with_growth - T) + R := by
    rw [he]; ring
  rw [e]
  refine w.map_add_lt (w.map_add_lt (w.map_add_lt (w.map_add_lt ?_ hmm) ?_) h_d_in_adjoin) hR
  · exact valuation_cx_minus_x_bound w hc1 hm hE
  · exact valuation_cx_minus_x_bound w norm_inv_two_complex_le_one hD hE

theorem shift_by_two_wronskian_tuple_approximation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaled_cross_difference D δ (swap_last_two b) k = scaled_cross_difference D δ b (k + 2) := by
  simp only [scaled_cross_difference]
  congr 1
  fin_cases k <;> simp [three_by_three_determinant_minor, swap_last_two, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem scaled_tuple_index_0 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaled_cross_difference D δ (flat_case_split ζ 2 a) 0 = -ζ ^ 2 * scaled_cross_difference D δ a 0 + (-4 * ζ * δ ζ) * (a 2 * pairwise_wronskian D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * pairwise_wronskian D a 3 2 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * pairwise_wronskian D a 2 1) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, flat_case_split, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem scaled_tuple_index_1 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaled_cross_difference D δ (flat_case_split ζ 2 a) 1 = -ζ * scaled_cross_difference D δ a 3 + (4 * δ ζ) * (a 1 * pairwise_wronskian D a 0 2) +
      4 * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * pairwise_wronskian D a 0 2) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, flat_case_split, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem scaled_tuple_index_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaled_cross_difference D δ (flat_case_split ζ 2 a) 2 = -ζ ^ 2 * scaled_cross_difference D δ a 2 + (4 * ζ * δ ζ) * (a 0 * pairwise_wronskian D a 1 3) +
      4 * ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * pairwise_wronskian D a 0 3 +
        (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * pairwise_wronskian D a 1 0) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, flat_case_split, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem scaled_tuple_index_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) :
    scaled_cross_difference D δ (flat_case_split ζ 2 a) 3 = -ζ * scaled_cross_difference D δ a 1 + (-4 * δ ζ) * (a 3 * pairwise_wronskian D a 0 2) +
      4 * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * pairwise_wronskian D a 2 0) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, flat_case_split, pairwise_wronskian, Matrix.det_fin_three, Fin.succAbove, Derivation.leibniz, hD]
  ring

theorem approximation_bound_for_scaled_tuple (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) q) k - scaled_cross_difference D S.δ0 a 0) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3) :
    ∀ s k, S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) (2, s)) k - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) <
      pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := by
  have hζ1 : S.base_valuation (algebraMap K F z) = 1 := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 _ z hz
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hDz : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have h80 : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have ha0 := hs.ne 0
  have imaginary_part_inequality := hs.ne 1
  have main_implication_one_holds_number_theoretic_transfer := hs.ne 2
  have analytic_equiv_property_implication := hs.ne 3
  have zero_in_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have hN : norm_sup S.base_valuation a ≠ 0 := by rw [← zero_in_ideal 0]; simpa using ha0
  have h_intro_14 : 0 < norm_sup S.base_valuation a := zero_lt_iff.mpr hN
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := by
    intro i j
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    have h := intertwining_structured_decomposition_partition_3 0 1
    rw [h0, zero_mul] at h
    exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) (by simpa using le_antisymm h zero_le)
  set E := pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 with h_e_def
  have hE : E ≠ 0 := mul_ne_zero hep (pow_ne_zero 3 hN)
  have h_trunc_error_bound : 0 < E := zero_lt_iff.mpr hE
  have hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a := by
    have h := ht.2.1
    unfold case_split_max_value at h
    rw [dif_neg ho.1, dif_neg (fun ⟨q, hq⟩ => hA q hq), hB] at h
    have h' := le_trans (pow_le_pow_left' (le_max_right (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a)) 4) h.le
    exact (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h'
  have hmi : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 a k) ≤ E := by
    intro k
    have h1 : extended_model D S.base_valuation S.δ0 a k ≤ pair_sup D S.base_valuation a :=
      le_trans (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 a) (Finset.mem_univ k)) hjm
    rw [extended_model, div_le_iff₀ (pow_pos h_intro_14 3)] at h1
    exact h1
  have omega1_relation : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 a k - scaled_cross_difference D S.δ0 a 0) < E := by
    intro k
    simpa [permuted_b, conditional_swap, flat_case_split] using hM (0, false) (by decide) k
  have h_kronecker_delta_lt_one : S.base_valuation (algebraMap K F z - 1) < 1 := valuation_root_of_unity_near_one S.base_valuation h2 hz' hζ1
  have delta_index_lt_one_2 : S.base_valuation (4 * S.δ0 (algebraMap K F z) - 1) < 1 :=
    valuation_four_delta_zeta_near_one polynomial_evaluation_main_result (K := K) S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection h_pow_le_pow_6 _ hz' hζ1 h_kronecker_delta_lt_one
  have hr : ∀ i, S.base_valuation (a i / a 0 - 1) < 1 := fun i =>
    valuation_div_near_one_wronskian_tuple_approximation_bounds S.base_valuation ha0 (by rw [zero_in_ideal 0]; exact hO i 0)
  have hNN : ∀ x : Γ, x ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 → norm_sup S.base_valuation a * x ≤ E := by
    intro x hx
    calc norm_sup S.base_valuation a * x ≤ norm_sup S.base_valuation a * (pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2) := mul_le_mul' le_rfl hx
      _ = E := by rw [h_e_def, mul_left_comm, ← pow_succ']
  have h_obtain_mid : ∀ i j l, S.base_valuation (a i * pairwise_wronskian D a j l) ≤ E := by
    intro i j l
    rw [map_mul, zero_in_ideal]
    exact hNN _ (intertwining_structured_decomposition_partition_3 j l)
  set T := a 0 ^ 3 * (pairwise_wronskian D a 1 3 / (a 1 * a 3)) with hT
  have h_t_upper_bound : S.base_valuation T ≤ E := by
    rw [hT, map_mul, map_pow, map_div₀, map_mul]
    simp only [zero_in_ideal]
    have h1 : S.base_valuation (pairwise_wronskian D a 1 3) / (norm_sup S.base_valuation a * norm_sup S.base_valuation a) ≤ pair_sup D S.base_valuation a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
      exact intertwining_structured_decomposition_partition_3 1 3
    rw [h_e_def, mul_comm (pair_sup D S.base_valuation a)]
    exact mul_le_mul' le_rfl h1
  have h_deriv_ne_zero : ∀ i, S.base_valuation (a i * pairwise_wronskian D a 1 3 - T) < E := by
    intro i
    have e : a i * pairwise_wronskian D a 1 3 = (a i / a 0 * (a 1 / a 0 * (a 3 / a 0))) * T := by
      rw [hT]; field_simp
    rw [e]
    exact valuation_cx_minus_x_bound S.base_valuation
      (valuation_product_near_one_wronskian_tuple_approximation_bounds S.base_valuation (hr i) (valuation_product_near_one_wronskian_tuple_approximation_bounds S.base_valuation (hr 1) (hr 3)))
      h_t_upper_bound hE
  have hSd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have h := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have h' : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by
      norm_num at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' h80
    · exact h''
  have hW : a 0 ^ 7 * a 1 * a 3 * pairwise_wronskian D a 0 2 - a 0 ^ 8 * a 2 * pairwise_wronskian D a 1 3 =
      (a 1 ^ 8 - a 0 ^ 8) * (a 2 * pairwise_wronskian D a 1 3) - (a 0 ^ 8 - a 2 ^ 8) * (a 1 * pairwise_wronskian D a 2 3) := by
    simp only [pairwise_wronskian]
    linear_combination (-(a 1 * a 2 * a 3)) * hSd + (a 1 * a 2 * D (a 3)) * hs.eq
  have z_sub_x_ne_zero : ∀ i, S.base_valuation (a i ^ 8 - a 0 ^ 8) < norm_sup S.base_valuation a ^ 8 := by
    intro i
    have e : a i ^ 8 = (a i / a 0) ^ 8 * a 0 ^ 8 := by field_simp
    rw [e]
    exact valuation_cx_minus_x_bound S.base_valuation (valuation_pow_near_one S.base_valuation (hr i) 8)
      (le_of_eq (by rw [map_pow, zero_in_ideal])) (pow_ne_zero 8 hN)
  have h_bound_48 : S.base_valuation (a 0 ^ 7 * a 1 * a 3 * pairwise_wronskian D a 0 2 - a 0 ^ 8 * a 2 * pairwise_wronskian D a 1 3) <
      norm_sup S.base_valuation a ^ 8 * E := by
    rw [hW]
    refine S.base_valuation.map_sub_lt ?_ ?_
    · rw [map_mul]; exact mul_lt_of_lt_le (z_sub_x_ne_zero 1) (h_obtain_mid 2 1 3) h_trunc_error_bound
    · rw [map_mul, Valuation.map_sub_swap]
      exact mul_lt_of_lt_le (z_sub_x_ne_zero 2) (h_obtain_mid 1 2 3) h_trunc_error_bound
  have kronecker_delta_lt_e : ∀ i, S.base_valuation (a i * pairwise_wronskian D a 0 2 - T) < E := by
    intro i
    have e : a i * pairwise_wronskian D a 0 2 - T =
        a i * (a 0 ^ 7 * a 1 * a 3 * pairwise_wronskian D a 0 2 - a 0 ^ 8 * a 2 * pairwise_wronskian D a 1 3) /
          (a 0 ^ 7 * a 1 * a 3) + ((a i / a 0 * (a 2 / a 0)) * T - T) := by
      rw [hT]; field_simp; ring
    rw [e]
    refine S.base_valuation.map_add_lt ?_ (valuation_cx_minus_x_bound S.base_valuation
      (valuation_product_near_one_wronskian_tuple_approximation_bounds S.base_valuation (hr i) (hr 2)) h_t_upper_bound hE)
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow]
    simp only [zero_in_ideal]
    rw [div_lt_iff₀ (zero_lt_iff.mpr (by simp [hN]))]
    calc norm_sup S.base_valuation a * S.base_valuation (a 0 ^ 7 * a 1 * a 3 * pairwise_wronskian D a 0 2 - a 0 ^ 8 * a 2 * pairwise_wronskian D a 1 3)
        < norm_sup S.base_valuation a * (norm_sup S.base_valuation a ^ 8 * E) := mul_lt_mul_of_pos_left h_bound_48 h_intro_14
      _ = E * (norm_sup S.base_valuation a ^ 7 * norm_sup S.base_valuation a * norm_sup S.base_valuation a) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have computable_bound_existence_established : ∀ i j l, S.base_valuation ((S.δ0 (algebraMap K F z * a i) - algebraMap K F z * S.δ0 (a i) -
      a i * S.δ0 (algebraMap K F z)) * pairwise_wronskian D a j l) ≤ S.base_valuation 2 * E := by
    intro i j l
    have h := S.alpha_idempotent_on_projection.mul (algebraMap K F z) (a i)
    simp only [Nat.cast_ofNat] at h
    rw [hζ1, one_mul, zero_in_ideal] at h
    rw [map_mul, h_e_def]
    calc _ ≤ S.base_valuation 2 * norm_sup S.base_valuation a * (pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2) := mul_le_mul' h (intertwining_structured_decomposition_partition_3 j l)
      _ = S.base_valuation 2 * (pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3) := by
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_kronecker_le_one : S.base_valuation (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have r_ge_four : ∀ x : F, S.base_valuation x ≤ S.base_valuation 2 * E →
      S.base_valuation (4 * x) < E ∧ S.base_valuation (4 * algebraMap K F z * x) < E := by
    intro x hx
    have hx' : S.base_valuation x < E :=
      lt_of_le_of_lt hx (by simpa using mul_lt_mul_of_pos_right h2 h_trunc_error_bound)
    constructor
    · rw [map_mul]; exact lt_of_le_of_lt ((mul_le_mul' h_kronecker_le_one le_rfl).trans_eq (one_mul _)) hx'
    · rw [map_mul, map_mul, hζ1, mul_one]
      exact lt_of_le_of_lt ((mul_le_mul' h_kronecker_le_one le_rfl).trans_eq (one_mul _)) hx'
  have hc1 : S.base_valuation (-algebraMap K F z - 1) < 1 := valuation_neg_near_one S.base_valuation h2 h_kronecker_delta_lt_one
  have norm_inv_two_complex_le_one : S.base_valuation (-algebraMap K F z ^ 2 - 1) < 1 :=
    valuation_neg_near_one S.base_valuation h2 (valuation_pow_near_one S.base_valuation h_kronecker_delta_lt_one 2)
  have v_le_bound_expr : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (flat_case_split (algebraMap K F z) 2 a) k -
      (scaled_cross_difference D S.δ0 a 0 + T)) < E := by
    intro k
    fin_cases k
    · refine valuation_approximation_sum_bound S.base_valuation hE _ _ _ _ _ _ _ _
        (scaled_tuple_index_0 D S.δ0 a _ hDz) norm_inv_two_complex_le_one ?_ (hmi 0) (omega1_relation 0) (h_obtain_mid 2 1 3)
        (h_deriv_ne_zero 2) (r_ge_four _ (S.base_valuation.map_add_le (computable_bound_existence_established 1 3 2) (computable_bound_existence_established 3 2 1))).2
      rw [show -4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        -(algebraMap K F z * (4 * S.δ0 (algebraMap K F z))) by ring]
      exact valuation_neg_near_one S.base_valuation h2 (valuation_product_near_one_wronskian_tuple_approximation_bounds S.base_valuation h_kronecker_delta_lt_one delta_index_lt_one_2)
    · exact valuation_approximation_sum_bound S.base_valuation hE _ _ _ _ _ _ _ _
        (scaled_tuple_index_1 D S.δ0 a _ hDz) hc1 delta_index_lt_one_2 (hmi 3) (omega1_relation 3) (h_obtain_mid 1 0 2)
        (kronecker_delta_lt_e 1) (r_ge_four _ (computable_bound_existence_established 1 0 2)).1
    · refine valuation_approximation_sum_bound S.base_valuation hE _ _ _ _ _ _ _ _
        (scaled_tuple_index_2 D S.δ0 a _ hDz) norm_inv_two_complex_le_one ?_ (hmi 2) (omega1_relation 2) (h_obtain_mid 0 1 3)
        (h_deriv_ne_zero 0) (r_ge_four _ (S.base_valuation.map_add_le (computable_bound_existence_established 1 0 3) (computable_bound_existence_established 3 1 0))).2
      rw [show 4 * algebraMap K F z * S.δ0 (algebraMap K F z) =
        algebraMap K F z * (4 * S.δ0 (algebraMap K F z)) by ring]
      exact valuation_product_near_one_wronskian_tuple_approximation_bounds S.base_valuation h_kronecker_delta_lt_one delta_index_lt_one_2
    · refine valuation_approximation_sum_bound S.base_valuation hE _ _ _ _ _ _ _ _
        (scaled_tuple_index_3 D S.δ0 a _ hDz) hc1 ?_ (hmi 1) (omega1_relation 1) (h_obtain_mid 3 0 2)
        (kronecker_delta_lt_e 3) (r_ge_four _ (computable_bound_existence_established 3 2 0)).1
      rw [show -4 * S.δ0 (algebraMap K F z) = -(4 * S.δ0 (algebraMap K F z)) by ring]
      exact valuation_neg_near_one S.base_valuation h2 delta_index_lt_one_2
  intro s k
  cases s
  · have hc : permuted_b a (algebraMap K F z) (2, false) = flat_case_split (algebraMap K F z) 2 a := by
      simp [permuted_b, conditional_swap]
    rw [hc]
    exact v_le_bound_expr k
  · have hc : permuted_b a (algebraMap K F z) (2, true) = swap_last_two (flat_case_split (algebraMap K F z) 2 a) := by
      simp [permuted_b, conditional_swap]
    rw [hc, shift_by_two_wronskian_tuple_approximation_bounds]
    exact v_le_bound_expr (k + 2)

theorem valuation_mul_lt_of_le_lt_one {x Y e : Γ} (hx : x ≤ Y) (he : e < 1) (hY : Y ≠ 0) :
    x * e < Y := by
  by_cases h0 : x = 0
  · rw [h0, zero_mul]; exact zero_lt_iff.mpr hY
  calc x * e < x * 1 := mul_lt_mul_of_pos_left he (zero_lt_iff.mpr h0)
    _ = x := mul_one x
    _ ≤ Y := hx

theorem valuation_pow_minus_one_bound_wronskian_tuple_approximation_bounds {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (hB1 : w B = 1) (h : w (B - 1) < 1) (n : ℕ) : w (B ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show B ^ (n + 1) - 1 = B * (B ^ n - 1) + (B - 1) by ring]
    apply Valuation.map_add_lt _ _ h
    rw [map_mul, hB1, one_mul]
    exact ih

theorem valuation_mul_lt_one_wronskian_tuple_approximation_bounds {x y : Γ} (hx : x < 1) (hy : y ≤ 1) : x * y < 1 :=
  lt_of_le_of_lt (mul_le_mul' le_rfl hy) (by rwa [mul_one])

theorem index_zero_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaled_cross_difference D δ b 0 = 4 * (b 1 * (D (b 2) * δ (b 3) - δ (b 2) * D (b 3)) -
      D (b 1) * (b 2 * δ (b 3) - δ (b 2) * b 3) + δ (b 1) * (b 2 * D (b 3) - D (b 2) * b 3)) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove]
  left
  ring


theorem valuation_bound_plus_term (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (kernel_nonzero_3 : ∀ i, b i ≠ 0) (hbe : b 0 ^ 8 ≠ b 1 ^ 8) (boolean_component_weight : ∀ i, w (b i) = norm_sup w b)
    (hB : w (b 2 / b 3 - 1) < 1) (hep : pair_sup D w b ≠ 0) :
    w (def_valuation_family_main_theorem_3 D δ b + pairwise_wronskian D b 1 3 / (b 1 * b 3) * (scaled_cross_difference D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4))) < pair_sup D w b ^ 2 := by
  have h1 := kernel_nonzero_3 1
  have h2' := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have h_9 : (2 : F) ≠ 0 := fun h =>
    two_ne_zero (α := K) ((algebraMap K F).injective (by rw [map_ofNat, map_zero]; exact h))
  have h_index_one_expand : diff_eighth_powers b = b 2 ^ 8 - b 3 ^ 8 := by unfold diff_eighth_powers; linear_combination heq
  have hg : diff_eighth_powers b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    rw [div_pow, div_sub_one (pow_ne_zero _ h3), h_index_one_expand]
  have hgne : b 2 ^ 8 - b 3 ^ 8 ≠ 0 := by
    rw [← h_index_one_expand]; unfold diff_eighth_powers; exact sub_ne_zero.mpr hbe
  have h_ratio_ne_zero_2 : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg, h_index_one_expand]; exact div_ne_zero hgne (pow_ne_zero _ h3)
  have key : def_valuation_family_main_theorem_3 D δ b + pairwise_wronskian D b 1 3 / (b 1 * b 3) * (scaled_cross_difference D δ b 0 / (b 1 * b 2 * b 3)) *
      (b 2 ^ 8 / (b 1 ^ 4 * b 3 ^ 4)) =
      (pairwise_wronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
                          (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
                            ((b 2 / b 3) ^ 4 - 1)) +
        (pairwise_wronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 * ((b 2 / b 3) ^ 4 - 1) +
        (pairwise_wronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4 *
          (-(4 * (b 2 / b 3) ^ 8 *
            ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) +
        pairwise_wronskian D b 1 3 / (b 1 * b 3) * (pairwise_wronskian D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
            (b 1 / b 3) ^ 4 *
          (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) := by
    rw [index_zero_expansion]
    unfold def_valuation_family_main_theorem_3 symbol lam
    rw [hg, h_index_one_expand]
    simp only [pairwise_wronskian, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow,
      Derivation.leibniz_div, smul_eq_mul, nsmul_eq_mul, sub_zero,
      show (8 : ℕ) - 1 = 7 from rfl, Nat.cast_ofNat]
    generalize δ ((b 2 / b 3) ^ 8 - 1) = dg
    generalize δ (b 2 / b 3) = d_a_param
    generalize δ (b 1 / b 3) = polynomial_hom_add_variable
    field_simp
    ring
  rw [key]
  have height_of_finite_family_nonneg : norm_sup w b ≠ 0 := by rw [← boolean_component_weight 0]; simpa using kernel_nonzero_3 0
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, boolean_component_weight, boolean_component_weight, div_self height_of_finite_family_nonneg]
  have h_special_eigvec : w (b 2 / b 3) = 1 := by rw [map_div₀, boolean_component_weight, boolean_component_weight, div_self height_of_finite_family_nonneg]
  have intertwining_structured_decomposition_partition_3 : ∀ i j : Fin 4, w (pairwise_wronskian D b i j / (b i * b j)) ≤ pair_sup D w b := by
    intro i j
    rw [map_div₀, map_mul, boolean_component_weight, boolean_component_weight, ← pow_two, pair_sup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
      (Finset.mem_univ (i, j))) le_rfl
  have hA := intertwining_structured_decomposition_partition_3 1 3
  have hC := intertwining_structured_decomposition_partition_3 2 3
  have between_points_inequality : w (2 : F) < 1 := h2
  have torsion_setup_w_four_eq_zero : w (4 : F) < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact valuation_mul_lt_one_wronskian_tuple_approximation_bounds between_points_inequality (le_of_lt between_points_inequality)
  have hmul : ∀ g h : F, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa using this
  have he : ∀ i : Fin 4, w ((δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) / b i) ≤ w 2 := by
    intro i
    have hm := hmul (b i / b 3) (b 3)
    rw [div_mul_cancel₀ _ h3, map_div₀, boolean_component_weight i, boolean_component_weight 3, div_self height_of_finite_family_nonneg, one_mul] at hm
    rw [map_div₀, boolean_component_weight i, div_eq_mul_inv]
    calc w (δ (b i) - b i / b 3 * δ (b 3) - b 3 * δ (b i / b 3)) * (norm_sup w b)⁻¹
        ≤ w 2 * norm_sup w b * (norm_sup w b)⁻¹ := mul_le_mul' hm le_rfl
      _ = w 2 := mul_inv_cancel_right₀ height_of_finite_family_nonneg _
  have h_poly_range_bound_5 : pair_sup D w b ^ 2 ≠ 0 := pow_ne_zero 2 hep
  have hP1 : w ((pairwise_wronskian D b 1 3 / (b 1 * b 3)) ^ 2 / (b 1 / b 3) ^ 4) ≤ pair_sup D w b ^ 2 := by
    rw [map_div₀, map_pow, map_pow, hh, one_pow, div_one]
    exact pow_le_pow_left' hA 2
  have hP2 : w (pairwise_wronskian D b 1 3 / (b 1 * b 3) * (pairwise_wronskian D b 2 3 / (b 2 * b 3)) * (b 2 / b 3) ^ 8 /
      (b 1 / b 3) ^ 4) ≤ pair_sup D w b ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hh, h_special_eigvec, one_pow, one_pow, div_one,
      mul_one, pow_two]
    exact mul_le_mul' hA hC
  have hR := (polynomial_evaluation_main_result K F w δ h2 hap).2 (b 2 / b 3) hB
  have hR1 : w (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt torsion_setup_w_four_eq_zero ?_))
    · rw [map_mul]
      refine valuation_mul_lt_one_wronskian_tuple_approximation_bounds between_points_inequality (le_trans (Valuation.map_sub _ _ _) ?_)
      rw [map_pow, h_special_eigvec, one_pow, map_one, max_self]
    · exact valuation_pow_minus_one_bound_wronskian_tuple_approximation_bounds w _ h_special_eigvec hB 8
  have h_quotient_prop : w (-(4 * (b 2 / b 3) ^ 8 *
      ((δ (b 2) - b 2 / b 3 * δ (b 3) - b 3 * δ (b 2 / b 3)) / b 2))) < 1 := by
    rw [Valuation.map_neg, map_mul, map_mul, map_pow, h_special_eigvec, one_pow, mul_one]
    exact valuation_mul_lt_one_wronskian_tuple_approximation_bounds torsion_setup_w_four_eq_zero (le_trans (he 2) (le_of_lt between_points_inequality))
  have q_ge_four : w (4 * ((δ (b 1) - b 1 / b 3 * δ (b 3) - b 3 * δ (b 1 / b 3)) / b 1)) < 1 := by
    rw [map_mul]
    exact valuation_mul_lt_one_wronskian_tuple_approximation_bounds torsion_setup_w_four_eq_zero (le_trans (he 1) (le_of_lt between_points_inequality))
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_
  · rw [map_mul]; exact valuation_mul_lt_of_le_lt_one hP1 hR1 h_poly_range_bound_5
  · rw [map_mul]
    exact valuation_mul_lt_of_le_lt_one hP1 (valuation_pow_minus_one_bound_wronskian_tuple_approximation_bounds w _ h_special_eigvec hB 4) h_poly_range_bound_5
  · rw [map_mul]; exact valuation_mul_lt_of_le_lt_one hP1 h_quotient_prop h_poly_range_bound_5
  · rw [map_mul]; exact valuation_mul_lt_of_le_lt_one hP2 q_ge_four h_poly_range_bound_5

theorem valuation_bound_wronskian_tuple_approximation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (b : Fin 4 → F) (hn : norm_sup v b ≠ 0)
    (i j : Fin 4) : v (pairwise_wronskian D b i j) ≤ pair_sup D v b * norm_sup v b ^ 2 := by
  rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero 2 hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D b q.1 q.2)) (Finset.mem_univ (i, j))

theorem difference_formula_wronskian_tuple_approximation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (k : Fin 4) :
    three_by_three_determinant_minor D b (δ ∘ b) k - three_by_three_determinant_minor D b (δ' ∘ b) k =
      (δ (b (k.succAbove 0)) - δ' (b (k.succAbove 0)) - φ * D (b (k.succAbove 0))) *
          pairwise_wronskian D b (k.succAbove 1) (k.succAbove 2) -
        (δ (b (k.succAbove 1)) - δ' (b (k.succAbove 1)) - φ * D (b (k.succAbove 1))) *
          pairwise_wronskian D b (k.succAbove 0) (k.succAbove 2) +
        (δ (b (k.succAbove 2)) - δ' (b (k.succAbove 2)) - φ * D (b (k.succAbove 2))) *
          pairwise_wronskian D b (k.succAbove 0) (k.succAbove 1) := by
  simp [three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian]
  ring

theorem field_identity_rational_simplification {F : Type} [Field F] (B l g23_has_valuation_one card_le_two_pow_threshold x1 C0prime_lower_bound parameter_y_at_least_one y2 φ cone_membership_divisibility hom_exists : F)
    (hB : B ≠ 0) (h1 : g23_has_valuation_one ≠ 0) (h3 : card_le_two_pow_threshold ≠ 0) (h2 : (2 : F) ≠ 0) :
    B * l * ((x1 * hom_exists - parameter_y_at_least_one * cone_membership_divisibility) / (B / card_le_two_pow_threshold ^ 8 * (g23_has_valuation_one / card_le_two_pow_threshold))) / (2 * g23_has_valuation_one ^ 4 * card_le_two_pow_threshold ^ 4) -
      B * l * ((C0prime_lower_bound * hom_exists - y2 * cone_membership_divisibility) / (B / card_le_two_pow_threshold ^ 8 * (g23_has_valuation_one / card_le_two_pow_threshold))) / (2 * g23_has_valuation_one ^ 4 * card_le_two_pow_threshold ^ 4) =
      l * ((x1 - C0prime_lower_bound - φ * cone_membership_divisibility) * hom_exists - (parameter_y_at_least_one - y2 - φ * hom_exists) * cone_membership_divisibility) * card_le_two_pow_threshold ^ 5 / (2 * g23_has_valuation_one ^ 5) := by
  field_simp
  ring

theorem derivation_quotient_rule_wronskian_tuple_approximation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (b 1 / b 3) = pairwise_wronskian D b 3 1 / b 3 ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, pairwise_wronskian]
  field_simp

theorem derivation_of_ratio_eight_power {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    D (diff_eighth_powers b / b 3 ^ 8) = 8 * (b 0 ^ 7 * pairwise_wronskian D b 3 0 - b 1 ^ 7 * pairwise_wronskian D b 3 1) / b 3 ^ 9 := by
  rw [Derivation.leibniz_div]
  simp [diff_eighth_powers, Derivation.leibniz_pow, pairwise_wronskian]
  field_simp
  ring

theorem valuation_product_difference_bound_wronskian_tuple_approximation_bounds {F : Type} [Field F] (v : Valuation F Γ) (gb_result d_n_times_sum_squared_plus_one cone_membership_divisibility hom_exists : F)
    (t e secondary_hypotheses_implication energy_function_graded_submodule_complex_bounds : Γ) (ht : 0 < t) (he : 0 < e) (hG : v gb_result ≤ t * energy_function_graded_submodule_complex_bounds) (hH : v d_n_times_sum_squared_plus_one ≤ t)
    (d_le_h : v hom_exists ≤ e) (d_hyp : v cone_membership_divisibility ≤ secondary_hypotheses_implication * e) (h_g_dominates : energy_function_graded_submodule_complex_bounds < 1) (iterate_lower_bound : secondary_hypotheses_implication < 1) :
    v (gb_result * hom_exists - d_n_times_sum_squared_plus_one * cone_membership_divisibility) < t * e := by
  have hte : 0 < t * e := mul_pos ht he
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  rw [map_mul, map_mul]
  apply max_lt
  · calc v gb_result * v hom_exists ≤ t * energy_function_graded_submodule_complex_bounds * e := mul_le_mul' hG d_le_h
      _ = energy_function_graded_submodule_complex_bounds * (t * e) := by rw [mul_comm t energy_function_graded_submodule_complex_bounds, mul_assoc]
      _ < t * e := mul_lt_of_lt_one_left hte h_g_dominates
  · calc v d_n_times_sum_squared_plus_one * v cone_membership_divisibility ≤ t * (secondary_hypotheses_implication * e) := mul_le_mul' hH d_hyp
      _ = secondary_hypotheses_implication * (t * e) := by rw [mul_left_comm]
      _ < t * e := mul_lt_of_lt_one_left hte iterate_lower_bound

theorem derivation_valuation_approximation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (b : Fin 4 → F) (kernel_nonzero_3 : ∀ i, b i ≠ 0)
    (boolean_component_weight : ∀ i, S.base_valuation (b i) = norm_sup S.base_valuation b) (hep : pair_sup D S.base_valuation b ≠ 0) (hnb : term_ajacic S.base_valuation b < 1) :
    (∀ k, S.base_valuation (scaled_cross_difference D (S.δ d) b k - scaled_cross_difference D S.δ0 b k) < pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 3) ∧
    S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b) < pair_sup D S.base_valuation b ^ 2 := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hE : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := fun g => by
    have := hφ g
    rwa [Nat.cast_ofNat] at this
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have hn : norm_sup S.base_valuation b ≠ 0 := by rw [← boolean_component_weight 0]; simpa using kernel_nonzero_3 0
  have hnpos : 0 < norm_sup S.base_valuation b := zero_lt_iff.mpr hn
  have poly_range_pos : 0 < pair_sup D S.base_valuation b := zero_lt_iff.mpr hep
  have intertwining_structured_decomposition_partition_3 := valuation_bound_wronskian_tuple_approximation_bounds D S.base_valuation b hn
  constructor
  · intro k
    have e : scaled_cross_difference D (S.δ d) b k - scaled_cross_difference D S.δ0 b k =
        4 * (three_by_three_determinant_minor D b (S.δ d ∘ b) k - three_by_three_determinant_minor D b (S.δ0 ∘ b) k) := by
      simp only [scaled_cross_difference]; ring
    rw [e, difference_formula_wronskian_tuple_approximation_bounds D (S.δ d) S.δ0 φ b k, map_mul]
    have hM : ∀ i j l : Fin 4, S.base_valuation ((S.δ d (b i) - S.δ0 (b i) - φ * D (b i)) * pairwise_wronskian D b j l) ≤
        S.base_valuation 2 * norm_sup S.base_valuation b * (pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 2) := by
      intro i j l
      rw [map_mul]
      exact mul_le_mul' (by rw [← boolean_component_weight i]; exact hE _) (intertwining_structured_decomposition_partition_3 j l)
    have h4 : S.base_valuation (4 : F) = S.base_valuation 2 ^ 2 := by rw [← map_pow]; norm_num
    rw [h4]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (hM _ _ _) (hM _ _ _)) (hM _ _ _))) ?_
    have e2 : S.base_valuation 2 ^ 2 * (S.base_valuation 2 * norm_sup S.base_valuation b * (pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 2)) =
        S.base_valuation 2 ^ 3 * (pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [e2]
    exact mul_lt_of_lt_one_left (mul_pos poly_range_pos (pow_pos hnpos 3))
      (pow_lt_one₀ zero_le h2 (by norm_num))
  · by_cases h_pow_le_pow_6 : (2 : F) = 0
    · have z : def_valuation_family_main_theorem_3 D (S.δ d) b = 0 ∧ def_valuation_family_main_theorem_3 D S.δ0 b = 0 := by simp [def_valuation_family_main_theorem_3, h_pow_le_pow_6]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos poly_range_pos 2
    by_cases corollary_Q : diff_eighth_powers b = 0
    · have z : def_valuation_family_main_theorem_3 D (S.δ d) b = 0 ∧ def_valuation_family_main_theorem_3 D S.δ0 b = 0 := by simp [def_valuation_family_main_theorem_3, corollary_Q]
      rw [z.1, z.2, sub_zero, map_zero]
      exact pow_pos poly_range_pos 2
    have h1 := kernel_nonzero_3 1
    have h3 := kernel_nonzero_3 3
    have key : def_valuation_family_main_theorem_3 D (S.δ d) b - def_valuation_family_main_theorem_3 D S.δ0 b = _ :=
      field_identity_rational_simplification (diff_eighth_powers b) (lam D b) (b 1) (b 3) (S.δ d (diff_eighth_powers b / b 3 ^ 8))
        (S.δ0 (diff_eighth_powers b / b 3 ^ 8)) (S.δ d (b 1 / b 3)) (S.δ0 (b 1 / b 3)) φ
        (D (diff_eighth_powers b / b 3 ^ 8)) (D (b 1 / b 3)) corollary_Q h1 h3 h_pow_le_pow_6
    rw [key, map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, boolean_component_weight 1, boolean_component_weight 3,
      mul_div_mul_right _ _ (pow_ne_zero 5 hn)]
    have h_delta_positive : 0 < S.base_valuation (2 : F) := zero_lt_iff.mpr (by simpa using h_pow_le_pow_6)
    rw [div_lt_iff₀ h_delta_positive]
    have is_homogeneous : S.base_valuation (lam D b) ≤ pair_sup D S.base_valuation b := by
      rw [lam, map_div₀, map_mul, boolean_component_weight 1, boolean_component_weight 3, div_le_iff₀ (mul_pos hnpos hnpos), ← sq]
      exact intertwining_structured_decomposition_partition_3 3 1
    have hH : S.base_valuation (b 1 / b 3) = 1 := by
      rw [map_div₀, boolean_component_weight 1, boolean_component_weight 3, div_self hn]
    have hG : S.base_valuation (diff_eighth_powers b / b 3 ^ 8) = term_ajacic S.base_valuation b := by
      rw [map_div₀, map_pow, boolean_component_weight 3, term_ajacic]
    have d_le_h : S.base_valuation (D (b 1 / b 3)) ≤ pair_sup D S.base_valuation b := by
      rw [derivation_quotient_rule_wronskian_tuple_approximation_bounds D b h3, map_div₀, map_pow, boolean_component_weight 3,
        div_le_iff₀ (pow_pos hnpos 2)]
      exact intertwining_structured_decomposition_partition_3 3 1
    have z_sub_x_ne_zero : S.base_valuation (8 : F) = S.base_valuation 2 ^ 3 := by rw [← map_pow]; norm_num
    have d_hyp : S.base_valuation (D (diff_eighth_powers b / b 3 ^ 8)) ≤ S.base_valuation 2 ^ 3 * pair_sup D S.base_valuation b := by
      rw [derivation_of_ratio_eight_power D b h3, map_div₀, map_mul, z_sub_x_ne_zero, map_pow, boolean_component_weight 3, mul_div_assoc]
      refine mul_le_mul' le_rfl ?_
      rw [div_le_iff₀ (pow_pos hnpos 9)]
      have hq : ∀ i j, S.base_valuation (b i ^ 7 * pairwise_wronskian D b 3 j) ≤ pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 9 := by
        intro i j
        rw [map_mul, map_pow, boolean_component_weight i]
        calc norm_sup S.base_valuation b ^ 7 * S.base_valuation (pairwise_wronskian D b 3 j) ≤ norm_sup S.base_valuation b ^ 7 * (pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 2) :=
              mul_le_mul' le_rfl (intertwining_structured_decomposition_partition_3 3 j)
          _ = pair_sup D S.base_valuation b * norm_sup S.base_valuation b ^ 9 := by
              rw [mul_left_comm, ← pow_add]
      exact Valuation.map_sub_le _ (hq 0 0) (hq 1 1)
    have hY := valuation_product_difference_bound_wronskian_tuple_approximation_bounds S.base_valuation
      (S.δ d (diff_eighth_powers b / b 3 ^ 8) - S.δ0 (diff_eighth_powers b / b 3 ^ 8) - φ * D (diff_eighth_powers b / b 3 ^ 8))
      (S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3))
      (D (diff_eighth_powers b / b 3 ^ 8)) (D (b 1 / b 3)) (S.base_valuation 2) (pair_sup D S.base_valuation b) (S.base_valuation 2 ^ 3)
      (term_ajacic S.base_valuation b) h_delta_positive poly_range_pos (by rw [← hG]; exact hE _)
      (by have := hE (b 1 / b 3); rwa [hH, mul_one] at this)
      d_le_h d_hyp hnb (pow_lt_one₀ zero_le h2 (by norm_num))
    calc S.base_valuation (lam D b) * S.base_valuation _ ≤ pair_sup D S.base_valuation b * S.base_valuation _ := mul_le_mul' is_homogeneous le_rfl
      _ < pair_sup D S.base_valuation b * (S.base_valuation 2 * pair_sup D S.base_valuation b) := mul_lt_mul_of_pos_left hY poly_range_pos
      _ = pair_sup D S.base_valuation b ^ 2 * S.base_valuation 2 := by rw [sq]; ac_rfl

theorem division_inequality_from_multiplication {x y c : Γ} (hc : c ≠ 0) (h : x < y * c) : x / c < y :=
  (div_lt_iff₀ (zero_lt_iff.mpr hc)).mpr h

theorem left_cancellation_inequality {x y c : Γ} (h : c * x < c * y) : x < y := by
  refine lt_of_not_ge fun h' => absurd h (not_lt.mpr ?_)
  exact mul_le_mul' le_rfl h'

theorem valuation_from_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (n e : Γ)
    (hn : n ≠ 0) (boolean_component_weight : ∀ i, w (b i) = n) (hbe : w (diff_eighth_powers b) < n ^ 8)
    (height_zero_one_bound : w (pairwise_wronskian D b 0 1) < e * n ^ 2) (h23 : w (pairwise_wronskian D b 2 3) < e * n ^ 2)
    (hm : ∀ k, w (scaled_cross_difference D δ b k) < e * n ^ 3) (hep : pair_sup D w b = e) : def_valuation_family_main_theorem_9 D w δ b := by
  have hA : norm_sup w b = n := max_valuation_of_constant_tuple_gamma_decomposition_valuation_comparison w b n boolean_component_weight
  have hA' : norm_sup w (swap_last_two b) = n :=
    max_valuation_of_constant_tuple_gamma_decomposition_valuation_comparison w _ n (fun i => by fin_cases i <;> simp [swap_last_two, boolean_component_weight])
  have hem : term_qmmesj w b = 1 := by
    unfold term_qmmesj; rw [boolean_component_weight, boolean_component_weight, hA, max_self, div_self hn]
  have hr1_witness : term_qmmesj w (swap_last_two b) = 1 := by
    unfold term_qmmesj; rw [hA']; simp [swap_last_two, boolean_component_weight, div_self hn]
  unfold def_valuation_family_main_theorem_9
  rw [if_neg (by rw [hem]; exact lt_irrefl _)]
  refine ⟨hr1_witness, ?_, ?_, ?_⟩
  · unfold term_ajacic; rw [hA]
    exact division_inequality_from_multiplication (pow_ne_zero _ hn) (by rwa [one_mul])
  · unfold cross_pair_norm; rw [hA, hep]
    exact division_inequality_from_multiplication (pow_ne_zero _ hn) (max_lt height_zero_one_bound h23)
  · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (extended_model D w δ b)
    rw [hep]; unfold def_valuation_family_main_theorem_8; rw [hk]; unfold extended_model; rw [hA]
    exact division_inequality_from_multiplication (pow_ne_zero _ hn) (hm k)


theorem derivation_ratio_valuation_equality (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hN : S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) < pair_sup D S.base_valuation a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) q) k - scaled_cross_difference D S.δ0 a 0) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3)
    (hM2 : ∀ s k, S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) (2, s)) k - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) <
      pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3) :
    S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a := by
  have kernel_nonzero_3 := hs.ne
  have boolean_component_weight : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set n := norm_sup S.base_valuation a with n_def
  set e := pair_sup D S.base_valuation a with e_def
  set ζ := algebraMap K F z with zeta_def
  have hn : n ≠ 0 := by rw [← boolean_component_weight 0]; exact (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0)
  have hnp : ∀ k : ℕ, 0 < n ^ k := fun k => zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hzu : S.base_valuation ζ = 1 := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 _ z hz
  have aeval_ne_zero_2 : D ζ = 0 := D.map_algebraMap z
  have z_upper_bound : ζ ^ 8 = -1 := by rw [zeta_def, ← map_pow, hz, map_neg, map_one]
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  set l : Fin 4 → F := fun i => D (a i) / a i with l_eq_to_list
  have intertwining_structured_decomposition_partition_3 : ∀ i j, pairwise_wronskian D a i j = (l j - l i) * (a i * a j) := by
    intro i j; simp only [l_eq_to_list, pairwise_wronskian]; field_simp [kernel_nonzero_3 i, kernel_nonzero_3 j]
  have hX : ∀ i j, pairwise_wronskian D a i j / (a i * a j) = l j - l i := by
    intro i j; rw [intertwining_structured_decomposition_partition_3, mul_div_cancel_right₀ _ (mul_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j))]
  have h_kronecker_delta_2 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) = S.base_valuation (l j - l i) * n ^ 2 := by
    intro i j; rw [intertwining_structured_decomposition_partition_3, map_mul, map_mul, boolean_component_weight, boolean_component_weight, ← pow_two]
  have hle : ∀ i j, S.base_valuation (l j - l i) ≤ e := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
    have h' : S.base_valuation (pairwise_wronskian D a i j) / n ^ 2 ≤ e := by
      rw [e_def, pair_sup]; exact (div_le_div_iff_of_pos_right (hnp 2)).mpr h
    rw [h_kronecker_delta_2, mul_div_cancel_right₀ _ (pow_ne_zero _ hn)] at h'
    exact h'
  have hu : ∀ i, S.base_valuation (a i ^ 8) = n ^ 8 := fun i => by rw [map_pow, boolean_component_weight]
  have hdiff : ∀ i j, S.base_valuation (a i ^ 8 - a j ^ 8) < n ^ 8 := by
    intro i j
    rw [← geom_sum₂_mul, map_mul]
    have hg : S.base_valuation (∑ k ∈ Finset.range 8, a i ^ k * a j ^ (8 - 1 - k)) ≤ n ^ 7 := by
      apply Valuation.map_sum_le
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_pow, map_pow, boolean_component_weight, boolean_component_weight, ← pow_add, show k + (8 - 1 - k) = 7 by omega]
    calc _ ≤ n ^ 7 * S.base_valuation (a i - a j) := mul_le_mul' hg le_rfl
      _ < n ^ 7 * n := mul_lt_mul_of_pos_left (hO i j) (hnp 7)
      _ = n ^ 8 := by rw [← pow_succ]
  have hsum : ∀ i j, S.base_valuation (a i ^ 8 + a j ^ 8) < n ^ 8 := by
    intro i j
    rw [show a i ^ 8 + a j ^ 8 = 2 * a i ^ 8 - (a i ^ 8 - a j ^ 8) by ring]
    refine Valuation.map_sub_lt _ ?_ (hdiff i j)
    rw [map_mul, hu]
    calc S.base_valuation 2 * n ^ 8 < 1 * n ^ 8 := mul_lt_mul_of_pos_right h2 (hnp 8)
      _ = n ^ 8 := one_mul _
  have hd : a 0 ^ 8 * l 0 + a 3 ^ 8 * l 3 = a 1 ^ 8 * l 1 + a 2 ^ 8 * l 2 := by
    have h := congrArg D hs.eq
    simp [Derivation.leibniz_pow] at h
    have hl' : ∀ i, a i ^ 8 * l i = a i ^ 7 * D (a i) := by
      intro i; simp only [l_eq_to_list]; field_simp [kernel_nonzero_3 i]
    rw [hl', hl', hl', hl']
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination h
  have local_term_lattice_bound : a 0 ^ 8 * (l 1 - l 0) =
      a 2 ^ 8 * (l 3 - l 2) - (a 0 ^ 8 - a 1 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have galois_root_adjoin : a 0 ^ 8 * (l 2 - l 0) =
      a 1 ^ 8 * (l 3 - l 1) - (a 0 ^ 8 - a 2 ^ 8) * (l 3 - l 2) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have integral_element_valuation_characterization : a 0 ^ 8 * (l 3 - l 0) =
      a 2 ^ 8 * (l 1 - l 2) + (a 1 ^ 8 + a 2 ^ 8) * (l 3 - l 1) := by
    linear_combination (-1 : F) * hd + l 3 * hs.eq
  have hcan : ∀ x : F, S.base_valuation (a 0 ^ 8 * x) < n ^ 8 * e → S.base_valuation x < e := by
    intro x h; rw [map_mul, hu] at h; exact left_cancellation_inequality h
  rw [hX, hX] at hN ⊢
  rw [show l 3 - l 1 - (l 3 - l 2) = l 2 - l 1 by ring]
  simp only [hX] at hM2
  have hmi : ∀ x : F, S.base_valuation (x / a 0 ^ 3) < e → S.base_valuation x < e * n ^ 3 := by
    intro x h
    rw [show x = x / a 0 ^ 3 * a 0 ^ 3 by field_simp [kernel_nonzero_3 0], map_mul, map_pow, boolean_component_weight]
    exact mul_lt_mul_of_pos_right h (hnp 3)
  have delta_index_lt_e : S.base_valuation (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) < e →
      ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a ζ q) k) < e * n ^ 3 := by
    intro log_abs_ideal_bound q hq k
    rw [show scaled_cross_difference D S.δ0 (permuted_b a ζ q) k =
      (scaled_cross_difference D S.δ0 (permuted_b a ζ q) k - scaled_cross_difference D S.δ0 a 0) + scaled_cross_difference D S.δ0 a 0 by ring]
    exact Valuation.map_add_lt _ (hM q hq k) (hmi _ log_abs_ideal_bound)
  have h_delta_bound : S.base_valuation ((l 3 - l 1) * (l 3 - l 2)) < e ^ 2 →
      S.base_valuation (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) < e := by
    intro hAC
    have h1 : S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2) < e ^ 2 := by
      rw [show (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 = ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
        (l 3 - l 1) * (l 3 - l 2)) - (l 3 - l 1) * (l 3 - l 2) by ring]
      exact Valuation.map_sub_lt _ hN hAC
    rw [map_pow] at h1
    exact lt_of_not_ge fun h => absurd h1 (not_lt.mpr (pow_le_pow_left' h 2))
  have hc0 : permuted_b a ζ (0, false) = a := by simp [permuted_b, conditional_swap, flat_case_split]
  have hc1 : permuted_b a ζ (1, false) = ![a 0, a 2, a 1, a 3] := by simp [permuted_b, conditional_swap, flat_case_split]
  have norm_inv_two_complex_le_one : permuted_b a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by simp [permuted_b, conditional_swap, flat_case_split]
  refine ⟨le_antisymm (hle 1 3) (not_lt.mp fun hA => ?_),
    le_antisymm (hle 2 3) (not_lt.mp fun hC => ?_),
    le_antisymm (hle 1 2) (not_lt.mp fun hAC => ?_)⟩
  ·
    have cast_pow_inv_eq : 0 < e := lt_of_le_of_lt zero_le hA
    have hm := delta_index_lt_e (h_delta_bound (by
      rw [map_mul, pow_two]
      calc _ ≤ S.base_valuation (l 3 - l 1) * e := mul_le_mul' le_rfl (hle 2 3)
        _ < e * e := mul_lt_mul_of_pos_right hA cast_pow_inv_eq))
    have h_delta_lt_e_2 : S.base_valuation (l 2 - l 0) < e := by
      apply hcan; rw [galois_root_adjoin]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hA (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.base_valuation (a 0 ^ 8 - a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 2 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 2) cast_pow_inv_eq
    refine ho.1 ⟨(1, false), valuation_from_bounds D S.base_valuation S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (1, false) (by decide)) (wronskian_tuple_preserves_valuation_and_derivation D S.base_valuation a z hzu (1, false)).2⟩
    · rw [hc1]; intro i; fin_cases i <;> simp [boolean_component_weight]
    · rw [hc1]; simpa [diff_eighth_powers] using hdiff 0 2
    · rw [hc1, show pairwise_wronskian D ![a 0, a 2, a 1, a 3] 0 1 = pairwise_wronskian D a 0 2 by simp [pairwise_wronskian], h_kronecker_delta_2]
      exact mul_lt_mul_of_pos_right h_delta_lt_e_2 (hnp 2)
    · rw [hc1, show pairwise_wronskian D ![a 0, a 2, a 1, a 3] 2 3 = pairwise_wronskian D a 1 3 by simp [pairwise_wronskian], h_kronecker_delta_2]
      exact mul_lt_mul_of_pos_right hA (hnp 2)
  ·
    have cast_pow_inv_eq : 0 < e := lt_of_le_of_lt zero_le hC
    have hm := delta_index_lt_e (h_delta_bound (by
      rw [map_mul, pow_two]
      calc _ ≤ e * S.base_valuation (l 3 - l 2) := mul_le_mul' (hle 1 3) le_rfl
        _ < e * e := mul_lt_mul_of_pos_left hC cast_pow_inv_eq))
    have h_delta_lt_e : S.base_valuation (l 1 - l 0) < e := by
      apply hcan; rw [local_term_lattice_bound]
      refine Valuation.map_sub_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left hC (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.base_valuation (a 0 ^ 8 - a 1 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hdiff 0 1) cast_pow_inv_eq
    refine ho.1 ⟨(0, false), valuation_from_bounds D S.base_valuation S.δ0 _ n e hn ?_ ?_ ?_ ?_
      (hm (0, false) (by decide)) (wronskian_tuple_preserves_valuation_and_derivation D S.base_valuation a z hzu (0, false)).2⟩
    · rw [hc0]; exact boolean_component_weight
    · rw [hc0]; simpa [diff_eighth_powers] using hdiff 0 1
    · rw [hc0, h_kronecker_delta_2]; exact mul_lt_mul_of_pos_right h_delta_lt_e (hnp 2)
    · rw [hc0, h_kronecker_delta_2]; exact mul_lt_mul_of_pos_right hC (hnp 2)
  ·
    have cast_pow_inv_eq : 0 < e := lt_of_le_of_lt zero_le hAC
    have h21 : S.base_valuation (l 1 - l 2) < e := by rw [Valuation.map_sub_swap]; exact hAC
    have kronecker_delta_lt_2 : S.base_valuation (l 3 - l 0) < e := by
      apply hcan; rw [integral_element_valuation_characterization]
      refine Valuation.map_add_lt _ ?_ ?_
      · rw [map_mul, hu]; exact mul_lt_mul_of_pos_left h21 (hnp 8)
      · rw [map_mul]
        calc _ ≤ S.base_valuation (a 1 ^ 8 + a 2 ^ 8) * e := mul_le_mul' le_rfl (hle 1 3)
          _ < n ^ 8 * e := mul_lt_mul_of_pos_right (hsum 1 2) cast_pow_inv_eq
    set N := scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3 with h_n_def
    set A := l 3 - l 1 with set_a_def
    set C := l 3 - l 2 with h_c_def_2
    have H_product_rule : S.base_valuation ((N + A) * (N - A)) < e ^ 2 := by
      rw [show (N + A) * (N - A) = (N ^ 2 + A * C) - (A * (l 2 - l 1) + 2 * (A * C)) by
        rw [set_a_def, h_c_def_2]; ring]
      refine Valuation.map_sub_lt _ hN (Valuation.map_add_lt _ ?_ ?_)
      · rw [map_mul, pow_two]
        calc _ ≤ e * S.base_valuation (l 2 - l 1) := mul_le_mul' (hle 1 3) le_rfl
          _ < e * e := mul_lt_mul_of_pos_left hAC cast_pow_inv_eq
      · rw [map_mul, map_mul, pow_two]
        calc _ ≤ S.base_valuation 2 * (e * e) := mul_le_mul' le_rfl (mul_le_mul' (hle 1 3) (hle 2 3))
          _ < 1 * (e * e) := mul_lt_mul_of_pos_right h2 (mul_pos cast_pow_inv_eq cast_pow_inv_eq)
          _ = e * e := one_mul _
    have h_norm_convergence : S.base_valuation (N + A) < e := by
      refine lt_of_not_ge fun independent_on_Z => ?_
      have h_pow_pos_3 : S.base_valuation (N - A - (N + A)) < S.base_valuation (N + A) := by
        rw [show N - A - (N + A) = -(2 * A) by ring, Valuation.map_neg, map_mul]
        calc _ ≤ S.base_valuation 2 * e := mul_le_mul' le_rfl (hle 1 3)
          _ < 1 * e := mul_lt_mul_of_pos_right h2 cast_pow_inv_eq
          _ = e := one_mul _
          _ ≤ _ := independent_on_Z
      rw [map_mul, Valuation.map_eq_of_sub_lt _ h_pow_pos_3, ← pow_two] at H_product_rule
      exact absurd H_product_rule (not_lt.mpr (pow_le_pow_left' independent_on_Z 2))
    have hm0 : S.base_valuation (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A) < e * n ^ 3 := by
      apply hmi
      rw [show (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 = N + A by
        rw [h_n_def]; field_simp [kernel_nonzero_3 0]]
      exact h_norm_convergence
    refine ho.1 ⟨(2, false), valuation_from_bounds D S.base_valuation S.δ0 _ n e hn ?_ ?_ ?_ ?_
      ?_ (wronskian_tuple_preserves_valuation_and_derivation D S.base_valuation a z hzu (2, false)).2⟩
    · rw [norm_inv_two_complex_le_one]; intro i; fin_cases i <;> simp [boolean_component_weight, hzu]
    · rw [norm_inv_two_complex_le_one]; simpa [diff_eighth_powers, mul_pow, z_upper_bound] using hsum 0 3
    · rw [norm_inv_two_complex_le_one, show pairwise_wronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 0 1 = ζ * pairwise_wronskian D a 0 3 by
        simp [pairwise_wronskian, aeval_ne_zero_2]; ring, map_mul, hzu, one_mul, h_kronecker_delta_2]
      exact mul_lt_mul_of_pos_right kronecker_delta_lt_2 (hnp 2)
    · rw [norm_inv_two_complex_le_one, show pairwise_wronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 2 3 = ζ * pairwise_wronskian D a 2 1 by
        simp [pairwise_wronskian, aeval_ne_zero_2]; ring, map_mul, hzu, one_mul, h_kronecker_delta_2]
      exact mul_lt_mul_of_pos_right h21 (hnp 2)
    · intro k
      rw [show scaled_cross_difference D S.δ0 (permuted_b a ζ (2, false)) k = (scaled_cross_difference D S.δ0 (permuted_b a ζ (2, false)) k -
        (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A)) + (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A) by ring]
      exact Valuation.map_add_lt _ (hM2 false k) hm0

theorem derivation_eighth_power_identity_wronskian_tuple_approximation_bounds {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (hs : sub_equiv_inductive D a) :
    a 0 ^ 8 * (pairwise_wronskian D a 0 3 / (a 0 * a 3)) =
      a 1 ^ 8 * (pairwise_wronskian D a 1 3 / (a 1 * a 3)) + a 2 ^ 8 * (pairwise_wronskian D a 2 3 / (a 2 * a 3)) := by
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (show (8 : K) ≠ 0 by norm_num)
    rwa [map_ofNat, map_zero] at this
  have e := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
  norm_num at e
  have e' : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination e
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  unfold pairwise_wronskian
  field_simp
  linear_combination D (a 3) * hs.eq - a 3 * e'

theorem derivation_valuation_max_formula (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a) :
    ∀ d, pair_sup D (S.w d) a = max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))) := by
  intro d
  have hN : ∀ i, S.w d (a i) = norm_sup (S.w d) a := derivation_w_of_equal_valuations S a hO d
  have valuation_bound_submodule_2 : norm_sup (S.w d) a ≠ 0 := by rw [← hN 0]; simpa using hs.ne 0
  have n_def_eq : 0 < norm_sup (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 valuation_bound_submodule_2)
  have hL : ∀ i, S.w d (pairwise_wronskian D a i 3 / (a i * a 3)) ≤
      max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))) := by
    intro i
    fin_cases i
    · show S.w d (pairwise_wronskian D a 0 3 / (a 0 * a 3)) ≤ _
      have hr := congrArg (S.w d) (derivation_eighth_power_identity_wronskian_tuple_approximation_bounds D a hs)
      rw [map_mul, map_pow, hN] at hr
      apply le_of_mul_le_mul_left _ n_def_eq
      rw [hr, ← max_mul_mul_left]
      refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ ?_) <;>
        rw [map_mul, map_pow, hN]
    · exact le_max_left _ _
    · exact le_max_right _ _
    · have : pairwise_wronskian D a 3 3 = 0 := by unfold pairwise_wronskian; ring
      simp [this]
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.w d (pairwise_wronskian D a i j) =
      S.w d (pairwise_wronskian D a i 3 / (a i * a 3) - pairwise_wronskian D a j 3 / (a j * a 3)) * norm_sup (S.w d) a ^ 2 := by
    intro i j
    have h3 := hs.ne 3
    have hi := hs.ne i
    have hj := hs.ne j
    have : pairwise_wronskian D a i j = (pairwise_wronskian D a i 3 / (a i * a 3) - pairwise_wronskian D a j 3 / (a j * a 3)) * (a i * a j) := by
      unfold pairwise_wronskian
      field_simp
      ring
    rw [this, map_mul, map_mul, hN, hN, sq]
  have h_inter_prop : pairwise_wronskian D a 3 3 / (a 3 * a 3) = 0 := by unfold pairwise_wronskian; simp
  unfold pair_sup
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2)) =
      max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))) *
        norm_sup (S.w d) a ^ 2 := by
    apply le_antisymm
    · apply Finset.sup_le
      intro q _
      rw [intertwining_structured_decomposition_partition_3]
      exact mul_le_mul_left (le_trans (Valuation.map_sub _ _ _) (max_le (hL _) (hL _))) _
    · rw [← max_mul_mul_right]
      apply max_le
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
          (Finset.mem_univ ((1, 3) : Fin 4 × Fin 4))
        rwa [intertwining_structured_decomposition_partition_3, h_inter_prop, sub_zero] at this
      · have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
          (Finset.mem_univ ((2, 3) : Fin 4 × Fin 4))
        rwa [intertwining_structured_decomposition_partition_3, h_inter_prop, sub_zero] at this
  rw [hsup, mul_div_cancel_right₀ _ (pow_ne_zero 2 valuation_bound_submodule_2)]

theorem equal_valuation_implies_ratio_lt_one {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (boolean_component_weight : ∀ i, v (a i) = norm_sup v a) (height_zero_one_bound : v (a 0 - a 1) < norm_sup v a) : term_ajacic v a < 1 := by
  have hpos : 0 < norm_sup v a := lt_of_le_of_lt zero_le height_zero_one_bound
  have e : diff_eighth_powers a = (a 0 - a 1) * ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) := by
    unfold diff_eighth_powers; ring
  have h1 : v (a 0 + a 1) ≤ norm_sup v a := v.map_add_le (le_of_eq (boolean_component_weight 0)) (le_of_eq (boolean_component_weight 1))
  have h2 : v (a 0 ^ 2 + a 1 ^ 2) ≤ norm_sup v a ^ 2 :=
    v.map_add_le (by rw [map_pow, boolean_component_weight]) (by rw [map_pow, boolean_component_weight])
  have h4 : v (a 0 ^ 4 + a 1 ^ 4) ≤ norm_sup v a ^ 4 :=
    v.map_add_le (by rw [map_pow, boolean_component_weight]) (by rw [map_pow, boolean_component_weight])
  have hr : v ((a 0 + a 1) * (a 0 ^ 2 + a 1 ^ 2) * (a 0 ^ 4 + a 1 ^ 4)) ≤ norm_sup v a ^ 7 := by
    rw [map_mul, map_mul]
    calc _ ≤ norm_sup v a * norm_sup v a ^ 2 * norm_sup v a ^ 4 := mul_le_mul' (mul_le_mul' h1 h2) h4
      _ = norm_sup v a ^ 7 := by rw [← pow_succ', ← pow_add]
  have hb : v (diff_eighth_powers a) < norm_sup v a ^ 8 := by
    rw [e, map_mul]
    calc _ ≤ v (a 0 - a 1) * norm_sup v a ^ 7 := mul_le_mul' le_rfl hr
      _ < norm_sup v a * norm_sup v a ^ 7 := mul_lt_mul_of_pos_right height_zero_one_bound (pow_pos hpos 7)
      _ = norm_sup v a ^ 8 := (pow_succ' _ 7).symm
  unfold term_ajacic
  exact (div_lt_one₀ (pow_pos hpos 8)).mpr hb

theorem derivation_ratio_valuation_upper_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (boolean_component_weight : ∀ i, v (a i) = norm_sup v a)
    (i j : Fin 4) : v (pairwise_wronskian D a i j / (a i * a j)) ≤ pair_sup D v a := by
  rw [map_div₀, map_mul, boolean_component_weight, boolean_component_weight, ← pow_two, pair_sup, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (pairwise_wronskian D a q.1 q.2))
    (Finset.mem_univ (i, j))) _


theorem derivation_valuation_squared_bound (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) → S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 ∧ S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 := by
  intro d hR
  have zero_in_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htop := derivation_w_of_equal_valuations S a hO d
  have hle : pair_sup D (S.w d) a ≤ pair_sup D S.base_valuation a ∧ def_valuation_family_main_theorem_8 D (S.w d) (S.δ d) a ≤ pair_sup D S.base_valuation a := by
    have h1 := ht.1.2.2.2 d
    unfold case_split_max_value at h1
    rw [dif_neg (fun ⟨q, hq⟩ => hR q hq), dif_neg (fun ⟨q, hq⟩ => hC d q hq), hB] at h1
    have h2 := (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h1
    exact ⟨le_trans (le_max_left _ _) h2, le_trans (le_max_right _ _) h2⟩
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
  have hg0 : S.base_valuation (pairwise_wronskian D a q.1 q.2 / (a q.1 * a q.2)) = pair_sup D S.base_valuation a := by
    rw [map_div₀, map_mul, zero_in_ideal, zero_in_ideal, ← pow_two, pair_sup]
    exact congrArg (· / norm_sup S.base_valuation a ^ 2) hq.symm
  have hY : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  have hnA : 0 < norm_sup S.base_valuation a := lt_of_le_of_lt zero_le (hO 0 0)
  have hnb := equal_valuation_implies_ratio_lt_one S.base_valuation a zero_in_ideal (hO 0 1)
  have hF := (derivation_valuation_approximation_bounds S d a hs.ne zero_in_ideal hY hnb).1 0
  have h_e_eq_zero : S.base_valuation ((scaled_cross_difference D (S.δ d) a 0 - scaled_cross_difference D S.δ0 a 0) / a 0 ^ 3) < pair_sup D S.base_valuation a := by
    rw [map_div₀, map_pow, zero_in_ideal]
    exact (div_lt_iff₀ (pow_pos hnA 3)).mpr hF
  have hE : S.w d ((scaled_cross_difference D (S.δ d) a 0 - scaled_cross_difference D S.δ0 a 0) / a 0 ^ 3) ≤ pair_sup D S.base_valuation a := by
    by_cases hz : (scaled_cross_difference D (S.δ d) a 0 - scaled_cross_difference D S.δ0 a 0) / a 0 ^ 3 = 0
    · rw [hz, map_zero]; exact zero_le
    apply le_of_lt
    apply valuation_strict_mono_of_nonzero hY
    rw [S.size]
    apply valuation_strict_mono_converse (by simpa using hz) hY
      (by rw [← hg0, S.valuation_int_zero, S.valuation_int_zero]) h_e_eq_zero
  have hm1 : S.w d (scaled_cross_difference D (S.δ d) a 0 / a 0 ^ 3) ≤ pair_sup D S.base_valuation a := by
    refine le_trans ?_ hle.2
    rw [map_div₀, map_pow, htop]
    exact Finset.le_sup (f := extended_model D (S.w d) (S.δ d) a) (Finset.mem_univ 0)
  have hn : S.w d (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ≤ pair_sup D S.base_valuation a := by
    have e : scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3 = scaled_cross_difference D (S.δ d) a 0 / a 0 ^ 3 -
        (scaled_cross_difference D (S.δ d) a 0 - scaled_cross_difference D S.δ0 a 0) / a 0 ^ 3 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le hm1 hE)
  have hfin : ∀ y : F, S.w d y ≤ pair_sup D S.base_valuation a →
      S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - y)) ≤
        pair_sup D S.base_valuation a ^ 2 := by
    intro y hy
    rw [map_mul, pow_two]
    exact mul_le_mul' hn (le_trans (Valuation.map_sub _ _ _) (max_le hn hy))
  exact ⟨hfin _ (le_trans (derivation_ratio_valuation_upper_bound D (S.w d) a htop 1 3) hle.1),
    hfin _ (le_trans (derivation_ratio_valuation_upper_bound D (S.w d) a htop 2 3) hle.1)⟩

theorem direction_valuation_inheritance {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (g h : F) (Y : Γ) (hY : S.base_valuation h = Y)
    (hgh : S.base_valuation g < Y) (d : S.Dir) : S.w d g < Y := by
  subst hY
  have hh : S.base_valuation h ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hgh)
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hh
  apply valuation_strict_mono_of_nonzero hh
  rw [S.size]
  exact valuation_strict_mono_converse (by simpa using hg) hh (by rw [S.valuation_int_zero, S.valuation_int_zero]) hgh

theorem valuation_product_difference_bound_two {F : Type} [Field F] (w : Valuation F Γ) (N P Q : F) (Y : Γ)
    (hPQ : w P < w Q) (h1 : w P * w Q ≤ Y) (h2 : w (Q * N) ≤ Y) (h3 : w (N ^ 2) ≤ Y) :
    w (N * (N - P)) ≤ Y ∧ w (N * (N - Q)) ≤ Y := by
  rw [map_mul] at h2
  rw [map_pow, sq] at h3
  constructor
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N P) _) ?_
    rw [mul_max]
    refine max_le h3 ?_
    rcases le_or_gt (w N) (w Q) with h | h
    · calc w N * w P ≤ w Q * w P := mul_le_mul_left h _
        _ = w P * w Q := mul_comm _ _
        _ ≤ Y := h1
    · exact le_trans (mul_le_mul_right (le_of_lt (lt_trans hPQ h)) _) h3
  · rw [map_mul]
    refine le_trans (mul_le_mul_right (Valuation.map_sub w N Q) _) ?_
    rw [mul_max]
    exact max_le h3 (by rw [mul_comm]; exact h2)

theorem transformed_element_preserves_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ) (hz : v (algebraMap K F z) = 1)
    (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool) (k : Fin 4) :
    v (permuted_b a (algebraMap K F z) q k) = t := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, hz, ht]

theorem transformed_element_is_original {F : Type} [Field F] (a : Fin 4 → F) (ζ : F)
    (q : Fin 3 × Bool) (hq : q.1 ≠ 2) (k : Fin 4) : ∃ j, permuted_b a ζ q k = a j := by
  obtain ⟨i, s⟩ := q
  fin_cases i
  · cases s <;> fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · cases s <;> fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · exact absurd rfl hq

theorem valuation_bound_on_transformed_ratios {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (v : Valuation F Γ) (a : Fin 4 → F) (z : K) (t : Γ)
    (hz : v (algebraMap K F z) = 1) (ht : ∀ i, v (a i) = t) (q : Fin 3 × Bool)
    (hq : q.1 ≠ 2) :
    (v (pairwise_wronskian D a 2 3 / (a 2 * a 3)) ≤ cross_pair_norm D v (permuted_b a (algebraMap K F z) q) ∧
      (pairwise_wronskian D (permuted_b a (algebraMap K F z) q) 1 3 /
                          (permuted_b a (algebraMap K F z) q 1 * permuted_b a (algebraMap K F z) q 3) =
                          pairwise_wronskian D a 1 3 / (a 1 * a 3) ∨
        pairwise_wronskian D (permuted_b a (algebraMap K F z) q) 1 3 /
          (permuted_b a (algebraMap K F z) q 1 * permuted_b a (algebraMap K F z) q 3) =
          -(pairwise_wronskian D a 1 3 / (a 1 * a 3)))) ∨
    (v (pairwise_wronskian D a 1 3 / (a 1 * a 3)) ≤ cross_pair_norm D v (permuted_b a (algebraMap K F z) q) ∧
      (pairwise_wronskian D (permuted_b a (algebraMap K F z) q) 1 3 /
                          (permuted_b a (algebraMap K F z) q 1 * permuted_b a (algebraMap K F z) q 3) =
                          pairwise_wronskian D a 2 3 / (a 2 * a 3) ∨
        pairwise_wronskian D (permuted_b a (algebraMap K F z) q) 1 3 /
          (permuted_b a (algebraMap K F z) q 1 * permuted_b a (algebraMap K F z) q 3) =
          -(pairwise_wronskian D a 2 3 / (a 2 * a 3)))) := by
  have independent_on_Z := wronskian_ratio_bound D v a z t hz ht q
  have e : ∀ i j, v (pairwise_wronskian D a i j / (a i * a j)) = v (pairwise_wronskian D a i j) / t ^ 2 := by
    intro i j; rw [map_div₀, map_mul, ht, ht, sq]
  obtain ⟨i, s⟩ := q
  fin_cases i
  · left
    refine ⟨by rw [e]; simpa using independent_on_Z, ?_⟩
    cases s
    · left; simp [permuted_b, conditional_swap, flat_case_split, pairwise_wronskian]
    · right; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian]; ring
  · right
    refine ⟨by rw [e]; simpa using independent_on_Z, ?_⟩
    cases s
    · left; simp [permuted_b, conditional_swap, flat_case_split, pairwise_wronskian]
    · right; simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian]; ring
  · exact absurd rfl hq

theorem field_identity_splitting_m {F : Type} [Field F] (la m m0 a0 c1 c2 matrix_divisibility_implies_subspace_preservation : F) (ha0 : a0 ≠ 0)
    (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) (h3 : matrix_divisibility_implies_subspace_preservation ≠ 0) :
    la * (m / (c1 * c2 * matrix_divisibility_implies_subspace_preservation)) * (c2 ^ 8 / (c1 ^ 4 * matrix_divisibility_implies_subspace_preservation ^ 4)) =
      la * ((c2 / c1) ^ 4 * (c2 / matrix_divisibility_implies_subspace_preservation) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / matrix_divisibility_implies_subspace_preservation)) * (m0 / a0 ^ 3) +
        la * ((c2 / c1) ^ 4 * (c2 / matrix_divisibility_implies_subspace_preservation) ^ 4 * (a0 / c1) * (a0 / c2) * (a0 / matrix_divisibility_implies_subspace_preservation)) *
          ((m - m0) / a0 ^ 3) := by
  field_simp
  ring

theorem valuation_bound_on_moment_products (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hN : S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) < pair_sup D S.base_valuation a ^ 2)
    (hM : ∀ q : Fin 3 × Bool, q.1 ≠ 2 → ∀ k,
      S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) q) k - scaled_cross_difference D S.δ0 a 0) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a)
    (hE : ∀ d, pair_sup D (S.w d) a = max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d (q : Fin 3 × Bool), q.1 ≠ 2 → def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) → S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 ∧ S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 := by
  intro d q hq hR
  have zero_in_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have htd := derivation_w_of_equal_valuations S a hO d
  have hu0 := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 S.base_valuation z hz
  have hud := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_pow_le_pow_6 : S.w d (2 : F) = 0
    · rw [h_pow_le_pow_6]; exact zero_lt_one
    have h0 : S.base_valuation (2 : F) < 1 := by simpa using S.small
    have left_factor_ne_zero : (2 : F) ≠ 0 := fun h => h_pow_le_pow_6 (by rw [h, map_zero])
    apply valuation_strict_mono_of_nonzero one_ne_zero
    rw [S.size]
    have := valuation_strict_mono_converse (γ := S.base_valuation (2 : F)) (γ' := S.base_valuation 1) (by simpa using left_factor_ne_zero)
      (by simp) (by rw [S.valuation_int_zero, S.valuation_int_zero]) (by simpa using h0)
    simpa using this
  have h_pow_le_pow_6 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_nat := h_module_ext K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs q
  have weighted_monomial_function := valuation_bound_on_transformed_ratios D (S.w d) a z (norm_sup (S.w d) a) hud htd q hq
  have h_p_divides := transformed_element_is_original a (algebraMap K F z) q hq
  have hc0 := transformed_element_preserves_valuation S.base_valuation a z (norm_sup S.base_valuation a) hu0 zero_in_ideal q
  have hcd := transformed_element_preserves_valuation (S.w d) a z (norm_sup (S.w d) a) hud htd q
  have h_poly_range_eq_6 := (wronskian_tuple_preserves_valuation_and_derivation D (S.w d) a z hud q).2
  have h_pow_pos_2 := (wronskian_tuple_preserves_valuation_and_derivation D S.base_valuation a z hu0 q).2
  have omega1_relation := hM q hq 0
  have hxb := ht.1.2.2.2 d
  set ζ := algebraMap K F z with hζ
  set c := permuted_b a ζ q with cq_ne_zero
  set t0 := norm_sup S.base_valuation a with height_of_finite_family_nonneg
  set t := norm_sup (S.w d) a with h_norm_sq_nonneg
  set e0 := pair_sup D S.base_valuation a with he0
  set A := pairwise_wronskian D a 1 3 / (a 1 * a 3) with hA
  set C := pairwise_wronskian D a 2 3 / (a 2 * a 3) with h_c_def_3
  set N := scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3 with card_def_x
  have eval2_homogeneous_scaling_compatible_embedding_lifting : sub_equiv_inductive D c := h_exists_nat.1
  have h_x0_not_in_image : norm_sup S.base_valuation c = t0 := max_valuation_of_constant_tuple_gamma_decomposition_valuation_comparison _ _ _ hc0
  have h_norm_nonzero : norm_sup (S.w d) c = t := max_valuation_of_constant_tuple_gamma_decomposition_valuation_comparison _ _ _ hcd
  have t_ne_zero : t0 ≠ 0 := by rw [← zero_in_ideal 0]; simpa using hs.ne 0
  have h_t_ne_zero : t ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have h_e0_ne_zero : e0 ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hzb : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c ≤ (e0 ^ 2) ^ 2 := by
    rw [← pow_mul, ← hB, ← (h_exists_nat.2 hR).1]; exact hxb
  have hR' := hR
  unfold def_valuation_family_main_theorem_9 at hR'
  rw [if_neg (hC d q)] at hR'
  obtain ⟨-, hnb, hnn, -⟩ := hR'
  have hem : term_qmmesj (S.w d) c = 1 := by
    unfold term_qmmesj; rw [hcd, hcd, max_self, h_norm_nonzero]; exact div_self h_t_ne_zero
  have h_sq_bound_4 : (cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c) ^ 2 ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c := by
    unfold def_valuation_family_main_theorem_10; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have h_weight_sq_bound : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) ^ 2 ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) c := by
    unfold def_valuation_family_main_theorem_10
    rw [if_pos (by rw [hem, one_pow]; exact hnb)]
    exact le_max_right _ _
  have sq_le : ∀ x y : Γ, x ^ 2 ≤ y ^ 2 → x ≤ y := fun x y h =>
    (pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h
  have obtain_first_component : cross_pair_norm D (S.w d) c * pair_sup D (S.w d) c ≤ e0 ^ 2 := sq_le _ _ (le_trans h_sq_bound_4 hzb)
  have h_weight_bound_6 : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) c) ≤ e0 ^ 2 := sq_le _ _ (le_trans h_weight_sq_bound hzb)
  have poly_range_eq_2 : pair_sup D (S.w d) c = max (S.w d A) (S.w d C) := by rw [h_poly_range_eq_6]; exact hE d
  have hY : S.base_valuation (A * A) = e0 ^ 2 := by rw [map_mul, hF.1, sq]
  set la := pairwise_wronskian D c 1 3 / (c 1 * c 3) with hla
  obtain ⟨P, Q, hPQ, h_find_spec, h_pq_eq_ac⟩ : ∃ P Q : F, ((P = C ∧ Q = A) ∨ (P = A ∧ Q = C)) ∧
      S.w d P ≤ cross_pair_norm D (S.w d) c ∧ (la = Q ∨ la = -Q) := by
    rcases weighted_monomial_function with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨C, A, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact ⟨A, C, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  have h_log_height_nonneg_2 : S.base_valuation Q = e0 := by
    rcases hPQ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact hF.1
    · exact hF.2.1
  have h_la_ne_zero : S.base_valuation la = e0 := by
    rcases h_pq_eq_ac with h | h <;> rw [h]
    · exact h_log_height_nonneg_2
    · rw [Valuation.map_neg]; exact h_log_height_nonneg_2
  have interpolation_eq_sum : S.w d la = S.w d Q := by
    rcases h_pq_eq_ac with h | h <;> rw [h]
    rw [Valuation.map_neg]
  have hmax : max (S.w d A) (S.w d C) = max (S.w d P) (S.w d Q) := by
    rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact max_comm _ _
    · rfl
  have hlt : S.w d P < S.w d Q := by
    have h := lt_of_le_of_lt h_find_spec hnn
    rw [poly_range_eq_2, hmax] at h
    rcases max_choice (S.w d P) (S.w d Q) with hm | hm
    · rw [hm] at h; exact absurd h (lt_irrefl _)
    · rw [hm] at h; exact h
  have sw_prod_sq_bound : S.w d P * S.w d Q ≤ e0 ^ 2 := by
    refine le_trans (mul_le_mul' h_find_spec ?_) obtain_first_component
    rw [poly_range_eq_2, hmax]; exact le_max_right _ _
  have hN2 : S.w d (N ^ 2) ≤ e0 ^ 2 := by
    have h_det_nonzero := direction_valuation_inheritance S _ (A * A) _ hY hN d
    have hAC : S.w d (A * C) = S.w d P * S.w d Q := by
      rw [map_mul]
      rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact mul_comm _ _
      · rfl
    have e : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt h_det_nonzero) ?_)
    rw [hAC]; exact sw_prod_sq_bound
  have hdiff : ∀ j k, S.base_valuation (c j - c k) < t0 := by
    intro j k
    obtain ⟨j', hj⟩ := h_p_divides j
    obtain ⟨k', hk⟩ := h_p_divides k
    rw [hj, hk]; exact hO j' k'
  have cons_le_sum_pairs : ∀ i, S.base_valuation (c i) = norm_sup S.base_valuation c := fun i => by rw [h_x0_not_in_image, hc0]
  have poly_ne_zero : pair_sup D S.base_valuation c ≠ 0 := by rw [h_pow_pos_2]; exact h_e0_ne_zero
  have h_val_bound_3 : S.base_valuation (c 2 / c 3 - 1) < 1 := by
    have e : c 2 / c 3 - 1 = (c 2 - c 3) / c 3 := by rw [sub_div, div_self (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 3)]
    rw [e, map_div₀, hc0 3, div_lt_one₀ (zero_lt_iff.mpr t_ne_zero)]
    exact hdiff 2 3
  have hnab_bound : term_ajacic S.base_valuation c < 1 := by
    unfold term_ajacic diff_eighth_powers
    rw [h_x0_not_in_image, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ t_ne_zero)), ← geom_sum₂_mul, map_mul]
    calc _ ≤ t0 ^ 7 * S.base_valuation (c 0 - c 1) := by
          apply mul_le_mul_left ?_ _
          apply Valuation.map_sum_le
          intro i hi
          rw [map_mul, map_pow, map_pow, hc0, hc0, ← pow_add]
          rw [Finset.mem_range] at hi
          exact le_of_eq (congrArg _ (by omega))
      _ < t0 ^ 7 * t0 := mul_lt_mul_of_pos_left (hdiff 0 1) (zero_lt_iff.mpr (pow_ne_zero _ t_ne_zero))
      _ = t0 ^ 8 := (pow_succ t0 7).symm
  have hDE := valuation_bound_plus_term polynomial_evaluation_main_result D S.base_valuation S.δ0 h_pow_le_pow_6 S.alpha_idempotent_on_projection c eval2_homogeneous_scaling_compatible_embedding_lifting.eq eval2_homogeneous_scaling_compatible_embedding_lifting.ne eval2_homogeneous_scaling_compatible_embedding_lifting.off.1 cons_le_sum_pairs h_val_bound_3
    poly_ne_zero
  have hDF := (derivation_valuation_approximation_bounds S d c eval2_homogeneous_scaling_compatible_embedding_lifting.ne cons_le_sum_pairs poly_ne_zero hnab_bound).2
  rw [h_pow_pos_2] at hDE hDF
  set valuation_subring_integral := la * (scaled_cross_difference D S.δ0 c 0 / (c 1 * c 2 * c 3)) * (c 2 ^ 8 / (c 1 ^ 4 * c 3 ^ 4)) with valuation_subring_integral_2
  have hg2 : S.base_valuation (def_valuation_family_main_theorem_3 D (S.δ d) c + valuation_subring_integral) < e0 ^ 2 := by
    have e : def_valuation_family_main_theorem_3 D (S.δ d) c + valuation_subring_integral =
        (def_valuation_family_main_theorem_3 D (S.δ d) c - def_valuation_family_main_theorem_3 D S.δ0 c) + (def_valuation_family_main_theorem_3 D S.δ0 c + valuation_subring_integral) := by ring
    rw [e]; exact Valuation.map_add_lt _ hDF hDE
  have h_valuation_bound_23 : S.w d valuation_subring_integral ≤ e0 ^ 2 := by
    have g2_eq_expr := direction_valuation_inheritance S _ (A * A) _ hY hg2 d
    have e : valuation_subring_integral = (def_valuation_family_main_theorem_3 D (S.δ d) c + valuation_subring_integral) - def_valuation_family_main_theorem_3 D (S.δ d) c := by ring
    rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt g2_eq_expr) h_weight_bound_6)
  set U := (c 2 / c 1) ^ 4 * (c 2 / c 3) ^ 4 * (a 0 / c 1) * (a 0 / c 2) * (a 0 / c 3) with hU
  set E := la * U * ((scaled_cross_difference D S.δ0 c 0 - scaled_cross_difference D S.δ0 a 0) / a 0 ^ 3) with h_e_def
  have hu_prop : ∀ (v : Valuation F Γ) (s : Γ), s ≠ 0 → (∀ k, v (c k) = s) → v (a 0) = s →
      v U = 1 := by
    intro v s hs0 hcs map_4
    simp only [hU, map_mul, map_pow, map_div₀, hcs, map_4, div_self hs0, one_pow, mul_one]
  have key : valuation_subring_integral = la * U * N + E :=
    field_identity_splitting_m la _ _ (a 0) (c 1) (c 2) (c 3) (hs.ne 0) (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 1) (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 2) (eval2_homogeneous_scaling_compatible_embedding_lifting.ne 3)
  have h_e_eq_zero : S.base_valuation E < e0 ^ 2 := by
    rw [h_e_def, map_mul, map_mul, hu_prop S.base_valuation t0 t_ne_zero hc0 (zero_in_ideal 0), mul_one, h_la_ne_zero, sq]
    apply mul_lt_mul_of_pos_left _ (zero_lt_iff.mpr h_e0_ne_zero)
    rw [map_div₀, map_pow, zero_in_ideal 0, div_lt_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ t_ne_zero))]
    exact omega1_relation
  have h_sign_map : S.w d (Q * N) ≤ e0 ^ 2 := by
    have disc_formula := direction_valuation_inheritance S E (A * A) _ hY h_e_eq_zero d
    have h : S.w d (la * U * N) ≤ e0 ^ 2 := by
      have e : la * U * N = valuation_subring_integral - E := by rw [key]; ring
      rw [e]; exact le_trans (Valuation.map_sub _ _ _) (max_le h_valuation_bound_23 (le_of_lt disc_formula))
    rwa [map_mul, map_mul, hu_prop (S.w d) t h_t_ne_zero hcd (htd 0), mul_one, interpolation_eq_sum, ← map_mul] at h
  have hfin := valuation_product_difference_bound_two (S.w d) N P Q (e0 ^ 2) hlt sw_prod_sq_bound h_sign_map hN2
  rcases hPQ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hfin.2, hfin.1⟩
  · exact hfin

namespace symbol_moment_valuation_bounds

theorem derivation_quotient_log_derivative_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g / h) / (g / h) - (δ g / g - δ h / h)) ≤ w 2 := by
  have hm := hap.mul (g / h) h
  rw [div_mul_cancel₀ g hh, map_div₀, div_mul_cancel₀ _ ((map_ne_zero w).mpr hh)] at hm
  have coeff_eval_eq : w g ≠ 0 := (map_ne_zero w).mpr hg
  have key : δ (g / h) / (g / h) - (δ g / g - δ h / h) =
      -((δ g - g / h * δ h - h * δ (g / h)) / g) := by
    field_simp
    ring
  rw [key, Valuation.map_neg, map_div₀, div_le_iff₀ (zero_lt_iff.mpr coeff_eval_eq)]
  simpa using hm

theorem symbol_moment_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaled_cross_difference D δ c 0 =
      4 * (c 1 * c 2 * c 3) *
        ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (pairwise_wronskian D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (pairwise_wronskian D c 3 2 / (c 2 * c 3))) := by
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : (Fin.succAbove (0 : Fin 4) 0) = 1 := rfl
  have h_block_one : (Fin.succAbove (0 : Fin 4) 1) = 2 := rfl
  have h_off_diag_zero : (Fin.succAbove (0 : Fin 4) 2) = 3 := rfl
  simp only [scaled_cross_difference, three_by_three_determinant_minor, symbol, pairwise_wronskian, Derivation.leibniz_div, smul_eq_mul, Matrix.det_fin_three,
    Matrix.of_apply, Function.comp_apply, frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h_block_one, h_off_diag_zero, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem cross_ratio_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ i, w (c i) = norm_sup w c) (i j : Fin 4) :
    w (pairwise_wronskian D c i j / (c j * c i)) ≤ pair_sup D w c := by
  have hle : w (pairwise_wronskian D c i j) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2) :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  rw [pair_sup, Valuation.map_div, Valuation.map_mul, hc, hc, ← sq, div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul' hle le_rfl

theorem symbol_moment_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : approximation_sequence 2 w δ) (c : Fin 4 → F) (kernel_nonzero_3 : ∀ i, c i ≠ 0)
    (hc : ∀ i, w (c i) = norm_sup w c) :
    w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaled_cross_difference D δ c 0) ≤
      w 8 * pair_sup D w c * norm_sup w c ^ 3 := by
  have hA := derivation_quotient_log_derivative_bound w δ hap (c 2) (c 3) (kernel_nonzero_3 2) (kernel_nonzero_3 3)
  have hB := derivation_quotient_log_derivative_bound w δ hap (c 1) (c 3) (kernel_nonzero_3 1) (kernel_nonzero_3 3)
  have hX1 := cross_ratio_valuation_bound D w c hc 3 1
  have hX2 := cross_ratio_valuation_bound D w c hc 3 2
  have hP : w (c 1 * c 2 * c 3) = norm_sup w c ^ 3 := by
    rw [Valuation.map_mul, Valuation.map_mul, hc, hc, hc, pow_three, mul_assoc]
  have z_sub_x_ne_zero : w 8 = w 4 * w 2 := by
    rw [← Valuation.map_mul]; norm_num
  rw [symbol_moment_identity D δ c kernel_nonzero_3, Valuation.map_mul, Valuation.map_mul, hP]
  have hS : w ((δ (c 2 / c 3) / (c 2 / c 3) - (δ (c 2) / c 2 - δ (c 3) / c 3)) *
            (pairwise_wronskian D c 3 1 / (c 1 * c 3)) -
          (δ (c 1 / c 3) / (c 1 / c 3) - (δ (c 1) / c 1 - δ (c 3) / c 3)) *
            (pairwise_wronskian D c 3 2 / (c 2 * c 3))) ≤ w 2 * pair_sup D w c := by
    apply Valuation.map_sub_le
    · rw [Valuation.map_mul]; exact mul_le_mul' hA hX1
    · rw [Valuation.map_mul]; exact mul_le_mul' hB hX2
  calc w 4 * norm_sup w c ^ 3 * _ ≤ w 4 * norm_sup w c ^ 3 * (w 2 * pair_sup D w c) := mul_le_mul' le_rfl hS
    _ = w 8 * pair_sup D w c * norm_sup w c ^ 3 := by rw [z_sub_x_ne_zero]; ac_rfl

theorem derivation_power_identity_symbol_moment_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (z_sub_x_ne_zero : (8 : F) ≠ 0) (h0 : δ 0 = 0) (B h : F)
    (hB : B ≠ 0) (hh : h ≠ 0) :
    (B ^ 8 - 1) * symbol D δ (B ^ 8 - 1) h / 2 =
      4 * B ^ 8 * symbol D δ B h + (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B) * (D h / h) := by
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  have h2 : (2 : F) ≠ 0 := by
    intro h2
    apply z_sub_x_ne_zero
    rw [show (8 : F) = 2 * 4 by norm_num, h2, zero_mul]
  by_cases hg : B ^ 8 - 1 = 0
  · have h_intro_var2 : D B = 0 := by
      have h7 : (8 : F) * B ^ 7 ≠ 0 := mul_ne_zero z_sub_x_ne_zero (pow_ne_zero _ hB)
      have : 8 * B ^ 7 * D B = 0 := by rw [← hD, hg, map_zero]
      exact (mul_eq_zero.mp this).resolve_left h7
    rw [hg, h0]
    unfold symbol
    rw [h_intro_var2]
    field_simp
    ring
  · unfold symbol
    rw [hD]
    field_simp
    ring

theorem expansion_symbol_moment_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (z_sub_x_ne_zero : (8 : F) ≠ 0) (h0 : δ 0 = 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (kernel_nonzero_3 : ∀ i, c i ≠ 0) :
    def_valuation_family_main_theorem_3 D δ c = (c 3 / c 1) ^ 4 * lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) := by
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have hbe : diff_eighth_powers c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    unfold diff_eighth_powers
    field_simp
    linear_combination heq
  have is_homogeneous : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam pairwise_wronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have key := derivation_power_identity_symbol_moment_valuation_bounds D δ z_sub_x_ne_zero h0 (c 2 / c 3) (c 1 / c 3)
    (div_ne_zero h2 h3) (div_ne_zero h1 h3)
  rw [← is_homogeneous] at key
  rw [← key]
  unfold def_valuation_family_main_theorem_3
  rw [hbe, mul_div_cancel_left₀ _ (pow_ne_zero 8 h3)]
  field_simp

theorem natural_number_valuation_le_one_symbol_moment_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact w.map_add_le ih (le_of_eq w.map_one)

theorem valuation_power_bound_symbol_moment_valuation_bounds {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : 1 ≤ w x) (n k : ℕ) (hk : k ≤ 7) : w ((n : F) * x ^ k) ≤ w x ^ 7 := by
  rw [w.map_mul, w.map_pow]
  calc w (n : F) * w x ^ k ≤ 1 * w x ^ k :=
        mul_le_mul_of_nonneg_right (natural_number_valuation_le_one_symbol_moment_valuation_bounds w n) zero_le'
    _ = w x ^ k := one_mul _
    _ ≤ w x ^ 7 := pow_le_pow_right₀ hx hk

theorem eighth_root_near_one {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  by_contra hx'
  have hx := not_lt.mp hx'
  set x := B - 1 with h_x_def
  have fiber_product_construction : x ^ 8 = (B ^ 8 - 1) - 2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5
      + (35 : ℕ) * x ^ 4 + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) := by
    rw [h_x_def]; push_cast; ring
  have hpos : 0 < w x := lt_of_lt_of_le zero_lt_one hx
  have h7 : 0 < w x ^ 7 := pow_pos hpos 7
  have hQ : w ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1) ≤ w x ^ 7 := by
    have t := valuation_power_bound_symbol_moment_valuation_bounds w x hx
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le
      (w.map_add_le (t _ _ (by norm_num)) (t _ _ (by norm_num))) (t _ _ (by norm_num)))
      (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))) (t _ _ (by norm_num))
  have h_product_one_valuation : w x ^ 7 ≤ w x ^ 8 := pow_le_pow_right₀ hx (by norm_num)
  have one_le_pow_eighteen : 1 ≤ w x ^ 8 := one_le_pow₀ hx
  have q_pow_ten_ge_two : w (2 * ((4 : ℕ) * x ^ 7 + (14 : ℕ) * x ^ 6 + (28 : ℕ) * x ^ 5 + (35 : ℕ) * x ^ 4
      + (28 : ℕ) * x ^ 3 + (14 : ℕ) * x ^ 2 + (4 : ℕ) * x ^ 1)) < w x ^ 8 := by
    rw [w.map_mul]
    calc _ ≤ w 2 * w x ^ 7 := mul_le_mul_of_nonneg_left hQ zero_le'
      _ < w x ^ 7 := mul_lt_of_lt_one_left h7 h2
      _ ≤ w x ^ 8 := h_product_one_valuation
  have hlt : w (x ^ 8) < w x ^ 8 := by
    rw [fiber_product_construction]
    exact w.map_sub_lt (lt_of_lt_of_le hB one_le_pow_eighteen) q_pow_ten_ge_two
  rw [w.map_pow] at hlt
  exact lt_irrefl _ hlt

theorem valuation_u_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0)
    (B u : F) (T : Γ) (hB1 : w (B - 1) < 1)
    (hr : w (u - (B ^ 4 - 1)) ≤ max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))) :
    (w u * T ^ 2) ^ 2 ≤
      max (T ^ 4 * w (B ^ 8 - 1) ^ 2 / max (w (B ^ 8 - 1)) (w 4)) ((w 2 * T ^ 2) ^ 2) := by
  have hB : w B = 1 := by
    have := w.map_one_add_of_lt hB1
    rwa [add_sub_cancel] at this
  have house_pow_le_pow_house : ∀ k : ℕ, w (B ^ k - 1) ≤ 1 := fun k => by
    refine (w.map_sub _ _).trans (max_le ?_ ?_) <;> simp [hB]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, w.map_pow]
  set max_val_second_pair := w 2 with exponential_inverse_for_level_two
  set s := w (B ^ 2 - 1) with hs
  set t := w (B ^ 4 - 1) with ht
  set n := w (B ^ 8 - 1) with hn
  have hs1 : s ≤ 1 := house_pow_le_pow_house 2
  have hnt : n ≤ t := by
    have e : B ^ 8 - 1 = (B ^ 4 - 1) * (B ^ 4 + 1) := by ring
    have q_lam_sq_nonneg : w (B ^ 4 + 1) ≤ 1 := by
      refine (w.map_add _ _).trans (max_le ?_ ?_) <;> simp [hB]
    rw [hn, e, w.map_mul]
    simpa using mul_le_mul_right q_lam_sq_nonneg t
  have h_le_one : max_val_second_pair ≤ 1 := h2.le
  have approx_bounds : w (2 * (B ^ 2 - 1)) ≤ max_val_second_pair := by
    rw [w.map_mul]; simpa using mul_le_mul_right hs1 max_val_second_pair
  have exp_inv_level_two : w 4 ≤ max_val_second_pair := by
    rw [h4, pow_two]; simpa using mul_le_mul_right h_le_one max_val_second_pair
  have hu : w u ≤ max (w (u - (B ^ 4 - 1))) t := by
    have := w.map_add (u - (B ^ 4 - 1)) (B ^ 4 - 1)
    rwa [sub_add_cancel] at this
  rcases le_or_gt t max_val_second_pair with hc | hc
  · have hum : w u ≤ max_val_second_pair :=
      hu.trans (max_le (hr.trans (max_le approx_bounds (max_le exp_inv_level_two (hnt.trans hc)))) hc)
    refine le_max_of_le_right ?_
    exact pow_le_pow_left' (mul_le_mul_left hum _) 2
  · have height_of_finite_family_nonneg : t ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le' hc)
    have alternative_bound_from_bundle_holds : t ^ 2 ≤ n := by
      have e : (B ^ 4 - 1) ^ 2 = (B ^ 8 - 1) - 2 * (B ^ 4 - 1) := by ring
      have h1 : t ^ 2 ≤ max n (max_val_second_pair * t) := by
        have := w.map_sub (B ^ 8 - 1) (2 * (B ^ 4 - 1))
        rwa [← e, w.map_pow, w.map_mul] at this
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exfalso
        have h' := mul_le_mul_left h t⁻¹
        rw [pow_two, mul_inv_cancel_right₀ height_of_finite_family_nonneg, mul_inv_cancel_right₀ height_of_finite_family_nonneg] at h'
        exact absurd h' (not_le.mpr hc)
    have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
      intro h0; rw [h0] at alternative_bound_from_bundle_holds
      exact height_of_finite_family_nonneg (pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm alternative_bound_from_bundle_holds zero_le'))
    have hmax : max n (w 4) = n := by
      refine max_eq_left ?_
      rw [h4]; exact (pow_le_pow_left' hc.le 2).trans alternative_bound_from_bundle_holds
    have hut : w u ≤ t :=
      hu.trans (max_le (hr.trans (max_le (approx_bounds.trans hc.le)
        (max_le (exp_inv_level_two.trans hc.le) hnt))) le_rfl)
    refine le_max_of_le_left ?_
    rw [hmax, pow_two n, ← mul_assoc, mul_div_cancel_right₀ _ quadratic_form_real_part_nonnegativity]
    calc (w u * T ^ 2) ^ 2 ≤ (t * T ^ 2) ^ 2 := pow_le_pow_left' (mul_le_mul_left hut _) 2
      _ = T ^ 4 * t ^ 2 := by rw [mul_pow, ← pow_mul]; exact mul_comm _ _
      _ ≤ T ^ 4 * n := mul_le_mul_right alternative_bound_from_bundle_holds _

theorem char_zero_nat_cast_nonzero_symbol_moment_valuation_bounds {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (n : ℕ) (hn : n ≠ 0) : (n : F) ≠ 0 := by
  intro h
  have h' : algebraMap K F (n : K) = algebraMap K F 0 := by rw [map_natCast, map_zero, h]
  exact (Nat.cast_ne_zero.mpr hn) ((algebraMap K F).injective h')

theorem ordered_group_division_inequality {x y t : Γ} (ht : t ≠ 0) (h : x ≤ t * y) : x / t ≤ y := by
  rw [div_le_iff₀ (zero_lt_iff.mpr ht), mul_comm]
  exact h

theorem valuation_eight_le_two {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) :
    w 8 ≤ w 2 := by
  have e : (8 : F) = 2 * (2 * 2) := by norm_num
  rw [e, map_mul, map_mul]
  exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)

theorem valuation_bound_for_lambda_times_m (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (h2 : w 2 < 1) (hap : approximation_sequence 2 w δ) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (kernel_nonzero_3 : ∀ i, c i ≠ 0) (hc : ∀ i, w (c i) = norm_sup w c) (hb : term_ajacic w c < 1) :
    (w (lam D c * scaled_cross_difference D δ c 0) / norm_sup w c ^ 3) ^ 2 ≤ max (def_valuation_family_main_theorem_10 D w δ c) ((w 2 * pair_sup D w c ^ 2) ^ 2) := by
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by
    exact_mod_cast char_zero_nat_cast_nonzero_symbol_moment_valuation_bounds (K := K) (F := F) 8 (by norm_num)
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    exact_mod_cast char_zero_nat_cast_nonzero_symbol_moment_valuation_bounds (K := K) (F := F) 2 (by norm_num)
  have h0 : δ 0 = 0 := by simpa using hap.add 0 0
  have valuation_bound_submodule_2 : norm_sup w c ≠ 0 := by rw [← hc 0]; exact (map_ne_zero w).mpr (kernel_nonzero_3 0)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i j, w (c i / c j) = 1 := fun i j => by rw [map_div₀, hc, hc, div_self valuation_bound_submodule_2]
  have hwB : w (c 2 / c 3) = 1 := house_one_le_one_house_function_and_theta_polynomials 2 3
  have kronecker_delta_eq_one_5 : w (c 3 / c 1) = 1 := house_one_le_one_house_function_and_theta_polynomials 3 1
  have h_decomp_5 : w (c 1 * c 2 * c 3) = norm_sup w c ^ 3 := by rw [map_mul, map_mul, hc, hc, hc, pow_three']
  have hbe : diff_eighth_powers c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    rw [diff_eighth_powers, mul_sub, mul_one, ← mul_pow, mul_div_cancel₀ _ (kernel_nonzero_3 3)]
    linear_combination heq
  have hnb : term_ajacic w c = w ((c 2 / c 3) ^ 8 - 1) := by
    rw [term_ajacic, hbe, map_mul, map_pow, hc 3, mul_comm, mul_div_assoc, div_self (pow_ne_zero 8 valuation_bound_submodule_2),
      mul_one]
  have hem : term_qmmesj w c = 1 := by rw [term_qmmesj, hc, hc, max_self, div_self valuation_bound_submodule_2]
  have hL : w (lam D c) ≤ pair_sup D w c := by
    rw [lam, map_div₀, map_mul, hc, hc, ← pow_two, pair_sup, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D c q.1 q.2))
      (Finset.mem_univ (3, 1))) _
  have coordinate_satisfies_H : w (def_valuation_family_main_theorem_3 D δ c) ^ 2 ≤ def_valuation_family_main_theorem_10 D w δ c := by
    rw [def_valuation_family_main_theorem_10, if_pos (by rw [hem, one_pow]; exact hb)]
    exact le_max_right _ _
  have hz2 : term_hjnnub D w c ≤ def_valuation_family_main_theorem_10 D w δ c := by
    rw [def_valuation_family_main_theorem_10]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hpos : term_hjnnub D w c =
      pair_sup D w c ^ 4 * w ((c 2 / c 3) ^ 8 - 1) ^ 2 / max (w ((c 2 / c 3) ^ 8 - 1)) (w 4) := by
    rw [term_hjnnub, hem, hnb]
    simp only [one_pow, one_mul, mul_one]
  have hB1 := eighth_root_near_one w h2 (c 2 / c 3) (by rw [← hnb]; exact hb)
  have hr := (polynomial_evaluation_main_result K F w δ h2 hap).2 (c 2 / c 3) hB1
  have hE := valuation_u_bound w h2 h_pow_le_pow_6 (c 2 / c 3) _ (pair_sup D w c) hB1 hr
  have hC := expansion_symbol_moment_valuation_bounds D δ c z_sub_x_ne_zero h0 heq kernel_nonzero_3
  have h_degree_bound_7 := symbol_moment_valuation_bound D w δ hap c kernel_nonzero_3 hc
  have hP : w (def_valuation_family_main_theorem_3 D δ c) =
      w (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c)) := by
    rw [hC, map_mul, map_mul, map_mul, map_pow, kronecker_delta_eq_one_5, one_pow, one_mul]
  have v_le_bound_expr : (c 2 / c 3) ^ 8 * (lam D c * scaled_cross_difference D δ c 0) =
      c 1 * c 2 * c 3 * (lam D c * (4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c) -
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * lam D c ^ 2) -
      (c 2 / c 3) ^ 8 * lam D c *
        (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) * (c 1 * c 2 * c 3) - scaled_cross_difference D δ c 0) := by
    ring
  have hx : w ((c 2 / c 3) ^ 8 * (lam D c * scaled_cross_difference D δ c 0)) = w (lam D c * scaled_cross_difference D δ c 0) := by
    rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have h1 : w (lam D c * scaled_cross_difference D δ c 0) ≤ max (norm_sup w c ^ 3 * max (w (def_valuation_family_main_theorem_3 D δ c))
      (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * pair_sup D w c ^ 2))
      (pair_sup D w c * (w 8 * pair_sup D w c * norm_sup w c ^ 3)) := by
    rw [← hx, v_le_bound_expr]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ ?_)
    · rw [map_mul, h_decomp_5, hP]
      refine mul_le_mul_right (le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl ?_)) _
      rw [map_mul, map_pow]
      exact mul_le_mul_right (pow_le_pow_left' hL 2) _
    · rw [map_mul, map_mul, map_pow, hwB, one_pow, one_mul]
      exact mul_le_mul' hL h_degree_bound_7
  have hY : w (lam D c * scaled_cross_difference D δ c 0) ≤ norm_sup w c ^ 3 * max (w (def_valuation_family_main_theorem_3 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * pair_sup D w c ^ 2)
        (w 2 * pair_sup D w c ^ 2)) := by
    refine le_trans h1 (max_le ?_ ?_)
    · exact mul_le_mul_right (max_le_max le_rfl (le_max_left _ _)) _
    · have e : pair_sup D w c * (w 8 * pair_sup D w c * norm_sup w c ^ 3) = norm_sup w c ^ 3 * (w 8 * pair_sup D w c ^ 2) := by
        rw [pow_two]; ac_rfl
      rw [e]
      refine mul_le_mul_right (le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))) _
      exact mul_le_mul_left (valuation_eight_le_two w h2) _
  refine le_trans (pow_le_pow_left' (ordered_group_division_inequality (pow_ne_zero 3 valuation_bound_submodule_2) hY) 2) ?_
  rcases max_choice (w (def_valuation_family_main_theorem_3 D δ c))
      (max (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * pair_sup D w c ^ 2)
        (w 2 * pair_sup D w c ^ 2)) with h | h <;> rw [h]
  · exact le_trans coordinate_satisfies_H (le_max_left _ _)
  · rcases max_choice
        (w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3)) * pair_sup D w c ^ 2)
        (w 2 * pair_sup D w c ^ 2) with h' | h' <;> rw [h']
    · exact le_trans hE (max_le_max (by rw [← hpos]; exact hz2) le_rfl)
    · exact le_max_right _ _

theorem valuation_weighted_bound_lt_square {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (g : F) (Y : Γ) (hY : Y ≠ 0)
    (hg : S.base_valuation g = Y) : S.w d 2 * S.w d g ^ 2 < Y ^ 2 := by
  have hg0 : g ≠ 0 := fun h => hY (by rw [← hg, h, map_zero])
  have h_bound_plus_kappa : Y ^ 2 ≠ 0 := pow_ne_zero 2 hY
  rw [← map_pow, ← map_mul]
  by_cases h0 : S.w d (2 * g ^ 2) = 0
  · rw [h0]; exact zero_lt_iff.mpr h_bound_plus_kappa
  have left_factor_ne_zero : (2 : F) * g ^ 2 ≠ 0 := fun h => h0 (by rw [h, map_zero])
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have hgp : S.base_valuation (g ^ 2) ≠ 0 := by simpa using pow_ne_zero 2 hg0
  apply valuation_strict_mono_of_nonzero h_bound_plus_kappa
  rw [S.size]
  have e : Y ^ 2 = S.base_valuation (g ^ 2) := by rw [map_pow, hg]
  rw [e]
  apply valuation_strict_mono_converse (by simpa using left_factor_ne_zero) hgp (by rw [S.valuation_int_zero, S.valuation_int_zero])
  rw [map_mul]
  calc S.base_valuation 2 * S.base_valuation (g ^ 2) < 1 * S.base_valuation (g ^ 2) :=
        mul_lt_mul_of_pos_right aeval_homogeneous_scaling_span_integrality_transcendence (zero_lt_iff.mpr hgp)
    _ = S.base_valuation (g ^ 2) := one_mul _


theorem valuation_bound_under_perturbation (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a)
    (hE : ∀ d, pair_sup D (S.w d) a = max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) →
      S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0) ≤
        pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3 := by
  intro d s hR
  have hζ1 : S.w d (algebraMap K F z) = 1 := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 _ z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_pow_le_pow_6 : S.w d (2 : F) = 0
    · rw [h_pow_le_pow_6]; exact zero_lt_one
    have h0 : S.base_valuation (2 : F) < 1 := by simpa using S.small
    have left_factor_ne_zero : (2 : F) ≠ 0 := fun h => h_pow_le_pow_6 (by rw [h, map_zero])
    apply valuation_strict_mono_of_nonzero one_ne_zero
    rw [S.size]
    have := valuation_strict_mono_converse (γ := S.base_valuation (2 : F)) (γ' := S.base_valuation 1) (by simpa using left_factor_ne_zero)
      (by simp) (by rw [S.valuation_int_zero, S.valuation_int_zero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_nat := h_module_ext K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)
  have hxi := (h_exists_nat.2 hR).1
  have htop := derivation_w_of_equal_valuations S a hO d
  have h_s_c_ne_zero : ∀ i, S.w d (permuted_b a (algebraMap K F z) (2, s) i) = norm_sup (S.w d) a := by
    intro i
    fin_cases i <;> cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, hζ1, htop]
  have hnc : norm_sup (S.w d) (permuted_b a (algebraMap K F z) (2, s)) = norm_sup (S.w d) a :=
    max_valuation_of_constant_tuple_gamma_decomposition_valuation_comparison _ _ _ h_s_c_ne_zero
  have hDA := wronskian_tuple_preserves_valuation_and_derivation D (S.w d) a z hζ1 (2, s)
  have hb : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1 := by
    have hR' := hR
    unfold def_valuation_family_main_theorem_9 at hR'
    rw [if_neg (hC d (2, s))] at hR'
    exact hR'.2.1
  have hF' := valuation_bound_for_lambda_times_m polynomial_evaluation_main_result D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) h2
    (S.ap d) h_exists_nat.1.eq h_exists_nat.1.ne (fun i => by rw [h_s_c_ne_zero, hnc]) hb
  have is_homogeneous : S.w d (lam D (permuted_b a (algebraMap K F z) (2, s)) *
      scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0) =
      S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0) := by
    have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
    have zeta_nonneg : algebraMap K F z ≠ 0 := fun h => by
      rw [h, map_zero] at hζ1; exact zero_ne_one hζ1
    have imaginary_part_inequality := hs.ne 1
    have analytic_equiv_property_implication := hs.ne 3
    cases s
    · have e : lam D (permuted_b a (algebraMap K F z) (2, false)) = pairwise_wronskian D a 1 3 / (a 1 * a 3) := by
        simp only [lam, permuted_b, conditional_swap, flat_case_split, pairwise_wronskian]
        simp [Derivation.leibniz, hD]
        field_simp
      rw [e]
    · have e : lam D (permuted_b a (algebraMap K F z) (2, true)) = -(pairwise_wronskian D a 1 3 / (a 1 * a 3)) := by
        simp only [lam, permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian]
        simp [Derivation.leibniz, hD]
        field_simp
        ring
      rw [e, neg_mul, Valuation.map_neg]
  rw [is_homogeneous, hnc, hDA.2, ← hxi] at hF'
  have hX := ht.1.2.2.2 d
  rw [hB] at hX
  have h_pow_pos_2 : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have hlt : S.w d 2 * pair_sup D (S.w d) a ^ 2 < pair_sup D S.base_valuation a ^ 2 := by
    rw [hE d]
    rcases max_choice (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)))
      with hm | hm
    · rw [hm]; exact valuation_weighted_bound_lt_square S d _ _ h_pow_pos_2 hF.1
    · rw [hm]; exact valuation_weighted_bound_lt_square S d _ _ h_pow_pos_2 hF.2.1
  have bounded_rational_projection_from_linear_map : (pair_sup D S.base_valuation a ^ 2) ^ 2 = pair_sup D S.base_valuation a ^ 4 := by rw [← pow_mul]
  have hsq : (S.w d 2 * pair_sup D (S.w d) a ^ 2) ^ 2 ≤ pair_sup D S.base_valuation a ^ 4 := by
    rw [← bounded_rational_projection_from_linear_map]; exact pow_le_pow_left' (le_of_lt hlt) 2
  have hk : (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0) /
      norm_sup (S.w d) a ^ 3) ^ 2 ≤ (pair_sup D S.base_valuation a ^ 2) ^ 2 := by
    rw [bounded_rational_projection_from_linear_map]; exact le_trans hF' (max_le hX hsq)
  have transfer_prop_a := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hk
  have quadratic_form_real_part_nonnegativity : norm_sup (S.w d) a ^ 3 ≠ 0 :=
    pow_ne_zero 3 (by rw [← htop 0]; simpa using hs.ne 0)
  calc _ = S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0) /
        norm_sup (S.w d) a ^ 3 * norm_sup (S.w d) a ^ 3 := (div_mul_cancel₀ _ quadratic_form_real_part_nonnegativity).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right transfer_prop_a zero_le

theorem lex_first_projection_of_multiplicative (u : Multiplicative (ℝ ×ₗ ℤ)) :
    log_cubed_bound (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [log_cubed_bound]

theorem multiplicative_symbol_moment_valuation_bounds {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul, lex_first_projection_of_multiplicative, lex_first_projection_of_multiplicative,
    lex_first_projection_of_multiplicative, toAdd_mul, ofLex_add, Prod.fst_add]

theorem pow_symbol_moment_valuation_bounds {γ : Γ} (h : γ ≠ 0) (n : ℕ) : log_cubed_bound (γ ^ n) = n * log_cubed_bound γ := by
  induction n with
  | zero =>
    rw [pow_zero, ← WithZero.coe_one, lex_first_projection_of_multiplicative]
    simp
  | succ n ih =>
    rw [pow_succ, multiplicative_symbol_moment_valuation_bounds (pow_ne_zero _ h) h, ih]
    push_cast
    ring

theorem difference_formula_symbol_moment_valuation_bounds {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (b : Fin 4 → F) (φ : F) :
    scaled_cross_difference D δ b 0 - scaled_cross_difference D δ' b 0 = 4 * ((δ (b 1) - δ' (b 1) - φ * D (b 1)) * pairwise_wronskian D b 2 3 -
      (δ (b 2) - δ' (b 2) - φ * D (b 2)) * pairwise_wronskian D b 1 3 +
      (δ (b 3) - δ' (b 3) - φ * D (b 3)) * pairwise_wronskian D b 1 2) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, pairwise_wronskian, Fin.succAbove]
  ring

theorem valuation_difference_of_strict (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a)
    (hE : ∀ d, pair_sup D (S.w d) a = max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * (scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0 -
      scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) (2, s)) 0)) < pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3 := by
  intro d s
  have hu0 : S.base_valuation (algebraMap K F z) = 1 := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 _ z hz
  obtain ⟨hnA, hep⟩ := wronskian_tuple_preserves_valuation_and_derivation D S.base_valuation a z hu0 (2, s)
  obtain ⟨φ, hφ⟩ := S.compat d
  have zero_in_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  set c := permuted_b a (algebraMap K F z) (2, s) with hc
  set g := pairwise_wronskian D a 1 3 / (a 1 * a 3) with hg
  have h_s_c_ne_zero : ∀ i, S.base_valuation (c i) = norm_sup S.base_valuation a := by
    intro i
    cases s <;> fin_cases i <;> simp [hc, permuted_b, conditional_swap, flat_case_split, swap_last_two, map_mul, hu0, zero_in_ideal]
  have hnz : norm_sup S.base_valuation a ≠ 0 := by rw [← zero_in_ideal 0]; simpa using hs.ne 0
  have hg0 : g ≠ 0 :=
    div_ne_zero (hs.coprime_quadruple_derivative_nonzero 1 3 (by decide)) (mul_ne_zero (hs.ne 1) (hs.ne 3))
  have h_tau_bound_3 : pair_sup D S.base_valuation a ≠ 0 := by rw [← hF.1]; simpa using hg0
  have intertwining_structured_decomposition_partition_3 : ∀ j k, S.base_valuation (pairwise_wronskian D c j k) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := by
    intro j k
    have h1 : S.base_valuation (pairwise_wronskian D c j k) ≤
        Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2)) :=
      Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2)) (Finset.mem_univ (j, k))
    have h2 : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D c q.1 q.2)) =
        pair_sup D S.base_valuation c * norm_sup S.base_valuation c ^ 2 := by
      rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [hnA]; exact hnz))]
    rw [h2, hep, hnA] at h1
    exact h1
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have he : ∀ i, S.base_valuation (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.base_valuation 2 * norm_sup S.base_valuation a := by
    intro i
    have := hφ (c i)
    rw [h_s_c_ne_zero i] at this
    simpa using this
  have log_height_bound : ∀ i j k, S.base_valuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * pairwise_wronskian D c j k) ≤
      S.base_valuation 2 * norm_sup S.base_valuation a * (pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2) := by
    intro i j k
    rw [map_mul]
    exact mul_le_mul' (he i) (intertwining_structured_decomposition_partition_3 j k)
  have hdiff : S.base_valuation (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) ≤
      S.base_valuation 4 * (S.base_valuation 2 * norm_sup S.base_valuation a * (pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2)) := by
    rw [difference_formula_symbol_moment_valuation_bounds D (S.δ d) S.δ0 c φ, map_mul]
    refine mul_le_mul' le_rfl ?_
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (log_height_bound 1 2 3) (log_height_bound 2 1 3)) (log_height_bound 3 1 2)
  set y := g ^ 2 * a 0 ^ 3 with hy
  have hwy : S.base_valuation y = pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 3 := by
    rw [hy, map_mul, map_pow, map_pow, hF.1, zero_in_ideal]
  have hy0 : S.base_valuation y ≠ 0 := by
    rw [hwy]; exact mul_ne_zero (pow_ne_zero _ h_tau_bound_3) (pow_ne_zero _ hnz)
  have z_sub_x_ne_zero : S.base_valuation (8 : F) = S.base_valuation 4 * S.base_valuation 2 := by rw [← map_mul]; norm_num
  have h_m_bound : S.base_valuation (8 : F) < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have h_finite_family : S.base_valuation (g * (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0)) < S.base_valuation y := by
    rw [map_mul, hF.1]
    calc pair_sup D S.base_valuation a * S.base_valuation (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0)
        ≤ pair_sup D S.base_valuation a * (S.base_valuation 4 * (S.base_valuation 2 * norm_sup S.base_valuation a * (pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2))) :=
          mul_le_mul' le_rfl hdiff
      _ = S.base_valuation (8 : F) * S.base_valuation y := by
          rw [z_sub_x_ne_zero, hwy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ < S.base_valuation y := mul_lt_of_lt_one_left (zero_lt_iff.mpr hy0) h_m_bound
  have hnd : S.w d (a 0) = norm_sup (S.w d) a := derivation_w_of_equal_valuations S a hO d 0
  have norm_sup_ne_zero_2 : norm_sup (S.w d) a ≠ 0 := by rw [← hnd]; simpa using hs.ne 0
  have r_nonneg : pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ h_tau_bound_3) (pow_ne_zero _ norm_sup_ne_zero_2)
  by_cases hx : g * (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr r_nonneg
  apply valuation_strict_mono_of_nonzero r_nonneg
  rw [S.size]
  have hl := valuation_strict_mono_converse (by simpa using hx) hy0 (by rw [S.valuation_int_zero, S.valuation_int_zero]) h_finite_family
  have hlg : log_cubed_bound (norm_sup (S.w d) a) = log_cubed_bound (norm_sup S.base_valuation a) := by rw [← hnd, ← zero_in_ideal 0, S.size]
  rw [hwy, multiplicative_symbol_moment_valuation_bounds (pow_ne_zero _ h_tau_bound_3) (pow_ne_zero _ hnz),
    pow_symbol_moment_valuation_bounds hnz, ← hlg, ← pow_symbol_moment_valuation_bounds norm_sup_ne_zero_2,
    ← multiplicative_symbol_moment_valuation_bounds (pow_ne_zero _ h_tau_bound_3) (pow_ne_zero _ norm_sup_ne_zero_2)] at hl
  exact hl

theorem valuation_bound_combined_estimate (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a)
    (hE : ∀ d, pair_sup D (S.w d) a = max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))))
    (hM2 : ∀ s k, S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) (2, s)) k - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) <
      pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3)
    (hK : ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) →
      S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0) ≤
        pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3)
    (hK' : ∀ d s, S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * (scaled_cross_difference D (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) 0 -
      scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) (2, s)) 0)) < pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3) :
    ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) →
      S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) * (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3 + pairwise_wronskian D a 1 3 / (a 1 * a 3))) ≤
        pair_sup D S.base_valuation a ^ 2 := by
  intro d s hR
  set A := pairwise_wronskian D a 1 3 / (a 1 * a 3) with set_a_def
  set c := permuted_b a (algebraMap K F z) (2, s) with h_c_def
  have log_height_nonneg_2 : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have zero_in_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
    intro i
    rw [hk']
    apply Valuation.map_eq_of_sub_lt
    rw [← hk']; exact hO i k
  have norm_nonzero_3 : norm_sup S.base_valuation a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le (hO 0 0))
  have ha0 : a 0 ≠ 0 := fun h => norm_nonzero_3 (by rw [← zero_in_ideal 0, h, map_zero])
  have moller_character_formula : S.w d (a 0) = norm_sup (S.w d) a := derivation_w_of_equal_valuations S a hO d 0
  have norm_sup_eval : norm_sup (S.w d) a ≠ 0 := by rw [← moller_character_formula]; simpa using ha0
  have h1 : S.w d (A * scaled_cross_difference D S.δ0 c 0) ≤ pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3 := by
    have e : A * scaled_cross_difference D S.δ0 c 0 =
        A * scaled_cross_difference D (S.δ d) c 0 - A * (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (hK d s hR) (le_of_lt (hK' d s)))
  have h2 : S.w d (A * (scaled_cross_difference D S.δ0 c 0 - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A))) <
      pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3 := by
    have hw0 : S.base_valuation (A * (scaled_cross_difference D S.δ0 c 0 - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A))) <
        pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 3 := by
      rw [map_mul, hF.1]
      calc pair_sup D S.base_valuation a * S.base_valuation (scaled_cross_difference D S.δ0 c 0 - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A))
          < pair_sup D S.base_valuation a * (pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3) :=
            mul_lt_mul_of_pos_left (hM2 s 0) (zero_lt_iff.mpr log_height_nonneg_2)
        _ = pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 3 := by rw [← mul_assoc, ← sq]
    obtain ⟨κ, hκ⟩ := S.scale A
    have h_nonneg_expression : S.base_valuation (algebraMap K F κ) = pair_sup D S.base_valuation a := hκ.symm.trans hF.1
    have h_forall : algebraMap K F κ ≠ 0 := fun h => log_height_nonneg_2 (by rw [← h_nonneg_expression, h, map_zero])
    have h_kappa_eq_sum : S.w d (algebraMap K F κ) = pair_sup D S.base_valuation a := by
      rw [← h_nonneg_expression]
      exact gamma_injective_on_components (by simpa using h_forall) (by simpa using h_forall) (S.size _ _)
        (by rw [S.const, S.valuation_int_zero])
    have h_e4_nonzero : algebraMap K F κ ^ 2 * a 0 ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_forall) (pow_ne_zero _ ha0)
    have disc_formula : S.w d (algebraMap K F κ ^ 2 * a 0 ^ 3) = pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_kappa_eq_sum, moller_character_formula]
    have h_e_eq_zero : S.base_valuation (algebraMap K F κ ^ 2 * a 0 ^ 3) = pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 3 := by
      rw [map_mul, map_pow, map_pow, h_nonneg_expression, zero_in_ideal 0]
    rw [← disc_formula]
    by_cases norm_nonneg_z : A * (scaled_cross_difference D S.δ0 c 0 - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A)) = 0
    · rw [norm_nonneg_z, map_zero]; exact zero_lt_iff.mpr (by simpa using h_e4_nonzero)
    apply valuation_strict_mono_of_nonzero (by simpa using h_e4_nonzero)
    rw [S.size, S.size]
    exact valuation_strict_mono_converse (by simpa using norm_nonneg_z) (by simpa using h_e4_nonzero) (by rw [S.valuation_int_zero, S.valuation_int_zero])
      (h_e_eq_zero ▸ hw0)
  have h3 : S.w d (A * (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A)) ≤ pair_sup D S.base_valuation a ^ 2 * norm_sup (S.w d) a ^ 3 := by
    have e : A * (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A) =
        A * scaled_cross_difference D S.δ0 c 0 - A * (scaled_cross_difference D S.δ0 c 0 - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le h1 (le_of_lt h2))
  have e : A * (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3 + A) = A * (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * A) / a 0 ^ 3 := by
    field_simp
  rw [e, map_div₀, map_pow, moller_character_formula]
  exact (div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ norm_sup_eval))).mpr h3

theorem mul_law {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul]
  rfl

theorem log_cubed_bound_one_eq_zero : log_cubed_bound (1 : Γ) = 0 := by
  have h := mul_law (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
  rw [mul_one] at h
  linarith

theorem valuation_product_and_square_bounds (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a)
    (hE : ∀ d, pair_sup D (S.w d) a = max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) →
      S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) - pairwise_wronskian D a 2 3 / (a 2 * a 3)) *
          max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))) ≤ pair_sup D S.base_valuation a ^ 2 ∧
        S.w d 2 * max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))) ^ 2 <
          pair_sup D S.base_valuation a ^ 2 := by
  intro d s hR
  have hY : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply ht.1.1
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact (pow_eq_zero_iff two_ne_zero).mp this
  have ht' := derivation_w_of_equal_valuations S a hO d
  have hu := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_2 (S.w d) z hz
  have h2 : S.w d 2 < 1 := by
    by_cases h_pow_le_pow_6 : S.w d (2 : F) = 0
    · rw [h_pow_le_pow_6]; exact zero_lt_one
    have h0 : S.base_valuation (2 : F) < 1 := by simpa using S.small
    have left_factor_ne_zero : (2 : F) ≠ 0 := fun h => h_pow_le_pow_6 (by rw [h, map_zero])
    apply valuation_strict_mono_of_nonzero one_ne_zero
    rw [S.size]
    have := valuation_strict_mono_converse (γ := S.base_valuation (2 : F)) (γ' := S.base_valuation 1) (by simpa using left_factor_ne_zero)
      (by simp) (by rw [S.valuation_int_zero, S.valuation_int_zero]) (by simpa using h0)
    simpa using this
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h_exists_nat := (h_module_ext K F D (S.w d) (S.δ d) a (algebraMap K F z) h2 (S.ap d) hz' hs (2, s)).2 hR
  have hb := ht.1.2.2.2 d
  rw [h_exists_nat.1, hB] at hb
  have hz2 : (cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) *
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s))) ^ 2 ≤
      def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) := by
    unfold def_valuation_family_main_theorem_10
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnn : cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) *
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) ≤ pair_sup D S.base_valuation a ^ 2 := by
    have h4 : (cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) *
        pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s))) ^ 2 ≤ (pair_sup D S.base_valuation a ^ 2) ^ 2 := by
      rw [← pow_mul]; exact le_trans hz2 hb
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h4
  have independent_on_Z := wronskian_ratio_bound D (S.w d) a z (norm_sup (S.w d) a) hu ht' (2, s)
  have kernel_nonzero_3 := hs.ne
  have e : pairwise_wronskian D a 1 3 / (a 1 * a 3) - pairwise_wronskian D a 2 3 / (a 2 * a 3) = pairwise_wronskian D a 1 2 / (a 1 * a 2) := by
    have h1 := kernel_nonzero_3 1
    have h2' := kernel_nonzero_3 2
    have h3 := kernel_nonzero_3 3
    simp only [pairwise_wronskian]
    field_simp
    ring
  have hAC : S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) - pairwise_wronskian D a 2 3 / (a 2 * a 3)) ≤
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) := by
    rw [e, map_div₀, map_mul, ht', ht', ← sq]
    simpa using independent_on_Z
  have hep : pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) =
      max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))) := by
    rw [(wronskian_tuple_preserves_valuation_and_derivation D (S.w d) a z hu (2, s)).2, hE d]
  constructor
  · rw [← hep]
    exact le_trans (mul_le_mul_left hAC _) hnn
  · set M := max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3))) with matrix_def_proof
    have h_poly_coeff_nonneg : pairwise_wronskian D a 1 3 / (a 1 * a 3) ≠ 0 := by
      intro h0; apply hY; rw [← hF.1, h0, map_zero]
    have omega1_relation : M ≠ 0 := by
      intro h0
      have : S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3)) ≤ 0 := h0 ▸ le_max_left _ _
      exact h_poly_coeff_nonneg ((S.w d).zero_iff.mp (le_antisymm this zero_le))
    have rho_edge_bound : log_cubed_bound M = log_cubed_bound (pair_sup D S.base_valuation a) := by
      rcases max_choice (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)))
        with h | h
      · rw [matrix_def_proof, h, S.size, hF.1]
      · rw [matrix_def_proof, h, S.size, hF.2.1]
    by_cases h_pow_le_pow_6 : (2 : F) = 0
    · rw [h_pow_le_pow_6, map_zero, zero_mul]
      exact zero_lt_iff.mpr (pow_ne_zero 2 hY)
    have exists_lift_with_decomposition : S.w d (2 : F) ≠ 0 := by simpa using h_pow_le_pow_6
    have linear_le_tower : log_cubed_bound (S.w d 2) < 0 := by
      rw [S.size, ← log_cubed_bound_one_eq_zero]
      have h0 : S.base_valuation (2 : F) < 1 := by simpa using S.small
      have := valuation_strict_mono_converse (γ := S.base_valuation (2 : F)) (γ' := S.base_valuation 1) (by simpa using h_pow_le_pow_6)
        (by simp) (by rw [S.valuation_int_zero, S.valuation_int_zero]) (by simpa using h0)
      simpa using this
    apply valuation_strict_mono_of_nonzero (pow_ne_zero 2 hY)
    rw [sq, sq, mul_law exists_lift_with_decomposition (mul_ne_zero omega1_relation omega1_relation),
      mul_law omega1_relation omega1_relation, mul_law hY hY, rho_edge_bound]
    linarith

theorem exists_preimage_of_f_squared {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) :
    ∃ g : F, pair_sup D S.base_valuation a ^ 2 = S.base_valuation g := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.base_valuation (a i))
  have hk' : norm_sup S.base_valuation a = S.base_valuation (a k) := hk
  refine ⟨(pairwise_wronskian D a q.1 q.2 / a k ^ 2) ^ 2, ?_⟩
  have he : pair_sup D S.base_valuation a = S.base_valuation (pairwise_wronskian D a q.1 q.2) / norm_sup S.base_valuation a ^ 2 := by
    unfold pair_sup; rw [hq]
  rw [he, hk', map_pow, map_div₀, map_pow]

theorem valuation_propagation_of_sum_bound {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (hN : S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) < pair_sup D S.base_valuation a ^ 2) :
    ∀ d, S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) <
      pair_sup D S.base_valuation a ^ 2 := by
  intro d
  obtain ⟨g, hg⟩ := exists_preimage_of_f_squared S a
  have hpos : 0 < pair_sup D S.base_valuation a ^ 2 := lt_of_le_of_lt zero_le hN
  have hg0 : S.base_valuation g ≠ 0 := by rw [← hg]; exact ne_of_gt hpos
  by_cases hx : (scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 +
      (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = 0
  · rw [hx, map_zero]; exact hpos
  rw [hg] at hN ⊢
  apply valuation_strict_mono_of_nonzero hg0
  rw [S.size]
  exact valuation_strict_mono_converse (by simpa using hx) hg0 (by rw [S.valuation_int_zero, S.valuation_int_zero]) hN

theorem valuation_product_bounds_from_quadratic {F : Type} [Field F] (w : Valuation F Γ) (A C N : F) (e : Γ)
    (hAN : w (A * (N + A)) ≤ e ^ 2) (hAC : w (A - C) * max (w A) (w C) ≤ e ^ 2)
    (h_w_bound_12 : w (N ^ 2 + A * C) < e ^ 2) (h2 : w 2 * max (w A) (w C) ^ 2 < e ^ 2) :
    w (N * (N - A)) ≤ e ^ 2 ∧ w (N * (N - C)) ≤ e ^ 2 := by
  set v := max (w A) (w C) with v_def_x
  have h_trdeg_mono : ∀ x y z : F, w (x - y - z) ≤ max (max (w x) (w y)) (w z) := fun x y z =>
    le_trans (w.map_sub _ _) (max_le_max (w.map_sub _ _) le_rfl)
  by_cases boolean_component_weight : v ≤ e
  · have ha : w A ≤ e := le_trans (le_max_left _ _) boolean_component_weight
    have hc : w C ≤ e := le_trans (le_max_right _ _) boolean_component_weight
    have w_ac_bound : w (A * C) ≤ e ^ 2 := by
      rw [w.map_mul, sq]; exact mul_le_mul' ha hc
    have hN2 : w N ^ 2 ≤ e ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h]
      exact le_trans (w.map_sub _ _) (max_le h_w_bound_12.le w_ac_bound)
    have hn : w N ≤ e := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2
    constructor
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn ha))
    · rw [w.map_mul, sq]
      exact mul_le_mul' hn (le_trans (w.map_sub _ _) (max_le hn hc))
  · have hv' : e < v := lt_of_not_ge boolean_component_weight
    have hE : e ^ 2 < v ^ 2 := pow_lt_pow_left₀ hv' zero_le two_ne_zero
    have hsub : w (A - C) < v := by
      by_contra h
      rw [not_lt] at h
      have : v * v ≤ e ^ 2 := le_trans (mul_le_mul_of_nonneg_right h zero_le) hAC
      rw [← sq] at this
      exact absurd hE (not_lt.2 this)
    have hac : w A = v ∧ w C = v := by
      rcases lt_trichotomy (w A) (w C) with h | h | h
      · have h1 : w (A - C) = w C := w.map_sub_eq_of_lt_right h
        have h2 : v = w C := max_eq_right h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
      · exact ⟨by rw [v_def_x, h, max_self], by rw [v_def_x, h, max_self]⟩
      · have h1 : w (A - C) = w A := w.map_sub_eq_of_lt_left h
        have h2 : v = w A := max_eq_left h.le
        rw [h1, ← h2] at hsub; exact absurd hsub (lt_irrefl _)
    obtain ⟨ha, hc⟩ := hac
    have h_w_map_mul : w (A * C) = v ^ 2 := by rw [w.map_mul, ha, hc, sq]
    have hN2 : w N ^ 2 = v ^ 2 := by
      have h : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
      rw [← w.map_pow, h, w.map_sub_eq_of_lt_right (by rw [h_w_map_mul]; exact lt_trans h_w_bound_12 hE), h_w_map_mul]
    have hN : w N = v := le_antisymm
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.le)
      ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hN2.ge)
    have h_norm_convergence : w (N * (N + A)) ≤ e ^ 2 := by
      rw [w.map_mul, hN, ← ha, ← w.map_mul]; exact hAN
    have h2' : ∀ X : F, w X = v → w (2 * N * X) < e ^ 2 := by
      intro X hX
      rw [w.map_mul, w.map_mul, hN, hX, mul_assoc, ← sq]; exact h2
    constructor
    · have h : N * (N - A) = N * (N + A) - 2 * N * A := by ring
      rw [h]
      exact le_trans (w.map_sub _ _) (max_le h_norm_convergence (h2' A ha).le)
    · have h : N * (N - C) = N * (N + A) - N * (A - C) - 2 * N * C := by ring
      have hm : w (N * (A - C)) ≤ e ^ 2 := by
        rw [w.map_mul, hN, mul_comm]; exact hAC
      rw [h]
      exact le_trans (h_trdeg_mono _ _ _) (max_le (max_le h_norm_convergence hm) (h2' C hc).le)

end symbol_moment_valuation_bounds

theorem valuation_product_bounds_under_perturbation (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hN : S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) < pair_sup D S.base_valuation a ^ 2)
    (hM2 : ∀ s k, S.base_valuation (scaled_cross_difference D S.δ0 (permuted_b a (algebraMap K F z) (2, s)) k - (scaled_cross_difference D S.δ0 a 0 + a 0 ^ 3 * (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) <
      pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a)
    (hE : ∀ d, pair_sup D (S.w d) a = max (S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3))) (S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) :
    ∀ d s, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) → S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 ∧ S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 := by
  intro d s hR
  obtain ⟨h1, h2⟩ := symbol_moment_valuation_bounds.valuation_product_and_square_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB
    hO hC hF hE d s hR
  exact symbol_moment_valuation_bounds.valuation_product_bounds_from_quadratic (S.w d) _ _ _ _
    (symbol_moment_valuation_bounds.valuation_bound_combined_estimate polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hF hE hM2
      (symbol_moment_valuation_bounds.valuation_bound_under_perturbation polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hF hE)
      (symbol_moment_valuation_bounds.valuation_difference_of_strict polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hF hE)
      d s hR)
    h1 (symbol_moment_valuation_bounds.valuation_propagation_of_sum_bound S a hN d) h2

theorem sq_eq_sq_implies_eq_wronskian_tuple_approximation_bounds {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn (by simp) (by simp) h

theorem valuation_order_preserving_wronskian_tuple_approximation_bounds {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem valuation_strict_monotone_wronskian_tuple_approximation_bounds {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hh : h ≠ 0)
    (hlt : S.base_valuation g < S.base_valuation h) (d : S.Dir) : S.w d g < S.w d h := by
  have hd : S.w d h ≠ 0 := (S.w d).ne_zero_iff.mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact lt_of_le_of_ne zero_le' (Ne.symm hd)
  have h0 : S.base_valuation h ≠ 0 := S.base_valuation.ne_zero_iff.mpr hh
  have permuted_u_nonzero : S.base_valuation g ≠ 0 := S.base_valuation.ne_zero_iff.mpr hg
  have hl : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
    by_contra H
    rcases (not_lt.mp H).lt_or_eq with H | H
    · exact absurd hlt (not_lt.mpr (valuation_order_preserving_wronskian_tuple_approximation_bounds h0 permuted_u_nonzero H).le)
    · exact absurd hlt (by rw [gamma_injective_on_components h0 permuted_u_nonzero H (by rw [S.valuation_int_zero, S.valuation_int_zero])]; exact lt_irrefl _)
  exact valuation_order_preserving_wronskian_tuple_approximation_bounds ((S.w d).ne_zero_iff.mpr hg) hd
    (by rw [S.size, S.size]; exact hl)

theorem valuation_direction_leading_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g : F} (hg : g ≠ 0)
    (hle : ∀ d, S.w d g ≤ S.base_valuation g) (d : S.Dir) : S.w d g = S.base_valuation g :=
  valuation_bound_equality_gamma_decomposition_valuation_comparison S (S.base_valuation g) (S.base_valuation.ne_zero_iff.mpr hg) (S.valuation_int_zero g) (fun d => S.w d g)
    (fun d => (S.w d).ne_zero_iff.mpr hg) hle (fun d => S.size d g) g hg rfl
    (fun _ => le_rfl) d

theorem valuation_two_mul_strict_wronskian_tuple_approximation_bounds {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {x : F} {b : Γ} (hb : 0 < b) (hx : v x ≤ b) : v (2 * x) < b := by
  rw [map_mul]
  calc v 2 * v x ≤ v 2 * b := mul_le_mul_of_nonneg_left hx zero_le'
    _ < 1 * b := mul_lt_mul_of_pos_right h2 hb
    _ = b := one_mul b

theorem valuation_quadratic_root_approximation {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N X Y : F} {e : Γ} (he : 0 < e) (hX : v X = e) (hY : v Y = e) (hXY : v (X - Y) = e)
    (hN : v (N ^ 2 + X * Y) < e ^ 2) (hNe : v N = e) : v (Y + N) = e := by
  have hle : v (Y + N) ≤ e := (Valuation.map_add _ _ _).trans (by rw [hY, hNe, max_self])
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have h_card_bijection : v (N - Y) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hY, hNe, max_self])
  have H_product_rule : v ((Y + N) * (N - Y)) < e ^ 2 := by
    rw [map_mul, sq]
    exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hlt h_card_bijection zero_le' he
  have fiber_product_construction : Y * (Y + X) = (N ^ 2 + X * Y) - (Y + N) * (N - Y) := by ring
  have aeval_homogeneous_scaling_span_integrality_transcendence : v (Y * (Y + X)) < e ^ 2 := by
    rw [fiber_product_construction]; exact Valuation.map_sub_lt _ hN H_product_rule
  have hYX : v (Y + X) < e := by
    by_contra H
    rw [map_mul, hY, sq] at aeval_homogeneous_scaling_span_integrality_transcendence
    exact absurd aeval_homogeneous_scaling_span_integrality_transcendence (not_lt.mpr (mul_le_mul_of_nonneg_left (not_lt.mp H) zero_le'))
  have h_lift_comp : X - Y = (Y + X) - 2 * Y := by ring
  have : v (X - Y) < e := by
    rw [h_lift_comp]; exact Valuation.map_sub_lt _ hYX (valuation_two_mul_strict_wronskian_tuple_approximation_bounds v h2 he hY.le)
  rw [hXY] at this
  exact lt_irrefl _ this

theorem valuation_quadratic_system_properties {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1)
    {N A C : F} {e : Γ} (hA : v A = e) (hC : v C = e) (hAC : v (A - C) = e)
    (hN : v (N ^ 2 + A * C) < e ^ 2) :
    v N = e ∧ v (N * (N - A)) = e ^ 2 ∧ v (N * (N - C)) = e ^ 2 ∧
      v (N * (N - A) + N * (N - C)) = e ^ 2 ∧ v (N ^ 2 * (N ^ 2 - A * C)) < e ^ 4 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have e2_intertwining : 0 < e ^ 2 := pow_pos he0 2
  have h_v_ac : v (A * C) = e ^ 2 := by rw [map_mul, hA, hC, sq]
  have hN2 : v (N ^ 2) = e ^ 2 := by
    have fiber_product_construction : N ^ 2 = (N ^ 2 + A * C) - A * C := by ring
    rw [fiber_product_construction, Valuation.map_sub_eq_of_lt_right _ (by rw [h_v_ac]; exact hN), h_v_ac]
  have hNe : v N = e := sq_eq_sq_implies_eq_wronskian_tuple_approximation_bounds (by rw [← map_pow, hN2])
  have h_c0_le_n : v (C + N) = e := valuation_quadratic_root_approximation v h2 he0 hA hC hAC hN hNe
  have hAN : v (A + N) = e := by
    refine valuation_quadratic_root_approximation v h2 he0 hC hA ?_ (by rw [mul_comm]; exact hN) hNe
    rw [Valuation.map_sub_swap]; exact hAC
  have hs1 : v (N * (N - A)) = e ^ 2 := by
    have fiber_product_construction : N * (N - A) = (N ^ 2 + A * C) - A * (C + N) := by ring
    have boolean_component_weight : v (A * (C + N)) = e ^ 2 := by rw [map_mul, hA, h_c0_le_n, sq]
    rw [fiber_product_construction, Valuation.map_sub_eq_of_lt_right _ (by rw [boolean_component_weight]; exact hN), boolean_component_weight]
  have pfaffian_as_determinant_of_submatrix : v (N * (N - C)) = e ^ 2 := by
    have fiber_product_construction : N * (N - C) = (N ^ 2 + A * C) - C * (A + N) := by ring
    have boolean_component_weight : v (C * (A + N)) = e ^ 2 := by rw [map_mul, hC, hAN, sq]
    rw [fiber_product_construction, Valuation.map_sub_eq_of_lt_right _ (by rw [boolean_component_weight]; exact hN), boolean_component_weight]
  have ht : v (N * (N - A) + N * (N - C)) = e ^ 2 := by
    have fiber_product_construction : N * (N - A) + N * (N - C) = N * ((A - C) + 2 * (N - A)) := by ring
    have h_norm_convergence : v (N - A) ≤ e := (Valuation.map_sub _ _ _).trans (by rw [hA, hNe, max_self])
    rw [fiber_product_construction, map_mul, Valuation.map_add_eq_of_lt_left _
      (by rw [hAC]; exact valuation_two_mul_strict_wronskian_tuple_approximation_bounds v h2 he0 h_norm_convergence), hNe, hAC, sq]
  have aeval_homogeneous_scaling_span_integrality_transcendence : v (N ^ 2 - A * C) < e ^ 2 := by
    have fiber_product_construction : N ^ 2 - A * C = (N ^ 2 + A * C) - 2 * (A * C) := by ring
    rw [fiber_product_construction]
    exact Valuation.map_sub_lt _ hN (valuation_two_mul_strict_wronskian_tuple_approximation_bounds v h2 e2_intertwining h_v_ac.le)
  refine ⟨hNe, hs1, pfaffian_as_determinant_of_submatrix, ht, ?_⟩
  rw [map_mul, hN2, show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]]
  exact mul_lt_mul_of_pos_left aeval_homogeneous_scaling_span_integrality_transcendence e2_intertwining

theorem valuation_direction_preserves_leading {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (h2 : S.base_valuation 2 < 1) {N A C : F} {e : Γ}
    (hA : S.base_valuation A = e) (hC : S.base_valuation C = e) (hAC : S.base_valuation (A - C) = e)
    (hN : S.base_valuation (N ^ 2 + A * C) < e ^ 2)
    (hS : ∀ d, S.w d (N * (N - A)) ≤ e ^ 2 ∧ S.w d (N * (N - C)) ≤ e ^ 2) (d : S.Dir) :
    S.w d A = e ∧ S.w d C = e ∧ S.w d (A - C) = e := by
  obtain ⟨hNe, h1, h2', ht, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := valuation_quadratic_system_properties S.base_valuation h2 hA hC hAC hN
  have he : e ≠ 0 := by
    rintro rfl
    simp at hN
  have he0 : 0 < e := lt_of_le_of_ne zero_le' (Ne.symm he)
  have valuation_bound_submodule_2 : N ≠ 0 := S.base_valuation.ne_zero_iff.mp (by rw [hNe]; exact he)
  have kernel_nonzero_3 : ∀ {g : F}, S.base_valuation g = e ^ 2 → g ≠ 0 := fun hg =>
    S.base_valuation.ne_zero_iff.mp (by rw [hg]; exact pow_ne_zero 2 he)
  have hs1 : ∀ d, S.w d (N * (N - A)) = e ^ 2 := fun d => by
    rw [← h1]; exact valuation_direction_leading_eq S (kernel_nonzero_3 h1) (fun d => by rw [h1]; exact (hS d).1) d
  have pfaffian_as_determinant_of_submatrix : ∀ d, S.w d (N * (N - C)) = e ^ 2 := fun d => by
    rw [← h2']; exact valuation_direction_leading_eq S (kernel_nonzero_3 h2') (fun d => by rw [h2']; exact (hS d).2) d
  have hst : ∀ d, S.w d (N * (N - A) + N * (N - C)) = e ^ 2 := fun d => by
    rw [← ht]
    refine valuation_direction_leading_eq S (kernel_nonzero_3 ht) (fun d => ?_) d
    rw [ht]
    exact (Valuation.map_add _ _ _).trans (by rw [hs1, pfaffian_as_determinant_of_submatrix, max_self])
  have hpr : ∀ d, S.w d (N * (N - A) * (N * (N - C))) = e ^ 4 := fun d => by
    rw [map_mul, hs1, pfaffian_as_determinant_of_submatrix, ← pow_add]
  have h_det_nonzero : ∀ d, S.w d N = e := fun d => by
    have hlt : S.w d (N ^ 2 * (N ^ 2 - A * C)) < S.w d (N * (N - A) * (N * (N - C))) :=
      valuation_strict_monotone_wronskian_tuple_approximation_bounds S (kernel_nonzero_3 h1 |> fun h => mul_ne_zero h (kernel_nonzero_3 h2'))
        (by rw [map_mul S.base_valuation (N * (N - A)), h1, h2', ← pow_add]; exact aeval_homogeneous_scaling_span_integrality_transcendence) d
    have fiber_product_construction : (N * (N - A) + N * (N - C)) * N ^ 2 =
        N * (N - A) * (N * (N - C)) + N ^ 2 * (N ^ 2 - A * C) := by ring
    have boolean_component_weight := congrArg (S.w d) fiber_product_construction
    rw [Valuation.map_add_eq_of_lt_left _ hlt, hpr, map_mul, hst,
      show e ^ 4 = e ^ 2 * e ^ 2 by rw [← pow_add]] at boolean_component_weight
    exact sq_eq_sq_implies_eq_wronskian_tuple_approximation_bounds (by rw [← map_pow]; exact mul_left_cancel₀ (pow_ne_zero 2 he) boolean_component_weight)
  have hq : ∀ d {s : F}, S.w d s ≤ e ^ 2 → S.w d (s * N⁻¹) ≤ e := fun d s hs => by
    rw [map_mul, map_inv₀, h_det_nonzero]
    calc S.w d s * e⁻¹ ≤ e ^ 2 * e⁻¹ := mul_le_mul_of_nonneg_right hs zero_le'
      _ = e := by rw [sq, mul_assoc, mul_inv_cancel₀ he, mul_one]
  have h_single_le_sum : ∀ d, S.w d A ≤ S.base_valuation A := fun d => by
    have fiber_product_construction : A = N - N * (N - A) * N⁻¹ := by field_simp; ring
    rw [hA, fiber_product_construction]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_det_nonzero d).le (hq d (hs1 d).le))
  have h_extend_scalars : ∀ d, S.w d C ≤ S.base_valuation C := fun d => by
    have fiber_product_construction : C = N - N * (N - C) * N⁻¹ := by field_simp; ring
    rw [hC, fiber_product_construction]
    exact (Valuation.map_sub _ _ _).trans (max_le (h_det_nonzero d).le (hq d (pfaffian_as_determinant_of_submatrix d).le))
  have h_obtain_mid : ∀ d, S.w d (A - C) ≤ S.base_valuation (A - C) := fun d => by
    have fiber_product_construction : A - C = (N * (N - C) - N * (N - A)) * N⁻¹ := by field_simp; ring
    rw [hAC, fiber_product_construction]
    exact hq d ((Valuation.map_sub _ _ _).trans (by rw [hs1, pfaffian_as_determinant_of_submatrix, max_self]))
  have n0 : ∀ {g : F}, S.base_valuation g = e → g ≠ 0 := fun hg =>
    S.base_valuation.ne_zero_iff.mp (by rw [hg]; exact he)
  exact ⟨(valuation_direction_leading_eq S (n0 hA) h_single_le_sum d).trans hA,
    (valuation_direction_leading_eq S (n0 hC) h_extend_scalars d).trans hC,
    (valuation_direction_leading_eq S (n0 hAC) h_obtain_mid d).trans hAC⟩

theorem valuation_cross_ratio_equality (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hN : S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) ^ 2 + (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) < pair_sup D S.base_valuation a ^ 2)
    (hF : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) = pair_sup D S.base_valuation a ∧ S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) - (pairwise_wronskian D a 2 3 / (a 2 * a 3))) = pair_sup D S.base_valuation a)
    (hS : ∀ d, S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 ∧ S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2) :
    ∀ d (f : Fin 3), S.w d (![pairwise_wronskian D a 2 3 / (a 2 * a 3), pairwise_wronskian D a 1 3 / (a 1 * a 3), pairwise_wronskian D a 1 2 / (a 1 * a 2)] f) = pair_sup D S.base_valuation a := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have hm := valuation_direction_preserves_leading S h2 hF.1 hF.2.1 hF.2.2 hN hS
  have h12 : pairwise_wronskian D a 1 2 / (a 1 * a 2) =
      pairwise_wronskian D a 1 3 / (a 1 * a 3) - pairwise_wronskian D a 2 3 / (a 2 * a 3) := by
    have := hs.ne 1
    have := hs.ne 2
    have := hs.ne 3
    simp only [pairwise_wronskian]
    field_simp
    ring
  intro d f
  fin_cases f
  · exact (hm d).2.1
  · exact (hm d).1
  · show S.w d (pairwise_wronskian D a 1 2 / (a 1 * a 2)) = _
    rw [h12]
    exact (hm d).2.2

end wronskian_tuple_approximation_bounds

theorem valuation_direction_bound (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) (hC : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    ∀ d, (∀ q, ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) ∧ X ^ 2 ≤ pair_sup D (S.w d) a ^ 4 := by
  have hN := wronskian_tuple_approximation_bounds.wronskian_expression_strict_bound polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC
  have hM := wronskian_tuple_approximation_bounds.valuation_separation_bound_wronskian_tuple_approximation_bounds polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC
  have hM2 := wronskian_tuple_approximation_bounds.approximation_bound_for_scaled_tuple polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hM
  have hF := wronskian_tuple_approximation_bounds.derivation_ratio_valuation_equality polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hN hM hM2
  have hE := wronskian_tuple_approximation_bounds.derivation_valuation_max_formula polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hF
  have hS : ∀ d, S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 1 3 / (a 1 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 ∧
      S.w d ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) * ((scaled_cross_difference D S.δ0 a 0 / a 0 ^ 3) - (pairwise_wronskian D a 2 3 / (a 2 * a 3)))) ≤ pair_sup D S.base_valuation a ^ 2 := by
    intro d
    by_cases h : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := h
      by_cases hi : i = 2
      · subst hi
        exact wronskian_tuple_approximation_bounds.valuation_product_bounds_under_perturbation polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hN hM2 hF hE d s hq
      · exact wronskian_tuple_approximation_bounds.valuation_bound_on_moment_products polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hN hM hF hE d (i, s) hi hq
    · exact wronskian_tuple_approximation_bounds.derivation_valuation_squared_bound polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC d (fun q hq => h ⟨q, hq⟩)
  have hL := wronskian_tuple_approximation_bounds.valuation_cross_ratio_equality polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC hN hF hS
  have hR := non_degeneracy_main h_module_ext D S a z X hz hs ht hB hO hC hL
  exact fun d => ⟨hR d, derivation_w_upper_bound S a _ X ht hB hO hC hR d⟩

theorem valuation_approximation_by_base_field {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (g : F) (hg : g ≠ 0)
    (hd : ∀ d, S.w d g ≤ S.base_valuation g) :
    ∃ κ : K, S.base_valuation (algebraMap K F κ) = S.base_valuation g ∧ S.base_valuation (g - algebraMap K F κ) < S.base_valuation g := by
  obtain ⟨c, hc⟩ := S.scale g
  have hg0 : S.base_valuation g ≠ 0 := by simpa using hg
  have hC : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact hg0 hc
  have valuation_compat_2 : S.base_valuation (algebraMap K F c) ≠ 0 := by simpa using hC
  have h_wd_eq : ∀ d, S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := fun d =>
    gamma_injective_on_components (by simpa using hC) valuation_compat_2 (S.size d _) (by rw [S.const d c, S.valuation_int_zero])
  have hpos : 0 < S.base_valuation (algebraMap K F c) := zero_lt_iff.mpr valuation_compat_2
  obtain ⟨c', hc'⟩ := S.regular (g / algebraMap K F c) fun d => by
    rw [map_div₀, h_wd_eq, ← hc, div_le_one₀ (by rw [hc]; exact hpos)]
    exact hd d
  have h1 : S.base_valuation (g / algebraMap K F c) = 1 := by
    rw [map_div₀, ← hc, div_self hg0]
  have h2 : S.base_valuation (algebraMap K F c') = 1 := by
    have e : algebraMap K F c' =
        g / algebraMap K F c - (g / algebraMap K F c - algebraMap K F c') := by ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [h1]; exact hc'), h1]
  refine ⟨c * c', ?_, ?_⟩
  · rw [map_mul, map_mul, h2, mul_one, hc]
  · have e : g - algebraMap K F (c * c') =
        (g / algebraMap K F c - algebraMap K F c') * algebraMap K F c := by
      rw [map_mul]; field_simp
    rw [e, map_mul, hc]
    exact mul_lt_of_lt_one_left hpos hc'

theorem valuation_fourth_power_ratio_approximation {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hN : norm_sup S.base_valuation a ≠ 0)
    (hP : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (hR : S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (hQ : S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (hd : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1) :
    ∃ c : K, S.base_valuation (algebraMap K F c) = 1 ∧ S.base_valuation (algebraMap K F c - 1) = 1 ∧
      S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        norm_sup S.base_valuation a ^ 4 := by
  have ideal_power_membership_2 : norm_sup S.base_valuation a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have r_nonneg : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hR; exact ideal_power_membership_2 hR.symm
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h; rw [h, map_zero] at hP; exact ideal_power_membership_2 hP.symm
  set g := (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) with g_def_2
  have hg1 : S.base_valuation g = 1 := by rw [g_def_2, map_div₀, hP, hR, div_self ideal_power_membership_2]
  obtain ⟨κ, hκ, cast_mul_eq⟩ := valuation_approximation_by_base_field S g (div_ne_zero hP0 r_nonneg)
    (fun d => by rw [hg1]; exact hd d)
  rw [hg1] at hκ cast_mul_eq
  have inv_g_succ_le_one : S.base_valuation (g - 1) = 1 := by
    have e : g - 1 = -(a 1 ^ 4 - a 2 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) := by
      rw [g_def_2]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, hQ, hR, div_self ideal_power_membership_2]
  refine ⟨κ, hκ, ?_, hR, ?_⟩
  · have e : algebraMap K F κ - 1 = -(g - algebraMap K F κ) + (g - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [Valuation.map_neg, inv_g_succ_le_one]; exact cast_mul_eq),
      inv_g_succ_le_one]
  · have e : (a 0 ^ 4 - a 1 ^ 4) - algebraMap K F κ * (a 0 ^ 4 - a 2 ^ 4) =
        (g - algebraMap K F κ) * (a 0 ^ 4 - a 2 ^ 4) := by
      rw [g_def_2]; field_simp
    rw [e, map_mul, hR]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr ideal_power_membership_2) cast_mul_eq

theorem valuation_cross_ratio_base_field_approx {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hs : sub_equiv_inductive D a)
    (h : ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a → S.base_valuation (a j) = norm_sup S.base_valuation a →
      S.base_valuation (pairwise_wronskian D a i j / (a i * a j)) = pair_sup D S.base_valuation a ∧
      ∀ d, S.w d (pairwise_wronskian D a i j / (a i * a j)) ≤ pair_sup D S.base_valuation a) :
    ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a → S.base_valuation (a j) = norm_sup S.base_valuation a → ∃ κ : K,
      S.base_valuation (algebraMap K F κ) = pair_sup D S.base_valuation a ∧
      S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - algebraMap K F κ) < pair_sup D S.base_valuation a := by
  intro i j hij hi hj
  obtain ⟨h0, hd⟩ := h i j hij hi hj
  have kernel_nonzero_3 : pairwise_wronskian D a i j / (a i * a j) ≠ 0 :=
    div_ne_zero (hs.coprime_quadruple_derivative_nonzero i j hij) (mul_ne_zero (hs.ne i) (hs.ne j))
  obtain ⟨κ, hκ, cast_mul_eq⟩ := valuation_approximation_by_base_field S _ kernel_nonzero_3 (fun d => by rw [h0]; exact hd d)
  exact ⟨κ, hκ.trans h0, h0 ▸ cast_mul_eq⟩

namespace eighth_power_sum_valuation_conclusion

theorem valuation_max_of_pair {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ term_qmmesj w c < 1) : max (w (c 0)) (w (c 1)) = norm_sup w c := by
  have hle : max (w (c 0)) (w (c 1)) ≤ norm_sup w c :=
    max_le (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1))
  by_cases h0 : norm_sup w c = 0
  · exfalso
    apply h
    simp only [term_qmmesj, h0, div_zero]
    exact zero_lt_one
  · refine le_antisymm hle ?_
    have h1 := not_lt.mp h
    unfold term_qmmesj at h1
    exact (one_le_div₀ (zero_lt_iff.mpr h0)).mp h1

theorem valuation_max_decomposition {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    norm_sup w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp only [norm_sup]
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from by decide]
  simp [Finset.sup_insert, max_assoc]

theorem valuation_root_of_unity_is_unit {F : Type} [Field F] (w : Valuation F Γ) (ζ : F)
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have z_sub_x_ne_zero : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, h, Valuation.map_neg, map_one, one_pow]
  exact (pow_left_inj₀ zero_le zero_le (by norm_num)).mp z_sub_x_ne_zero

theorem eight_power_sum_valuation_conclusion (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) :
    (∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a) ∧
    X = pair_sup D S.base_valuation a ^ 2 ∧ def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a ∧
    ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2 := by
  set ζ := algebraMap K F z with hζ
  have hu : S.base_valuation ζ = 1 :=
    valuation_root_of_unity_is_unit S.base_valuation ζ (by rw [hζ, ← map_pow, hz, map_neg, map_one])
  have hA' : ¬ ∃ q, term_qmmesj S.base_valuation (permuted_b a ζ q) < 1 := fun ⟨q, hq⟩ => hA q hq
  have hq : ∀ q, max (S.base_valuation (permuted_b a ζ q 0)) (S.base_valuation (permuted_b a ζ q 1)) = norm_sup S.base_valuation (permuted_b a ζ q) :=
    fun q => valuation_max_of_pair S.base_valuation _ (hA q)
  have key : ∀ q, norm_sup S.base_valuation a ≤ max (S.base_valuation (permuted_b a ζ q 0)) (S.base_valuation (permuted_b a ζ q 1)) := by
    intro q
    rw [hq q, valuation_max_decomposition S.base_valuation a, valuation_max_decomposition S.base_valuation (permuted_b a ζ q)]
    rcases q with ⟨i, s⟩
    simp only [max_le_iff]
    fin_cases i <;> cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hu, le_max_iff]
  have hle : ∀ i j, max (S.base_valuation (a i)) (S.base_valuation (a j)) ≤ norm_sup S.base_valuation a := fun i j =>
    max_le (Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ i))
      (Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ j))
  have product_le_c_m_sq_both_le_m : norm_sup S.base_valuation a ≤ max (S.base_valuation (a 0)) (S.base_valuation (a 1)) := by
    simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, hu] using key (0, false)
  have product_le_c_m_sq_one_le_cm : norm_sup S.base_valuation a ≤ max (S.base_valuation (a 2)) (S.base_valuation (a 3)) := by
    simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, hu] using key (0, true)
  have product_le_c_m_sq_one_le_cm_sym : norm_sup S.base_valuation a ≤ max (S.base_valuation (a 0)) (S.base_valuation (a 2)) := by
    simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, hu] using key (1, false)
  have scaled_product_le_c_m_sq_c_le_one : norm_sup S.base_valuation a ≤ max (S.base_valuation (a 1)) (S.base_valuation (a 3)) := by
    simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, hu] using key (1, true)
  have product_le_c_m_sq_both_le_cm_c_le_one : norm_sup S.base_valuation a ≤ max (S.base_valuation (a 0)) (S.base_valuation (a 3)) := by
    simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, hu] using key (2, false)
  have bounded_isotropic_set_cardinality : norm_sup S.base_valuation a ≤ max (S.base_valuation (a 2)) (S.base_valuation (a 1)) := by
    simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, hu] using key (2, true)
  have hX : X = pair_sup D S.base_valuation a ^ 2 :=
    (pow_left_inj₀ zero_le zero_le two_ne_zero).mp (by rw [hB, ← pow_mul])
  have hxi : case_split_max_value D S.base_valuation S.δ0 a ζ = max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) ^ 4 := by
    unfold case_split_max_value
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hmax : max (pair_sup D S.base_valuation a) (def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a) = pair_sup D S.base_valuation a :=
    (pow_left_inj₀ zero_le zero_le (by norm_num : (4 : ℕ) ≠ 0)).mp (by rw [← hxi, ho.2.1, hB])
  have lift_zeros_mod_nilpotent : case_split_companion_value D S.base_valuation S.δ0 a ζ = sup_of_transformed_values D S.base_valuation S.δ0 a := by
    unfold case_split_companion_value
    rw [dite_eq_right ho.1, dite_eq_right hA']
  have hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a := by
    rw [← hmax]
    exact le_max_right _ _
  have hij : ∀ i j, i ≠ j → norm_sup S.base_valuation a ≤ max (S.base_valuation (a i)) (S.base_valuation (a j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact product_le_c_m_sq_both_le_m | exact product_le_c_m_sq_one_le_cm | exact product_le_c_m_sq_one_le_cm_sym | exact scaled_product_le_c_m_sq_c_le_one | exact product_le_c_m_sq_both_le_cm_c_le_one | exact bounded_isotropic_set_cardinality
      | exact product_le_c_m_sq_both_le_m.trans_eq (max_comm _ _) | exact product_le_c_m_sq_one_le_cm.trans_eq (max_comm _ _)
      | exact product_le_c_m_sq_one_le_cm_sym.trans_eq (max_comm _ _) | exact scaled_product_le_c_m_sq_c_le_one.trans_eq (max_comm _ _)
      | exact product_le_c_m_sq_both_le_cm_c_le_one.trans_eq (max_comm _ _) | exact bounded_isotropic_set_cardinality.trans_eq (max_comm _ _)
  refine ⟨fun i j h => le_antisymm (hle i j) (hij i j h), hX, hjm, fun k => ?_⟩
  calc Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ sup_of_transformed_values D S.base_valuation S.δ0 a :=
          Finset.le_sup (f := fun k => Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a)) (Finset.mem_univ k)
      _ = case_split_companion_value D S.base_valuation S.δ0 a ζ := lift_zeros_mod_nilpotent.symm
      _ ≤ S.base_valuation 2 * X := ho.2.2
      _ = S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2 := by rw [hX]

theorem eighth_power_sum_algebraic_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (n m h P R q g : F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hP : P = b 0 ^ 4 - b 1 ^ 4) (hR : R = b 0 ^ 4 - b 2 ^ 4) (hq : q = pairwise_wronskian D b 1 3)
    (hg : g = h + P * R) (hm : b 0 ^ 7 * m = h * q - b 2 ^ 7 * n) :
    b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2 =
      2 * (-(b 2 ^ 10 * b 0 ^ 4 * n ^ 2) + b 2 ^ 6 * n * R * P * (b 2 * q) +
        h * q * b 2 ^ 7 * n + P * R * g * q ^ 2 + q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) -
      q ^ 2 * g ^ 2 + b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * pairwise_wronskian D b 2 3)) +
      b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) := by
  have e1 : b 0 ^ 14 * m ^ 2 = (h * q - b 2 ^ 7 * n) ^ 2 := by rw [← hm]; ring
  rw [show b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) =
    b 0 ^ 14 * m ^ 2 + b 0 ^ 14 * (b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) by ring, e1]
  subst hP hR hq hg
  simp only [pairwise_wronskian]
  linear_combination
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * D (b 3)) * heq -
    (b 0 ^ 8 * b 1 * (b 1 * D (b 3) - b 3 * D (b 1)) * b 3) * hD

theorem valuation_bound_n_times_P_minus_R_times_q {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (n m h : F) (N E : Γ)
    (hb : ∀ i, w (b i) = N) (hq : w (pairwise_wronskian D b 1 3) ≤ E * N ^ 2) (hn : w n ≤ E * N ^ 3)
    (h2 : w 2 < 1) (hE : E ≠ 0) (hN : N ≠ 0)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2))
    (hm : b 0 ^ 7 * m = h * pairwise_wronskian D b 1 3 - b 2 ^ 7 * n)
    (hR : w (h + (b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4) ^ 2 / 2) ≤ w 2 * N ^ 8)
    (h_poly_coeff_nonneg : w (n ^ 2 + b 2 * pairwise_wronskian D b 1 3 * (b 1 * pairwise_wronskian D b 2 3)) ≤ w 2 * (E ^ 2 * N ^ 6))
    (hA2 : w (m ^ 2 + b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) ≤ w 2 * (E ^ 2 * N ^ 6)) :
    w (n * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * pairwise_wronskian D b 1 3)) < E * N ^ 7 := by
  obtain ⟨P, hP⟩ : ∃ P, P = b 0 ^ 4 - b 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨R, hR'⟩ : ∃ R, R = b 0 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = b 0 ^ 4 + b 3 ^ 4 - b 1 ^ 4 - b 2 ^ 4 := ⟨_, rfl⟩
  obtain ⟨q, hq'⟩ : ∃ q, q = pairwise_wronskian D b 1 3 := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = h + P * R := ⟨_, rfl⟩
  have fiber_product_construction := eighth_power_sum_algebraic_identity D b n m h P R q g heq hD hP hR' hq' hg (by rw [hm, hq'])
  rw [← hP, ← hR', ← hq']
  rw [← he] at hR
  rw [← hq'] at hq h_poly_coeff_nonneg
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  have h4 : ∀ i, w (b i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hb]
  have hPb : w P ≤ N ^ 4 := by rw [hP]; exact Valuation.map_sub_le _ (h4 0).le (h4 1).le
  have hRb : w R ≤ N ^ 4 := by rw [hR']; exact Valuation.map_sub_le _ (h4 0).le (h4 2).le
  have hPR : w (P * R) ≤ N ^ 8 := by
    rw [map_mul]
    calc w P * w R ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb hRb
      _ = N ^ 8 := by rw [← pow_add]
  have hI1 : e ^ 2 = 2 * (P * R + e * b 3 ^ 4) := by
    rw [he, hP, hR']; linear_combination (-1 : F) * heq
  have hee : w e ^ 2 = w 2 * w (P * R + e * b 3 ^ 4) := by rw [← map_pow, hI1, map_mul]
  have h_component_weight_2 : w e ≤ N ^ 4 := by
    by_contra hlt
    rw [not_le] at hlt
    have hpos : 0 < w e := lt_of_le_of_lt zero_le' hlt
    have h1 : w (P * R + e * b 3 ^ 4) ≤ w e * N ^ 4 := by
      apply Valuation.map_add_le
      · calc w (P * R) ≤ N ^ 8 := hPR
          _ = N ^ 4 * N ^ 4 := by rw [← pow_add]
          _ ≤ w e * N ^ 4 := mul_le_mul' hlt.le le_rfl
      · rw [map_mul, h4]
    have h3 : w e * w e ≤ (w 2 * N ^ 4) * w e := by
      calc w e * w e = w e ^ 2 := by rw [sq]
        _ = w 2 * w (P * R + e * b 3 ^ 4) := hee
        _ ≤ w 2 * (w e * N ^ 4) := mul_le_mul' le_rfl h1
        _ = (w 2 * N ^ 4) * w e := by rw [mul_comm (w e), mul_assoc]
    have h5 : w e ≤ w 2 * N ^ 4 := le_of_mul_le_mul_right h3 hpos
    have reduction_coordinate_height_dichotomy : w 2 * N ^ 4 < N ^ 4 :=
      mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hN)) h2
    exact absurd (lt_of_le_of_lt h5 reduction_coordinate_height_dichotomy) (not_lt.mpr hlt.le)
  have e2_intertwining : w e ^ 2 ≤ w 2 * N ^ 8 := by
    rw [hee]
    refine mul_le_mul' le_rfl (Valuation.map_add_le _ hPR ?_)
    rw [map_mul, h4]
    calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_component_weight_2 le_rfl
      _ = N ^ 8 := by rw [← pow_add]
  have h_eq_expr : g = (h + e ^ 2 / 2) - e * b 3 ^ 4 := by
    rw [hg, hI1]; ring
  have iterate_lower_bound : w g ≤ N ^ 8 := by
    rw [h_eq_expr]
    refine Valuation.map_sub_le _ (le_trans hR ?_) ?_
    · calc w 2 * N ^ 8 ≤ 1 * N ^ 8 := mul_le_mul' h_two_pow_bound le_rfl
        _ = N ^ 8 := one_mul _
    · rw [map_mul, h4]
      calc w e * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' h_component_weight_2 le_rfl
        _ = N ^ 8 := by rw [← pow_add]
  have hg2 : w g ^ 2 ≤ w 2 * N ^ 16 := by
    have hle : w g ≤ max (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) := by
      rw [h_eq_expr]; exact Valuation.map_sub _ _ _
    rcases le_total (w (h + e ^ 2 / 2)) (w (e * b 3 ^ 4)) with hab | hab
    · rw [max_eq_right hab, map_mul, h4] at hle
      calc w g ^ 2 ≤ (w e * N ^ 4) ^ 2 := pow_le_pow_left' hle 2
        _ = w e ^ 2 * N ^ 8 := by rw [mul_pow, ← pow_mul]
        _ ≤ (w 2 * N ^ 8) * N ^ 8 := mul_le_mul' e2_intertwining le_rfl
        _ = w 2 * N ^ 16 := by rw [mul_assoc, ← pow_add]
    · rw [max_eq_left hab] at hle
      calc w g ^ 2 ≤ (w 2 * N ^ 8) ^ 2 := pow_le_pow_left' (le_trans hle hR) 2
        _ = w 2 * (w 2 * N ^ 16) := by
          rw [mul_pow, sq, mul_assoc, ← pow_mul]
        _ ≤ 1 * (w 2 * N ^ 16) := mul_le_mul' h_two_pow_bound le_rfl
        _ = w 2 * N ^ 16 := one_mul _
  have h_le_pow_eight : w h ≤ N ^ 8 := by
    have : h = g - P * R := by rw [hg]; ring
    rw [this]; exact Valuation.map_sub_le _ iterate_lower_bound hPR
  have hB : ∀ y : F, w y ≤ E ^ 2 * N ^ 20 → w (2 * y) ≤ w 2 * (E ^ 2 * N ^ 20) :=
    fun y hy => by rw [map_mul]; exact mul_le_mul' le_rfl hy
  have t1 : w (b 2 ^ 10 * b 0 ^ 4 * n ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 10 * N ^ 4 * w n ^ 2 ≤ N ^ 10 * N ^ 4 * (E * N ^ 3) ^ 2 :=
          mul_le_mul' le_rfl (pow_le_pow_left' hn 2)
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul, mul_pow]; ac_rfl
  have t2 : w (b 2 ^ 6 * n * R * P * (b 2 * q)) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc N ^ 6 * w n * w R * w P * (N * w q) ≤
          N ^ 6 * (E * N ^ 3) * N ^ 4 * N ^ 4 * (N * (E * N ^ 2)) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (h * q * b 2 ^ 7 * n) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow, hb]
    calc w h * w q * N ^ 7 * w n ≤ N ^ 8 * (E * N ^ 2) * N ^ 7 * (E * N ^ 3) := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have norm_of_four_lt_t : w (P * R * g * q ^ 2) ≤ E ^ 2 * N ^ 20 := by
    simp only [map_mul, map_pow]
    calc w P * w R * w g * w q ^ 2 ≤ N ^ 4 * N ^ 4 * N ^ 8 * (E * N ^ 2) ^ 2 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have entropy_lower_bound : w (P * b 2 ^ 4 - b 0 ^ 8) ≤ N ^ 8 := by
    refine Valuation.map_sub_le _ ?_ ?_
    · rw [map_mul, h4]
      calc w P * N ^ 4 ≤ N ^ 4 * N ^ 4 := mul_le_mul' hPb le_rfl
        _ = N ^ 8 := by rw [← pow_add]
    · rw [map_pow, hb]
  have height_decrease_and_nor_bound_conclusion : w (q ^ 2 * P * b 0 ^ 4 * (P * b 2 ^ 4 - b 0 ^ 8)) ≤ E ^ 2 * N ^ 20 := by
    rw [map_mul, map_mul, map_mul, map_pow, h4]
    calc w q ^ 2 * w P * N ^ 4 * w (P * b 2 ^ 4 - b 0 ^ 8) ≤
          (E * N ^ 2) ^ 2 * N ^ 4 * N ^ 4 * N ^ 8 := by
          gcongr
      _ = E ^ 2 * N ^ 20 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have norm_via_algebra_map := hB _ (Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact t1) t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t) height_decrease_and_nor_bound_conclusion)
  have tsum_power_series : w (q ^ 2 * g ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    simp only [map_mul, map_pow]
    calc w q ^ 2 * w g ^ 2 ≤ (E * N ^ 2) ^ 2 * (w 2 * N ^ 16) :=
          mul_le_mul' (pow_le_pow_left' hq 2) hg2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_weight_bound_7 : w (b 0 ^ 8 * b 2 ^ 6 * (n ^ 2 + b 2 * q * (b 1 * pairwise_wronskian D b 2 3))) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_mul, map_pow, map_pow, hb, hb]
    calc N ^ 8 * N ^ 6 * w (n ^ 2 + b 2 * q * (b 1 * pairwise_wronskian D b 2 3)) ≤
          N ^ 8 * N ^ 6 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl h_poly_coeff_nonneg
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have h_val_bound_30 : w (b 0 ^ 14 * (m ^ 2 + b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1)) ≤
      w 2 * (E ^ 2 * N ^ 20) := by
    rw [map_mul, map_pow, hb]
    calc N ^ 14 * w (m ^ 2 + b 3 * b 0 * pairwise_wronskian D b 3 1 * pairwise_wronskian D b 0 1) ≤
          N ^ 14 * (w 2 * (E ^ 2 * N ^ 6)) := mul_le_mul' le_rfl hA2
      _ = w 2 * (E ^ 2 * N ^ 20) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have cubic_diophantine_bound_for_helper_fn : w (b 2 ^ 6 * (n * R + P * (b 2 * q)) ^ 2) ≤ w 2 * (E ^ 2 * N ^ 20) := by
    rw [fiber_product_construction]
    exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _ norm_via_algebra_map tsum_power_series) h_weight_bound_7) h_val_bound_30
  have hT : w (n * R + P * (b 2 * q)) ^ 2 ≤ w 2 * (E ^ 2 * N ^ 14) := by
    rw [map_mul, map_pow, map_pow, hb] at cubic_diophantine_bound_for_helper_fn
    have reduction_coordinate_height_dichotomy : N ^ 6 * w (n * R + P * (b 2 * q)) ^ 2 ≤ N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
      calc _ ≤ w 2 * (E ^ 2 * N ^ 20) := cubic_diophantine_bound_for_helper_fn
        _ = N ^ 6 * (w 2 * (E ^ 2 * N ^ 14)) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    exact le_of_mul_le_mul_left reduction_coordinate_height_dichotomy (zero_lt_iff.mpr (pow_ne_zero _ hN))
  have h_log_height_nonneg_3 : E * N ^ 7 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hT' : w (n * R + P * (b 2 * q)) < E * N ^ 7 := by
    refine lt_of_pow_lt_pow_left₀ 2 zero_le' (lt_of_le_of_lt hT ?_)
    have kernel_nonzero_3 : E ^ 2 * N ^ 14 ≠ 0 := by
      rw [show E ^ 2 * N ^ 14 = (E * N ^ 7) ^ 2 by rw [mul_pow, ← pow_mul]]
      exact pow_ne_zero _ h_log_height_nonneg_3
    calc w 2 * (E ^ 2 * N ^ 14) < E ^ 2 * N ^ 14 :=
          mul_lt_of_lt_one_left (zero_lt_iff.mpr kernel_nonzero_3) h2
      _ = (E * N ^ 7) ^ 2 := by rw [mul_pow, ← pow_mul]
  have two_p_ne_zero : w (2 * (P * (b 2 * q))) < E * N ^ 7 := by
    simp only [map_mul]
    rw [hb]
    calc w 2 * (w P * (N * w q)) ≤ w 2 * (N ^ 4 * (N * (E * N ^ 2))) := by gcongr
      _ = w 2 * (E * N ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < E * N ^ 7 := mul_lt_of_lt_one_left (zero_lt_iff.mpr h_log_height_nonneg_3) h2
  have hsplit : n * R - P * (b 2 * q) = (n * R + P * (b 2 * q)) - 2 * (P * (b 2 * q)) := by ring
  rw [hsplit]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT' two_p_ne_zero)

theorem derivation_preserves_eighth_power_sum_equality {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
  have h1 := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h1
  have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
  apply mul_left_cancel₀ z_sub_x_ne_zero
  norm_num at h1
  linear_combination h1

theorem index_zero_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    three_by_three_determinant_minor D b (δ ∘ b) 0 =
      δ (b 1) * pairwise_wronskian D b 2 3 - δ (b 2) * pairwise_wronskian D b 1 3 + δ (b 3) * pairwise_wronskian D b 1 2 := by
  simp only [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem index_two_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    three_by_three_determinant_minor D b (δ ∘ b) 2 =
      δ (b 0) * pairwise_wronskian D b 1 3 - δ (b 1) * pairwise_wronskian D b 0 3 + δ (b 3) * pairwise_wronskian D b 0 1 := by
  simp only [three_by_three_determinant_minor, pairwise_wronskian, Matrix.det_fin_three, Matrix.of_apply]
  simp [Fin.succAbove, Function.comp]
  ring

theorem permutation_index {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) :
    scaled_cross_difference D δ (swap_last_two b) 0 = scaled_cross_difference D δ b 2 := by
  have e : three_by_three_determinant_minor D (swap_last_two b) (δ ∘ swap_last_two b) 0 = three_by_three_determinant_minor D b (δ ∘ b) 2 := by
    simp only [three_by_three_determinant_minor, swap_last_two, Matrix.det_fin_three, Matrix.of_apply]
    simp [Fin.succAbove, Function.comp]
    ring
  show 4 * three_by_three_determinant_minor D (swap_last_two b) (δ ∘ swap_last_two b) 0 = 4 * three_by_three_determinant_minor D b (δ ∘ b) 2
  rw [e]

theorem derivation_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (hD : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2)) :
    b 0 ^ 7 * scaled_cross_difference D δ b 2 = 4 * (b 0 ^ 7 * δ (b 0) + b 3 ^ 7 * δ (b 3) - b 1 ^ 7 * δ (b 1) -
      b 2 ^ 7 * δ (b 2)) * pairwise_wronskian D b 1 3 - b 2 ^ 7 * scaled_cross_difference D δ b 0 := by
  show b 0 ^ 7 * (4 * three_by_three_determinant_minor D b (δ ∘ b) 2) = _ - b 2 ^ 7 * (4 * three_by_three_determinant_minor D b (δ ∘ b) 0)
  rw [index_zero_formula, index_two_formula]
  simp only [pairwise_wronskian]
  linear_combination (-4 * δ (b 1) * D (b 3) + 4 * δ (b 3) * D (b 1)) * heq +
    (4 * δ (b 1) * b 3 - 4 * δ (b 3) * b 1) * hD

theorem permutation_sign_eighth_power_sum_valuation_conclusion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    ∃ j, scaled_cross_difference D δ (four_permutations k a) 0 = scaled_cross_difference D δ a j ∨ scaled_cross_difference D δ (four_permutations k a) 0 = -scaled_cross_difference D δ a j := by
  fin_cases k
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨1, Or.inr ?_⟩
    have e : three_by_three_determinant_minor D (four_permutations 1 a) (δ ∘ four_permutations 1 a) 0 = -three_by_three_determinant_minor D a (δ ∘ a) 1 := by
      simp only [three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * three_by_three_determinant_minor D (four_permutations 1 a) (δ ∘ four_permutations 1 a) 0 = -(4 * three_by_three_determinant_minor D a (δ ∘ a) 1)
    rw [e]; ring
  · exact ⟨2, Or.inl (permutation_index D δ a)⟩
  · refine ⟨3, Or.inr ?_⟩
    have e : three_by_three_determinant_minor D (four_permutations 3 a) (δ ∘ four_permutations 3 a) 0 = -three_by_three_determinant_minor D a (δ ∘ a) 3 := by
      simp only [three_by_three_determinant_minor, four_permutations, Matrix.det_fin_three, Matrix.of_apply]
      simp [Fin.succAbove, Function.comp]
      ring
    show 4 * three_by_three_determinant_minor D (four_permutations 3 a) (δ ∘ four_permutations 3 a) 0 = -(4 * three_by_three_determinant_minor D a (δ ∘ a) 3)
    rw [e]; ring

theorem squared_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N E : Γ)
    (hN : N ≠ 0) (corollary_Q : w (b 0) = N) (hnA : norm_sup w b = N) (h : Le_one_valuation_le_one D w δ b ≤ w 2 * E ^ 2) :
    w (scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) ≤ w 2 * (E ^ 2 * N ^ 6) := by
  rw [Le_one_valuation_le_one, if_pos (by rw [hnA, corollary_Q]), hnA, def_valuation_family_main_theorem_4, map_div₀, map_pow, corollary_Q] at h
  have field_extension_transfer : N ^ 7 ≠ 0 := pow_ne_zero _ hN
  have h_weight_3 : N ^ 7 = N * N ^ 6 := by rw [← pow_succ']
  have key : N * (w (scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← h_weight_3, div_mul_cancel₀ _ field_extension_transfer]
  rw [← key, ← mul_assoc]
  exact mul_le_mul' h le_rfl

theorem valuation_bounds_from_conclusion (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a) :
    ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 +
      (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
        pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6 ∧
    S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) -
      (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) * (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3)) <
        pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7 := by
  intro k
  have hCF : CharZero F := ⟨fun x y hxy => by
    have h' : algebraMap K F (x : K) = algebraMap K F (y : K) := by simpa using hxy
    exact Nat.cast_injective ((algebraMap K F).injective h')⟩
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have exists_compatible_beta : ∀ k i, ∃ j, four_permutations k a i = a j := by
    intro k i
    fin_cases k <;> fin_cases i
    all_goals
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
  have transition_bound : ∀ k i, S.base_valuation (four_permutations k a i) = norm_sup S.base_valuation a := fun k i => by
    obtain ⟨j, hj⟩ := exists_compatible_beta k i; rw [hj, cubic_diophantine_bound_for_helper_fn]
  have norm_sup_inv : ∀ k, norm_sup S.base_valuation (four_permutations k a) = norm_sup S.base_valuation a := by
    intro k
    show Finset.univ.sup (fun i => S.base_valuation (four_permutations k a i)) = _
    rw [show (fun i => S.base_valuation (four_permutations k a i)) = fun _ => norm_sup S.base_valuation a from funext (transition_bound k)]
    exact Finset.sup_const Finset.univ_nonempty _
  have hsup : (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2)) =
      pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := by
    rw [pair_sup, div_mul_cancel₀ _ (pow_ne_zero _ valuation_bound_submodule_2)]
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := fun i j => by
    rw [← hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_e_eq_zero : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    have h1 := intertwining_structured_decomposition_partition_3 0 1
    rw [h0, zero_mul, le_zero_iff, Valuation.zero_iff] at h1
    exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) h1
  have hmi : ∀ j, S.base_valuation (scaled_cross_difference D S.δ0 a j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := fun j => by
    have h1 : extended_model D S.base_valuation S.δ0 a j ≤ pair_sup D S.base_valuation a :=
      le_trans (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 a) (Finset.mem_univ j)) hjm
    have h2 : S.base_valuation (scaled_cross_difference D S.δ0 a j) = extended_model D S.base_valuation S.δ0 a j * norm_sup S.base_valuation a ^ 3 := by
      rw [extended_model, div_mul_cancel₀ _ (pow_ne_zero _ valuation_bound_submodule_2)]
    rw [h2]; exact mul_le_mul' h1 le_rfl
  have stability_witness : ∀ k, four_permutations k a 0 ^ 8 + four_permutations k a 3 ^ 8 = four_permutations k a 1 ^ 8 + four_permutations k a 2 ^ 8 := by
    intro k
    have e := hs.eq
    fin_cases k
    · exact e
    · show a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8
      linear_combination (-1 : F) * e
    · show a 2 ^ 8 + a 1 ^ 8 = a 3 ^ 8 + a 0 ^ 8
      linear_combination (-1 : F) * e
    · show a 3 ^ 8 + a 0 ^ 8 = a 2 ^ 8 + a 1 ^ 8
      linear_combination e
  have norm_sup_smooth_eq : ∀ k, ∃ k', four_permutations k' a = swap_last_two (four_permutations k a) := by
    intro k
    fin_cases k
    · exact ⟨2, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨3, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨0, by funext i; fin_cases i <;> rfl⟩
    · exact ⟨1, by funext i; fin_cases i <;> rfl⟩
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  obtain ⟨k', hk'⟩ := norm_sup_smooth_eq k
  have h_poly_coeff_nonneg := squared_valuation_bound D S.base_valuation S.δ0 (four_permutations k a) _ _ valuation_bound_submodule_2 (transition_bound k 0) (norm_sup_inv k) (norm_sq_eq_x k)
  have hA2 := squared_valuation_bound D S.base_valuation S.δ0 (swap_last_two (four_permutations k a)) _ _ valuation_bound_submodule_2
    (by rw [← hk']; exact transition_bound k' 0) (by rw [← hk']; exact norm_sup_inv k')
    (by rw [← hk']; exact norm_sq_eq_x k')
  rw [permutation_index] at hA2
  have h_sheaf_agree : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 2 ^ 2 + four_permutations k a 3 * four_permutations k a 0 *
      pairwise_wronskian D (four_permutations k a) 3 1 * pairwise_wronskian D (four_permutations k a) 0 1) ≤
      S.base_valuation 2 * (pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6) := hA2
  have h_second_component_7 : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 +
      four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3 * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) ≤
      S.base_valuation 2 * (pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6) := by
    rw [show scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 +
      four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3 * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3) =
      scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 + four_permutations k a 1 * four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3 *
        pairwise_wronskian D (four_permutations k a) 2 3 by ring]
    exact h_poly_coeff_nonneg
  have hq : S.base_valuation (pairwise_wronskian D (four_permutations k a) 1 3) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := by
    obtain ⟨j, hj⟩ := exists_compatible_beta k 1
    obtain ⟨j', hj'⟩ := exists_compatible_beta k 3
    rw [show pairwise_wronskian D (four_permutations k a) 1 3 = pairwise_wronskian D a j j' by simp only [pairwise_wronskian, hj, hj']]
    exact intertwining_structured_decomposition_partition_3 j j'
  have hn : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := by
    obtain ⟨j, hj | hj⟩ := permutation_sign_eighth_power_sum_valuation_conclusion D S.δ0 a k
    · rw [hj]; exact hmi j
    · rw [hj, Valuation.map_neg]; exact hmi j
  have hR := (polynomial_evaluation_main_result K F S.base_valuation S.δ0 h2 S.alpha_idempotent_on_projection).1 (four_permutations k a) (stability_witness k)
  rw [norm_sup_inv k] at hR
  have hD := derivation_preserves_eighth_power_sum_equality D (four_permutations k a) (stability_witness k)
  refine ⟨?_, ?_⟩
  · exact lt_of_le_of_lt h_second_component_7 (mul_lt_of_lt_one_left (zero_lt_iff.mpr
      (mul_ne_zero (pow_ne_zero 2 h_e_eq_zero) (pow_ne_zero 6 valuation_bound_submodule_2))) h2)
  · exact valuation_bound_n_times_P_minus_R_times_q D S.base_valuation (four_permutations k a) _ _ _ _ _ (transition_bound k) hq hn h2 h_e_eq_zero valuation_bound_submodule_2
      (stability_witness k) hD (derivation_identity D S.δ0 (four_permutations k a) (stability_witness k) hD) hR h_second_component_7 h_sheaf_agree

theorem char_two_algebraic_identity {k : Type} [Field k] (h2 : (2 : k) = 0)
    (x1 C0prime_lower_bound n0_cubed_le_n quadratic_relation_eq term_tjhvdf iterate_bound_2 h_power_ineq u v : k) (hx1 : x1 ≠ 0) (hx2 : C0prime_lower_bound ≠ 0)
    (heq : 1 + n0_cubed_le_n ^ 8 - x1 ^ 8 - C0prime_lower_bound ^ 8 = 0)
    (height_bound_bilinear : term_tjhvdf - (x1 ^ 7 * iterate_bound_2 + C0prime_lower_bound ^ 7 * h_power_ineq) = 0)
    (h_tau_eq : h_power_ineq - C0prime_lower_bound * term_tjhvdf + n0_cubed_le_n * quadratic_relation_eq = 0)
    (fourier_parity : u ^ 2 + C0prime_lower_bound * iterate_bound_2 * (x1 * h_power_ineq) = 0)
    (implies_euclidean_plane : u * (1 - C0prime_lower_bound ^ 4) - (1 - x1 ^ 4) * (C0prime_lower_bound * iterate_bound_2) = 0)
    (hj_bound : v ^ 2 + n0_cubed_le_n * quadratic_relation_eq * -h_power_ineq = 0)
    (hj_component : v * (x1 ^ 4 - n0_cubed_le_n ^ 4) - (x1 ^ 4 - 1) * (n0_cubed_le_n * quadratic_relation_eq) = 0) :
    u * (1 - x1 ^ 4) - (1 - C0prime_lower_bound ^ 4) * (x1 * h_power_ineq) = 0 := by
  by_cases hq : iterate_bound_2 = 0
  · subst hq
    have hu : u = 0 := by
      have h : u ^ 2 = 0 := by linear_combination fourier_parity
      exact (pow_eq_zero_iff two_ne_zero).mp h
    have hA : n0_cubed_le_n * quadratic_relation_eq = (C0prime_lower_bound ^ 8 - 1) * h_power_ineq := by linear_combination h_tau_eq + C0prime_lower_bound * height_bound_bilinear
    have hB : v = h_power_ineq * (1 - C0prime_lower_bound ^ 4) := by
      have h : (v - h_power_ineq * (1 - C0prime_lower_bound ^ 4)) ^ 2 = 0 := by
        linear_combination hj_bound + h_power_ineq * hA + h_power_ineq * (C0prime_lower_bound ^ 4 - 1) * (h_power_ineq * C0prime_lower_bound ^ 4 + v) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hC : x1 ^ 4 - n0_cubed_le_n ^ 4 = 1 - C0prime_lower_bound ^ 4 := by
      have h : (x1 ^ 4 - n0_cubed_le_n ^ 4 - (1 - C0prime_lower_bound ^ 4)) ^ 2 = 0 := by
        linear_combination -heq + (x1 ^ 4 * C0prime_lower_bound ^ 4 - x1 ^ 4 * n0_cubed_le_n ^ 4 - x1 ^ 4 - C0prime_lower_bound ^ 4 * n0_cubed_le_n ^ 4
          - C0prime_lower_bound ^ 4 + n0_cubed_le_n ^ 8 + n0_cubed_le_n ^ 4 + 1) * h2
      linear_combination (pow_eq_zero_iff two_ne_zero).mp h
    have hD : x1 ^ 4 * (h_power_ineq * (1 - C0prime_lower_bound ^ 4) ^ 2) = 0 := by
      linear_combination -(hj_component - v * hC - (1 - C0prime_lower_bound ^ 4) * hB + (x1 ^ 4 - 1) * hA)
        - h_power_ineq * (x1 ^ 4 - C0prime_lower_bound ^ 4) * (C0prime_lower_bound ^ 4 - 1) * h2
    have hE : h_power_ineq * (1 - C0prime_lower_bound ^ 4) = 0 := by
      have h3 : h_power_ineq * (1 - C0prime_lower_bound ^ 4) ^ 2 = 0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ hx1)
      have h4 : (h_power_ineq * (1 - C0prime_lower_bound ^ 4)) ^ 2 = 0 := by linear_combination h_power_ineq * h3
      exact (pow_eq_zero_iff two_ne_zero).mp h4
    linear_combination (1 - x1 ^ 4) * hu - x1 * hE
  · have h : C0prime_lower_bound * iterate_bound_2 * (u * (1 - x1 ^ 4) - (1 - C0prime_lower_bound ^ 4) * (x1 * h_power_ineq)) = 0 := by
      linear_combination u * implies_euclidean_plane - (1 - C0prime_lower_bound ^ 4) * fourier_parity - iterate_bound_2 * u * C0prime_lower_bound * (x1 ^ 4 - 1) * h2
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hx2 hq)

theorem residue_zero_iff_valuation_lt_one_eighth_power_sum_valuation_conclusion {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring) :
    IsLocalRing.residue w.valuationSubring y = 0 ↔ w (y : F) < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).lt_one_iff_lt_one.symm

theorem residue_nonzero_at_unit_valuation {F : Type} [Field F] (w : Valuation F Γ) (y : w.valuationSubring)
    (h : w (y : F) = 1) : IsLocalRing.residue w.valuationSubring y ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]
  exact (Valuation.isEquiv_valuation_valuationSubring w).eq_one_iff_eq_one.1 h

theorem valuation_subring_surjection {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w x ≤ 1) :
    ∃ y : w.valuationSubring, (y : F) = x :=
  ⟨⟨x, (Valuation.mem_valuationSubring_iff w x).2 h⟩, rfl⟩

theorem valuation_bound_char_two_case {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 C0prime_lower_bound n0_cubed_le_n h_pp_nonneg_2 linear_relation h_pp_nonneg h_pp_eq_e2 m0 m1 e : F) (hx0 : x0 ≠ 0) (he : e ≠ 0)
    (hx1 : w x1 = w x0) (hx2 : w C0prime_lower_bound = w x0) (hx3 : w n0_cubed_le_n = w x0)
    (h_nonvanishing_product : w h_pp_nonneg_2 ≤ w e) (lin_rel_bound : w linear_relation ≤ w e) (h_extra_21 : w h_pp_nonneg ≤ w e) (h_prime_cases : w h_pp_eq_e2 ≤ w e)
    (heq : x0 ^ 8 + n0_cubed_le_n ^ 8 = x1 ^ 8 + C0prime_lower_bound ^ 8)
    (height_bound_bilinear : x0 ^ 7 * linear_relation = x1 ^ 7 * h_pp_nonneg + C0prime_lower_bound ^ 7 * h_pp_eq_e2)
    (h_tau_eq : x0 * h_pp_eq_e2 - C0prime_lower_bound * linear_relation + n0_cubed_le_n * h_pp_nonneg_2 = 0)
    (fourier_parity : w (m0 ^ 2 + C0prime_lower_bound * h_pp_nonneg * (x1 * h_pp_eq_e2)) < (w e * w x0) ^ 2)
    (implies_euclidean_plane : w (m0 * (x0 ^ 4 - C0prime_lower_bound ^ 4) - (x0 ^ 4 - x1 ^ 4) * (C0prime_lower_bound * h_pp_nonneg)) < w e * w x0 ^ 5)
    (hj_bound : w (m1 ^ 2 + n0_cubed_le_n * h_pp_nonneg_2 * (x0 * -h_pp_eq_e2)) < (w e * w x0) ^ 2)
    (hj_component : w (m1 * (x1 ^ 4 - n0_cubed_le_n ^ 4) - (x1 ^ 4 - x0 ^ 4) * (n0_cubed_le_n * h_pp_nonneg_2)) < w e * w x0 ^ 5) :
    w (m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - C0prime_lower_bound ^ 4) * (x1 * h_pp_eq_e2)) < w e * w x0 ^ 5 := by
  have hw0 : w x0 ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hwe : w e ≠ 0 := (Valuation.ne_zero_iff w).2 he
  have hex : e * x0 ≠ 0 := mul_ne_zero he hx0
  have h_exists_place_over_prime : w (e * x0) = w e * w x0 := Valuation.map_mul w _ _
  have hmb : ∀ m q : F, w (m ^ 2 + q) < (w e * w x0) ^ 2 → w q ≤ (w e * w x0) ^ 2 →
      w m ≤ w (e * x0) := by
    intro m q h1 h_coeff_eq_9
    have h3 : w (m ^ 2) ≤ (w e * w x0) ^ 2 := by
      rw [show m ^ 2 = (m ^ 2 + q) - q by ring]
      exact Valuation.map_sub_le w h1.le h_coeff_eq_9
    rw [Valuation.map_pow] at h3
    rw [h_exists_place_over_prime]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have integral_valued_implies_bounded_denominator : w (C0prime_lower_bound * h_pp_nonneg * (x1 * h_pp_eq_e2)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, hx1, hx2]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_extra_21) (mul_le_mul' le_rfl h_prime_cases)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have norm_inv_two_rat_le_one : w (n0_cubed_le_n * h_pp_nonneg_2 * (x0 * -h_pp_eq_e2)) ≤ (w e * w x0) ^ 2 := by
    simp only [Valuation.map_mul, Valuation.map_neg, hx3]
    calc _ ≤ w x0 * w e * (w x0 * w e) :=
          mul_le_mul' (mul_le_mul' le_rfl h_nonvanishing_product) (mul_le_mul' le_rfl h_prime_cases)
      _ = (w e * w x0) ^ 2 := by rw [sq]; ac_rfl
  have hl : ∀ x c : F, c ≠ 0 → w x ≤ w c → w (x / c) ≤ 1 := fun x c hc h => by
    rw [Valuation.map_div]
    exact (div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hc))).2 h
  have hd : ∀ x c : F, c ≠ 0 → x = x / c * c := fun x c hc => (div_mul_cancel₀ x hc).symm
  obtain ⟨eigenvalue_condition_pullback, h_r_bound_le_qy⟩ := valuation_subring_surjection w (x1 / x0) (hl _ _ hx0 hx1.le)
  obtain ⟨homogeneous_valuation_norm_bounds, h_bound_plus_kappa⟩ := valuation_subring_surjection w (C0prime_lower_bound / x0) (hl _ _ hx0 hx2.le)
  obtain ⟨algebra_tower_analytic_eval, h_pow_le_pow_three⟩ := valuation_subring_surjection w (n0_cubed_le_n / x0) (hl _ _ hx0 hx3.le)
  obtain ⟨h_surjection, h_sup_val_bound⟩ := valuation_subring_surjection w (h_pp_nonneg_2 / e) (hl _ _ he h_nonvanishing_product)
  obtain ⟨h_surjection_witness, h_subring_surjection⟩ := valuation_subring_surjection w (linear_relation / e) (hl _ _ he lin_rel_bound)
  obtain ⟨gramian_implies_concavity, valuation_surjection⟩ := valuation_subring_surjection w (h_pp_nonneg / e) (hl _ _ he h_extra_21)
  obtain ⟨subring_surjection, h_not_lt⟩ := valuation_subring_surjection w (h_pp_eq_e2 / e) (hl _ _ he h_prime_cases)
  obtain ⟨U, hU⟩ := valuation_subring_surjection w (m0 / (e * x0)) (hl _ _ hex (hmb m0 _ fourier_parity integral_valued_implies_bounded_denominator))
  obtain ⟨V, hV⟩ := valuation_subring_surjection w (m1 / (e * x0)) (hl _ _ hex (hmb m1 _ hj_bound norm_inv_two_rat_le_one))
  have x1_eq_eigen_x0 : x1 = (eigenvalue_condition_pullback : F) * x0 := by rw [h_r_bound_le_qy]; exact hd _ _ hx0
  have h_c0prime_eq : C0prime_lower_bound = (homogeneous_valuation_norm_bounds : F) * x0 := by rw [h_bound_plus_kappa]; exact hd _ _ hx0
  have h_n0_cubed_eq : n0_cubed_le_n = (algebra_tower_analytic_eval : F) * x0 := by rw [h_pow_le_pow_three]; exact hd _ _ hx0
  have factorization_eq_2 : h_pp_nonneg_2 = (h_surjection : F) * e := by rw [h_sup_val_bound]; exact hd _ _ he
  have h_linear_relation : linear_relation = (h_surjection_witness : F) * e := by rw [h_subring_surjection]; exact hd _ _ he
  have element_factorization : h_pp_nonneg = (gramian_implies_concavity : F) * e := by rw [valuation_surjection]; exact hd _ _ he
  have eq_mul_e : h_pp_eq_e2 = (subring_surjection : F) * e := by rw [h_not_lt]; exact hd _ _ he
  have nat_equiv_unit_finsupp : m0 = (U : F) * (e * x0) := by rw [hU]; exact hd _ _ hex
  have eval_at_point_derivation_wronskian_galois_invariance : m1 = (V : F) * (e * x0) := by rw [hV]; exact hd _ _ hex
  have hu1 : ∀ (Y : w.valuationSubring) (x : F), (Y : F) = x / x0 → w x = w x0 →
      IsLocalRing.residue w.valuationSubring Y ≠ 0 := by
    intro Y x hY hx
    apply residue_nonzero_at_unit_valuation
    rw [hY, Valuation.map_div, hx, div_self hw0]
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ (P s E : F) (c : Γ), P * s = E → w E < c → w s = c → w P < 1 := by
    intro P s E c h h' hs
    rw [← h, Valuation.map_mul, hs] at h'
    exact lt_one_of_mul_lt_left h'
  have hz : ∀ (P s E : F), P * s = E → E = 0 → s ≠ 0 → w P < 1 := by
    intro P s E h h0 hs
    have hP : P = 0 := by rw [h0] at h; exact (mul_eq_zero.mp h).resolve_right hs
    rw [hP, Valuation.map_zero]
    exact zero_lt_one
  have hr : ∀ y : w.valuationSubring, w (y : F) < 1 →
      IsLocalRing.residue w.valuationSubring y = 0 := fun y h => (residue_zero_iff_valuation_lt_one_eighth_power_sum_valuation_conclusion w y).2 h
  have h_result_5 : x0 * e ≠ 0 := mul_ne_zero hx0 he
  have r1 := hr (1 + algebra_tower_analytic_eval ^ 8 - eigenvalue_condition_pullback ^ 8 - homogeneous_valuation_norm_bounds ^ 8) (by
    push_cast
    exact hz _ (x0 ^ 8) _ (by simp only [x1_eq_eigen_x0, h_c0prime_eq, h_n0_cubed_eq]; ring) (sub_eq_zero.2 heq)
      (pow_ne_zero _ hx0))
  have r2 := hr (h_surjection_witness - (eigenvalue_condition_pullback ^ 7 * gramian_implies_concavity + homogeneous_valuation_norm_bounds ^ 7 * subring_surjection)) (by
    push_cast
    exact hz _ (x0 ^ 7 * e) _ (by simp only [x1_eq_eigen_x0, h_c0prime_eq, h_linear_relation, element_factorization, eq_mul_e]; ring)
      (sub_eq_zero.2 height_bound_bilinear) (mul_ne_zero (pow_ne_zero _ hx0) he))
  have real_inequality_convexity := hr (subring_surjection - homogeneous_valuation_norm_bounds * h_surjection_witness + algebra_tower_analytic_eval * h_surjection) (by
    push_cast
    exact hz _ (x0 * e) _ (by simp only [h_c0prime_eq, h_n0_cubed_eq, factorization_eq_2, h_linear_relation, eq_mul_e]; ring) h_tau_eq h_result_5)
  have zmod4_eval_ring_hom := hr (U ^ 2 + homogeneous_valuation_norm_bounds * gramian_implies_concavity * (eigenvalue_condition_pullback * subring_surjection)) (by
    push_cast
    exact aeval_homogeneous_scaling_span_integrality_transcendence _ ((e * x0) ^ 2) _ _ (by simp only [nat_equiv_unit_finsupp, x1_eq_eigen_x0, h_c0prime_eq, element_factorization, eq_mul_e]; ring) fourier_parity
      (by rw [Valuation.map_pow, h_exists_place_over_prime]))
  have etale_lifting_2 := hr (U * (1 - homogeneous_valuation_norm_bounds ^ 4) - (1 - eigenvalue_condition_pullback ^ 4) * (homogeneous_valuation_norm_bounds * gramian_implies_concavity)) (by
    push_cast
    exact aeval_homogeneous_scaling_span_integrality_transcendence _ (e * x0 ^ 5) _ _ (by simp only [nat_equiv_unit_finsupp, x1_eq_eigen_x0, h_c0prime_eq, element_factorization]; ring) implies_euclidean_plane
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have invariant_poly_extension := hr (V ^ 2 + algebra_tower_analytic_eval * h_surjection * -subring_surjection) (by
    push_cast
    exact aeval_homogeneous_scaling_span_integrality_transcendence _ ((e * x0) ^ 2) _ _ (by simp only [eval_at_point_derivation_wronskian_galois_invariance, h_n0_cubed_eq, factorization_eq_2, eq_mul_e]; ring) hj_bound
      (by rw [Valuation.map_pow, h_exists_place_over_prime]))
  have valuation_growth_bound := hr (V * (eigenvalue_condition_pullback ^ 4 - algebra_tower_analytic_eval ^ 4) - (eigenvalue_condition_pullback ^ 4 - 1) * (algebra_tower_analytic_eval * h_surjection)) (by
    push_cast
    exact aeval_homogeneous_scaling_span_integrality_transcendence _ (e * x0 ^ 5) _ _ (by simp only [eval_at_point_derivation_wronskian_galois_invariance, x1_eq_eigen_x0, h_n0_cubed_eq, factorization_eq_2]; ring) hj_component
      (by rw [Valuation.map_mul, Valuation.map_pow]))
  have jacobian_wronskian_descent_2 := hr (1 + 1) (by
    rw [show (((1 + 1 : w.valuationSubring)) : F) = 2 by push_cast; ring]
    exact h2)
  simp only [map_add, map_sub, map_mul, map_pow, map_one, map_neg] at r1 r2 real_inequality_convexity zmod4_eval_ring_hom etale_lifting_2 invariant_poly_extension valuation_growth_bound jacobian_wronskian_descent_2
  have key := char_two_algebraic_identity (by linear_combination jacobian_wronskian_descent_2)
    (IsLocalRing.residue w.valuationSubring eigenvalue_condition_pullback) (IsLocalRing.residue w.valuationSubring homogeneous_valuation_norm_bounds)
    (IsLocalRing.residue w.valuationSubring algebra_tower_analytic_eval) (IsLocalRing.residue w.valuationSubring h_surjection)
    (IsLocalRing.residue w.valuationSubring h_surjection_witness) (IsLocalRing.residue w.valuationSubring gramian_implies_concavity)
    (IsLocalRing.residue w.valuationSubring subring_surjection) (IsLocalRing.residue w.valuationSubring U)
    (IsLocalRing.residue w.valuationSubring V)
    (hu1 eigenvalue_condition_pullback x1 h_r_bound_le_qy hx1) (hu1 homogeneous_valuation_norm_bounds C0prime_lower_bound h_bound_plus_kappa hx2) (by linear_combination r1) (by linear_combination r2)
    (by linear_combination real_inequality_convexity) (by linear_combination zmod4_eval_ring_hom) (by linear_combination etale_lifting_2)
    (by linear_combination invariant_poly_extension) (by linear_combination valuation_growth_bound)
  have hT : w ((U * (1 - eigenvalue_condition_pullback ^ 4) - (1 - homogeneous_valuation_norm_bounds ^ 4) * (eigenvalue_condition_pullback * subring_surjection) : w.valuationSubring) : F) < 1 :=
    (residue_zero_iff_valuation_lt_one_eighth_power_sum_valuation_conclusion w _).1 (by
      simp only [map_sub, map_mul, map_pow, map_one]
      linear_combination key)
  push_cast at hT
  have hfac : m0 * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - C0prime_lower_bound ^ 4) * (x1 * h_pp_eq_e2) =
      ((U : F) * (1 - eigenvalue_condition_pullback ^ 4) - (1 - homogeneous_valuation_norm_bounds ^ 4) * (eigenvalue_condition_pullback * subring_surjection)) * (e * x0 ^ 5) := by
    simp only [nat_equiv_unit_finsupp, x1_eq_eigen_x0, h_c0prime_eq, eq_mul_e]; ring
  rw [hfac, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
  calc _ < 1 * (w e * w x0 ^ 5) :=
        mul_lt_mul_of_pos_right hT (zero_lt_iff.2 (mul_ne_zero hwe (pow_ne_zero _ hw0)))
    _ = w e * w x0 ^ 5 := one_mul _

theorem valuation_bound_for_permuted_quartic_differences (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a) :
    ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) -
      (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
        pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7 := by
  intro k
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hnA : norm_sup S.base_valuation a ≠ 0 := by rw [← cubic_diophantine_bound_for_helper_fn 0]; exact (Valuation.ne_zero_iff _).2 (hs.ne 0)
  have is_unit_preserved_under_ring_map : ∀ k' i, ∃ j, four_permutations k' a i = a j := by
    intro k' i
    fin_cases k' <;> fin_cases i <;> simp [four_permutations, swap_last_two]
  have hk : ∃ k', four_permutations k' a = four_permutations 1 (four_permutations k a) := by
    fin_cases k
    · exact ⟨1, by funext i; fin_cases i <;> simp [four_permutations, swap_last_two]⟩
    · exact ⟨0, by funext i; fin_cases i <;> simp [four_permutations, swap_last_two]⟩
    · exact ⟨3, by funext i; fin_cases i <;> simp [four_permutations, swap_last_two]⟩
    · exact ⟨2, by funext i; fin_cases i <;> simp [four_permutations, swap_last_two]⟩
  have h_perm_invariance : four_permutations k a 0 ^ 8 + four_permutations k a 3 ^ 8 = four_permutations k a 1 ^ 8 + four_permutations k a 2 ^ 8 := by
    have h := hs.eq
    fin_cases k <;> simp [four_permutations, swap_last_two] <;>
      first | linear_combination h | linear_combination -h
  have h_param_power_bound : four_permutations k a 0 ^ 7 * D (four_permutations k a 0) + four_permutations k a 3 ^ 7 * D (four_permutations k a 3) =
      four_permutations k a 1 ^ 7 * D (four_permutations k a 1) + four_permutations k a 2 ^ 7 * D (four_permutations k a 2) := by
    have h := congrArg D h_perm_invariance
    simp [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
    have z_sub_x_ne_zero : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ z_sub_x_ne_zero
    linear_combination h
  have h_perm_eq : four_permutations k a 0 ^ 7 * pairwise_wronskian D (four_permutations k a) 0 3 =
      four_permutations k a 1 ^ 7 * pairwise_wronskian D (four_permutations k a) 1 3 + four_permutations k a 2 ^ 7 * pairwise_wronskian D (four_permutations k a) 2 3 := by
    simp only [pairwise_wronskian]
    linear_combination D (four_permutations k a 3) * h_perm_invariance - four_permutations k a 3 * h_param_power_bound
  have four_perm_identity : four_permutations k a 0 * pairwise_wronskian D (four_permutations k a) 2 3 - four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 0 3 +
      four_permutations k a 3 * pairwise_wronskian D (four_permutations k a) 0 2 = 0 := by
    simp only [pairwise_wronskian]; ring
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
  have hq' : Finset.univ.sup (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2)) =
      S.base_valuation (pairwise_wronskian D a q.1 q.2) := hq
  have hle : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ S.base_valuation (pairwise_wronskian D a q.1 q.2) := by
    intro i j
    rw [← hq']
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 = S.base_valuation (pairwise_wronskian D a q.1 q.2) := by
    rw [← hq']
    exact div_mul_cancel₀ _ (pow_ne_zero _ hnA)
  have he : pairwise_wronskian D a q.1 q.2 ≠ 0 := by
    intro h0
    have height_zero_one_bound := hle 0 1
    rw [h0, Valuation.map_zero] at height_zero_one_bound
    exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) ((Valuation.zero_iff _).1 (le_antisymm height_zero_one_bound zero_le))
  have hwb : ∀ i, S.base_valuation (four_permutations k a i) = norm_sup S.base_valuation a := fun i => by
    obtain ⟨j, hj⟩ := is_unit_preserved_under_ring_map k i
    rw [hj, cubic_diophantine_bound_for_helper_fn]
  have corollary_Q : four_permutations k a 0 ≠ 0 := (Valuation.ne_zero_iff _).1 (by rw [hwb 0]; exact hnA)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D (four_permutations k a) i j) ≤ S.base_valuation (pairwise_wronskian D a q.1 q.2) := by
    intro i j
    obtain ⟨i', hi⟩ := is_unit_preserved_under_ring_map k i
    obtain ⟨j', hj⟩ := is_unit_preserved_under_ring_map k j
    have h : pairwise_wronskian D (four_permutations k a) i j = pairwise_wronskian D a i' j' := by simp only [pairwise_wronskian, hi, hj]
    rw [h]
    exact hle i' j'
  have hc1 : pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6 =
      (S.base_valuation (pairwise_wronskian D a q.1 q.2) * S.base_valuation (four_permutations k a 0)) ^ 2 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have norm_inv_two_complex_le_one : pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7 =
      S.base_valuation (pairwise_wronskian D a q.1 q.2) * S.base_valuation (four_permutations k a 0) ^ 5 := by
    rw [← hep, hwb 0]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hb_applied := valuation_bounds_from_conclusion polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn
  obtain ⟨k', hk'⟩ := hk
  have H0 := hb_applied k
  have H1 := hb_applied k'
  rw [hk'] at H1
  have linear_comb_eq : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations 1 (four_permutations k a)) 0 ^ 2 +
      four_permutations k a 3 * pairwise_wronskian D (four_permutations k a) 0 2 * (four_permutations k a 0 * pairwise_wronskian D (four_permutations k a) 3 2)) <
        pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6 := H1.1
  have scaled_lift_zmod : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations 1 (four_permutations k a)) 0 * (four_permutations k a 1 ^ 4 - four_permutations k a 3 ^ 4) -
      (four_permutations k a 1 ^ 4 - four_permutations k a 0 ^ 4) * (four_permutations k a 3 * pairwise_wronskian D (four_permutations k a) 0 2)) <
        pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7 := H1.2
  rw [show pairwise_wronskian D (four_permutations k a) 3 2 = -pairwise_wronskian D (four_permutations k a) 2 3 by simp only [pairwise_wronskian]; ring] at linear_comb_eq
  rw [hc1] at linear_comb_eq
  rw [norm_inv_two_complex_le_one] at scaled_lift_zmod
  have h0_left := H0.1
  have h0_snd := H0.2
  rw [hc1] at h0_left
  rw [norm_inv_two_complex_le_one] at h0_snd
  have hfin := valuation_bound_char_two_case S.base_valuation h2 (four_permutations k a 0) (four_permutations k a 1) (four_permutations k a 2)
    (four_permutations k a 3) (pairwise_wronskian D (four_permutations k a) 0 2) (pairwise_wronskian D (four_permutations k a) 0 3) (pairwise_wronskian D (four_permutations k a) 1 3)
    (pairwise_wronskian D (four_permutations k a) 2 3) (scaled_cross_difference D S.δ0 (four_permutations k a) 0) (scaled_cross_difference D S.δ0 (four_permutations 1 (four_permutations k a)) 0)
    (pairwise_wronskian D a q.1 q.2) corollary_Q he (by rw [hwb, hwb]) (by rw [hwb, hwb]) (by rw [hwb, hwb])
    (intertwining_structured_decomposition_partition_3 0 2) (intertwining_structured_decomposition_partition_3 0 3) (intertwining_structured_decomposition_partition_3 1 3) (intertwining_structured_decomposition_partition_3 2 3) h_perm_invariance h_perm_eq four_perm_identity h0_left h0_snd linear_comb_eq scaled_lift_zmod
  rw [← norm_inv_two_complex_le_one] at hfin
  exact hfin

theorem valuation_eighth_power_strict {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} {x y : F}
    (hx : w x = N) (hy : w y < N) : w (y ^ 8) < w (x ^ 8) ∧ w (x ^ 8) = N ^ 8 := by
  rw [map_pow, map_pow, hx]
  exact ⟨pow_lt_pow_left₀ hy zero_le (by norm_num), rfl⟩

theorem valuation_fourth_power_from_eighth {F : Type} [Field F] (w : Valuation F Γ) {N : Γ} (hN : N ≠ 0)
    {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 - y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_x_le_shift : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_y_in_ball : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_x_le_shift h_y_in_ball)
  have ha : w (x ^ 4 + y ^ 4) ≤ N ^ 4 := (Valuation.map_add _ _ _).trans (max_le h_x_le_shift h_y_in_ball)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 + y ^ 4) := by ring
  rw [e, map_mul] at h
  have ideal_power_membership_2 : 0 < N ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_delta_lt_2 : w (x ^ 4 - y ^ 4) * w (x ^ 4 + y ^ 4) < N ^ 8 :=
    calc _ ≤ w (x ^ 4 - y ^ 4) * N ^ 4 := mul_le_mul' le_rfl ha
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right hlt ideal_power_membership_2
      _ = N ^ 8 := by rw [← pow_add]
  exact absurd h (not_le.mpr h_delta_lt_2)

theorem valuation_fourth_power_from_eighth_sum {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {N : Γ}
    (hN : N ≠ 0) {x y : F} (hx : w x ≤ N) (hy : w y ≤ N) (h : N ^ 8 ≤ w (x ^ 8 + y ^ 8)) :
    w (x ^ 4 - y ^ 4) = N ^ 4 := by
  have h_x_le_shift : w (x ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4
  have h_y_in_ball : w (y ^ 4) ≤ N ^ 4 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4
  have hs : w (x ^ 4 - y ^ 4) ≤ N ^ 4 := (Valuation.map_sub _ _ _).trans (max_le h_x_le_shift h_y_in_ball)
  refine le_antisymm hs (not_lt.mp fun hlt => ?_)
  have e : x ^ 8 + y ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * (x ^ 4 * y ^ 4) := by ring
  have n_def_eq : 0 < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h1 : w ((x ^ 4 - y ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow]
    calc _ < (N ^ 4) ^ 2 := pow_lt_pow_left₀ hlt zero_le (by norm_num)
      _ = N ^ 8 := by rw [← pow_mul]
  have h3 : w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    rw [map_mul, map_mul]
    calc _ ≤ w 2 * (N ^ 4 * N ^ 4) := mul_le_mul' le_rfl (mul_le_mul' h_x_le_shift h_y_in_ball)
      _ = w 2 * N ^ 8 := by rw [← pow_add]
      _ < N ^ 8 := mul_lt_of_lt_one_left n_def_eq h2
  have h_delta_lt_2 := (Valuation.map_add w _ _).trans_lt (max_lt h1 h3)
  rw [← e] at h_delta_lt_2
  exact absurd h (not_le.mpr h_delta_lt_2)

theorem valuation_fourth_power_differences_equal (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (hk : ∃ k, S.base_valuation (a k) < norm_sup S.base_valuation a) :
    S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
  have h2 : S.base_valuation 2 < 1 := by exact_mod_cast S.small
  obtain ⟨k, hk⟩ := hk
  have term_kkkmqk : ∀ i, i ≠ k → S.base_valuation (a i) = norm_sup S.base_valuation a := fun i hi => by
    have h := h_lift_preserves_pair i k hi
    rcases le_total (S.base_valuation (a k)) (S.base_valuation (a i)) with hki | hik
    · rwa [max_eq_left hki] at h
    · rw [max_eq_right hik] at h; exact absurd h hk.ne
  have hle : ∀ i, S.base_valuation (a i) ≤ norm_sup S.base_valuation a := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ i)
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne k
    rw [← term_kkkmqk i hi]; simpa using hs.ne i
  have isderm_structure := fun i (hi : i ≠ k) => valuation_eighth_power_strict S.base_valuation (term_kkkmqk i hi) hk
  have sub := fun i j => valuation_fourth_power_from_eighth S.base_valuation hN (hle i) (hle j)
  have add := fun i j => valuation_fourth_power_from_eighth_sum S.base_valuation h2 hN (hle i) (hle j)
  have h_upper_unipotent_apply : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_linear_identity : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_off_diag_zero : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have tk_plus_one_le : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  rcases tk_plus_one_le with rfl | rfl | rfl | rfl
  · have weighted_summable_submodule := isderm_structure 1 (by decide); have zmod_two := isderm_structure 2 (by decide); have parameter_bundle_sections := isderm_structure 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_right _ weighted_summable_submodule.1).trans weighted_summable_submodule.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ zmod_two.1).trans zmod_two.2).ge
    · rw [h_off_diag_zero]; exact ((Valuation.map_add_eq_of_lt_right _ parameter_bundle_sections.1).trans parameter_bundle_sections.2).ge
  · have ackermann_13 := isderm_structure 0 (by decide); have zmod_two := isderm_structure 2 (by decide); have parameter_bundle_sections := isderm_structure 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · exact ((Valuation.map_sub_eq_of_lt_left _ ackermann_13.1).trans ackermann_13.2).ge
    · rw [h_linear_identity]; exact ((Valuation.map_sub_eq_of_lt_right _ parameter_bundle_sections.1).trans parameter_bundle_sections.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_right _ zmod_two.1).trans zmod_two.2).ge
  · have ackermann_13 := isderm_structure 0 (by decide); have weighted_summable_submodule := isderm_structure 1 (by decide); have parameter_bundle_sections := isderm_structure 3 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, sub 1 2 ?_⟩
    · rw [h_upper_unipotent_apply]; exact ((Valuation.map_sub_eq_of_lt_right _ parameter_bundle_sections.1).trans parameter_bundle_sections.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ ackermann_13.1).trans ackermann_13.2).ge
    · exact ((Valuation.map_sub_eq_of_lt_left _ weighted_summable_submodule.1).trans weighted_summable_submodule.2).ge
  · have ackermann_13 := isderm_structure 0 (by decide); have weighted_summable_submodule := isderm_structure 1 (by decide); have zmod_two := isderm_structure 2 (by decide)
    refine ⟨sub 0 1 ?_, sub 0 2 ?_, add 1 2 ?_⟩
    · rw [h_upper_unipotent_apply]; exact ((Valuation.map_sub_eq_of_lt_left _ zmod_two.1).trans zmod_two.2).ge
    · rw [h_linear_identity]; exact ((Valuation.map_sub_eq_of_lt_left _ weighted_summable_submodule.1).trans weighted_summable_submodule.2).ge
    · rw [h_off_diag_zero]; exact ((Valuation.map_add_eq_of_lt_left _ ackermann_13.1).trans ackermann_13.2).ge

theorem valuation_square_difference_implies_linear {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 2 - y ^ 2) < N ^ 2) :
    w (x - y) < N := by
  by_contra hc
  push_neg at hc
  have heq : w (x - y) = N :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (max_le hx hy)) hc
  have hN : N ≠ 0 := by
    rintro rfl
    simp at h
  have valuation_bound_submodule_2 : 0 < N := zero_lt_iff.mpr hN
  have e : x ^ 2 - y ^ 2 = (x - y) ^ 2 + 2 * y * (x - y) := by ring
  have hs : w (2 * y * (x - y)) < w ((x - y) ^ 2) := by
    rw [map_mul, map_mul, map_pow, heq, sq]
    calc w 2 * w y * N ≤ w 2 * N * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy zero_le') zero_le'
      _ < N * N := mul_lt_mul_of_pos_right (mul_lt_of_lt_one_left valuation_bound_submodule_2 h2) valuation_bound_submodule_2
  rw [e, Valuation.map_add_eq_of_lt_left _ hs, map_pow, heq] at h
  exact lt_irrefl _ h

theorem valuation_fourth_power_difference_implies_linear {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x y : F) (N : Γ) (hx : w x ≤ N) (hy : w y ≤ N) (h : w (x ^ 4 - y ^ 4) < N ^ 4) :
    w (x - y) < N := by
  have hx2 : w (x ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hx 2
  have hy2 : w (y ^ 2) ≤ N ^ 2 := by rw [map_pow]; exact pow_le_pow_left₀ zero_le' hy 2
  have e1 : (x ^ 2) ^ 2 - (y ^ 2) ^ 2 = x ^ 4 - y ^ 4 := by ring
  have e2 : (N ^ 2) ^ 2 = N ^ 4 := by rw [← pow_mul]
  refine valuation_square_difference_implies_linear w h2 x y N hx hy ?_
  exact valuation_square_difference_implies_linear w h2 (x ^ 2) (y ^ 2) (N ^ 2) hx2 hy2 (by rw [e1, e2]; exact h)

theorem valuation_linear_system_bound {F : Type} [Field F] (w : Valuation F Γ) (n P R A C : F)
    (M Q : Γ) (hM : 0 < M) (hn : w n ≤ M) (hA : w A ≤ M) (hP : w P < Q) (hR : w R = Q)
    (h1 : w (n ^ 2 + A * C) < M ^ 2) (h3 : w (n * P - R * C) < M * Q) :
    w C < M ∧ w n < M := by
  have h_remaining_assumption : w (n * P) < M * Q := by
    rw [map_mul]
    calc w n * w P ≤ M * w P := mul_le_mul_of_nonneg_right hn zero_le'
      _ < M * Q := mul_lt_mul_of_pos_left hP hM
  have main_result_ref : w (R * C) < M * Q := by
    have e : R * C = n * P - (n * P - R * C) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_remaining_assumption h3)
  have hC : w C < M := by
    by_contra hc
    push_neg at hc
    rw [map_mul, hR, mul_comm] at main_result_ref
    exact absurd main_result_ref (not_lt.mpr (mul_le_mul_of_nonneg_right hc zero_le'))
  have hAC : w (A * C) < M ^ 2 := by
    rw [map_mul, sq]
    calc w A * w C ≤ M * w C := mul_le_mul_of_nonneg_right hA zero_le'
      _ < M * M := mul_lt_mul_of_pos_left hC hM
  have hn2 : w (n ^ 2) < M ^ 2 := by
    have e : n ^ 2 = (n ^ 2 + A * C) - A * C := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1 hAC)
  rw [map_pow] at hn2
  exact ⟨hC, lt_of_pow_lt_pow_left₀ 2 hM.le hn2⟩

theorem max_valuation_of_constant_tuple_eighth_power_sum_valuation_conclusion {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (b i) = N) : norm_sup w b = N := by
  unfold norm_sup
  apply le_antisymm (Finset.sup_le fun i _ => (h i).le)
  rw [← h 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem permutation_invariance_of_max_valuation_and_opaque_quantity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (σ : Fin 4 → Fin 4)
    (hσ : ∀ x, σ (σ x) = x) : norm_sup w (a ∘ σ) = norm_sup w a ∧ pair_sup D w (a ∘ σ) = pair_sup D w a := by
  have hn : norm_sup w (a ∘ σ) = norm_sup w a := by
    unfold norm_sup
    apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ i))
    · refine Finset.sup_le fun i _ => ?_
      have := Finset.le_sup (f := fun i => w ((a ∘ σ) i)) (Finset.mem_univ (σ i))
      simpa [hσ] using this
  refine ⟨hn, ?_⟩
  unfold pair_sup
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
      w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (σ q.1, σ q.2))
  · refine Finset.sup_le fun q _ => ?_
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D (a ∘ σ) q.1 q.2))
      (Finset.mem_univ (σ q.1, σ q.2))
    simpa [pairwise_wronskian, hσ] using this

theorem valuation_of_cyclic_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaled_cross_difference D δ (four_permutations k a) 0) = w (scaled_cross_difference D δ a k) := by
  have key : scaled_cross_difference D δ (four_permutations k a) 0 = scaled_cross_difference D δ a k ∨ scaled_cross_difference D δ (four_permutations k a) 0 = -scaled_cross_difference D δ a k := by
    fin_cases k <;>
      first
      | (left; rfl)
      | (left; unfold scaled_cross_difference; congr 1
         simp [three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
      | (right; unfold scaled_cross_difference; rw [← mul_neg]; congr 1
         simp [three_by_three_determinant_minor, Matrix.det_fin_three, four_permutations, swap_last_two, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem valuation_of_specific_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    w (scaled_cross_difference D δ (a ∘ ![0, 2, 1, 3]) k) = w (scaled_cross_difference D δ a (![0, 2, 1, 3] k)) := by
  have key : scaled_cross_difference D δ (a ∘ ![0, 2, 1, 3]) k = scaled_cross_difference D δ a (![0, 2, 1, 3] k) ∨
      scaled_cross_difference D δ (a ∘ ![0, 2, 1, 3]) k = -scaled_cross_difference D δ a (![0, 2, 1, 3] k) := by
    fin_cases k <;>
      first
      | (left; simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
      | (right; simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove] <;> ring1)
  rcases key with h | h <;> rw [h]
  rw [Valuation.map_neg]

theorem valuation_conditional_bounds_on_differences {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N)
    (intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D b i j) ≤ E * N ^ 2) (hn : w (scaled_cross_difference D δ b 0) ≤ E * N ^ 3)
    (h1 : w (scaled_cross_difference D δ b 0 ^ 2 + (b 2 * pairwise_wronskian D b 1 3) * (b 1 * pairwise_wronskian D b 2 3)) < E ^ 2 * N ^ 6)
    (h2 : w (scaled_cross_difference D δ b 0 * (b 0 ^ 4 - b 2 ^ 4) - (b 0 ^ 4 - b 1 ^ 4) * (b 2 * pairwise_wronskian D b 1 3)) <
      E * N ^ 7)
    (h3 : w (scaled_cross_difference D δ b 0 * (b 0 ^ 4 - b 1 ^ 4) - (b 0 ^ 4 - b 2 ^ 4) * (b 1 * pairwise_wronskian D b 2 3)) <
      E * N ^ 7) :
    (w (b 0 ^ 4 - b 1 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 2 ^ 4) = N ^ 4 →
      w (pairwise_wronskian D b 2 3) < E * N ^ 2 ∧ w (scaled_cross_difference D δ b 0) < E * N ^ 3) ∧
    (w (b 0 ^ 4 - b 2 ^ 4) < N ^ 4 → w (b 0 ^ 4 - b 1 ^ 4) = N ^ 4 →
      w (pairwise_wronskian D b 1 3) < E * N ^ 2 ∧ w (scaled_cross_difference D δ b 0) < E * N ^ 3) := by
  have hM : 0 < E * N ^ 3 := mul_pos hE (pow_pos hN 3)
  have h_pow_eq : E ^ 2 * N ^ 6 = (E * N ^ 3) ^ 2 := by rw [mul_pow, ← pow_mul]
  have pow_split : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
  have ratio_bilinear_derivation_difference : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have hx : ∀ i j k, w (b i * pairwise_wronskian D b j k) ≤ E * N ^ 3 := by
    intro i j k
    rw [map_mul, hb i, ratio_bilinear_derivation_difference]
    exact mul_le_mul_of_nonneg_left (intertwining_structured_decomposition_partition_3 j k) zero_le'
  have h_j_bound_2 : ∀ i (x : F), w (b i * x) < E * N ^ 3 → w x < E * N ^ 2 := by
    intro i x hx'
    rw [map_mul, hb i, ratio_bilinear_derivation_difference] at hx'
    by_contra hc
    push_neg at hc
    exact absurd hx' (not_lt.mpr (mul_le_mul_of_nonneg_left hc zero_le'))
  rw [h_pow_eq] at h1
  rw [pow_split] at h2 h3
  refine ⟨fun hP hR => ?_, fun hR hP => ?_⟩
  · obtain ⟨hC, hn'⟩ := valuation_linear_system_bound w _ _ _ _ _ _ _ hM hn (hx 2 1 3) hP hR h1 h3
    exact ⟨h_j_bound_2 1 _ hC, hn'⟩
  · have h_coeff_eq_9 : w (scaled_cross_difference D δ b 0 ^ 2 + (b 1 * pairwise_wronskian D b 2 3) * (b 2 * pairwise_wronskian D b 1 3)) <
        (E * N ^ 3) ^ 2 := by
      rw [mul_comm (b 1 * _)]
      exact h1
    obtain ⟨hC, hn'⟩ := valuation_linear_system_bound w _ _ _ _ _ _ _ hM hn (hx 1 2 3) hR hP h_coeff_eq_9 h2
    exact ⟨h_j_bound_2 2 _ hC, hn'⟩

theorem sufficient_conditions_for_opaque_valuation_predicate {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (E N : Γ)
    (hE : 0 < E) (hN : 0 < N) (hb : ∀ i, w (b i) = N) (hep : E ≤ pair_sup D w b)
    (hbe : w (b 0 ^ 8 - b 1 ^ 8) < N ^ 8) (height_zero_one_bound : w (pairwise_wronskian D b 0 1) < E * N ^ 2)
    (h23 : w (pairwise_wronskian D b 2 3) < E * N ^ 2) (hmi : ∀ k, w (scaled_cross_difference D δ b k) < E * N ^ 3) :
    def_valuation_family_main_theorem_9 D w δ b := by
  have hnA : norm_sup w b = N := max_valuation_of_constant_tuple_eighth_power_sum_valuation_conclusion w b N hb
  have hem : term_qmmesj w b = 1 := by
    rw [term_qmmesj, hnA, hb 0, hb 1, max_self, div_self hN.ne']
  unfold def_valuation_family_main_theorem_9
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hx : ∀ i, w (swap_last_two b i) = N := by
      intro i
      fin_cases i <;> simp [swap_last_two, hb]
    rw [term_qmmesj, max_valuation_of_constant_tuple_eighth_power_sum_valuation_conclusion w _ N hx, hx 0, hx 1, max_self, div_self hN.ne']
  · rw [term_ajacic, diff_eighth_powers, hnA, div_lt_iff₀ (pow_pos hN 8), one_mul]
    exact hbe
  · refine lt_of_lt_of_le ?_ hep
    rw [cross_pair_norm, hnA, div_lt_iff₀ (pow_pos hN 2)]
    exact max_lt height_zero_one_bound h23
  · refine lt_of_lt_of_le ?_ hep
    unfold def_valuation_family_main_theorem_8
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    rw [extended_model, hnA, div_lt_iff₀ (pow_pos hN 3)]
    exact hmi k

theorem valuation_fourth_power_differences_equal_v2 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (h_num_pow_eq_one : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 +
        (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
          pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6 ∧
      S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) -
        (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) * (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3)) <
          pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7)
    (h_cubic_identity : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) -
        (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
          pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7) :
    S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
  obtain ⟨N, h_det_nonzero⟩ : ∃ N, norm_sup S.base_valuation a = N := ⟨_, rfl⟩
  obtain ⟨E, disc_formula⟩ : ∃ E, pair_sup D S.base_valuation a = E := ⟨_, rfl⟩
  rw [h_det_nonzero] at cubic_diophantine_bound_for_helper_fn hO h_num_pow_eq_one h_cubic_identity ⊢
  rw [disc_formula] at hjm h_num_pow_eq_one h_cubic_identity
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have valuation_bound_submodule_2 : N ≠ 0 := by
    rw [← cubic_diophantine_bound_for_helper_fn 0]
    simpa using hs.ne 0
  have hN : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ E * N ^ 2 := by
    intro i j
    rw [← disc_formula, pair_sup, h_det_nonzero, div_mul_cancel₀ _ (pow_ne_zero _ valuation_bound_submodule_2)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_trunc_error_bound : 0 < E := by
    have height_zero_one_bound : S.base_valuation (pairwise_wronskian D a 0 1) ≠ 0 := by simpa using hs.coprime_quadruple_derivative_nonzero 0 1 (by decide)
    refine zero_lt_iff.mpr fun hE => height_zero_one_bound (le_antisymm ?_ zero_le')
    simpa [hE] using intertwining_structured_decomposition_partition_3 0 1
  have hmi : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 a k) ≤ E * N ^ 3 := by
    intro k
    have := le_trans (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 a) (Finset.mem_univ k)) hjm
    rwa [extended_model, h_det_nonzero, div_le_iff₀ (pow_pos hN 3)] at this
  have homogeneous_ideal_mem : ∀ i, S.base_valuation (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, cubic_diophantine_bound_for_helper_fn]
  have hle : ∀ i j, S.base_valuation (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    le_trans (Valuation.map_sub _ _ _) (max_le (homogeneous_ideal_mem i).le (homogeneous_ideal_mem j).le)
  have z_sub_x_ne_zero : ∀ i j, S.base_valuation (a i ^ 4 - a j ^ 4) < N ^ 4 → S.base_valuation (a i ^ 8 - a j ^ 8) < N ^ 8 := by
    intro i j h
    have e : a i ^ 8 - a j ^ 8 = (a i ^ 4 - a j ^ 4) * (a i ^ 4 + a j ^ 4) := by ring
    have hs' : S.base_valuation (a i ^ 4 + a j ^ 4) ≤ N ^ 4 :=
      le_trans (Valuation.map_add _ _ _) (max_le (homogeneous_ideal_mem i).le (homogeneous_ideal_mem j).le)
    rw [e, map_mul, show N ^ 8 = N ^ 4 * N ^ 4 by rw [← pow_add]]
    calc _ ≤ S.base_valuation (a i ^ 4 - a j ^ 4) * N ^ 4 := mul_le_mul_of_nonneg_left hs' zero_le'
      _ < N ^ 4 * N ^ 4 := mul_lt_mul_of_pos_right h (pow_pos hN 4)
  have h4 : ∀ i j, S.base_valuation (a i ^ 8 - a j ^ 8) < N ^ 8 → S.base_valuation (a i ^ 4 - a j ^ 4) < N ^ 4 := by
    intro i j h
    refine valuation_square_difference_implies_linear S.base_valuation h2 _ _ (N ^ 4) (homogeneous_ideal_mem i).le (homogeneous_ideal_mem j).le ?_
    have e1 : ∀ x : F, (x ^ 4) ^ 2 = x ^ 8 := fun x => by ring
    rw [e1, e1, ← pow_mul]
    exact h
  have h1 : ∀ i j, S.base_valuation (a i ^ 4 - a j ^ 4) < N ^ 4 → S.base_valuation (a i - a j) < N := fun i j h =>
    valuation_fourth_power_difference_implies_linear S.base_valuation h2 _ _ N (cubic_diophantine_bound_for_helper_fn i).le (cubic_diophantine_bound_for_helper_fn j).le h
  have h_witness_16 : ¬ (S.base_valuation (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) < N ^ 4) := by
    rintro ⟨hP, hR⟩
    apply hO
    have t_pow_bound : S.base_valuation (a 3 ^ 4 - a 0 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 0 ^ 8 = -(a 0 ^ 8 - a 1 ^ 8) - (a 0 ^ 8 - a 2 ^ 8) := by
        linear_combination hs.eq
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ (z_sub_x_ne_zero 0 2 hR))
      rw [Valuation.map_neg]
      exact z_sub_x_ne_zero 0 1 hP
    have hd : ∀ i, S.base_valuation (a i - a 0) < N := by
      intro i
      fin_cases i
      · simpa using hN
      · rw [Valuation.map_sub_swap]
        exact h1 0 1 hP
      · rw [Valuation.map_sub_swap]
        exact h1 0 2 hR
      · exact h1 3 0 t_pow_bound
    intro i j
    have e : a i - a j = (a i - a 0) - (a j - a 0) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd i) (hd j))
  have dg_deg_bot_eq : ∀ k, ∃ σ : Fin 4 → Fin 4, four_permutations k a = a ∘ σ := by
    intro k
    fin_cases k
    · exact ⟨id, rfl⟩
    · exact ⟨![1, 0, 3, 2], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![2, 3, 0, 1], by funext i; fin_cases i <;> rfl⟩
    · exact ⟨![3, 2, 1, 0], by funext i; fin_cases i <;> rfl⟩
  have hI := fun k => valuation_conditional_bounds_on_differences D S.base_valuation S.δ0 (four_permutations k a) E N h_trunc_error_bound hN
    (by obtain ⟨σ, hσ⟩ := dg_deg_bot_eq k; rw [hσ]; exact fun i => cubic_diophantine_bound_for_helper_fn (σ i))
    (by obtain ⟨σ, hσ⟩ := dg_deg_bot_eq k; rw [hσ]; exact fun i j => intertwining_structured_decomposition_partition_3 (σ i) (σ j))
    (by rw [valuation_of_cyclic_shift]; exact hmi k) (h_num_pow_eq_one k).1 (h_num_pow_eq_one k).2 (h_cubic_identity k)
  have hPf : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra kernel_nonzero_3
    have hP := lt_of_le_of_ne (hle 0 1) kernel_nonzero_3
    have hR : S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
      by_contra hne'
      exact h_witness_16 ⟨hP, lt_of_le_of_ne (hle 0 2) hne'⟩
    have h23 : S.base_valuation (a 2 ^ 4 - a 3 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
      rw [e]
      exact z_sub_x_ne_zero 0 1 hP
    have h13 : S.base_valuation (a 1 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 1 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 2 ^ 4) + (-(a 0 ^ 4 - a 1 ^ 4) + (a 2 ^ 4 - a 3 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hR]
      rw [hR]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hP) h23)
    obtain ⟨q0, m0⟩ := (hI 0).1 hP hR
    obtain ⟨-, m1⟩ := (hI 1).1
      (by show S.base_valuation (a 1 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hP)
      (by show S.base_valuation (a 1 ^ 4 - a 3 ^ 4) = N ^ 4; exact h13)
    obtain ⟨pm_identity, max_val_second_pair⟩ := (hI 2).1
      (by show S.base_valuation (a 2 ^ 4 - a 3 ^ 4) < N ^ 4; exact h23)
      (by show S.base_valuation (a 2 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
    obtain ⟨-, implication_chain_2⟩ := (hI 3).1
      (by show S.base_valuation (a 3 ^ 4 - a 2 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
      (by show S.base_valuation (a 3 ^ 4 - a 1 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h13)
    rw [valuation_of_cyclic_shift] at m0 m1 max_val_second_pair implication_chain_2
    have h_pp_eq_e2 : S.base_valuation (pairwise_wronskian D a 2 3) < E * N ^ 2 := q0
    have p_inverse_properties : S.base_valuation (pairwise_wronskian D a 0 1) < E * N ^ 2 := pm_identity
    apply ho.1
    refine ⟨(0, false), ?_⟩
    have hch : permuted_b a (algebraMap K F z) (0, false) = a := rfl
    rw [hch]
    refine sufficient_conditions_for_opaque_valuation_predicate D S.base_valuation S.δ0 a E N h_trunc_error_bound hN cubic_diophantine_bound_for_helper_fn disc_formula.ge (z_sub_x_ne_zero 0 1 hP) p_inverse_properties h_pp_eq_e2 ?_
    intro k
    fin_cases k
    exacts [m0, m1, max_val_second_pair, implication_chain_2]
  have h_mem_span : S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 := by
    by_contra kernel_nonzero_3
    have hR := lt_of_le_of_ne (hle 0 2) kernel_nonzero_3
    have h31 : S.base_valuation (a 3 ^ 4 - a 1 ^ 4) < N ^ 4 := by
      apply h4
      have e : a 3 ^ 8 - a 1 ^ 8 = -(a 0 ^ 8 - a 2 ^ 8) := by linear_combination hs.eq
      rw [e, Valuation.map_neg]
      exact z_sub_x_ne_zero 0 2 hR
    have h23 : S.base_valuation (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
      have e : a 2 ^ 4 - a 3 ^ 4 =
          (a 0 ^ 4 - a 1 ^ 4) + (-(a 0 ^ 4 - a 2 ^ 4) - (a 3 ^ 4 - a 1 ^ 4)) := by ring
      rw [e, Valuation.map_add_eq_of_lt_left _ ?_, hPf]
      rw [hPf]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact hR) h31)
    obtain ⟨q0, m0⟩ := (hI 0).2 hR hPf
    obtain ⟨q_bracket_bound, m1⟩ := (hI 1).2
      (by show S.base_valuation (a 1 ^ 4 - a 3 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact h31)
      (by show S.base_valuation (a 1 ^ 4 - a 0 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact hPf)
    obtain ⟨-, max_val_second_pair⟩ := (hI 2).2
      (by show S.base_valuation (a 2 ^ 4 - a 0 ^ 4) < N ^ 4; rw [Valuation.map_sub_swap]; exact hR)
      (by show S.base_valuation (a 2 ^ 4 - a 3 ^ 4) = N ^ 4; exact h23)
    obtain ⟨-, implication_chain_2⟩ := (hI 3).2
      (by show S.base_valuation (a 3 ^ 4 - a 1 ^ 4) < N ^ 4; exact h31)
      (by show S.base_valuation (a 3 ^ 4 - a 2 ^ 4) = N ^ 4; rw [Valuation.map_sub_swap]; exact h23)
    rw [valuation_of_cyclic_shift] at m0 m1 max_val_second_pair implication_chain_2
    have hm : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 a k) < E * N ^ 3 := by
      intro k
      fin_cases k
      exacts [m0, m1, max_val_second_pair, implication_chain_2]
    have h_pp_nonneg : S.base_valuation (pairwise_wronskian D a 1 3) < E * N ^ 2 := q0
    have h_pp_nonneg_2 : S.base_valuation (pairwise_wronskian D a 0 2) < E * N ^ 2 := q_bracket_bound
    apply ho.1
    refine ⟨(1, false), ?_⟩
    have hch : permuted_b a (algebraMap K F z) (1, false) = a ∘ ![0, 2, 1, 3] := by
      funext i
      fin_cases i <;> rfl
    rw [hch]
    have hσ : ∀ x : Fin 4, (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] x) = x := by decide
    obtain ⟨-, hep⟩ := permutation_invariance_of_max_valuation_and_opaque_quantity D S.base_valuation a _ hσ
    refine sufficient_conditions_for_opaque_valuation_predicate D S.base_valuation S.δ0 _ E N h_trunc_error_bound hN (fun i => cubic_diophantine_bound_for_helper_fn _) (hep.trans disc_formula).ge
      (by show S.base_valuation (a 0 ^ 8 - a 2 ^ 8) < N ^ 8; exact z_sub_x_ne_zero 0 2 hR) h_pp_nonneg_2 h_pp_nonneg ?_
    intro k
    rw [valuation_of_specific_permutation]
    exact hm _
  exact ⟨hPf, h_mem_span⟩

theorem strict_inequality_product_valuation {x y X Y : Γ} (hx : x ≤ X) (hy : y < Y) (hX : X ≠ 0) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul' hx le_rfl) (mul_lt_mul_of_pos_left hy (zero_lt_iff.2 hX))

theorem valuation_of_max_eq_N {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) : norm_sup w c = N := by
  unfold norm_sup
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem normalized_valuation_eq_one {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (N : Γ)
    (h : ∀ i, w (c i) = N) (hN : N ≠ 0) : term_qmmesj w c = 1 := by
  unfold term_qmmesj
  rw [valuation_of_max_eq_N w c N h, h 0, h 1, max_self, div_self hN]

theorem derivation_pairwise_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hN : norm_sup w a ≠ 0) (i j : Fin 4) :
    w (pairwise_wronskian D a i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
  unfold pair_sup
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

theorem derivation_constant_leq_Y {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (Y : Γ) (hN : norm_sup w a ≠ 0)
    (h : ∀ i j, w (pairwise_wronskian D a i j) ≤ Y * norm_sup w a ^ 2) : pair_sup D w a ≤ Y := by
  unfold pair_sup
  rw [div_le_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN))]
  exact Finset.sup_le fun q _ => h q.1 q.2

theorem derivation_pairwise_bound_permuted {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a c : Fin 4 → F) (hN : norm_sup w a ≠ 0)
    (hc : ∀ i, ∃ j, c i = a j) (i j : Fin 4) :
    w (pairwise_wronskian D c i j) ≤ pair_sup D w a * norm_sup w a ^ 2 := by
  obtain ⟨i', hi⟩ := hc i
  obtain ⟨j', hj⟩ := hc j
  have e : pairwise_wronskian D c i j = pairwise_wronskian D a i' j' := by simp only [pairwise_wronskian, hi, hj]
  rw [e]
  exact derivation_pairwise_bound D w a hN i' j'

theorem is_element_of_tuple {F : Type} [Field F] (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, four_permutations k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [four_permutations, swap_last_two]

theorem derivation_of_scaled_tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a c : Fin 4 → F) (σ : Fin 4 → Fin 4) (hc : ∀ i, D (c i) = 0)
    (i j : Fin 4) :
    pairwise_wronskian D (fun k => c k * a (σ k)) i j = c i * c j * pairwise_wronskian D a (σ i) (σ j) := by
  simp only [pairwise_wronskian, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]
  ring

theorem valuation_product_bound_cubic {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hx : w x = N) (hy : w y ≤ E * N ^ 2) : w (x * y) ≤ E * N ^ 3 := by
  rw [map_mul, hx]
  calc N * w y ≤ N * (E * N ^ 2) := mul_le_mul' le_rfl hy
    _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']

theorem valuation_product_strict_bound_eighth_power_sum_valuation_conclusion {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N E : Γ)
    (hE : E ≠ 0) (hN : N ≠ 0) (hx : w x ≤ E * N ^ 2) (hy : w y < N) :
    w (x * y) < E * N ^ 3 := by
  rw [map_mul, show E * N ^ 3 = E * N ^ 2 * N by rw [mul_assoc, ← pow_succ]]
  exact strict_inequality_product_valuation hx hy (mul_ne_zero hE (pow_ne_zero 2 hN))

theorem valuation_product_unit_bound {F : Type} [Field F] (w : Valuation F Γ) (x u : F) (N : Γ)
    (hN : N ≠ 0) (hx : w x = N) (hu : w u < 1) : w (x * u) < N := by
  rw [map_mul, hx]
  calc N * w u < N * 1 := mul_lt_mul_of_pos_left hu (zero_lt_iff.2 hN)
    _ = N := mul_one N

theorem valuation_negation_bound {F : Type} [Field F] (w : Valuation F Γ) (n A : F) (T : Γ)
    (h2 : w 2 < 1) (hT : T ≠ 0) (h : w (n - A) < T) (hA : w A ≤ T) : w (-n - A) < T := by
  have e : -n - A = -(n - A) - 2 * A := by ring
  rw [e]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact h) ?_
  have h' := strict_inequality_product_valuation hA h2 hT
  rw [mul_one] at h'
  rwa [map_mul, mul_comm]

theorem simultaneous_approximation_bound_eighth_power_sum_valuation_conclusion {F : Type} [Field F] (w : Valuation F Γ) (T M : Γ) (hT : T ≠ 0)
    (hM : M ≠ 0) (n A C P R : F) (hP : w P = M) (algebra_map_injective : w (R - P) < M) (prod_in_weight_submodule : w A ≤ T)
    (h2 : w (n * R - P * A) < T * M) (h3 : w (n * P - R * C) < T * M) :
    w (n - A) < T ∧ w (n - C) < T := by
  have omega1_relation : (0 : Γ) < M := zero_lt_iff.2 hM
  have hR : w R = M := by
    have e : R = P + (R - P) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hP]; exact algebra_map_injective), hP]
  have hn : w n ≤ T := by
    have h1 : w (n * R) ≤ T * M := by
      have e : n * R = (n * R - P * A) + P * A := by ring
      rw [e]
      refine Valuation.map_add_le _ h2.le ?_
      rw [map_mul, hP, mul_comm M]
      exact mul_le_mul' prod_in_weight_submodule le_rfl
    rw [map_mul, hR] at h1
    exact (mul_le_mul_iff_of_pos_right omega1_relation).1 h1
  have aeval_homogeneous_scaling_span_integrality_transcendence : w (n * (R - P)) < T * M := by
    rw [map_mul]; exact strict_inequality_product_valuation hn algebra_map_injective hT
  constructor
  · have e : P * (n - A) = (n * R - P * A) - n * (R - P) := by ring
    have h : w (P * (n - A)) < T * M := by rw [e]; exact Valuation.map_sub_lt _ h2 aeval_homogeneous_scaling_span_integrality_transcendence
    rw [map_mul, hP, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left omega1_relation).1 h
  · have e : R * (n - C) = (n * P - R * C) + n * (R - P) := by ring
    have h : w (R * (n - C)) < T * M := by rw [e]; exact Valuation.map_add_lt _ h3 aeval_homogeneous_scaling_span_integrality_transcendence
    rw [map_mul, hR, mul_comm T M] at h
    exact (mul_lt_mul_iff_of_pos_left omega1_relation).1 h
theorem delta_zeta_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ : F)
    (h2 : w 2 < 1) (h_pow_le_pow_6 : (2 : F) ≠ 0) (hA : approximation_sequence 2 w δ) (hz : ζ ^ 8 = -1) :
    w (4 * δ ζ - ζ) < 1 := by
  have exists_lift_with_decomposition : (0 : Γ) < w 2 := zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 h_pow_le_pow_6)
  have hmul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.mul g h
  have bound_add_diophantine_approximation_bounds_7 : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := by
    intro g h; simpa only [Nat.cast_ofNat] using hA.add g h
  have hpr : w (δ 2 - 2) ≤ w 2 * w 2 := by simpa only [Nat.cast_ofNat] using hA.prime
  have hζ : w ζ = 1 := by
    have z_sub_x_ne_zero : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) z_sub_x_ne_zero
  have hι : w (ζ ^ 4) = 1 := by rw [map_pow, hζ, one_pow]
  have h_card_bound_4 : (1 + ζ ^ 4) * (1 + ζ ^ 4) = 2 * ζ ^ 4 := by linear_combination hz
  have hs : w (1 + ζ ^ 4) * w (1 + ζ ^ 4) = w 2 := by
    rw [← map_mul, h_card_bound_4, map_mul, hι, mul_one]
  have hs1 : w (1 + ζ ^ 4) ≤ 1 := Valuation.map_add_le _ (le_of_eq (map_one w)) (le_of_eq hι)
  have hs0 : w (1 + ζ ^ 4) < 1 := by
    by_contra h
    have h' : 1 ≤ w (1 + ζ ^ 4) := le_of_not_gt h
    have h'' := mul_le_mul' h' h'
    rw [one_mul, hs] at h''
    exact absurd h2 (not_lt.2 h'')
  have moller_column_decomposition : w (δ 1) ≤ w 2 := by
    have h := hmul 1 1
    rwa [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by rw [mul_one]; ring, Valuation.map_neg,
      map_one, mul_one, mul_one] at h
  have e1 := hmul (1 + ζ ^ 4) (1 + ζ ^ 4)
  rw [h_card_bound_4, hs] at e1
  have e2 := bound_add_diophantine_approximation_bounds_7 1 (ζ ^ 4)
  rw [map_one, hι, max_self, mul_one] at e2
  have ratio_bilinear_derivation_difference := hmul 2 (ζ ^ 4)
  rw [hι, mul_one] at ratio_bilinear_derivation_difference
  have key : 2 * ζ ^ 4 * (δ (ζ ^ 4) - 1) =
      (δ (2 * ζ ^ 4) - 2 * δ (ζ ^ 4) - ζ ^ 4 * δ 2) -
      (δ (2 * ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4) - (1 + ζ ^ 4) * δ (1 + ζ ^ 4)) -
      2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) - 2 * (1 + ζ ^ 4) * δ 1 +
      ζ ^ 4 * (δ 2 - 2) := by ring
  have hb : w (2 * ζ ^ 4 * (δ (ζ ^ 4) - 1)) ≤ w 2 * w 2 := by
    rw [key]
    have t2 : w (2 * (1 + ζ ^ 4) * (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4))) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ (1 + ζ ^ 4) - δ 1 - δ (ζ ^ 4)) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) e2
        _ = w 2 * w 2 := by rw [mul_one]
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (2 * (1 + ζ ^ 4) * δ 1) ≤ w 2 * w 2 := by
      rw [map_mul, map_mul]
      calc w 2 * w (1 + ζ ^ 4) * w (δ 1) ≤ w 2 * 1 * w 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hs1) moller_column_decomposition
        _ = w 2 * w 2 := by rw [mul_one]
    have norm_of_four_lt_t : w (ζ ^ 4 * (δ 2 - 2)) ≤ w 2 * w 2 := by rw [map_mul, hι, one_mul]; exact hpr
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _
      (Valuation.map_sub_le _ ratio_bilinear_derivation_difference e1) t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) norm_of_four_lt_t
  have hdi : w (δ (ζ ^ 4) - 1) ≤ w 2 := by
    rw [map_mul, map_mul, hι, mul_one] at hb
    exact (mul_le_mul_iff_of_pos_left exists_lift_with_decomposition).1 hb
  have f1 := hmul ζ ζ
  simp only [hζ, mul_one] at f1
  have f2 := hmul (ζ * ζ) (ζ * ζ)
  rw [show ζ * ζ * (ζ * ζ) = ζ ^ 4 by ring] at f2
  simp only [map_mul, hζ, mul_one] at f2
  have h_analyticity_param : w (1 - ζ ^ 4) < 1 := by
    rw [show 1 - ζ ^ 4 = 2 - (1 + ζ ^ 4) by ring]
    exact Valuation.map_sub_lt _ h2 hs0
  have graded_eigenvector_fixed : ζ ^ 3 * (4 * δ ζ - ζ) = (δ (ζ ^ 4) - 1) -
      (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) -
      2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) + (1 - ζ ^ 4) := by ring
  have hb2 : w (ζ ^ 3 * (4 * δ ζ - ζ)) < 1 := by
    rw [graded_eigenvector_fixed]
    have t1 : w (δ (ζ ^ 4) - 1) < 1 := lt_of_le_of_lt hdi h2
    have t2 : w (δ (ζ ^ 4) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ)) < 1 :=
      lt_of_le_of_lt f2 h2
    have bound_on_bind_one_pow_lie_lattice_entry_bounds : w (2 * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ)) < 1 := by
      simp only [map_mul, hζ, mul_one]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le' h2 (le_of_lt (lt_of_le_of_lt f1 h2))
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) bound_on_bind_one_pow_lie_lattice_entry_bounds) h_analyticity_param
  rwa [map_mul, map_pow, hζ, one_pow, one_mul] at hb2

theorem delta_leibniz_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hA : approximation_sequence 2 w δ) (hζ : w ζ = 1) (hx : w x ≠ 0) :
    w (4 * (δ (ζ * x) - ζ * δ x - x * δ ζ)) < w x := by
  have hm : w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ w 2 * (w ζ * w x) := by
    simpa only [Nat.cast_ofNat] using hA.mul ζ x
  rw [hζ, one_mul] at hm
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    have h := mul_le_mul' h2.le h2.le
    rwa [one_mul] at h
  rw [map_mul]
  calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
    _ = w 2 * w x := one_mul _
    _ < 1 * w x := mul_lt_mul_of_pos_right h2 (zero_lt_iff.2 hx)
    _ = w x := one_mul _

theorem expansion_index0 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0 =
      ζ ^ 2 * (-(scaled_cross_difference D δ (four_permutations 0 a) 0) - four_permutations 0 a 2 * pairwise_wronskian D (four_permutations 0 a) 1 3) -
      ζ * (pairwise_wronskian D a 1 3 * (a 2 * (4 * δ ζ - ζ)) +
        pairwise_wronskian D a 1 2 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        pairwise_wronskian D a 2 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, four_permutations, swap_last_two, pairwise_wronskian, hD]
  ring

theorem expansion_index1 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1 =
      ζ * (scaled_cross_difference D δ (four_permutations 3 a) 0 - four_permutations 3 a 2 * pairwise_wronskian D (four_permutations 3 a) 1 3) +
      pairwise_wronskian D a 0 2 * (a 1 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, four_permutations, swap_last_two, pairwise_wronskian, hD]
  ring

theorem index2_permuted_vector {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2 =
      ζ ^ 2 * (-(scaled_cross_difference D δ (four_permutations 2 a) 0) - four_permutations 2 a 2 * pairwise_wronskian D (four_permutations 2 a) 1 3) +
      ζ * (pairwise_wronskian D a 1 3 * (a 0 * (4 * δ ζ - ζ)) +
        pairwise_wronskian D a 1 0 * (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) +
        pairwise_wronskian D a 0 3 * (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ))) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, four_permutations, swap_last_two, pairwise_wronskian, hD]
  ring

theorem index3_permuted_vector {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : ∀ x, D (ζ * x) = ζ * D x) :
    scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3 =
      ζ * (scaled_cross_difference D δ (four_permutations 1 a) 0 - four_permutations 1 a 2 * pairwise_wronskian D (four_permutations 1 a) 1 3) -
      pairwise_wronskian D a 0 2 * (a 3 * (4 * δ ζ - ζ) + 4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove, four_permutations, swap_last_two, pairwise_wronskian, hD]
  ring

theorem valuation_a1_pow4_minus_a2_pow4 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (h_num_pow_eq_one : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 +
        (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
          pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6 ∧
      S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) -
        (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) * (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3)) <
          pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7)
    (h_cubic_identity : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) -
        (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
          pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7) :
    S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
  set w := S.base_valuation with hw
  set δ := S.δ0 with hδ
  set ζ : F := algebraMap K F z with h_zeta_def
  set N := norm_sup w a with card_def_x
  set E := pair_sup D w a with h_e_def
  have h2 : w 2 < 1 := by simpa only [Nat.cast_ofNat] using S.small
  have h_pow_le_pow_6 : (2 : F) ≠ 0 := by
    have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).2 two_ne_zero
    rwa [map_ofNat] at h
  have h_poly_coeff_nonneg : approximation_sequence 2 w δ := S.alpha_idempotent_on_projection
  have z_upper_bound : ζ ^ 8 = -1 := by rw [h_zeta_def, ← map_pow, hz, map_neg, map_one]
  have hζ : w ζ = 1 := by
    have z_sub_x_ne_zero : w ζ ^ 8 = 1 ^ 8 := by rw [← map_pow, z_upper_bound, Valuation.map_neg, map_one, one_pow]
    exact pow_left_injective (by norm_num) z_sub_x_ne_zero
  have aeval_ne_zero_2 : ∀ x, D (ζ * x) = ζ * D x := by
    intro x
    rw [Derivation.leibniz, h_zeta_def, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hN : N ≠ 0 := by rw [← cubic_diophantine_bound_for_helper_fn 0]; exact (Valuation.ne_zero_iff w).2 (hs.ne 0)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D a i j) ≤ E * N ^ 2 := derivation_pairwise_bound D w a hN
  have hE : E ≠ 0 := by
    intro h0
    have h := intertwining_structured_decomposition_partition_3 0 1
    rw [h0, zero_mul] at h
    exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) ((Valuation.zero_iff w).1 (le_antisymm h zero_le'))
  have hT : E * N ^ 3 ≠ 0 := mul_ne_zero hE (pow_ne_zero 3 hN)
  have h_scaled_bound_5 : E * N ^ 3 = N * (E * N ^ 2) := by rw [mul_left_comm, ← pow_succ']
  have h_kronecker_le_one : w (a 1 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, cubic_diophantine_bound_for_helper_fn 1]))
      (le_of_eq (by rw [map_pow, cubic_diophantine_bound_for_helper_fn 2]))
  by_contra kernel_nonzero_3
  have hlt : w (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := lt_of_le_of_ne h_kronecker_le_one kernel_nonzero_3
  obtain ⟨height_zero_one_bound, h_height_bound_7⟩ := valuation_fourth_power_differences_equal_v2 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX
    hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn h_num_pow_eq_one h_cubic_identity
  have n_def_eq : (0 : Γ) < N ^ 8 := zero_lt_iff.2 (pow_ne_zero _ hN)
  have hsq : w ((a 1 ^ 4 - a 2 ^ 4) ^ 2) < N ^ 8 := by
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]]
    exact pow_lt_pow_left₀ hlt zero_le' two_ne_zero
  have h_const_apply : ∀ x y : F, w x = N → w y = N → w (2 * (x ^ 4 * y ^ 4)) < N ^ 8 := by
    intro x y hx hy
    rw [map_mul, map_mul, map_pow, map_pow, hx, hy, ← pow_add]
    calc w 2 * N ^ (4 + 4) < 1 * N ^ (4 + 4) := mul_lt_mul_of_pos_right h2 n_def_eq
      _ = N ^ 8 := one_mul _
  have power_sum_bound : w (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    rw [show a 1 ^ 8 + a 2 ^ 8 = (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) by ring]
    exact Valuation.map_add_lt _ hsq (h_const_apply _ _ (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 2))
  have sum_ne_zero : w (a 0 ^ 4 - a 3 ^ 4) < N ^ 4 := by
    have e : (a 0 ^ 4 - a 3 ^ 4) ^ 2 =
        (a 1 ^ 4 - a 2 ^ 4) ^ 2 + 2 * (a 1 ^ 4 * a 2 ^ 4) - 2 * (a 0 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have h : w ((a 0 ^ 4 - a 3 ^ 4) ^ 2) < N ^ 8 := by
      rw [e]
      exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ hsq (h_const_apply _ _ (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 2)))
        (h_const_apply _ _ (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 3))
    rw [map_pow, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact lt_of_pow_lt_pow_left₀ 2 zero_le' h
  have h23 : w (a 2 ^ 4 - a 3 ^ 4) = N ^ 4 := by
    have hl : w (a 0 ^ 4 - a 3 ^ 4) < w (a 0 ^ 4 - a 2 ^ 4) := by rw [h_height_bound_7]; exact sum_ne_zero
    rw [show a 2 ^ 4 - a 3 ^ 4 = (a 0 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) by ring,
      w.map_sub_eq_of_lt_right hl, h_height_bound_7]
  have h_degree_bound_8 : ∀ ceil_t_pow : Fin 4, w (four_permutations ceil_t_pow a 0 ^ 4 - four_permutations ceil_t_pow a 1 ^ 4) = N ^ 4 := by
    intro ceil_t_pow
    fin_cases ceil_t_pow <;> simp [four_permutations, swap_last_two] <;>
      first | exact height_zero_one_bound | exact h23 | (rw [Valuation.map_sub_swap]; exact height_zero_one_bound) |
        (rw [Valuation.map_sub_swap]; exact h23)
  have h_ceil_t : ∀ ceil_t_pow : Fin 4, w ((four_permutations ceil_t_pow a 0 ^ 4 - four_permutations ceil_t_pow a 2 ^ 4) -
      (four_permutations ceil_t_pow a 0 ^ 4 - four_permutations ceil_t_pow a 1 ^ 4)) < N ^ 4 := by
    intro ceil_t_pow
    rw [show ∀ x y t : F, (x - t) - (x - y) = y - t from fun x y t => by ring]
    fin_cases ceil_t_pow <;> simp [four_permutations, swap_last_two] <;>
      first | exact hlt | exact sum_ne_zero | (rw [Valuation.map_sub_swap]; exact hlt) |
        (rw [Valuation.map_sub_swap]; exact sum_ne_zero)
  have transition_bound : ∀ ceil_t_pow i, w (four_permutations ceil_t_pow a i) = N := by
    intro ceil_t_pow i
    obtain ⟨j, hj⟩ := is_element_of_tuple a ceil_t_pow i
    rw [hj]; exact cubic_diophantine_bound_for_helper_fn j
  have ceil_t_pow_bound : ∀ ceil_t_pow i j, w (pairwise_wronskian D (four_permutations ceil_t_pow a) i j) ≤ E * N ^ 2 := fun ceil_t_pow =>
    derivation_pairwise_bound_permuted D w a (four_permutations ceil_t_pow a) hN (is_element_of_tuple a ceil_t_pow)
  have integral_sq_bound : ∀ ceil_t_pow, w (four_permutations ceil_t_pow a 2 * pairwise_wronskian D (four_permutations ceil_t_pow a) 1 3) ≤ E * N ^ 3 := fun ceil_t_pow =>
    valuation_product_bound_cubic w _ _ N E (transition_bound ceil_t_pow 2) (ceil_t_pow_bound ceil_t_pow 1 3)
  have hrel : ∀ ceil_t_pow, w (scaled_cross_difference D δ (four_permutations ceil_t_pow a) 0 - four_permutations ceil_t_pow a 2 * pairwise_wronskian D (four_permutations ceil_t_pow a) 1 3) <
      E * N ^ 3 ∧ w (scaled_cross_difference D δ (four_permutations ceil_t_pow a) 0 - four_permutations ceil_t_pow a 1 * pairwise_wronskian D (four_permutations ceil_t_pow a) 2 3) <
      E * N ^ 3 := by
    intro ceil_t_pow
    have h_weight_3 : E * N ^ 7 = E * N ^ 3 * N ^ 4 := by rw [mul_assoc, ← pow_add]
    have h2' := (h_num_pow_eq_one ceil_t_pow).2
    have h_g3_fixed := h_cubic_identity ceil_t_pow
    rw [h_weight_3] at h2' h_g3_fixed
    exact simultaneous_approximation_bound_eighth_power_sum_valuation_conclusion w (E * N ^ 3) (N ^ 4) hT (pow_ne_zero _ hN) _ _ _ _ _ (h_degree_bound_8 ceil_t_pow)
      (h_ceil_t ceil_t_pow) (integral_sq_bound ceil_t_pow) h2' h_g3_fixed
  have weight_lt_bound : w (pairwise_wronskian D a 1 2) < E * N ^ 2 := by
    obtain ⟨h_second_component_7, map_alg_ne_zero⟩ := hrel 0
    have e : a 3 * pairwise_wronskian D a 1 2 =
        (scaled_cross_difference D δ (four_permutations 0 a) 0 - four_permutations 0 a 1 * pairwise_wronskian D (four_permutations 0 a) 2 3) -
        (scaled_cross_difference D δ (four_permutations 0 a) 0 - four_permutations 0 a 2 * pairwise_wronskian D (four_permutations 0 a) 1 3) := by
      simp only [four_permutations, pairwise_wronskian, Matrix.cons_val_zero]; ring
    have h : w (a 3 * pairwise_wronskian D a 1 2) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ map_alg_ne_zero h_second_component_7
    rw [map_mul, cubic_diophantine_bound_for_helper_fn 3, h_scaled_bound_5] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have lc_zmod_bound : w (pairwise_wronskian D a 0 3) < E * N ^ 2 := by
    obtain ⟨hA1, spectrum_map_comp⟩ := hrel 1
    have e : a 2 * pairwise_wronskian D a 0 3 =
        (scaled_cross_difference D δ (four_permutations 1 a) 0 - four_permutations 1 a 1 * pairwise_wronskian D (four_permutations 1 a) 2 3) -
        (scaled_cross_difference D δ (four_permutations 1 a) 0 - four_permutations 1 a 2 * pairwise_wronskian D (four_permutations 1 a) 1 3) := by
      simp [four_permutations, pairwise_wronskian]; ring
    have h : w (a 2 * pairwise_wronskian D a 0 3) < E * N ^ 3 := by
      rw [e]; exact Valuation.map_sub_lt _ spectrum_map_comp hA1
    rw [map_mul, cubic_diophantine_bound_for_helper_fn 2, h_scaled_bound_5] at h
    exact (mul_lt_mul_iff_of_pos_left (zero_lt_iff.2 hN)).1 h
  have hu : w (4 * δ ζ - ζ) < 1 := delta_zeta_valuation_bound w δ ζ h2 h_pow_le_pow_6 h_poly_coeff_nonneg z_upper_bound
  have hr1 : w (4 * (δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ)) < N := by
    rw [← cubic_diophantine_bound_for_helper_fn 1]
    exact delta_leibniz_valuation_bound w δ ζ (a 1) h2 h_poly_coeff_nonneg hζ (by rw [cubic_diophantine_bound_for_helper_fn 1]; exact hN)
  have h_w_lt_n : w (4 * (δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ)) < N := by
    rw [← cubic_diophantine_bound_for_helper_fn 3]
    exact delta_leibniz_valuation_bound w δ ζ (a 3) h2 h_poly_coeff_nonneg hζ (by rw [cubic_diophantine_bound_for_helper_fn 3]; exact hN)
  have hau : ∀ i, w (a i * (4 * δ ζ - ζ)) < N := fun i =>
    valuation_product_unit_bound w _ _ N hN (cubic_diophantine_bound_for_helper_fn i) hu
  have char_coeff_map_range : ∀ x y : F, w x ≤ E * N ^ 2 → w y < N → w (x * y) < E * N ^ 3 :=
    fun x y => valuation_product_strict_bound_eighth_power_sum_valuation_conclusion w x y N E hE hN
  have hz2 : ∀ x : F, w (ζ ^ 2 * x) = w x := fun x => by rw [map_mul, map_pow, hζ, one_pow, one_mul]
  have coordinate_satisfies_H : ∀ x : F, w (ζ * x) = w x := fun x => by rw [map_mul, hζ, one_mul]
  have hm0 : w (scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 0) < E * N ^ 3 := by
    rw [expansion_index0 D δ a ζ aeval_ne_zero_2]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [hz2]; exact valuation_negation_bound w _ _ _ h2 hT (hrel 0).1 (integral_sq_bound 0)
    · rw [coordinate_satisfies_H]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 1 3) (hau 2))
        (char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 1 2) h_w_lt_n)) (char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 2 3) hr1)
  have hm1 : w (scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 1) < E * N ^ 3 := by
    rw [expansion_index1 D δ a ζ aeval_ne_zero_2]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [coordinate_satisfies_H]; exact (hrel 3).1
    · exact char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 0 2) (Valuation.map_add_lt _ (hau 1) hr1)
  have exponential_inverse_for_level_two : w (scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 2) < E * N ^ 3 := by
    rw [index2_permuted_vector D δ a ζ aeval_ne_zero_2]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [hz2]; exact valuation_negation_bound w _ _ _ h2 hT (hrel 2).1 (integral_sq_bound 2)
    · rw [coordinate_satisfies_H]
      exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 1 3) (hau 0))
        (char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 1 0) h_w_lt_n)) (char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 0 3) hr1)
  have m_ge_three : w (scaled_cross_difference D δ ![a 0, ζ * a 3, a 2, ζ * a 1] 3) < E * N ^ 3 := by
    rw [index3_permuted_vector D δ a ζ aeval_ne_zero_2]
    refine Valuation.map_sub_lt _ ?_ ?_
    · rw [coordinate_satisfies_H]; exact (hrel 1).1
    · exact char_coeff_map_range _ _ (intertwining_structured_decomposition_partition_3 0 2) (Valuation.map_add_lt _ (hau 3) h_w_lt_n)
  apply ho.1
  refine ⟨(2, false), ?_⟩
  have hch : permuted_b a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := rfl
  rw [hch]
  set b : Fin 4 → F := ![a 0, ζ * a 3, a 2, ζ * a 1] with b_def_3
  have h_b_le_n : ∀ i, w (b i) = N := by
    intro i
    fin_cases i <;> simp [b_def_3, coordinate_satisfies_H, cubic_diophantine_bound_for_helper_fn]
  have bound_le_t : norm_sup w b = N := valuation_of_max_eq_N w b N h_b_le_n
  have hem : term_qmmesj w b = 1 := normalized_valuation_eq_one w b N h_b_le_n hN
  have norm_sup_smooth_eq : ∀ i, w (swap_last_two b i) = N := by
    intro i
    fin_cases i <;> simp [swap_last_two, h_b_le_n]
  have h_entropy_bound_4 : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i
    fin_cases i <;> simp [h_zeta_def]
  have hc1 : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i
    fin_cases i <;> simp [hζ]
  have h_involution : ∀ i, (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) = i := by
    intro i
    fin_cases i <;> rfl
  have hbf : b =
      fun k => (![1, ζ, 1, ζ] : Fin 4 → F) k * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    rw [b_def_3]
    funext k
    fin_cases k <;> simp
  have hwb : ∀ i j, w (pairwise_wronskian D b i j) =
      w (pairwise_wronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)) := by
    intro i j
    rw [hbf, derivation_of_scaled_tuple D a _ _ h_entropy_bound_4, map_mul, map_mul, hc1, hc1, one_mul, one_mul]
  have h_lin_comb_bound : ∀ i j, w (pairwise_wronskian D b i j) ≤ pair_sup D w b * N ^ 2 := by
    intro i j
    rw [← bound_le_t]
    exact derivation_pairwise_bound D w b (by rw [bound_le_t]; exact hN) i j
  have h_sum_elim_comp : E ≤ pair_sup D w b := by
    refine derivation_constant_leq_Y D w a (pair_sup D w b) hN fun i j => ?_
    have h := h_lin_comb_bound ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j)
    rwa [hwb, h_involution, h_involution] at h
  have hnn : cross_pair_norm D w b < pair_sup D w b := by
    unfold cross_pair_norm
    rw [bound_le_t, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 2 hN)), hwb, hwb]
    have h21 : w (pairwise_wronskian D a 2 1) = w (pairwise_wronskian D a 1 2) := by
      rw [show pairwise_wronskian D a 2 1 = -pairwise_wronskian D a 1 2 by unfold pairwise_wronskian; ring, Valuation.map_neg]
    refine max_lt ?_ ?_
    · exact lt_of_lt_of_le (show w (pairwise_wronskian D a 0 3) < E * N ^ 2 from lc_zmod_bound) (mul_le_mul' h_sum_elim_comp le_rfl)
    · refine lt_of_lt_of_le ?_ (mul_le_mul' h_sum_elim_comp le_rfl)
      show w (pairwise_wronskian D a 2 1) < E * N ^ 2
      rw [h21]; exact weight_lt_bound
  have h_ratio_lt_range_2 : def_valuation_family_main_theorem_8 D w δ b < pair_sup D w b := by
    refine lt_of_lt_of_le ?_ h_sum_elim_comp
    unfold def_valuation_family_main_theorem_8
    rw [Finset.sup_lt_iff (lt_of_le_of_lt bot_le (zero_lt_iff.2 hE))]
    intro k _
    unfold extended_model
    rw [bound_le_t, div_lt_iff₀ (zero_lt_iff.2 (pow_ne_zero 3 hN))]
    fin_cases k
    · exact hm0
    · exact hm1
    · exact exponential_inverse_for_level_two
    · exact m_ge_three
  unfold def_valuation_family_main_theorem_9
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)]
  refine ⟨normalized_valuation_eq_one w (swap_last_two b) N norm_sup_smooth_eq hN, ?_, hnn, h_ratio_lt_range_2⟩
  unfold term_ajacic
  rw [bound_le_t, div_lt_one₀ n_def_eq]
  have hbe : diff_eighth_powers b = a 1 ^ 8 + a 2 ^ 8 := by
    show a 0 ^ 8 - (ζ * a 3) ^ 8 = a 1 ^ 8 + a 2 ^ 8
    rw [mul_pow, z_upper_bound]
    linear_combination hs.eq
  rw [hbe]
  exact power_sum_bound

theorem mul_lt_mul_of_le_lt {a b c d : Γ} (h1 : a ≤ b) (h2 : c < d) (hb : b ≠ 0) :
    a * c < b * d :=
  lt_of_le_of_lt (mul_le_mul' h1 (le_refl c)) (mul_lt_mul_of_pos_left h2 (zero_lt_iff.mpr hb))

theorem lt_of_mul_lt_mul_left_2 {a c d : Γ} (h : a * c < a * d) (ha : a ≠ 0) : c < d :=
  lt_of_mul_lt_mul_of_le₀ h (zero_lt_iff.mpr ha) le_rfl

theorem valuation_two_mul_small {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {y : F} {M : Γ} (hy : w y ≤ M) (hM : M ≠ 0) : w (2 * y) < M := by
  rw [map_mul]
  calc w 2 * w y < 1 * M := by
        rw [mul_comm (w 2), mul_comm 1]; exact mul_lt_mul_of_le_lt hy h2 hM
    _ = M := one_mul M

theorem valuation_X_equals_M_pow8 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {X Q y : F} {M : Γ} (hM : M ≠ 0) (hQ : w Q = M ^ 4) (hy : w y ≤ M ^ 8)
    (hX : X - Q ^ 2 = 2 * y) : w X = M ^ 8 := by
  have card_lower_bound : w (Q ^ 2) = M ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← card_lower_bound]
  apply Valuation.map_eq_of_sub_lt
  rw [hX, card_lower_bound]
  exact valuation_two_mul_small w h2 hy (pow_ne_zero _ hM)

theorem valuation_symmetric_approximation {F : Type} [Field F] (w : Valuation F Γ) {x y U V e : F}
    {M E : Γ} (hU : w U = M) (hV : w V = M) (hM : M ≠ 0)
    (hs : w (x * U - y * V) < E * M) (hx : w (x - e * V) < E) : w (y - e * U) < E := by
  have fiber_product_construction : V * (y - e * U) = U * (x - e * V) - (x * U - y * V) := by ring
  have h1 : w (U * (x - e * V)) < M * E := by
    rw [map_mul, hU]; exact mul_lt_mul_of_pos_left hx (zero_lt_iff.mpr hM)
  have h2 : w (V * (y - e * U)) < M * E := by
    rw [fiber_product_construction]; exact Valuation.map_sub_lt _ h1 (by rw [mul_comm M E]; exact hs)
  rw [map_mul, hV] at h2
  exact lt_of_mul_lt_mul_left_2 (by simpa using h2) hM

theorem valuation_negation_preserves_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x e U : F} {E : Γ} (hE : E ≠ 0) (he : w e * w U ≤ E) (hx : w (x - e * U) < E) :
    w (-x - e * U) < E := by
  have fiber_product_construction : -x - e * U = -(x - e * U) - 2 * (e * U) := by ring
  rw [fiber_product_construction]
  refine Valuation.map_sub_lt _ (by rw [Valuation.map_neg]; exact hx) ?_
  exact valuation_two_mul_small w h2 (by rw [map_mul]; exact he) hE

theorem valuation_sum_approximation {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    {x y e membership_implies_cauchy decomposition_preserved_under_polynomial_op h_pi_val_discrete : F} {E : Γ} (hE : E ≠ 0) (he : w e * w decomposition_preserved_under_polynomial_op ≤ E)
    (hx : w (x - e * (membership_implies_cauchy + decomposition_preserved_under_polynomial_op)) < E) (hy : w (y - e * (decomposition_preserved_under_polynomial_op + h_pi_val_discrete)) < E) :
    w (x + y - e * (membership_implies_cauchy + h_pi_val_discrete)) < E := by
  have fiber_product_construction : x + y - e * (membership_implies_cauchy + h_pi_val_discrete) =
      (x - e * (membership_implies_cauchy + decomposition_preserved_under_polynomial_op)) + (y - e * (decomposition_preserved_under_polynomial_op + h_pi_val_discrete)) + 2 * (e * decomposition_preserved_under_polynomial_op) := by ring
  rw [fiber_product_construction]
  exact Valuation.map_add_lt _ (Valuation.map_add_lt _ hx hy)
    (valuation_two_mul_small w h2 (by rw [map_mul]; exact he) hE)

theorem valuation_cross_ratio_bound {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1)
    (x0 x1 C0prime_lower_bound n0_cubed_le_n h_pp_nonneg h_pp_eq_e2 n : F) {N E : Γ} (hN : N ≠ 0) (hE : E ≠ 0)
    (hx0 : w x0 = N) (hx1 : w x1 = N) (hx2 : w C0prime_lower_bound = N) (hx3 : w n0_cubed_le_n = N)
    (heq : x0 ^ 8 + n0_cubed_le_n ^ 8 = x1 ^ 8 + C0prime_lower_bound ^ 8)
    (h_extra_21 : w h_pp_nonneg ≤ E * N ^ 2) (h_prime_cases : w h_pp_eq_e2 ≤ E * N ^ 2)
    (h1 : w (n * (x0 ^ 4 - C0prime_lower_bound ^ 4) - (x0 ^ 4 - x1 ^ 4) * (C0prime_lower_bound * h_pp_nonneg)) < E * N ^ 7)
    (h3 : w (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - C0prime_lower_bound ^ 4) * (x1 * h_pp_eq_e2)) < E * N ^ 7) :
    w (h_pp_nonneg / (x1 * n0_cubed_le_n) * (C0prime_lower_bound ^ 8 + n0_cubed_le_n ^ 8) - h_pp_eq_e2 / (C0prime_lower_bound * n0_cubed_le_n) * (x1 ^ 8 + n0_cubed_le_n ^ 8)) <
      E * N ^ 8 := by
  have kernel_nonzero_3 : ∀ {x : F}, w x = N → x ≠ 0 := fun hx h0 => hN (by rw [← hx, h0, map_zero])
  have h4 : ∀ {x : F}, w x = N → w (x ^ 4) = N ^ 4 := fun hx => by rw [map_pow, hx]
  have z_sub_x_ne_zero : ∀ {x : F}, w x = N → w (x ^ 8) = N ^ 8 := fun hx => by rw [map_pow, hx]
  have hm : ∀ {x y : F}, w x = N → w y = N → w (x ^ 4 * y ^ 4) = N ^ 8 := fun hx hy => by
    rw [map_mul, h4 hx, h4 hy, ← pow_add]
  have hP : w (x0 ^ 4 - x1 ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx1).le
  have hR : w (x0 ^ 4 - C0prime_lower_bound ^ 4) ≤ N ^ 4 := Valuation.map_sub_le _ (h4 hx0).le (h4 hx2).le
  have h_r_bound_le_qy : w (x0 ^ 4 * x1 ^ 4 + n0_cubed_le_n ^ 8 - x1 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx1).le (z_sub_x_ne_zero hx3).le) (z_sub_x_ne_zero hx1).le
  have h_bound_plus_kappa : w (x0 ^ 4 * C0prime_lower_bound ^ 4 + n0_cubed_le_n ^ 8 - C0prime_lower_bound ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (Valuation.map_add_le _ (hm hx0 hx2).le (z_sub_x_ne_zero hx3).le) (z_sub_x_ne_zero hx2).le
  have hA : w (C0prime_lower_bound * h_pp_nonneg) ≤ E * N ^ 3 := by
    rw [map_mul, hx2]
    calc N * w h_pp_nonneg ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_extra_21
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have hC : w (x1 * h_pp_eq_e2) ≤ E * N ^ 3 := by
    rw [map_mul, hx1]
    calc N * w h_pp_eq_e2 ≤ N * (E * N ^ 2) := mul_le_mul' (le_refl N) h_prime_cases
      _ = E * N ^ 3 := by rw [mul_left_comm, ← pow_succ']
  have morphism_evaluation_at_points : w (C0prime_lower_bound * h_pp_nonneg * (x0 ^ 4 * x1 ^ 4 + n0_cubed_le_n ^ 8 - x1 ^ 8) -
      x1 * h_pp_eq_e2 * (x0 ^ 4 * C0prime_lower_bound ^ 4 + n0_cubed_le_n ^ 8 - C0prime_lower_bound ^ 8)) ≤ E * N ^ 11 := by
    have h_block_one : E * N ^ 3 * N ^ 8 = E * N ^ 11 := by rw [mul_assoc, ← pow_add]
    apply Valuation.map_sub_le
    · rw [map_mul, ← h_block_one]; exact mul_le_mul' hA h_r_bound_le_qy
    · rw [map_mul, ← h_block_one]; exact mul_le_mul' hC h_bound_plus_kappa
  have h_block_one : N ^ 4 * (E * N ^ 7) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  have h_nonneg_7 : E * N ^ 11 ≠ 0 := mul_ne_zero hE (pow_ne_zero _ hN)
  have hX : w (C0prime_lower_bound * h_pp_nonneg * (C0prime_lower_bound ^ 8 + n0_cubed_le_n ^ 8) - x1 * h_pp_eq_e2 * (x1 ^ 8 + n0_cubed_le_n ^ 8)) < E * N ^ 11 := by
    have fiber_product_construction : C0prime_lower_bound * h_pp_nonneg * (C0prime_lower_bound ^ 8 + n0_cubed_le_n ^ 8) - x1 * h_pp_eq_e2 * (x1 ^ 8 + n0_cubed_le_n ^ 8) =
        -(x0 ^ 4 - x1 ^ 4) * (n * (x0 ^ 4 - C0prime_lower_bound ^ 4) - (x0 ^ 4 - x1 ^ 4) * (C0prime_lower_bound * h_pp_nonneg)) +
        (x0 ^ 4 - C0prime_lower_bound ^ 4) * (n * (x0 ^ 4 - x1 ^ 4) - (x0 ^ 4 - C0prime_lower_bound ^ 4) * (x1 * h_pp_eq_e2)) +
        2 * (C0prime_lower_bound * h_pp_nonneg * (x0 ^ 4 * x1 ^ 4 + n0_cubed_le_n ^ 8 - x1 ^ 8) -
          x1 * h_pp_eq_e2 * (x0 ^ 4 * C0prime_lower_bound ^ 4 + n0_cubed_le_n ^ 8 - C0prime_lower_bound ^ 8)) := by
      linear_combination (x1 * h_pp_eq_e2 - C0prime_lower_bound * h_pp_nonneg) * heq
    rw [fiber_product_construction]
    refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) (valuation_two_mul_small w h2 morphism_evaluation_at_points h_nonneg_7)
    · rw [map_mul, Valuation.map_neg, ← h_block_one]
      exact mul_lt_mul_of_le_lt hP h1 (pow_ne_zero _ hN)
    · rw [map_mul, ← h_block_one]
      exact mul_lt_mul_of_le_lt hR h3 (pow_ne_zero _ hN)
  have log_height_division_bound : (h_pp_nonneg / (x1 * n0_cubed_le_n) * (C0prime_lower_bound ^ 8 + n0_cubed_le_n ^ 8) - h_pp_eq_e2 / (C0prime_lower_bound * n0_cubed_le_n) * (x1 ^ 8 + n0_cubed_le_n ^ 8)) *
      (x1 * C0prime_lower_bound * n0_cubed_le_n) = C0prime_lower_bound * h_pp_nonneg * (C0prime_lower_bound ^ 8 + n0_cubed_le_n ^ 8) - x1 * h_pp_eq_e2 * (x1 ^ 8 + n0_cubed_le_n ^ 8) := by
    field_simp [kernel_nonzero_3 hx1, kernel_nonzero_3 hx2, kernel_nonzero_3 hx3]
  have h_decomp_5 : w (x1 * C0prime_lower_bound * n0_cubed_le_n) = N ^ 3 := by
    rw [map_mul, map_mul, hx1, hx2, hx3, pow_three, mul_assoc]
  rw [← log_height_division_bound, map_mul, h_decomp_5] at hX
  apply lt_of_mul_lt_mul_left_2 (a := N ^ 3) _ (pow_ne_zero _ hN)
  have ratio_bilinear_derivation_difference : N ^ 3 * (E * N ^ 8) = E * N ^ 11 := by rw [mul_left_comm, ← pow_add]
  rw [ratio_bilinear_derivation_difference, mul_comm (N ^ 3)]
  exact hX

theorem existence_of_approximation_element_eighth_power_sum_valuation_conclusion (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (h_num_pow_eq_one : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 +
        (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
          pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6 ∧
      S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) -
        (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) * (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3)) <
          pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7)
    (h_cubic_identity : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) -
        (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
          pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) :
    ∃ e : F, S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  set N := norm_sup S.base_valuation a with h_det_nonzero
  set E := pair_sup D S.base_valuation a with disc_formula
  have hN : N ≠ 0 := by rw [← cubic_diophantine_bound_for_helper_fn 0]; exact (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hsup : E * N ^ 2 = Finset.univ.sup fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2) := by
    have h_k_exists : E = (Finset.univ.sup fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2)) / N ^ 2 := rfl
    rw [h_k_exists]; exact div_mul_cancel₀ _ (pow_ne_zero _ hN)
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ E * N ^ 2 := fun i j => by
    rw [hsup]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hE : E ≠ 0 := by
    intro h0
    have height_zero_one_bound := intertwining_structured_decomposition_partition_3 0 1
    rw [h0, zero_mul] at height_zero_one_bound
    exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm height_zero_one_bound zero_le'))
  have h4 : ∀ i, S.base_valuation (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, cubic_diophantine_bound_for_helper_fn]
  have z_sub_x_ne_zero : ∀ i, S.base_valuation (a i ^ 8) = N ^ 8 := fun i => by rw [map_pow, cubic_diophantine_bound_for_helper_fn]
  have hm : ∀ i j, S.base_valuation (a i ^ 4 * a j ^ 4) = N ^ 8 := fun i j => by
    rw [map_mul, h4, h4, ← pow_add]
  have u_zero_one_zero : S.base_valuation (a 0 ^ 8 + a 1 ^ 8) = N ^ 8 :=
    valuation_X_equals_M_pow8 S.base_valuation h2 hN h1.1 (hm 0 1).le (by ring)
  have u_sq_le_u_cube : S.base_valuation (a 2 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    valuation_X_equals_M_pow8 S.base_valuation h2 hN h1.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 1).le (z_sub_x_ne_zero 3).le) (z_sub_x_ne_zero 1).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_kronecker_delta_9 : S.base_valuation (a 0 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    valuation_X_equals_M_pow8 S.base_valuation h2 hN h1.2.1 (hm 0 2).le (by ring)
  have h_delta_eq_5 : S.base_valuation (a 1 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    valuation_X_equals_M_pow8 S.base_valuation h2 hN h1.2.1
      (Valuation.map_sub_le _ (Valuation.map_add_le _ (hm 0 2).le (z_sub_x_ne_zero 3).le) (z_sub_x_ne_zero 2).le)
      (by linear_combination (-1 : F) * hs.eq)
  have h_u_pow_twelve : S.base_valuation (a 1 ^ 8 + a 2 ^ 8) = N ^ 8 :=
    valuation_X_equals_M_pow8 S.base_valuation h2 hN h1.2.2 (hm 1 2).le (by ring)
  have kronecker_delta_eq : S.base_valuation (a 0 ^ 8 + a 3 ^ 8) = N ^ 8 :=
    valuation_X_equals_M_pow8 S.base_valuation h2 hN h1.2.2 (hm 1 2).le (by linear_combination hs.eq)
  have hu : ∀ i j, i ≠ j → S.base_valuation (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
        | (rw [add_comm]; assumption)
  obtain ⟨L, hL⟩ : ∃ L : Fin 4 → Fin 4 → F, ∀ i j, L i j = pairwise_wronskian D a i j / (a i * a j) :=
    ⟨_, fun _ _ => rfl⟩
  have h_l_neg : ∀ i j, L j i = -L i j := fun i j => by
    rw [hL, hL]; simp only [pairwise_wronskian]; field_simp [hs.ne i, hs.ne j]; ring
  have h_comm : ∀ i j k, L i j + L j k = L i k := fun i j k => by
    rw [hL, hL, hL]; simp only [pairwise_wronskian]; field_simp [hs.ne i, hs.ne j, hs.ne k]; ring
  have h_eighth_powers_ne_zero : a 1 ^ 8 + a 3 ^ 8 ≠ 0 :=
    (Valuation.ne_zero_iff _).mp (by rw [h_delta_eq_5]; exact pow_ne_zero _ hN)
  obtain ⟨e, he⟩ : ∃ e : F, e = L 1 3 / (a 1 ^ 8 + a 3 ^ 8) := ⟨_, rfl⟩
  have h_cast_ne_zero : e * (a 1 ^ 8 + a 3 ^ 8) = L 1 3 := by rw [he]; exact div_mul_cancel₀ _ h_eighth_powers_ne_zero
  have h_integrality_lie : S.base_valuation (L 1 3) ≤ E := by
    have hp : L 1 3 * (a 1 * a 3) = pairwise_wronskian D a 1 3 := by
      rw [hL]; exact div_mul_cancel₀ _ (mul_ne_zero (hs.ne 1) (hs.ne 3))
    have hw : S.base_valuation (L 1 3) * N ^ 2 ≤ E * N ^ 2 := by
      have hq : S.base_valuation (L 1 3) * N ^ 2 = S.base_valuation (pairwise_wronskian D a 1 3) := by
        rw [← hp, map_mul, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, sq]
      rw [hq]; exact intertwining_structured_decomposition_partition_3 1 3
    by_contra hlt
    rw [not_le] at hlt
    exact absurd hw (not_le.mpr (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ hN))))
  have hle : S.base_valuation e * N ^ 8 ≤ E := by rw [← h_delta_eq_5, ← map_mul, h_cast_ne_zero]; exact h_integrality_lie
  have g_le_iterate_g : ∀ i, S.base_valuation e * S.base_valuation (a i ^ 8) ≤ E := fun i => by rw [z_sub_x_ne_zero]; exact hle
  have h_kdelta_bound : ∀ i j, i ≠ j → S.base_valuation e * S.base_valuation (a i ^ 8 + a j ^ 8) ≤ E := fun i j hij => by
    rw [hu i j hij]; exact hle
  have n_def_eq : N ^ 8 ≠ 0 := pow_ne_zero _ hN
  have h_val_int_parts_eq : S.base_valuation (L 1 3 - e * (a 1 ^ 8 + a 3 ^ 8)) < E := by
    rw [h_cast_ne_zero, sub_self, map_zero]; exact zero_lt_iff.mpr hE
  have c0 := valuation_cross_ratio_bound S.base_valuation h2 (a 0) (a 1) (a 2) (a 3) (pairwise_wronskian D a 1 3) (pairwise_wronskian D a 2 3)
    (scaled_cross_difference D S.δ0 a 0) hN hE (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) hs.eq (intertwining_structured_decomposition_partition_3 1 3) (intertwining_structured_decomposition_partition_3 2 3)
    (h_num_pow_eq_one 0).2 (h_cubic_identity 0)
  rw [← hL, ← hL] at c0
  have weight_triangle_bound : S.base_valuation (L 2 3 - e * (a 2 ^ 8 + a 3 ^ 8)) < E :=
    valuation_symmetric_approximation S.base_valuation u_sq_le_u_cube h_delta_eq_5 n_def_eq c0 h_val_int_parts_eq
  have h_w_u3_bound : S.base_valuation (L 3 2 - e * (a 3 ^ 8 + a 2 ^ 8)) < E := by
    have := valuation_negation_preserves_bound S.base_valuation h2 hE (h_kdelta_bound 2 3 (by decide)) weight_triangle_bound
    rwa [← h_l_neg, add_comm] at this
  have c1 := valuation_cross_ratio_bound S.base_valuation h2 (a 1) (a 0) (a 3) (a 2) (pairwise_wronskian D a 0 2) (pairwise_wronskian D a 3 2)
    (scaled_cross_difference D S.δ0 (four_permutations 1 a) 0) hN hE (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 3) (cubic_diophantine_bound_for_helper_fn 2)
    (by linear_combination (-1 : F) * hs.eq) (intertwining_structured_decomposition_partition_3 0 2) (intertwining_structured_decomposition_partition_3 3 2) (h_num_pow_eq_one 1).2 (h_cubic_identity 1)
  rw [← hL, ← hL, Valuation.map_sub_swap] at c1
  have trivial_bound : S.base_valuation (L 0 2 - e * (a 0 ^ 8 + a 2 ^ 8)) < E :=
    valuation_symmetric_approximation S.base_valuation h_kronecker_delta_9 (by rw [add_comm]; exact u_sq_le_u_cube) n_def_eq c1 h_w_u3_bound
  have weight_bound : S.base_valuation (L 1 2 - e * (a 1 ^ 8 + a 2 ^ 8)) < E := by
    rw [← h_comm 1 3 2]; exact valuation_sum_approximation S.base_valuation h2 hE (g_le_iterate_g 3) h_val_int_parts_eq h_w_u3_bound
  have h_w_triangle : S.base_valuation (L 2 1 - e * (a 2 ^ 8 + a 1 ^ 8)) < E := by
    have := valuation_negation_preserves_bound S.base_valuation h2 hE (h_kdelta_bound 1 2 (by decide)) weight_bound
    rwa [← h_l_neg, add_comm] at this
  have h_tr : S.base_valuation (L 0 3 - e * (a 0 ^ 8 + a 3 ^ 8)) < E := by
    rw [← h_comm 0 2 3]; exact valuation_sum_approximation S.base_valuation h2 hE (g_le_iterate_g 2) trivial_bound weight_triangle_bound
  have h_bound_35 : S.base_valuation (L 0 1 - e * (a 0 ^ 8 + a 1 ^ 8)) < E := by
    rw [← h_comm 0 2 1]; exact valuation_sum_approximation S.base_valuation h2 hE (g_le_iterate_g 2) trivial_bound h_w_triangle
  have t10 : S.base_valuation (L 1 0 - e * (a 1 ^ 8 + a 0 ^ 8)) < E := by
    have := valuation_negation_preserves_bound S.base_valuation h2 hE (h_kdelta_bound 0 1 (by decide)) h_bound_35
    rwa [← h_l_neg, add_comm] at this
  have t_ge_twenty : S.base_valuation (L 2 0 - e * (a 2 ^ 8 + a 0 ^ 8)) < E := by
    have := valuation_negation_preserves_bound S.base_valuation h2 hE (h_kdelta_bound 0 2 (by decide)) trivial_bound
    rwa [← h_l_neg, add_comm] at this
  have h_weight_bound_23 : S.base_valuation (L 3 0 - e * (a 3 ^ 8 + a 0 ^ 8)) < E := by
    have := valuation_negation_preserves_bound S.base_valuation h2 hE (h_kdelta_bound 0 3 (by decide)) h_tr
    rwa [← h_l_neg, add_comm] at this
  have weight_subadditive : S.base_valuation (L 3 1 - e * (a 3 ^ 8 + a 1 ^ 8)) < E := by
    have := valuation_negation_preserves_bound S.base_valuation h2 hE (h_kdelta_bound 1 3 (by decide)) h_val_int_parts_eq
    rwa [← h_l_neg, add_comm] at this
  have ht : ∀ i j, i ≠ j → S.base_valuation (L i j - e * (a i ^ 8 + a j ^ 8)) < E := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd rfl hij
        | assumption
  have sorted_enumeration_tail : E ≤ S.base_valuation e * N ^ 8 := by
    by_contra hlt
    rw [not_le] at hlt
    have hlt' : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        S.base_valuation (pairwise_wronskian D a q.1 q.2) < E * N ^ 2 := by
      intro q _
      by_cases hq : q.1 = q.2
      · rw [hq, pairwise_wronskian, sub_self, map_zero]
        exact zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN))
      · have h_l_exists : S.base_valuation (L q.1 q.2) < E := by
          have fiber_product_construction : L q.1 q.2 = (L q.1 q.2 - e * (a q.1 ^ 8 + a q.2 ^ 8)) +
              e * (a q.1 ^ 8 + a q.2 ^ 8) := by ring
          rw [fiber_product_construction]
          refine Valuation.map_add_lt _ (ht _ _ hq) ?_
          rw [map_mul, hu _ _ hq]; exact hlt
        have hp : pairwise_wronskian D a q.1 q.2 = L q.1 q.2 * (a q.1 * a q.2) := by
          rw [hL]; exact (div_mul_cancel₀ _ (mul_ne_zero (hs.ne _) (hs.ne _))).symm
        rw [hp, map_mul, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← sq]
        exact mul_lt_mul_of_pos_right h_l_exists (zero_lt_iff.mpr (pow_ne_zero _ hN))
    have := (Finset.sup_lt_iff (zero_lt_iff.mpr (mul_ne_zero hE (pow_ne_zero _ hN)))).mpr hlt'
    rw [← hsup] at this
    exact lt_irrefl _ this
  refine ⟨e, le_antisymm hle sorted_enumeration_tail, fun i j hij _ _ => ⟨hu i j hij, ?_⟩⟩
  rw [← hL]
  exact ht i j hij

theorem mul_lt_mul_strict_le {x y X Y : Γ} (hx : x < X) (hy : y ≤ Y) (hY : 0 < Y) :
    x * y < X * Y :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_left hy zero_le) (mul_lt_mul_of_pos_right hx hY)

theorem valuation_determines_y_from_product {F : Type} [Field F] (w : Valuation F Γ) {x y x' y' z : F}
    {N E : Γ} (hN : N ≠ 0) (h : x * y - x' * y' = z) (hx : w x = N) (hx' : w x' = N)
    (hz : w z < N * E) (hy' : w y' = E) : w y = E := by
  have e1 : x * y = x' * y' + z := by linear_combination h
  have h3 : w (x * y) = N * E := by
    rw [e1, Valuation.map_add_eq_of_lt_left _ (by rw [map_mul, hx', hy']; exact hz), map_mul,
      hx', hy']
  rw [map_mul, hx] at h3
  exact mul_left_cancel₀ hN h3

theorem valuation_sum_bound_from_difference {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x y : F}
    {B : Γ} (h : w (x - y) < B) (hy : w y ≤ B) : w (x + y) < B := by
  have e : x + y = (x - y) + 2 * y := by ring
  rw [e]
  apply Valuation.map_add_lt _ h
  rw [map_mul]
  calc w 2 * w y ≤ w 2 * B := mul_le_mul_of_nonneg_left hy zero_le
    _ < 1 * B := mul_lt_mul_of_pos_right h2 (lt_of_le_of_lt zero_le h)
    _ = B := one_mul B

theorem existence_of_approximation_element_explicit {F : Type} [Field F] (w : Valuation F Γ) (N pair_sup : Γ)
    (hN : 0 < N) (hep : 0 < pair_sup) (h2 : w 2 < 1)
    (c0 c1 c2 matrix_divisibility_implies_subspace_preservation h_eps_d_nonneg ring_hom_specialization h_weight_bound_21 product_manifold_block_decomposition matrix_auxiliary_linear_relation_existence bounded_rational_combination m0 m1 max_val_second_pair implication_chain_2 : F)
    (hc0 : w c0 < N) (hc1 : w c1 = N) (norm_inv_two_complex_le_one : w c2 = N) (hc3 : w matrix_divisibility_implies_subspace_preservation = N)
    (h_pow_bound_6 : w h_eps_d_nonneg ≤ pair_sup * N ^ 2) (h_kronecker_eq_3 : w ring_hom_specialization ≤ pair_sup * N ^ 2) (h_delta_not_lt : w h_weight_bound_21 ≤ pair_sup * N ^ 2)
    (h_q_plus_one_bound : w product_manifold_block_decomposition ≤ pair_sup * N ^ 2) (card_lower_bound : w matrix_auxiliary_linear_relation_existence ≤ pair_sup * N ^ 2) (h_quotient_prop : w bounded_rational_combination ≤ pair_sup * N ^ 2)
    (h_base_case : w h_eps_d_nonneg < pair_sup * N ^ 2 → w ring_hom_specialization < pair_sup * N ^ 2 → w h_weight_bound_21 < pair_sup * N ^ 2 →
      w product_manifold_block_decomposition < pair_sup * N ^ 2 → w matrix_auxiliary_linear_relation_existence < pair_sup * N ^ 2 → w bounded_rational_combination < pair_sup * N ^ 2 → False)
    (h_div_le_2 : c1 * matrix_auxiliary_linear_relation_existence - c2 * product_manifold_block_decomposition = c0 * h_eps_d_nonneg) (j_div_bound : c1 * bounded_rational_combination - matrix_divisibility_implies_subspace_preservation * product_manifold_block_decomposition = c0 * ring_hom_specialization)
    (h_result : c2 * bounded_rational_combination - matrix_divisibility_implies_subspace_preservation * matrix_auxiliary_linear_relation_existence = c0 * h_weight_bound_21)
    (hm0 : w m0 ≤ pair_sup * N ^ 3) (hm1 : w m1 < pair_sup * N ^ 3) (exponential_inverse_for_level_two : w max_val_second_pair < pair_sup * N ^ 3)
    (m_ge_three : w (implication_chain_2 ^ 2 + c1 * c2 * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence) < pair_sup ^ 2 * N ^ 6)
    (h_poly_range_hypotheses : w (c0 * m0) < pair_sup * N ^ 4 → w (c1 * m1) < pair_sup * N ^ 4 → w (c2 * max_val_second_pair) < pair_sup * N ^ 4 →
      w (matrix_divisibility_implies_subspace_preservation * implication_chain_2) < pair_sup * N ^ 4)
    (complexification_tensor_lift : w (c2 ^ 7 * h_eps_d_nonneg + matrix_divisibility_implies_subspace_preservation ^ 7 * ring_hom_specialization) < N ^ 7 * (pair_sup * N ^ 2))
    (hL2 : w (c1 ^ 7 * h_eps_d_nonneg + matrix_divisibility_implies_subspace_preservation ^ 7 * h_weight_bound_21) < N ^ 7 * (pair_sup * N ^ 2))
    (hU : w (c1 ^ 8 + c2 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8) < N ^ 8) :
    ∃ e : F, w e * N ^ 8 = pair_sup ∧
      w (h_eps_d_nonneg / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8)) < pair_sup ∧
      w (ring_hom_specialization / (c1 * matrix_divisibility_implies_subspace_preservation) - e * (c1 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8)) < pair_sup ∧
      w (h_weight_bound_21 / (c2 * matrix_divisibility_implies_subspace_preservation) - e * (c2 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8)) < pair_sup := by
  have valuation_bound_submodule_2 : N ≠ 0 := ne_of_gt hN
  have eval_cases : w h_eps_d_nonneg = pair_sup * N ^ 2 ∨ w ring_hom_specialization = pair_sup * N ^ 2 ∨ w h_weight_bound_21 = pair_sup * N ^ 2 ∨
      w product_manifold_block_decomposition = pair_sup * N ^ 2 ∨ w matrix_auxiliary_linear_relation_existence = pair_sup * N ^ 2 ∨ w bounded_rational_combination = pair_sup * N ^ 2 := by
    by_contra hn
    simp only [not_or] at hn
    exact h_base_case (lt_of_le_of_ne h_pow_bound_6 hn.1) (lt_of_le_of_ne h_kronecker_eq_3 hn.2.1)
      (lt_of_le_of_ne h_delta_not_lt hn.2.2.1) (lt_of_le_of_ne h_q_plus_one_bound hn.2.2.2.1)
      (lt_of_le_of_ne card_lower_bound hn.2.2.2.2.1) (lt_of_le_of_ne h_quotient_prop hn.2.2.2.2.2)
  have h_e_eq_zero : 0 < pair_sup * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ P : F, w P ≤ pair_sup * N ^ 2 → w (c0 * P) < N * (pair_sup * N ^ 2) := fun P hP => by
    rw [map_mul]; exact mul_lt_mul_strict_le hc0 hP h_e_eq_zero
  have bounded_rational_projection_from_linear_map : N * (pair_sup * N ^ 3) = pair_sup * N ^ 4 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hy_2 : w product_manifold_block_decomposition = pair_sup * N ^ 2 → w matrix_auxiliary_linear_relation_existence = pair_sup * N ^ 2 → False := by
    intro e1 e2
    have hT : w (c1 * c2 * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence) = pair_sup ^ 2 * N ^ 6 := by
      rw [map_mul, map_mul, map_mul, hc1, norm_inv_two_complex_le_one, e1, e2]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have mul_le_scaled_2 : pair_sup * N ^ 3 ≤ w implication_chain_2 := by
      by_contra hlt
      replace hlt := not_le.mp hlt
      have hsq : w (implication_chain_2 ^ 2) < pair_sup ^ 2 * N ^ 6 := by
        rw [map_pow]
        calc w implication_chain_2 ^ 2 < (pair_sup * N ^ 3) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
          _ = pair_sup ^ 2 * N ^ 6 := by rw [mul_pow, ← pow_mul]
      have e : c1 * c2 * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence = (implication_chain_2 ^ 2 + c1 * c2 * product_manifold_block_decomposition * matrix_auxiliary_linear_relation_existence) - implication_chain_2 ^ 2 := by ring
      have hh := Valuation.map_sub_lt w m_ge_three hsq
      rw [← e, hT] at hh
      exact lt_irrefl _ hh
    have h0 : w (c0 * m0) < pair_sup * N ^ 4 := by
      rw [map_mul, ← bounded_rational_projection_from_linear_map]
      exact mul_lt_mul_strict_le hc0 hm0 (mul_pos hep (pow_pos hN 3))
    have h1 : w (c1 * m1) < pair_sup * N ^ 4 := by
      rw [map_mul, hc1, ← bounded_rational_projection_from_linear_map]; exact mul_lt_mul_of_pos_left hm1 hN
    have h2' : w (c2 * max_val_second_pair) < pair_sup * N ^ 4 := by
      rw [map_mul, norm_inv_two_complex_le_one, ← bounded_rational_projection_from_linear_map]; exact mul_lt_mul_of_pos_left exponential_inverse_for_level_two hN
    have h3 := h_poly_range_hypotheses h0 h1 h2'
    rw [map_mul, hc3, ← bounded_rational_projection_from_linear_map] at h3
    exact absurd h3 (not_lt.mpr (mul_le_mul_of_nonneg_left mul_le_scaled_2 zero_le))
  have weight_bound : w product_manifold_block_decomposition = pair_sup * N ^ 2 → w matrix_auxiliary_linear_relation_existence = pair_sup * N ^ 2 :=
    valuation_determines_y_from_product w valuation_bound_submodule_2 h_div_le_2 hc1 norm_inv_two_complex_le_one (log_height_upper_bound_height_bounds_and_monotonicity _ h_pow_bound_6)
  have h_w_triangle : w matrix_auxiliary_linear_relation_existence = pair_sup * N ^ 2 → w product_manifold_block_decomposition = pair_sup * N ^ 2 :=
    valuation_determines_y_from_product w valuation_bound_submodule_2 (by linear_combination -h_div_le_2 : c2 * product_manifold_block_decomposition - c1 * matrix_auxiliary_linear_relation_existence = -(c0 * h_eps_d_nonneg))
      norm_inv_two_complex_le_one hc1 (by rw [Valuation.map_neg]; exact log_height_upper_bound_height_bounds_and_monotonicity _ h_pow_bound_6)
  have weight_subadditive : w bounded_rational_combination = pair_sup * N ^ 2 → w product_manifold_block_decomposition = pair_sup * N ^ 2 :=
    valuation_determines_y_from_product w valuation_bound_submodule_2 (by linear_combination -j_div_bound : matrix_divisibility_implies_subspace_preservation * product_manifold_block_decomposition - c1 * bounded_rational_combination = -(c0 * ring_hom_specialization))
      hc3 hc1 (by rw [Valuation.map_neg]; exact log_height_upper_bound_height_bounds_and_monotonicity _ h_kronecker_eq_3)
  have h_w_u3_bound : w bounded_rational_combination = pair_sup * N ^ 2 → w matrix_auxiliary_linear_relation_existence = pair_sup * N ^ 2 :=
    valuation_determines_y_from_product w valuation_bound_submodule_2 (by linear_combination -h_result : matrix_divisibility_implies_subspace_preservation * matrix_auxiliary_linear_relation_existence - c2 * bounded_rational_combination = -(c0 * h_weight_bound_21))
      hc3 norm_inv_two_complex_le_one (by rw [Valuation.map_neg]; exact log_height_upper_bound_height_bounds_and_monotonicity _ h_delta_not_lt)
  have field_extension_transfer : N ^ 7 ≠ 0 := pow_ne_zero 7 valuation_bound_submodule_2
  have h_weight_eq : w h_eps_d_nonneg = pair_sup * N ^ 2 := by
    rcases eval_cases with h | h | h | h | h | h
    · exact h
    · exact valuation_determines_y_from_product w field_extension_transfer (x' := matrix_divisibility_implies_subspace_preservation ^ 7) (y' := -ring_hom_specialization)
        (by ring : c2 ^ 7 * h_eps_d_nonneg - matrix_divisibility_implies_subspace_preservation ^ 7 * -ring_hom_specialization = c2 ^ 7 * h_eps_d_nonneg + matrix_divisibility_implies_subspace_preservation ^ 7 * ring_hom_specialization)
        (by rw [map_pow, norm_inv_two_complex_le_one]) (by rw [map_pow, hc3]) complexification_tensor_lift (by rw [Valuation.map_neg, h])
    · exact valuation_determines_y_from_product w field_extension_transfer (x' := matrix_divisibility_implies_subspace_preservation ^ 7) (y' := -h_weight_bound_21)
        (by ring : c1 ^ 7 * h_eps_d_nonneg - matrix_divisibility_implies_subspace_preservation ^ 7 * -h_weight_bound_21 = c1 ^ 7 * h_eps_d_nonneg + matrix_divisibility_implies_subspace_preservation ^ 7 * h_weight_bound_21)
        (by rw [map_pow, hc1]) (by rw [map_pow, hc3]) hL2 (by rw [Valuation.map_neg, h])
    · exact (hy_2 h (weight_bound h)).elim
    · exact (hy_2 (h_w_triangle h) h).elim
    · exact (hy_2 (weight_subadditive h) (h_w_u3_bound h)).elim
  have orthogonal_complement_integral_approximation : c1 ≠ 0 := fun h => valuation_bound_submodule_2 (by rw [← hc1, h, map_zero])
  have property_from_matrix_entry_bounds : c2 ≠ 0 := fun h => valuation_bound_submodule_2 (by rw [← norm_inv_two_complex_le_one, h, map_zero])
  have h_div_ne_zero : matrix_divisibility_implies_subspace_preservation ≠ 0 := fun h => valuation_bound_submodule_2 (by rw [← hc3, h, map_zero])
  obtain ⟨e, he⟩ : ∃ e, e = h_eps_d_nonneg / (c1 * c2 * matrix_divisibility_implies_subspace_preservation ^ 8) := ⟨_, rfl⟩
  have hP : h_eps_d_nonneg = e * (c1 * c2 * matrix_divisibility_implies_subspace_preservation ^ 8) := by rw [he]; field_simp
  have hwe : w e * N ^ 8 = pair_sup := by
    have hw : w e * (N ^ 8 * N ^ 2) = pair_sup * N ^ 2 := by
      rw [he, map_div₀, map_mul, map_mul, map_pow, hc1, norm_inv_two_complex_le_one, hc3, h_weight_eq]
      rw [show N ^ 8 * N ^ 2 = N * N * N ^ 8 by simp only [pow_succ, pow_zero, one_mul]; ac_rfl]
      exact div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero valuation_bound_submodule_2 valuation_bound_submodule_2) (pow_ne_zero 8 valuation_bound_submodule_2))
    rw [← mul_assoc] at hw
    exact mul_right_cancel₀ (pow_ne_zero 2 valuation_bound_submodule_2) hw
  have w_pos_4 : 0 < w e := by
    by_contra h
    have h0 : w e = 0 := le_antisymm (not_lt.mp h) zero_le
    rw [h0, zero_mul] at hwe
    exact hep.ne hwe
  have heU : w (e * (c1 ^ 8 + c2 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8)) < pair_sup := by
    rw [map_mul, ← hwe]; exact mul_lt_mul_of_pos_left hU w_pos_4
  have h2_applied : w (2 * (e * matrix_divisibility_implies_subspace_preservation ^ 8)) < pair_sup := by
    rw [map_mul, map_mul, map_pow, hc3, hwe]; exact mul_lt_of_lt_one_left hep h2
  have hR : ∀ (R c : F), w c = N → w R < N ^ 7 * (pair_sup * N ^ 2) → w (R / (c * matrix_divisibility_implies_subspace_preservation ^ 8)) < pair_sup := by
    intro R c hc hR'
    rw [map_div₀, map_mul, map_pow, hc, hc3, div_lt_iff₀ (mul_pos hN (pow_pos hN 8))]
    calc w R < N ^ 7 * (pair_sup * N ^ 2) := hR'
      _ = pair_sup * (N * N ^ 8) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine ⟨e, hwe, ?_, ?_, ?_⟩
  · rw [show h_eps_d_nonneg / (c1 * c2) - e * (c1 ^ 8 + c2 ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8)) + 2 * (e * matrix_divisibility_implies_subspace_preservation ^ 8) by rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) h2_applied
  · rw [show ring_hom_specialization / (c1 * matrix_divisibility_implies_subspace_preservation) - e * (c1 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8)) + (c2 ^ 7 * h_eps_d_nonneg + matrix_divisibility_implies_subspace_preservation ^ 7 * ring_hom_specialization) / (c1 * matrix_divisibility_implies_subspace_preservation ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ hc1 complexification_tensor_lift)
  · rw [show h_weight_bound_21 / (c2 * matrix_divisibility_implies_subspace_preservation) - e * (c2 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8) =
        -(e * (c1 ^ 8 + c2 ^ 8 + matrix_divisibility_implies_subspace_preservation ^ 8)) + (c1 ^ 7 * h_eps_d_nonneg + matrix_divisibility_implies_subspace_preservation ^ 7 * h_weight_bound_21) / (c2 * matrix_divisibility_implies_subspace_preservation ^ 8) by
        rw [hP]; field_simp; ring]
    exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (hR _ _ norm_inv_two_complex_le_one hL2)

theorem wronskian_antisymmetry {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : pairwise_wronskian D a j i = -pairwise_wronskian D a i j := by
  unfold pairwise_wronskian; ring

theorem wronskian_index_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (s j k : Fin 4) :
    a j * pairwise_wronskian D a s k - a k * pairwise_wronskian D a s j = a s * pairwise_wronskian D a j k := by
  unfold pairwise_wronskian; ring

theorem alternating_sum_vanishes {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    a 0 * scaled_cross_difference D δ a 0 - a 1 * scaled_cross_difference D δ a 1 + a 2 * scaled_cross_difference D δ a 2 - a 3 * scaled_cross_difference D δ a 3 = 0 := by
  simp [scaled_cross_difference, three_by_three_determinant_minor, Matrix.det_fin_three, Fin.succAbove]
  ring

theorem power_eighth_wronskian_alternating {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (a : Fin 4 → F) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r : Fin 4) :
    a 0 ^ 7 * pairwise_wronskian D a r 0 - a 1 ^ 7 * pairwise_wronskian D a r 1 - a 2 ^ 7 * pairwise_wronskian D a r 2 +
      a 3 ^ 7 * pairwise_wronskian D a r 3 = 0 := by
  have h := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h
  have z_sub_x_ne_zero : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
      a 2 ^ 7 * D (a 2) = 0 := by
    have h_m_bound : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h_m_bound
    linear_combination h
  unfold pairwise_wronskian
  linear_combination a r * z_sub_x_ne_zero - D (a r) * heq

theorem permuted_square_invariant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    scaled_cross_difference D δ (four_permutations k a) 0 ^ 2 = scaled_cross_difference D δ a k ^ 2 := by
  fin_cases k <;> simp [scaled_cross_difference, three_by_three_determinant_minor, four_permutations, swap_last_two, Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem permuted_tuple_surjective_forward {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, four_permutations k a i = a j := by
  fin_cases k <;> fin_cases i <;> simp [four_permutations, swap_last_two]

theorem permuted_tuple_surjective_backward {F : Type} (a : Fin 4 → F) (k i : Fin 4) :
    ∃ j, four_permutations k a j = a i := by
  fin_cases k <;> fin_cases i <;>
    first
    | (refine ⟨0, ?_⟩; simp [four_permutations, swap_last_two]; done)
    | (refine ⟨1, ?_⟩; simp [four_permutations, swap_last_two]; done)
    | (refine ⟨2, ?_⟩; simp [four_permutations, swap_last_two]; done)
    | (refine ⟨3, ?_⟩; simp [four_permutations, swap_last_two]; done)

theorem valuation_permutation_invariant_eighth_power_sum_valuation_conclusion {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (k : Fin 4) : norm_sup w (four_permutations k a) = norm_sup w a := by
  unfold norm_sup
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := permuted_tuple_surjective_forward a k i
    rw [hj]
    exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro i _
    obtain ⟨j, hj⟩ := permuted_tuple_surjective_backward a k i
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (four_permutations k a i)) (Finset.mem_univ j)

theorem alternating_sum_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (y : Fin 4 → F) (B : Γ)
    (h : y 0 - y 1 + y 2 - y 3 = 0) (k : Fin 4) (hB : ∀ j, j ≠ k → w (y j) < B) :
    w (y k) < B := by
  have h0 := hB 0
  have h1 := hB 1
  have h2 := hB 2
  have h3 := hB 3
  fin_cases k
  · show w (y 0) < B
    rw [show y 0 = y 1 - y 2 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 1) < B
    rw [show y 1 = y 0 + y 2 - y 3 by linear_combination -h]
    exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (h0 (by decide)) (h2 (by decide)))
      (h3 (by decide))
  · show w (y 2) < B
    rw [show y 2 = y 1 - y 0 + y 3 by linear_combination h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h1 (by decide)) (h0 (by decide)))
      (h3 (by decide))
  · show w (y 3) < B
    rw [show y 3 = y 0 - y 1 + y 2 by linear_combination -h]
    exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (h0 (by decide)) (h1 (by decide)))
      (h2 (by decide))

theorem permuted_valuation_strict_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (h2 : w 2 < 1) (hN : 0 < norm_sup w a) (hep : 0 < pair_sup D w a) (hk : w (a k) = norm_sup w a)
    (h : Le_one_valuation_le_one D w δ (four_permutations k a) ≤ w 2 * pair_sup D w a ^ 2) :
    w (scaled_cross_difference D δ (four_permutations k a) 0 ^ 2 + four_permutations k a 1 * four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3 *
      pairwise_wronskian D (four_permutations k a) 2 3) < pair_sup D w a ^ 2 * norm_sup w a ^ 6 := by
  have corollary_Q : four_permutations k a 0 = a k := by fin_cases k <;> simp [four_permutations, swap_last_two]
  have valuation_bound_submodule_2 : norm_sup w a ≠ 0 := hN.ne'
  unfold Le_one_valuation_le_one at h
  rw [valuation_permutation_invariant_eighth_power_sum_valuation_conclusion, if_pos (by rw [corollary_Q, hk])] at h
  unfold def_valuation_family_main_theorem_4 at h
  rw [map_div₀, map_pow, corollary_Q, hk] at h
  have h_weight_3 : norm_sup w a * norm_sup w a ^ 6 = norm_sup w a ^ 7 := by
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  calc _ = w (scaled_cross_difference D δ (four_permutations k a) 0 ^ 2 + four_permutations k a 1 * four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3 *
          pairwise_wronskian D (four_permutations k a) 2 3) / norm_sup w a ^ 7 * norm_sup w a ^ 7 :=
        (div_mul_cancel₀ _ (pow_ne_zero 7 valuation_bound_submodule_2)).symm
    _ = norm_sup w a * (w (scaled_cross_difference D δ (four_permutations k a) 0 ^ 2 + four_permutations k a 1 * four_permutations k a 2 *
          pairwise_wronskian D (four_permutations k a) 1 3 * pairwise_wronskian D (four_permutations k a) 2 3) / norm_sup w a ^ 7) * norm_sup w a ^ 6 := by
        rw [← h_weight_3]; ac_rfl
    _ ≤ w 2 * pair_sup D w a ^ 2 * norm_sup w a ^ 6 := mul_le_mul_of_nonneg_right h zero_le
    _ < pair_sup D w a ^ 2 * norm_sup w a ^ 6 := by
      rw [mul_assoc]; exact mul_lt_of_lt_one_left (mul_pos (pow_pos hep 2) (pow_pos hN 6)) h2

theorem valuation_bound_from_permuted {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4)
    (N pair_sup : Γ) (hN : 0 < N) (hep : 0 < pair_sup) (hle : ∀ i, w (a i) ≤ N)
    (intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D a i j) ≤ pair_sup * N ^ 2)
    (norm_sq_eq_x : w (scaled_cross_difference D δ (four_permutations k a) 0 ^ 2 + four_permutations k a 1 * four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3 *
      pairwise_wronskian D (four_permutations k a) 2 3) < pair_sup ^ 2 * N ^ 6)
    (aeval_homogeneous_scaling_span_integrality_transcendence : w (four_permutations k a 1) < N ∨ w (four_permutations k a 2) < N) : w (scaled_cross_difference D δ a k) < pair_sup * N ^ 3 := by
  have hb : ∀ i, w (four_permutations k a i) ≤ N := fun i => by
    obtain ⟨j, hj⟩ := permuted_tuple_surjective_forward a k i
    rw [hj]; exact hle j
  have hp : ∀ i j, w (pairwise_wronskian D (four_permutations k a) i j) ≤ pair_sup * N ^ 2 := fun i j => by
    obtain ⟨i', hi⟩ := permuted_tuple_surjective_forward a k i
    obtain ⟨j', hj⟩ := permuted_tuple_surjective_forward a k j
    unfold pairwise_wronskian; rw [hi, hj]; exact intertwining_structured_decomposition_partition_3 i' j'
  have hE : 0 < pair_sup * N ^ 2 := mul_pos hep (pow_pos hN 2)
  have h12 : w (four_permutations k a 1 * four_permutations k a 2) < N * N := by
    rw [map_mul]
    rcases aeval_homogeneous_scaling_span_integrality_transcendence with h | h
    · exact mul_lt_mul_strict_le h (hb 2) hN
    · rw [mul_comm (w _)]; exact mul_lt_mul_strict_le h (hb 1) hN
  have hT : w (four_permutations k a 1 * four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3 * pairwise_wronskian D (four_permutations k a) 2 3) <
      pair_sup ^ 2 * N ^ 6 := by
    rw [map_mul, map_mul]
    calc _ < N * N * (pair_sup * N ^ 2) * (pair_sup * N ^ 2) :=
          mul_lt_mul_strict_le (mul_lt_mul_strict_le h12 (hp 1 3) hE) (hp 2 3) hE
      _ = pair_sup ^ 2 * N ^ 6 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have hsq : w (scaled_cross_difference D δ a k ^ 2) < pair_sup ^ 2 * N ^ 6 := by
    rw [← permuted_square_invariant D δ a k,
      show scaled_cross_difference D δ (four_permutations k a) 0 ^ 2 = (scaled_cross_difference D δ (four_permutations k a) 0 ^ 2 + four_permutations k a 1 * four_permutations k a 2 *
        pairwise_wronskian D (four_permutations k a) 1 3 * pairwise_wronskian D (four_permutations k a) 2 3) - four_permutations k a 1 * four_permutations k a 2 *
        pairwise_wronskian D (four_permutations k a) 1 3 * pairwise_wronskian D (four_permutations k a) 2 3 by ring]
    exact Valuation.map_sub_lt _ norm_sq_eq_x hT
  by_contra hc
  have h' := pow_le_pow_left₀ zero_le (not_lt.mp hc) 2
  rw [map_pow] at hsq
  rw [mul_pow, ← pow_mul] at h'
  exact absurd hsq (not_lt.mpr h')

theorem power_seven_wronskian_valuation_bound {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N pair_sup : Γ) (hN : 0 < N)
    (hep : 0 < pair_sup) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (intertwining_structured_decomposition_partition_3 : ∀ i j, w (pairwise_wronskian D a i j) ≤ pair_sup * N ^ 2) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (r s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 7 * pairwise_wronskian D a r 0 + a 1 ^ 7 * pairwise_wronskian D a r 1 + a 2 ^ 7 * pairwise_wronskian D a r 2 +
      a 3 ^ 7 * pairwise_wronskian D a r 3 - a s ^ 7 * pairwise_wronskian D a r s) : w X < N ^ 7 * (pair_sup * N ^ 2) := by
  have hE : 0 < N ^ 7 * (pair_sup * N ^ 2) := mul_pos (pow_pos hN 7) (mul_pos hep (pow_pos hN 2))
  have log_height_bound : ∀ l, w (a l ^ 7 * pairwise_wronskian D a r l) ≤ N ^ 7 * (pair_sup * N ^ 2) := fun l => by
    rw [map_mul, map_pow]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le (hle l) 7) (intertwining_structured_decomposition_partition_3 r l)
  have hsum : w (a 0 ^ 7 * pairwise_wronskian D a r 0 + a 1 ^ 7 * pairwise_wronskian D a r 1 + a 2 ^ 7 * pairwise_wronskian D a r 2 +
      a 3 ^ 7 * pairwise_wronskian D a r 3) < N ^ 7 * (pair_sup * N ^ 2) := by
    rw [show a 0 ^ 7 * pairwise_wronskian D a r 0 + a 1 ^ 7 * pairwise_wronskian D a r 1 + a 2 ^ 7 * pairwise_wronskian D a r 2 +
        a 3 ^ 7 * pairwise_wronskian D a r 3 = 2 * (a 1 ^ 7 * pairwise_wronskian D a r 1 + a 2 ^ 7 * pairwise_wronskian D a r 2) by
        linear_combination power_eighth_wronskian_alternating D a heq r, map_mul]
    calc w 2 * w (a 1 ^ 7 * pairwise_wronskian D a r 1 + a 2 ^ 7 * pairwise_wronskian D a r 2) ≤
          w 2 * (N ^ 7 * (pair_sup * N ^ 2)) :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (log_height_bound 1) (log_height_bound 2)) zero_le
      _ < N ^ 7 * (pair_sup * N ^ 2) := mul_lt_of_lt_one_left hE h2
  have h_j_bound_2 : w (a s ^ 7 * pairwise_wronskian D a r s) < N ^ 7 * (pair_sup * N ^ 2) := by
    rw [map_mul, map_pow]
    exact mul_lt_mul_strict_le (pow_lt_pow_left₀ hs zero_le (by norm_num)) (intertwining_structured_decomposition_partition_3 r s)
      (mul_pos hep (pow_pos hN 2))
  rw [hX]
  exact Valuation.map_sub_lt _ hsum h_j_bound_2

theorem power_eight_sum_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : 0 < N) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (s : Fin 4) (hs : w (a s) < N) (X : F)
    (hX : X = a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 - a s ^ 8) : w X < N ^ 8 := by
  have z_sub_x_ne_zero : ∀ l, w (a l ^ 8) ≤ N ^ 8 := fun l => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle l) 8
  have hsum : w (a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8) < N ^ 8 := by
    rw [show a 0 ^ 8 + a 1 ^ 8 + a 2 ^ 8 + a 3 ^ 8 = 2 * (a 1 ^ 8 + a 2 ^ 8) by
      linear_combination heq, map_mul]
    calc w 2 * w (a 1 ^ 8 + a 2 ^ 8) ≤ w 2 * N ^ 8 :=
          mul_le_mul_of_nonneg_left (Valuation.map_add_le _ (z_sub_x_ne_zero 1) (z_sub_x_ne_zero 2)) zero_le
      _ < N ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) h2
  rw [hX]
  exact Valuation.map_sub_lt _ hsum
    (by rw [map_pow]; exact pow_lt_pow_left₀ hs zero_le (by norm_num))

theorem pairwise_eighth_power_valuation_dichotomy {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (N pair_sup : Γ) (hep : 0 < pair_sup)
    (h2 : w 2 < 1) (e : F) (hwe : w e * N ^ 8 = pair_sup) (i j k : Fin 4) (hk : w (a k) = N)
    (hU : w (a i ^ 8 + a j ^ 8 + a k ^ 8) < N ^ 8)
    (hT : w (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup) :
    (w (a i ^ 8 + a j ^ 8) = N ^ 8 ∧
      w (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup) ∧
    (w (a j ^ 8 + a i ^ 8) = N ^ 8 ∧
      w (pairwise_wronskian D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8)) < pair_sup) := by
  have truncated_lemma : w (a k ^ 8) = N ^ 8 := by rw [map_pow, hk]
  have hij : w (a i ^ 8 + a j ^ 8) = N ^ 8 := by
    rw [show a i ^ 8 + a j ^ 8 = (a i ^ 8 + a j ^ 8 + a k ^ 8) - a k ^ 8 by ring,
      Valuation.map_sub_eq_of_lt_right _ (by rw [truncated_lemma]; exact hU), truncated_lemma]
  have h2_applied : w (2 * (e * (a i ^ 8 + a j ^ 8))) < pair_sup := by
    rw [map_mul, map_mul, hij, hwe]; exact mul_lt_of_lt_one_left hep h2
  refine ⟨⟨hij, hT⟩, ⟨by rw [add_comm]; exact hij, ?_⟩⟩
  rw [show pairwise_wronskian D a j i / (a j * a i) - e * (a j ^ 8 + a i ^ 8) =
      -(pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) + -(2 * (e * (a i ^ 8 + a j ^ 8))) by
      rw [wronskian_antisymmetry]; ring]
  exact Valuation.map_add_lt _ (by rwa [Valuation.map_neg]) (by rwa [Valuation.map_neg])

theorem main_existence_eighth_power_wronskian (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (hk : ∃ k, S.base_valuation (a k) < norm_sup S.base_valuation a)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) :
    ∃ e : F, S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have hpos : ∀ x : F, x ≠ 0 → 0 < S.base_valuation x := fun x hx =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hx)
  have hle : ∀ i, S.base_valuation (a i) ≤ norm_sup S.base_valuation a := fun i =>
    Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ i)
  have hN : 0 < norm_sup S.base_valuation a := lt_of_lt_of_le (hpos _ (hs.ne 0)) (hle 0)
  obtain ⟨s, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hk
  have htop : ∀ i, i ≠ s → S.base_valuation (a i) = norm_sup S.base_valuation a := fun i hi => by
    have h := h_lift_preserves_pair i s hi
    rcases le_total (S.base_valuation (a i)) (S.base_valuation (a s)) with h' | h'
    · rw [max_eq_right h'] at h
      exact absurd h (ne_of_lt aeval_homogeneous_scaling_span_integrality_transcendence)
    · rwa [max_eq_left h'] at h
  have h_e_def : pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2) := by
    unfold pair_sup
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hN.ne')
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := fun i j => by
    rw [h_e_def]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have h_e_eq_zero : 0 < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 :=
    lt_of_lt_of_le (hpos _ (hs.coprime_quadruple_derivative_nonzero 0 1 (by decide))) (intertwining_structured_decomposition_partition_3 0 1)
  have hep : 0 < pair_sup D S.base_valuation a := zero_lt_iff.mpr fun h => by
    rw [h, zero_mul] at h_e_eq_zero
    exact lt_irrefl _ h_e_eq_zero
  have h_base_case : (∀ i j, S.base_valuation (pairwise_wronskian D a i j) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2) → False := fun h => by
    obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
    have h' := h q.1 q.2
    rw [h_e_def, hq] at h'
    exact lt_irrefl _ h'
  have hmi : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 a k) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 a) (Finset.mem_univ k)) hjm
    unfold extended_model at h
    exact (div_le_iff₀ (pow_pos hN 3)).mp h
  have h_strict_bound := fun k hk => permuted_valuation_strict_bound D S.base_valuation S.δ0 a k h2 hN hep hk (norm_sq_eq_x k)
  fin_cases s
  · have hs0 : S.base_valuation (a 0) < norm_sup S.base_valuation a := aeval_homogeneous_scaling_span_integrality_transcendence
    obtain ⟨e, hwe, h_iterate_sum_bound, approx_element_exist, approx_element⟩ := existence_of_approximation_element_explicit S.base_valuation (norm_sup S.base_valuation a)
      (pair_sup D S.base_valuation a) hN hep h2 (a 0) (a 1) (a 2) (a 3) (pairwise_wronskian D a 1 2)
      (pairwise_wronskian D a 1 3) (pairwise_wronskian D a 2 3) (pairwise_wronskian D a 0 1) (pairwise_wronskian D a 0 2)
      (pairwise_wronskian D a 0 3) (scaled_cross_difference D S.δ0 a 0) (scaled_cross_difference D S.δ0 a 1) (scaled_cross_difference D S.δ0 a 2)
      (scaled_cross_difference D S.δ0 a 3) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 3 (by decide)) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _)
      (fun h12 h13 h23 integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3 => h_base_case fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymmetry, Valuation.map_neg]; assumption)
          | (simp [pairwise_wronskian]; exact h_e_eq_zero))
      (wronskian_index_identity D a 0 1 2)
      (wronskian_index_identity D a 0 1 3)
      (wronskian_index_identity D a 0 2 3) (hmi 0)
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 1 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 1 (htop 1 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 2 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 2 (htop 2 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (by
        have h := h_strict_bound 3 (htop 3 (by decide))
        rw [permuted_square_invariant] at h
        convert h using 3
        simp [four_permutations, swap_last_two, pairwise_wronskian]
        try ring)
      (fun h0 h1 h2' => alternating_sum_valuation_bound S.base_valuation (fun k => a k * scaled_cross_difference D S.δ0 a k) _
        (alternating_sum_vanishes D S.δ0 a) 3 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 1 0 hs0 _
        (by unfold pairwise_wronskian; ring))
      (by
        have h := power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 2 0 hs0
          (a 3 ^ 7 * pairwise_wronskian D a 2 3 - a 1 ^ 7 * pairwise_wronskian D a 1 2) (by unfold pairwise_wronskian; ring)
        rw [add_comm]
        refine valuation_sum_bound_from_difference S.base_valuation h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (intertwining_structured_decomposition_partition_3 _ _))
      (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 0 hs0 _ (by ring))
    have symmetry_instance_2 := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 1 2 3
      (htop 3 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) h_iterate_sum_bound
    have h_lt_p := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 1 3 2
      (htop 2 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) approx_element_exist
    have h_linear_comb_lt := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 2 3 1
      (htop 1 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 0 hs0 _
        (by ring)) approx_element
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact symmetry_instance_2.1
      | exact symmetry_instance_2.2
      | exact h_lt_p.1
      | exact h_lt_p.2
      | exact h_linear_comb_lt.1
      | exact h_linear_comb_lt.2
  · have hs0 : S.base_valuation (a 1) < norm_sup S.base_valuation a := aeval_homogeneous_scaling_span_integrality_transcendence
    obtain ⟨e, hwe, h_iterate_sum_bound, approx_element_exist, approx_element⟩ := existence_of_approximation_element_explicit S.base_valuation (norm_sup S.base_valuation a)
      (pair_sup D S.base_valuation a) hN hep h2 (a 1) (a 0) (a 3) (a 2) (pairwise_wronskian D a 0 3)
      (pairwise_wronskian D a 0 2) (pairwise_wronskian D a 3 2) (pairwise_wronskian D a 1 0) (pairwise_wronskian D a 1 3)
      (pairwise_wronskian D a 1 2) (scaled_cross_difference D S.δ0 a 1) (scaled_cross_difference D S.δ0 a 0) (scaled_cross_difference D S.δ0 a 3)
      (scaled_cross_difference D S.δ0 a 2) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 2 (by decide)) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _)
      (fun h12 h13 h23 integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3 => h_base_case fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymmetry, Valuation.map_neg]; assumption)
          | (simp [pairwise_wronskian]; exact h_e_eq_zero))
      (wronskian_index_identity D a 1 0 3)
      (wronskian_index_identity D a 1 0 2)
      (wronskian_index_identity D a 1 3 2) (hmi 1)
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 0 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 0 (htop 0 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 3 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 3 (htop 3 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (by
        have h := h_strict_bound 2 (htop 2 (by decide))
        rw [permuted_square_invariant] at h
        convert h using 3
        simp [four_permutations, swap_last_two, pairwise_wronskian]
        try ring)
      (fun h0 h1 h2' => alternating_sum_valuation_bound S.base_valuation (fun k => a k * scaled_cross_difference D S.δ0 a k) _
        (alternating_sum_vanishes D S.δ0 a) 2 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 0 1 hs0 _
        (by unfold pairwise_wronskian; ring))
      (by
        have h := power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 3 1 hs0
          (a 2 ^ 7 * pairwise_wronskian D a 3 2 - a 0 ^ 7 * pairwise_wronskian D a 0 3) (by unfold pairwise_wronskian; ring)
        rw [add_comm]
        refine valuation_sum_bound_from_difference S.base_valuation h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (intertwining_structured_decomposition_partition_3 _ _))
      (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 1 hs0 _ (by ring))
    have symmetry_instance_2 := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 0 3 2
      (htop 2 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) h_iterate_sum_bound
    have h_lt_p := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 0 2 3
      (htop 3 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) approx_element_exist
    have h_linear_comb_lt := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 3 2 0
      (htop 0 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 1 hs0 _
        (by ring)) approx_element
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact symmetry_instance_2.1
      | exact symmetry_instance_2.2
      | exact h_lt_p.1
      | exact h_lt_p.2
      | exact h_linear_comb_lt.1
      | exact h_linear_comb_lt.2
  · have hs0 : S.base_valuation (a 2) < norm_sup S.base_valuation a := aeval_homogeneous_scaling_span_integrality_transcendence
    obtain ⟨e, hwe, h_iterate_sum_bound, approx_element_exist, approx_element⟩ := existence_of_approximation_element_explicit S.base_valuation (norm_sup S.base_valuation a)
      (pair_sup D S.base_valuation a) hN hep h2 (a 2) (a 0) (a 3) (a 1) (pairwise_wronskian D a 0 3)
      (pairwise_wronskian D a 0 1) (pairwise_wronskian D a 3 1) (pairwise_wronskian D a 2 0) (pairwise_wronskian D a 2 3)
      (pairwise_wronskian D a 2 1) (scaled_cross_difference D S.δ0 a 2) (scaled_cross_difference D S.δ0 a 0) (scaled_cross_difference D S.δ0 a 3)
      (scaled_cross_difference D S.δ0 a 1) hs0 (htop 0 (by decide)) (htop 3 (by decide))
      (htop 1 (by decide)) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _)
      (fun h12 h13 h23 integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3 => h_base_case fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymmetry, Valuation.map_neg]; assumption)
          | (simp [pairwise_wronskian]; exact h_e_eq_zero))
      (wronskian_index_identity D a 2 0 3)
      (wronskian_index_identity D a 2 0 1)
      (wronskian_index_identity D a 2 3 1) (hmi 2)
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 0 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 0 (htop 0 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 3 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 3 (htop 3 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (by
        have h := h_strict_bound 1 (htop 1 (by decide))
        rw [permuted_square_invariant] at h
        convert h using 3
        simp [four_permutations, swap_last_two, pairwise_wronskian]
        try ring)
      (fun h0 h1 h2' => alternating_sum_valuation_bound S.base_valuation (fun k => a k * scaled_cross_difference D S.δ0 a k) _
        (alternating_sum_vanishes D S.δ0 a) 1 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 0 2 hs0 _
        (by unfold pairwise_wronskian; ring))
      (by
        have h := power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 3 2 hs0
          (a 1 ^ 7 * pairwise_wronskian D a 3 1 - a 0 ^ 7 * pairwise_wronskian D a 0 3) (by unfold pairwise_wronskian; ring)
        rw [add_comm]
        refine valuation_sum_bound_from_difference S.base_valuation h2 h ?_
        rw [map_mul, map_pow, htop 0 (by decide)]
        exact mul_le_mul' le_rfl (intertwining_structured_decomposition_partition_3 _ _))
      (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 2 hs0 _ (by ring))
    have symmetry_instance_2 := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 0 3 1
      (htop 1 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) h_iterate_sum_bound
    have h_lt_p := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 0 1 3
      (htop 3 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) approx_element_exist
    have h_linear_comb_lt := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 3 1 0
      (htop 0 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 2 hs0 _
        (by ring)) approx_element
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact symmetry_instance_2.1
      | exact symmetry_instance_2.2
      | exact h_lt_p.1
      | exact h_lt_p.2
      | exact h_linear_comb_lt.1
      | exact h_linear_comb_lt.2
  · have hs0 : S.base_valuation (a 3) < norm_sup S.base_valuation a := aeval_homogeneous_scaling_span_integrality_transcendence
    obtain ⟨e, hwe, h_iterate_sum_bound, approx_element_exist, approx_element⟩ := existence_of_approximation_element_explicit S.base_valuation (norm_sup S.base_valuation a)
      (pair_sup D S.base_valuation a) hN hep h2 (a 3) (a 1) (a 2) (a 0) (pairwise_wronskian D a 1 2)
      (pairwise_wronskian D a 1 0) (pairwise_wronskian D a 2 0) (pairwise_wronskian D a 3 1) (pairwise_wronskian D a 3 2)
      (pairwise_wronskian D a 3 0) (scaled_cross_difference D S.δ0 a 3) (scaled_cross_difference D S.δ0 a 1) (scaled_cross_difference D S.δ0 a 2)
      (scaled_cross_difference D S.δ0 a 0) hs0 (htop 1 (by decide)) (htop 2 (by decide))
      (htop 0 (by decide)) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _) (intertwining_structured_decomposition_partition_3 _ _)
      (fun h12 h13 h23 integral_valued_implies_bounded_denominator norm_inv_two_rat_le_one hq3 => h_base_case fun i j => by
        fin_cases i <;> fin_cases j <;>
          first
          | assumption
          | (rw [wronskian_antisymmetry, Valuation.map_neg]; assumption)
          | (simp [pairwise_wronskian]; exact h_e_eq_zero))
      (wronskian_index_identity D a 3 1 2)
      (wronskian_index_identity D a 3 1 0)
      (wronskian_index_identity D a 3 2 0) (hmi 3)
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 1 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 1 (htop 1 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (valuation_bound_from_permuted D S.base_valuation S.δ0 a 2 _ _ hN hep hle intertwining_structured_decomposition_partition_3
        (h_strict_bound 2 (htop 2 (by decide))) (by simp [four_permutations, swap_last_two, hs0]))
      (by
        have h := h_strict_bound 0 (htop 0 (by decide))
        rw [permuted_square_invariant] at h
        convert h using 3
        simp [four_permutations, swap_last_two, pairwise_wronskian]
        try ring)
      (fun h0 h1 h2' => alternating_sum_valuation_bound S.base_valuation (fun k => a k * scaled_cross_difference D S.δ0 a k) _
        (alternating_sum_vanishes D S.δ0 a) 0 (by
          intro j hj
          fin_cases j <;> first | exact absurd rfl hj | assumption))
      (power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 1 3 hs0 _
        (by unfold pairwise_wronskian; ring))
      (by
        have h := power_seven_wronskian_valuation_bound D S.base_valuation a _ _ hN hep h2 hle intertwining_structured_decomposition_partition_3 hs.eq 2 3 hs0
          (a 0 ^ 7 * pairwise_wronskian D a 2 0 - a 1 ^ 7 * pairwise_wronskian D a 1 2) (by unfold pairwise_wronskian; ring)
        rw [add_comm]
        refine valuation_sum_bound_from_difference S.base_valuation h2 h ?_
        rw [map_mul, map_pow, htop 1 (by decide)]
        exact mul_le_mul' le_rfl (intertwining_structured_decomposition_partition_3 _ _))
      (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 3 hs0 _ (by ring))
    have symmetry_instance_2 := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 1 2 0
      (htop 0 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) h_iterate_sum_bound
    have h_lt_p := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 1 0 2
      (htop 2 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) approx_element_exist
    have h_linear_comb_lt := pairwise_eighth_power_valuation_dichotomy D S.base_valuation a _ _ hep h2 e hwe 2 0 1
      (htop 1 (by decide)) (power_eight_sum_valuation_bound S.base_valuation a _ hN h2 hle hs.eq 3 hs0 _
        (by ring)) approx_element
    refine ⟨e, hwe, ?_⟩
    intro i j hij hi hj
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | exact absurd hi (ne_of_lt hs0)
      | exact absurd hj (ne_of_lt hs0)
      | exact symmetry_instance_2.1
      | exact symmetry_instance_2.2
      | exact h_lt_p.1
      | exact h_lt_p.2
      | exact h_linear_comb_lt.1
      | exact h_linear_comb_lt.2

theorem gamma_order_from {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem valuation_strictly_monotone {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hgh : S.base_valuation g < S.base_valuation h) : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
  have hg0 : S.base_valuation g ≠ 0 := by simpa using hg
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := by simpa using hh
  rcases lt_trichotomy (log_cubed_bound (S.base_valuation g)) (log_cubed_bound (S.base_valuation h)) with hl | hl | hl
  · exact hl
  · exact absurd (gamma_injective_on_components hg0 height_bound_with_discriminant_height_and_lattice_definitions hl (by rw [S.valuation_int_zero, S.valuation_int_zero])) (ne_of_lt hgh)
  · exact absurd (gamma_order_from height_bound_with_discriminant_height_and_lattice_definitions hg0 hl) (not_lt_of_gt hgh)

theorem valuation_perturbation_invariance {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g g' : F} (h : S.base_valuation (g' - g) < S.base_valuation g)
    (d : S.Dir) : S.w d g' = S.w d g := by
  by_cases h0 : g' - g = 0
  · rw [sub_eq_zero.mp h0]
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero h
  have hl := valuation_strictly_monotone S h0 hg h
  have hlt : S.w d (g' - g) < S.w d g :=
    gamma_order_from (by simpa using h0) (by simpa using hg)
      (by rw [S.size, S.size]; exact hl)
  have e : g' = g + (g' - g) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ hlt]

theorem valuation_directional_strictly_monotone {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hgh : S.base_valuation g < S.base_valuation h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact not_lt_zero hgh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr (by simpa using hh)
  exact gamma_order_from (by simpa using hg) (by simpa using hh)
    (by rw [S.size, S.size]; exact valuation_strictly_monotone S hg hh hgh)

theorem valuation_of_two_less_than_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have hs : S.base_valuation 2 < S.base_valuation 1 := by
    have := S.small
    rw [map_one]
    exact_mod_cast this
  have := valuation_directional_strictly_monotone S hs d
  rwa [map_one] at this


theorem eighth_power_sum_directional_equality {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (e : F)
    (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (i j : Fin 4) (hij : i ≠ j) (hi : S.base_valuation (a i) = norm_sup S.base_valuation a) (hj : S.base_valuation (a j) = norm_sup S.base_valuation a)
    (d : S.Dir) : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (pairwise_wronskian D a i j / (a i * a j)) := by
  obtain ⟨hu, hl⟩ := he.2 i j hij hi hj
  refine (valuation_perturbation_invariance S ?_ d).symm
  rw [map_mul, hu, he.1]
  exact hl

theorem transformed_element_valuation_bounds (h_module_ext : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (q : Fin 3 × Bool)
    (hq : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) :
    def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ≤ X ^ 2 ∧
      conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) ≤ S.w d 2 * X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h := (h_module_ext K F D (S.w d) (S.δ d) a _ (valuation_of_two_less_than_one S d) (S.ap d) hz' hs q).2 hq
  rw [← h.1, ← h.2.1]
  exact ⟨ht.1.2.2.2 d, ht.2.2.2 d⟩

theorem valuation_multiplicative_additive {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    valuation_int_part (γ * γ') = valuation_int_part γ + valuation_int_part γ' ∧ log_cubed_bound (γ * γ') = log_cubed_bound γ + log_cubed_bound γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  rw [← WithZero.coe_mul]
  simp only [log_cubed_bound, valuation_int_part, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul,
    ofLex_add, Prod.fst_add, Prod.snd_add]
  exact ⟨by ring, trivial⟩

theorem valuation_order_comparison_eighth_power_sum_valuation_conclusion {γ X : Γ} (h : γ ≠ 0) (hX : X ≠ 0) (hl : log_cubed_bound γ = log_cubed_bound X)
    (specialized_chart_implication : valuation_int_part X = 0) (h0 : 0 ≤ valuation_int_part γ) : γ ≤ X :=
  (gamma_order_anti_lex h hX hl).mpr (by omega)

theorem valuation_of_root_of_minus_one_eighth_power_sum_valuation_conclusion {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (hz : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)

theorem sup_invariant_under_permutation_eighth_power_sum_valuation_conclusion {ι : Type} [Fintype ι] (f g : ι → Γ) (τ : ι ≃ ι)
    (h : ∀ i, f i = g (τ i)) : Finset.univ.sup f = Finset.univ.sup g := by
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (h i).symm ▸ Finset.le_sup (f := g) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    rw [← τ.apply_symm_apply j, ← h]
    exact Finset.le_sup (f := f) (Finset.mem_univ _)

theorem valuation_invariant_under_unit_scaling_permutation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (σ : Equiv.Perm (Fin 4))
    (c : Fin 4 → K) (hc : ∀ i, w (algebraMap K F (c i)) = 1)
    (hb : ∀ i, b i = algebraMap K F (c i) * a (σ i)) :
    norm_sup w b = norm_sup w a ∧ pair_sup D w b = pair_sup D w a := by
  have boolean_component_weight : ∀ i, w (b i) = w (a (σ i)) := fun i => by rw [hb, map_mul, hc, one_mul]
  have hp : ∀ i j, w (pairwise_wronskian D b i j) = w (pairwise_wronskian D a (σ i) (σ j)) := by
    intro i j
    have e : pairwise_wronskian D b i j =
        algebraMap K F (c i) * algebraMap K F (c j) * pairwise_wronskian D a (σ i) (σ j) := by
      simp only [pairwise_wronskian, hb, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, hc, hc, one_mul, one_mul]
  have hN : norm_sup w b = norm_sup w a := sup_invariant_under_permutation_eighth_power_sum_valuation_conclusion _ _ σ boolean_component_weight
  refine ⟨hN, ?_⟩
  unfold pair_sup
  rw [hN, sup_invariant_under_permutation_eighth_power_sum_valuation_conclusion (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D b q.1 q.2))
    (fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2)) (σ.prodCongr σ) fun q => hp q.1 q.2]

theorem transformed_element_decomposition {K F : Type} [Field K] [Field F] [Algebra K F] (a : Fin 4 → F)
    (z : K) (q : Fin 3 × Bool) :
    ∃ (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → K), (∀ i, c i = 1 ∨ c i = z) ∧
      ∀ i, permuted_b a (algebraMap K F z) q i = algebraMap K F (c i) * a (σ i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · exact ⟨1, fun _ => 1, fun _ => Or.inl rfl, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨Equiv.swap 1 2, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, Equiv.swap_apply_of_ne_of_ne]⟩
  · exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, fun _ => 1, fun _ => Or.inl rfl,
      fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩, ![1, z, 1, z],
      fun i => by fin_cases i <;> simp, fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩

theorem valuation_invariant_under_transform {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    norm_sup w (permuted_b a (algebraMap K F z) q) = norm_sup w a ∧ pair_sup D w (permuted_b a (algebraMap K F z) q) = pair_sup D w a := by
  obtain ⟨σ, c, hc, hb⟩ := transformed_element_decomposition a z q
  have hu : w (algebraMap K F z) = 1 :=
    valuation_of_root_of_minus_one_eighth_power_sum_valuation_conclusion w (by rw [← map_pow, hz, map_neg, map_one])
  refine valuation_invariant_under_unit_scaling_permutation D w a _ σ c (fun i => ?_) hb
  rcases hc i with h | h <;> rw [h]
  · rw [map_one, map_one]
  · exact hu

theorem product_fourth_powers_bound {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (a : Fin 4 → F) (i j : Fin 4) :
    S.base_valuation (a i ^ 4 * a j ^ 4) ≤ norm_sup S.base_valuation a ^ 8 := by
  have hi : S.base_valuation (a i) ≤ norm_sup S.base_valuation a :=
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ i)
  have hj : S.base_valuation (a j) ≤ norm_sup S.base_valuation a :=
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ j)
  rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul' (pow_le_pow_left' hi 4) (pow_le_pow_left' hj 4)

theorem small_correction_directional_equality {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (x y c : F) (hN : norm_sup S.base_valuation a ≠ 0)
    (hy : S.base_valuation y = norm_sup S.base_valuation a ^ 8) (hc : S.base_valuation c ≤ norm_sup S.base_valuation a ^ 8) (hxy : x - y = 2 * c)
    (d : S.Dir) : S.w d x = S.w d y := by
  refine valuation_perturbation_invariance S ?_ d
  have h2 : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < norm_sup S.base_valuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  rw [hxy, hy, map_mul]
  calc S.base_valuation 2 * S.base_valuation c ≤ S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 := mul_le_mul' le_rfl hc
    _ < norm_sup S.base_valuation a ^ 8 := mul_lt_of_lt_one_left hpos h2

theorem eighth_power_sum_equals_fourth_power_square {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : norm_sup S.base_valuation a ≠ 0) (hP : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = norm_sup S.base_valuation a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact small_correction_directional_equality S a _ _ _ hN hy (product_fourth_powers_bound S a 0 1) (by ring) d
  · exact small_correction_directional_equality S a _ _ (a 2 ^ 4 * a 2 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 1 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (product_fourth_powers_bound S a 2 2)
        (product_fourth_powers_bound S a 0 0)) (product_fourth_powers_bound S a 0 1))
      (by linear_combination heq) d

theorem valuation_eighth_power_sum_pair_02 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : norm_sup S.base_valuation a ≠ 0) (hR : S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) (i j : Fin 4)
    (hij : i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.base_valuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = norm_sup S.base_valuation a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact small_correction_directional_equality S a _ _ _ hN hy (product_fourth_powers_bound S a 0 2) (by ring) d
  · exact small_correction_directional_equality S a _ _ (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4)
      hN hy (Valuation.map_add_le _ (Valuation.map_sub_le _ (product_fourth_powers_bound S a 1 1)
        (product_fourth_powers_bound S a 0 0)) (product_fourth_powers_bound S a 0 2))
      (by linear_combination heq) d

theorem valuation_eighth_power_sum_pair_12 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : norm_sup S.base_valuation a ≠ 0) (hQ : S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) (i j : Fin 4)
    (hij : i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) (d : S.Dir) :
    S.w d (a i ^ 8 + a j ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.base_valuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = norm_sup S.base_valuation a ^ 8 := by rw [map_pow, hQ, ← pow_mul]
  rw [← map_pow]
  rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact small_correction_directional_equality S a _ _ _ hN hy (product_fourth_powers_bound S a 1 2) (by ring) d
  · exact small_correction_directional_equality S a _ _ (a 1 ^ 4 * a 2 ^ 4) hN hy (product_fourth_powers_bound S a 1 2)
      (by linear_combination heq) d

theorem valuation_product_bound_conjunction {F : Type} [Field F] (w : Valuation F Γ)
    (e P R Q L1 L2 pade_approximation_main independent_set_extension_defect_element derivation_integrality valuation_integrality_bounds_2 : F) (h1 : w (e * independent_set_extension_defect_element) = w L1) (h2 : w (e * derivation_integrality) = w L2)
    (h3 : w (e * valuation_integrality_bounds_2) = w pade_approximation_main) (extension_defect : w independent_set_extension_defect_element = w P ^ 2) (threshold_bound_indexing_construction : w derivation_integrality = w R ^ 2)
    (h_cubic : w valuation_integrality_bounds_2 = w Q ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ^ 2 = w L1 ^ 2 * w L2 * w pade_approximation_main ∧
      w (e ^ 2 * P * R ^ 2 * Q) ^ 2 = w L1 * w L2 ^ 2 * w pade_approximation_main := by
  rw [← h1, ← h2, ← h3]
  simp only [map_mul, extension_defect, threshold_bound_indexing_construction, h_cubic, pow_succ, pow_zero, one_mul]
  constructor <;> ac_rfl

theorem valuation_main_bound_from_differences {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : norm_sup S.base_valuation a ≠ 0) (X : Γ)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (i j k l m n : Fin 4) (hij : i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3)
    (exists_compatible_beta : k = 0 ∧ l = 2 ∨ k = 1 ∧ l = 3) (hmn : m = 1 ∧ n = 2 ∨ m = 0 ∧ n = 3)
    (hi : S.base_valuation (a i) = norm_sup S.base_valuation a) (hj : S.base_valuation (a j) = norm_sup S.base_valuation a)
    (hk : S.base_valuation (a k) = norm_sup S.base_valuation a) (hl : S.base_valuation (a l) = norm_sup S.base_valuation a)
    (hm : S.base_valuation (a m) = norm_sup S.base_valuation a) (hn : S.base_valuation (a n) = norm_sup S.base_valuation a)
    (hG : S.w d (pairwise_wronskian D a i j / (a i * a j)) ^ 2 * S.w d (pairwise_wronskian D a k l / (a k * a l)) *
      S.w d (pairwise_wronskian D a m n / (a m * a n)) ≤ X ^ 2)
    (hG' : S.w d (pairwise_wronskian D a i j / (a i * a j)) * S.w d (pairwise_wronskian D a k l / (a k * a l)) ^ 2 *
      S.w d (pairwise_wronskian D a m n / (a m * a n)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have h_ne_indices : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_2 : k ≠ l := by rcases exists_compatible_beta with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have m_ne_n : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  obtain ⟨s1, s2⟩ := valuation_product_bound_conjunction (S.w d) e _ _ _ _ _ _ _ _ _
    (eighth_power_sum_directional_equality S a e he i j h_ne_indices hi hj d)
    (eighth_power_sum_directional_equality S a e he k l h_ne_2 hk hl d)
    (eighth_power_sum_directional_equality S a e he m n m_ne_n hm hn d)
    (eighth_power_sum_equals_fourth_power_square S a heq hN h1.1 i j hij d)
    (valuation_eighth_power_sum_pair_02 S a heq hN h1.2.1 k l exists_compatible_beta d)
    (valuation_eighth_power_sum_pair_12 S a heq hN h1.2.2 m n hmn d)
  exact ⟨(pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s1 ▸ hG),
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (s2 ▸ hG')⟩

theorem max_valuation_pair_existence {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (w (a i)) (w (a j)) = norm_sup w a) :
    (∃ i j : Fin 4, (i = 0 ∧ j = 1 ∨ i = 2 ∧ j = 3) ∧ w (a i) = norm_sup w a ∧ w (a j) = norm_sup w a) ∧
    (∃ i j : Fin 4, (i = 0 ∧ j = 2 ∨ i = 1 ∧ j = 3) ∧ w (a i) = norm_sup w a ∧ w (a j) = norm_sup w a) ∧
    (∃ i j : Fin 4, (i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3) ∧ w (a i) = norm_sup w a ∧ w (a j) = norm_sup w a) := by
  have t : ∀ i j : Fin 4, i ≠ j → w (a i) = norm_sup w a ∨ w (a j) = norm_sup w a := fun i j h => by
    rcases max_choice (w (a i)) (w (a j)) with e | e <;> rw [h_lift_preserves_pair i j h] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  have h_bound_35 := t 0 1 (by decide)
  have trivial_bound := t 0 2 (by decide)
  have h_tr := t 0 3 (by decide)
  have weight_bound := t 1 2 (by decide)
  have h_val_int_parts_eq := t 1 3 (by decide)
  have weight_triangle_bound := t 2 3 (by decide)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : w (a 0) = norm_sup w a
    · by_cases h1 : w (a 1) = norm_sup w a
      · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, h0, h1⟩
      · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, weight_bound.resolve_left h1, h_val_int_parts_eq.resolve_left h1⟩
    · exact ⟨2, 3, Or.inr ⟨rfl, rfl⟩, trivial_bound.resolve_left h0, h_tr.resolve_left h0⟩
  · by_cases h0 : w (a 0) = norm_sup w a
    · by_cases h2 : w (a 2) = norm_sup w a
      · exact ⟨0, 2, Or.inl ⟨rfl, rfl⟩, h0, h2⟩
      · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, weight_bound.resolve_right h2, weight_triangle_bound.resolve_left h2⟩
    · exact ⟨1, 3, Or.inr ⟨rfl, rfl⟩, h_bound_35.resolve_left h0, h_tr.resolve_left h0⟩
  · by_cases h1 : w (a 1) = norm_sup w a
    · by_cases h2 : w (a 2) = norm_sup w a
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
      · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, trivial_bound.resolve_right h2, weight_triangle_bound.resolve_left h2⟩
    · exact ⟨0, 3, Or.inr ⟨rfl, rfl⟩, h_bound_35.resolve_right h1, h_val_int_parts_eq.resolve_left h1⟩

namespace main_bound_case_analysis

theorem valuation_arithmetic_bound_main_bound_case_analysis {N m S p q ε X : Γ} (hN : N ≠ 0) (hm : m ≠ 0) (hp : p ≠ 0)
    (h_prime_contains : p ≤ N ^ 4) (hε : ε * N ^ 8 * m * N ≤ S) (hq : q < p ^ 2 / N ^ 8)
    (morphism_evaluation_at_points : (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * max (p ^ 2 / N ^ 8) q) ≤ X ^ 2) :
    ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 ≤ X ∧ ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 ≤ X := by
  rw [max_eq_left hq.le] at morphism_evaluation_at_points
  have h2 : (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2 ≤ X ^ 2 := by
    calc (ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4) ^ 2
        = ((ε * N ^ 8 * m * N) / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 /
          ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by field_simp
      _ ≤ (S / N ^ 2) ^ 4 * (p ^ 2 / N ^ 8) ^ 2 / ((m / N) ^ 4 * (p ^ 2 / N ^ 8)) := by
        gcongr
        all_goals exact zero_le
      _ ≤ X ^ 2 := morphism_evaluation_at_points
  have h3 := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2
  refine ⟨le_trans ?_ h3, h3⟩
  have h4 : p ^ 2 * N ^ 4 ≤ p * (N ^ 4) ^ 2 := by
    rw [sq, sq, mul_assoc]
    exact mul_le_mul' le_rfl (mul_le_mul' h_prime_contains le_rfl)
  calc ε ^ 2 * p ^ 2 * N ^ 4 * N ^ 4 = ε ^ 2 * (p ^ 2 * N ^ 4) * N ^ 4 := by
        rw [mul_assoc (ε ^ 2)]
    _ ≤ ε ^ 2 * (p * (N ^ 4) ^ 2) * N ^ 4 := by gcongr
    _ = ε ^ 2 * p * (N ^ 4) ^ 2 * N ^ 4 := by simp only [mul_assoc]

theorem max_valuation_attained_main_bound_case_analysis {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    ∃ k, norm_sup w a = w (a k) := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (a i)
  exact ⟨k, hk⟩

theorem nonzero_element_implies_nonzero_max_valuation {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : norm_sup w a ≠ 0 := by
  intro h0
  have h := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ (0 : Fin 4))
  have h' : w (a 0) = 0 := le_antisymm (le_of_le_of_eq h h0) zero_le
  exact ha ((Valuation.zero_iff w).mp h')

theorem valuation_eighth_power_difference_forced {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F) (N : Γ)
    (hex : w x = N ∨ w y = N ∨ w u = N ∨ w v = N) (hu : w u ≤ N) (boolean_component_weight : w v ≤ N)
    (hx : w x < N) (hy : w y < N) (heq : u ^ 8 - v ^ 8 = x ^ 8 - y ^ 8) :
    w u = N ∧ w v = N := by
  have hs : w (u ^ 8 - v ^ 8) < N ^ 8 := by
    rw [heq]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  have hN : w u = N ∨ w v = N := by
    rcases hex with h | h | h | h
    · exact absurd h (ne_of_lt hx)
    · exact absurd h (ne_of_lt hy)
    · exact Or.inl h
    · exact Or.inr h
  rcases hN with h | h
  · refine ⟨h, ?_⟩
    by_contra kernel_nonzero_3
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne boolean_component_weight kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, h⟩
    by_contra kernel_nonzero_3
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, h] at hs
    exact lt_irrefl _ hs

theorem max_valuation_direction_attainment {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (i j : Fin 4) (valuation_bound_submodule : Γ)
    (hmax : max (S.base_valuation (a i)) (S.base_valuation (a j)) = valuation_bound_submodule) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.base_valuation (a c) = valuation_bound_submodule ∧
      S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  rcases lt_trichotomy (S.base_valuation (a i)) (S.base_valuation (a j)) with h | h | h
  · have hd := valuation_directional_strictly_monotone S h d
    exact ⟨j, Or.inr rfl, by rw [← hmax, max_eq_right h.le], (max_eq_right hd.le).symm⟩
  · have hi : S.base_valuation (a i) = valuation_bound_submodule := by rw [← hmax, h, max_self]
    rcases le_total (S.w d (a i)) (S.w         d (a j)) with hd | hd
    · exact ⟨j, Or.inr rfl, by rw [←           h]; exact hi, (max_eq_right hd).symm⟩
    · exact ⟨i, Or.inl rfl, hi, (max_eq_left   hd).symm⟩
  · have hd := valuation_directional_strictly_monotone S h d
    exact ⟨i, Or.inl rfl, by rw [← hmax, max_eq_left h.le], (max_eq_left hd.le).symm⟩

theorem direction_max_implies_base_max {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (t : Fin 4) (d : S.Dir)
    (ht : S.w d (a t) = norm_sup (S.w d) a) : S.base_valuation (a t) = norm_sup S.base_valuation a := by
  obtain ⟨k, hk⟩ := max_valuation_attained_main_bound_case_analysis S.base_valuation a
  refine le_antisymm (Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ t)) ?_
  rw [hk]
  by_contra h
  have hd := valuation_directional_strictly_monotone S (not_le.mp h) d
  rw [ht] at hd
  exact absurd (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)) (not_le.mpr hd)

theorem valuation_eighth_power_difference_squares {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hN : norm_sup S.base_valuation a ≠ 0)
    (hP : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have hy : S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) = norm_sup S.base_valuation a ^ 8 := by rw [map_pow, hP, ← pow_mul]
  have h1 : S.base_valuation (a 1) ≤ norm_sup S.base_valuation a :=
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 1)
  have hc : S.base_valuation (a 1 ^ 4 * (a 0 ^ 4 - a 1 ^ 4)) ≤ norm_sup S.base_valuation a ^ 8 := by
    rw [map_mul, map_pow, hP, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' h1 4) le_rfl
  rw [← map_pow]
  exact small_correction_directional_equality S a _ _ _ hN hy hc (by ring) d

theorem valuation_four_times_eighth_power_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hN : norm_sup S.base_valuation a ≠ 0)
    (hP : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4) (c : Fin 4) (d : S.Dir) :
    S.w d 4 * S.w d (a c) ^ 8 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
  have h2 : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hc : S.base_valuation (a c) ≤ norm_sup S.base_valuation a :=
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ c)
  have hpos : 0 < norm_sup S.base_valuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h0 : S.base_valuation (4 * a c ^ 8) < S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) ^ 2) := by
    rw [map_pow, hP, ← pow_mul, map_mul, map_pow, show (4 : F) = 2 * 2 by norm_num, map_mul]
    calc S.base_valuation 2 * S.base_valuation 2 * S.base_valuation (a c) ^ 8 ≤ S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 :=
          mul_le_mul' ((mul_le_mul' le_rfl h2.le).trans_eq (mul_one _)) (pow_le_pow_left' hc 8)
      _ < norm_sup S.base_valuation a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hd := valuation_directional_strictly_monotone S h0 d
  rwa [map_mul, map_pow, map_pow] at hd

theorem valuation_bound_from_valuation_data {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a b : Fin 4 → F) (e : F) (X : Γ) (i j : Fin 4)
    (hN : norm_sup w a ≠ 0) (h_b_le_n : norm_sup w b = norm_sup w a) (valuation_deriv_bound_2 : pair_sup D w b = pair_sup D w a)
    (hbe : w (diff_eighth_powers b) = w (a 0 ^ 4 - a 1 ^ 4) ^ 2) (hm0 : max (w (b 0)) (w (b 1)) ≠ 0)
    (hc : max (w (b 0)) (w (b 1)) * norm_sup w a = w (a i) * w (a j))
    (hai : a i ≠ 0) (haj : a j ≠ 0)
    (hL : w (pairwise_wronskian D a i j / (a i * a j)) = w e * norm_sup w a ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = norm_sup w a ^ 4) (hR' : w (a 1 ^ 4 - a 2 ^ 4) = norm_sup w a ^ 4)
    (hP : a 0 ^ 4 - a 1 ^ 4 ≠ 0)
    (hq : w 4 * max (w (b 0)) (w (b 1)) ^ 8 < w (a 0 ^ 4 - a 1 ^ 4) ^ 2)
    (morphism_evaluation_at_points : term_hjnnub D w b ≤ X ^ 2) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hp : w (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP
  have h_prime_contains : w (a 0 ^ 4 - a 1 ^ 4) ≤ norm_sup w a ^ 4 := by
    have h0 : w (a 0) ≤ norm_sup w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
    have h1 : w (a 1) ≤ norm_sup w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 1)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_pow]; exact pow_le_pow_left' h0 4
    · rw [map_pow]; exact pow_le_pow_left' h1 4
  have hij : w (pairwise_wronskian D a i j) = w e * norm_sup w a ^ 8 * (w (a i) * w (a j)) := by
    rw [map_div₀, map_mul, div_eq_iff (mul_ne_zero (by simpa using hai) (by simpa using haj))]
      at hL
    exact hL
  have hε : w e * norm_sup w a ^ 8 * max (w (b 0)) (w (b 1)) * norm_sup w a ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2) := by
    rw [mul_assoc _ (max _ _), hc, ← hij]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hq' : w 4 * (max (w (b 0)) (w (b 1)) / norm_sup w a) ^ 8 <
      w (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup w a ^ 8 := by
    rw [div_pow, ← mul_div_assoc]
    exact div_lt_div_of_pos_right hq (zero_lt_iff.mpr (pow_ne_zero _ hN))
  unfold term_hjnnub term_ajacic term_qmmesj at morphism_evaluation_at_points
  rw [valuation_deriv_bound_2, h_b_le_n, hbe] at morphism_evaluation_at_points
  have h := valuation_arithmetic_bound_main_bound_case_analysis hN hm0 hp h_prime_contains hε hq' morphism_evaluation_at_points
  simp only [map_mul, map_pow, hR, hR']
  exact h

theorem valuation_main_bound_full_hypotheses (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)))
    (hc : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (0, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨h_b_le_n, valuation_deriv_bound_2⟩ := valuation_invariant_under_transform D (S.w d) a z hz (0, s)
  have hN := nonzero_element_implies_nonzero_max_valuation (S.w d) a (hs.ne 0)
  have valuation_bound_submodule_2 := nonzero_element_implies_nonzero_max_valuation S.base_valuation a (hs.ne 0)
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.1
    rw [h, map_zero] at h'
    exact pow_ne_zero 4 valuation_bound_submodule_2 h'.symm
  have hpos : term_hjnnub D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) morphism_evaluation_at_points
  have hem : max (S.w d (permuted_b a (algebraMap K F z) (0, s) 0))
      (S.w d (permuted_b a (algebraMap K F z) (0, s) 1)) < norm_sup (S.w d) a := by
    unfold term_qmmesj at hc
    rw [h_b_le_n, div_lt_one₀ (zero_lt_iff.mpr hN)] at hc
    exact hc
  have h_shift_bound := valuation_eighth_power_difference_squares S a valuation_bound_submodule_2 h1.1 d
  have hle : ∀ i, S.w d (a i) ≤ norm_sup (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hw0 : ∀ i, S.w d (a i) ≠ 0 := fun i => by simpa using hs.ne i
  obtain ⟨k, hk⟩ := max_valuation_attained_main_bound_case_analysis (S.w d) a
  have tk_plus_one_le : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by fin_cases k <;> simp
  cases s
  · have hb : permuted_b a (algebraMap K F z) (0, false) = a := by simp [permuted_b, conditional_swap, flat_case_split]
    rw [hb] at hem hpos h_b_le_n valuation_deriv_bound_2
    have hx : S.w d (a 0) < norm_sup (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 1) < norm_sup (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 0) = norm_sup (S.w d) a ∨ S.w d (a 1) = norm_sup (S.w d) a ∨
        S.w d (a 2) = norm_sup (S.w d) a ∨ S.w d (a 3) = norm_sup (S.w d) a := by
      rcases tk_plus_one_le with rfl | rfl | rfl | rfl
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
    obtain ⟨h2, -⟩ := valuation_eighth_power_difference_forced (S.w d) (a 0)                      (a 1) (a 2) (a 3) _ hex (hle 2)
      (hle 3) hx hy (by linear_combination (-1 : F) * hs.eq)
    have c_lt_two_pow := direction_max_implies_base_max S a 2 d h2
    obtain ⟨c, c_diff_ne_zero, hc0, hcd⟩ := max_valuation_direction_attainment                     S a 0 1 _ (h_lift_preserves_pair 0 1 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hx     zero_le (by norm_num)), map_pow, h2]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2]; exact pow_lt_pow_left₀ hy     zero_le (by norm_num)), map_pow, h2]
    have norm_inv_two_complex_le_one : c ≠ 2 := by rcases c_diff_ne_zero with rfl | rfl <;> decide
    have hL : S.w d (pairwise_wronskian D a c 2 / (a c * a 2)) = S.w d e * norm_sup (S.w d) a ^ 8 := by
      rw [← eighth_power_sum_directional_equality S a e he c 2 norm_inv_two_complex_le_one hc0 c_lt_two_pow d,          map_mul]
      rcases c_diff_ne_zero with rfl | rfl
      · rw [valuation_eighth_power_sum_pair_02 S a hs.eq valuation_bound_submodule_2 h1.2.1 0 2 (Or.inl         ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [valuation_eighth_power_sum_pair_12 S a hs.eq valuation_bound_submodule_2 h1.2.2 1 2 (Or.inl         ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    refine valuation_bound_from_valuation_data D (S.w d) a a e X c 2 hN                      h_b_le_n valuation_deriv_bound_2 h_shift_bound
      (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 0)) (le_max_left _ _)))
      (by rw [← hcd, h2]) (hs.ne c) (hs.ne 2) hL hR hR' hP0
      (by rw [← hcd]; exact valuation_four_times_eighth_power_bound S a valuation_bound_submodule_2                  h1.1 c d) hpos
  · have hb : permuted_b a (algebraMap K F z) (0, true) = swap_last_two a := by simp [permuted_b, conditional_swap, flat_case_split]
    have corollary_Q : swap_last_two a 0 = a 2 := rfl
    have hb1 : swap_last_two a 1 = a 3 := rfl
    rw [hb] at hem hpos h_b_le_n valuation_deriv_bound_2
    rw [corollary_Q, hb1] at hem
    have hx : S.w d (a 2) < norm_sup (S.w d) a := (le_max_left _ _).trans_lt hem
    have hy : S.w d (a 3) < norm_sup (S.w d) a := (le_max_right _ _).trans_lt hem
    have hex : S.w d (a 2) = norm_sup (S.w d) a ∨ S.w d (a 3) = norm_sup (S.w d) a ∨
        S.w d (a 0) = norm_sup (S.w d) a ∨ S.w d (a 1) = norm_sup (S.w d) a := by
      rcases tk_plus_one_le with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inl hk.symm))
      · exact Or.inr (Or.inr (Or.inr hk.symm))
      · exact Or.inl hk.symm
      · exact Or.inr (Or.inl hk.symm)
    obtain ⟨h0, h_coeff_eq_9⟩ := valuation_eighth_power_difference_forced (S.w d) (a 2) (a                    3) (a 0) (a 1) _ hex (hle 0)
      (hle 1) hx hy (by linear_combination hs.eq)
    have h_taylor_error := direction_max_implies_base_max S a 0 d h0
    obtain ⟨c, c_diff_ne_zero, hc0, hcd⟩ := max_valuation_direction_attainment S a 2                      3 _ (h_lift_preserves_pair 2 3 (by decide)) d
    have hR : S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h0]; exact pow_lt_pow_left₀ hx zero_le    (by norm_num)), map_pow, h0]
    have hR' : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 := by
      rw [Valuation.map_sub_eq_of_lt_left _ (by
        rw [map_pow, map_pow, h_coeff_eq_9]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)), map_pow,
        h_coeff_eq_9]
    have norm_inv_two_complex_le_one : (0 : Fin 4) ≠ c := by rcases c_diff_ne_zero with rfl | rfl <;> decide
    have hL : S.w d (pairwise_wronskian D a 0 c / (a 0 * a c)) = S.w d e * norm_sup (S.w d) a ^ 8 := by
      rw [← eighth_power_sum_directional_equality S a e he 0 c norm_inv_two_complex_le_one h_taylor_error hc0 d, map_mul]
      rcases c_diff_ne_zero with rfl | rfl
      · rw [valuation_eighth_power_sum_pair_02 S a hs.eq valuation_bound_submodule_2 h1.2.1 0 2 (Or.inl                ⟨rfl, rfl⟩) d, hR, ← pow_mul]
      · rw [valuation_eighth_power_sum_pair_12 S a hs.eq valuation_bound_submodule_2 h1.2.2 0 3 (Or.inr                ⟨rfl, rfl⟩) d, hR', ← pow_mul]
    have hbe : diff_eighth_powers (swap_last_two a) = a 0 ^ 8 - a 1 ^ 8 := by
      unfold diff_eighth_powers
      rw [corollary_Q, hb1]
      linear_combination (-1 : F) * hs.eq
    refine valuation_bound_from_valuation_data D (S.w d) a (swap_last_two a) e X 0                        c hN h_b_le_n valuation_deriv_bound_2
      (by rw [hbe]; exact h_shift_bound)
      (by rw [corollary_Q]; exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw0 2)) (le_max_left _ _)))
      (by rw [corollary_Q, hb1, ← hcd, h0, mul_comm]) (hs.ne 0) (hs.ne c)   hL hR hR' hP0
      (by rw [corollary_Q, hb1, ← hcd]; exact valuation_four_times_eighth_power_bound S a                   valuation_bound_submodule_2 h1.1 c d) hpos

theorem valuation_arithmetic_bound_extended (ε N m r p q pair_sup h_torsion_param torsion_setup_w_four_eq_zero X : Γ) (hN : N ≠ 0) (hm : m ≠ 0)
    (hr : r ≠ 0) (hep : ε * N ^ 8 * m * N ≤ pair_sup * N ^ 2) (hnb : h_torsion_param * N ^ 8 = r ^ 2)
    (h4 : torsion_setup_w_four_eq_zero * m ^ 8 ≤ r ^ 2)
    (morphism_evaluation_at_points : pair_sup ^ 4 * h_torsion_param ^ 2 / ((m / N) ^ 4 * max h_torsion_param (torsion_setup_w_four_eq_zero * (m / N) ^ 8)) ≤ X ^ 2)
    (hp : p ≤ N ^ 4) (hq : q ≤ N ^ 4) (h_r_le_r_pow4 : r ≤ N ^ 4) :
    ε ^ 2 * p ^ 2 * r * q ≤ X ∧ ε ^ 2 * p * r ^ 2 * q ≤ X := by
  have n_def_eq : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hnab_bound : h_torsion_param ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hnb
    exact hr ((pow_eq_zero_iff two_ne_zero).mp hnb.symm)
  have h_deriv_on_ratfunc : max h_torsion_param (torsion_setup_w_four_eq_zero * (m / N) ^ 8) = h_torsion_param := by
    refine max_eq_left ?_
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ n_def_eq, hnb]
    exact h4
  rw [h_deriv_on_ratfunc] at morphism_evaluation_at_points
  have ht : m / N ≠ 0 := div_ne_zero hm hN
  have h_valuation : ε * N ^ 8 * (m / N) ≤ pair_sup := by
    have hN2 : (0 : Γ) < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
    rw [← mul_le_mul_iff_left₀ hN2]
    calc ε * N ^ 8 * (m / N) * N ^ 2 = ε * N ^ 8 * (m / N * N) * N := by
          rw [pow_two]; ac_rfl
      _ = ε * N ^ 8 * m * N := by rw [div_mul_cancel₀ _ hN]
      _ ≤ pair_sup * N ^ 2 := hep
  generalize m / N = t at morphism_evaluation_at_points h_valuation ht
  have hden : (0 : Γ) < t ^ 4 * h_torsion_param := zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ ht) hnab_bound)
  have hG : (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ morphism_evaluation_at_points
    rw [le_div_iff₀ hden]
    calc (ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4) ^ 2 * (t ^ 4 * h_torsion_param)
        = ε ^ 4 * N ^ 24 * t ^ 4 * h_torsion_param * r ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ = (ε * N ^ 8 * t) ^ 4 * h_torsion_param ^ 2 := by
          rw [← hnb]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ pair_sup ^ 4 * h_torsion_param ^ 2 := mul_le_mul' (pow_le_pow_left₀ zero_le h_valuation 4) le_rfl
  have hG' := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hG
  constructor
  · refine le_trans ?_ hG'
    calc ε ^ 2 * p ^ 2 * r * q ≤ ε ^ 2 * (N ^ 4) ^ 2 * r * N ^ 4 :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hp 2)) le_rfl) hq
      _ = ε ^ 2 * N ^ 4 * (r * N ^ 4) * N ^ 4 := by rw [pow_two (N ^ 4)]; ac_rfl
  · refine le_trans ?_ hG'
    exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hp)
      (by rw [pow_two]; exact mul_le_mul' le_rfl h_r_le_r_pow4)) hq

theorem valuation_max_selection_for_eighth_power_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a) (d : S.Dir)
    (k l u v : Fin 4) (hku : k ≠ u) (hkv : k ≠ v) (hlu : l ≠ u) (hlv : l ≠ v) (exists_compatible_beta : k ≠ l)
    (huv : u ≠ v) (cubic_diophantine_bound_for_helper_fn : ∀ t, t = k ∨ t = l ∨ t = u ∨ t = v)
    (heq : a k ^ 8 - a l ^ 8 = a u ^ 8 - a v ^ 8)
    (hc : max (S.w d (a k)) (S.w d (a l)) < norm_sup (S.w d) a) :
    ∃ i j, i ≠ j ∧ S.base_valuation (a i) = norm_sup S.base_valuation a ∧ S.base_valuation (a j) = norm_sup S.base_valuation a ∧
      S.w d (a j) = norm_sup (S.w d) a ∧ S.w d (a i) < norm_sup (S.w d) a ∧
      max (S.w d (a k)) (S.w d (a l)) = S.w d (a i) := by
  have hle : ∀ t, S.w d (a t) ≤ norm_sup (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_height_bound_9 : ∀ t, S.base_valuation (a t) ≤ norm_sup S.base_valuation a := fun t =>
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ t)
  have hk : S.w d (a k) < norm_sup (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have hl : S.w d (a l) < norm_sup (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  have z_sub_x_ne_zero : ∀ t, S.w d (a t) < norm_sup (S.w d) a → S.w d (a t ^ 8) < norm_sup (S.w d) a ^ 8 :=
    fun t h => by rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have hK : S.w d (a u ^ 8 - a v ^ 8) < norm_sup (S.w d) a ^ 8 :=
    heq ▸ lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (z_sub_x_ne_zero k hk) (z_sub_x_ne_zero l hl))
  have hK' : S.w d (a v ^ 8 - a u ^ 8) < norm_sup (S.w d) a ^ 8 := by
    rw [Valuation.map_sub_swap]; exact hK
  have key : ∀ x y, S.w d (a x ^ 8 - a y ^ 8) < norm_sup (S.w d) a ^ 8 →
      S.w d (a x) = norm_sup (S.w d) a → S.w d (a y) = norm_sup (S.w d) a := fun x y hxy hx => by
    by_contra hy
    have hy' := z_sub_x_ne_zero y (lt_of_le_of_ne (hle y) hy)
    have e := Valuation.map_sub_eq_of_lt_left (S.w d)
      (show S.w d (a y ^ 8) < S.w d (a x ^ 8) by rw [map_pow (S.w d) (a x), hx]; exact hy')
    rw [e, map_pow, hx] at hxy
    exact lt_irrefl _ hxy
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => S.w d (a i))
  have ht' : norm_sup (S.w d) a = S.w d (a t) := ht
  have htop : S.w d (a u) = norm_sup (S.w d) a ∧ S.w d (a v) = norm_sup (S.w d) a := by
    rcases cubic_diophantine_bound_for_helper_fn t with rfl | rfl | rfl | rfl
    · exact absurd ht'.symm (ne_of_lt hk)
    · exact absurd ht'.symm (ne_of_lt hl)
    · exact ⟨ht'.symm, key _ v hK ht'.symm⟩
    · exact ⟨key _ u hK' ht'.symm, ht'.symm⟩
  have top : ∀ x y, x ≠ y → S.w d (a y) ≤ S.w d (a x) → S.base_valuation (a x) = norm_sup S.base_valuation a :=
    fun x y hxy h => by
    by_contra hx
    have hlt : S.base_valuation (a x) < norm_sup S.base_valuation a := lt_of_le_of_ne (h_height_bound_9 x) hx
    have hy : S.base_valuation (a y) = norm_sup S.base_valuation a := by
      rcases max_choice (S.base_valuation (a x)) (S.base_valuation (a y)) with e | e <;> rw [h_lift_preserves_pair x y hxy] at e
      · exact absurd e.symm (ne_of_lt hlt)
      · exact e.symm
    exact absurd h (not_le.mpr (valuation_directional_strictly_monotone S
      (show S.base_valuation (a x) < S.base_valuation (a y) by rw [hy]; exact hlt) d))
  obtain ⟨j, h_j_comp_u, hj0⟩ : ∃ j, (j = u ∨ j = v) ∧ S.base_valuation (a j) = norm_sup S.base_valuation a := by
    rcases max_choice (S.base_valuation (a u)) (S.base_valuation (a v)) with e | e <;> rw [h_lift_preserves_pair u v huv] at e
    · exact ⟨u, Or.inl rfl, e.symm⟩
    · exact ⟨v, Or.inr rfl, e.symm⟩
  have h_j_def : S.w d (a j) = norm_sup (S.w d) a := by
    rcases h_j_comp_u with rfl | rfl
    exacts [htop.1, htop.2]
  rcases le_total (S.w d (a k)) (S.w d (a l)) with h | h
  · refine ⟨l, j, ?_, top l k (Ne.symm exists_compatible_beta) h, hj0, h_j_def, hl, max_eq_right h⟩
    rcases h_j_comp_u with rfl | rfl
    exacts [hlu, hlv]
  · refine ⟨k, j, ?_, top k l exists_compatible_beta h, hj0, h_j_def, hk, max_eq_left h⟩
    rcases h_j_comp_u with rfl | rfl
    exacts [hku, hkv]

theorem derived_valuation_of_eighth_power_difference_squares {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hN : norm_sup S.base_valuation a ≠ 0)
    (hR : S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
  have hy : S.base_valuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) = norm_sup S.base_valuation a ^ 8 := by rw [map_pow, hR, ← pow_mul]
  rw [← map_pow]
  exact small_correction_directional_equality S a _ _ (a 0 ^ 4 * a 2 ^ 4 - a 2 ^ 4 * a 2 ^ 4) hN hy
    (Valuation.map_sub_le _ (product_fourth_powers_bound S a 0 2) (product_fourth_powers_bound S a 2 2))
    (by ring) d

theorem valuation_bound_on_coefficient_e {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (kernel_nonzero_3 : ∀ i, a i ≠ 0) (e : F)
    (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (i j : Fin 4) (hij : i ≠ j) (kernel_preservation_bounded_height_polynomials_and_eigenform_exi : S.base_valuation (a i) = norm_sup S.base_valuation a) (hj0 : S.base_valuation (a j) = norm_sup S.base_valuation a)
    (d : S.Dir) (h_j_def : S.w d (a j) = norm_sup (S.w d) a) (fiber_product_construction : S.w d (a i) < norm_sup (S.w d) a) :
    S.w d e * norm_sup (S.w d) a ^ 8 * S.w d (a i) * norm_sup (S.w d) a ≤
      pair_sup D (S.w d) a * norm_sup (S.w d) a ^ 2 := by
  have hl := eighth_power_sum_directional_equality S a e he i j hij kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 d
  have hs : S.w d (a i ^ 8 + a j ^ 8) = norm_sup (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right, map_pow, h_j_def]
    rw [map_pow, map_pow, h_j_def]
    exact pow_lt_pow_left₀ fiber_product_construction zero_le (by norm_num)
  have hN : norm_sup (S.w d) a ≠ 0 := by rw [← h_j_def]; simpa using kernel_nonzero_3 j
  have intertwining_structured_decomposition_partition_3 : S.w d (pairwise_wronskian D a i j) =
      S.w d e * norm_sup (S.w d) a ^ 8 * S.w d (a i) * norm_sup (S.w d) a := by
    have hm : a i * a j ≠ 0 := mul_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j)
    rw [map_mul, hs] at hl
    rw [← div_mul_cancel₀ (pairwise_wronskian D a i j) hm, map_mul, ← hl, map_mul, h_j_def]
    simp only [mul_assoc]
  rw [← intertwining_structured_decomposition_partition_3]
  unfold pair_sup
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
    (Finset.mem_univ (i, j))


theorem main_bound_case_1 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)))
    (hc : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (1, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have kernel_nonzero_3 := hs.ne
  obtain ⟨h_sc_reaches, h_sum_elim_comp⟩ := valuation_invariant_under_transform D (S.w d) a z hz (1, s)
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0)))
      (Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0))).ne'
  have hle : ∀ t, S.w d (a t) ≤ norm_sup (S.w d) a := fun t =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ t)
  have h_det_nonzero : norm_sup (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 0))) (hle 0)).ne'
  have r_nonneg : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    have h' := h1.2.1
    rw [h, map_zero] at h'
    exact valuation_bound_submodule_2 ((pow_eq_zero_iff (by norm_num)).mp h'.symm)
  have hc' : max (S.w d (permuted_b a (algebraMap K F z) (1, s) 0))
      (S.w d (permuted_b a (algebraMap K F z) (1, s) 1)) < norm_sup (S.w d) a := by
    have h' := hc
    unfold term_qmmesj at h'
    rwa [h_sc_reaches, div_lt_one₀ (zero_lt_iff.mpr h_det_nonzero)] at h'
  obtain ⟨i, j, hij, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0, h_j_def, fiber_product_construction, h_deriv_on_ratfunc, hbe⟩ : ∃ i j, i ≠ j ∧
      S.base_valuation (a i) = norm_sup S.base_valuation a ∧ S.base_valuation (a j) = norm_sup S.base_valuation a ∧
      S.w d (a j) = norm_sup (S.w d) a ∧ S.w d (a i) < norm_sup (S.w d) a ∧
      max (S.w d (permuted_b a (algebraMap K F z) (1, s) 0))
        (S.w d (permuted_b a (algebraMap K F z) (1, s) 1)) = S.w d (a i) ∧
      S.w d (diff_eighth_powers (permuted_b a (algebraMap K F z) (1, s))) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    cases s
    · have e0 : permuted_b a (algebraMap K F z) (1, false) 0 = a 0 := by simp [permuted_b, conditional_swap, flat_case_split]
      have e1 : permuted_b a (algebraMap K F z) (1, false) 1 = a 2 := by simp [permuted_b, conditional_swap, flat_case_split]
      have matrix_dim : diff_eighth_powers (permuted_b a (algebraMap K F z) (1, false)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp [diff_eighth_powers, permuted_b, conditional_swap, flat_case_split]
      rw [e0, e1] at hc' ⊢
      rw [matrix_dim, derived_valuation_of_eighth_power_difference_squares S a valuation_bound_submodule_2 h1.2.1 d]
      obtain ⟨i, j, h⟩ := valuation_max_selection_for_eighth_power_identity S a h_lift_preserves_pair d 0                      2 1 3 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)    (by decide)
        (by linear_combination hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
    · have e0 : permuted_b a (algebraMap K F z) (1, true) 0 = a 1 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have e1 : permuted_b a (algebraMap K F z) (1, true) 1 = a 3 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have matrix_dim : diff_eighth_powers (permuted_b a (algebraMap K F z) (1, true)) = a 0 ^ 8 - a 2 ^ 8 := by
        simp only [diff_eighth_powers, permuted_b, conditional_swap, flat_case_split, swap_last_two, if_true]
        simp
        linear_combination (-1 : F) * hs.eq
      rw [e0, e1] at hc' ⊢
      rw [matrix_dim, derived_valuation_of_eighth_power_difference_squares S a valuation_bound_submodule_2 h1.2.1 d]
      obtain ⟨i, j, h⟩ := valuation_max_selection_for_eighth_power_identity S a h_lift_preserves_pair d                       1 3 0 2 (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide)   (by decide)
        (by linear_combination (-1 : F) * hs.eq) hc'
      exact ⟨i, j, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩
  have h_div_2 : term_hjnnub D (S.w d) (permuted_b a (algebraMap K F z) (1, s)) ≤ X ^ 2 :=
    le_trans (by unfold def_valuation_family_main_theorem_10; exact le_max_of_le_left (le_max_right _ _)) morphism_evaluation_at_points
  unfold term_hjnnub term_qmmesj at h_div_2
  rw [h_sum_elim_comp, h_sc_reaches, h_deriv_on_ratfunc] at h_div_2
  have hnb : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (1, s)) * norm_sup (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    unfold term_ajacic
    rw [h_sc_reaches, div_mul_cancel₀ _ (pow_ne_zero _ h_det_nonzero), hbe]
  have h4 : S.w d 4 * S.w d (a i) ^ 8 ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have h2 : S.base_valuation (2 : F) < 1 := by
      have := S.small
      exact_mod_cast this
    have h_a4_ne_zero : S.base_valuation (4 : F) < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) h2
    have hlt : S.base_valuation (4 * a i ^ 8) < S.base_valuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, h1.2.1, ← pow_mul]
      exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)) h_a4_ne_zero
    have h' := valuation_directional_strictly_monotone S hlt d
    rw [map_mul, map_pow, map_pow] at h'
    exact h'.le
  have h_derived_series_le : ∀ x y : Fin 4, S.w d (a x ^ 4 - a y ^ 4) ≤ norm_sup (S.w d) a ^ 4 := fun x y =>
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle x) 4)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (hle y) 4)
  have hm0 : S.w d (a i) ≠ 0 := (Valuation.ne_zero_iff _).mpr (kernel_nonzero_3 i)
  have hr0 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := (Valuation.ne_zero_iff _).mpr r_nonneg
  have construction_bound := valuation_arithmetic_bound_extended (S.w d e) (norm_sup (S.w d) a) (S.w d (a i))
    (S.w d (a 0 ^ 4 - a 2 ^ 4)) (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (pair_sup D (S.w d) a) (term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (1, s))) (S.w d 4) X h_det_nonzero hm0 hr0
    (valuation_bound_on_coefficient_e S a kernel_nonzero_3 e he i j hij kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 d h_j_def fiber_product_construction) hnb h4 h_div_2
    (h_derived_series_le 0 1) (h_derived_series_le 1 2) (h_derived_series_le 0 2)
  simp only [map_mul, map_pow]
  exact construction_bound

theorem valuation_eighth_power_sum_equality {F : Type} [Field F] (w : Valuation F Γ) (x y u v : F)
    (N : Γ) (h : x ^ 8 + y ^ 8 = u ^ 8 + v ^ 8) (hx : w x < N) (hy : w y < N) (hu : w u ≤ N)
    (boolean_component_weight : w v ≤ N) (hN : w u = N ∨ w v = N) : w u = N ∧ w v = N := by
  have hs : w (u ^ 8 + v ^ 8) < N ^ 8 := by
    rw [← h]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
    · rw [map_pow]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    · rw [map_pow]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
  rcases hN with hu' | hv'
  · refine ⟨hu', ?_⟩
    by_contra kernel_nonzero_3
    have hlt : w (v ^ 8) < w (u ^ 8) := by
      rw [map_pow, map_pow, hu']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne boolean_component_weight kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, hu'] at hs
    exact lt_irrefl _ hs
  · refine ⟨?_, hv'⟩
    by_contra kernel_nonzero_3
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_right _ hlt, map_pow, hv'] at hs
    exact lt_irrefl _ hs

theorem valuation_of_fourth_power_difference {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x < N) (hy : w y = N) : w (x ^ 4 - y ^ 4) = N ^ 4 ∧ w (y ^ 4 - x ^ 4) = N ^ 4 := by
  have h : w (x ^ 4) < w (y ^ 4) := by
    rw [map_pow, map_pow, hy]
    exact pow_lt_pow_left₀ hx zero_le (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [Valuation.map_sub_eq_of_lt_right _ h, map_pow, hy]
  · rw [Valuation.map_sub_eq_of_lt_left _ h, map_pow, hy]

theorem derived_valuation_max_preservation {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (a : Fin 4 → F) (i j : Fin 4) (N : Γ)
    (hij : max (S.base_valuation (a i)) (S.base_valuation (a j)) = N) (d : S.Dir) :
    ∃ c, (c = i ∨ c = j) ∧ S.base_valuation (a c) = N ∧ S.w d (a c) = max (S.w d (a i)) (S.w d (a j)) := by
  have hi : S.base_valuation (a i) ≤ N := by rw [← hij]; exact le_max_left _ _
  have hj : S.base_valuation (a j) ≤ N := by rw [← hij]; exact le_max_right _ _
  have neg_low_s : S.base_valuation (a i) = N ∨ S.base_valuation (a j) = N := by
    rcases max_choice (S.base_valuation (a i)) (S.base_valuation (a j)) with e | e <;> rw [hij] at e
    · exact Or.inl e.symm
    · exact Or.inr e.symm
  rcases le_total (S.w d (a j)) (S.w d (a i)) with h | h
  · by_cases hx : S.base_valuation (a i) = N
    · exact ⟨i, Or.inl rfl, hx, (max_eq_left h).symm⟩
    · have hy := neg_low_s.resolve_left hx
      have hlt : S.base_valuation (a i) < S.base_valuation (a j) := by rw [hy]; exact lt_of_le_of_ne hi hx
      exact absurd h (not_le.mpr (valuation_directional_strictly_monotone S hlt d))
  · by_cases hy : S.base_valuation (a j) = N
    · exact ⟨j, Or.inr rfl, hy, (max_eq_right h).symm⟩
    · have hx := neg_low_s.resolve_right hy
      have hlt : S.base_valuation (a j) < S.base_valuation (a i) := by rw [hx]; exact lt_of_le_of_ne hj hy
      exact absurd h (not_le.mpr (valuation_directional_strictly_monotone S hlt d))

theorem main_bound_case_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (kernel_nonzero_3 : ∀ i, a i ≠ 0) (X : Γ)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hQ : S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (c1 c2 t1 t2 : Fin 4)
    (hidx : c1 = 0 ∧ c2 = 3 ∧ t1 = 1 ∧ t2 = 2 ∨ c1 = 2 ∧ c2 = 1 ∧ t1 = 0 ∧ t2 = 3)
    (hc : max (S.w d (a c1)) (S.w d (a c2)) < norm_sup (S.w d) a)
    (hpos : pair_sup D (S.w d) a ^ 4 * (S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_sup (S.w d) a ^ 8) ^ 2 /
      ((max (S.w d (a c1)) (S.w d (a c2)) / norm_sup (S.w d) a) ^ 4 *
        max (S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_sup (S.w d) a ^ 8)
          (S.w d 4 * (max (S.w d (a c1)) (S.w d (a c2)) / norm_sup (S.w d) a) ^ 8)) ≤ X ^ 2) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using kernel_nonzero_3 0))
      (Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0))).ne'
  have h_det_nonzero : norm_sup (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using kernel_nonzero_3 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  have le_ceil_bound : ∀ i, S.w d (a i) ≤ norm_sup (S.w d) a := fun i =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ i)
  have hc1 : S.w d (a c1) < norm_sup (S.w d) a := lt_of_le_of_lt (le_max_left _ _) hc
  have norm_inv_two_complex_le_one : S.w d (a c2) < norm_sup (S.w d) a := lt_of_le_of_lt (le_max_right _ _) hc
  obtain ⟨i0, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.w d (a k))
  have h_not_in_ideal : norm_sup (S.w d) a = S.w d (a i0) := kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have cubic_diophantine_bound_for_helper_fn : ∀ i, i = c1 ∨ i = c2 ∨ i = t1 ∨ i = t2 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> intro i <;> fin_cases i <;>
      decide
  have hN' : S.w d (a t1) = norm_sup (S.w d) a ∨ S.w d (a t2) = norm_sup (S.w d) a := by
    rcases cubic_diophantine_bound_for_helper_fn i0 with h | h | h | h <;> subst h
    · exact absurd h_not_in_ideal.symm (ne_of_lt hc1)
    · exact absurd h_not_in_ideal.symm (ne_of_lt norm_inv_two_complex_le_one)
    · exact Or.inl h_not_in_ideal.symm
    · exact Or.inr h_not_in_ideal.symm
  have heq' : a c1 ^ 8 + a c2 ^ 8 = a t1 ^ 8 + a t2 ^ 8 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact heq
    · linear_combination -heq
  obtain ⟨height_eq_one_when_in_ring, height_of_pair_u_one⟩ := valuation_eighth_power_sum_equality (S.w d) _ _ _ _ _ heq' hc1 norm_inv_two_complex_le_one (le_ceil_bound t1)
    (le_ceil_bound t2) hN'
  have hPR : S.w d (a 0 ^ 4 - a 1 ^ 4) = norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨(valuation_of_fourth_power_difference _ _ _ _ hc1 height_eq_one_when_in_ring).1,
        (valuation_of_fourth_power_difference _ _ _ _ hc1 height_of_pair_u_one).1⟩
    · exact ⟨(valuation_of_fourth_power_difference _ _ _ _ norm_inv_two_complex_le_one height_eq_one_when_in_ring).2,
        (valuation_of_fourth_power_difference _ _ _ _ hc1 height_eq_one_when_in_ring).2⟩
  have h_cost_bound : c1 ≠ c2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  have h_t_sum_one : t1 ≠ t2 := by rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  obtain ⟨c, preservation, hc0, hcd⟩ := derived_valuation_max_preservation S a c1 c2 _ (h_lift_preserves_pair c1 c2 h_cost_bound) d
  obtain ⟨t, htm, height_of_finite_family_nonneg, -⟩ := derived_valuation_max_preservation S a t1 t2 _ (h_lift_preserves_pair t1 t2 h_t_sum_one) d
  have hct : c ≠ t := by
    rcases hidx with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
      rcases preservation with rfl | rfl <;> rcases htm with rfl | rfl <;> decide
  have htd : S.w d (a t) = norm_sup (S.w d) a := by rcases htm with rfl | rfl <;> assumption
  set M := max (S.w d (a c1)) (S.w d (a c2)) with matrix_def_proof
  set state_type_bounded_approximation_arrays := norm_sup (S.w d) a with h_norm_sup_3
  have hM : M ≠ 0 := by rw [← hcd]; simpa using kernel_nonzero_3 c
  have cd_lt_bound : S.w d (a c) < state_type_bounded_approximation_arrays := by rw [hcd]; exact hc
  have z_sub_x_ne_zero : S.w d (a c ^ 8) < S.w d (a t ^ 8) := by
    rw [map_pow, map_pow, htd]; exact pow_lt_pow_left₀ cd_lt_bound zero_le (by norm_num)
  have hsum : S.w d (a c ^ 8 + a t ^ 8) = state_type_bounded_approximation_arrays ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_right _ z_sub_x_ne_zero, map_pow, htd]
  have hl := eighth_power_sum_directional_equality S a e he c t hct hc0 height_of_finite_family_nonneg d
  rw [map_mul, hsum, map_div₀, map_mul, hcd, htd] at hl
  have intertwining_structured_decomposition_partition_3 : S.w d (pairwise_wronskian D a c t) = S.w d e * state_type_bounded_approximation_arrays ^ 8 * (M * state_type_bounded_approximation_arrays) := by
    rw [hl, div_mul_cancel₀ _ (mul_ne_zero hM h_det_nonzero)]
  have hep : S.w d e * state_type_bounded_approximation_arrays ^ 7 * M ≤ pair_sup D (S.w d) a := by
    have h' : S.w d e * state_type_bounded_approximation_arrays ^ 7 * M = S.w d (pairwise_wronskian D a c t) / state_type_bounded_approximation_arrays ^ 2 := by
      rw [intertwining_structured_decomposition_partition_3]; field_simp
    rw [h']
    unfold pair_sup
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (c, t))) le_rfl
  have hnb := valuation_eighth_power_sum_pair_12 S a heq valuation_bound_submodule_2 hQ 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have h_q_ne_bot : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hQ; exact pow_ne_zero 4 valuation_bound_submodule_2 hQ.symm
  have hq_exists : S.w d (a 1 ^ 4 - a 2 ^ 4) ≠ 0 := by simpa using h_q_ne_bot
  have h4 : S.base_valuation (4 : F) < 1 := by
    have h2 : S.base_valuation (2 : F) < 1 := by have := S.small; exact_mod_cast this
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h2
  have center_eq_comap : S.base_valuation (4 * a c ^ 8) < S.base_valuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    rw [map_mul, map_pow, map_pow, hc0, hQ, ← pow_mul]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)) h4
  have hdir := valuation_directional_strictly_monotone S center_eq_comap d
  rw [map_mul, map_pow, map_pow, hcd] at hdir
  have hmax : max (S.w d (a 1 ^ 8 + a 2 ^ 8) / state_type_bounded_approximation_arrays ^ 8) (S.w d 4 * (M / state_type_bounded_approximation_arrays) ^ 8) =
      S.w d (a 1 ^ 8 + a 2 ^ 8) / state_type_bounded_approximation_arrays ^ 8 := by
    refine max_eq_left ?_
    rw [hnb, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' hdir.le le_rfl
  rw [hmax, hnb] at hpos
  have fiber_product_construction : (S.w d e * state_type_bounded_approximation_arrays ^ 7 * M) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / state_type_bounded_approximation_arrays ^ 8) ^ 2 /
      ((M / state_type_bounded_approximation_arrays) ^ 4 * (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / state_type_bounded_approximation_arrays ^ 8)) =
      (S.w d e ^ 2 * (state_type_bounded_approximation_arrays ^ 4) ^ 2 * state_type_bounded_approximation_arrays ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 := by
    field_simp
  have hle : (S.w d e ^ 2 * (state_type_bounded_approximation_arrays ^ 4) ^ 2 * state_type_bounded_approximation_arrays ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4)) ^ 2 ≤ X ^ 2 := by
    rw [← fiber_product_construction]
    refine le_trans ?_ hpos
    rw [div_eq_mul_inv, div_eq_mul_inv (pair_sup D (S.w d) a ^ 4 * _)]
    exact mul_le_mul' (mul_le_mul' (pow_le_pow_left' hep 4) le_rfl) le_rfl
  have hG := (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have e1 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (state_type_bounded_approximation_arrays ^ 4) ^ 2 * state_type_bounded_approximation_arrays ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]
  have e2 : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e ^ 2 * (state_type_bounded_approximation_arrays ^ 4) ^ 2 * state_type_bounded_approximation_arrays ^ 4 * S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    simp only [map_mul, map_pow, hPR.1, hPR.2]; ac_rfl
  exact ⟨e1 ▸ hG, e2 ▸ hG⟩

theorem main_bound_case_3 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)))
    (hc : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := valuation_of_root_of_minus_one_eighth_power_sum_valuation_conclusion _ hz'
  obtain ⟨hnA, hep⟩ := valuation_invariant_under_transform D (S.w d) a z hz (2, s)
  have hpos : term_hjnnub D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) ≤ X ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) morphism_evaluation_at_points
  unfold term_hjnnub at hpos
  rw [hep] at hpos
  have h_det_nonzero : norm_sup (S.w d) a ≠ 0 :=
    (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0))
      (Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0))).ne'
  cases s
  · have corollary_Q : permuted_b a (algebraMap K F z) (2, false) 0 = a 0 := by simp [permuted_b, conditional_swap, flat_case_split]
    have hb1 : permuted_b a (algebraMap K F z) (2, false) 1 = algebraMap     K F z * a 3 := by
      simp [permuted_b, conditional_swap, flat_case_split]
    have hbe : a 0 ^ 8 - (algebraMap K F z * a 3) ^ 8 = a 1 ^ 8 +         a 2 ^ 8 := by
      rw [mul_pow, hz']; linear_combination hs.eq
    have hem : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, false)) =
        max (S.w d (a 0)) (S.w d (a 3)) / norm_sup (S.w d) a := by
      unfold term_qmmesj; rw [corollary_Q, hb1, map_mul, hu, one_mul, hnA]
    have hnb : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (2, false)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_sup (S.w d) a ^ 8 := by
      unfold term_ajacic diff_eighth_powers; rw [corollary_Q, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact main_bound_case_2 S a hs.eq hs.ne X h_lift_preserves_pair h1.2.2                        e he d 0 3 1 2
      (Or.inl ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr        h_det_nonzero)).mp hc) hpos
  · have corollary_Q : permuted_b a (algebraMap K F z) (2, true) 0 = a 2 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
    have hb1 : permuted_b a (algebraMap K F z) (2, true) 1 = algebraMap     K F z * a 1 := by
      simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
    have hbe : a 2 ^ 8 - (algebraMap K F z * a 1) ^ 8 = a 1 ^ 8          + a 2 ^ 8 := by
      rw [mul_pow, hz']; ring
    have hem : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, true)) =
        max (S.w d (a 2)) (S.w d (a 1)) / norm_sup (S.w d) a := by
      unfold term_qmmesj; rw [corollary_Q, hb1, map_mul, hu, one_mul, hnA]
    have hnb : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (2, true)) =
        S.w d (a 1 ^ 8 + a 2 ^ 8) / norm_sup (S.w d) a ^ 8 := by
      unfold term_ajacic diff_eighth_powers; rw [corollary_Q, hb1, hbe, hnA]
    rw [hem, hnb] at hpos
    rw [hem] at hc
    exact main_bound_case_2 S a hs.eq hs.ne X h_lift_preserves_pair h1.2.2                       e he d 2 1 0 3
      (Or.inr ⟨rfl, rfl, rfl, rfl⟩) ((div_lt_one₀ (zero_lt_iff.mpr       h_det_nonzero)).mp hc) hpos

theorem valuation_eighth_power_difference_cancellation {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (h : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases max_choice (w x) (w y) with e | e <;> rw [hm] at e
  · refine ⟨e.symm, le_antisymm hy (not_lt.mp fun hlt => ?_)⟩
    have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, ← e] at h
    exact lt_irrefl _ h
  · refine ⟨le_antisymm hx (not_lt.mp fun hlt => ?_), e.symm⟩
    have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, ← e]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ z_sub_x_ne_zero, map_pow, ← e] at h
    exact lt_irrefl _ h

theorem valuation_max_of_two_elements {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hN : norm_sup w c ≠ 0) (h : ¬ term_qmmesj w c < 1) : max (w (c 0)) (w (c 1)) = norm_sup w c := by
  have h0 : w (c 0) ≤ norm_sup w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ norm_sup w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ 1)
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  unfold term_qmmesj
  exact (div_lt_one₀ (zero_lt_iff.mpr hN)).mpr hlt

theorem valuation_of_power_main_bound_case_analysis {γ : Γ} (h : γ ≠ 0) (n : ℕ) : log_cubed_bound (γ ^ n) = n * log_cubed_bound γ := by
  induction n with
  | zero => simp [log_cubed_bound]; rfl
  | succ n ih =>
    rw [pow_succ, (valuation_multiplicative_additive (pow_ne_zero n h) h).2, ih]
    push_cast; ring

theorem main_bound_case_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a b : Fin 4 → F) (δ : F → F) (X : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0) (h2 : (2 : F) ≠ 0)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (m_01_eq_ba : max (S.w d (a 0)) (S.w d (a 1)) = norm_sup (S.w d) a)
    (weight_lt_np : max (S.w d (a 2)) (S.w d (a 3)) = norm_sup (S.w d) a)
    (hbe : S.w d (a 0 ^ 8 - a 1 ^ 8) < norm_sup (S.w d) a ^ 8)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) δ b ≤ X ^ 2) (h_next_component : term_qmmesj (S.w d) b = 1)
    (norm_product_eq : term_ajacic (S.w d) b = S.w d (a 0 ^ 8 - a 1 ^ 8) / norm_sup (S.w d) a ^ 8)
    (h_dot_product_nonneg_2 : cross_pair_norm D (S.w d) b =
      max (S.w d (pairwise_wronskian D a 0 1)) (S.w d (pairwise_wronskian D a 2 3)) / norm_sup (S.w d) a ^ 2)
    (h_obtain_var : pair_sup D (S.w d) b = pair_sup D (S.w d) a)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 := by
    have : S.base_valuation (a 0) ≤ norm_sup S.base_valuation a :=
      Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using kernel_nonzero_3 0)) this)
  have h_b_e_scaling : S.w d (a 2 ^ 8 - a 3 ^ 8) < norm_sup (S.w d) a ^ 8 := by
    rw [show a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 by linear_combination -heq]
    exact hbe
  obtain ⟨period_matrix_prop, h_col0_eq_one⟩ := valuation_eighth_power_difference_cancellation (S.w d) _ _ _ m_01_eq_ba hbe
  obtain ⟨w_le_basic_open, h_cancel⟩ := valuation_eighth_power_difference_cancellation (S.w d) _ _ _ weight_lt_np h_b_e_scaling
  have cubic_diophantine_bound_for_helper_fn : ∀ i, S.w d (a i) = norm_sup (S.w d) a := fun i => by fin_cases i <;> assumption
  have hN : norm_sup (S.w d) a ≠ 0 := by rw [← period_matrix_prop]; simpa using kernel_nonzero_3 0
  have h_intro_14 : 0 < norm_sup (S.w d) a := zero_lt_iff.mpr hN
  have h_log_cubed_zero : log_cubed_bound (1 : Γ) = 0 := by simp [log_cubed_bound]; rfl
  obtain ⟨⟨i0, ring_int_embedding, -, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, -⟩, -, -⟩ := max_valuation_pair_existence S.base_valuation a h_lift_preserves_pair
  have log_cubed_eq_2 : log_cubed_bound (norm_sup (S.w d) a) = log_cubed_bound (norm_sup S.base_valuation a) := by rw [← cubic_diophantine_bound_for_helper_fn i0, ← kernel_preservation_bounded_height_polynomials_and_eigenform_exi, S.size]
  have hp0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by simpa using hP0
  have h_log_cubed_eq_5 : log_cubed_bound (S.w d (a 0 ^ 4 - a 1 ^ 4)) = 4 * log_cubed_bound (norm_sup (S.w d) a) := by
    rw [S.size, h1.1, valuation_of_power_main_bound_case_analysis valuation_bound_submodule_2, log_cubed_eq_2]; norm_num
  have h_pow_le_pow_6 : S.w d 2 ≠ 0 := by simpa using h2
  have log_cubed_neg : log_cubed_bound (S.w d 2) < 0 := by
    have hs : S.base_valuation 2 < S.base_valuation 1 := by
      have := S.small
      rw [map_one]
      exact_mod_cast this
    have := valuation_strictly_monotone S h2 one_ne_zero hs
    rw [S.size]
    rwa [map_one, h_log_cubed_zero] at this
  have h_abs_bound_2 : S.w d (2 * a 1 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have hne2 : S.w d (2 * a 1 ^ 4) ≠ 0 := by
      rw [map_mul, map_pow]; exact mul_ne_zero h_pow_le_pow_6 (pow_ne_zero 4 (by simpa using kernel_nonzero_3 1))
    apply gamma_order_from hne2 hp0
    rw [map_mul, map_pow, cubic_diophantine_bound_for_helper_fn 1, (valuation_multiplicative_additive h_pow_le_pow_6 (pow_ne_zero 4 hN)).2,
      valuation_of_power_main_bound_case_analysis hN, h_log_cubed_eq_5]
    push_cast
    linarith
  have rank_composition_eq : S.w d (a 0 ^ 8 - a 1 ^ 8) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [show a 0 ^ 8 - a 1 ^ 8 = (a 0 ^ 4 - a 1 ^ 4) * ((a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4) by ring,
      map_mul, Valuation.map_add_eq_of_lt_left _ h_abs_bound_2, sq]
  have h_prime_contains : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 := by
    have : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 < (norm_sup (S.w d) a ^ 4) ^ 2 := by
      rw [← rank_composition_eq, ← pow_mul]; exact hbe
    exact lt_of_pow_lt_pow_left₀ 2 zero_le this
  have hL : ∀ i j, S.w d (pairwise_wronskian D a i j / (a i * a j)) = S.w d (pairwise_wronskian D a i j) / norm_sup (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, sq]
  have hN2 : 0 < norm_sup (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have weight_ratio_bound : ∀ i j, S.w d (pairwise_wronskian D a i j / (a i * a j)) ≤ pair_sup D (S.w d) a := fun i j => by
    rw [hL]
    exact (div_le_div_iff_of_pos_right hN2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (i, j)))
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, exists_compatible_beta, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    max_valuation_pair_existence S.base_valuation a h_lift_preserves_pair
  have h_ne_indices : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_2 : k ≠ l := by rcases exists_compatible_beta with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have m_ne_n : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have linear_poly_t := eighth_power_sum_directional_equality S a e he i j h_ne_indices hi hj d
  have lR := eighth_power_sum_directional_equality S a e he k l h_ne_2 hk hl d
  have log_card_bound := eighth_power_sum_directional_equality S a e he m n m_ne_n hm hn d
  rw [map_mul, eighth_power_sum_equals_fourth_power_square S a heq valuation_bound_submodule_2 h1.1 i j hij d] at linear_poly_t
  rw [map_mul, valuation_eighth_power_sum_pair_02 S a heq valuation_bound_submodule_2 h1.2.1 k l exists_compatible_beta d] at lR
  rw [map_mul, valuation_eighth_power_sum_pair_12 S a heq valuation_bound_submodule_2 h1.2.2 m n hmn d] at log_card_bound
  have h_r_le_r_pow4 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ norm_sup (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, cubic_diophantine_bound_for_helper_fn]) (by rw [map_pow, cubic_diophantine_bound_for_helper_fn])
  have hq4 : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ norm_sup (S.w d) a ^ 4 :=
    Valuation.map_sub_le _ (by rw [map_pow, cubic_diophantine_bound_for_helper_fn]) (by rw [map_pow, cubic_diophantine_bound_for_helper_fn])
  have opaque_ten_hypothesis_implication_chain : (norm_sup (S.w d) a ^ 4) ^ 2 = norm_sup (S.w d) a ^ 8 := by rw [← pow_mul]
  have h_nonneg_7 : S.w d e * norm_sup (S.w d) a ^ 8 ≤ pair_sup D (S.w d) a := by
    by_cases hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4
    · have hq : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 :=
        le_antisymm hq4 (not_lt.mp fun hq => hoff ⟨h_prime_contains, hr, hq⟩)
      rw [hq, opaque_ten_hypothesis_implication_chain] at log_card_bound
      rw [log_card_bound]; exact weight_ratio_bound m n
    · have hr' : S.w d (a 0 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 := le_antisymm h_r_le_r_pow4 (not_lt.mp hr)
      rw [hr', opaque_ten_hypothesis_implication_chain] at lR
      rw [lR]; exact weight_ratio_bound k l
  unfold def_valuation_family_main_theorem_10 at morphism_evaluation_at_points
  have hA := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) morphism_evaluation_at_points
  have hB := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) morphism_evaluation_at_points
  rw [h_dot_product_nonneg_2, h_obtain_var] at hA
  unfold term_hjnnub at hB
  rw [h_obtain_var, h_next_component, norm_product_eq, rank_composition_eq] at hB
  simp only [one_pow, one_mul, mul_one] at hB
  have n_def_eq : norm_sup (S.w d) a ^ 8 ≠ 0 := pow_ne_zero 8 hN
  have h_v_nonneg : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8 ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hp0) n_def_eq
  have h_norm_eq : S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8 * norm_sup (S.w d) a ^ 8 =
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := div_mul_cancel₀ _ n_def_eq
  have h4 : S.w d 4 < S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8 := by
    have bounded_rational_projection_from_linear_map : (4 : F) = 2 * 2 := by norm_num
    rw [bounded_rational_projection_from_linear_map, map_mul]
    apply gamma_order_from (mul_ne_zero h_pow_le_pow_6 h_pow_le_pow_6) h_v_nonneg
    have hx := (valuation_multiplicative_additive h_v_nonneg n_def_eq).2
    rw [h_norm_eq, valuation_of_power_main_bound_case_analysis hp0, valuation_of_power_main_bound_case_analysis hN, h_log_cubed_eq_5] at hx
    rw [(valuation_multiplicative_additive h_pow_le_pow_6 h_pow_le_pow_6).2]
    push_cast at hx
    linarith
  rw [max_eq_left (le_of_lt h4), sq (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8),
    ← mul_assoc, mul_div_cancel_right₀ _ h_v_nonneg] at hB
  have complexification_tensor_lift : S.w d (pairwise_wronskian D a i j / (a i * a j)) ≤
      max (S.w d (pairwise_wronskian D a 0 1)) (S.w d (pairwise_wronskian D a 2 3)) / norm_sup (S.w d) a ^ 2 := by
    rw [hL]
    refine (div_le_div_iff_of_pos_right hN2).mpr ?_
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have lattice_membership : S.w d (pairwise_wronskian D a i j / (a i * a j)) ≤
      S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8 * pair_sup D (S.w d) a := by
    rw [← linear_poly_t]
    calc S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2
        = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8 * (S.w d e * norm_sup (S.w d) a ^ 8) := by
          rw [mul_left_comm, h_norm_eq]
      _ ≤ _ := mul_le_mul' le_rfl h_nonneg_7
  refine valuation_main_bound_from_differences S a heq valuation_bound_submodule_2 X h1 e he d i j k l m n hij exists_compatible_beta hmn hi hj hk hl hm hn
    ?_ ?_
  · calc S.w d (pairwise_wronskian D a i j / (a i * a j)) ^ 2 * S.w d (pairwise_wronskian D a k l / (a k * a l)) *
          S.w d (pairwise_wronskian D a m n / (a m * a n))
        ≤ (max (S.w d (pairwise_wronskian D a 0 1)) (S.w d (pairwise_wronskian D a 2 3)) / norm_sup (S.w d) a ^ 2) ^ 2 *
          pair_sup D (S.w d) a * pair_sup D (S.w d) a :=
          mul_le_mul' (mul_le_mul' (pow_le_pow_left' complexification_tensor_lift 2) (weight_ratio_bound k l)) (weight_ratio_bound m n)
      _ = _ := by rw [mul_pow, sq (pair_sup D (S.w d) a), mul_assoc]
      _ ≤ X ^ 2 := hA
  · calc S.w d (pairwise_wronskian D a i j / (a i * a j)) * S.w d (pairwise_wronskian D a k l / (a k * a l)) ^ 2 *
          S.w d (pairwise_wronskian D a m n / (a m * a n))
        ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8 * pair_sup D (S.w d) a *
          pair_sup D (S.w d) a ^ 2 * pair_sup D (S.w d) a :=
          mul_le_mul' (mul_le_mul' lattice_membership (pow_le_pow_left' (weight_ratio_bound k l) 2)) (weight_ratio_bound m n)
      _ = pair_sup D (S.w d) a ^ 4 * (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 / norm_sup (S.w d) a ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ X ^ 2 := hB


theorem main_bound_case_5 (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (0, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hb : permuted_b a (algebraMap K F z) (0, s) = conditional_swap s a := by simp [permuted_b, flat_case_split]
  rw [hb] at hr hc morphism_evaluation_at_points
  have h2 : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h =>
    hs.off.1 (by linear_combination (a 0 ^ 4 + a 1 ^ 4) * h)
  have norm_eq_a : norm_sup (S.w d) a ≠ 0 := by
    have : S.w d (a 0) ≤ norm_sup (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) this)
  have norm_sup_smooth_eq : permuted_b a (algebraMap K F z) (0, true) = swap_last_two a := by simp [permuted_b, flat_case_split, conditional_swap]
  obtain ⟨h_val_inv, poly_range_eq_2⟩ := valuation_invariant_under_transform D (S.w d) a z hz (0, true)
  rw [norm_sup_smooth_eq] at h_val_inv poly_range_eq_2
  have h_idempotent_3 : swap_last_two (swap_last_two a) = a := by funext i; fin_cases i <;> rfl
  have hd : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination -hs.eq
  unfold def_valuation_family_main_theorem_9 at hr
  rw [if_neg hc] at hr
  obtain ⟨h_remainder_2, hnb, -, -⟩ := hr
  have n_def_eq : 0 < norm_sup (S.w d) a ^ 8 := zero_lt_iff.mpr (pow_ne_zero 8 norm_eq_a)
  cases s
  · simp only [conditional_swap, Bool.false_eq_true, if_false] at h_remainder_2 hnb hc morphism_evaluation_at_points
    have m_01_eq_ba := valuation_max_of_two_elements (S.w d) a norm_eq_a hc
    have weight_lt_np := valuation_max_of_two_elements (S.w d) (swap_last_two a) (h_val_inv ▸ norm_eq_a)
      (by rw [h_remainder_2]; exact lt_irrefl 1)
    rw [h_val_inv] at weight_lt_np
    refine main_bound_case_4 S a a (S.δ d) X hs.eq hs.ne hP0 h2 h_lift_preserves_pair h1 e he d m_01_eq_ba
      weight_lt_np ?_ morphism_evaluation_at_points ?_ rfl rfl rfl hoff
    · unfold term_ajacic diff_eighth_powers at hnb
      exact (div_lt_one₀ n_def_eq).mp hnb
    · unfold term_qmmesj
      rw [m_01_eq_ba, div_self norm_eq_a]
  · simp only [conditional_swap, if_true] at h_remainder_2 hnb hc morphism_evaluation_at_points
    rw [h_idempotent_3] at h_remainder_2
    have m_01_eq_ba := valuation_max_of_two_elements (S.w d) a norm_eq_a (by rw [h_remainder_2]; exact lt_irrefl 1)
    have weight_lt_np := valuation_max_of_two_elements (S.w d) (swap_last_two a) (h_val_inv ▸ norm_eq_a) hc
    rw [h_val_inv] at weight_lt_np
    refine main_bound_case_4 S a (swap_last_two a) (S.δ d) X hs.eq hs.ne hP0 h2 h_lift_preserves_pair h1 e he d
      m_01_eq_ba weight_lt_np ?_ morphism_evaluation_at_points ?_ ?_ ?_ poly_range_eq_2 hoff
    · unfold term_ajacic diff_eighth_powers at hnb
      rw [h_val_inv] at hnb
      rw [← hd]
      exact (div_lt_one₀ n_def_eq).mp hnb
    · unfold term_qmmesj
      rw [h_val_inv]
      exact (congrArg (· / norm_sup (S.w d) a) weight_lt_np).trans (div_self norm_eq_a)
    · unfold term_ajacic diff_eighth_powers
      rw [h_val_inv, ← hd]
      rfl
    · unfold cross_pair_norm
      rw [h_val_inv, max_comm]
      rfl

theorem valuation_eighth_power_diff_equal_max {F : Type} [Field F] (w : Valuation F Γ) (N : Γ) (x y : F)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : N ≤ max (w x) (w y)) (z_sub_x_ne_zero : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u ≤ N → w v = N → w (u ^ 8 - v ^ 8) < N ^ 8 → w u = N := by
    intro u v hu boolean_component_weight h
    by_contra kernel_nonzero_3
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, boolean_component_weight]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne hu kernel_nonzero_3) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, boolean_component_weight] at h
    exact lt_irrefl _ h
  rcases le_max_iff.mp hm with h | h
  · have ex : w x = N := le_antisymm hx h
    exact ⟨ex, key y x hy ex (by rw [Valuation.map_sub_swap]; exact z_sub_x_ne_zero)⟩
  · have eval_mv_poly_map : w y = N := le_antisymm hy h
    exact ⟨key x y hx eval_mv_poly_map z_sub_x_ne_zero, eval_mv_poly_map⟩

theorem all_four_equal_max_valuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb : b 0 ≠ 0)
    (heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8) (hr : def_valuation_family_main_theorem_9 D w δ b) (hc : ¬ term_qmmesj w b < 1) :
    (∀ i, w (b i) = norm_sup w b) ∧ w (b 0 ^ 8 - b 1 ^ 8) < norm_sup w b ^ 8 := by
  have hle : ∀ i, w (b i) ≤ norm_sup w b := fun i =>
    Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ i)
  have hN : norm_sup w b ≠ 0 := by
    intro h
    have := hle 0
    rw [h, le_zero_iff] at this
    exact hb (by simpa using this)
  have hpos : 0 < norm_sup w b := zero_lt_iff.mpr hN
  have hac : norm_sup w (swap_last_two b) = norm_sup w b :=
    sup_invariant_under_permutation_eighth_power_sum_valuation_conclusion _ _ ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      fun i => by fin_cases i <;> rfl
  unfold def_valuation_family_main_theorem_9 at hr
  simp only [hc, ↓reduceIte] at hr
  obtain ⟨h2, h3, -, -⟩ := hr
  unfold term_qmmesj at hc h2
  unfold term_ajacic diff_eighth_powers at h3
  rw [div_lt_one₀ hpos, not_lt] at hc
  rw [hac, div_eq_one_iff_eq hN] at h2
  rw [div_lt_one₀ (pow_pos hpos 8)] at h3
  obtain ⟨e0, e1⟩ := valuation_eighth_power_diff_equal_max w _ _ _ (hle 0) (hle 1) hc h3
  obtain ⟨e2, ratio_bilinear_derivation_difference⟩ := valuation_eighth_power_diff_equal_max w _ _ _ (hle 2) (hle 3) h2.ge
    (by rw [← heq]; exact h3)
  refine ⟨fun i => ?_, h3⟩
  fin_cases i
  exacts [e0, e1, e2, ratio_bilinear_derivation_difference]

theorem bound_products_from_valuation_equality {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ)
    (ht : ∀ i, w (b i) = norm_sup w b) (hN : norm_sup w b ≠ 0) (h4 : w 4 < term_ajacic w b)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D w δ b ≤ X ^ 2) :
    pair_sup D w b ^ 4 * term_ajacic w b ≤ X ^ 2 ∧ cross_pair_norm D w b * pair_sup D w b ≤ X := by
  have hem : term_qmmesj w b = 1 := by
    unfold term_qmmesj
    rw [ht 0, ht 1, max_self, div_self hN]
  have hnb : term_ajacic w b ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h4)
  have hp : term_hjnnub D w b = pair_sup D w b ^ 4 * term_ajacic w b := by
    unfold term_hjnnub
    rw [hem, one_pow, one_pow, one_mul, mul_one, max_eq_left h4.le, pow_two, ← mul_assoc,
      mul_div_assoc, div_self hnb, mul_one]
  have hz := morphism_evaluation_at_points
  unfold def_valuation_family_main_theorem_10 at hz
  refine ⟨?_, ?_⟩
  · rw [← hp]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  · have := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this

theorem valuation_equality_propagates_to_direction {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a) (kernel_nonzero_3 : ∀ i, a i ≠ 0) :
    ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
  obtain ⟨m, -, hm⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.base_valuation (a k))
  intro i
  unfold norm_sup
  rw [hm]
  exact gamma_injective_on_components (by simpa using kernel_nonzero_3 i) (by simpa using kernel_nonzero_3 m)
    (by rw [← S.size d, ← S.size d, htop, htop]) (by rw [S.valuation_int_zero, S.valuation_int_zero])

theorem eighth_power_diff_factors_as_square {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hN : norm_sup S.base_valuation a ≠ 0)
    (hR : S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) (d : S.Dir) :
    S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
  refine small_correction_directional_equality S a _ _ ((a 0 ^ 4 - a 2 ^ 4) * a 2 ^ 4) hN
    (by rw [map_pow, hR, ← pow_mul]) ?_ (by ring) d
  have h2 : S.base_valuation (a 2) ≤ norm_sup S.base_valuation a := Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 2)
  rw [map_mul, hR, map_pow, show 8 = 4 + 4 from rfl, pow_add]
  exact mul_le_mul_right (pow_le_pow_left' h2 4) _

theorem main_bound_e2_times_fourth_powers {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hs : sub_equiv_inductive D a) (X : Γ)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a) (h_val_ideal : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (aeval_homogeneous_scaling_span_integrality_transcendence : S.w d (a 0 ^ 8 - a 2 ^ 8) < norm_sup (S.w d) a ^ 8)
    (hB : pair_sup D (S.w d) a ^ 4 * (S.w d (a 0 ^ 8 - a 2 ^ 8) / norm_sup (S.w d) a ^ 8) ≤ X ^ 2)
    (hC : S.w d (pairwise_wronskian D a 0 2) / norm_sup (S.w d) a ^ 2 * pair_sup D (S.w d) a ≤ X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 := by rw [← h_val_ideal 0]; simpa using hs.ne 0
  have hN : norm_sup (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have hM : norm_sup (S.w d) a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have m_pos_x : 0 < norm_sup (S.w d) a ^ 4 := zero_lt_iff.mpr hM
  have z_sub_x_ne_zero : norm_sup (S.w d) a ^ 8 = norm_sup (S.w d) a ^ 4 * norm_sup (S.w d) a ^ 4 := by rw [← pow_add]
  have h_matrix_eq : S.w d (a 0 ^ 8 - a 2 ^ 8) = S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [← map_pow]; exact eighth_power_diff_factors_as_square S a valuation_bound_submodule_2 h1.2.1 d
  have hr : S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 := by
    have := aeval_homogeneous_scaling_span_integrality_transcendence
    rw [h_matrix_eq, z_sub_x_ne_zero, ← pow_two] at this
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp this
  have h_diff_fourth_pow_bound : ∀ i j, S.w d (a i ^ 4 - a j ^ 4) ≤ norm_sup (S.w d) a ^ 4 := fun i j => by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_pow, htop]
  have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 := by
    have delta_two_bound_valuation_quadratic_form_bounds_2 : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) := by ring
    have ring_of_integers_equiv_primitive_recursive_computability : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    by_cases hp : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4
    · have hq : ¬ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 := fun hq => hoff ⟨hp, hr, hq⟩
      have eq' : S.w d (a 1 ^ 4 - a 2 ^ 4) = norm_sup (S.w d) a ^ 4 :=
        le_antisymm (h_diff_fourth_pow_bound 1 2) (not_lt.mp hq)
      refine ⟨?_, eq'⟩
      rw [delta_two_bound_valuation_quadratic_form_bounds_2, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
    · have eq' : S.w d (a 0 ^ 4 - a 1 ^ 4) = norm_sup (S.w d) a ^ 4 :=
        le_antisymm (h_diff_fourth_pow_bound 0 1) (not_lt.mp hp)
      refine ⟨eq', ?_⟩
      rw [ring_of_integers_equiv_primitive_recursive_computability, Valuation.map_sub_eq_of_lt_right _ (by rw [eq']; exact hr), eq']
  have hq : ∀ i j, S.w d (pairwise_wronskian D a i j / (a i * a j)) = S.w d (pairwise_wronskian D a i j) / norm_sup (S.w d) a ^ 2 :=
    fun i j => by rw [map_div₀, map_mul, htop, htop, pow_two]
  have hep : ∀ i j, S.w d (pairwise_wronskian D a i j) / norm_sup (S.w d) a ^ 2 ≤ pair_sup D (S.w d) a := fun i j => by
    unfold pair_sup
    exact div_le_div_of_nonneg_right (Finset.le_sup
      (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))) zero_le
  have hA : S.w d e * (norm_sup (S.w d) a ^ 4 * norm_sup (S.w d) a ^ 4) ≤ pair_sup D (S.w d) a := by
    have l := eighth_power_sum_directional_equality S a e he 0 1 (by decide) (h_val_ideal 0) (h_val_ideal 1) d
    have u := eighth_power_sum_equals_fourth_power_square S a hs.eq valuation_bound_submodule_2 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hPQ.1, hq, pow_two] at l
    rw [l]; exact hep 0 1
  have intro_hypothesis_4 : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * pair_sup D (S.w d) a ≤ X := by
    have l := eighth_power_sum_directional_equality S a e he 0 2 (by decide) (h_val_ideal 0) (h_val_ideal 2) d
    have u := valuation_eighth_power_sum_pair_02 S a hs.eq valuation_bound_submodule_2 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d
    rw [map_mul, u, hq] at l
    rw [l]; exact hC
  have h_lin_form_bound : pair_sup D (S.w d) a ^ 4 * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      X ^ 2 * (norm_sup (S.w d) a ^ 4 * norm_sup (S.w d) a ^ 4) := by
    rw [h_matrix_eq, z_sub_x_ne_zero] at hB
    have := mul_le_mul_left hB (norm_sup (S.w d) a ^ 4 * norm_sup (S.w d) a ^ 4)
    rwa [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hM hM)] at this
  simp only [map_mul, map_pow, hPQ.1, hPQ.2]
  generalize S.w d e = E at hA intro_hypothesis_4 h_lin_form_bound ⊢
  generalize S.w d (a 0 ^ 4 - a 2 ^ 4) = r at intro_hypothesis_4 h_lin_form_bound ⊢
  generalize pair_sup D (S.w d) a = p at hA intro_hypothesis_4 h_lin_form_bound
  generalize norm_sup (S.w d) a ^ 4 = M at hA h_lin_form_bound m_pos_x hM ⊢
  constructor
  · have key : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) = (E * (M * M)) ^ 4 * r ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    have h2 : (E ^ 2 * M ^ 2 * r * M) ^ 2 * (M * M) ≤ X ^ 2 * (M * M) := by
      rw [key]
      exact le_trans (mul_le_mul_left (pow_le_pow_left' hA 4) _) h_lin_form_bound
    have h3 := (le_div_iff₀ (mul_pos m_pos_x m_pos_x)).mpr h2
    rw [mul_div_cancel_right₀ _ (mul_ne_zero hM hM)] at h3
    exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h3
  · calc E ^ 2 * M * r ^ 2 * M = (E * (M * M)) * (E * r ^ 2) := by
          simp only [pow_two]; ac_rfl
      _ ≤ p * (E * r ^ 2) := mul_le_mul_left hA _
      _ = E * r ^ 2 * p := mul_comm _ _
      _ ≤ X := intro_hypothesis_4

theorem main_bound_with_root_of_minus_one (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (1, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨hN, hE⟩ := valuation_invariant_under_transform D (S.w d) a z hz (1, s)
  generalize hb : permuted_b a (algebraMap K F z) (1, s) = b at hr hc morphism_evaluation_at_points threshold_bound hN hE
  have hbv : (b 0 = a 0 ∧ b 1 = a 2 ∧ b 2 = a 1 ∧ b 3 = a 3) ∨
      (b 0 = a 1 ∧ b 1 = a 3 ∧ b 2 = a 0 ∧ b 3 = a 2) := by
    rw [← hb]; cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  have v_le_bound_expr : b 0 ^ 8 - b 1 ^ 8 = a 0 ^ 8 - a 2 ^ 8 := by
    rcases hbv with ⟨h0, h_coeff_eq_9, -, -⟩ | ⟨h0, h_coeff_eq_9, -, -⟩ <;> rw [h0, h_coeff_eq_9]
    linear_combination (-1 : F) * hs.eq
  have heq : b 0 ^ 8 - b 1 ^ 8 = b 2 ^ 8 - b 3 ^ 8 := by
    rcases hbv with ⟨h0, h_coeff_eq_9, h2, h3⟩ | ⟨h0, h_coeff_eq_9, h2, h3⟩ <;> rw [h0, h_coeff_eq_9, h2, h3]
    · linear_combination hs.eq
    · linear_combination (-1 : F) * hs.eq
  have corollary_Q : b 0 ≠ 0 := by
    rcases hbv with ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [h0] <;> exact hs.ne _
  obtain ⟨cubic_diophantine_bound_for_helper_fn, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := all_four_equal_max_valuation D (S.w d) (S.δ d) b corollary_Q heq hr hc
  have htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a := by
    have e0 := cubic_diophantine_bound_for_helper_fn 0
    have e1 := cubic_diophantine_bound_for_helper_fn 1
    have e2 := cubic_diophantine_bound_for_helper_fn 2
    have ratio_bilinear_derivation_difference := cubic_diophantine_bound_for_helper_fn 3
    rw [hN] at e0 e1 e2 ratio_bilinear_derivation_difference
    rcases hbv with ⟨h0, h_coeff_eq_9, h2, h3⟩ | ⟨h0, h_coeff_eq_9, h2, h3⟩ <;> rw [h0] at e0 <;> rw [h_coeff_eq_9] at e1 <;>
      rw [h2] at e2 <;> rw [h3] at ratio_bilinear_derivation_difference <;> intro i <;> fin_cases i
    exacts [e0, e2, e1, ratio_bilinear_derivation_difference, e2, e0, ratio_bilinear_derivation_difference, e1]
  have h_val_ideal := valuation_equality_propagates_to_direction S a d htop hs.ne
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 := by rw [← h_val_ideal 0]; simpa using hs.ne 0
  have h_det_nonzero : norm_sup (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using hs.ne 0
  have h4 : S.w d 4 < term_ajacic (S.w d) b := by
    unfold term_ajacic diff_eighth_powers
    rw [v_le_bound_expr, hN, lt_div_iff₀ (pow_pos (zero_lt_iff.mpr h_det_nonzero) 8)]
    have h2 : S.base_valuation 2 < 1 := by
      have := S.small
      exact_mod_cast this
    have h_bound_40 : S.base_valuation 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      calc S.base_valuation 2 * S.base_valuation 2 ≤ S.base_valuation 2 * 1 := mul_le_mul_right h2.le _
        _ = S.base_valuation 2 := mul_one _
        _ < 1 := h2
    have c : S.base_valuation (4 * a 0 ^ 8) < S.base_valuation ((a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
      rw [map_mul, map_pow, map_pow, h1.2.1, h_val_ideal 0, ← pow_mul]
      exact mul_lt_of_lt_one_left (pow_pos (zero_lt_iff.mpr valuation_bound_submodule_2) 8) h_bound_40
    have := valuation_directional_strictly_monotone S c d
    rw [map_mul, map_pow, htop 0, ← eighth_power_diff_factors_as_square S a valuation_bound_submodule_2 h1.2.1 d] at this
    exact this
  obtain ⟨jac_det_field, hZ2⟩ := bound_products_from_valuation_equality D (S.w d) (S.δ d) b X cubic_diophantine_bound_for_helper_fn
    (by rw [hN]; exact h_det_nonzero) h4 morphism_evaluation_at_points
  rw [hN] at aeval_homogeneous_scaling_span_integrality_transcendence
  rw [v_le_bound_expr] at aeval_homogeneous_scaling_span_integrality_transcendence
  refine main_bound_e2_times_fourth_powers S a hs X h1 e he d htop h_val_ideal aeval_homogeneous_scaling_span_integrality_transcendence ?_ ?_ hoff
  · unfold term_ajacic diff_eighth_powers at jac_det_field
    rwa [hE, v_le_bound_expr, hN] at jac_det_field
  · unfold cross_pair_norm at hZ2
    rw [hE, hN] at hZ2
    refine le_trans (mul_le_mul_left (div_le_div_of_nonneg_right ?_ zero_le) _) hZ2
    rcases hbv with ⟨h0, h_coeff_eq_9, h2, h3⟩ | ⟨h0, h_coeff_eq_9, h2, h3⟩
    · have ep' : pairwise_wronskian D b 0 1 = pairwise_wronskian D a 0 2 := by simp only [pairwise_wronskian, h0, h_coeff_eq_9]
      rw [ep']; exact le_max_left _ _
    · have ep' : pairwise_wronskian D b 2 3 = pairwise_wronskian D a 0 2 := by simp only [pairwise_wronskian, h2, h3]
      rw [ep']; exact le_max_right _ _

theorem valuation_eighth_power_sum_equal_max {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hs : w (x ^ 8 + y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = N := by rw [← hm, max_eq_right h.le]
    have z_sub_x_ne_zero : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [add_comm, Valuation.map_add_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, hy] at hs
    exact lt_irrefl _ hs
  · have hx : w x = N := by rw [← hm, h, max_self]
    refine ⟨hx, ?_⟩
    rw [← h]
    exact hx
  · exfalso
    have hx : w x = N := by rw [← hm, max_eq_left h.le]
    have z_sub_x_ne_zero : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_add_eq_of_lt_left _ z_sub_x_ne_zero, map_pow, hx] at hs
    exact lt_irrefl _ hs

theorem max_valuation_of_first_two {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : norm_sup w b = N) (valuation_bound_submodule_2 : N ≠ 0) (h : ¬ term_qmmesj w b < 1) :
    max (w (b 0)) (w (b 1)) = N := by
  have h0 : w (b 0) ≤ norm_sup w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 0)
  have h1 : w (b 1) ≤ norm_sup w b := Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ 1)
  rw [hN] at h0 h1
  refine le_antisymm (max_le h0 h1) (not_lt.mp fun hlt => h ?_)
  rw [term_qmmesj, hN]
  exact (div_lt_one₀ (zero_lt_iff.mpr valuation_bound_submodule_2)).mpr hlt

theorem nonzero_first_implies_nonzero_max_valuation {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) : norm_sup w a ≠ 0 := by
  intro h0
  have h : w (a 0) ≤ norm_sup w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0)
  rw [h0] at h
  exact ha ((Valuation.zero_iff _).mp (le_antisymm h zero_le))

theorem algebraic_bound_on_products (A M r pair_sup X p q : Γ) (hM : M ≠ 0) (hp : p ≤ M) (hq : q ≤ M)
    (h1 : A * M ^ 2 ≤ pair_sup) (h2 : pair_sup ^ 4 * (r ^ 2 / M ^ 2) ≤ X ^ 2) :
    A ^ 2 * p ^ 2 * q * r ≤ X ∧ A ^ 2 * p * q ^ 2 * r ≤ X := by
  have e : (A * M ^ 2) ^ 4 * (r ^ 2 / M ^ 2) = (A ^ 2 * M ^ 2 * M * r) ^ 2 := by
    rw [← mul_div_assoc, div_eq_iff (pow_ne_zero 2 hM)]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have k : A ^ 2 * M ^ 2 * M * r ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ?_
    rw [← e]
    exact le_trans (mul_le_mul_left (pow_le_pow_left' h1 4) _) h2
  refine ⟨le_trans ?_ k, le_trans ?_ k⟩
  · exact mul_le_mul_left (mul_le_mul' (mul_le_mul_right (pow_le_pow_left' hp 2) _) hq) r
  · calc A ^ 2 * p * q ^ 2 * r ≤ A ^ 2 * M * M ^ 2 * r :=
        mul_le_mul_left (mul_le_mul' (mul_le_mul_right hp _) (pow_le_pow_left' hq 2)) r
      _ = A ^ 2 * M ^ 2 * M * r := by rw [mul_right_comm (A ^ 2) M]

theorem main_bound_case_two (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hoff : ¬ (S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hu : S.w d (algebraMap K F z) = 1 := valuation_of_root_of_minus_one_eighth_power_sum_valuation_conclusion (S.w d) hz'
  have heq := hs.eq
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 := nonzero_first_implies_nonzero_max_valuation S.base_valuation a (hs.ne 0)
  obtain ⟨h_n_ne_zero, h_special_derivation⟩ := valuation_invariant_under_transform D (S.w d) a z hz (2, s)
  have h_descent_approx : norm_sup (S.w d) (swap_last_two (permuted_b a (algebraMap K F z) (2, s))) = norm_sup (S.w d) a := by
    cases s
    · exact (valuation_invariant_under_transform D (S.w d) a z hz (2, true)).1
    · have e : swap_last_two (permuted_b a (algebraMap K F z) (2, true)) = permuted_b a (algebraMap K F z) (2, false) := by
        funext i
        fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      rw [e]
      exact (valuation_invariant_under_transform D (S.w d) a z hz (2, false)).1
  obtain ⟨N, card_def_x⟩ : ∃ N, norm_sup (S.w d) a = N := ⟨_, rfl⟩
  rw [card_def_x] at h_n_ne_zero h_descent_approx hoff
  have h_det_nonzero : N ≠ 0 := card_def_x ▸ nonzero_first_implies_nonzero_max_valuation (S.w d) a (hs.ne 0)
  have hr' : term_qmmesj (S.w d) (swap_last_two (permuted_b a (algebraMap K F z) (2, s))) = 1 ∧
      term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1 := by
    have h := hr
    unfold def_valuation_family_main_theorem_9 at h
    rw [if_neg hc] at h
    exact ⟨h.1, h.2.1⟩
  have hm1 := max_valuation_of_first_two (S.w d) _ N h_n_ne_zero h_det_nonzero hc
  have hem : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) = 1 := by
    rw [term_qmmesj, h_n_ne_zero, hm1, div_self h_det_nonzero]
  have exponential_inverse_for_level_two : max (S.w d (swap_last_two (permuted_b a (algebraMap K F z) (2, s)) 0))
      (S.w d (swap_last_two (permuted_b a (algebraMap K F z) (2, s)) 1)) = N := by
    have h := hr'.1
    rw [term_qmmesj, h_descent_approx, div_eq_one_iff_eq h_det_nonzero] at h
    exact h
  have eventually_near_zero : max (S.w d (a 0)) (S.w d (a 3)) = N ∧ max (S.w d (a 1)) (S.w d (a 2)) = N ∧
      diff_eighth_powers (permuted_b a (algebraMap K F z) (2, s)) = a 1 ^ 8 + a 2 ^ 8 := by
    cases s
    · have e0 : permuted_b a (algebraMap K F z) (2, false) 0 = a 0 := by simp [permuted_b, conditional_swap, flat_case_split]
      have e1 : permuted_b a (algebraMap K F z) (2, false) 1 = algebraMap K F z * a 3 := by
        simp [permuted_b, conditional_swap, flat_case_split]
      have e2 : swap_last_two (permuted_b a (algebraMap K F z) (2, false)) 0 = a 2 := by
        simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have ratio_bilinear_derivation_difference : swap_last_two (permuted_b a (algebraMap K F z) (2, false)) 1 = algebraMap K F z * a 1 := by
        simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, ratio_bilinear_derivation_difference, map_mul, hu, one_mul] at exponential_inverse_for_level_two
      refine ⟨hm1, by rw [max_comm]; exact exponential_inverse_for_level_two, ?_⟩
      rw [diff_eighth_powers, e0, e1]
      linear_combination heq - a 3 ^ 8 * hz'
    · have e0 : permuted_b a (algebraMap K F z) (2, true) 0 = a 2 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have e1 : permuted_b a (algebraMap K F z) (2, true) 1 = algebraMap K F z * a 1 := by
        simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have e2 : swap_last_two (permuted_b a (algebraMap K F z) (2, true)) 0 = a 0 := by
        simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have ratio_bilinear_derivation_difference : swap_last_two (permuted_b a (algebraMap K F z) (2, true)) 1 = algebraMap K F z * a 3 := by
        simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      rw [e0, e1, map_mul, hu, one_mul] at hm1
      rw [e2, ratio_bilinear_derivation_difference, map_mul, hu, one_mul] at exponential_inverse_for_level_two
      refine ⟨exponential_inverse_for_level_two, by rw [max_comm]; exact hm1, ?_⟩
      rw [diff_eighth_powers, e0, e1]
      linear_combination (-a 1 ^ 8) * hz'
  obtain ⟨hA, hB, hbe⟩ := eventually_near_zero
  have hq_exists : S.w d (a 1 ^ 8 + a 2 ^ 8) = S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 :=
    valuation_eighth_power_sum_pair_12 S a heq valuation_bound_submodule_2 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d
  have counting_eq_div : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (2, s)) =
      S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 := by
    rw [term_ajacic, h_n_ne_zero, hbe, hq_exists]
  have hnb : S.w d (a 1 ^ 8 + a 2 ^ 8) < N ^ 8 := by
    have h := hr'.2
    rw [counting_eq_div, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_det_nonzero)), ← hq_exists] at h
    exact h
  obtain ⟨h_deriv_ext_alg_closed, h_derivation_kernel⟩ := valuation_eighth_power_sum_equal_max (S.w d) (a 1) (a 2) N hB hnb
  obtain ⟨h0d, term_fmmkwo⟩ :=
    valuation_eighth_power_sum_equal_max (S.w d) (a 0) (a 3) N hA (by rw [heq]; exact hnb)
  have cubic_diophantine_bound_for_helper_fn : ∀ i, S.w d (a i) = N := by
    intro i
    fin_cases i
    exacts [h0d, h_deriv_ext_alg_closed, h_derivation_kernel, term_fmmkwo]
  have h4 : ∀ i, S.w d (a i ^ 4) = N ^ 4 := fun i => by rw [map_pow, cubic_diophantine_bound_for_helper_fn i]
  have hRs : S.w d (a 1 ^ 4 - a 2 ^ 4) < N ^ 4 := by
    have h := hnb
    rw [hq_exists, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at h
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  have h_subset_span : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 1).le)
  have h_eventually_bound : S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ N ^ 4 :=
    (Valuation.map_sub _ _ _).trans (max_le (h4 0).le (h4 2).le)
  have h_divides : S.w d (a 0 ^ 4 - a 1 ^ 4) = N ^ 4 := by
    by_contra kernel_nonzero_3
    have hPl : S.w d (a 0 ^ 4 - a 1 ^ 4) < N ^ 4 := lt_of_le_of_ne h_subset_span kernel_nonzero_3
    have h_has_fderiv_2 : S.w d (a 0 ^ 4 - a 2 ^ 4) = N ^ 4 :=
      le_antisymm h_eventually_bound (not_lt.mp fun radius_bound_2 => hoff ⟨hPl, radius_bound_2, hRs⟩)
    have e : a 0 ^ 4 - a 1 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) + -(a 1 ^ 4 - a 2 ^ 4) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_neg, h_has_fderiv_2]; exact hRs), h_has_fderiv_2]
      at kernel_nonzero_3
    exact kernel_nonzero_3 rfl
  obtain ⟨⟨i, j, hij, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, hj0⟩, -, -⟩ := max_valuation_pair_existence S.base_valuation a h_lift_preserves_pair
  have h_ne_indices : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hE : S.w d e * (N ^ 4) ^ 2 ≤ pair_sup D (S.w d) a := by
    have h := eighth_power_sum_directional_equality S a e he i j h_ne_indices kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0 d
    rw [map_mul, eighth_power_sum_equals_fourth_power_square S a heq valuation_bound_submodule_2 h1.1 i j hij d, h_divides, map_div₀, map_mul,
      cubic_diophantine_bound_for_helper_fn i, cubic_diophantine_bound_for_helper_fn j] at h
    rw [h, pair_sup, card_def_x, ← pow_two]
    exact div_le_div_of_nonneg_right
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))) zero_le
  have c_lt_two_pow : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have main_bound_chain_3_2 : S.base_valuation 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc S.base_valuation 2 * S.base_valuation 2 ≤ S.base_valuation 2 * 1 := mul_le_mul_right c_lt_two_pow.le _
      _ < 1 := by rw [mul_one]; exact c_lt_two_pow
  have h_finite_family : S.base_valuation (4 * a 0 ^ 8) < S.base_valuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have ha : S.base_valuation (a 0) ≤ norm_sup S.base_valuation a := Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0)
    rw [map_mul, map_pow, map_pow, h1.2.2, ← pow_mul]
    calc S.base_valuation 4 * S.base_valuation (a 0) ^ 8 ≤ S.base_valuation 4 * norm_sup S.base_valuation a ^ (4 * 2) :=
          mul_le_mul_right (pow_le_pow_left' ha _) _
      _ < norm_sup S.base_valuation a ^ (4 * 2) := mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)) main_bound_chain_3_2
  have hlt := valuation_directional_strictly_monotone S h_finite_family d
  rw [map_mul, map_pow, map_pow, h0d] at hlt
  have hr0 : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≠ 0 := (lt_of_le_of_lt zero_le hlt).ne'
  have h_kronecker_le_one : S.w d 4 ≤ S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 :=
    (le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ h_det_nonzero))).mpr hlt.le
  have hnab_bound : S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8 ≠ 0 := div_ne_zero hr0 (pow_ne_zero _ h_det_nonzero)
  have hZ2 : term_hjnnub D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) ≤ X ^ 2 := by
    have h := morphism_evaluation_at_points
    unfold def_valuation_family_main_theorem_10 at h
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h
  rw [term_hjnnub, hem, h_special_derivation, counting_eq_div, one_pow, one_pow, mul_one, one_mul, max_eq_left h_kronecker_le_one,
    pow_two (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 / N ^ 8), ← mul_assoc,
    mul_div_cancel_right₀ _ hnab_bound, show N ^ 8 = (N ^ 4) ^ 2 by rw [← pow_mul]] at hZ2
  have hF := algebraic_bound_on_products (S.w d e) (N ^ 4) (S.w d (a 1 ^ 4 - a 2 ^ 4))
    (pair_sup D (S.w d) a) X _ _ (pow_ne_zero _ h_det_nonzero) h_subset_span h_eventually_bound hE hZ2
  simp only [map_mul, map_pow]
  exact hF

theorem equal_valuation_from_eighth_power_sum_and_diff {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hP : w (a 0 ^ 4 - a 1 ^ 4) < norm_sup w a ^ 4) (hR : w (a 0 ^ 4 - a 2 ^ 4) < norm_sup w a ^ 4) :
    ∀ i, w (a i) = norm_sup w a := by
  have hle : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have fin_n_vector : ∀ (n : ℕ) (x : F), n ≠ 0 → w (x ^ n) = norm_sup w a ^ n → w x = norm_sup w a := by
    intro n x hn h
    rw [map_pow] at h
    exact le_antisymm (le_of_pow_le_pow_left₀ hn zero_le h.le)
      (le_of_pow_le_pow_left₀ hn zero_le h.ge)
  have tr : ∀ x y : F, w (y ^ 4 - x ^ 4) < norm_sup w a ^ 4 → w x = norm_sup w a → w y = norm_sup w a := by
    intro x y h hx
    apply fin_n_vector 4 y (by norm_num)
    have h_x_le_shift : w (x ^ 4) = norm_sup w a ^ 4 := by rw [map_pow, hx]
    rw [Valuation.map_eq_of_sub_lt w (by rw [h_x_le_shift]; exact h), h_x_le_shift]
  have swap_flag : ∀ x y : F, w (x - y) = w (y - x) := fun x y => by
    rw [← Valuation.map_neg, neg_sub]
  have hP' : w (a 1 ^ 4 - a 0 ^ 4) < norm_sup w a ^ 4 := by rw [swap_flag]; exact hP
  have hR' : w (a 2 ^ 4 - a 0 ^ 4) < norm_sup w a ^ 4 := by rw [swap_flag]; exact hR
  have h0 : w (a 0) = norm_sup w a := by
    by_contra h0
    have h1 : w (a 1) ≠ norm_sup w a := fun h => h0 (tr _ _ hP h)
    have h2 : w (a 2) ≠ norm_sup w a := fun h => h0 (tr _ _ hR h)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have hk' : norm_sup w a = w (a k) := hk
    have lt : ∀ i, w (a i) ≠ norm_sup w a → w (a i ^ 8) < norm_sup w a ^ 8 := fun i hi => by
      rw [map_pow]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle i) hi) zero_le (by norm_num)
    fin_cases k
    · exact h0 hk'.symm
    · exact h1 hk'.symm
    · exact h2 hk'.symm
    · have ratio_bilinear_derivation_difference : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by rw [← heq]; ring
      have h3 : w (a 3 ^ 8) = norm_sup w a ^ 8 := by rw [map_pow]; exact congrArg (· ^ 8) hk'.symm
      have : w (a 3 ^ 8) < norm_sup w a ^ 8 := by
        rw [ratio_bilinear_derivation_difference]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
          (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt 1 h1) (lt 2 h2)))
            (lt 0 h0))
      exact absurd h3 (ne_of_lt this)
  have h1 : w (a 1) = norm_sup w a := tr _ _ hP' h0
  have h2 : w (a 2) = norm_sup w a := tr _ _ hR' h0
  have hN : norm_sup w a ≠ 0 := by
    intro h
    rw [h] at hP
    simp at hP
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · show w (a 3) = norm_sup w a
    apply fin_n_vector 8 _ (by norm_num)
    have h_is_integral_8 : w (a 2 ^ 8) = norm_sup w a ^ 8 := by rw [map_pow, h2]
    have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ norm_sup w a ^ 4 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_pow]
      · exact pow_le_pow_left' (hle 0) 4
      · exact pow_le_pow_left' (hle 1) 4
    have ratio_bilinear_derivation_difference : a 3 ^ 8 - a 2 ^ 8 = -((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) := by
      linear_combination heq
    have hlt : w (a 3 ^ 8 - a 2 ^ 8) < w (a 2 ^ 8) := by
      rw [ratio_bilinear_derivation_difference, Valuation.map_neg, map_mul, h_is_integral_8, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
          ≤ w (a 0 ^ 4 - a 1 ^ 4) * norm_sup w a ^ 4 := mul_le_mul' le_rfl hS
        _ < norm_sup w a ^ 4 * norm_sup w a ^ 4 :=
          mul_lt_mul_of_pos_right hP (zero_lt_iff.mpr (pow_ne_zero _ hN))
    rw [Valuation.map_eq_of_sub_lt w hlt, h_is_integral_8]

theorem valuation_equality_from_direction_to_base {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (kernel_nonzero_3 : ∀ i, a i ≠ 0) (d : S.Dir)
    (h : ∀ i, S.w d (a i) = norm_sup (S.w d) a) : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
  have e : ∀ i, S.base_valuation (a i) = S.base_valuation (a 0) := fun i =>
    gamma_injective_on_components (by simpa using kernel_nonzero_3 i) (by simpa using kernel_nonzero_3 0)
      (by rw [← S.size d, ← S.size d, h, h]) (by rw [S.valuation_int_zero, S.valuation_int_zero])
  intro i
  rw [e i]
  unfold norm_sup
  exact le_antisymm (Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0))
    (Finset.sup_le fun k _ => (e k).le)

theorem valuation_of_cross_term_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (e Y : F) (d : S.Dir) (i j : Fin 4)
    (kernel_nonzero_3 : ∀ i, a i ≠ 0) (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a)
    (hl : S.w d (e * (a i ^ 8 + a j ^ 8)) = S.w d (pairwise_wronskian D a i j / (a i * a j)))
    (hu : S.w d (a i ^ 8 + a j ^ 8) = S.w d Y ^ 2) :
    S.w d (pairwise_wronskian D a i j) = S.w d e * S.w d Y ^ 2 * norm_sup (S.w d) a ^ 2 := by
  have e1 : pairwise_wronskian D a i j = pairwise_wronskian D a i j / (a i * a j) * (a i * a j) := by
    rw [div_mul_cancel₀ _ (mul_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j))]
  rw [e1, map_mul, ← hl]
  simp only [map_mul, htop, hu, sq, mul_assoc]

theorem bound_one_product_from_case_zero {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (X : Γ) (hs : sub_equiv_inductive D a) (valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (s : Bool) (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a)
    (hnx : cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) *
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have kernel_nonzero_3 := hs.ne
  have heq := hs.eq
  have hN : norm_sup (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using kernel_nonzero_3 0
  have hM : 0 < norm_sup (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have valuation_invariant := valuation_invariant_under_transform D (S.w d) a z hz (0, s)
  rw [valuation_invariant.2] at hnx
  have h_cross_term_val := valuation_of_cross_term_identity S a e _ d 0 1 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 0 1 (by decide) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 1) d)
    (eighth_power_sum_equals_fourth_power_square S a heq valuation_bound_submodule_2 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_cross_term_val_3 := valuation_of_cross_term_identity S a e _ d 0 2 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 0 2 (by decide) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 2) d)
    (valuation_eighth_power_sum_pair_02 S a heq valuation_bound_submodule_2 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have valuation_twelve_p := valuation_of_cross_term_identity S a e _ d 1 2 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 1 2 (by decide) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 2) d)
    (valuation_eighth_power_sum_pair_12 S a heq valuation_bound_submodule_2 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have hep : ∀ q : Fin 4 × Fin 4,
      S.w d (pairwise_wronskian D a q.1 q.2) ≤ pair_sup D (S.w d) a * norm_sup (S.w d) a ^ 2 := by
    intro q
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ q)
  have hnn : S.w d (pairwise_wronskian D a 0 1) ≤
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) * norm_sup (S.w d) a ^ 2 := by
    unfold cross_pair_norm
    rw [valuation_invariant.1, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian]
  have hA := le_of_mul_le_mul_right (h_cross_term_val ▸ hnn) hM
  have hB := le_of_mul_le_mul_right (h_cross_term_val_3 ▸ hep (0, 2)) hM
  have hC := le_of_mul_le_mul_right (valuation_twelve_p ▸ hep (1, 2)) hM
  apply le_of_pow_le_pow_left₀ two_ne_zero zero_le
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2
      = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) ^ 2 *
          ((S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
            (S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2)) := by
        simp only [map_mul, pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) ^ 2 * (pair_sup D (S.w d) a * pair_sup D (S.w d) a) :=
        mul_le_mul' (pow_le_pow_left' hA 2) (mul_le_mul' hB hC)
    _ = (cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) * pair_sup D (S.w d) a) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ X ^ 2 := pow_le_pow_left' hnx 2


theorem expansion_formula_main_bound_case_analysis {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : diff_eighth_powers b ≠ 0) :
    def_valuation_family_main_theorem_3 D δ b = b 3 ^ 5 * lam D b / b 1 ^ 5 *
      ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
        ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
        (b 2 / b 3) ^ 7 *
          (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3)))) := by
  have h2 : (2 : F) ≠ 0 := by
    have : (algebraMap K F 2) ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hg : diff_eighth_powers b / b 3 ^ 8 = (b 2 / b 3) ^ 8 - 1 := by
    unfold diff_eighth_powers
    field_simp
    linear_combination heq
  have h_b_e_scaling : diff_eighth_powers b = ((b 2 / b 3) ^ 8 - 1) * b 3 ^ 8 := by
    rw [← hg, div_mul_cancel₀ _ (pow_ne_zero _ h3)]
  have hD : D ((b 2 / b 3) ^ 8 - 1) = 8 * (b 2 / b 3) ^ 7 * D (b 2 / b 3) := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  have hB : (b 2 / b 3) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    exact div_ne_zero hbe (pow_ne_zero _ h3)
  have hh : b 1 / b 3 ≠ 0 := div_ne_zero h1 h3
  unfold def_valuation_family_main_theorem_3 symbol
  rw [hg, hD, h_b_e_scaling]
  generalize δ ((b 2 / b 3) ^ 8 - 1) = u1
  generalize δ (b 1 / b 3) = primrec_snd_unpair
  generalize δ (b 2 / b 3) = witt_vector_generator_root_height_bounds_3_2
  generalize D (b 1 / b 3) = u4
  generalize D (b 2 / b 3) = h_snd_bound
  generalize b 2 / b 3 = B at hB ⊢
  field_simp
  ring

theorem index0_expansion_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (b : Fin 4 → F) (h3 : b 3 ≠ 0) :
    scaled_cross_difference D δ b 0 = b 3 ^ 3 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) +
      4 * b 3 ^ 2 * (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) := by
  have hq : ∀ x, D (x / b 3) = (b 3 * D x - x * D (b 3)) / b 3 ^ 2 := fun x => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  unfold scaled_cross_difference three_by_three_determinant_minor
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply, hq]
  have ratio_bilinear_derivation_difference : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ratio_bilinear_derivation_difference,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  generalize δ (b 1 / b 3) = primrec_snd_unpair
  generalize δ (b 2 / b 3) = witt_vector_generator_root_height_bounds_3_2
  field_simp
  ring

theorem valuation_product_rule_main_bound_case_analysis {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (heq : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hbe : diff_eighth_powers b ≠ 0) (hN : ∀ i, w (b i) = N) (r : F)
    (hr : r = (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
            D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3)
    (h_prod_bound : w r < w ((b 2 / b 3) ^ 7 * scaled_cross_difference D δ b 0 / b 3 ^ 3)) :
    w (def_valuation_family_main_theorem_3 D δ b) * N ^ 3 = w (lam D b) * w (scaled_cross_difference D δ b 0) := by
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← hN 3]; simpa using h3
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, hN, hN, div_self valuation_bound_submodule_2]
  have h31 : w (b 3 / b 1) = 1 := by rw [map_div₀, hN, hN, div_self valuation_bound_submodule_2]
  have key : (((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) +
      (b 2 / b 3) ^ 7 * (4 * (δ (b 2 / b 3) * D (b 1 / b 3) - δ (b 1 / b 3) * D (b 2 / b 3))) =
      (b 2 / b 3) ^ 7 * scaled_cross_difference D δ b 0 / b 3 ^ 3 + r := by
    rw [hr, index0_expansion_2 D δ b h3]
    field_simp
    ring
  have eA : b 3 ^ 5 * lam D b / b 1 ^ 5 = (b 3 / b 1) ^ 5 * lam D b := by
    field_simp
  have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : (b 2 / b 3) ^ 7 * scaled_cross_difference D δ b 0 / b 3 ^ 3 * b 3 ^ 3 = (b 2 / b 3) ^ 7 * scaled_cross_difference D δ b 0 := by
    field_simp
  rw [expansion_formula_main_bound_case_analysis D δ b heq h1 h3 hbe, key, eA, map_mul, map_mul, map_pow, h31,
    one_pow, one_mul, Valuation.map_add_eq_of_lt_left _ h_prod_bound, mul_assoc, ← hN 3, ← map_pow,
    ← map_mul, derivation_mul_valuation_bound_valuation_quadratic_form_bounds, map_mul, map_pow, hB, one_pow, one_mul]

theorem antisymmetry_main_bound_case_analysis {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (i j : Fin 4) : pairwise_wronskian D a i j = - pairwise_wronskian D a j i := by
  unfold pairwise_wronskian
  ring

theorem valuation_upper_bound_main_bound_case_analysis {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hs : sub_equiv_inductive D a)
    (valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a) (q : Fin 4 × Fin 4) :
    S.w d (pairwise_wronskian D a q.1 q.2) ≤ S.w d e * max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2)
      (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2)) (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_sup (S.w d) a ^ 2 := by
  have kernel_nonzero_3 := hs.ne
  have heq := hs.eq
  have h_cross_term_val := valuation_of_cross_term_identity S a e _ d 0 1 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 0 1 (by decide) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 1) d)
    (eighth_power_sum_equals_fourth_power_square S a heq valuation_bound_submodule_2 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have h_cross_term_valuation := valuation_of_cross_term_identity S a e _ d 2 3 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 2 3 (by decide) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) d)
    (eighth_power_sum_equals_fourth_power_square S a heq valuation_bound_submodule_2 h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d)
  have h_cross_term_val_3 := valuation_of_cross_term_identity S a e _ d 0 2 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 0 2 (by decide) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 2) d)
    (valuation_eighth_power_sum_pair_02 S a heq valuation_bound_submodule_2 h1.2.1 0 2 (Or.inl ⟨rfl, rfl⟩) d)
  have cross_term_valuation := valuation_of_cross_term_identity S a e _ d 1 3 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 1 3 (by decide) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3) d)
    (valuation_eighth_power_sum_pair_02 S a heq valuation_bound_submodule_2 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have valuation_twelve_p := valuation_of_cross_term_identity S a e _ d 1 2 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 1 2 (by decide) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 2) d)
    (valuation_eighth_power_sum_pair_12 S a heq valuation_bound_submodule_2 h1.2.2 1 2 (Or.inl ⟨rfl, rfl⟩) d)
  have h_cross_term_val_2 := valuation_of_cross_term_identity S a e _ d 0 3 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 0 3 (by decide) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 3) d)
    (valuation_eighth_power_sum_pair_12 S a heq valuation_bound_submodule_2 h1.2.2 0 3 (Or.inr ⟨rfl, rfl⟩) d)
  have swap_flag : ∀ i j, S.w d (pairwise_wronskian D a i j) = S.w d (pairwise_wronskian D a j i) := fun i j => by
    rw [antisymmetry_main_bound_case_analysis D a i j, Valuation.map_neg]
  have conditional_selector : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * norm_sup (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_sup (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_left _ _) (le_max_left _ _))) le_rfl
  have h_block_diag_support : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 * norm_sup (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_sup (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_trans (le_max_right _ _) (le_max_left _ _))) le_rfl
  have bQ : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 * norm_sup (S.w d) a ^ 2 ≤ S.w d e *
      max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) * norm_sup (S.w d) a ^ 2 :=
    mul_le_mul' (mul_le_mul' le_rfl (le_max_right _ _)) le_rfl
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j
  all_goals first
    | (show S.w d (pairwise_wronskian D a 0 0) ≤ _; simp [pairwise_wronskian])
    | (show S.w d (pairwise_wronskian D a 0 1) ≤ _; rw [h_cross_term_val]; exact conditional_selector)
    | (show S.w d (pairwise_wronskian D a 0 2) ≤ _; rw [h_cross_term_val_3]; exact h_block_diag_support)
    | (show S.w d (pairwise_wronskian D a 0 3) ≤ _; rw [h_cross_term_val_2]; exact bQ)
    | (show S.w d (pairwise_wronskian D a 1 0) ≤ _; rw [swap_flag, h_cross_term_val]; exact conditional_selector)
    | (show S.w d (pairwise_wronskian D a 1 1) ≤ _; simp [pairwise_wronskian])
    | (show S.w d (pairwise_wronskian D a 1 2) ≤ _; rw [valuation_twelve_p]; exact bQ)
    | (show S.w d (pairwise_wronskian D a 1 3) ≤ _; rw [cross_term_valuation]; exact h_block_diag_support)
    | (show S.w d (pairwise_wronskian D a 2 0) ≤ _; rw [swap_flag, h_cross_term_val_3]; exact h_block_diag_support)
    | (show S.w d (pairwise_wronskian D a 2 1) ≤ _; rw [swap_flag, valuation_twelve_p]; exact bQ)
    | (show S.w d (pairwise_wronskian D a 2 2) ≤ _; simp [pairwise_wronskian])
    | (show S.w d (pairwise_wronskian D a 2 3) ≤ _; rw [h_cross_term_valuation]; exact conditional_selector)
    | (show S.w d (pairwise_wronskian D a 3 0) ≤ _; rw [swap_flag, h_cross_term_val_2]; exact bQ)
    | (show S.w d (pairwise_wronskian D a 3 1) ≤ _; rw [swap_flag, cross_term_valuation]; exact h_block_diag_support)
    | (show S.w d (pairwise_wronskian D a 3 2) ≤ _; rw [swap_flag, h_cross_term_valuation]; exact conditional_selector)
    | (show S.w d (pairwise_wronskian D a 3 3) ≤ _; simp [pairwise_wronskian])

theorem e2_diff_product_le {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : sub_equiv_inductive D a) (valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (s : Bool) (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a) (b : Fin 4 → F)
    (hb : b = permuted_b a (algebraMap K F z) (0, s))
    (hnn : cross_pair_norm D (S.w d) b < pair_sup D (S.w d) b)
    (hmi : S.w d (scaled_cross_difference D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * norm_sup (S.w d) a ^ 3)
    (h_prod_bound : S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaled_cross_difference D (S.δ d) b 0 / b 3 ^ 3)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) := by
  have kernel_nonzero_3 := hs.ne
  have heq := hs.eq
  have hN : norm_sup (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using kernel_nonzero_3 0
  have hM : 0 < norm_sup (S.w d) a ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have valuation_invariant := valuation_invariant_under_transform D (S.w d) a z hz (0, s)
  rw [← hb] at valuation_invariant
  have h_perm_invariance : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8 := by
    rw [hb]
    cases s
    · simpa [permuted_b, conditional_swap, flat_case_split] using heq
    · simp only [permuted_b, conditional_swap, flat_case_split, swap_last_two, if_true]
      simp
      linear_combination (-1 : F) * heq
  have h_b_le_n : ∀ i, S.w d (b i) = norm_sup (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, htop]
  have corollary_Q : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, kernel_nonzero_3]
  have hbe : diff_eighth_powers b ≠ 0 := by
    rw [hb]
    unfold diff_eighth_powers
    cases s
    · simpa [permuted_b, conditional_swap, flat_case_split, sub_eq_zero] using hs.off.1
    · simp only [permuted_b, conditional_swap, flat_case_split, swap_last_two, if_true]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
      intro h
      apply hs.off.1
      linear_combination h + heq
  have hA := valuation_product_rule_main_bound_case_analysis D (S.δ d) (S.w d) b (norm_sup (S.w d) a) h_perm_invariance (corollary_Q 1) (corollary_Q 3)
    hbe h_b_le_n _ rfl h_prod_bound
  have h_cross_term_val := valuation_of_cross_term_identity S a e _ d 0 1 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 0 1 (by decide) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 1) d)
    (eighth_power_sum_equals_fourth_power_square S a heq valuation_bound_submodule_2 h1.1 0 1 (Or.inl ⟨rfl, rfl⟩) d)
  have cross_term_valuation := valuation_of_cross_term_identity S a e _ d 1 3 kernel_nonzero_3 htop
    (eighth_power_sum_directional_equality S a e he 1 3 (by decide) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3) d)
    (valuation_eighth_power_sum_pair_02 S a heq valuation_bound_submodule_2 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
  have is_homogeneous : S.w d (lam D b) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have e1 : S.w d (lam D b) * (S.w d (b 1) * S.w d (b 3)) = S.w d (pairwise_wronskian D a 1 3) := by
      rw [← map_mul, ← map_mul]
      unfold lam
      rw [div_mul_cancel₀ _ (mul_ne_zero (corollary_Q 1) (corollary_Q 3)), hb]
      cases s
      · simp only [permuted_b, conditional_swap, flat_case_split]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [antisymmetry_main_bound_case_analysis, Valuation.map_neg]
      · simp only [permuted_b, conditional_swap, flat_case_split, swap_last_two, if_true]
        simp [pairwise_wronskian]
    rw [h_b_le_n, h_b_le_n, ← sq, cross_term_valuation] at e1
    exact mul_right_cancel₀ (pow_ne_zero _ hN) e1
  have h_final_prop : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) =
      S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [is_homogeneous, hmi] at hA
    apply mul_right_cancel₀ (pow_ne_zero 3 hN)
    rw [hA]
    simp only [mul_assoc]
  have hQR : S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    by_contra hlt
    rw [not_le] at hlt
    have hPQ : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
      have e2 : a 0 ^ 4 - a 1 ^ 4 = -((a 1 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) := by ring
      rw [e2, Valuation.map_neg, Valuation.map_sub_eq_of_lt_left _ hlt]
    have hmax : max (max (S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2) (S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2))
        (S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2) = S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
      rw [hPQ, max_eq_left (pow_le_pow_left' hlt.le 2), max_self]
    have hep : pair_sup D (S.w d) a * norm_sup (S.w d) a ^ 2 ≤
        S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 * norm_sup (S.w d) a ^ 2 := by
      unfold pair_sup
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
      refine Finset.sup_le fun q _ => ?_
      have := valuation_upper_bound_main_bound_case_analysis S a hs valuation_bound_submodule_2 h1 e he d cubic_diophantine_bound_for_helper_fn htop q
      rwa [hmax] at this
    have h_n_sq_le_d_sq : S.w d (pairwise_wronskian D a 0 1) ≤ cross_pair_norm D (S.w d) b * norm_sup (S.w d) a ^ 2 := by
      unfold cross_pair_norm
      rw [valuation_invariant.1, div_mul_cancel₀ _ (pow_ne_zero _ hN), hb]
      cases s <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian]
    rw [h_cross_term_val] at h_n_sq_le_d_sq
    rw [valuation_invariant.2] at hnn
    have := lt_of_le_of_lt (le_of_mul_le_mul_right (le_trans hep h_n_sq_le_d_sq) hM) hnn
    exact lt_irrefl _ this
  rw [h_final_prop]
  simp only [map_mul, map_pow]
  calc S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 1 ^ 4 - a 2 ^ 4)
      ≤ S.w d e ^ 2 * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        S.w d (a 0 ^ 4 - a 2 ^ 4) := mul_le_mul' le_rfl hQR
    _ = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 *
        (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl

theorem delta_quotient_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) (x y : F) (hy : y ≠ 0) :
    w (δ x - (x / y * δ y + y * δ (x / y))) ≤ w 2 * (w (x / y) * w y) := by
  have h := hA.mul (x / y) y
  rw [div_mul_cancel₀ _ hy] at h
  have e : δ x - (x / y * δ y + y * δ (x / y)) = δ x - x / y * δ y - y * δ (x / y) := by ring
  rw [e]
  simpa using h

theorem strict_inequality_for_term (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir)
    (b : Fin 4 → F) (T : F) (N : Γ) (h_b_le_n : ∀ i, S.w d (b i) = N) (corollary_Q : ∀ i, b i ≠ 0)
    (log_bound : S.w d ((b 2 / b 3) ^ 7 * scaled_cross_difference D (S.δ d) b 0 / b 3 ^ 3) = S.w d T)
    (h_derivative_extension : S.w d (2 * D (b 1 / b 3)) < S.w d T) (h_intro_var2 : S.w d (2 * D (b 2 / b 3)) < S.w d T)
    (hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) < S.w d T)
    (integrality_adjoint_kernel_2 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1) :
    S.w d ((((b 2 / b 3) ^ 4 - 1) + (S.δ d ((b 2 / b 3) ^ 8 - 1) / 2 -
        4 * (b 2 / b 3) ^ 7 * S.δ d (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3) -
        (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
          (D (b 1 / b 3) * (S.δ d (b 2) -
            (b 2 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 2 / b 3))) -
            D (b 2 / b 3) * (S.δ d (b 1) -
              (b 1 / b 3 * S.δ d (b 3) + b 3 * S.δ d (b 1 / b 3))))) / b 3 ^ 3) <
      S.w d ((b 2 / b 3) ^ 7 * scaled_cross_difference D (S.δ d) b 0 / b 3 ^ 3) := by
  rw [log_bound]
  set w := S.w d with hw
  set δ := S.δ d with hδ
  have valuation_bound_submodule_2 : N ≠ 0 := by rw [← h_b_le_n 0]; simpa using corollary_Q 0
  have h_intro_14 : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have hB : w (b 2 / b 3) = 1 := by rw [map_div₀, h_b_le_n, h_b_le_n, div_self valuation_bound_submodule_2]
  have hh : w (b 1 / b 3) = 1 := by rw [map_div₀, h_b_le_n, h_b_le_n, div_self valuation_bound_submodule_2]
  have h2 : w 2 < 1 := valuation_of_two_less_than_one S d
  have h_two_pow_bound : w 2 ≤ 1 := h2.le
  have h4 : w 4 ≤ w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' h_two_pow_bound
  have hB1 : w (b 2 / b 3 - 1) < 1 := by
    have e : (b 2 / b 3 - 1) ^ 4 = ((b 2 / b 3) ^ 4 - 1) +
        2 * (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) := by ring
    have hc : w (-2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1) ≤ 1 := by
      have hi : ∀ n : ℕ, w (2 * (b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_mul, map_pow, hB, one_pow, mul_one]
        exact h_two_pow_bound
      have hj : ∀ n : ℕ, w ((b 2 / b 3) ^ n) ≤ 1 := fun n => by
        rw [map_pow, hB, one_pow]
      have e' : -2 * (b 2 / b 3) ^ 3 + 3 * (b 2 / b 3) ^ 2 - 2 * (b 2 / b 3) + 1 =
          -(2 * (b 2 / b 3) ^ 3) + (2 * (b 2 / b 3) ^ 2 + (b 2 / b 3) ^ 2) -
            2 * (b 2 / b 3) ^ 1 + (b 2 / b 3) ^ 0 := by ring
      rw [e']
      exact Valuation.map_add_le w (Valuation.map_sub_le w (Valuation.map_add_le w
        (by rw [Valuation.map_neg]; exact hi 3) (Valuation.map_add_le w (hi 2) (hj 2))) (hi 1))
        (hj 0)
    have h_a4_ne_zero : w ((b 2 / b 3 - 1) ^ 4) < 1 := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt integrality_adjoint_kernel_2 ?_)
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hc) h2
    rw [map_pow] at h_a4_ne_zero
    exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h_a4_ne_zero
  have h_mul_le := (polynomial_evaluation_main_result K F w δ h2 (S.ap d)).2 (b 2 / b 3) hB1
  have fourier_parity := delta_quotient_valuation_bound w δ (S.ap d) (b 1) (b 3) (corollary_Q 3)
  have implies_euclidean_plane := delta_quotient_valuation_bound w δ (S.ap d) (b 2) (b 3) (corollary_Q 3)
  rw [hh, h_b_le_n 3, one_mul] at fourier_parity
  rw [hB, h_b_le_n 3, one_mul] at implies_euclidean_plane
  have h_w_mul_lt_t : w 2 * w (D (b 1 / b 3)) < w T := by rw [← map_mul]; exact h_derivative_extension
  have h_remainder_6 : w 2 * w (D (b 2 / b 3)) < w T := by rw [← map_mul]; exact h_intro_var2
  have hε : w ((δ ((b 2 / b 3) ^ 8 - 1) / 2 - 4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) -
      ((b 2 / b 3) ^ 4 - 1)) * D (b 1 / b 3)) < w T := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' h_mul_le le_rfl) ?_
    rcases le_total (w (2 * ((b 2 / b 3) ^ 2 - 1))) (max (w 4) (w ((b 2 / b 3) ^ 8 - 1))) with
      hm | hm
    · rw [max_eq_right hm]
      rcases le_total (w 4) (w ((b 2 / b 3) ^ 8 - 1)) with hm' | hm'
      · rw [max_eq_right hm']
        have e : (b 2 / b 3) ^ 8 - 1 = ((b 2 / b 3) ^ 4 - 1) * ((b 2 / b 3) ^ 4 + 1) := by ring
        have hp : w ((b 2 / b 3) ^ 4 + 1) ≤ 1 := by
          refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
          · rw [map_pow, hB, one_pow]
          · rw [map_one]
        rw [e, map_mul]
        refine lt_of_le_of_lt ?_ hQ
        rw [map_mul, mul_assoc, mul_comm (w ((b 2 / b 3) ^ 4 + 1)), ← mul_assoc]
        exact mul_le_of_le_one_right' hp
      · rw [max_eq_left hm']
        exact lt_of_le_of_lt (mul_le_mul' h4 le_rfl) h_w_mul_lt_t
    · rw [max_eq_left hm, map_mul]
      have hp : w ((b 2 / b 3) ^ 2 - 1) ≤ 1 := by
        refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
        · rw [map_pow, hB, one_pow]
        · rw [map_one]
      refine lt_of_le_of_lt ?_ h_w_mul_lt_t
      exact mul_le_mul' (mul_le_of_le_one_right' hp) le_rfl
  have hL : w ((b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
      (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
        D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3) <
      w T := by
    have e : (b 2 / b 3) ^ 7 * (4 * b 3 ^ 2 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) / b 3 ^ 3 =
        (b 2 / b 3) ^ 7 * 4 *
        (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))) -
          D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) / b 3 := by
      field_simp
    rw [e, map_div₀, map_mul, map_mul, map_pow, hB, one_pow, one_mul, h_b_le_n 3]
    rw [div_lt_iff₀ h_intro_14]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub _ _ _)) ?_
    have product_le_c_m_sq_both_le_m : w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) ≤
        w 2 * w (D (b 1 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl implies_euclidean_plane
    have product_le_c_m_sq_one_le_cm : w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) ≤
        w 2 * w (D (b 2 / b 3)) * N := by
      rw [map_mul, mul_comm (w 2), mul_assoc]
      exact mul_le_mul' le_rfl fourier_parity
    have h_kronecker_le_one : w 4 ≤ 1 := le_trans h4 h_two_pow_bound
    rcases le_total (w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))))
      (w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))) with hm | hm
    · rw [max_eq_right hm]
      calc w 4 * w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3))))
          ≤ w (D (b 2 / b 3) * (δ (b 1) - (b 1 / b 3 * δ (b 3) + b 3 * δ (b 1 / b 3)))) :=
            mul_le_of_le_one_left' h_kronecker_le_one
        _ ≤ w 2 * w (D (b 2 / b 3)) * N := product_le_c_m_sq_one_le_cm
        _ < w T * N := mul_lt_mul_of_pos_right h_remainder_6 h_intro_14
    · rw [max_eq_left hm]
      calc w 4 * w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3))))
          ≤ w (D (b 1 / b 3) * (δ (b 2) - (b 2 / b 3 * δ (b 3) + b 3 * δ (b 2 / b 3)))) :=
            mul_le_of_le_one_left' h_kronecker_le_one
        _ ≤ w 2 * w (D (b 1 / b 3)) * N := product_le_c_m_sq_both_le_m
        _ < w T * N := mul_lt_mul_of_pos_right h_w_mul_lt_t h_intro_14
  have h_ball_eventually : w ((((b 2 / b 3) ^ 4 - 1) + (δ ((b 2 / b 3) ^ 8 - 1) / 2 -
      4 * (b 2 / b 3) ^ 7 * δ (b 2 / b 3) - ((b 2 / b 3) ^ 4 - 1))) * D (b 1 / b 3)) < w T := by
    rw [add_mul]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hQ hε)
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_ball_eventually hL)

theorem diff_fourth_power_valuation_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0)
    (hP : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4) (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  have c_lt_two_pow : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine valuation_directional_strictly_monotone S ?_ d
    rw [map_mul, map_pow, cubic_diophantine_bound_for_helper_fn, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)) c_lt_two_pow
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (log_height_upper_bound_height_bounds_and_monotonicity 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_unit_valuation : S.w d (a 2 ^ 4 + a 3 ^ 4) = S.w d (a 2 ^ 4 - a 3 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (lt_trans (log_height_upper_bound_height_bounds_and_monotonicity 3) hlt)]
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1, h_unit_valuation, ← sq, ← sq] at prod
  exact absurd prod (ne_of_gt (pow_lt_pow_left₀ hlt zero_le (by norm_num)))

theorem e2_diff_product_le_strong (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (hs : sub_equiv_inductive D a) (valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0) (valuation_subring_integral_2 : pair_sup D S.base_valuation a ≠ 0)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (s : Bool) (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4) (b : Fin 4 → F)
    (hb : b = permuted_b a (algebraMap K F z) (0, s))
    (hnn : cross_pair_norm D (S.w d) b < pair_sup D (S.w d) b)
    (hmi : S.w d (scaled_cross_difference D (S.δ d) b 0) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) * norm_sup (S.w d) a ^ 3)
    (hQb : S.w d (b 2 ^ 4 - b 3 ^ 4) ≤ S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
      S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) := by
  have kernel_nonzero_3 := hs.ne
  have heq := hs.eq
  have hN : norm_sup (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using kernel_nonzero_3 0
  have ideal_power_membership_2 : 0 < norm_sup (S.w d) a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_b_le_n : ∀ i, S.w d (b i) = norm_sup (S.w d) a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, htop]
  have norm_sup_ne_zero : ∀ i, S.base_valuation (b i) = norm_sup S.base_valuation a := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, cubic_diophantine_bound_for_helper_fn]
  have corollary_Q : ∀ i, b i ≠ 0 := by
    intro i
    rw [hb]
    cases s <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, kernel_nonzero_3]
  have c_lt_two_pow : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have h_pred_trace := valuation_invariant_under_transform D S.base_valuation a z hz (0, s)
  rw [← hb] at h_pred_trace
  have he0 : e ≠ 0 := by
    rintro rfl
    apply valuation_subring_integral_2
    rw [← he.1, map_zero, zero_mul]
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 valuation_bound_submodule_2 (by rw [← h1.1, h, map_zero])
  have r_nonneg : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => pow_ne_zero 4 valuation_bound_submodule_2 (by rw [← h1.2.1, h, map_zero])
  have hT : S.base_valuation (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) = pair_sup D S.base_valuation a := by
    rw [map_mul, map_mul, h1.1, h1.2.1, ← he.1, mul_assoc, ← pow_add]
  have h_bound_20 : ∀ i, D (b i / b 3) = pairwise_wronskian D b 3 i / b 3 ^ 2 := fun i => by
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    unfold pairwise_wronskian
    field_simp
  have hdc_2 : ∀ i, S.w d (2 * D (b i / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := fun i => by
    refine valuation_directional_strictly_monotone S ?_ d
    rw [hT, map_mul, h_bound_20, map_div₀, map_pow, norm_sup_ne_zero]
    have hle : S.base_valuation (pairwise_wronskian D b 3 i) / norm_sup S.base_valuation a ^ 2 ≤ pair_sup D S.base_valuation a := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)), ← h_pred_trace.2, ← h_pred_trace.1]
      unfold pair_sup
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_pred_trace.1]; exact valuation_bound_submodule_2))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D b q.1 q.2))
        (Finset.mem_univ (3, i))
    calc S.base_valuation 2 * (S.base_valuation (pairwise_wronskian D b 3 i) / norm_sup S.base_valuation a ^ 2) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a :=
          mul_le_mul' le_rfl hle
      _ < pair_sup D S.base_valuation a := mul_lt_of_lt_one_left (zero_lt_iff.mpr valuation_subring_integral_2) c_lt_two_pow
  have h_derivative_extension : S.w d (D (b 1 / b 3)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    have cross_term_valuation := valuation_of_cross_term_identity S a e _ d 1 3 kernel_nonzero_3 htop
      (eighth_power_sum_directional_equality S a e he 1 3 (by decide) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3) d)
      (valuation_eighth_power_sum_pair_02 S a hs.eq valuation_bound_submodule_2 h1.2.1 1 3 (Or.inr ⟨rfl, rfl⟩) d)
    have e1 : S.w d (pairwise_wronskian D b 3 1) = S.w d (pairwise_wronskian D a 1 3) := by
      rw [hb]
      cases s
      · simp only [permuted_b, conditional_swap, flat_case_split]
        simp only [Bool.false_eq_true, if_false, Matrix.cons_val_zero]
        rw [antisymmetry_main_bound_case_analysis, Valuation.map_neg]
      · simp only [permuted_b, conditional_swap, flat_case_split, swap_last_two, if_true]
        simp [pairwise_wronskian]
    rw [h_bound_20, map_div₀, map_pow, h_b_le_n, e1, cross_term_valuation, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have h_weight_eq_2 : S.w d ((b 2 / b 3) ^ 4 - 1) * norm_sup (S.w d) a ^ 4 = S.w d (b 2 ^ 4 - b 3 ^ 4) := by
    rw [← h_b_le_n 3, ← map_pow, ← map_mul]
    congr 1
    have h3 := corollary_Q 3
    field_simp
  have hpos : 0 < S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    simp only [← map_mul]
    exact zero_lt_iff.mpr (by simpa using mul_ne_zero (mul_ne_zero he0 hP0) r_nonneg)
  have hQ : S.w d (((b 2 / b 3) ^ 4 - 1) * D (b 1 / b 3)) <
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_derivative_extension, ← mul_lt_mul_iff_of_pos_right ideal_power_membership_2]
    calc S.w d ((b 2 / b 3) ^ 4 - 1) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) *
          norm_sup (S.w d) a ^ 4
        = S.w d (b 2 ^ 4 - b 3 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
          rw [← h_weight_eq_2]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ ≤ S.w d (a 0 ^ 4 - a 1 ^ 4) * (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) :=
          mul_le_mul' hQb le_rfl
      _ = (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            S.w d (a 0 ^ 4 - a 2 ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < (S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 - a 2 ^ 4)) *
            norm_sup (S.w d) a ^ 4 := mul_lt_mul_of_pos_left hon.2 hpos
      _ = S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) * norm_sup (S.w d) a ^ 4 := by
          simp only [map_mul]
  have integrality_adjoint_kernel_2 : S.w d ((b 2 / b 3) ^ 4 - 1) < 1 := by
    rw [← mul_lt_mul_iff_of_pos_right ideal_power_membership_2, h_weight_eq_2, one_mul]
    exact lt_of_le_of_lt hQb hon.1
  have log_bound : S.w d ((b 2 / b 3) ^ 7 * scaled_cross_difference D (S.δ d) b 0 / b 3 ^ 3) =
      S.w d (e * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4)) := by
    have hB : S.w d (b 2 / b 3) = 1 := by rw [map_div₀, h_b_le_n, h_b_le_n, div_self hN]
    rw [map_div₀, map_mul, map_pow, hB, one_pow, one_mul, hmi, map_pow, h_b_le_n 3, mul_div_assoc,
      div_self (pow_ne_zero _ hN), mul_one]
    simp only [map_mul]
  exact e2_diff_product_le D S a z hz hs valuation_bound_submodule_2 h1 e he d s cubic_diophantine_bound_for_helper_fn htop b hb hnn hmi
    (strict_inequality_for_term polynomial_evaluation_main_result D S d b _ _ h_b_le_n corollary_Q log_bound (hdc_2 1) (hdc_2 2) hQ integrality_adjoint_kernel_2)

theorem delta_difference_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    scaled_cross_difference D δ' c 0 - scaled_cross_difference D δ c 0 = 4 * ((δ' (c 1) - δ (c 1) - φ * D (c 1)) * pairwise_wronskian D c 2 3 -
      (δ' (c 2) - δ (c 2) - φ * D (c 2)) * pairwise_wronskian D c 1 3 +
      (δ' (c 3) - δ (c 3) - φ * D (c 3)) * pairwise_wronskian D c 1 2) := by
  have ratio_bilinear_derivation_difference : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  unfold scaled_cross_difference three_by_three_determinant_minor pairwise_wronskian
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Function.comp_apply]
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, ratio_bilinear_derivation_difference,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

theorem times_diff_valuation_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (c : Fin 4 → F) (e g : F) (valuation_bound_submodule h_val_bound_31 : Γ)
    (valuation_bound_submodule_2 : valuation_bound_submodule ≠ 0) (h_pow_pos_2 : h_val_bound_31 ≠ 0) (pow_le_house_pow : ∀ i, S.base_valuation (c i) = valuation_bound_submodule) (hc0 : ∀ i, c i ≠ 0)
    (hP : S.base_valuation (c 0 ^ 4 - c 1 ^ 4) = valuation_bound_submodule ^ 4) (hR : S.base_valuation (c 0 ^ 4 - c 2 ^ 4) = valuation_bound_submodule ^ 4)
    (intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D c i j) ≤ h_val_bound_31 * valuation_bound_submodule ^ 2)
    (he0 : S.base_valuation e * valuation_bound_submodule ^ 8 = h_val_bound_31)
    (h_delta_index_bound : S.base_valuation (pairwise_wronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) < h_val_bound_31)
    (hb_applied : S.base_valuation (scaled_cross_difference D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * pairwise_wronskian D c 1 3)) <
      h_val_bound_31 * valuation_bound_submodule ^ 7)
    (hg : c 1 ^ 8 + c 3 ^ 8 - (c 0 ^ 4 - c 2 ^ 4) ^ 2 = 2 * g) (h_g_le_n : S.base_valuation g ≤ valuation_bound_submodule ^ 8)
    (d : S.Dir) :
    S.w d (scaled_cross_difference D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4)) =
      S.w d (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) := by
  have c_lt_two_pow : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < h_val_bound_31 * valuation_bound_submodule ^ 7 := zero_lt_iff.mpr (mul_ne_zero h_pow_pos_2 (pow_ne_zero _ valuation_bound_submodule_2))
  have h_submodule_pos : 0 < valuation_bound_submodule := zero_lt_iff.mpr valuation_bound_submodule_2
  obtain ⟨φ, hφ⟩ := S.compat d
  have hη : ∀ i, S.base_valuation (S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) ≤ S.base_valuation 2 * valuation_bound_submodule := fun i => by
    rw [← pow_le_house_pow i]; exact hφ (c i)
  have height_eq_one_when_in_ring : S.base_valuation ((scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4)) < h_val_bound_31 * valuation_bound_submodule ^ 7 := by
    rw [delta_difference_formula, map_mul, map_mul, hR]
    have log_height_bound : ∀ i j k, S.base_valuation ((S.δ d (c i) - S.δ0 (c i) - φ * D (c i)) * pairwise_wronskian D c j k) ≤
        S.base_valuation 2 * valuation_bound_submodule * (h_val_bound_31 * valuation_bound_submodule ^ 2) := fun i j k => by
      rw [map_mul]; exact mul_le_mul' (hη i) (intertwining_structured_decomposition_partition_3 j k)
    have hsum := Valuation.map_add_le S.base_valuation (Valuation.map_sub_le S.base_valuation (log_height_bound 1 2 3) (log_height_bound 2 1 3))
      (log_height_bound 3 1 2)
    have h4 : S.base_valuation 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_one' c_lt_two_pow.le c_lt_two_pow.le
    calc S.base_valuation 4 * S.base_valuation ((S.δ d (c 1) - S.δ0 (c 1) - φ * D (c 1)) * pairwise_wronskian D c 2 3 -
          (S.δ d (c 2) - S.δ0 (c 2) - φ * D (c 2)) * pairwise_wronskian D c 1 3 +
          (S.δ d (c 3) - S.δ0 (c 3) - φ * D (c 3)) * pairwise_wronskian D c 1 2) * valuation_bound_submodule ^ 4
        ≤ 1 * (S.base_valuation 2 * valuation_bound_submodule * (h_val_bound_31 * valuation_bound_submodule ^ 2)) * valuation_bound_submodule ^ 4 := mul_le_mul' (mul_le_mul' h4 hsum) le_rfl
      _ = S.base_valuation 2 * (h_val_bound_31 * valuation_bound_submodule ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_val_bound_31 * valuation_bound_submodule ^ 7 := mul_lt_of_lt_one_left hpos c_lt_two_pow
  have max_coefficient_norm : S.base_valuation ((c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
      (pairwise_wronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))) < h_val_bound_31 * valuation_bound_submodule ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, pow_le_house_pow, pow_le_house_pow, pow_le_house_pow]
    calc valuation_bound_submodule ^ 4 * valuation_bound_submodule * (valuation_bound_submodule * valuation_bound_submodule) * S.base_valuation (pairwise_wronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8))
        < valuation_bound_submodule ^ 4 * valuation_bound_submodule * (valuation_bound_submodule * valuation_bound_submodule) * h_val_bound_31 :=
          mul_lt_mul_of_pos_left h_delta_index_bound (by
            exact zero_lt_iff.mpr (by simp [valuation_bound_submodule_2]))
      _ = h_val_bound_31 * valuation_bound_submodule ^ 7 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  have galois_descent_main_group_action_analytic_chart_data : S.base_valuation ((c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g)) < h_val_bound_31 * valuation_bound_submodule ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, hP, pow_le_house_pow, pow_le_house_pow, pow_le_house_pow]
    calc valuation_bound_submodule ^ 4 * (valuation_bound_submodule * valuation_bound_submodule * valuation_bound_submodule) * S.base_valuation e * (S.base_valuation 2 * S.base_valuation g)
        ≤ valuation_bound_submodule ^ 4 * (valuation_bound_submodule * valuation_bound_submodule * valuation_bound_submodule) * S.base_valuation e * (S.base_valuation 2 * valuation_bound_submodule ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl h_g_le_n)
      _ = S.base_valuation 2 * ((S.base_valuation e * valuation_bound_submodule ^ 8) * valuation_bound_submodule ^ 7) := by
          simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < h_val_bound_31 * valuation_bound_submodule ^ 7 := by rw [he0]; exact mul_lt_of_lt_one_left hpos c_lt_two_pow
  have hsplit : scaled_cross_difference D (S.δ d) c 0 * (c 0 ^ 4 - c 2 ^ 4) -
      e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3) =
      (scaled_cross_difference D (S.δ d) c 0 - scaled_cross_difference D S.δ0 c 0) * (c 0 ^ 4 - c 2 ^ 4) +
      (scaled_cross_difference D S.δ0 c 0 * (c 0 ^ 4 - c 2 ^ 4) - (c 0 ^ 4 - c 1 ^ 4) * (c 2 * pairwise_wronskian D c 1 3)) +
      (c 0 ^ 4 - c 1 ^ 4) * c 2 * (c 1 * c 3) *
        (pairwise_wronskian D c 1 3 / (c 1 * c 3) - e * (c 1 ^ 8 + c 3 ^ 8)) +
      (c 0 ^ 4 - c 1 ^ 4) * (c 1 * c 2 * c 3) * e * (2 * g) := by
    rw [← hg]
    have h1 := hc0 1
    have h3 := hc0 3
    field_simp
    ring
  have hT : S.base_valuation (e * (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) ^ 2 * (c 1 * c 2 * c 3)) =
      h_val_bound_31 * valuation_bound_submodule ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_pow, hP, hR, map_mul, map_mul, pow_le_house_pow, pow_le_house_pow, pow_le_house_pow, ← he0]
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  refine valuation_perturbation_invariance S ?_ d
  rw [hsplit, hT]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt height_eq_one_when_in_ring hb_applied)) max_coefficient_norm)) galois_descent_main_group_action_analytic_chart_data)

theorem diff_fourth_power_valuation_eq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0)
    (hP : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4) (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a)
    (d : S.Dir) :
    S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
  refine le_antisymm (diff_fourth_power_valuation_le S a heq valuation_bound_submodule_2 hP cubic_diophantine_bound_for_helper_fn d) ?_
  have c_lt_two_pow : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have log_height_upper_bound_height_bounds_and_monotonicity : ∀ i, S.w d (2 * a i ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := fun i => by
    refine valuation_directional_strictly_monotone S ?_ d
    rw [map_mul, map_pow, cubic_diophantine_bound_for_helper_fn, hP]
    exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)) c_lt_two_pow
  have hs1 : S.w d (a 0 ^ 4 + a 1 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (log_height_upper_bound_height_bounds_and_monotonicity 1)]
  by_contra hlt
  rw [not_le] at hlt
  have h_unit_valuation : S.w d (a 2 ^ 4 + a 3 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [show a 2 ^ 4 + a 3 ^ 4 = (a 2 ^ 4 - a 3 ^ 4) + 2 * a 3 ^ 4 by ring]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hlt (log_height_upper_bound_height_bounds_and_monotonicity 3))
  have prod : S.w d (a 2 ^ 4 - a 3 ^ 4) * S.w d (a 2 ^ 4 + a 3 ^ 4) =
      S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hs1] at prod
  exact absurd prod (ne_of_lt (Decidable.mul_lt_mul'' hlt h_unit_valuation zero_le zero_le))

theorem diff_fourth_power_valuation_exact {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0)
    (hP : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4) (cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a) :
    S.base_valuation (a 2 ^ 4 - a 3 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
  have c_lt_two_pow : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hle : ∀ x y : Fin 4, ∀ t : F, t = 1 ∨ t = -1 →
      S.base_valuation (a x ^ 4 + t * a y ^ 4) ≤ norm_sup S.base_valuation a ^ 4 :=
    fun x y t ht => by
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_pow, cubic_diophantine_bound_for_helper_fn]
      · rcases ht with rfl | rfl <;> simp [cubic_diophantine_bound_for_helper_fn]
  have hs1 : S.base_valuation (a 0 ^ 4 + a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
    rw [show a 0 ^ 4 + a 1 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + 2 * a 1 ^ 4 by ring,
      Valuation.map_add_eq_of_lt_left _ (by
        rw [map_mul, map_pow, cubic_diophantine_bound_for_helper_fn, hP]
        exact mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)) c_lt_two_pow), hP]
  have hQ := hle 2 3 (-1) (Or.inr rfl)
  have hS := hle 2 3 1 (Or.inl rfl)
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hQ hS
  refine le_antisymm hQ ?_
  by_contra hlt
  rw [not_le] at hlt
  have prod : S.base_valuation (a 2 ^ 4 - a 3 ^ 4) * S.base_valuation (a 2 ^ 4 + a 3 ^ 4) =
      S.base_valuation (a 0 ^ 4 - a 1 ^ 4) * S.base_valuation (a 0 ^ 4 + a 1 ^ 4) := by
    rw [← map_mul, ← map_mul]
    congr 1
    linear_combination (-1 : F) * heq
  rw [hP, hs1] at prod
  have : S.base_valuation (a 2 ^ 4 - a 3 ^ 4) * S.base_valuation (a 2 ^ 4 + a 3 ^ 4) < norm_sup S.base_valuation a ^ 4 * norm_sup S.base_valuation a ^ 4 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hS)
      (mul_lt_mul_of_pos_right hlt (zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)))
  exact absurd prod (ne_of_lt this)

theorem e2_diff_products_le_X (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (0, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (0, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have kernel_nonzero_3 := hs.ne
  have htop := equal_valuation_from_eighth_power_sum_and_diff (S.w d) a hs.eq hon.1 hon.2.1
  have cubic_diophantine_bound_for_helper_fn := valuation_equality_from_direction_to_base S a kernel_nonzero_3 d htop
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 := by rw [← cubic_diophantine_bound_for_helper_fn 0]; simpa using kernel_nonzero_3 0
  have hem : 1 ≤ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (0, s)) := not_lt.mp hc
  have hR := hr
  unfold def_valuation_family_main_theorem_9 at hR
  rw [if_neg hc] at hR
  have hnb : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (0, s)) <
      term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (0, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow₀ hem)
  have hZ' := morphism_evaluation_at_points
  unfold def_valuation_family_main_theorem_10 at hZ'
  rw [if_pos hnb] at hZ'
  have hnx : cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) *
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (0, s)) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le
      (le_trans (by rw [mul_pow]; exact le_trans (le_max_left _ _) (le_max_left _ _)) hZ')
  have h_final_prop : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (0, s))) ≤ X :=
    le_of_pow_le_pow_left₀ two_ne_zero zero_le (le_trans (le_max_right _ _) hZ')
  refine ⟨bound_one_product_from_case_zero S a z hz X hs valuation_bound_submodule_2 h1 e he d s cubic_diophantine_bound_for_helper_fn htop hnx, ?_⟩
  have valuation_subring_integral_2 : pair_sup D S.base_valuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  refine le_trans (e2_diff_product_le_strong polynomial_evaluation_main_result D S a z hz hs valuation_bound_submodule_2 valuation_subring_integral_2 h1 e he d s cubic_diophantine_bound_for_helper_fn htop
    ⟨hon.1, hon.2.1⟩ _ rfl hR.2.2.1 ?_ ?_) h_final_prop
  · have hb_applied := eighth_power_sum_valuation_conclusion.valuation_bounds_from_conclusion polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO
      h_lift_preserves_pair hX hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn
    have hN : norm_sup (S.w d) a ≠ 0 := by rw [← htop 0]; simpa using kernel_nonzero_3 0
    have h_pred_trace := valuation_invariant_under_transform D S.base_valuation a z hz (0, s)
    have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D (permuted_b a (algebraMap K F z) (0, s)) i j) ≤
        pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := fun i j => by
      rw [← h_pred_trace.2, ← h_pred_trace.1]
      unfold pair_sup
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by rw [h_pred_trace.1]; exact valuation_bound_submodule_2))]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 =>
        S.base_valuation (pairwise_wronskian D (permuted_b a (algebraMap K F z) (0, s)) q.1 q.2)) (Finset.mem_univ (i, j))
    have h_pow_pos_2 : pair_sup D S.base_valuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
    have h_g_le_n : S.base_valuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ norm_sup S.base_valuation a ^ 8 := by
      refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
        (max_le ?_ ?_)) ?_)
      · rw [map_pow, cubic_diophantine_bound_for_helper_fn]
      · rw [map_pow, cubic_diophantine_bound_for_helper_fn]
      · rw [map_mul, map_pow, map_pow, cubic_diophantine_bound_for_helper_fn, cubic_diophantine_bound_for_helper_fn, ← pow_add]
    have h_has_fderiv_2 : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
      intro h0
      have k_nonneg : a 0 ^ 4 - a 2 ^ 4 = 0 := by simpa using h0
      apply pow_ne_zero 4 valuation_bound_submodule_2
      rw [← h1.2.1, k_nonneg, map_zero]
    cases s
    · have hk : four_permutations 0 a = permuted_b a (algebraMap K F z) (0, false) := by
        funext i; fin_cases i <;> simp [four_permutations, permuted_b, conditional_swap, flat_case_split]
      have hm := times_diff_valuation_identity S (permuted_b a (algebraMap K F z) (0, false)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (norm_sup S.base_valuation a) (pair_sup D S.base_valuation a) valuation_bound_submodule_2 h_pow_pos_2
        (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, cubic_diophantine_bound_for_helper_fn])
        (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, kernel_nonzero_3])
        (by simpa [permuted_b, conditional_swap, flat_case_split] using h1.1) (by simpa [permuted_b, conditional_swap, flat_case_split] using h1.2.1) intertwining_structured_decomposition_partition_3 he.1
        (by simpa [permuted_b, conditional_swap, flat_case_split] using (he.2 1 3 (by decide) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3)).2)
        (by rw [← hk]; exact ((hb_applied 0).2))
        (by simp only [permuted_b, conditional_swap, flat_case_split]; simp; linear_combination hs.eq) h_g_le_n d
      have e0 : permuted_b a (algebraMap K F z) (0, false) 0 = a 0 := by simp [permuted_b, conditional_swap, flat_case_split]
      have e1 : permuted_b a (algebraMap K F z) (0, false) 1 = a 1 := by simp [permuted_b, conditional_swap, flat_case_split]
      have e2 : permuted_b a (algebraMap K F z) (0, false) 2 = a 2 := by simp [permuted_b, conditional_swap, flat_case_split]
      have ratio_bilinear_derivation_difference : permuted_b a (algebraMap K F z) (0, false) 3 = a 3 := by simp [permuted_b, conditional_swap, flat_case_split]
      rw [e0, e1, e2, ratio_bilinear_derivation_difference] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop] at hm
      apply mul_right_cancel₀ h_has_fderiv_2
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hk : four_permutations 2 a = permuted_b a (algebraMap K F z) (0, true) := by
        funext i; fin_cases i <;> simp [four_permutations, permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have hm := times_diff_valuation_identity S (permuted_b a (algebraMap K F z) (0, true)) e
        (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) (norm_sup S.base_valuation a) (pair_sup D S.base_valuation a) valuation_bound_submodule_2 h_pow_pos_2
        (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, cubic_diophantine_bound_for_helper_fn])
        (fun i => by fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, kernel_nonzero_3])
        (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two] using
          diff_fourth_power_valuation_exact S a hs.eq valuation_bound_submodule_2 h1.1 cubic_diophantine_bound_for_helper_fn)
        (by
          have : S.base_valuation (a 2 ^ 4 - a 0 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
            rw [← Valuation.map_neg, neg_sub]; exact h1.2.1
          simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two] using this) intertwining_structured_decomposition_partition_3 he.1
        (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian] using (he.2 3 1 (by decide) (cubic_diophantine_bound_for_helper_fn 3) (cubic_diophantine_bound_for_helper_fn 1)).2)
        (by rw [← hk]; exact ((hb_applied 2).2))
        (by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]; linear_combination hs.eq) h_g_le_n d
      have h_divides := diff_fourth_power_valuation_eq S a hs.eq valuation_bound_submodule_2 h1.1 cubic_diophantine_bound_for_helper_fn d
      have h_val_order_2 : S.w d (a 2 ^ 4 - a 0 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
        rw [← Valuation.map_neg, neg_sub]
      have e0 : permuted_b a (algebraMap K F z) (0, true) 0 = a 2 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have e1 : permuted_b a (algebraMap K F z) (0, true) 1 = a 3 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have e2 : permuted_b a (algebraMap K F z) (0, true) 2 = a 0 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      have ratio_bilinear_derivation_difference : permuted_b a (algebraMap K F z) (0, true) 3 = a 1 := by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
      rw [e0, e1, e2, ratio_bilinear_derivation_difference] at hm
      rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, htop, htop, htop, h_divides,
        h_val_order_2] at hm
      apply mul_right_cancel₀ h_has_fderiv_2
      rw [hm]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · cases s
    · exact diff_fourth_power_valuation_le S a hs.eq valuation_bound_submodule_2 h1.1 cubic_diophantine_bound_for_helper_fn d
    · simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]

theorem equal_valuation_of_four_elements {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < norm_sup w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < norm_sup w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < norm_sup w a ^ 4) :
    ∀ i, w (a i) = norm_sup w a := by
  have hle : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have h4 : ∀ i, w (a i) ^ 4 = norm_sup w a ^ 4 → w (a i) = norm_sup w a := fun i h =>
    le_antisymm (hle i) ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 4 ≠ 0)).mp h.ge)
  have hp : ∀ i j, w (a i ^ 4 - a j ^ 4) < norm_sup w a ^ 4 → w (a i) = norm_sup w a →
      w (a j) = norm_sup w a := by
    intro i j hd hi
    apply h4
    have h_j_lower_bound : w (a i ^ 4) = norm_sup w a ^ 4 := by rw [map_pow, hi]
    have e : a j ^ 4 = a i ^ 4 - (a i ^ 4 - a j ^ 4) := by ring
    rw [← map_pow, e, Valuation.map_sub_eq_of_lt_left _ (by rw [h_j_lower_bound]; exact hd), h_j_lower_bound]
  have theta_series_eq : ∀ i j, w (a i ^ 4 - a j ^ 4) < norm_sup w a ^ 4 → w (a j ^ 4 - a i ^ 4) < norm_sup w a ^ 4 :=
    fun i j h => by rwa [Valuation.map_sub_swap]
  have h_delta_lt_2 : ∀ i, w (a i) < norm_sup w a → w (a i ^ 8) < norm_sup w a ^ 8 := fun i h => by
    rw [map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
  obtain ⟨height_zero_one_bound, h_height_bound_7, h12⟩ := hon
  have h0 : w (a 0) = norm_sup w a := by
    by_contra h0
    have relative_measure_of_cell_submodule := lt_of_le_of_ne (hle 0) h0
    have l1 := lt_of_le_of_ne (hle 1) fun h => h0 (hp 1 0 (theta_series_eq 0 1 height_zero_one_bound) h)
    have height_2_decomposition := lt_of_le_of_ne (hle 2) fun h => h0 (hp 2 0 (theta_series_eq 0 2 h_height_bound_7) h)
    have height_2_forces_zero : w (a 3) < norm_sup w a := by
      refine lt_of_le_of_ne (hle 3) fun h3 => ?_
      have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8 := by linear_combination heq
      have hlt : w (a 1 ^ 8 + a 2 ^ 8 - a 0 ^ 8) < norm_sup w a ^ 8 :=
        lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
          (max_lt (h_delta_lt_2 1 l1) (h_delta_lt_2 2 height_2_decomposition))) (h_delta_lt_2 0 relative_measure_of_cell_submodule))
      rw [← e, map_pow, h3] at hlt
      exact lt_irrefl _ hlt
    obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun k => w (a k))
    have ht' : norm_sup w a = w (a t) := ht
    have cubic_diophantine_bound_for_helper_fn : ∀ t, w (a t) < norm_sup w a := by intro t; fin_cases t <;> assumption
    have hlt := cubic_diophantine_bound_for_helper_fn t
    rw [← ht'] at hlt
    exact lt_irrefl _ hlt
  have h1 := hp 0 1 height_zero_one_bound h0
  have h2 := hp 0 2 h_height_bound_7 h0
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · have hpos : 0 < norm_sup w a ^ 4 := lt_of_le_of_lt zero_le height_zero_one_bound
    have hP : w ((a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4)) < norm_sup w a ^ 8 := by
      have hy : w (a 1 ^ 4 + a 0 ^ 4) ≤ norm_sup w a ^ 4 :=
        le_trans (Valuation.map_add _ _ _)
          (max_le (by rw [map_pow]; exact pow_le_pow_left' (hle 1) 4)
          (by rw [map_pow]; exact pow_le_pow_left' (hle 0) 4))
      rw [map_mul, show 8 = 4 + 4 from rfl, pow_add]
      calc w (a 1 ^ 4 - a 0 ^ 4) * w (a 1 ^ 4 + a 0 ^ 4)
          ≤ w (a 1 ^ 4 - a 0 ^ 4) * norm_sup w a ^ 4 := mul_le_mul' le_rfl hy
        _ < norm_sup w a ^ 4 * norm_sup w a ^ 4 := mul_lt_mul_of_pos_right (theta_series_eq 0 1 height_zero_one_bound) hpos
    have h_is_integral_8 : w (a 2 ^ 8) = norm_sup w a ^ 8 := by rw [map_pow, h2]
    have e : a 3 ^ 8 = a 2 ^ 8 + (a 1 ^ 4 - a 0 ^ 4) * (a 1 ^ 4 + a 0 ^ 4) := by
      linear_combination heq
    have h_pow_mono_2 : w (a 3) ^ 8 = norm_sup w a ^ 8 := by
      rw [← map_pow, e, Valuation.map_add_eq_of_lt_left _ (by rw [h_is_integral_8]; exact hP), h_is_integral_8]
    exact le_antisymm (hle 3)
      ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num : 8 ≠ 0)).mp h_pow_mono_2.ge)

theorem derivation_symbol_valuation_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    cross_pair_norm D w (permuted_b a (algebraMap K F z) (1, s)) =
      max (w (pairwise_wronskian D a 0 2)) (w (pairwise_wronskian D a 1 3)) / norm_sup w a ^ 2 := by
  have hA := (valuation_invariant_under_transform D w a z hz (1, s)).1
  unfold cross_pair_norm
  rw [hA]
  cases s
  · rfl
  · exact congrArg (· / norm_sup w a ^ 2) (max_comm _ _)

theorem equal_valuation_lifted_to_extended {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (d : S.Dir)
    (htop : ∀ i, S.w d (a i) = norm_sup (S.w d) a) : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
  obtain ⟨t, -, ht⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.base_valuation (a k))
  intro i
  have hle : S.base_valuation (a i) ≤ norm_sup S.base_valuation a := Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ i)
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have ht' : norm_sup S.base_valuation a = S.base_valuation (a t) := ht
  rw [ht'] at hlt
  have h := valuation_directional_strictly_monotone S hlt d
  rw [htop i, htop t] at h
  exact lt_irrefl _ h

theorem valuation_bound_of_transformed_element {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (d : S.Dir)
    (s : Bool) (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (1, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ X ^ 2) :
    S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (1, s))) ≤ X := by
  unfold def_valuation_family_main_theorem_9 at hr
  rw [if_neg hc] at hr
  have hnb : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (1, s)) <
      term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (1, s)) ^ 8 :=
    lt_of_lt_of_le hr.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  have h2 : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (1, s))) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ morphism_evaluation_at_points
    unfold def_valuation_family_main_theorem_10
    rw [if_pos hnb]
    exact le_max_right _ _
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h2

theorem valuation_bound_of_product_expression {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hN : norm_sup S.base_valuation a ≠ 0)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (s : Bool)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)
    (convex_tendsto_zero : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, exists_compatible_beta, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    max_valuation_pair_existence S.base_valuation a h_lift_preserves_pair
  have h_ne_indices : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_2 : k ≠ l := by rcases exists_compatible_beta with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have m_ne_n : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have htop := equal_valuation_of_four_elements (S.w d) a heq hon
  have hL : ∀ u v, S.w d (pairwise_wronskian D a u v / (a u * a v)) = S.w d (pairwise_wronskian D a u v) * (norm_sup (S.w d) a ^ 2)⁻¹ :=
    fun u v => by rw [map_div₀, map_mul, htop u, htop v, sq, div_eq_mul_inv]
  have h_measure_bound_3 : ∀ u v, S.w d (pairwise_wronskian D a u v / (a u * a v)) ≤ pair_sup D (S.w d) a := fun u v => by
    rw [hL, pair_sup, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (u, v))) le_rfl
  set implies_E := cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (1, s)) with hnc
  have main_result_q_submodule_and_formal_series : S.w d (pairwise_wronskian D a k l / (a k * a l)) ≤ implies_E := by
    rw [hL, hnc, derivation_symbol_valuation_formula D (S.w d) a z hz s, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases exists_compatible_beta with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hZ' : (implies_E * pair_sup D (S.w d) a) ^ 2 ≤ X ^ 2 := by
    refine le_trans ?_ morphism_evaluation_at_points
    rw [← (valuation_invariant_under_transform D (S.w d) a z hz (1, s)).2]
    unfold def_valuation_family_main_theorem_10
    exact le_max_of_le_left (le_max_left _ _)
  obtain ⟨s1, s2⟩ := valuation_product_bound_conjunction (S.w d) e _ _ _ _ _ _ _ _ _
    (eighth_power_sum_directional_equality S a e he i j h_ne_indices hi hj d)
    (eighth_power_sum_directional_equality S a e he k l h_ne_2 hk hl d)
    (eighth_power_sum_directional_equality S a e he m n m_ne_n hm hn d)
    (eighth_power_sum_equals_fourth_power_square S a heq hN h1.1 i j hij d)
    (valuation_eighth_power_sum_pair_02 S a heq hN h1.2.1 k l exists_compatible_beta d)
    (valuation_eighth_power_sum_pair_12 S a heq hN h1.2.2 m n hmn d)
  have sq_le : ∀ γ : Γ, γ ^ 2 ≤ X ^ 2 → γ ≤ X := fun γ h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  refine ⟨?_, ?_⟩
  · by_cases hc : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)
    · exact convex_tendsto_zero hc
    · replace hc := not_lt.mp hc
      have hA : S.w d (pairwise_wronskian D a i j / (a i * a j)) ≤ S.w d (pairwise_wronskian D a k l / (a k * a l)) := by
        rw [← eighth_power_sum_directional_equality S a e he i j h_ne_indices hi hj d,
          ← eighth_power_sum_directional_equality S a e he k l h_ne_2 hk hl d, map_mul, map_mul,
          eighth_power_sum_equals_fourth_power_square S a heq hN h1.1 i j hij d,
          valuation_eighth_power_sum_pair_02 S a heq hN h1.2.1 k l exists_compatible_beta d]
        exact mul_le_mul' le_rfl (pow_le_pow_left' hc 2)
      apply sq_le
      rw [s1]
      calc S.w d (pairwise_wronskian D a i j / (a i * a j)) ^ 2 * S.w d (pairwise_wronskian D a k l / (a k * a l)) *
            S.w d (pairwise_wronskian D a m n / (a m * a n))
          ≤ pair_sup D (S.w d) a * implies_E * implies_E * pair_sup D (S.w d) a := by
            rw [sq]
            exact mul_le_mul' (mul_le_mul' (mul_le_mul' (h_measure_bound_3 i j) (hA.trans main_result_q_submodule_and_formal_series)) main_result_q_submodule_and_formal_series) (h_measure_bound_3 m n)
        _ = (implies_E * pair_sup D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
        _ ≤ X ^ 2 := hZ'
  · apply sq_le
    rw [s2]
    calc S.w d (pairwise_wronskian D a i j / (a i * a j)) * S.w d (pairwise_wronskian D a k l / (a k * a l)) ^ 2 *
          S.w d (pairwise_wronskian D a m n / (a m * a n))
        ≤ pair_sup D (S.w d) a * (implies_E * implies_E) * pair_sup D (S.w d) a := by
          rw [sq]
          exact mul_le_mul' (mul_le_mul' (h_measure_bound_3 i j) (mul_le_mul' main_result_q_submodule_and_formal_series main_result_q_submodule_and_formal_series)) (h_measure_bound_3 m n)
      _ = (implies_E * pair_sup D (S.w d) a) ^ 2 := by rw [sq]; ac_rfl
      _ ≤ X ^ 2 := hZ'


theorem derivative_of_eighth_power_valuation_bound {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) (h2 : w 2 ≤ 1) (h : F) :
    w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have m1 := hA.mul h h
  have max_val_second_pair := hA.mul (h ^ 2) (h ^ 2)
  have implication_chain_2 := hA.mul (h ^ 4) (h ^ 4)
  have a1 : h ^ 4 * h ^ 4 = h ^ 8 := by ring
  have a2 : h ^ 2 * h ^ 2 = h ^ 4 := by ring
  have a3 : h * h = h ^ 2 := by ring
  rw [a1] at implication_chain_2
  rw [a2] at max_val_second_pair
  rw [a3] at m1
  simp only [Nat.cast_ofNat] at m1 max_val_second_pair implication_chain_2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - h ^ 4 * δ (h ^ 4) - h ^ 4 * δ (h ^ 4)) +
      2 * h ^ 4 * (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2)) +
      2 * 2 * h ^ 6 * (δ (h ^ 2) - h * δ h - h * δ h) := by ring
  have h4 : w (2 * 2 : F) ≤ 1 := by rw [map_mul]; exact mul_le_one' h2 h2
  rw [e]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
  · refine implication_chain_2.trans (le_of_eq ?_)
    simp only [map_pow, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - h ^ 2 * δ (h ^ 2) - h ^ 2 * δ (h ^ 2))
        ≤ 1 * w h ^ 4 * (w 2 * (w (h ^ 2) * w (h ^ 2))) := mul_le_mul' (mul_le_mul' h2 le_rfl) max_val_second_pair
      _ = w 2 * w h ^ 8 := by
          simp only [map_pow, one_mul, ← pow_add]
          rw [mul_comm]; simp only [mul_assoc, ← pow_add]
  · rw [map_mul, map_mul, map_pow]
    calc w (2 * 2 : F) * w h ^ 6 * w (δ (h ^ 2) - h * δ h - h * δ h)
        ≤ 1 * w h ^ 6 * (w 2 * (w h * w h)) := mul_le_mul' (mul_le_mul' h4 le_rfl) m1
      _ = w 2 * w h ^ 8 := by
          rw [one_mul, ← sq, mul_comm, mul_assoc, ← pow_add]

theorem algebraic_identity_for_field_elements {F : Type} [Field F]
    (ab_det_eval h_field_expr derivation_basis_derivation_wronskian_galois_invariance complexified_derivative_map restricted_derivation h_rho_3 h_param_3 h_triple h_f_elem h B E e1 e2 ρ : F) (hh : h ≠ 0) (hB : B ≠ 0) (hE : E ≠ 0)
    (h2 : (2 : F) ≠ 0) (r1 : h_param_3 = h ^ 8 * restricted_derivation + E * h_rho_3 + e1) (r2 : h_rho_3 = 8 * h ^ 7 * h_field_expr + e2)
    (real_inequality_convexity : restricted_derivation = 2 * (4 * B ^ 7 * ab_det_eval + (B ^ 4 - 1) + ρ)) (zmod4_eval_ring_hom : h_triple = 8 * B ^ 7 * derivation_basis_derivation_wronskian_galois_invariance)
    (etale_lifting_2 : h_f_elem = h ^ 8 * h_triple + E * (8 * h ^ 7 * complexified_derivative_map)) :
    h ^ 4 * E * (complexified_derivative_map / h) * ((h_param_3 * complexified_derivative_map - h_field_expr * h_f_elem) / (h ^ 8 * E * h)) / 2 =
      h ^ 4 * (complexified_derivative_map / h) * (B ^ 8 * (4 * ((ab_det_eval * complexified_derivative_map - h_field_expr * derivation_basis_derivation_wronskian_galois_invariance) / (B * h))) +
        ((B ^ 4 - 1) * (complexified_derivative_map / h) + ρ * (complexified_derivative_map / h) + (E * e2 + e1) * (complexified_derivative_map / h) / (2 * h ^ 8))) := by
  subst r1 r2 real_inequality_convexity zmod4_eval_ring_hom etale_lifting_2
  field_simp
  ring

theorem valuation_product_formula_main_bound_case_analysis {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hA : approximation_sequence 2 w δ) (h2 : w 2 < 1)
    (h_9 : (2 : F) ≠ 0)
    (hrel : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (b : Fin 4 → F) (hb1 : b 1 ≠ 0) (h_growth_bound_5 : b 3 ≠ 0) (hw : w (b 1) = w (b 3))
    (c : F) (h_iterate_ge_two : c ^ 8 = 1) (hB : w (c * (b 0 / b 1) - 1) < 1)
    (hE : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0)
    (product_le_c_m_sq_both_le_m : w (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (product_le_c_m_sq_one_le_cm : w (2 * lam D b) < w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)))
    (product_le_c_m_sq_one_le_cm_sym : w (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) <
      w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3))) :
    w (def_valuation_family_main_theorem_3 D δ b) = w (lam D b) * w (4 * symbol D δ (c * (b 0 / b 1)) (b 1 / b 3)) := by
  have hL : lam D b = D (b 1 / b 3) / (b 1 / b 3) := by
    unfold lam pairwise_wronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hbe : diff_eighth_powers b / b 3 ^ 8 = (b 1 / b 3) ^ 8 * ((c * (b 0 / b 1)) ^ 8 - 1) := by
    unfold diff_eighth_powers
    rw [mul_pow, h_iterate_ge_two, one_mul]
    field_simp
  have h_deg : diff_eighth_powers b / (2 * b 1 ^ 4 * b 3 ^ 4) =
      (b 1 / b 3) ^ 4 * ((c * (b 0 / b 1)) ^ 8 - 1) / 2 := by
    unfold diff_eighth_powers
    rw [mul_pow, h_iterate_ge_two, one_mul]
    field_simp
  have linear_map_diff : w (b 1 / b 3) = 1 := by
    rw [map_div₀, hw, div_self (by simpa using h_growth_bound_5)]
  have height_bound_with_discriminant_height_and_lattice_definitions : b 1 / b 3 ≠ 0 := div_ne_zero hb1 h_growth_bound_5
  have lift_zeros_mod_nilpotent : def_valuation_family_main_theorem_3 D δ b = diff_eighth_powers b / (2 * b 1 ^ 4 * b 3 ^ 4) * lam D b *
      symbol D δ (diff_eighth_powers b / b 3 ^ 8) (b 1 / b 3) := by
    unfold def_valuation_family_main_theorem_3; ring
  rw [lift_zeros_mod_nilpotent, h_deg, hbe, hL]
  rw [hL] at product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm product_le_c_m_sq_one_le_cm_sym
  generalize c * (b 0 / b 1) = B at *
  generalize b 1 / b 3 = h at *
  have hwB : w B = 1 := by
    have e : B = 1 + (B - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have hB0 : B ≠ 0 := by intro h0; rw [h0, map_zero] at hwB; exact zero_ne_one hwB
  set E := B ^ 8 - 1 with h_e_def
  set L := D h / h with hessian_def
  set J := 4 * symbol D δ B h with def_j_eq
  have hρ := hrel B hB
  have he1 := hA.mul (h ^ 8) E
  have e2_intertwining := derivative_of_eighth_power_valuation_bound w δ hA h2.le h
  simp only [Nat.cast_ofNat] at he1
  have fiber_product_construction := algebraic_identity_for_field_elements (δ B) (δ h) (D B) (D h) (δ E) (δ (h ^ 8)) (δ (h ^ 8 * E))
    (D E) (D (h ^ 8 * E)) h B E (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))
    (δ (h ^ 8) - 8 * h ^ 7 * δ h) (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) height_bound_with_discriminant_height_and_lattice_definitions hB0 hE h_9
    (by ring) (by ring) (by field_simp; ring)
    (by rw [h_e_def, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
    (by rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring)
  have log_bound : h ^ 4 * E / 2 * L * symbol D δ (h ^ 8 * E) h =
      h ^ 4 * L * (B ^ 8 * J + (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
        (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
          (2 * h ^ 8))) := by
    rw [hessian_def, def_j_eq]; unfold symbol
    rw [← fiber_product_construction]; ring
  rw [log_bound]
  have exists_lift_with_decomposition : w 2 ≠ 0 := by simpa using h_9
  have j_squared_eq_neg_one : w J ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le product_le_c_m_sq_one_le_cm)
  have h_valuation_lift : w (B ^ 8 * J) = w J := by rw [map_mul, map_pow, hwB, one_pow, one_mul]
  have t2 : w ((δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) < w J := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' hρ le_rfl) ?_
    have etale_lifting_3 : w (B ^ 2 - 1) ≤ 1 :=
      Valuation.map_sub_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    have a1 : w (2 * (B ^ 2 - 1)) * w L < w J := by
      refine lt_of_le_of_lt ?_ product_le_c_m_sq_one_le_cm
      rw [map_mul, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) etale_lifting_3) le_rfl
    have a2 : w 4 * w L < w J := by
      refine lt_of_le_of_lt ?_ product_le_c_m_sq_one_le_cm
      rw [map_mul, show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_le_mul' (by simpa using mul_le_mul' (le_refl (w 2)) h2.le) le_rfl
    have a3 : w (B ^ 8 - 1) * w L < w J := by rw [← map_mul]; exact product_le_c_m_sq_one_le_cm_sym
    rcases max_choice (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) with hm | hm <;> rw [hm]
    · exact a1
    · rcases max_choice (w 4) (w (B ^ 8 - 1)) with hm' | hm' <;> rw [hm']
      · exact a2
      · exact a3
  have bound_on_bind_one_pow_lie_lattice_entry_bounds : w ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
      L / (2 * h ^ 8)) < w J := by
    have e : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) *
        L / (2 * h ^ 8) = ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) * L * (h ^ 8)⁻¹ := by
      field_simp
    rw [e, map_mul, map_mul, map_inv₀, map_pow, linear_map_diff, one_pow, inv_one, mul_one]
    refine lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) (show w E * w L < w J by rw [← map_mul]; exact product_le_c_m_sq_one_le_cm_sym)
    have H : w (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8)))
        ≤ w 2 * w E := by
      refine Valuation.map_add_le _ ?_ ?_
      · rw [map_mul]
        calc w E * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w E * (w 2 * w h ^ 8) := mul_le_mul' le_rfl e2_intertwining
          _ = w 2 * w E := by rw [linear_map_diff, one_pow, mul_one, mul_comm]
      · refine he1.trans (le_of_eq ?_)
        rw [map_pow, linear_map_diff, one_pow, one_mul]
    have e2 : (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) =
        2 * ((E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) +
          (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) / 2) := by
      field_simp
    rw [e2, map_mul] at H
    have := mul_le_mul' (le_refl (w 2)⁻¹) H
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ exists_lift_with_decomposition, one_mul, one_mul] at this
  have h_prod_bound : w (((B ^ 4 - 1) * L + (δ E / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * L) +
      (E * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * E) - h ^ 8 * δ E - E * δ (h ^ 8))) * L /
        (2 * h ^ 8)) < w (B ^ 8 * J) := by
    rw [h_valuation_lift]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt product_le_c_m_sq_both_le_m t2)) bound_on_bind_one_pow_lie_lattice_entry_bounds)
  rw [map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_prod_bound, h_valuation_lift, map_pow, linear_map_diff, one_pow,
    one_mul]

theorem valuation_bound_of_fourth_root_unity_derivative {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : approximation_sequence 2 w δ) (h2 : w 2 ≤ 1) (c : F) (h_c_sq_bound : c ^ 4 = 1) : w (4 * δ c) ≤ w 2 := by
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, h_c_sq_bound, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have m1 := hA.mul c c
  have max_val_second_pair := hA.mul (c ^ 2) (c ^ 2)
  have m0 := hA.mul 1 1
  simp only [Nat.cast_ofNat, map_one, mul_one, one_mul] at m1 max_val_second_pair m0
  rw [show c * c = c ^ 2 by ring] at m1
  rw [show c ^ 2 * c ^ 2 = c ^ 4 by ring, h_c_sq_bound] at max_val_second_pair
  have e : 4 * δ c = c⁻¹ ^ 3 * (-(δ 1 - δ 1 - δ 1) - (δ 1 - c ^ 2 * δ (c ^ 2) - c ^ 2 * δ (c ^ 2)) -
      2 * c ^ 2 * (δ (c ^ 2) - c * δ c - c * δ c)) := by
    have hc0 : c ≠ 0 := by rintro rfl; norm_num at h_c_sq_bound
    field_simp
    ring
  rw [e, map_mul, map_pow, map_inv₀, hwc, inv_one, one_pow, one_mul]
  refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_
  · rw [Valuation.map_neg]; exact m0
  · refine max_val_second_pair.trans (le_of_eq ?_)
    rw [map_pow, hwc, one_pow, mul_one, mul_one]
  · rw [map_mul, map_mul, map_pow, hwc, one_pow, mul_one]
    calc w 2 * w (δ (c ^ 2) - c * δ c - c * δ c) ≤ w 2 * (w 2 * (w c * w c)) :=
          mul_le_mul' le_rfl m1
      _ ≤ 1 * w 2 := by rw [hwc, mul_one, mul_one]; exact mul_le_mul' h2 le_rfl
      _ = w 2 := one_mul _

theorem field_element_algebraic_expansion {F : Type} [Field F]
    (x y t c x_value h_nu_bound_2 h_delta_le_t_2 h_chosen_element h_derivation_def h_field_expr w_param_3 w_param h_witness_25 φ formal_derivative_coefficientwise derivative_y_cubic_relation four_element_configuration Q : F) (hx : x ≠ 0) (hy : y ≠ 0)
    (ht : t ≠ 0) (hc : c ≠ 0) :
    4 * ((w_param * ((t * derivative_y_cubic_relation - y * four_element_configuration) / t ^ 2) - h_witness_25 * (c * ((y * formal_derivative_coefficientwise - x * derivative_y_cubic_relation) / y ^ 2))) /
      (c * (x / y) * (y / t))) - Q =
      (4 * (x * (four_element_configuration * h_nu_bound_2 - h_delta_le_t_2 * derivative_y_cubic_relation) - formal_derivative_coefficientwise * (t * h_nu_bound_2 - h_delta_le_t_2 * y) + x_value * (t * derivative_y_cubic_relation - four_element_configuration * y)) -
        Q * (x * y * t)) / (x * y * t) +
      4 * ((w_param - w_param_3 - φ * (c * ((y * formal_derivative_coefficientwise - x * derivative_y_cubic_relation) / y ^ 2))) / (c * (x / y))) *
        (((t * derivative_y_cubic_relation - y * four_element_configuration) / t ^ 2) / (y / t)) -
      4 * ((h_witness_25 - h_field_expr - φ * ((t * derivative_y_cubic_relation - y * four_element_configuration) / t ^ 2)) / (y / t)) *
        (((y * formal_derivative_coefficientwise - x * derivative_y_cubic_relation) / y ^ 2) / (x / y)) +
      4 * ((w_param_3 - c * h_derivation_def - x / y * h_chosen_element) / (c * (x / y))) * (((t * derivative_y_cubic_relation - y * four_element_configuration) / t ^ 2) / (y / t)) +
      4 * h_chosen_element / c * (((t * derivative_y_cubic_relation - y * four_element_configuration) / t ^ 2) / (y / t)) -
      4 * ((x_value - x / y * h_nu_bound_2 - y * h_derivation_def) / x) * (((t * derivative_y_cubic_relation - y * four_element_configuration) / t ^ 2) / (y / t)) +
      4 * ((h_nu_bound_2 - y / t * h_delta_le_t_2 - t * h_field_expr) / y) * (((y * formal_derivative_coefficientwise - x * derivative_y_cubic_relation) / y ^ 2) / (x / y)) := by
  field_simp
  ring

theorem valuation_bound_of_scaled_quotient {F : Type} [Field F] (w : Valuation F Γ) (ε den d : F) (Λ : Γ)
    (h2 : w 2 ≤ 1) (hden : den ≠ 0) (hε : w ε ≤ w 2 * w den) (hd : w d ≤ Λ) :
    w (4 * (ε / den) * d) ≤ w 2 * Λ := by
  have hw0 : w den ≠ 0 := by simpa using hden
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2 h2
  have hq : w (ε / den) ≤ w 2 := by
    rw [map_div₀, div_eq_mul_inv]
    have := mul_le_mul' hε (le_refl (w den)⁻¹)
    rwa [mul_assoc, mul_inv_cancel₀ hw0, mul_one] at this
  rw [map_mul, map_mul]
  calc w 4 * w (ε / den) * w d ≤ 1 * w 2 * Λ := mul_le_mul' (mul_le_mul' h4 hq) hd
    _ = w 2 * Λ := by rw [one_mul]

theorem valuation_bound_of_symbol_with_modified_derivation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (hA : approximation_sequence 2 w δ)
    (φ : F) (hφ : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1)
    (x y t c Q : F) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (h_c_sq_bound : c ^ 4 = 1) (hdc_2 : D c = 0)
    (Λ : Γ) (hΛ : Λ ≠ 0) (l1 : w (D x / x - D y / y) ≤ Λ) (height_2_decomposition : w (D y / y - D t / t) ≤ Λ)
    (hn : w (4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) < Λ * w (x * y * t)) :
    w (4 * symbol D δ' (c * (x / y)) (y / t) - Q) < Λ := by
  have hc : c ≠ 0 := by rintro rfl; norm_num at h_c_sq_bound
  have hwc : w c = 1 := by
    have h : w c ^ 4 = 1 := by rw [← map_pow, h_c_sq_bound, map_one]
    exact (pow_eq_one_iff.mp h).resolve_right (by norm_num)
  have hDA : D (x / y) = (y * D x - x * D y) / y ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have h_derivative_extension : D (y / t) = (t * D y - y * D t) / t ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have quotient_rule_deriv : D (c * (x / y)) = c * ((y * D x - x * D y) / y ^ 2) := by
    rw [Derivation.leibniz, hdc_2, hDA]; simp only [smul_eq_mul, mul_zero, add_zero]
  have polynomial_hom_add_variable : ((t * D y - y * D t) / t ^ 2) / (y / t) = D y / y - D t / t := by field_simp
  have dA : ((y * D x - x * D y) / y ^ 2) / (x / y) = D x / x - D y / y := by field_simp
  have h2' := h2.le
  have h_lower_bound_3 : w 2 * Λ < Λ := mul_lt_of_lt_one_left (zero_lt_iff.mpr hΛ) h2
  have hφ1 := hφ (c * (x / y))
  rw [quotient_rule_deriv] at hφ1
  have hφ2 := hφ (y / t)
  rw [h_derivative_extension] at hφ2
  have implication_chain_2 := hA.mul c (x / y)
  have galois_division_valuation := hA.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at galois_division_valuation
  have transfer_integral_closure := hA.mul (y / t) t
  rw [div_mul_cancel₀ y ht] at transfer_integral_closure
  simp only [Nat.cast_ofNat] at implication_chain_2 galois_division_valuation transfer_integral_closure
  unfold symbol
  rw [h_derivative_extension, quotient_rule_deriv, field_element_algebraic_expansion x y t c (δ x) (δ y) (δ t) (δ c) (δ (x / y)) (δ (y / t))
    (δ (c * (x / y))) (δ' (c * (x / y))) (δ' (y / t)) φ (D x) (D y) (D t) Q hx hy ht hc, polynomial_hom_add_variable, dA]
  have h_xyz_nonzero : x * y * t ≠ 0 := mul_ne_zero (mul_ne_zero hx hy) ht
  have t0 : w ((4 * (x * (D t * δ y - δ t * D y) - D x * (t * δ y - δ t * y) +
      δ x * (t * D y - D t * y)) - Q * (x * y * t)) / (x * y * t)) < Λ := by
    have hw0 : w (x * y * t) ≠ 0 := by simpa using h_xyz_nonzero
    rw [map_div₀, div_eq_mul_inv]
    calc _ < Λ * w (x * y * t) * (w (x * y * t))⁻¹ :=
          mul_lt_mul_of_pos_right hn (zero_lt_iff.mpr (inv_ne_zero hw0))
      _ = Λ := by rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  have t1 := valuation_bound_of_scaled_quotient w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy)) hφ1 height_2_decomposition
  have t2 := valuation_bound_of_scaled_quotient w _ _ _ Λ h2' (div_ne_zero hy ht) hφ2 l1
  have bound_on_bind_one_pow_lie_lattice_entry_bounds := valuation_bound_of_scaled_quotient w _ _ _ Λ h2' (mul_ne_zero hc (div_ne_zero hx hy))
    (implication_chain_2.trans (le_of_eq (by rw [map_mul]))) height_2_decomposition
  have height_decrease_and_nor_bound_conclusion := valuation_bound_of_scaled_quotient w _ _ (D y / y - D t / t) Λ h2' hx
    (galois_division_valuation.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ x hy]))) height_2_decomposition
  have relation_implies_algebraicity_lie_lattice_entry_bounds := valuation_bound_of_scaled_quotient w _ _ (D x / x - D y / y) Λ h2' hy
    (transfer_integral_closure.trans (le_of_eq (by rw [← map_mul, div_mul_cancel₀ y ht]))) l1
  have norm_of_four_lt_t : w (4 * δ c / c * (D y / y - D t / t)) ≤ w 2 * Λ := by
    rw [map_mul, map_div₀, hwc, div_one]
    exact mul_le_mul' (valuation_bound_of_fourth_root_unity_derivative w δ hA h2' c h_c_sq_bound) height_2_decomposition
  have L := fun {u v : F} (hu : w u < Λ) (boolean_component_weight : w v < Λ) =>
    (⟨lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hu boolean_component_weight),
      lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hu boolean_component_weight)⟩ : w (u + v) < Λ ∧ w (u - v) < Λ)
  exact (L (L (L (L (L (L t0 (t1.trans_lt h_lower_bound_3)).1 (t2.trans_lt h_lower_bound_3)).2 (bound_on_bind_one_pow_lie_lattice_entry_bounds.trans_lt h_lower_bound_3)).1
    (norm_of_four_lt_t.trans_lt h_lower_bound_3)).1 (height_decrease_and_nor_bound_conclusion.trans_lt h_lower_bound_3)).2 (relation_implies_algebraicity_lie_lattice_entry_bounds.trans_lt h_lower_bound_3)).1

theorem existence_fourth_root_near_one {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (z : K) (hz : z ^ 8 = -1) (A : F) (hA : w (A ^ 4 - 1) < 1) :
    ∃ κ : K, κ ^ 4 = 1 ∧ w (algebraMap K F κ * A - 1) < 1 := by
  set ι := z ^ 4 with hι
  have h_card_bound_4 : ι ^ 2 = -1 := by rw [hι, ← pow_mul]; exact hz
  have hι' : (algebraMap K F ι) ^ 2 = -1 := by rw [← map_pow, h_card_bound_4, map_neg, map_one]
  by_contra hno
  push_neg at hno
  have h1 := hno 1 (by norm_num)
  have h2 := hno (-1) (by norm_num)
  have h3 := hno ι (by rw [show 4 = 2 * 2 from rfl, pow_mul, h_card_bound_4]; norm_num)
  have h4 := hno (-ι) (by rw [show 4 = 2 * 2 from rfl, pow_mul, neg_sq, h_card_bound_4]; norm_num)
  have e : (algebraMap K F 1 * A - 1) * (algebraMap K F (-1) * A - 1) *
      ((algebraMap K F ι * A - 1) * (algebraMap K F (-ι) * A - 1)) = -(A ^ 4 - 1) := by
    simp only [map_one, map_neg]
    linear_combination (A ^ 2 - 1) * A ^ 2 * hι'
  have := one_le_mul (one_le_mul h1 h2) (one_le_mul h3 h4)
  have hA' : w (-(A ^ 4 - 1)) < 1 := by rwa [Valuation.map_neg]
  rw [← e, map_mul, map_mul, map_mul] at hA'
  exact absurd hA' (not_lt.mpr this)

theorem valuation_product_formula_for_b_tuple (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (b : Fin 4 → F) (corollary_Q : b 0 ≠ 0) (hb1 : b 1 ≠ 0)
    (h_growth_bound_5 : b 3 ≠ 0) (Q : F) (hQ : S.base_valuation Q = pair_sup D S.base_valuation a) (hep : pair_sup D S.base_valuation a ≠ 0)
    (hn : S.base_valuation (4 * (b 0 * (D (b 3) * S.δ0 (b 1) - S.δ0 (b 3) * D (b 1)) -
      D (b 0) * (b 3 * S.δ0 (b 1) - S.δ0 (b 3) * b 1) + S.δ0 (b 0) * (b 3 * D (b 1) -
        D (b 3) * b 1)) - Q * (b 0 * b 1 * b 3)) < pair_sup D S.base_valuation a * S.base_valuation (b 0 * b 1 * b 3))
    (l1 : S.base_valuation (D (b 0) / b 0 - D (b 1) / b 1) ≤ pair_sup D S.base_valuation a)
    (height_2_decomposition : S.base_valuation (D (b 1) / b 1 - D (b 3) / b 3) ≤ pair_sup D S.base_valuation a)
    (l_pos : S.base_valuation (lam D b) ≤ pair_sup D S.base_valuation a) (d : S.Dir) (hw : S.w d (b 1) = S.w d (b 3))
    (homogeneous_ideal_mem : S.w d ((b 0 / b 1) ^ 4 - 1) < 1) (hE : (b 0 / b 1) ^ 8 - 1 ≠ 0)
    (from_membership : S.w d ((b 0 / b 1) ^ 4 - 1) * S.w d (lam D b) < S.w d Q) :
    S.w d (def_valuation_family_main_theorem_3 D (S.δ d) b) = S.w d (lam D b) * S.w d Q := by
  have h_9 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hs0 : S.base_valuation 2 < 1 := by have := S.small; exact_mod_cast this
  obtain ⟨φ, hφ⟩ := S.compat d
  simp only [Nat.cast_ofNat] at hφ
  obtain ⟨κ, h_kappa_le_quarter, hB⟩ := existence_fourth_root_near_one (S.w d) z hz (b 0 / b 1) homogeneous_ideal_mem
  set c := algebraMap K F κ with h_c_def_4
  have h_c_sq_bound : c ^ 4 = 1 := by rw [h_c_def_4, ← map_pow, h_kappa_le_quarter, map_one]
  have h_iterate_ge_two : c ^ 8 = 1 := by rw [show 8 = 4 * 2 from rfl, pow_mul, h_c_sq_bound, one_pow]
  have hdc_2 : D c = 0 := Derivation.map_algebraMap D κ
  have alpha_idempotent_on_projection := S.alpha_idempotent_on_projection
  have j_squared_eq_neg_one := valuation_bound_of_symbol_with_modified_derivation D S.base_valuation S.δ0 (S.δ d) alpha_idempotent_on_projection φ hφ hs0 (b 0) (b 1) (b 3) c Q
    corollary_Q hb1 h_growth_bound_5 h_c_sq_bound hdc_2 (pair_sup D S.base_valuation a) hep l1 height_2_decomposition hn
  set J := 4 * symbol D (S.δ d) (c * (b 0 / b 1)) (b 1 / b 3) with def_j_eq
  have height_sum_bound_3 : S.base_valuation J = pair_sup D S.base_valuation a := by
    rw [← hQ]; exact Valuation.map_eq_of_sub_lt _ (by rw [hQ]; exact j_squared_eq_neg_one)
  have matrix_j_def : S.w d J = S.w d Q := valuation_perturbation_invariance S (by rw [hQ]; exact j_squared_eq_neg_one) d
  have hwB : S.w d (c * (b 0 / b 1)) = 1 := by
    have e : c * (b 0 / b 1) = 1 + (c * (b 0 / b 1) - 1) := by ring
    rw [e]; exact Valuation.map_one_add_of_lt _ hB
  have integrality_adjoint_kernel_2 : (c * (b 0 / b 1)) ^ 4 - 1 = (b 0 / b 1) ^ 4 - 1 := by rw [mul_pow, h_c_sq_bound, one_mul]
  have product_le_c_m_sq_both_le_m : S.w d (((c * (b 0 / b 1)) ^ 4 - 1) * lam D b) < S.w d J := by
    rw [integrality_adjoint_kernel_2, map_mul, matrix_j_def]; exact from_membership
  have product_le_c_m_sq_one_le_cm : S.w d (2 * lam D b) < S.w d J := by
    refine valuation_directional_strictly_monotone S ?_ d
    rw [height_sum_bound_3, map_mul]
    calc S.base_valuation 2 * S.base_valuation (lam D b) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a := mul_le_mul' le_rfl l_pos
      _ < pair_sup D S.base_valuation a := mul_lt_of_lt_one_left (zero_lt_iff.mpr hep) hs0
  have product_le_c_m_sq_one_le_cm_sym : S.w d (((c * (b 0 / b 1)) ^ 8 - 1) * lam D b) < S.w d J := by
    refine lt_of_le_of_lt ?_ product_le_c_m_sq_both_le_m
    have e : (c * (b 0 / b 1)) ^ 8 - 1 =
        ((c * (b 0 / b 1)) ^ 4 - 1) * ((c * (b 0 / b 1)) ^ 4 + 1) := by
      ring
    have q_lam_sq_nonneg : S.w d ((c * (b 0 / b 1)) ^ 4 + 1) ≤ 1 :=
      Valuation.map_add_le _ (by rw [map_pow, hwB, one_pow]) (by rw [map_one])
    rw [e, map_mul, map_mul, map_mul]
    calc S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * S.w d ((c * (b 0 / b 1)) ^ 4 + 1) * S.w d (lam D b)
        ≤ S.w d ((c * (b 0 / b 1)) ^ 4 - 1) * 1 * S.w d (lam D b) :=
          mul_le_mul' (mul_le_mul' le_rfl q_lam_sq_nonneg) le_rfl
      _ = _ := by rw [mul_one]
  have h_k_exists : (c * (b 0 / b 1)) ^ 8 - 1 ≠ 0 := by rw [mul_pow, h_iterate_ge_two, one_mul]; exact hE
  have hrel := (polynomial_evaluation_main_result K F (S.w d) (S.δ d) (valuation_of_two_less_than_one S d) (S.ap d)).2
  rw [valuation_product_formula_main_bound_case_analysis D (S.w d) (S.δ d) (S.ap d) (valuation_of_two_less_than_one S d) h_9 hrel b
    hb1 h_growth_bound_5 hw c h_iterate_ge_two hB h_k_exists product_le_c_m_sq_both_le_m product_le_c_m_sq_one_le_cm product_le_c_m_sq_one_le_cm_sym, matrix_j_def]

theorem symbol_expansion_first_variant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaled_cross_difference D δ (four_permutations 1 a) 0 = 4 * (a 0 * (D (a 3) * δ (a 2) - δ (a 3) * D (a 2)) -
      D (a 0) * (a 3 * δ (a 2) - δ (a 3) * a 2) + δ (a 0) * (a 3 * D (a 2) - D (a 3) * a 2)) := by
  unfold scaled_cross_difference three_by_three_determinant_minor four_permutations
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem symbol_expansion_second_variant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaled_cross_difference D δ (four_permutations 0 a) 0 = 4 * (a 1 * (D (a 2) * δ (a 3) - δ (a 2) * D (a 3)) -
      D (a 1) * (a 2 * δ (a 3) - δ (a 2) * a 3) + δ (a 1) * (a 2 * D (a 3) - D (a 2) * a 3)) := by
  unfold scaled_cross_difference three_by_three_determinant_minor four_permutations
  congr 1
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem frac_ineq_p_lt_N4 (r p e N : Γ) (hr : r ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (hN : N ≠ 0) (h : p < N ^ 4) : r / N ^ 4 * (e * p ^ 2) < p * e * r := by
  have ideal_power_membership_2 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  have e1 : r / N ^ 4 * (e * p ^ 2) = p * e * r * (p * (N ^ 4)⁻¹) := by
    rw [div_eq_mul_inv, sq]; ac_rfl
  have hlt : p * (N ^ 4)⁻¹ < 1 := by
    calc p * (N ^ 4)⁻¹ < N ^ 4 * (N ^ 4)⁻¹ :=
          mul_lt_mul_of_pos_right h (zero_lt_iff.mpr (inv_ne_zero ideal_power_membership_2))
      _ = 1 := mul_inv_cancel₀ ideal_power_membership_2
  rw [e1]
  exact mul_lt_of_lt_one_right (zero_lt_iff.mpr (mul_ne_zero (mul_ne_zero hp he) hr)) hlt

theorem valuation_bound_n_minus_P_e_R {F : Type} [Field F] (w : Valuation F Γ) (N pair_sup : Γ)
    (n R P e m u s x y t : F) (hN : N ≠ 0) (h2 : w 2 < 1) (hR : w R = N ^ 4) (hP : w P = N ^ 4)
    (he : w e * N ^ 8 = pair_sup) (hep : pair_sup ≠ 0) (hx : w x = N) (hy : w y = N) (ht : w t = N)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hb_applied : w (n * R - P * (t * m)) < pair_sup * N ^ 7) (hm : w (m / (x * y) - e * u) < pair_sup)
    (hu : u - R ^ 2 = 2 * s) (hs : w s ≤ N ^ 8) :
    w (n - P * e * R * (x * y * t)) < pair_sup * w (x * y * t) := by
  have r_nonneg : R ≠ 0 := by intro h0; rw [h0, map_zero] at hR; exact pow_ne_zero 4 hN hR.symm
  have h_xyz_nonzero : w (x * y * t) = N ^ 3 := by
    rw [map_mul, map_mul, hx, hy, ht]; simp only [pow_succ, pow_zero, one_mul]
  have key : n - P * e * R * (x * y * t) = ((n * R - P * (t * m)) +
      P * t * (x * y) * (m / (x * y) - e * u) + P * (x * y * t) * e * (2 * s)) / R := by
    rw [← hu]; field_simp; ring
  have h_pos_product_3 : 0 < pair_sup * N ^ 7 := zero_lt_iff.mpr (mul_ne_zero hep (pow_ne_zero _ hN))
  have product_le_exponential : w (P * t * (x * y) * (m / (x * y) - e * u)) < pair_sup * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, map_mul, hP, ht, hx, hy]
    calc N ^ 4 * N * (N * N) * w (m / (x * y) - e * u) = N ^ 7 * w (m / (x * y) - e * u) := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ < N ^ 7 * pair_sup := mul_lt_mul_of_pos_left hm (zero_lt_iff.mpr (pow_ne_zero _ hN))
      _ = pair_sup * N ^ 7 := mul_comm _ _
  have card_le_two_pow_threshold : w (P * (x * y * t) * e * (2 * s)) < pair_sup * N ^ 7 := by
    rw [map_mul, map_mul, map_mul, hP, h_xyz_nonzero, map_mul]
    calc N ^ 4 * N ^ 3 * w e * (w 2 * w s) ≤ N ^ 4 * N ^ 3 * w e * (w 2 * N ^ 8) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hs)
      _ = w 2 * (pair_sup * N ^ 7) := by
          rw [← he]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      _ < pair_sup * N ^ 7 := mul_lt_of_lt_one_left h_pos_product_3 h2
  have hsum : w ((n * R - P * (t * m)) + P * t * (x * y) * (m / (x * y) - e * u) +
      P * (x * y * t) * e * (2 * s)) < pair_sup * N ^ 7 :=
    lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _)
      (max_lt hb_applied product_le_exponential)) card_le_two_pow_threshold)
  rw [key, map_div₀, hR, h_xyz_nonzero, div_eq_mul_inv]
  have ideal_power_membership_2 : N ^ 4 ≠ 0 := pow_ne_zero _ hN
  calc _ < pair_sup * N ^ 7 * (N ^ 4)⁻¹ :=
        mul_lt_mul_of_pos_right hsum (zero_lt_iff.mpr (inv_ne_zero ideal_power_membership_2))
    _ = pair_sup * N ^ 3 := by
      rw [show N ^ 7 = N ^ 3 * N ^ 4 by rw [← pow_add], ← mul_assoc, mul_assoc _ (N ^ 4),
        mul_inv_cancel₀ ideal_power_membership_2, mul_one]

theorem valuation_diff_of_eighth_powers {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (N : Γ)
    (hN : N ≠ 0) (h2 : w 2 < 1) (hle : ∀ i, w (a i) ≤ N)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hR : w (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) :
    w ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < N ^ 4 := by
  set x := (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) with h_x_def
  have h4 : ∀ i j, w (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, map_pow, map_pow, show 8 = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have valuation_ring_hom_prop : w x ≤ N ^ 4 := by
    have h_a4_ne_zero : ∀ i, w (a i ^ 4) ≤ N ^ 4 := fun i => by
      rw [map_pow]; exact pow_le_pow_left' (hle i) 4
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (h_a4_ne_zero 1) (h_a4_ne_zero 3))
      (Valuation.map_sub_le _ (h_a4_ne_zero 0) (h_a4_ne_zero 2))
  refine lt_of_le_of_ne valuation_ring_hom_prop fun hx => ?_
  have e : x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x) =
      2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 - (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4)) := by
    rw [h_x_def]; linear_combination heq
  have n_def_eq : (0 : Γ) < N ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_j_bound_2 : w (2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) < N ^ 8 := by
    rw [map_mul, map_mul, hR, hx, ← pow_add]; exact mul_lt_of_lt_one_left n_def_eq h2
  have h_det_norm_lower_bound : w (x ^ 2) = N ^ 8 := by rw [map_pow, hx, ← pow_mul]
  have hlhs : w (x ^ 2 + 2 * ((a 0 ^ 4 - a 2 ^ 4) * x)) = N ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [h_det_norm_lower_bound]; exact h_j_bound_2), h_det_norm_lower_bound]
  have hrhs : w (2 * (a 0 ^ 4 * a 2 ^ 4 - a 1 ^ 4 * a 3 ^ 4 -
      (a 0 ^ 4 * a 0 ^ 4 - a 1 ^ 4 * a 1 ^ 4))) < N ^ 8 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl (Valuation.map_sub_le _
      (Valuation.map_sub_le _ (h4 0 2) (h4 1 3)) (Valuation.map_sub_le _ (h4 0 0) (h4 1 1)))) ?_
    exact mul_lt_of_lt_one_left n_def_eq h2
  rw [e] at hlhs
  exact absurd hlhs (ne_of_lt hrhs)

theorem valuation_bound_e2_diff_products (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (hb_applied : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 ^ 2 +
      (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3) * (four_permutations k a 1 * pairwise_wronskian D (four_permutations k a) 2 3)) <
        pair_sup D S.base_valuation a ^ 2 * norm_sup S.base_valuation a ^ 6 ∧
    S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations k a) 0 * (four_permutations k a 0 ^ 4 - four_permutations k a 2 ^ 4) -
      (four_permutations k a 0 ^ 4 - four_permutations k a 1 ^ 4) * (four_permutations k a 2 * pairwise_wronskian D (four_permutations k a) 1 3)) <
        pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7)
    (d : S.Dir) (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (1, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)
    (hPR : S.w d (a 0 ^ 4 - a 2 ^ 4) < S.w d (a 0 ^ 4 - a 1 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0)
    change S.base_valuation (a 0) ≤ norm_sup S.base_valuation a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have htd := equal_valuation_of_four_elements (S.w d) a hs.eq hon
  have cubic_diophantine_bound_for_helper_fn := equal_valuation_lifted_to_extended S a d htd
  have h_det_nonzero : norm_sup (S.w d) a ≠ 0 := by rw [← htd 0]; simpa using hs.ne 0
  have e0_e2_identity : S.base_valuation 2 < 1 := by have := S.small; exact_mod_cast this
  have hle : ∀ i, S.base_valuation (a i) ≤ norm_sup S.base_valuation a := fun i => le_of_eq (cubic_diophantine_bound_for_helper_fn i)
  have mv_polynomial_bounded_by_power : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := fun i j => by
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  have hep : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    have := mv_polynomial_bounded_by_power 0 1
    rw [h0, zero_mul] at this
    exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have he0 : e ≠ 0 := by
    intro h0; rw [h0, map_zero, zero_mul] at he; exact hep he.1.symm
  have hN2 : S.base_valuation (a 0) * S.base_valuation (a 0) = norm_sup S.base_valuation a ^ 2 := by rw [cubic_diophantine_bound_for_helper_fn 0, sq]
  have pdiv : ∀ i j k l, S.base_valuation (pairwise_wronskian D a i j / (a k * a l)) ≤ pair_sup D S.base_valuation a := fun i j k l => by
    rw [map_div₀, map_mul, cubic_diophantine_bound_for_helper_fn k, cubic_diophantine_bound_for_helper_fn l, ← sq, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact mv_polynomial_bounded_by_power i j
  have dl : ∀ i j, S.base_valuation (D (a i) / a i - D (a j) / a j) ≤ pair_sup D S.base_valuation a := fun i j => by
    have e1 : D (a i) / a i - D (a j) / a j = pairwise_wronskian D a j i / (a j * a i) := by
      unfold pairwise_wronskian; field_simp [hs.ne i, hs.ne j]
    rw [e1]; exact pdiv j i j i
  have term_dnarqc := valuation_diff_of_eighth_powers S.base_valuation a (norm_sup S.base_valuation a) hN e0_e2_identity hle hs.eq h1.2.1
  have h_tower_le : S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) :=
    valuation_perturbation_invariance S (by rw [h1.2.1]; exact term_dnarqc) d
  have delta_fourth_power : S.base_valuation (a 1 ^ 4 - a 3 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
    rw [← h1.2.1]; exact Valuation.map_eq_of_sub_lt _ (by rw [h1.2.1]; exact term_dnarqc)
  have h_radius_bound_4 : S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    have e' : a 1 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 2 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) := by ring
    rw [e', Valuation.map_sub_eq_of_lt_right _ hPR]
  have is_homogeneous : S.w d (pairwise_wronskian D a 2 3 / (a 2 * a 3)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 := by
    rw [← eighth_power_sum_directional_equality S a e he 2 3 (by decide) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) d, map_mul,
      eighth_power_sum_equals_fourth_power_square S a hs.eq hN h1.1 2 3 (Or.inr ⟨rfl, rfl⟩) d]
  have hP0 : S.w d (a 0 ^ 4 - a 1 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := by
      intro h; apply hs.off.1; linear_combination (a 0 ^ 4 + a 1 ^ 4) * h
    simpa using this
  have r_nonneg : S.w d (a 0 ^ 4 - a 2 ^ 4) ≠ 0 := by
    have : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
      intro h; apply hs.off.2.1; linear_combination (a 0 ^ 4 + a 2 ^ 4) * h
    simpa using this
  have hed : S.w d e ≠ 0 := by simpa using he0
  have eval_mul_c_eq_one : S.base_valuation (a 1 ^ 4 - a 0 ^ 4) = norm_sup S.base_valuation a ^ 4 := by rw [Valuation.map_sub_swap, h1.1]
  have h_forall_x : ∀ u v : F, S.base_valuation u = norm_sup S.base_valuation a ^ 4 → S.base_valuation v = norm_sup S.base_valuation a ^ 4 →
      S.base_valuation (u * e * v) = pair_sup D S.base_valuation a := fun u v hu boolean_component_weight => by
    rw [map_mul, map_mul, hu, boolean_component_weight, ← he.1, mul_comm (norm_sup S.base_valuation a ^ 4), mul_assoc, ← pow_add]
  have hE := valuation_bound_of_transformed_element S a z X d s hr hc morphism_evaluation_at_points
  have hgoal : S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) =
      S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 *
        (S.w d (a 0 ^ 4 - a 1 ^ 4) * S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4)) := by
    simp only [map_mul, map_pow, h_radius_bound_4, sq]; ac_rfl
  rw [hgoal]
  cases s with
  | false =>
    have hch : permuted_b a (algebraMap K F z) (1, false) = ![a 0, a 2, a 1, a 3] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have weighted_finsupp_sum_def : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations 1 a) 0 * (a 1 ^ 4 - a 3 ^ 4) -
        (a 1 ^ 4 - a 0 ^ 4) * (a 3 * pairwise_wronskian D a 0 2)) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7 := (hb_applied 1).2
    rw [symbol_expansion_first_variant] at weighted_finsupp_sum_def
    have hn := valuation_bound_n_minus_P_e_R S.base_valuation (norm_sup S.base_valuation a) (pair_sup D S.base_valuation a) _ (a 1 ^ 4 - a 3 ^ 4)
      (a 1 ^ 4 - a 0 ^ 4) e (pairwise_wronskian D a 0 2) (a 0 ^ 8 + a 2 ^ 8)
      (a 2 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 3 ^ 4) (a 0) (a 2) (a 3) hN e0_e2_identity delta_fourth_power
      eval_mul_c_eq_one he.1 hep (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 2) (cubic_diophantine_bound_for_helper_fn 3) (hs.ne 0) (hs.ne 2) weighted_finsupp_sum_def
      (he.2 0 2 (by decide) (cubic_diophantine_bound_for_helper_fn 0) (cubic_diophantine_bound_for_helper_fn 2)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (product_fourth_powers_bound S a 2 2)
        (product_fourth_powers_bound S a 3 3)) (product_fourth_powers_bound S a 1 3))
    have h_log_house_bound_4 : lam D ![a 0, a 2, a 1, a 3] = -(pairwise_wronskian D a 2 3 / (a 2 * a 3)) := by
      unfold lam pairwise_wronskian; simp; ring
    have homogeneous_ideal_mem : S.w d ((a 0 / a 2) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / norm_sup (S.w d) a ^ 4 := by
      have e1 : (a 0 / a 2) ^ 4 - 1 = (a 0 ^ 4 - a 2 ^ 4) / a 2 ^ 4 := by
        field_simp [hs.ne 2]
      rw [e1, map_div₀, map_pow, htd 2]
    have h_local_bound := valuation_product_formula_for_b_tuple polynomial_evaluation_main_result D S a z hz ![a 0, a 2, a 1, a 3] (hs.ne 0) (hs.ne 2)
      (hs.ne 3) ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) (h_forall_x _ _ eval_mul_c_eq_one delta_fourth_power) hep hn
      (dl 0 2) (dl 2 3) (by rw [h_log_house_bound_4, Valuation.map_neg]; exact pdiv 2 3 2 3) d
      (show S.w d (a 2) = S.w d (a 3) by rw [htd 2, htd 3])
      (show S.w d ((a 0 / a 2) ^ 4 - 1) < 1 by
        rw [homogeneous_ideal_mem, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_det_nonzero))]; exact hon.2.1)
      (show (a 0 / a 2) ^ 8 - 1 ≠ 0 by
        have e1 : (a 0 / a 2) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 2 ^ 8 := by field_simp [hs.ne 2]
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 2)))
      (show S.w d ((a 0 / a 2) ^ 4 - 1) * S.w d (lam D ![a 0, a 2, a 1, a 3]) <
          S.w d ((a 1 ^ 4 - a 0 ^ 4) * e * (a 1 ^ 4 - a 3 ^ 4)) by
        rw [homogeneous_ideal_mem, h_log_house_bound_4, Valuation.map_neg, is_homogeneous, map_mul, map_mul,
          Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_tower_le]
        exact frac_ineq_p_lt_N4 _ _ _ _ r_nonneg hed hP0 h_det_nonzero hon.1)
    rw [h_local_bound, h_log_house_bound_4, Valuation.map_neg, is_homogeneous, map_mul, map_mul,
      Valuation.map_sub_swap _ (a 1 ^ 4) (a 0 ^ 4), h_tower_le] at hE
    exact hE
  | true =>
    have hch : permuted_b a (algebraMap K F z) (1, true) = ![a 1, a 3, a 0, a 2] := by
      ext i; fin_cases i <;> rfl
    rw [hch] at hE
    have schwarz_lemma_monotonicity : S.base_valuation (scaled_cross_difference D S.δ0 (four_permutations 0 a) 0 * (a 0 ^ 4 - a 2 ^ 4) -
        (a 0 ^ 4 - a 1 ^ 4) * (a 2 * pairwise_wronskian D a 1 3)) < pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 7 := (hb_applied 0).2
    rw [symbol_expansion_second_variant] at schwarz_lemma_monotonicity
    have hn := valuation_bound_n_minus_P_e_R S.base_valuation (norm_sup S.base_valuation a) (pair_sup D S.base_valuation a) _ (a 0 ^ 4 - a 2 ^ 4)
      (a 0 ^ 4 - a 1 ^ 4) e (pairwise_wronskian D a 1 3) (a 1 ^ 8 + a 3 ^ 8)
      (a 1 ^ 4 * a 1 ^ 4 - a 0 ^ 4 * a 0 ^ 4 + a 0 ^ 4 * a 2 ^ 4) (a 1) (a 3) (a 2) hN e0_e2_identity h1.2.1
      h1.1 he.1 hep (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3) (cubic_diophantine_bound_for_helper_fn 2) (hs.ne 1) (hs.ne 3) schwarz_lemma_monotonicity
      (he.2 1 3 (by decide) (cubic_diophantine_bound_for_helper_fn 1) (cubic_diophantine_bound_for_helper_fn 3)).2 (by linear_combination hs.eq)
      (Valuation.map_add_le _ (Valuation.map_sub_le _ (product_fourth_powers_bound S a 1 1)
        (product_fourth_powers_bound S a 0 0)) (product_fourth_powers_bound S a 0 2))
    have h_log_house_bound_4 : lam D ![a 1, a 3, a 0, a 2] = pairwise_wronskian D a 2 3 / (a 2 * a 3) := by
      unfold lam pairwise_wronskian; simp; ring
    have homogeneous_ideal_mem : S.w d ((a 1 / a 3) ^ 4 - 1) = S.w d (a 0 ^ 4 - a 2 ^ 4) / norm_sup (S.w d) a ^ 4 := by
      have e1 : (a 1 / a 3) ^ 4 - 1 = (a 1 ^ 4 - a 3 ^ 4) / a 3 ^ 4 := by
        field_simp [hs.ne 3]
      rw [e1, map_div₀, map_pow, htd 3, h_tower_le]
    have h_local_bound := valuation_product_formula_for_b_tuple polynomial_evaluation_main_result D S a z hz ![a 1, a 3, a 0, a 2] (hs.ne 1) (hs.ne 3)
      (hs.ne 2) ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) (h_forall_x _ _ h1.1 h1.2.1) hep hn
      (dl 1 3) (dl 3 2) (by rw [h_log_house_bound_4]; exact pdiv 2 3 2 3) d
      (show S.w d (a 3) = S.w d (a 2) by rw [htd 3, htd 2])
      (show S.w d ((a 1 / a 3) ^ 4 - 1) < 1 by
        rw [homogeneous_ideal_mem, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ h_det_nonzero))]; exact hon.2.1)
      (show (a 1 / a 3) ^ 8 - 1 ≠ 0 by
        have e1 : (a 1 / a 3) ^ 8 - 1 = (a 0 ^ 8 - a 2 ^ 8) / a 3 ^ 8 := by
          rw [div_pow, div_sub_one (pow_ne_zero _ (hs.ne 3))]
          congr 1; linear_combination (-1 : F) * hs.eq
        rw [e1]; exact div_ne_zero (sub_ne_zero.mpr hs.off.2.1) (pow_ne_zero _ (hs.ne 3)))
      (show S.w d ((a 1 / a 3) ^ 4 - 1) * S.w d (lam D ![a 1, a 3, a 0, a 2]) <
          S.w d ((a 0 ^ 4 - a 1 ^ 4) * e * (a 0 ^ 4 - a 2 ^ 4)) by
        rw [homogeneous_ideal_mem, h_log_house_bound_4, is_homogeneous, map_mul, map_mul]
        exact frac_ineq_p_lt_N4 _ _ _ _ r_nonneg hed hP0 h_det_nonzero hon.1)
    rw [h_local_bound, h_log_house_bound_4, is_homogeneous, map_mul, map_mul] at hE
    exact hE


theorem valuation_bound_two_e2_products (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (1, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (1, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    intro h0
    have h := Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0)
    change S.base_valuation (a 0) ≤ norm_sup S.base_valuation a at h
    rw [h0] at h
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  exact valuation_bound_of_product_expression S a z X hz hs.eq hN h_lift_preserves_pair h1 e he d s morphism_evaluation_at_points hon
    (fun hPR => valuation_bound_e2_diff_products polynomial_evaluation_main_result D S a z X hz hs h1 e he
      (valuation_bounds_from_conclusion polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x
        (equal_valuation_lifted_to_extended S a d (equal_valuation_of_four_elements (S.w d) a hs.eq hon)))
      d s hr hc morphism_evaluation_at_points hon hPR)

theorem all_vals_equal_under_eighth_power_eq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hon : w (a 0 ^ 4 - a 1 ^ 4) < norm_sup w a ^ 4 ∧ w (a 0 ^ 4 - a 2 ^ 4) < norm_sup w a ^ 4 ∧
      w (a 1 ^ 4 - a 2 ^ 4) < norm_sup w a ^ 4) :
    ∀ i, w (a i) = norm_sup w a := by
  have hle : ∀ i, w (a i) ≤ norm_sup w a := fun i =>
    Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hlt : ∀ i (n : ℕ), n ≠ 0 → w (a i) ≠ norm_sup w a → w (a i ^ n) < norm_sup w a ^ n :=
    fun i n hn h => by
      rw [map_pow]
      refine not_le.mp fun hc => h (le_antisymm (hle i) ?_)
      exact (pow_le_pow_iff_left₀ zero_le zero_le hn).mp hc
  have hd : ∀ i j, w (a i) = norm_sup w a → w (a j) ≠ norm_sup w a →
      w (a i ^ 4 - a j ^ 4) = norm_sup w a ^ 4 := fun i j hi hj => by
    have hji : w (a j ^ 4) < w (a i ^ 4) := by
      rw [map_pow w (a i), hi]; exact hlt j 4 (by norm_num) hj
    rw [Valuation.map_sub_eq_of_lt_left _ hji, map_pow, hi]
  have hd' : ∀ i j, w (a i) = norm_sup w a → w (a j) ≠ norm_sup w a →
      w (a j ^ 4 - a i ^ 4) = norm_sup w a ^ 4 := fun i j hi hj => by
    rw [Valuation.map_sub_swap]; exact hd i j hi hj
  obtain ⟨height_zero_one_bound, h_height_bound_7, h12⟩ := hon
  have c0 : w (a 0) = norm_sup w a → w (a 1) = norm_sup w a ∧ w (a 2) = norm_sup w a := fun h0 =>
    ⟨by_contra fun hc => by rw [hd 0 1 h0 hc] at height_zero_one_bound; exact lt_irrefl _ height_zero_one_bound,
      by_contra fun hc => by rw [hd 0 2 h0 hc] at h_height_bound_7; exact lt_irrefl _ h_height_bound_7⟩
  have c1 : w (a 1) = norm_sup w a → w (a 0) = norm_sup w a := fun h1 =>
    by_contra fun hc => by rw [hd' 1 0 h1 hc] at height_zero_one_bound; exact lt_irrefl _ height_zero_one_bound
  have c2 : w (a 2) = norm_sup w a → w (a 0) = norm_sup w a := fun h2 =>
    by_contra fun hc => by rw [hd' 2 0 h2 hc] at h_height_bound_7; exact lt_irrefl _ h_height_bound_7
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => w (a k))
  have hk' : w (a k) = norm_sup w a := hk.symm
  have hN : norm_sup w a ≠ 0 := by
    intro h0
    have h4 := height_zero_one_bound
    rw [h0, zero_pow (by norm_num)] at h4
    exact not_lt_zero h4
  by_cases h0 : w (a 0) = norm_sup w a
  · obtain ⟨h1, h2⟩ := c0 h0
    have h3 : w (a 3) = norm_sup w a := by
      by_contra hc
      have e : a 3 ^ 8 = a 2 ^ 8 - (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4) := by
        linear_combination heq
      have hS : w (a 0 ^ 4 + a 1 ^ 4) ≤ norm_sup w a ^ 4 :=
        Valuation.map_add_le _ (by rw [map_pow, h0]) (by rw [map_pow, h1])
      have hpos : 0 < norm_sup w a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
      have h_j_bound_2 : w ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 + a 1 ^ 4)) < w (a 2 ^ 8) := by
        rw [map_mul, map_pow, h2, show norm_sup w a ^ 8 = norm_sup w a ^ 4 * norm_sup w a ^ 4 by rw [← pow_add]]
        calc w (a 0 ^ 4 - a 1 ^ 4) * w (a 0 ^ 4 + a 1 ^ 4)
            ≤ w (a 0 ^ 4 - a 1 ^ 4) * norm_sup w a ^ 4 := mul_le_mul' le_rfl hS
          _ < norm_sup w a ^ 4 * norm_sup w a ^ 4 := mul_lt_mul_of_pos_right height_zero_one_bound hpos
      have z_sub_x_ne_zero := hlt 3 8 (by norm_num) hc
      rw [e, Valuation.map_sub_eq_of_lt_left _ h_j_bound_2, map_pow, h2] at z_sub_x_ne_zero
      exact lt_irrefl _ z_sub_x_ne_zero
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  · exfalso
    have n1 : w (a 1) ≠ norm_sup w a := fun h => h0 (c1 h)
    have norm_of_two_eq_half : w (a 2) ≠ norm_sup w a := fun h => h0 (c2 h)
    have h3 : w (a 3) = norm_sup w a := by
      fin_cases k
      · exact absurd hk' h0
      · exact absurd hk' n1
      · exact absurd hk' norm_of_two_eq_half
      · exact hk'
    have weight_lt_pow8 : w (a 0 ^ 8) < w (a 3 ^ 8) := by
      rw [map_pow w (a 3), h3]; exact hlt 0 8 (by norm_num) h0
    have hl : w (a 0 ^ 8 + a 3 ^ 8) = norm_sup w a ^ 8 := by
      rw [Valuation.map_add_eq_of_lt_right _ weight_lt_pow8, map_pow, h3]
    have hr : w (a 1 ^ 8 + a 2 ^ 8) < norm_sup w a ^ 8 :=
      Valuation.map_add_lt _ (hlt 1 8 (by norm_num) n1) (hlt 2 8 (by norm_num) norm_of_two_eq_half)
    rw [← heq, hl] at hr
    exact lt_irrefl _ hr

theorem value_group_product_bounds (u p r q N E X : Γ) (hq : min p r ≤ q) (hN : u * q ^ 2 ≤ N)
    (hP : u * p ^ 2 ≤ E) (hR : u * r ^ 2 ≤ E) (h : N * E ≤ X) :
    u ^ 2 * p ^ 2 * r * q ≤ X ∧ u ^ 2 * p * r ^ 2 * q ≤ X := by
  rcases le_total p r with hpr | hpr
  · rw [min_eq_left hpr] at hq
    have hX : u * q ^ 2 * (u * r ^ 2) ≤ X := le_trans (mul_le_mul' hN hR) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (q * r * r * q) := by gcongr
        _ = u * q ^ 2 * (u * r ^ 2) := by simp only [pow_two]; ac_rfl
  · rw [min_eq_right hpr] at hq
    have hX : u * q ^ 2 * (u * p ^ 2) ≤ X := le_trans (mul_le_mul' hN hP) h
    constructor
    · refine le_trans ?_ hX
      calc u ^ 2 * p ^ 2 * r * q = u * u * (p * p * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl
    · refine le_trans ?_ hX
      calc u ^ 2 * p * r ^ 2 * q = u * u * (p * r * r * q) := by simp only [pow_two]; ac_rfl
        _ ≤ u * u * (p * p * q * q) := by gcongr
        _ = u * q ^ 2 * (u * p ^ 2) := by simp only [pow_two]; ac_rfl

theorem symbol_level2_formula {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (s : Bool) :
    cross_pair_norm D w (permuted_b a (algebraMap K F z) (2, s)) =
      max (w (pairwise_wronskian D a 0 3)) (w (pairwise_wronskian D a 1 2)) / norm_sup w a ^ 2 := by
  have hu : w (algebraMap K F z) = 1 :=
    valuation_of_root_of_minus_one_eighth_power_sum_valuation_conclusion w (by rw [← map_pow, hz, map_neg, map_one])
  have h21 : w (pairwise_wronskian D a 2 1) = w (pairwise_wronskian D a 1 2) := by
    rw [show pairwise_wronskian D a 2 1 = -pairwise_wronskian D a 1 2 by simp only [pairwise_wronskian]; ring, Valuation.map_neg]
  unfold cross_pair_norm
  rw [(valuation_invariant_under_transform D w a z hz (2, s)).1]
  cases s
  · have e1 : pairwise_wronskian D (permuted_b a (algebraMap K F z) (2, false)) 0 1 =
        algebraMap K F z * pairwise_wronskian D a 0 3 := by
      simp [permuted_b, conditional_swap, flat_case_split, pairwise_wronskian, Derivation.leibniz]; ring
    have e2 : pairwise_wronskian D (permuted_b a (algebraMap K F z) (2, false)) 2 3 =
        algebraMap K F z * pairwise_wronskian D a 2 1 := by
      simp [permuted_b, conditional_swap, flat_case_split, pairwise_wronskian, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21]
  · have e1 : pairwise_wronskian D (permuted_b a (algebraMap K F z) (2, true)) 0 1 =
        algebraMap K F z * pairwise_wronskian D a 2 1 := by
      simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian, Derivation.leibniz]; ring
    have e2 : pairwise_wronskian D (permuted_b a (algebraMap K F z) (2, true)) 2 3 =
        algebraMap K F z * pairwise_wronskian D a 0 3 := by
      simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, pairwise_wronskian, Derivation.leibniz]; ring
    rw [e1, e2, map_mul, map_mul, hu, one_mul, one_mul, h21, max_comm]

theorem valuation_bound_two_products_min_le (h_module_ext : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)
    (hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    intro h0
    have h' : S.base_valuation (a 0) ≤ 0 := by
      rw [← h0]; exact Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ 0)
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  have htop := all_vals_equal_under_eighth_power_eq (S.w d) a hs.eq hon
  obtain ⟨⟨i, j, hij, hi, hj⟩, ⟨k, l, exists_compatible_beta, hk, hl⟩, ⟨m, n, hmn, hm, hn⟩⟩ :=
    max_valuation_pair_existence S.base_valuation a h_lift_preserves_pair
  have h_ne_indices : i ≠ j := by rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have h_ne_2 : k ≠ l := by rcases exists_compatible_beta with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have m_ne_n : m ≠ n := by rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hL : ∀ x y, x ≠ y → S.base_valuation (a x) = norm_sup S.base_valuation a → S.base_valuation (a y) = norm_sup S.base_valuation a →
      S.w d (pairwise_wronskian D a x y) / norm_sup (S.w d) a ^ 2 = S.w d e * S.w d (a x ^ 8 + a y ^ 8) := by
    intro x y hxy hx hy
    rw [← map_mul, eighth_power_sum_directional_equality S a e he x y hxy hx hy d, map_div₀, map_mul, htop x,
      htop y, sq]
  have imaginary_part_le_norm_sq : S.w d e * S.w d (a 1 ^ 4 - a 2 ^ 4) ^ 2 ≤
      cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) := by
    rw [symbol_level2_formula D (S.w d) a z hz s,
      ← valuation_eighth_power_sum_pair_12 S a hs.eq hN h1.2.2 m n hmn d, ← hL m n m_ne_n hm hn,
      div_eq_mul_inv, div_eq_mul_inv]
    refine mul_le_mul' ?_ le_rfl
    rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact le_max_right _ _
    · exact le_max_left _ _
  have h_poly_range_eq_4 : ∀ x y, x ≠ y → S.base_valuation (a x) = norm_sup S.base_valuation a → S.base_valuation (a y) = norm_sup S.base_valuation a →
      S.w d e * S.w d (a x ^ 8 + a y ^ 8) ≤ pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) := by
    intro x y hxy hx hy
    rw [(valuation_invariant_under_transform D (S.w d) a z hz (2, s)).2, ← hL x y hxy hx hy]
    unfold pair_sup
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (x, y))) le_rfl
  have hP : S.w d e * S.w d (a 0 ^ 4 - a 1 ^ 4) ^ 2 ≤
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) := by
    rw [← eighth_power_sum_equals_fourth_power_square S a hs.eq hN h1.1 i j hij d]; exact h_poly_range_eq_4 i j h_ne_indices hi hj
  have hR : S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 ≤
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) := by
    rw [← valuation_eighth_power_sum_pair_02 S a hs.eq hN h1.2.1 k l exists_compatible_beta d]; exact h_poly_range_eq_4 k l h_ne_2 hk hl
  have morphism_evaluation_at_points := (transformed_element_valuation_bounds h_module_ext D S a z X hz hs ht d (2, s) hr).1
  have kernel_nonzero_3 : cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) *
      pair_sup D (S.w d) (permuted_b a (algebraMap K F z) (2, s)) ≤ X := by
    refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ morphism_evaluation_at_points)
    unfold def_valuation_family_main_theorem_10
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  obtain ⟨g1, g2⟩ := value_group_product_bounds _ _ _ _ _ _ X hq imaginary_part_le_norm_sq hP hR kernel_nonzero_3
  simp only [map_mul, map_pow]
  exact ⟨g1, g2⟩

theorem valuation_bound_two_products_min_gt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (e : F) (X : Γ)
    (hq : ¬ min (w (a 0 ^ 4 - a 1 ^ 4)) (w (a 0 ^ 4 - a 2 ^ 4)) ≤ w (a 1 ^ 4 - a 2 ^ 4))
    (hG : w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      w (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : w (a 0 ^ 4 - a 2 ^ 4) = w (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  refine ⟨hG, le_of_eq_of_le ?_ hG⟩
  simp only [map_mul, map_pow, hpr]
  simp only [pow_two]
  ac_rfl

theorem valuation_bound_two_products_case2 (h_module_ext : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (ht : Top S a (algebraMap K F z) X)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)))
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)
    (hH : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4) →
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  by_cases hq : min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)
  · exact valuation_bound_two_products_min_le h_module_ext D S a z X hz hs ht h_lift_preserves_pair h1 e he d s hr hon hq
  · exact valuation_bound_two_products_min_gt (S.w d) a e X hq (hH hq)

theorem valuation_bound_level2 (h_module_ext : Choice) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (ht : Top S a (algebraMap K F z) X) (d : S.Dir) (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1) :
    S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (2, s))) ≤ X := by
  have morphism_evaluation_at_points := (transformed_element_valuation_bounds h_module_ext D S a z X hz hs ht d (2, s) hr).1
  have hR := hr
  unfold def_valuation_family_main_theorem_9 at hR
  rw [if_neg hc] at hR
  have hnb : term_ajacic (S.w d) (permuted_b a (algebraMap K F z) (2, s)) <
      term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) ^ 8 :=
    lt_of_lt_of_le hR.2.1 (one_le_pow_of_one_le' (not_lt.mp hc) 8)
  refine (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_trans ?_ morphism_evaluation_at_points)
  unfold def_valuation_family_main_theorem_10
  rw [if_pos hnb]
  exact le_max_right _ _

theorem holds_for_delta {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) : approximation_sequence 2 S.base_valuation (S.δ d) := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := S.alpha_idempotent_on_projection
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hδ : ∀ g, S.δ d g = S.δ0 g + φ * D g + (S.δ d g - S.δ0 g - φ * D g) := fun g => by ring
  have hr : ∀ g, S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation 2 * S.base_valuation g := hφ
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · rw [c2]
    have A1 := A.add g h
    rw [c2] at A1
    have e : S.δ d (g + h) - S.δ d g - S.δ d h = (S.δ0 (g + h) - S.δ0 g - S.δ0 h) +
        ((S.δ d (g + h) - S.δ0 (g + h) - φ * D (g + h)) -
          (S.δ d g - S.δ0 g - φ * D g) - (S.δ d h - S.δ0 h - φ * D h)) := by
      rw [map_add]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g + h)) (mul_le_mul' le_rfl (Valuation.map_add _ _ _))
    · exact le_trans (hr g) (mul_le_mul' le_rfl (le_max_left _ _))
    · exact le_trans (hr h) (mul_le_mul' le_rfl (le_max_right _ _))
  · rw [c2]
    have A1 := A.mul g h
    rw [c2] at A1
    have e : S.δ d (g * h) - g * S.δ d h - h * S.δ d g =
        (S.δ0 (g * h) - g * S.δ0 h - h * S.δ0 g) +
        ((S.δ d (g * h) - S.δ0 (g * h) - φ * D (g * h)) -
          g * (S.δ d h - S.δ0 h - φ * D h) - h * (S.δ d g - S.δ0 g - φ * D g)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]
    refine Valuation.map_add_le _ A1
      (Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ ?_) ?_)
    · exact le_trans (hr (g * h)) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc S.base_valuation g * S.base_valuation (S.δ d h - S.δ0 h - φ * D h) ≤ S.base_valuation g * (S.base_valuation 2 * S.base_valuation h) :=
            mul_le_mul' le_rfl (hr h)
        _ = S.base_valuation 2 * (S.base_valuation g * S.base_valuation h) := by rw [mul_left_comm]
    · rw [map_mul]
      calc S.base_valuation h * S.base_valuation (S.δ d g - S.δ0 g - φ * D g) ≤ S.base_valuation h * (S.base_valuation 2 * S.base_valuation g) :=
            mul_le_mul' le_rfl (hr g)
        _ = S.base_valuation 2 * (S.base_valuation g * S.base_valuation h) := by rw [mul_left_comm, mul_comm (S.base_valuation h)]
  · rw [c2]
    have A1 := A.prime
    rw [c2] at A1
    have hD : D (2 : F) = 0 := by
      rw [show (2 : F) = algebraMap K F 2 from (map_ofNat (algebraMap K F) 2).symm]
      exact D.map_algebraMap 2
    have e : S.δ d 2 - 2 = (S.δ0 2 - 2) + (S.δ d 2 - S.δ0 2 - φ * D 2) := by
      rw [hD]; ring
    rw [e]
    exact Valuation.map_add_le _ A1 (hr 2)


theorem symbol_invariant_under_addition {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (φ g h : F) :
    symbol D (fun x => δ x + φ * D x) g h = symbol D δ g h := by
  unfold symbol
  congr 1
  ring

theorem valuation_t_minus_1_small {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (h2 : w 2 < 1) (ht : w t ≤ 1) (hs : w (t ^ 2 - 1) < 1) : w (t - 1) < 1 := by
  have h1 : w (t - 1) ≤ 1 := Valuation.map_sub_le _ ht (le_of_eq (map_one w))
  have e : (t - 1) ^ 2 = (t ^ 2 - 1) - 2 * (t - 1) := by ring
  have hb : w ((t - 1) ^ 2) < 1 := by
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hs ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  rw [map_pow] at hb
  exact absurd hb (not_lt.mpr (one_le_pow_of_one_le' (not_lt.mp hc) 2))

theorem valuation_zeta_x_minus_1_small {F : Type} [Field F] (w : Valuation F Γ) (ζ x : F)
    (h2 : w 2 < 1) (hζ : ζ ^ 8 = -1) (hx : w (x ^ 4 - 1) < 1) : w (ζ * x - 1) < 1 := by
  have h4 : w (x ^ 4) = 1 := by
    have e : x ^ 4 = 1 + (x ^ 4 - 1) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hx), map_one]
  have hx1 : w x = 1 := by
    rw [map_pow] at h4
    rcases lt_trichotomy (w x) 1 with h | h | h
    · exact absurd h4 (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd h4 (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have coordinate_satisfies_H : w ζ = 1 := by
    have z_sub_x_ne_zero : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hx2 : w (x ^ 2 - 1) < 1 :=
    valuation_t_minus_1_small w (x ^ 2) h2 (by rw [map_pow, hx1, one_pow])
      (by rw [← pow_mul]; exact hx)
  have hxx : w (x - 1) < 1 := valuation_t_minus_1_small w x h2 (le_of_eq hx1) hx2
  have z_upper_bound : w (ζ ^ 8 - 1) < 1 := by
    rw [hζ, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]; exact h2
  have h_z_support : w (ζ ^ 4 - 1) < 1 :=
    valuation_t_minus_1_small w (ζ ^ 4) h2 (by rw [map_pow, coordinate_satisfies_H, one_pow])
      (by rw [← pow_mul]; exact z_upper_bound)
  have hz2 : w (ζ ^ 2 - 1) < 1 :=
    valuation_t_minus_1_small w (ζ ^ 2) h2 (by rw [map_pow, coordinate_satisfies_H, one_pow])
      (by rw [← pow_mul]; exact h_z_support)
  have z_decomposition : w (ζ - 1) < 1 := valuation_t_minus_1_small w ζ h2 (le_of_eq coordinate_satisfies_H) hz2
  have e : ζ * x - 1 = ζ * (x - 1) + (ζ - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ z_decomposition)
  rw [map_mul, coordinate_satisfies_H, one_mul]
  exact hxx

theorem derivation_symbol_identity_B_g_h {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B h L g : F) (h2 : (2 : F) ≠ 0) (hh : h ≠ 0) (hg0 : g ≠ 0)
    (h_valuation_bound_7 : D g = 8 * B ^ 7 * D B) (hL : D h = L * h) :
    g * L * symbol D δ g h / 2 = L * (L * (B ^ 4 - 1) +
      L * (δ g / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) + 4 * B ^ 8 * symbol D δ B h) := by
  unfold symbol
  rw [h_valuation_bound_7, hL]
  field_simp
  ring

theorem symbol_expansion_eighth_power_sum {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (aeval_ne_zero_2 : D ζ = 0) (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0) (htwo : (2 : F) ≠ 0) :
    def_valuation_family_main_theorem_3 D δ (permuted_b a ζ (2, false)) = (a 1 / a 3) ^ 4 * ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) *
      ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (δ ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * δ (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        4 * (ζ * a 2 / a 1) ^ 8 * symbol D δ (ζ * a 2 / a 1) (a 3 / a 1))) := by
  have zeta_nonneg : ζ ≠ 0 := by
    intro h0; rw [h0] at hζ; norm_num at hζ
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have hc : permuted_b a ζ (2, false) = ![a 0, ζ * a 3, a 2, ζ * a 1] := by
    funext i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]
  have hg : (a 0 ^ 8 - (ζ * a 3) ^ 8) / (ζ * a 1) ^ 8 = (ζ * a 2 / a 1) ^ 8 - 1 := by
    field_simp
    rw [hζ]
    linear_combination heq
  have hh : ζ * a 3 / (ζ * a 1) = a 3 / a 1 := by field_simp
  have hg0 : (ζ * a 2 / a 1) ^ 8 - 1 ≠ 0 := by
    rw [← hg]
    refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero zeta_nonneg h1))
    rw [mul_pow, hζ]
    intro hc0; apply hbe; linear_combination hc0
  have hB : ζ * a 2 / a 1 ≠ 0 := div_ne_zero (mul_ne_zero zeta_nonneg h2) h1
  have h_valuation_bound_7 : D ((ζ * a 2 / a 1) ^ 8 - 1) =
      8 * (ζ * a 2 / a 1) ^ 7 * D (ζ * a 2 / a 1) := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
    simp only [nsmul_eq_mul, smul_eq_mul, sub_zero]
    push_cast
    ring
  have hL : D (a 3 / a 1) = (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [pairwise_wronskian, smul_eq_mul]
    field_simp
  have hs := derivation_symbol_identity_B_g_h D δ (ζ * a 2 / a 1) (a 3 / a 1)
    (pairwise_wronskian D a 1 3 / (a 1 * a 3)) _ htwo (div_ne_zero h3 h1) hg0 h_valuation_bound_7 hL
  rw [← hs, hc]
  simp only [def_valuation_family_main_theorem_3, diff_eighth_powers, lam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_three, Matrix.tail_cons]
  rw [hg, hh]
  have intertwining_structured_decomposition_partition_3 : pairwise_wronskian D ![a 0, ζ * a 3, a 2, ζ * a 1] 3 1 = ζ ^ 2 * pairwise_wronskian D a 1 3 := by
    simp [pairwise_wronskian, Derivation.leibniz, aeval_ne_zero_2]
    ring
  rw [intertwining_structured_decomposition_partition_3]
  generalize symbol D δ ((ζ * a 2 / a 1) ^ 8 - 1) (a 3 / a 1) = S
  field_simp
  rw [hζ]
  linear_combination (pairwise_wronskian D a 1 3 * S) * heq

theorem valuation_bound_four_delta_zeta (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : approximation_sequence 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ - ζ ^ 5) ≤ w 2 := by
  have htwo : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  have coordinate_satisfies_H : w ζ = 1 := by
    have z_sub_x_ne_zero : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
    rcases lt_trichotomy (w ζ) 1 with h | h | h
    · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
    · exact h
    · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  have hN : norm_sup w ![1, 0, 0, ζ] = 1 := by
    unfold norm_sup
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i <;> simp [coordinate_satisfies_H]
    · have := Finset.le_sup (f := fun i => w (![1, 0, 0, ζ] i)) (Finset.mem_univ 0)
      simpa using this
  obtain ⟨hA, -⟩ := polynomial_evaluation_main_result K F w δ h2 hap
  have hT := hA ![1, 0, 0, ζ] (by simp [hζ])
  simp only [hN, one_pow, mul_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at hT
  have moller_column_decomposition : w (δ 1) ≤ w 2 := by
    have m := hap.mul 1 1
    simp only [mul_one, one_mul, map_one] at m
    rw [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at m
    push_cast at m
    exact m
  have h_lift_decomposition : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  set T := 4 * (1 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
    (1 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 with ht_def
  have e : 4 * δ ζ - ζ ^ 5 = -ζ * T + 4 * ζ * δ 1 := by
    rw [ht_def]
    field_simp
    linear_combination (8 * δ ζ + ζ) * hζ
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, Valuation.map_neg, coordinate_satisfies_H, one_mul]
    exact hT
  · rw [map_mul, map_mul, coordinate_satisfies_H, mul_one]
    calc w 4 * w (δ 1) ≤ 1 * w 2 := mul_le_mul' h_lift_decomposition moller_column_decomposition
      _ = w 2 := one_mul _

theorem valuation_difference_bound_from_squares {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (h2 : w 2 < 1) (h : w (u ^ 2 - v ^ 2) < w v ^ 2) : w (u - v) < w v := by
  by_contra hc
  have hc' : w v ≤ w (u - v) := not_lt.mp hc
  have cons_le_sum_pairs : w v ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at h
    exact not_lt_zero h
  have hpos : 0 < w (u - v) := lt_of_lt_of_le (zero_lt_iff.mpr cons_le_sum_pairs) hc'
  have e : (u - v) ^ 2 = (u ^ 2 - v ^ 2) - 2 * v * (u - v) := by ring
  have h1 : w (u ^ 2 - v ^ 2) < w (u - v) ^ 2 := lt_of_lt_of_le h (pow_le_pow_left' hc' 2)
  have h3 : w (2 * v * (u - v)) < w (u - v) ^ 2 := by
    rw [map_mul, map_mul, pow_two]
    have h4 : w 2 * w (u - v) < w (u - v) := mul_lt_of_lt_one_left hpos h2
    calc w 2 * w v * w (u - v) ≤ w 2 * w (u - v) * w (u - v) :=
          mul_le_mul' (mul_le_mul' le_rfl hc') le_rfl
      _ < w (u - v) * w (u - v) := mul_lt_mul_of_pos_right h4 hpos
  have h5 := Valuation.map_sub w (u ^ 2 - v ^ 2) (2 * v * (u - v))
  rw [← e, map_pow] at h5
  exact lt_irrefl _ (lt_of_le_of_lt h5 (max_lt h1 h3))

theorem determinant_like_expansion {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a b : Fin 4 → F) :
    three_by_three_determinant_minor D a b 0 = b 1 * pairwise_wronskian D a 2 3 - b 2 * pairwise_wronskian D a 1 3 + b 3 * pairwise_wronskian D a 1 2 := by
  unfold three_by_three_determinant_minor pairwise_wronskian
  rw [Matrix.det_fin_three]
  simp [Fin.succAbove]
  ring

theorem symbol_plus_determinant_identity {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0)
    (h3 : a 3 ≠ 0) :
    symbol D δ (a 2 / a 1) (a 3 / a 1) + three_by_three_determinant_minor D a (δ ∘ a) 0 / (a 1 * a 2 * a 3) =
      ((δ (a 3) - a 3 / a 1 * δ (a 1) - a 1 * δ (a 3 / a 1)) * pairwise_wronskian D a 1 2 -
        (δ (a 2) - a 2 / a 1 * δ (a 1) - a 1 * δ (a 2 / a 1)) * pairwise_wronskian D a 1 3) /
        (a 1 * a 2 * a 3) := by
  rw [determinant_like_expansion]
  unfold symbol
  simp only [Function.comp, pairwise_wronskian]
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem valuation_strict_bound_symbol_determinant {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (N T : Γ)
    (hN : ∀ i, S.base_valuation (a i) = N) (valuation_bound_submodule_2 : N ≠ 0) (valuation_subring_integral_2 : T ≠ 0)
    (intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ T * N ^ 2) :
    S.base_valuation (4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) +
      scaled_cross_difference D S.δ0 a 0 / (a 1 * a 2 * a 3)) < T := by
  have c2 : ((2 : ℕ) : F) = 2 := by norm_num
  have ha : ∀ i, a i ≠ 0 := fun i h0 => valuation_bound_submodule_2 (by rw [← hN i, h0, map_zero])
  have h1 := ha 1
  have h2 := ha 2
  have h3 := ha 3
  obtain ⟨φ, hφ⟩ := S.compat d
  have A := holds_for_delta S d
  have key : 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) + scaled_cross_difference D S.δ0 a 0 / (a 1 * a 2 * a 3) =
      4 * (((S.δ d (a 3) - a 3 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 3 / a 1)) * pairwise_wronskian D a 1 2 -
        (S.δ d (a 2) - a 2 / a 1 * S.δ d (a 1) - a 1 * S.δ d (a 2 / a 1)) * pairwise_wronskian D a 1 3) -
        ((S.δ d (a 1) - S.δ0 (a 1) - φ * D (a 1)) * pairwise_wronskian D a 2 3 -
          (S.δ d (a 2) - S.δ0 (a 2) - φ * D (a 2)) * pairwise_wronskian D a 1 3 +
          (S.δ d (a 3) - S.δ0 (a 3) - φ * D (a 3)) * pairwise_wronskian D a 1 2)) / (a 1 * a 2 * a 3) := by
    have hs := symbol_plus_determinant_identity D (S.δ d) a h1 h2 h3
    rw [determinant_like_expansion] at hs
    have e1 := eq_sub_of_add_eq hs
    unfold scaled_cross_difference
    rw [determinant_like_expansion, e1]
    simp only [Function.comp, pairwise_wronskian]
    field_simp
    ring
  have exists_lift_with_decomposition : S.base_valuation 2 < 1 := by
    have := S.small
    rwa [c2] at this
  have hq : ∀ i, S.base_valuation (a i / a 1) = 1 := fun i => by rw [map_div₀, hN, hN, div_self valuation_bound_submodule_2]
  have hex : ∀ i, S.base_valuation (S.δ d (a i) - a i / a 1 * S.δ d (a 1) - a 1 * S.δ d (a i / a 1)) ≤
      S.base_valuation 2 * N := fun i => by
    have m := A.mul (a i / a 1) (a 1)
    rw [div_mul_cancel₀ _ h1, c2, hq i, hN 1, one_mul] at m
    exact m
  have hE : ∀ k, S.base_valuation (S.δ d (a k) - S.δ0 (a k) - φ * D (a k)) ≤ S.base_valuation 2 * N := fun k => by
    have m := hφ (a k)
    rwa [c2, hN k] at m
  have hp : ∀ (u : F) i j, S.base_valuation u ≤ S.base_valuation 2 * N →
      S.base_valuation (u * pairwise_wronskian D a i j) ≤ S.base_valuation 2 * N * (T * N ^ 2) := fun u i j hu => by
    rw [map_mul]
    exact mul_le_mul' hu (intertwining_structured_decomposition_partition_3 i j)
  have hB := Valuation.map_sub_le _
    (Valuation.map_sub_le _ (hp _ 1 2 (hex 3)) (hp _ 1 3 (hex 2)))
    (Valuation.map_add_le _ (Valuation.map_sub_le _ (hp _ 2 3 (hE 1)) (hp _ 1 3 (hE 2)))
      (hp _ 1 2 (hE 3)))
  have h4 : S.base_valuation 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' exists_lift_with_decomposition.le exists_lift_with_decomposition.le
  have h_scaled_bound_5 : N * N * N ≠ 0 := mul_ne_zero (mul_ne_zero valuation_bound_submodule_2 valuation_bound_submodule_2) valuation_bound_submodule_2
  rw [key, map_div₀, map_mul, map_mul, map_mul, hN 1, hN 2, hN 3]
  calc _ ≤ 1 * (S.base_valuation 2 * N * (T * N ^ 2)) / (N * N * N) := by
        rw [div_eq_mul_inv _ (N * N * N), div_eq_mul_inv _ (N * N * N)]
        exact mul_le_mul' (mul_le_mul' h4 hB) le_rfl
    _ = S.base_valuation 2 * T := by
        rw [one_mul, div_eq_mul_inv, show S.base_valuation 2 * N * (T * N ^ 2) = S.base_valuation 2 * T * (N * N * N) by
          simp only [pow_two]; ac_rfl, mul_inv_cancel_right₀ h_scaled_bound_5]
    _ < T := mul_lt_of_lt_one_left (zero_lt_iff.mpr valuation_subring_integral_2) exists_lift_with_decomposition

theorem valuation_squared_difference_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (e : F) (N T : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hN : ∀ i, S.base_valuation (a i) = N) (valuation_bound_submodule_2 : N ≠ 0) (hT : S.base_valuation e * N ^ 8 = T) (valuation_subring_integral_2 : T ≠ 0)
    (intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ T * N ^ 2)
    (h13 : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (h23 : S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) < T)
    (hm : S.base_valuation (scaled_cross_difference D S.δ0 a 0) ≤ T * N ^ 3)
    (norm_sq_eq_x : S.base_valuation (scaled_cross_difference D S.δ0 a 0 ^ 2 + a 1 * a 2 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 2 3) ≤
      S.base_valuation 2 * T ^ 2 * N ^ 6) :
    S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2 := by
  have h2 : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have hpos : 0 < T := zero_lt_iff.mpr valuation_subring_integral_2
  have h_intro_14 : 0 < N := zero_lt_iff.mpr valuation_bound_submodule_2
  have kernel_nonzero_3 : ∀ i, a i ≠ 0 := fun i h0 => valuation_bound_submodule_2 (by rw [← hN i, h0, map_zero])
  have hs := valuation_strict_bound_symbol_determinant S d a N T hN valuation_bound_submodule_2 valuation_subring_integral_2 intertwining_structured_decomposition_partition_3
  have hsub : ∀ x y : F, ∀ g : Γ, S.base_valuation x < g → S.base_valuation y < g → S.base_valuation (x - y) < g :=
    fun x y g hx hy => by
      rw [sub_eq_add_neg]; exact Valuation.map_add_lt _ hx (by rwa [Valuation.map_neg])
  have hml : ∀ x y : F, S.base_valuation x ≤ T → S.base_valuation y < T → S.base_valuation (x * y) < T ^ 2 := fun x y hx hy => by
    rw [map_mul, sq]
    calc S.base_valuation x * S.base_valuation y ≤ T * S.base_valuation y := mul_le_mul' hx le_rfl
      _ < T * T := mul_lt_mul_of_pos_left hy hpos
  have h_m_le_n : ∀ x y : F, S.base_valuation x < T → S.base_valuation y ≤ T → S.base_valuation (x * y) < T ^ 2 := fun x y hx hy => by
    rw [mul_comm]; exact hml y x hy hx
  have hp : ∀ i (k : ℕ), S.base_valuation (a i ^ k) = N ^ k := fun i k => by rw [map_pow, hN]
  have hU : ∀ i j, S.base_valuation (a i ^ 8 + a j ^ 8) ≤ N ^ 8 := fun i j =>
    Valuation.map_add_le _ (le_of_eq (hp i 8)) (le_of_eq (hp j 8))
  have heU : ∀ i j, S.base_valuation (e * (a i ^ 8 + a j ^ 8)) ≤ T := fun i j => by
    rw [map_mul, ← hT]; exact mul_le_mul' le_rfl (hU i j)
  have hL : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : pairwise_wronskian D a 1 3 / (a 1 * a 3) = e * (a 1 ^ 8 + a 3 ^ 8) +
        (pairwise_wronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 1 3) (le_of_lt h13)
  have h_delta_bound_5 : S.base_valuation (pairwise_wronskian D a 2 3 / (a 2 * a 3)) ≤ T := by
    have e1 : pairwise_wronskian D a 2 3 / (a 2 * a 3) = e * (a 2 ^ 8 + a 3 ^ 8) +
        (pairwise_wronskian D a 2 3 / (a 2 * a 3) - e * (a 2 ^ 8 + a 3 ^ 8)) := by ring
    rw [e1]; exact Valuation.map_add_le _ (heU 2 3) (le_of_lt h23)
  have h_scaled_bound_5 : S.base_valuation (a 1 * a 2 * a 3) = N ^ 3 := by
    rw [map_mul, map_mul, hN, hN, hN, pow_succ, pow_two]
  have omega1_relation : S.base_valuation (scaled_cross_difference D S.δ0 a 0 / (a 1 * a 2 * a 3)) ≤ T := by
    rw [map_div₀, h_scaled_bound_5]
    exact (div_le_iff₀ (pow_pos h_intro_14 3)).mpr hm
  have hn : S.base_valuation ((scaled_cross_difference D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
      pairwise_wronskian D a 1 3 / (a 1 * a 3) * (pairwise_wronskian D a 2 3 / (a 2 * a 3))) ≤ S.base_valuation 2 * T ^ 2 := by
    have e1 : (scaled_cross_difference D S.δ0 a 0 / (a 1 * a 2 * a 3)) ^ 2 +
        pairwise_wronskian D a 1 3 / (a 1 * a 3) * (pairwise_wronskian D a 2 3 / (a 2 * a 3)) =
        (scaled_cross_difference D S.δ0 a 0 ^ 2 + a 1 * a 2 * pairwise_wronskian D a 1 3 * pairwise_wronskian D a 2 3) / (a 1 * a 2 * a 3) ^ 2 := by
      have := kernel_nonzero_3 1; have := kernel_nonzero_3 2; have := kernel_nonzero_3 3
      field_simp
    rw [e1, map_div₀, map_pow, h_scaled_bound_5, ← pow_mul]
    exact (div_le_iff₀ (pow_pos h_intro_14 _)).mpr norm_sq_eq_x
  have h4 : ∀ i j, S.base_valuation (a i ^ 4 - a j ^ 4) ≤ N ^ 4 := fun i j =>
    Valuation.map_sub_le _ (le_of_eq (hp i 4)) (le_of_eq (hp j 4))
  have h_derived_series_le : ∀ i j, S.base_valuation (a i ^ 4 * a j ^ 4) ≤ N ^ 8 := fun i j => by
    rw [map_mul, hp, hp, ← pow_add]
  have hc1 : S.base_valuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (hp 1 8)) (le_of_eq (hp 0 8)))
      (h_derived_series_le 0 2)
  have norm_inv_two_complex_le_one : S.base_valuation (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ N ^ 8 :=
    Valuation.map_sub_le _ (h_derived_series_le 1 2) (le_of_eq (hp 2 8))
  have hsq : ∀ i j, S.base_valuation ((a i ^ 4 - a j ^ 4) ^ 2) ≤ N ^ 8 := fun i j => by
    rw [map_pow, show (8 : ℕ) = 4 * 2 from rfl, pow_mul]
    exact pow_le_pow_left' (h4 i j) 2
  have h21 : S.base_valuation 2 ≤ 1 := le_of_lt h2
  have hc : S.base_valuation ((a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8)) ≤ N ^ 16 := by
    have h_smul_four_a : N ^ 16 = N ^ 8 * N ^ 8 := by rw [← pow_add]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_
    · rw [map_mul, h_smul_four_a]; exact mul_le_mul' hc1 (hsq 1 2)
    · rw [map_mul, h_smul_four_a]; exact mul_le_mul' norm_inv_two_complex_le_one (hsq 0 2)
    · rw [map_mul, map_mul, h_smul_four_a]
      calc S.base_valuation 2 * S.base_valuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) *
            S.base_valuation (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) ≤ 1 * N ^ 8 * N ^ 8 :=
            mul_le_mul' (mul_le_mul' h21 hc1) norm_inv_two_complex_le_one
        _ = N ^ 8 * N ^ 8 := by rw [one_mul]
  set L := pairwise_wronskian D a 1 3 / (a 1 * a 3) with hessian_def
  set l23 := pairwise_wronskian D a 2 3 / (a 2 * a 3) with h_l23_def
  set M0 := scaled_cross_difference D S.δ0 a 0 / (a 1 * a 2 * a 3) with h_m0_def
  set cross_term_matrix := 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1) with hsy
  set c : F := (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) ^ 2 +
      (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 +
      2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) * (a 1 ^ 4 * a 2 ^ 4 - a 2 ^ 8) with h_c_def_4
  have key : (L + cross_term_matrix) ^ 2 - (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2 =
      e ^ 2 * (2 * c) + e * (a 1 ^ 8 + a 3 ^ 8) * ((L - e * (a 1 ^ 8 + a 3 ^ 8)) -
        (l23 - e * (a 2 ^ 8 + a 3 ^ 8))) +
      (L - e * (a 1 ^ 8 + a 3 ^ 8)) * (L - l23) + (M0 ^ 2 + L * l23) + (-(2 * L * M0)) +
      (cross_term_matrix + M0) * (2 * (L - M0) + (cross_term_matrix + M0)) := by
    rw [h_c_def_4]
    linear_combination (e ^ 2 * (a 1 ^ 8 - a 2 ^ 8)) * heq
  rw [key]
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul, map_mul, map_pow]
    calc S.base_valuation e ^ 2 * (S.base_valuation 2 * S.base_valuation c) ≤ S.base_valuation e ^ 2 * (S.base_valuation 2 * N ^ 16) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ = S.base_valuation 2 * (S.base_valuation e * N ^ 8) ^ 2 := by
          rw [mul_pow, ← pow_mul, show 8 * 2 = 16 from rfl, mul_left_comm]
      _ = S.base_valuation 2 * T ^ 2 := by rw [hT]
      _ < T ^ 2 := mul_lt_of_lt_one_left (pow_pos hpos 2) h2
  · exact hml _ _ (heU 1 3) (hsub _ _ _ h13 h23)
  · exact h_m_le_n _ _ h13 (Valuation.map_sub_le _ hL h_delta_bound_5)
  · exact lt_of_le_of_lt hn (mul_lt_of_lt_one_left (pow_pos hpos 2) h2)
  · rw [Valuation.map_neg, map_mul, map_mul, sq]
    calc S.base_valuation 2 * S.base_valuation L * S.base_valuation M0 ≤ S.base_valuation 2 * T * T := mul_le_mul' (mul_le_mul' le_rfl hL) omega1_relation
      _ = S.base_valuation 2 * (T * T) := mul_assoc _ _ _
      _ < T * T := mul_lt_of_lt_one_left (mul_pos hpos hpos) h2
  · refine h_m_le_n _ _ hs (Valuation.map_add_le _ ?_ (le_of_lt hs))
    rw [map_mul]
    calc S.base_valuation 2 * S.base_valuation (L - M0) ≤ 1 * T := mul_le_mul' h21 (Valuation.map_sub_le _ hL omega1_relation)
      _ = T := one_mul _

theorem symbol_difference_scaling {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ≠ 0) (aeval_ne_zero_2 : D ζ = 0)
    (h1 : a 1 ≠ 0) (h2 : a 2 ≠ 0) (h3 : a 3 ≠ 0) :
    symbol D δ (ζ * a 2 / a 1) (a 3 / a 1) - symbol D δ (a 2 / a 1) (a 3 / a 1) =
      (δ (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - δ (a 2 / a 1) / (a 2 / a 1)) *
        (pairwise_wronskian D a 1 3 / (a 1 * a 3)) := by
  unfold symbol
  have hB : D (ζ * a 2 / a 1) = ζ * D (a 2 / a 1) := by
    rw [mul_div_assoc, Derivation.leibniz, aeval_ne_zero_2, smul_eq_mul, smul_eq_mul]
    ring
  have hh : D (a 3 / a 1) = pairwise_wronskian D a 1 3 / (a 1 * a 3) * (a 3 / a 1) := by
    rw [Derivation.leibniz_div]
    simp only [pairwise_wronskian, smul_eq_mul]
    field_simp
  rw [hB, hh]
  field_simp
  ring

theorem valuation_equality_main (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir)
    (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1) (e : F) (N T state_type_bounded_approximation_arrays : Γ)
    (heq : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (hbe : a 0 ^ 8 + a 3 ^ 8 ≠ 0)
    (hN : ∀ i, S.base_valuation (a i) = N) (valuation_bound_submodule_2 : N ≠ 0) (hT : S.base_valuation e * N ^ 8 = T) (valuation_subring_integral_2 : T ≠ 0)
    (intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ T * N ^ 2)
    (h13 : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) < T)
    (hu2 : S.base_valuation ((pairwise_wronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) ^ 2 -
      (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ^ 2) < T ^ 2)
    (hR : S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = N ^ 4) (hQ : S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = N ^ 4)
    (hd : ∀ i, S.w d (a i) = state_type_bounded_approximation_arrays) (h_has_fderiv_2 : S.w d (a 0 ^ 4 - a 2 ^ 4) < state_type_bounded_approximation_arrays ^ 4)
    (hq_exists : S.w d (a 1 ^ 4 - a 2 ^ 4) < state_type_bounded_approximation_arrays ^ 4) :
    S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (2, false))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
  have z_pow_eight_eq_neg_one : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aeval_ne_zero_2 : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have htwo : (2 : F) ≠ 0 := by
    have e2 : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e2]
    exact (map_ne_zero (algebraMap K F)).mpr two_ne_zero
  rw [symbol_expansion_eighth_power_sum D (S.δ d) a _ z_pow_eight_eq_neg_one aeval_ne_zero_2 heq kernel_nonzero_3 hbe htwo]
  generalize algebraMap K F z = ζ at z_pow_eight_eq_neg_one aeval_ne_zero_2 ⊢
  have zeta_nonneg : ζ ≠ 0 := by
    intro h0
    rw [h0] at z_pow_eight_eq_neg_one
    norm_num at z_pow_eight_eq_neg_one
  have h0 := kernel_nonzero_3 0
  have h1 := kernel_nonzero_3 1
  have h2 := kernel_nonzero_3 2
  have h3 := kernel_nonzero_3 3
  have h_derivation_kernel : S.w d 2 < 1 := valuation_of_two_less_than_one S d
  have h_pow_le_pow_6 : S.base_valuation 2 < 1 := by
    have := S.small
    exact_mod_cast this
  have four_le_pow_d : S.w d 4 ≤ S.w d 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_of_le_one_left' (le_of_lt h_derivation_kernel)
  have h_valuation_eq_one : S.w d ζ = 1 := valuation_of_root_of_minus_one_eighth_power_sum_valuation_conclusion (S.w d) z_pow_eight_eq_neg_one
  have h_kronecker_delta_5 : S.base_valuation ζ = 1 := valuation_of_root_of_minus_one_eighth_power_sum_valuation_conclusion S.base_valuation z_pow_eight_eq_neg_one
  have h_prod_ne_zero : state_type_bounded_approximation_arrays ≠ 0 := by
    rw [← hd 1]
    exact (Valuation.ne_zero_iff _).mpr h1
  have h_z_support : S.base_valuation (ζ ^ 4 - 1) < 1 := by
    have z_upper_bound : S.base_valuation ((ζ ^ 4) ^ 2 - 1) < 1 := by
      rw [← pow_mul, z_pow_eight_eq_neg_one, show (-1 : F) - 1 = -2 by ring, Valuation.map_neg]
      exact h_pow_le_pow_6
    exact valuation_t_minus_1_small S.base_valuation (ζ ^ 4) h_pow_le_pow_6 (by rw [map_pow, h_kronecker_delta_5, one_pow]) z_upper_bound
  have h_t_pos_2 : (0 : Γ) < T := zero_lt_iff.mpr valuation_subring_integral_2
  have he0 : e ≠ 0 := by
    rintro rfl
    rw [map_zero, zero_mul] at hT
    exact valuation_subring_integral_2 hT.symm
  have r_nonneg : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hR
    exact pow_ne_zero 4 valuation_bound_submodule_2 hR.symm
  have h_log_height_nonneg_2 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := by
    intro h
    rw [h, map_zero] at hQ
    exact pow_ne_zero 4 valuation_bound_submodule_2 hQ.symm
  have cons_le_sum_pairs : S.base_valuation (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) = T := by
    rw [map_mul, map_mul, hR, hQ, ← hT, mul_assoc, ← pow_add]
  have h_v_pos_2 : (0 : Γ) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (mul_ne_zero (mul_ne_zero he0 r_nonneg) h_log_height_nonneg_2))
  have hu : S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) =
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine valuation_perturbation_invariance S ?_ d
    refine valuation_difference_bound_from_squares S.base_valuation _ _ h_pow_le_pow_6 ?_
    rw [cons_le_sum_pairs]
    exact hu2
  have u_pow_ineq : S.base_valuation (a 1 ^ 8 + a 3 ^ 8) ≤ N ^ 8 :=
    Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN])) (le_of_eq (by rw [map_pow, hN]))
  have l_pos : S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) ≤ T := by
    have e1 : pairwise_wronskian D a 1 3 / (a 1 * a 3) = (pairwise_wronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
        e * (a 1 ^ 8 + a 3 ^ 8) := by ring
    rw [e1]
    refine Valuation.map_add_le _ (le_of_lt h13) ?_
    rw [map_mul, ← hT]
    exact mul_le_mul' le_rfl u_pow_ineq
  have h_fderiv_dot : S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3)) = S.w d (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) := by
    refine valuation_perturbation_invariance S ?_ d
    have valuation_compat : S.base_valuation (e * (a 0 ^ 4 - a 2 ^ 4) ^ 2) = T := by
      rw [map_mul, map_pow, hR, ← pow_mul, ← hT]
    rw [valuation_compat]
    have e1 : pairwise_wronskian D a 1 3 / (a 1 * a 3) - e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 =
        (pairwise_wronskian D a 1 3 / (a 1 * a 3) - e * (a 1 ^ 8 + a 3 ^ 8)) +
          e * (2 * (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := by
      linear_combination e * heq
    rw [e1]
    refine Valuation.map_add_lt _ h13 ?_
    have hc : S.base_valuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ N ^ 8 :=
      Valuation.map_add_le _ (Valuation.map_sub_le _ (le_of_eq (by rw [map_pow, hN]))
        (le_of_eq (by rw [map_pow, hN])))
        (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
    rw [map_mul, map_mul]
    calc S.base_valuation e * (S.base_valuation 2 * S.base_valuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4))
        = S.base_valuation 2 * (S.base_valuation e * S.base_valuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4)) := mul_left_comm _ _ _
      _ ≤ S.base_valuation 2 * (S.base_valuation e * N ^ 8) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hc)
      _ < T := by rw [hT]; exact mul_lt_of_lt_one_left h_t_pos_2 h_pow_le_pow_6
  have h_pow_le_n : S.w d (2 * (pairwise_wronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine valuation_directional_strictly_monotone S ?_ d
    rw [cons_le_sum_pairs, map_mul]
    calc S.base_valuation 2 * S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) ≤ S.base_valuation 2 * T := mul_le_mul' le_rfl l_pos
      _ < T := mul_lt_of_lt_one_left h_t_pos_2 h_pow_le_pow_6
  have h_mem_l : S.w d ((ζ ^ 4 - 1) * (pairwise_wronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    refine valuation_directional_strictly_monotone S ?_ d
    rw [cons_le_sum_pairs, map_mul]
    calc S.base_valuation (ζ ^ 4 - 1) * S.base_valuation (pairwise_wronskian D a 1 3 / (a 1 * a 3)) ≤ S.base_valuation (ζ ^ 4 - 1) * T :=
          mul_le_mul' le_rfl l_pos
      _ < T := mul_lt_of_lt_one_left h_t_pos_2 h_z_support
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ g : F, S.w d g < state_type_bounded_approximation_arrays ^ 4 → S.w d (g / a 1 ^ 4) < 1 := fun g hg => by
    rw [map_div₀, map_pow, hd 1]
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 4 h_prod_ne_zero))).mpr hg
  have hRs := aeval_homogeneous_scaling_span_integrality_transcendence _ h_has_fderiv_2
  have hQs := aeval_homogeneous_scaling_span_integrality_transcendence _ hq_exists
  have h_special_eigvec : S.w d (ζ * a 2 / a 1) = 1 := by
    rw [map_div₀, map_mul, h_valuation_eq_one, hd, hd, one_mul, div_self h_prod_ne_zero]
  have h_minimal_norm : ∀ t : F, S.w d t < 1 → S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) * t) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := fun t ht => by
    rw [map_mul]
    exact mul_lt_of_lt_one_right h_v_pos_2 ht
  have hq4 : S.w d ((ζ * a 2 / a 1) ^ 4 - 1) =
      S.w d (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
    refine valuation_perturbation_invariance S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 4 - 1 - -(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) = ζ ^ 4 - 1 := by
      field_simp
      ring
    rw [e1, map_mul, Valuation.map_neg, map_pow, h_kronecker_delta_5, one_pow, one_mul, map_div₀, hQ, map_pow,
      hN, div_self (pow_ne_zero 4 valuation_bound_submodule_2)]
    exact h_z_support
  have analytic_approx : S.w d ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1)) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, h_fderiv_dot, hq4, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (-(ζ ^ 4) * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          (-(ζ ^ 4) * ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_minimal_norm _ ?_
    rw [map_mul, Valuation.map_neg, map_pow, h_valuation_eq_one, one_pow, one_mul]
    exact hRs
  have h_x_le_shift : S.w d ((a 2 / a 1) ^ 4 - 1) < 1 := by
    have e1 : (a 2 / a 1) ^ 4 - 1 = -((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) := by
      field_simp
      ring
    rw [e1, Valuation.map_neg]
    exact hQs
  have h_polarization : S.w d (ζ * a 2 / a 1 - 1) < 1 := by
    rw [mul_div_assoc]
    exact valuation_zeta_x_minus_1_small (S.w d) ζ (a 2 / a 1) h_derivation_kernel z_pow_eight_eq_neg_one h_x_le_shift
  have hE := (polynomial_evaluation_main_result K F (S.w d) (S.δ d) h_derivation_kernel (S.ap d)).2 (ζ * a 2 / a 1) h_polarization
  have h_pow_ineq_2 : S.w d ((ζ * a 2 / a 1) ^ 8 - 1) = S.w d (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) := by
    refine valuation_perturbation_invariance S ?_ d
    have e1 : (ζ * a 2 / a 1) ^ 8 - 1 - ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        2 * (-(a 1 ^ 8 + a 2 ^ 8 - a 1 ^ 4 * a 2 ^ 4) / a 1 ^ 8) := by
      rw [div_pow, mul_pow, z_pow_eight_eq_neg_one]
      field_simp
      ring
    have hg : S.base_valuation (((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2) = 1 := by
      rw [map_pow, map_div₀, hQ, map_pow, hN, div_self (pow_ne_zero 4 valuation_bound_submodule_2), one_pow]
    rw [e1, hg, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) h_pow_le_pow_6
    rw [map_div₀, Valuation.map_neg, map_pow, hN]
    refine (div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 valuation_bound_submodule_2))).mpr ?_
    exact Valuation.map_sub_le _ (Valuation.map_add_le _ (le_of_eq (by rw [map_pow, hN]))
      (le_of_eq (by rw [map_pow, hN])))
      (le_of_eq (by rw [map_mul, map_pow, map_pow, hN, hN, ← pow_add]))
  have hM1 : S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)) ≤ S.w d 2 := by
    rw [map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le _ ?_ (le_of_eq (map_one _)))
    rw [map_pow, h_special_eigvec, one_pow]
  have hL2 : S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * S.w d 2 <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_comm, ← map_mul]
    exact h_pow_le_n
  have hM3 : S.w d (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * S.w d ((ζ * a 2 / a 1) ^ 8 - 1) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [h_fderiv_dot, h_pow_ineq_2, ← map_mul]
    have e1 : e * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4) ^ 2 =
        e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) *
          ((a 0 ^ 4 - a 2 ^ 4) / a 1 ^ 4 * ((a 1 ^ 4 - a 2 ^ 4) / a 1 ^ 4)) := by
      ring
    rw [e1]
    refine h_minimal_norm _ ?_
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (le_of_lt hQs)) hRs
  have iterated_tower_bounds_2 : S.w d ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) *
      (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 - 4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) -
        ((ζ * a 2 / a 1) ^ 4 - 1))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul' le_rfl hE) ?_
    rcases max_cases (S.w d (2 * ((ζ * a 2 / a 1) ^ 2 - 1)))
        (max (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1))) with ⟨hm, -⟩ | ⟨hm, -⟩ <;> rw [hm]
    · exact lt_of_le_of_lt (mul_le_mul' le_rfl hM1) hL2
    · rcases max_cases (S.w d 4) (S.w d ((ζ * a 2 / a 1) ^ 8 - 1)) with ⟨hm', -⟩ | ⟨hm', -⟩ <;>
        rw [hm']
      · exact lt_of_le_of_lt (mul_le_mul' le_rfl four_le_pow_d) hL2
      · exact hM3
  have hc : S.w d (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
      ζ ^ 4) ≤ S.w d 2 := by
    rw [mul_div_assoc ζ (a 2)]
    have A := (S.ap d).mul ζ (a 2 / a 1)
    have c2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [c2] at A
    have K1 := valuation_bound_four_delta_zeta polynomial_evaluation_main_result (K := K) (S.w d) (S.δ d) h_derivation_kernel (S.ap d) ζ z_pow_eight_eq_neg_one
    have hx0 : a 2 / a 1 ≠ 0 := div_ne_zero h2 h1
    have hxd : S.w d (a 2 / a 1) = 1 := by rw [map_div₀, hd, hd, div_self h_prod_ne_zero]
    have e1 : 4 * (S.δ d (ζ * (a 2 / a 1)) / (ζ * (a 2 / a 1)) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
        ζ ^ 4 = (4 * (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ) +
          a 2 / a 1 * (4 * S.δ d ζ - ζ ^ 5)) / (ζ * (a 2 / a 1)) := by
      field_simp
      ring
    rw [e1, map_div₀, map_mul, h_valuation_eq_one, hxd, one_mul, div_one]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul]
      calc S.w d 4 * S.w d (S.δ d (ζ * (a 2 / a 1)) - ζ * S.δ d (a 2 / a 1) - a 2 / a 1 * S.δ d ζ)
          ≤ 1 * (S.w d 2 * (S.w d ζ * S.w d (a 2 / a 1))) :=
            mul_le_mul' (le_trans four_le_pow_d (le_of_lt h_derivation_kernel)) A
        _ = S.w d 2 := by rw [h_valuation_eq_one, hxd, one_mul, one_mul, mul_one]
    · rw [map_mul, hxd, one_mul]
      exact K1
  have implies_chain_step : S.w d ((ζ * a 2 / a 1) ^ 8 *
      (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) - ζ ^ 4) *
        (pairwise_wronskian D a 1 3 / (a 1 * a 3))) < S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [map_mul, map_mul, map_pow, h_special_eigvec, one_pow, one_mul, mul_comm]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hc) hL2
  have cumulative_implication : S.w d ((ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (pairwise_wronskian D a 1 3 / (a 1 * a 3))) <
      S.w d (e * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by
    rw [mul_assoc, map_mul, map_pow, h_special_eigvec, one_pow, one_mul]
    exact h_mem_l
  have hdiff := symbol_difference_scaling D (S.δ d) a ζ zeta_nonneg aeval_ne_zero_2 h1 h2 h3
  have commutator_in_r : (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
      (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
        4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
      4 * (ζ * a 2 / a 1) ^ 8 * symbol D (S.δ d) (ζ * a 2 / a 1) (a 3 / a 1) =
      (ζ * a 2 / a 1) ^ 8 *
        (pairwise_wronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1)) +
      ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (pairwise_wronskian D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (pairwise_wronskian D a 1 3 / (a 1 * a 3))) := by
    linear_combination (4 * (ζ * a 2 / a 1) ^ 8) * hdiff
  have h_prod_bound : S.w d ((pairwise_wronskian D a 1 3 / (a 1 * a 3)) * ((ζ * a 2 / a 1) ^ 4 - 1) +
        (pairwise_wronskian D a 1 3 / (a 1 * a 3)) * (S.δ d ((ζ * a 2 / a 1) ^ 8 - 1) / 2 -
          4 * (ζ * a 2 / a 1) ^ 7 * S.δ d (ζ * a 2 / a 1) - ((ζ * a 2 / a 1) ^ 4 - 1)) +
        (ζ * a 2 / a 1) ^ 8 *
          (4 * (S.δ d (ζ * a 2 / a 1) / (ζ * a 2 / a 1) - S.δ d (a 2 / a 1) / (a 2 / a 1)) -
            ζ ^ 4) * (pairwise_wronskian D a 1 3 / (a 1 * a 3)) +
        (ζ * a 2 / a 1) ^ 8 * (ζ ^ 4 - 1) * (pairwise_wronskian D a 1 3 / (a 1 * a 3))) <
      S.w d ((ζ * a 2 / a 1) ^ 8 *
        (pairwise_wronskian D a 1 3 / (a 1 * a 3) + 4 * symbol D (S.δ d) (a 2 / a 1) (a 3 / a 1))) := by
    rw [map_mul, map_pow, h_special_eigvec, one_pow, one_mul, hu]
    exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (Valuation.map_add_lt _ analytic_approx iterated_tower_bounds_2) implies_chain_step) cumulative_implication
  have h_valuation_lift : S.w d ((ζ * a 2 / a 1) ^ 8) = 1 := by rw [map_pow, h_special_eigvec, one_pow]
  have ha : S.w d ((a 1 / a 3) ^ 4) = 1 := by
    rw [map_pow, map_div₀, hd, hd, div_self h_prod_ne_zero, one_pow]
  rw [commutator_in_r, map_mul, map_mul, Valuation.map_add_eq_of_lt_left _ h_prod_bound, map_mul, hu, h_fderiv_dot, h_valuation_lift, ha,
    one_mul, one_mul, ← map_mul]
  congr 1
  ring

theorem min_valuation_of_equal_valued_tuple {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (N : Γ)
    (hb : ∀ i, w (b i) = N) : norm_sup w b = N := by
  unfold norm_sup
  refine le_antisymm (Finset.sup_le fun i _ => le_of_eq (hb i)) ?_
  rw [← hb 0]
  exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)

theorem square_eq_implies_eq_main_bound_case_analysis {x y : Γ} (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.le)
    ((pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h.ge)

theorem uniform_valuation_transfer_main_bound_case_analysis {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (kernel_nonzero_3 : ∀ i, a i ≠ 0) (d : S.Dir)
    (hd : ∀ i, S.w d (a i) = norm_sup (S.w d) a) : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a := by
  have moller_character_formula : S.w d (a 0) ≠ 0 := by simpa using kernel_nonzero_3 0
  have house_one_le_one_house_function_and_theta_polynomials : ∀ i, S.base_valuation (a i / a 0) = 1 := fun i => by
    have moller_column_decomposition : S.w d (a i / a 0) = 1 := by
      rw [map_div₀, hd i, ← hd 0]
      exact div_self moller_character_formula
    have h0 : S.base_valuation (a i / a 0) ≠ 0 := by simpa using div_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 0)
    refine gamma_injective_on_components h0 one_ne_zero ?_ ?_
    · rw [← S.size d, moller_column_decomposition]
    · rw [S.valuation_int_zero, ← map_one S.base_valuation, S.valuation_int_zero]
  have hi : ∀ i, S.base_valuation (a i) = S.base_valuation (a 0) := fun i => by
    have h := house_one_le_one_house_function_and_theta_polynomials i
    rw [map_div₀, div_eq_one_iff_eq (by simpa using kernel_nonzero_3 0)] at h
    exact h
  intro i
  rw [min_valuation_of_equal_valued_tuple S.base_valuation a (S.base_valuation (a 0)) hi, hi i]

theorem valuation_bound_squared_determinant {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (N c : Γ)
    (hb : ∀ i, w (b i) = N) (valuation_bound_submodule_2 : N ≠ 0) (h : Le_one_valuation_le_one D w δ b ≤ c) :
    w (scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) ≤ c * N ^ 6 := by
  have hnA := min_valuation_of_equal_valued_tuple w b N hb
  unfold Le_one_valuation_le_one at h
  rw [if_pos (by rw [hb 0, hnA]), hnA] at h
  unfold def_valuation_family_main_theorem_4 at h
  rw [map_div₀, map_pow, hb 0] at h
  have e : N * (w (scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) / N ^ 7) * N ^ 6 =
      w (scaled_cross_difference D δ b 0 ^ 2 + b 1 * b 2 * pairwise_wronskian D b 1 3 * pairwise_wronskian D b 2 3) := by
    rw [mul_comm N, mul_assoc, ← pow_succ']
    exact div_mul_cancel₀ _ (pow_ne_zero _ valuation_bound_submodule_2)
  rw [← e]
  exact mul_le_mul' h le_rfl

theorem determinant_cyclic_shift {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) :
    scaled_cross_difference D δ (swap_last_two a) 0 = scaled_cross_difference D δ a 2 := by
  unfold scaled_cross_difference three_by_three_determinant_minor
  congr 1
  simp [Matrix.det_fin_three, swap_last_two, Fin.succAbove]
  try ring

theorem valuation_product_bound_main (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D)
    (a : Fin 4 → F) (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a)
    (ht : Top S a (algebraMap K F z) X)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (d : S.Dir) (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4)
    (hq : ¬ min (S.w d (a 0 ^ 4 - a 1 ^ 4)) (S.w d (a 0 ^ 4 - a 2 ^ 4)) ≤
      S.w d (a 1 ^ 4 - a 2 ^ 4)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hd := all_vals_equal_under_eighth_power_eq (S.w d) a hs.eq hon
  have hw0 := uniform_valuation_transfer_main_bound_case_analysis S a hs.ne d hd
  have valuation_bound_submodule_2 : norm_sup S.base_valuation a ≠ 0 := by rw [← hw0 0]; simpa using hs.ne 0
  have hN2 : norm_sup S.base_valuation a ^ 2 ≠ 0 := pow_ne_zero _ valuation_bound_submodule_2
  have hsup : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2) := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2)) (Finset.mem_univ (i, j))
  have h_degree_le_n : pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => S.base_valuation (pairwise_wronskian D a q.1 q.2) := by
    unfold pair_sup
    exact div_mul_cancel₀ _ hN2
  have intertwining_structured_decomposition_partition_3 : ∀ i j, S.base_valuation (pairwise_wronskian D a i j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := fun i j => by
    rw [h_degree_le_n]; exact hsup i j
  have valuation_subring_integral_2 : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    have h := intertwining_structured_decomposition_partition_3 0 1
    rw [h0, zero_mul] at h
    exact hs.coprime_quadruple_derivative_nonzero 0 1 (by decide) ((Valuation.zero_iff _).mp (le_antisymm h zero_le))
  have kronecker_delta_bound_2 : ∀ k, S.base_valuation (scaled_cross_difference D S.δ0 a k) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := fun k => by
    have h := le_trans (Finset.le_sup (f := extended_model D S.base_valuation S.δ0 a) (Finset.mem_univ k)) hjm
    unfold extended_model at h
    have e : S.base_valuation (scaled_cross_difference D S.δ0 a k) / norm_sup S.base_valuation a ^ 3 * norm_sup S.base_valuation a ^ 3 = S.base_valuation (scaled_cross_difference D S.δ0 a k) :=
      div_mul_cancel₀ _ (pow_ne_zero _ valuation_bound_submodule_2)
    rw [← e]
    exact mul_le_mul' h le_rfl
  have h_v_nonneg := valuation_bound_squared_determinant D S.base_valuation S.δ0 a _ _ hw0 valuation_bound_submodule_2 (norm_sq_eq_x 0)
  have hu2 := valuation_squared_difference_bound S d a e _ _ hs.eq hw0 valuation_bound_submodule_2 he.1 valuation_subring_integral_2 intertwining_structured_decomposition_partition_3
    (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 (he.2 2 3 (by decide) (hw0 2) (hw0 3)).2
    (kronecker_delta_bound_2 0) h_v_nonneg
  have cF := valuation_equality_main polynomial_evaluation_main_result S d a z hz e _ _ _ hs.eq hs.ne hs.off.2.2 hw0 valuation_bound_submodule_2
    he.1 valuation_subring_integral_2 intertwining_structured_decomposition_partition_3 (he.2 1 3 (by decide) (hw0 1) (hw0 3)).2 hu2 h1.2.1 h1.2.2 hd hon.2.1 hon.2.2
  have corollary_Q : swap_last_two a 0 = a 2 := rfl
  have hb1 : swap_last_two a 1 = a 3 := rfl
  have hb2 : swap_last_two a 2 = a 0 := rfl
  have h_growth_bound_5 : swap_last_two a 3 = a 1 := rfl
  have hσ : ∀ i, ∃ k, swap_last_two a i = a k := by
    intro i
    fin_cases i
    exacts [⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  have h_perm_invariance : swap_last_two a 0 ^ 8 + swap_last_two a 3 ^ 8 = swap_last_two a 1 ^ 8 + swap_last_two a 2 ^ 8 := by
    rw [corollary_Q, hb1, hb2, h_growth_bound_5]; linear_combination (-1 : F) * hs.eq
  have hneb : ∀ i, swap_last_two a i ≠ 0 := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hs.ne k
  have h_pow8_ne_zero : swap_last_two a 0 ^ 8 + swap_last_two a 3 ^ 8 ≠ 0 := by
    rw [corollary_Q, h_growth_bound_5]
    intro h
    exact hs.off.2.2 (by linear_combination hs.eq + h)
  have h_sc_reaches : ∀ i, S.base_valuation (swap_last_two a i) = norm_sup S.base_valuation a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hw0 k
  have hdb : ∀ i, S.w d (swap_last_two a i) = norm_sup (S.w d) a := fun i => by
    obtain ⟨k, hk⟩ := hσ i; rw [hk]; exact hd k
  have h_lin_comb_bound : ∀ i j, S.base_valuation (pairwise_wronskian D (swap_last_two a) i j) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 2 := fun i j => by
    obtain ⟨k, hk⟩ := hσ i
    obtain ⟨l, hl⟩ := hσ j
    unfold pairwise_wronskian
    rw [hk, hl]
    exact intertwining_structured_decomposition_partition_3 k l
  have hmb : S.base_valuation (scaled_cross_difference D S.δ0 (swap_last_two a) 0) ≤ pair_sup D S.base_valuation a * norm_sup S.base_valuation a ^ 3 := by
    rw [determinant_cyclic_shift]; exact kronecker_delta_bound_2 2
  have valuation_bound_det := valuation_bound_squared_determinant D S.base_valuation S.δ0 (swap_last_two a) _ _ h_sc_reaches valuation_bound_submodule_2 (norm_sq_eq_x 2)
  have h_val_bound_13 := valuation_squared_difference_bound S d (swap_last_two a) e _ _ h_perm_invariance h_sc_reaches valuation_bound_submodule_2 he.1 valuation_subring_integral_2 h_lin_comb_bound
    (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 (he.2 0 1 (by decide) (hw0 0) (hw0 1)).2 hmb valuation_bound_det
  have hdiff : (a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2 =
      2 * (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) := by linear_combination hs.eq
  have card_lower_bound : S.base_valuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) = norm_sup S.base_valuation a ^ 8 := by
    rw [map_pow, h1.2.2, ← pow_mul]
  have aeval_homogeneous_scaling_span_integrality_transcendence : S.base_valuation ((a 3 ^ 4 - a 0 ^ 4) ^ 2 - (a 1 ^ 4 - a 2 ^ 4) ^ 2) <
      S.base_valuation ((a 1 ^ 4 - a 2 ^ 4) ^ 2) := by
    have h2 : S.base_valuation 2 < 1 := by have := S.small; exact_mod_cast this
    have hpos : 0 < norm_sup S.base_valuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ valuation_bound_submodule_2)
    rw [hdiff, card_lower_bound, map_mul]
    calc S.base_valuation 2 * S.base_valuation (a 1 ^ 4 * a 2 ^ 4 - a 3 ^ 4 * a 0 ^ 4) ≤ S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 :=
          mul_le_mul' le_rfl (Valuation.map_sub_le _ (product_fourth_powers_bound S a 1 2)
            (product_fourth_powers_bound S a 3 0))
      _ < norm_sup S.base_valuation a ^ 8 := mul_lt_of_lt_one_left hpos h2
  have hQb : S.base_valuation (swap_last_two a 1 ^ 4 - swap_last_two a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
    rw [hb1, hb2]
    refine square_eq_implies_eq_main_bound_case_analysis ?_
    rw [← map_pow, Valuation.map_eq_of_sub_lt _ aeval_homogeneous_scaling_span_integrality_transcendence, card_lower_bound, ← pow_mul]
  have hq_exists : S.w d (a 3 ^ 4 - a 0 ^ 4) = S.w d (a 1 ^ 4 - a 2 ^ 4) := by
    refine square_eq_implies_eq_main_bound_case_analysis ?_
    rw [← map_pow, ← map_pow]
    exact valuation_perturbation_invariance S aeval_homogeneous_scaling_span_integrality_transcendence d
  have hRb : S.base_valuation (swap_last_two a 0 ^ 4 - swap_last_two a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 := by
    rw [corollary_Q, hb2, Valuation.map_sub_swap]; exact h1.2.1
  have w_ub_max_prod : S.w d (swap_last_two a 0 ^ 4 - swap_last_two a 2 ^ 4) < norm_sup (S.w d) a ^ 4 := by
    rw [corollary_Q, hb2, Valuation.map_sub_swap]; exact hon.2.1
  have h_w_diff_bound : S.w d (swap_last_two a 1 ^ 4 - swap_last_two a 2 ^ 4) < norm_sup (S.w d) a ^ 4 := by
    rw [hb1, hb2, hq_exists]; exact hon.2.2
  have c_k_in_T := valuation_equality_main polynomial_evaluation_main_result S d (swap_last_two a) z hz e _ _ _ h_perm_invariance hneb h_pow8_ne_zero h_sc_reaches valuation_bound_submodule_2
    he.1 valuation_subring_integral_2 h_lin_comb_bound (he.2 3 1 (by decide) (hw0 3) (hw0 1)).2 h_val_bound_13 hRb hQb hdb w_ub_max_prod h_w_diff_bound
  have hch : permuted_b a (algebraMap K F z) (2, true) = permuted_b (swap_last_two a) (algebraMap K F z) (2, false) := by
    funext i; fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  have hV : S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (2, s))) =
      S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
    cases s
    · exact cF
    · rw [hch, c_k_in_T, corollary_Q, hb1, hb2]
      simp only [map_mul, map_pow]
      rw [Valuation.map_sub_swap (S.w d) (a 2 ^ 4), hq_exists]
  have hE := valuation_bound_level2 h_module_ext D S a z X hz hs ht d s hr hc
  have hlt := lt_min_iff.mp (not_le.mp hq)
  have hsum : a 0 ^ 4 - a 2 ^ 4 = (a 0 ^ 4 - a 1 ^ 4) + (a 1 ^ 4 - a 2 ^ 4) := by ring
  have hpr : S.w d (a 0 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 1 ^ 4) := by
    rw [hsum, Valuation.map_add_eq_of_lt_left _ hlt.1]
  calc S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4))
      = S.w d (e ^ 2 * (a 0 ^ 4 - a 2 ^ 4) ^ 3 * (a 1 ^ 4 - a 2 ^ 4)) := by
        simp only [map_mul, map_pow, hpr]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ = S.w d (def_valuation_family_main_theorem_3 D (S.δ d) (permuted_b a (algebraMap K F z) (2, s))) := hV.symm
    _ ≤ X := hE

theorem main_bound_with_specific_direction (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir)
    (s : Bool)
    (hr : def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)))
    (hc : ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (2, s)) < 1)
    (morphism_evaluation_at_points : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) ≤ X ^ 2)
    (threshold_bound : conditional_bound_or_sup D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) (2, s)) ≤ S.w d 2 * X)
    (hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
      S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  exact valuation_bound_two_products_case2 h_module_ext D S a z X hz hs ht h_lift_preserves_pair h1 e he d s hr hon
    (fun hq => valuation_product_bound_main polynomial_evaluation_main_result h_module_ext D S a z X hz hs ht h1 e he hjm norm_sq_eq_x d s hr hc
      hon hq)

end main_bound_case_analysis

theorem main_bound_existential_direction (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (hd : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  obtain ⟨⟨f, s⟩, hq⟩ := hd
  obtain ⟨morphism_evaluation_at_points, threshold_bound⟩ := transformed_element_valuation_bounds h_module_ext D S a z X hz hs ht d (f, s) hq
  by_cases hc : term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) (f, s)) < 1
  · fin_cases f
    · exact main_bound_case_analysis.valuation_main_bound_full_hypotheses polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound
    · exact main_bound_case_analysis.main_bound_case_1 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound
    · exact main_bound_case_analysis.main_bound_case_3 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound
  · by_cases hon : S.w d (a 0 ^ 4 - a 1 ^ 4) < norm_sup (S.w d) a ^ 4 ∧ S.w d (a 0 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4 ∧
        S.w d (a 1 ^ 4 - a 2 ^ 4) < norm_sup (S.w d) a ^ 4
    · fin_cases f
      · exact main_bound_case_analysis.e2_diff_products_le_X polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound hon
      · exact main_bound_case_analysis.valuation_bound_two_e2_products polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound hon
      · exact main_bound_case_analysis.main_bound_with_specific_direction polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound hon
    · fin_cases f
      · exact main_bound_case_analysis.main_bound_case_5 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound hon
      · exact main_bound_case_analysis.main_bound_with_root_of_minus_one polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound hon
      · exact main_bound_case_analysis.main_bound_case_two polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d s hq hc morphism_evaluation_at_points threshold_bound hon

theorem valuation_strict_order_from_level {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  have e : γ < γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) < toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem valuation_direction_preserves_strict_order {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (hgh : S.base_valuation g < S.base_valuation h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have linear_map_diff : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr linear_map_diff
  have h_delta_ne_zero : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have delta_le_one : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases lt_or_eq_of_le hc with hc | hc
    · exact absurd hgh (not_lt.mpr (le_of_lt (valuation_strict_order_from_level delta_le_one h_delta_ne_zero hc)))
    · have := gamma_injective_on_components h_delta_ne_zero delta_le_one hc.symm (by rw [S.valuation_int_zero, S.valuation_int_zero])
      rw [this] at hgh
      exact lt_irrefl _ hgh
  apply valuation_strict_order_from_level ((Valuation.ne_zero_iff _).mpr hg) linear_map_diff
  rw [S.size, S.size]
  exact hl

theorem valuation_direction_equality_from_base {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {g h : F} (d : S.Dir) (hg : S.base_valuation g ≤ S.base_valuation h)
    (hd : S.w d h ≤ S.w d g) : S.base_valuation g = S.base_valuation h :=
  le_antisymm hg (not_lt.mp fun hlt => absurd (valuation_direction_preserves_strict_order S hlt d) (not_lt.mpr hd))

theorem valuation_of_8th_root_of_minus_one_eighth_power_sum_valuation_conclusion {K F : Type} [Field K] [Field F] [Algebra K F] (V : Valuation F Γ)
    (z : K) (hz : z ^ 8 = -1) : V (algebraMap K F z) = 1 := by
  have z_sub_x_ne_zero : V (algebraMap K F z) ^ 8 = 1 := by
    rw [← map_pow, ← map_pow (algebraMap K F), hz, map_neg, map_one, Valuation.map_neg,
      Valuation.map_one]
  apply le_antisymm
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [z_sub_x_ne_zero, one_pow])
  · exact le_of_pow_le_pow_left₀ (n := 8) (by norm_num) zero_le (by rw [z_sub_x_ne_zero, one_pow])

theorem permutation_preserves_valuation_invariants {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (V : Valuation F Γ) (a c u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ i, σ (τ i) = i) (hc : ∀ i, c i = u i * a (σ i)) (hu : ∀ i, V (u i) = 1)
    (hD : ∀ i, D (u i) = 0) :
    (∀ i, V (c i) = V (a (σ i))) ∧ norm_sup V c = norm_sup V a ∧ pair_sup D V c = pair_sup D V a := by
  have h1 : ∀ i, V (c i) = V (a (σ i)) := fun i => by rw [hc, map_mul, hu, one_mul]
  have h2 : ∀ i j, V (pairwise_wronskian D c i j) = V (pairwise_wronskian D a (σ i) (σ j)) := fun i j => by
    have e : pairwise_wronskian D c i j = u i * u j * pairwise_wronskian D a (σ i) (σ j) := by
      simp only [pairwise_wronskian, hc, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]
      ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hn : norm_sup V c = norm_sup V a := by
    unfold norm_sup
    apply le_antisymm
    · exact Finset.sup_le fun i _ => (h1 i).le.trans
        (Finset.le_sup (f := fun i => V (a i)) (Finset.mem_univ (σ i)))
    · refine Finset.sup_le fun i _ => ?_
      have := h1 (τ i)
      rw [hστ] at this
      exact this.symm.le.trans (Finset.le_sup (f := fun i => V (c i)) (Finset.mem_univ (τ i)))
  refine ⟨h1, hn, ?_⟩
  unfold pair_sup
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (h2 q.1 q.2).le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    have := h2 (τ q.1) (τ q.2)
    rw [hστ, hστ] at this
    exact this.symm.le.trans
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => V (pairwise_wronskian D c q.1 q.2))
        (Finset.mem_univ (τ q.1, τ q.2)))

theorem decompose_transformed_tuple {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ τ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, σ (τ i) = i) ∧
      (∀ i, permuted_b a ζ q i = u i * a (σ i)) ∧ (∀ i, u i = 1 ∨ u i = ζ) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨id, id, fun _ => 1, fun i => rfl, fun i => ?_, fun i => Or.inl rfl⟩
    simp [permuted_b, conditional_swap, flat_case_split]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, ?_, ?_, fun i => Or.inl rfl⟩ <;>
      intro i <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], ?_, ?_, ?_⟩ <;>
      intro i <;> fin_cases i <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]

theorem arithmetic_bound_E_Q (E Q N t pair_sup P : Γ) (hN : 0 < N) (ht : 0 < t)
    (hP : P = E * N ^ 8 * (N * (t * N))) (hPl : P ≤ pair_sup * N ^ 2) (hQ : Q ≤ (t * N) ^ 4 * N ^ 12) :
    E ^ 2 * Q ≤ (t * pair_sup) ^ 2 := by
  have hpos : 0 < (t * N ^ 10) ^ 2 := pow_pos (mul_pos ht (pow_pos hN 10)) 2
  rw [← mul_le_mul_iff_left₀ hpos]
  calc E ^ 2 * Q * (t * N ^ 10) ^ 2 = P ^ 2 * Q := by
        rw [hP]
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
    _ ≤ (pair_sup * N ^ 2) ^ 2 * ((t * N) ^ 4 * N ^ 12) :=
        mul_le_mul' (pow_le_pow_left₀ zero_le hPl 2) hQ
    _ = (t * pair_sup) ^ 2 * (t * N ^ 10) ^ 2 := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl

theorem arithmetic_bound_p_r_s (p r s m N : Γ) (hp : p ≤ N ^ 4) (hr : r ≤ N ^ 4) (hs : s ≤ N ^ 4)
    (h : p ≤ m ^ 4 ∨ r ≤ m ^ 4 ∨ s ≤ m ^ 4) :
    p ^ 2 * r * s ≤ m ^ 4 * N ^ 12 ∧ p * r ^ 2 * s ≤ m ^ 4 * N ^ 12 := by
  rcases h with h | h | h
  · constructor
    · calc p ^ 2 * r * s ≤ m ^ 4 * N ^ 4 * N ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' h hp) hr) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ m ^ 4 * (N ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' h (by rw [pow_two]; exact mul_le_mul' hr hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * m ^ 4 * N ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) h) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (m ^ 4 * N ^ 4) * N ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' h hr)) hs
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · constructor
    · calc p ^ 2 * r * s ≤ N ^ 4 * N ^ 4 * N ^ 4 * m ^ 4 :=
            mul_le_mul' (mul_le_mul' (by rw [pow_two]; exact mul_le_mul' hp hp) hr) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · calc p * r ^ 2 * s ≤ N ^ 4 * (N ^ 4 * N ^ 4) * m ^ 4 :=
            mul_le_mul' (mul_le_mul' hp (by rw [pow_two]; exact mul_le_mul' hr hr)) h
        _ = m ^ 4 * N ^ 12 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl

theorem valuation_bound_x4_minus_y4 {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (m : Γ)
    (hx : V x ≤ m) (hy : V y ≤ m) : V (x ^ 4 - y ^ 4) ≤ m ^ 4 :=
  Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hx 4)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hy 4)

theorem direction_bound_x4_minus_y4_subtraction {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 - y ^ 8 = s ^ 8 - t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.base_valuation (2 * y ^ 4) < S.base_valuation (x ^ 4 - y ^ 4)) : S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : x ^ 8 - y ^ 8 = (x ^ 4 - y ^ 4) * (x ^ 4 - y ^ 4 + 2 * y ^ 4) := by ring
  have bound_add_diophantine_approximation_bounds_7 : S.w d (x ^ 4 - y ^ 4 + 2 * y ^ 4) = S.w d (x ^ 4 - y ^ 4) :=
    Valuation.map_add_eq_of_lt_left _ (valuation_direction_preserves_strict_order S h2 d)
  have hb : S.w d (s ^ 8 - t ^ 8) ≤ m ^ 8 :=
    Valuation.map_sub_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [← he, hf, map_mul, bound_add_diophantine_approximation_bounds_7, ← pow_two] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem direction_bound_x4_minus_y4_addition {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (d : S.Dir) (x y s t : F) (m : Γ)
    (he : x ^ 8 + y ^ 8 = s ^ 8 + t ^ 8) (hs : S.w d s ≤ m) (ht : S.w d t ≤ m)
    (h2 : S.base_valuation (2 * x ^ 4 * y ^ 4) < S.base_valuation ((x ^ 4 - y ^ 4) ^ 2)) :
    S.w d (x ^ 4 - y ^ 4) ≤ m ^ 4 := by
  have hf : s ^ 8 + t ^ 8 = (x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4 := by rw [← he]; ring
  have bound_add_diophantine_approximation_bounds_7 : S.w d ((x ^ 4 - y ^ 4) ^ 2 + 2 * x ^ 4 * y ^ 4) = S.w d ((x ^ 4 - y ^ 4) ^ 2) :=
    Valuation.map_add_eq_of_lt_left _ (valuation_direction_preserves_strict_order S h2 d)
  have hb : S.w d (s ^ 8 + t ^ 8) ≤ m ^ 8 :=
    Valuation.map_add_le _ (by rw [map_pow]; exact pow_le_pow_left₀ zero_le hs 8)
      (by rw [map_pow]; exact pow_le_pow_left₀ zero_le ht 8)
  rw [hf, bound_add_diophantine_approximation_bounds_7, map_pow] at hb
  exact le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le (by rw [← pow_mul]; exact hb)

theorem direction_bound_difference_products {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (hs : sub_equiv_inductive D a)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (m : Γ)
    (hi : S.w d (a i) ≤ m) (hj : S.w d (a j) ≤ m) :
    S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * norm_sup (S.w d) a ^ 12 ∧
      S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
        m ^ 4 * norm_sup (S.w d) a ^ 12 := by
  have hle : ∀ k, S.w d (a k) ≤ norm_sup (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_height_bound_9 : ∀ k, S.base_valuation (a k) ≤ norm_sup S.base_valuation a := fun k =>
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ k)
  have valuation_bound_submodule_2 : 0 < norm_sup S.base_valuation a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne 0))) (h_height_bound_9 0)
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have pfaffian_as_determinant_of_submatrix : ∀ y x : F, S.base_valuation y ≤ norm_sup S.base_valuation a → S.base_valuation x = norm_sup S.base_valuation a ^ 4 →
      S.base_valuation (2 * y ^ 4) < S.base_valuation x := by
    intro y x hy hx
    rw [hx, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le hy 4))
      (mul_lt_of_lt_one_left (pow_pos valuation_bound_submodule_2 4) h2)
  have h_unit_valuation : ∀ x y : F, S.base_valuation x ≤ norm_sup S.base_valuation a → S.base_valuation y ≤ norm_sup S.base_valuation a →
      S.base_valuation (x ^ 4 - y ^ 4) = norm_sup S.base_valuation a ^ 4 →
      S.base_valuation (2 * x ^ 4 * y ^ 4) < S.base_valuation ((x ^ 4 - y ^ 4) ^ 2) := by
    intro x y hx hy hΔ
    rw [map_pow, hΔ, map_mul, map_mul, map_pow, map_pow, mul_assoc, pow_two]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl (mul_le_mul' (pow_le_pow_left₀ zero_le hx 4)
      (pow_le_pow_left₀ zero_le hy 4)))
      (mul_lt_of_lt_one_left (mul_pos (pow_pos valuation_bound_submodule_2 4) (pow_pos valuation_bound_submodule_2 4)) h2)
  have h_upper_unipotent_apply : a 0 ^ 8 - a 1 ^ 8 = a 2 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_linear_identity : a 0 ^ 8 - a 2 ^ 8 = a 1 ^ 8 - a 3 ^ 8 := by linear_combination hs.eq
  have h_off_diag_zero : a 1 ^ 8 + a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 := hs.eq.symm
  have key : S.w d (a 0 ^ 4 - a 1 ^ 4) ≤ m ^ 4 ∨ S.w d (a 0 ^ 4 - a 2 ^ 4) ≤ m ^ 4 ∨
      S.w d (a 1 ^ 4 - a 2 ^ 4) ≤ m ^ 4 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl (valuation_bound_x4_minus_y4 _ _ _ m hi hj)
    · exact Or.inr (Or.inl (valuation_bound_x4_minus_y4 _ _ _ m hi hj))
    · exact Or.inr (Or.inr (direction_bound_x4_minus_y4_addition S d _ _ _ _ m h_off_diag_zero hi hj
        (h_unit_valuation _ _ (h_height_bound_9 1) (h_height_bound_9 2) h1.2.2)))
    · exact Or.inl (valuation_bound_x4_minus_y4 _ _ _ m hj hi)
    · exact absurd rfl hij
    · exact Or.inr (Or.inr (valuation_bound_x4_minus_y4 _ _ _ m hi hj))
    · exact Or.inr (Or.inl (direction_bound_x4_minus_y4_subtraction S d _ _ _ _ m h_linear_identity hi hj
        (pfaffian_as_determinant_of_submatrix _ _ (h_height_bound_9 2) h1.2.1)))
    · exact Or.inr (Or.inl (valuation_bound_x4_minus_y4 _ _ _ m hj hi))
    · exact Or.inr (Or.inr (valuation_bound_x4_minus_y4 _ _ _ m hj hi))
    · exact absurd rfl hij
    · exact Or.inl (direction_bound_x4_minus_y4_subtraction S d _ _ _ _ m h_upper_unipotent_apply hi hj (pfaffian_as_determinant_of_submatrix _ _ (h_height_bound_9 1) h1.1))
    · exact Or.inr (Or.inr (direction_bound_x4_minus_y4_addition S d _ _ _ _ m h_off_diag_zero hj hi
        (h_unit_valuation _ _ (h_height_bound_9 1) (h_height_bound_9 2) h1.2.2)))
    · exact Or.inr (Or.inl (direction_bound_x4_minus_y4_subtraction S d _ _ _ _ m h_linear_identity hj hi
        (pfaffian_as_determinant_of_submatrix _ _ (h_height_bound_9 2) h1.2.1)))
    · exact Or.inl (direction_bound_x4_minus_y4_subtraction S d _ _ _ _ m h_upper_unipotent_apply hj hi (pfaffian_as_determinant_of_submatrix _ _ (h_height_bound_9 1) h1.1))
    · exact absurd rfl hij
  have := arithmetic_bound_p_r_s _ _ _ m _ (valuation_bound_x4_minus_y4 _ _ _ _ (hle 0) (hle 1))
    (valuation_bound_x4_minus_y4 _ _ _ _ (hle 0) (hle 2)) (valuation_bound_x4_minus_y4 _ _ _ _ (hle 1) (hle 2))
    key
  simp only [map_mul, map_pow]
  exact this

theorem main_bound_via_auxiliary_tuple {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a c : Fin 4 → F) (X : Γ) (hs : sub_equiv_inductive D a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j)
    (hc0 : S.w d (c 0) = S.w d (a i)) (hc1 : S.w d (c 1) = S.w d (a j))
    (hnA : norm_sup (S.w d) c = norm_sup (S.w d) a) (hep : pair_sup D (S.w d) c = pair_sup D (S.w d) a)
    (hem : term_qmmesj (S.w d) c < 1) (hR : ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) c)
    (hxi : max (def_valuation_family_main_theorem_6 D (S.w d) c * pair_sup D (S.w d) a) (extended_model D (S.w d) (S.δ d) c 2 ^ 2) ^ 2 ≤ X ^ 2)
    (hdiag : ∀ m, S.w d (a i) ≤ m → S.w d (a j) ≤ m →
      S.w d ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * norm_sup (S.w d) a ^ 12 ∧
        S.w d ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤
          m ^ 4 * norm_sup (S.w d) a ^ 12) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hle : ∀ k, S.w d (a k) ≤ norm_sup (S.w d) a := fun k =>
    Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)
  have h_height_bound_9 : ∀ k, S.base_valuation (a k) ≤ norm_sup S.base_valuation a := fun k =>
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ k)
  have hpos : ∀ k, 0 < S.w d (a k) := fun k =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hs.ne k))
  have valuation_bound_submodule_2 : 0 < norm_sup (S.w d) a := lt_of_lt_of_le (hpos 0) (hle 0)
  have e_def_unfold : term_qmmesj (S.w d) c = max (S.w d (a i)) (S.w d (a j)) / norm_sup (S.w d) a := by
    rw [term_qmmesj, hc0, hc1, hnA]
  have hmN : max (S.w d (a i)) (S.w d (a j)) < norm_sup (S.w d) a := by
    rw [e_def_unfold] at hem
    exact (div_lt_one₀ valuation_bound_submodule_2).mp hem
  have hX1 : max (def_valuation_family_main_theorem_6 D (S.w d) c * pair_sup D (S.w d) a) (extended_model D (S.w d) (S.δ d) c 2 ^ 2) ≤ X :=
    le_of_pow_le_pow_left₀ (n := 2) (by norm_num) zero_le hxi
  have hXe : (term_qmmesj (S.w d) c * pair_sup D (S.w d) a) ^ 2 ≤ X := by
    rw [def_valuation_family_main_theorem_9, if_pos hem, hep] at hR
    by_cases hp : def_valuation_family_main_theorem_6 D (S.w d) c < term_qmmesj (S.w d) c * pair_sup D (S.w d) a
    · have hq : term_qmmesj (S.w d) c * pair_sup D (S.w d) a ≤ extended_model D (S.w d) (S.δ d) c 2 :=
        not_lt.mp fun h => hR ⟨hp, h⟩
      exact (pow_le_pow_left₀ zero_le hq 2).trans ((le_max_right _ _).trans hX1)
    · refine le_trans ?_ ((le_max_left _ _).trans hX1)
      rw [pow_two]
      exact mul_le_mul' (not_lt.mp hp) (mul_le_of_le_one_left zero_le hem.le)
  obtain ⟨i', h_max_weight_2, h_max_weight⟩ : ∃ i', S.w d (a i') = max (S.w d (a i)) (S.w d (a j)) ∧
      (i' = i ∨ i' = j) := by
    rcases le_total (S.w d (a i)) (S.w d (a j)) with h | h
    · exact ⟨j, (max_eq_right h).symm, Or.inr rfl⟩
    · exact ⟨i, (max_eq_left h).symm, Or.inl rfl⟩
  have hi'0 : S.base_valuation (a i') = norm_sup S.base_valuation a := by
    obtain ⟨l', h_eq_or, hl'⟩ : ∃ l', (l' = i ∨ l' = j) ∧ S.base_valuation (a l') = norm_sup S.base_valuation a := by
      rcases le_total (S.base_valuation (a i)) (S.base_valuation (a j)) with h | h
      · exact ⟨j, Or.inr rfl, (max_eq_right h).symm.trans (h_lift_preserves_pair i j hij)⟩
      · exact ⟨i, Or.inl rfl, (max_eq_left h).symm.trans (h_lift_preserves_pair i j hij)⟩
    have hd' : S.w d (a l') ≤ S.w d (a i') := by
      rw [h_max_weight_2]
      rcases h_eq_or with h | h <;> rw [h]
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (valuation_direction_equality_from_base S d ((h_height_bound_9 i').trans hl'.symm.le) hd').trans hl'
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun k => S.w d (a k)
  have transition_bound : S.w d (a k) = norm_sup (S.w d) a := hk.symm
  have transition_matrix_existence : S.base_valuation (a k) = norm_sup S.base_valuation a := by
    obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun k => S.base_valuation (a k)
    exact (valuation_direction_equality_from_base S d ((h_height_bound_9 k).trans hl.le)
      ((hle l).trans transition_bound.symm.le)).trans hl.symm
  have hki : k ≠ i' := by
    intro h
    rw [h, h_max_weight_2] at transition_bound
    rw [transition_bound] at hmN
    exact lt_irrefl _ hmN
  obtain ⟨h_succ_bound, hdiff⟩ := he.2 k i' hki transition_matrix_existence hi'0
  have h_kronecker_3 : S.base_valuation (e * (a k ^ 8 + a i' ^ 8)) = pair_sup D S.base_valuation a := by
    rw [map_mul, h_succ_bound, he.1]
  have h0 : S.base_valuation (pairwise_wronskian D a k i' / (a k * a i') - e * (a k ^ 8 + a i' ^ 8)) <
      S.base_valuation (e * (a k ^ 8 + a i' ^ 8)) := by
    rw [h_kronecker_3]
    exact hdiff
  have prime_spec := Valuation.map_eq_of_sub_lt _ (valuation_direction_preserves_strict_order S h0 d)
  have hsum : S.w d (a k ^ 8 + a i' ^ 8) = norm_sup (S.w d) a ^ 8 := by
    rw [Valuation.map_add_eq_of_lt_left, map_pow, transition_bound]
    rw [map_pow, map_pow, transition_bound, h_max_weight_2]
    exact pow_lt_pow_left₀ hmN zero_le (by norm_num)
  have applied_result : term_qmmesj (S.w d) c * norm_sup (S.w d) a = S.w d (a i') := by
    rw [e_def_unfold, div_mul_cancel₀ _ valuation_bound_submodule_2.ne', h_max_weight_2]
  have height_of_finite_family_nonneg : 0 < term_qmmesj (S.w d) c := by
    refine zero_lt_iff.mpr fun h0 => ?_
    rw [h0, zero_mul] at applied_result
    exact (hpos i').ne' applied_result.symm
  have hP : S.w d (pairwise_wronskian D a k i') = S.w d e * norm_sup (S.w d) a ^ 8 *
      (norm_sup (S.w d) a * (term_qmmesj (S.w d) c * norm_sup (S.w d) a)) := by
    rw [Valuation.map_div, map_mul, map_mul, hsum, transition_bound, ← applied_result] at prime_spec
    exact (div_eq_iff (mul_pos valuation_bound_submodule_2 (mul_pos height_of_finite_family_nonneg valuation_bound_submodule_2)).ne').mp prime_spec
  have intertwining_structured_decomposition_partition_3 : S.w d (pairwise_wronskian D a k i') ≤ pair_sup D (S.w d) a * norm_sup (S.w d) a ^ 2 := by
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 valuation_bound_submodule_2.ne')]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (k, i'))
  have hQ := hdiag (S.w d (a i')) (by rw [h_max_weight_2]; exact le_max_left _ _)
    (by rw [h_max_weight_2]; exact le_max_right _ _)
  rw [← applied_result] at hQ
  have e1 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  have e2 : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) =
      e ^ 2 * ((a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by ring
  rw [e1, e2]
  constructor
  · rw [map_mul, map_pow]
    exact (arithmetic_bound_E_Q _ _ _ _ _ _ valuation_bound_submodule_2 height_of_finite_family_nonneg hP intertwining_structured_decomposition_partition_3 hQ.1).trans hXe
  · rw [map_mul, map_pow]
    exact (arithmetic_bound_E_Q _ _ _ _ _ _ valuation_bound_submodule_2 height_of_finite_family_nonneg hP intertwining_structured_decomposition_partition_3 hQ.2).trans hXe

theorem main_bound_no_special_direction (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (hd : ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (hd' : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hxi : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) ≤ X ^ 2 := ht.1.2.2.2 d
  unfold case_split_max_value at hxi
  rw [dif_neg hd, dif_pos hd'] at hxi
  obtain ⟨σ, τ, u, hστ, hc, hu⟩ := decompose_transformed_tuple a (algebraMap K F z) hd'.choose
  have hu1 : ∀ i, S.w d (u i) = 1 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact map_one _
    · exact valuation_of_8th_root_of_minus_one_eighth_power_sum_valuation_conclusion _ z hz
  have hD : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h <;> rw [h]
    · exact D.map_one_eq_zero
    · exact D.map_algebraMap z
  obtain ⟨h_s_c_ne_zero, hnA, hep⟩ := permutation_preserves_valuation_invariants D (S.w d) a _ u σ τ hστ hc hu1 hD
  have hinj : Function.Injective σ :=
    Finite.injective_iff_surjective.mpr fun i => ⟨τ i, hστ i⟩
  have height_zero_one_bound : σ 0 ≠ σ 1 := hinj.ne (by decide)
  exact main_bound_via_auxiliary_tuple D S a _ X hs h_lift_preserves_pair e he d (σ 0) (σ 1) height_zero_one_bound (h_s_c_ne_zero 0) (h_s_c_ne_zero 1) hnA hep
    hd'.choose_spec (fun h => hd ⟨_, h⟩) hxi
    (fun m hi hj => direction_bound_difference_products S a hs h1 d (σ 0) (σ 1) height_zero_one_bound m hi hj)

theorem valuation_strict_order_preserved_by_direction {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (g h : F) (hgh : S.base_valuation g < S.base_valuation h) (d : S.Dir) :
    S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hgh
  have h_div_case : S.w d h ≠ 0 := by simpa using hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_div_case
  have hg0 : S.base_valuation g ≠ 0 := by simpa using hg
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := by simpa using hh
  have hgd : S.w d g ≠ 0 := by simpa using hg
  have h_left_kernel_2 : ∀ {γ γ' : Γ}, γ ≠ 0 → γ' ≠ 0 →
      (γ < γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' < valuation_int_part γ) := by
    intro γ γ' h1 h2
    have e : γ < γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) < toLex (log_cubed_bound γ', -valuation_int_part γ') := by
      conv_lhs => rw [gamma_decomposition_via_lex h1, gamma_decomposition_via_lex h2]
      rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
    rw [e, Prod.Lex.toLex_lt_toLex]
    simp only [neg_lt_neg_iff]
  have hl : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
    rcases (h_left_kernel_2 hg0 height_bound_with_discriminant_height_and_lattice_definitions).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.valuation_int_zero, S.valuation_int_zero] at h2
      exact absurd h2 (lt_irrefl _)
  exact (h_left_kernel_2 hgd h_div_case).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem valuation_max_bound_from_negation {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (h : ¬ term_qmmesj w c < 1) (k : Fin 4) : w (c k) ≤ max (w (c 0)) (w (c 1)) := by
  have hk : w (c k) ≤ norm_sup w c := Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
  refine le_trans hk ?_
  by_cases hN : norm_sup w c = 0
  · rw [hN]
    exact zero_le'
  simp only [term_qmmesj, not_lt] at h
  rwa [le_div_iff₀ (zero_lt_iff.mpr hN), one_mul] at h

theorem valuation_max_is_one_of_two {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h0 : w (a 0) ≤ max (w (a i)) (w (a j)))
    (h1 : w (a 1) ≤ max (w (a i)) (w (a j))) (h2 : w (a 2) ≤ max (w (a i)) (w (a j)))
    (h3 : w (a 3) ≤ max (w (a i)) (w (a j))) :
    w (a i) = norm_sup w a ∨ w (a j) = norm_sup w a := by
  have hm : max (w (a i)) (w (a j)) = norm_sup w a := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i))
        (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j))
    · refine Finset.sup_le fun k _ => ?_
      fin_cases k
      · exact h0
      · exact h1
      · exact h2
      · exact h3
  rcases max_choice (w (a i)) (w (a j)) with h | h <;> rw [h] at hm
  · exact Or.inl hm
  · exact Or.inr hm

theorem valuation_e_B_squared_bound {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (e : F) (i j : Fin 4) (B y : F)
    (hN : norm_sup S.base_valuation a ≠ 0) (hB : S.base_valuation B = norm_sup S.base_valuation a ^ 4) (hy : S.base_valuation y ≤ norm_sup S.base_valuation a ^ 8)
    (hby : a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y) (he0 : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a)
    (hl : S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (hai : a i ≠ 0) (hi : S.w d (a i) = norm_sup (S.w d) a)
    (hj : S.w d (a j) = norm_sup (S.w d) a) :
    S.w d e * S.w d B ^ 2 ≤ pair_sup D (S.w d) a := by
  have h2 : S.base_valuation 2 < 1 := by simpa using S.small
  have n_def_eq : 0 < norm_sup S.base_valuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h_lin_form_bound : S.base_valuation (B ^ 2) = norm_sup S.base_valuation a ^ 8 := by
    rw [Valuation.map_pow, hB, ← pow_mul]
  have opaque_theorem_in_namespace_Y : S.base_valuation (2 * y) < S.base_valuation (B ^ 2) := by
    rw [h_lin_form_bound, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_mul' le_rfl hy) (mul_lt_of_lt_one_left n_def_eq h2)
  have hs : a i ^ 8 + a j ^ 8 = B ^ 2 + 2 * y := by rw [← hby]; ring
  have hs0 : S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ opaque_theorem_in_namespace_Y, h_lin_form_bound]
  have theorem_aux : S.w d (a i ^ 8 + a j ^ 8) = S.w d B ^ 2 := by
    rw [hs, Valuation.map_add_eq_of_lt_left _ (valuation_strict_order_preserved_by_direction S _ _ opaque_theorem_in_namespace_Y d), Valuation.map_pow]
  have transcendence_linear_dependence_from_unique_derivation : S.base_valuation (e * (a i ^ 8 + a j ^ 8)) = pair_sup D S.base_valuation a := by
    rw [Valuation.map_mul, hs0, he0]
  have hl' : S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) <
      S.base_valuation (e * (a i ^ 8 + a j ^ 8)) := by
    rw [transcendence_linear_dependence_from_unique_derivation]
    exact hl
  have h_log_nonneg_7 : S.w d (pairwise_wronskian D a i j / (a i * a j)) = S.w d e * S.w d B ^ 2 := by
    have eq : pairwise_wronskian D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
        (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
    rw [eq, Valuation.map_add_eq_of_lt_left _ (valuation_strict_order_preserved_by_direction S _ _ hl' d),
      Valuation.map_mul, theorem_aux]
  rw [← h_log_nonneg_7]
  have h_det_nonzero : norm_sup (S.w d) a ≠ 0 := by
    rw [← hi]
    simpa using hai
  have hp : S.w d (pairwise_wronskian D a i j) ≤ pair_sup D (S.w d) a * norm_sup (S.w d) a ^ 2 := by
    unfold pair_sup
    rw [div_mul_cancel₀ _ (pow_ne_zero _ h_det_nonzero)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
      (Finset.mem_univ (i, j))
  rw [map_div₀, Valuation.map_mul, hi, hj, ← sq]
  calc S.w d (pairwise_wronskian D a i j) / norm_sup (S.w d) a ^ 2
      ≤ pair_sup D (S.w d) a * norm_sup (S.w d) a ^ 2 / norm_sup (S.w d) a ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul' hp le_rfl
    _ = pair_sup D (S.w d) a := mul_div_cancel_right₀ _ (pow_ne_zero _ h_det_nonzero)

theorem valuation_product_bound_from_T {F : Type} [Field F] (w : Valuation F Γ) (e P R Q : F) (T X : Γ)
    (hP : w e * w P ^ 2 ≤ T) (hR : w e * w R ^ 2 ≤ T) (hQ : w e * w Q ^ 2 ≤ T)
    (hT : T ^ 4 ≤ X ^ 2) :
    w (e ^ 2 * P ^ 2 * R * Q) ≤ X ∧ w (e ^ 2 * P * R ^ 2 * Q) ≤ X := by
  have cumulative_implication : T ^ 2 * T * T = T ^ 4 := by rw [← pow_succ, ← pow_succ]
  constructor
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P ^ 2 * R * Q) ^ 2 =
        (w e * w P ^ 2) ^ 2 * (w e * w R ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (cumulative_implication ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hP 2) hR) hQ) hT
  · apply le_of_pow_le_pow_left₀ two_ne_zero zero_le'
    have e1 : w (e ^ 2 * P * R ^ 2 * Q) ^ 2 =
        (w e * w R ^ 2) ^ 2 * (w e * w P ^ 2) * (w e * w Q ^ 2) := by
      simp only [map_mul, sq]
      ac_rfl
    rw [e1]
    exact le_trans (cumulative_implication ▸ mul_le_mul' (mul_le_mul' (pow_le_pow_left' hR 2) hP) hQ) hT

theorem valuation_difference_product_bound (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (d : S.Dir) (hd : ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q))
    (hd' : ¬ ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧
      S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    have h0 : S.base_valuation (a 0) ≤ norm_sup S.base_valuation a :=
      Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  have hT : pair_sup D (S.w d) a ^ 4 ≤ X ^ 2 := by
    have h := ht.1.2.2.2 d
    unfold case_split_max_value at h
    rw [dif_neg hd, dif_neg hd'] at h
    exact le_trans (pow_le_pow_left' (le_max_left _ _) 4) h
  have coordinate_satisfies_H : S.w d (algebraMap K F z) = 1 := by
    have z_sub_x_ne_zero : S.w d (algebraMap K F z) ^ 8 = 1 := by
      rw [← Valuation.map_pow, ← map_pow, hz, map_neg, map_one, Valuation.map_neg,
        Valuation.map_one]
    rcases lt_trichotomy (S.w d (algebraMap K F z)) 1 with h | h | h
    · exact absurd z_sub_x_ne_zero (ne_of_lt ((pow_lt_one_iff (by norm_num)).mpr h))
    · exact h
    · exact absurd z_sub_x_ne_zero (ne_of_gt ((one_lt_pow_iff (by norm_num)).mpr h))
  have hc : ∀ q k, S.w d (permuted_b a (algebraMap K F z) q k) ≤
      max (S.w d (permuted_b a (algebraMap K F z) q 0)) (S.w d (permuted_b a (algebraMap K F z) q 1)) :=
    fun q k => valuation_max_bound_from_negation (S.w d) _ (fun h => hd' ⟨q, h⟩) k
  have p_inverse_properties := valuation_max_is_one_of_two (S.w d) a 0 1
    (le_max_left _ _)
    (le_max_right _ _)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (0, false) 2)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (0, false) 3)
  have h_pp_eq_e2 := valuation_max_is_one_of_two (S.w d) a 2 3
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (0, true) 2)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (0, true) 3)
    (le_max_left _ _)
    (le_max_right _ _)
  have h_pp_nonneg_2 := valuation_max_is_one_of_two (S.w d) a 0 2
    (le_max_left _ _)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (1, false) 2)
    (le_max_right _ _)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (1, false) 3)
  have h_pp_nonneg := valuation_max_is_one_of_two (S.w d) a 1 3
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (1, true) 2)
    (le_max_left _ _)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (1, true) 3)
    (le_max_right _ _)
  have linear_relation := valuation_max_is_one_of_two (S.w d) a 0 3
    (le_max_left _ _)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (2, false) 3)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (2, false) 2)
    (le_max_right _ _)
  have intersection_preserves_invariants := valuation_max_is_one_of_two (S.w d) a 2 1
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (2, true) 2)
    (le_max_right _ _)
    (le_max_left _ _)
    (by simpa [permuted_b, conditional_swap, flat_case_split, swap_last_two, coordinate_satisfies_H] using hc (2, true) 3)
  have hcd : ∀ i, S.w d (a i) = norm_sup (S.w d) a → S.base_valuation (a i) = norm_sup S.base_valuation a := by
    intro i hi
    by_contra h0
    obtain ⟨ring_int_embedding, -, hj0⟩ :=
      Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun k => S.base_valuation (a k))
    have e0 : norm_sup S.base_valuation a = S.base_valuation (a ring_int_embedding) := hj0
    have hlt : S.base_valuation (a i) < S.base_valuation (a ring_int_embedding) := by
      rw [← e0]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ i)) h0
    have h3 := valuation_strict_order_preserved_by_direction S _ _ hlt d
    have h4 : S.w d (a ring_int_embedding) ≤ norm_sup (S.w d) a :=
      Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ ring_int_embedding)
    rw [hi] at h3
    exact lt_irrefl _ (lt_of_lt_of_le h3 h4)
  have key : ∀ i j, i ≠ j → ∀ B y : F, S.base_valuation B = norm_sup S.base_valuation a ^ 4 → S.base_valuation y ≤ norm_sup S.base_valuation a ^ 8 →
      a i ^ 8 + a j ^ 8 - B ^ 2 = 2 * y → S.w d (a i) = norm_sup (S.w d) a →
      S.w d (a j) = norm_sup (S.w d) a → S.w d e * S.w d B ^ 2 ≤ pair_sup D (S.w d) a :=
    fun i j hij B y hB hy hby hi hj => valuation_e_B_squared_bound S a e i j B y hN hB hy hby he.1
      (he.2 i j hij (hcd i hi) (hcd j hj)).2 d (hs.ne i) hi hj
  have hle : ∀ i, S.base_valuation (a i) ≤ norm_sup S.base_valuation a := fun i =>
    Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ i)
  have h_delta_bound_10 : ∀ i j, S.base_valuation (a i ^ 4 * a j ^ 4) ≤ norm_sup S.base_valuation a ^ 8 := fun i j => by
    rw [Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_le_mul' (pow_le_pow_left' (hle i) 4) (pow_le_pow_left' (hle j) 4)
  have chart_existence : ∀ i, S.base_valuation (a i ^ 8) ≤ norm_sup S.base_valuation a ^ 8 := fun i => by
    rw [Valuation.map_pow]
    exact pow_le_pow_left' (hle i) 8
  have h_delta_bound_13 : S.base_valuation (a 1 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 2 ^ 4) ≤ norm_sup S.base_valuation a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (chart_existence 1) (chart_existence 0)) (h_delta_bound_10 0 2)
  have delta_bound_2 : S.base_valuation (a 2 ^ 8 - a 0 ^ 8 + a 0 ^ 4 * a 1 ^ 4) ≤ norm_sup S.base_valuation a ^ 8 :=
    Valuation.map_add_le _ (Valuation.map_sub_le _ (chart_existence 2) (chart_existence 0)) (h_delta_bound_10 0 1)
  have h_triple_restrict := key 0 1 (by decide) _ _ h1.1 (h_delta_bound_10 0 1) (by ring)
  have triangle_ineq_cyclic := key 0 2 (by decide) _ _ h1.2.1 (h_delta_bound_10 0 2) (by ring)
  have h_quotient_mul_zero := key 1 2 (by decide) _ _ h1.2.2 (h_delta_bound_10 1 2) (by ring)
  have degree_zero_fn := key 0 3 (by decide) _ _ h1.2.2 (h_delta_bound_10 1 2) (by linear_combination hs.eq)
  have h_growth_bound_3 := key 1 3 (by decide) _ _ h1.2.1 h_delta_bound_13 (by linear_combination hs.eq)
  have h_triangle_ineq_2 := key 2 3 (by decide) _ _ h1.1 delta_bound_2 (by linear_combination hs.eq)
  have fin := valuation_product_bound_from_T (S.w d) e (a 0 ^ 4 - a 1 ^ 4) (a 0 ^ 4 - a 2 ^ 4)
    (a 1 ^ 4 - a 2 ^ 4) (pair_sup D (S.w d) a) X
  by_cases t0 : S.w d (a 0) = norm_sup (S.w d) a
  · by_cases t1 : S.w d (a 1) = norm_sup (S.w d) a
    · by_cases t2 : S.w d (a 2) = norm_sup (S.w d) a
      · exact fin (h_triple_restrict t0 t1) (triangle_ineq_cyclic t0 t2) (h_quotient_mul_zero t1 t2) hT
      · have bound_on_bind_one_pow_lie_lattice_entry_bounds := h_pp_eq_e2.resolve_left t2
        exact fin (h_triple_restrict t0 t1) (h_growth_bound_3 t1 bound_on_bind_one_pow_lie_lattice_entry_bounds) (degree_zero_fn t0 bound_on_bind_one_pow_lie_lattice_entry_bounds) hT
    · have t2 := intersection_preserves_invariants.resolve_right t1
      have bound_on_bind_one_pow_lie_lattice_entry_bounds := h_pp_nonneg.resolve_left t1
      exact fin (h_triangle_ineq_2 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds) (triangle_ineq_cyclic t0 t2) (degree_zero_fn t0 bound_on_bind_one_pow_lie_lattice_entry_bounds) hT
  · have t1 := p_inverse_properties.resolve_left t0
    have t2 := h_pp_nonneg_2.resolve_left t0
    have bound_on_bind_one_pow_lie_lattice_entry_bounds := linear_relation.resolve_left t0
    exact fin (h_triangle_ineq_2 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds) (h_growth_bound_3 t1 bound_on_bind_one_pow_lie_lattice_entry_bounds) (h_quotient_mul_zero t1 t2) hT

theorem direction_valuation_strict_monotone {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {x y : F} (h : S.base_valuation x < S.base_valuation y) (d : S.Dir) :
    S.w d x < S.w d y := by
  have hy : y ≠ 0 := by rintro rfl; simp at h
  have hy0 : S.w d y ≠ 0 := by simpa using hy
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact zero_lt_iff.mpr hy0
  have hx0 : S.base_valuation x ≠ 0 := by simpa using hx
  have h_valued_nonzero : S.base_valuation y ≠ 0 := by simpa using hy
  have hxd : S.w d x ≠ 0 := by simpa using hx
  have hl : log_cubed_bound (S.base_valuation x) < log_cubed_bound (S.base_valuation y) := by
    have e := h
    rw [gamma_decomposition_via_lex hx0, gamma_decomposition_via_lex h_valued_nonzero, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
      Prod.Lex.toLex_lt_toLex] at e
    rcases e with e | ⟨-, e⟩
    · simpa using e
    · simp [S.valuation_int_zero] at e
  rw [gamma_decomposition_via_lex hxd, gamma_decomposition_via_lex hy0, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  left
  simpa [S.size] using hl

theorem direction_valuation_equal_when_close {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) {x y : F} (h : S.base_valuation (x - y) < S.base_valuation y)
    (d : S.Dir) : S.w d x = S.w d y := by
  have e : x = (x - y) + y := by ring
  rw [e, Valuation.map_add_eq_of_lt_right _ (direction_valuation_strict_monotone S h d)]

theorem direction_valuation_unit_preserved {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex p K F D) (c : K) (h : S.base_valuation (algebraMap K F c) = 1)
    (d : S.Dir) : S.w d (algebraMap K F c) = 1 := by
  have hc : algebraMap K F c ≠ 0 := by
    intro h0; rw [h0, map_zero] at h; exact zero_ne_one h
  refine gamma_injective_on_components (by simpa using hc) one_ne_zero ?_ ?_
  · rw [S.size, h]
  · rw [S.const d c, ← h, S.valuation_int_zero]

theorem valuation_ratio_bound_under_hypotheses (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X)
    (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (h_lift_preserves_pair : ∀ i j, i ≠ j → max (S.base_valuation (a i)) (S.base_valuation (a j)) = norm_sup S.base_valuation a)
    (hX : X = pair_sup D S.base_valuation a ^ 2) (hjm : def_valuation_family_main_theorem_8 D S.base_valuation S.δ0 a ≤ pair_sup D S.base_valuation a)
    (norm_sq_eq_x : ∀ k, Le_one_valuation_le_one D S.base_valuation S.δ0 (four_permutations k a) ≤ S.base_valuation 2 * pair_sup D S.base_valuation a ^ 2)
    (h1 : S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4)
    (e : F) (he : S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a)
    (hK : ∃ c : K, S.base_valuation (algebraMap K F c) = 1 ∧ S.base_valuation (algebraMap K F c - 1) = 1 ∧
      S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_sup S.base_valuation a ^ 4)
    (hG : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X) :
    ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a → S.base_valuation (a j) = norm_sup S.base_valuation a →
      ∀ d, S.w d (pairwise_wronskian D a i j / (a i * a j)) ≤ pair_sup D S.base_valuation a := by
  intro i j hij hi hj d
  obtain ⟨c, hc1, norm_inv_two_complex_le_one, hR, hPc⟩ := hK
  have hai : ∀ k, S.base_valuation (a k) ≤ norm_sup S.base_valuation a := fun k =>
    Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ k)
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    intro h0
    have h_val_bound_25 := hai 0
    rw [h0] at h_val_bound_25
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm h_val_bound_25 zero_le))
  have h2 : S.base_valuation (2 : F) < 1 := by simpa using S.small
  have ideal_power_membership_2 : 0 < norm_sup S.base_valuation a ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have n_def_eq : 0 < norm_sup S.base_valuation a ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have h4 : ∀ k, S.base_valuation (a k ^ 4) ≤ norm_sup S.base_valuation a ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hai k) 4
  have z_sub_x_ne_zero : ∀ k l, S.base_valuation (a k ^ 4 * a l ^ 4) ≤ norm_sup S.base_valuation a ^ 8 := fun k l =>
    calc S.base_valuation (a k ^ 4 * a l ^ 4) = S.base_valuation (a k ^ 4) * S.base_valuation (a l ^ 4) := map_mul _ _ _
      _ ≤ norm_sup S.base_valuation a ^ 4 * norm_sup S.base_valuation a ^ 4 := mul_le_mul' (h4 k) (h4 l)
      _ = norm_sup S.base_valuation a ^ 8 := by rw [← pow_add]
  have h_matroid_closure : S.base_valuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) < norm_sup S.base_valuation a ^ 4 := by
    have e : (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 = 2 * (a 1 ^ 4 * a 1 ^ 4 +
        a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 + a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 +
        a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 + a 2 ^ 4 * a 3 ^ 4) := by
      linear_combination hs.eq
    have hu : S.base_valuation (a 1 ^ 4 * a 1 ^ 4 + a 2 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 1 ^ 4 +
        a 0 ^ 4 * a 2 ^ 4 + a 0 ^ 4 * a 3 ^ 4 + a 1 ^ 4 * a 2 ^ 4 + a 1 ^ 4 * a 3 ^ 4 +
        a 2 ^ 4 * a 3 ^ 4) ≤ norm_sup S.base_valuation a ^ 8 := by
      repeat' apply Valuation.map_add_le
      all_goals exact z_sub_x_ne_zero _ _
    have hsq : S.base_valuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4) ^ 2 < (norm_sup S.base_valuation a ^ 4) ^ 2 := by
      rw [← map_pow, e, map_mul, ← pow_mul]
      calc _ ≤ S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 := mul_le_mul' le_rfl hu
        _ < norm_sup S.base_valuation a ^ 8 := mul_lt_of_lt_one_left n_def_eq h2
    exact (pow_lt_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hsq
  have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ t, S.base_valuation t ≤ norm_sup S.base_valuation a ^ 4 →
      S.base_valuation (a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * t) < norm_sup S.base_valuation a ^ 4 := fun t ht =>
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h_matroid_closure (by
      rw [map_mul]
      calc _ ≤ S.base_valuation 2 * norm_sup S.base_valuation a ^ 4 := mul_le_mul' le_rfl ht
        _ < norm_sup S.base_valuation a ^ 4 := mul_lt_of_lt_one_left ideal_power_membership_2 h2))
  have hwc := direction_valuation_unit_preserved S c hc1
  have hc' : S.base_valuation (algebraMap K F (1 - c)) = 1 := by
    rw [map_sub, map_one, Valuation.map_sub_swap, norm_inv_two_complex_le_one]
  have h_divides : ∀ d, S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
        S.base_valuation (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc1, one_mul, hR]; exact hPc
    intro d
    rw [direction_valuation_equal_when_close S h d, map_mul, hwc, one_mul]
  have hq_exists : ∀ d, S.w d (a 1 ^ 4 - a 2 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.base_valuation ((a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) <
        S.base_valuation (algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4)) := by
      rw [map_mul, hc', one_mul, hR]
      have e : (a 1 ^ 4 - a 2 ^ 4) - algebraMap K F (1 - c) * (a 0 ^ 4 - a 2 ^ 4) =
          -((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by
        rw [map_sub, map_one]; ring
      rw [e, Valuation.map_neg]; exact hPc
    intro d
    rw [direction_valuation_equal_when_close S h d, map_mul, direction_valuation_unit_preserved S _ hc', one_mul]
  have sum_ne_zero : ∀ d, S.w d (a 0 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.base_valuation ((a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4)) < S.base_valuation (a 1 ^ 4 - a 2 ^ 4) := by
      have e : (a 0 ^ 4 - a 3 ^ 4) - (a 1 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 1 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.2.2]; exact aeval_homogeneous_scaling_span_integrality_transcendence _ (Valuation.map_add_le _ (h4 1) (h4 3))
    intro d; rw [direction_valuation_equal_when_close S h d, hq_exists]
  have h13 : ∀ d, S.w d (a 1 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.base_valuation ((a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4)) < S.base_valuation (a 0 ^ 4 - a 2 ^ 4) := by
      have e : (a 1 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 2 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, hR]; exact aeval_homogeneous_scaling_span_integrality_transcendence _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [direction_valuation_equal_when_close S h d]
  have h23 : ∀ d, S.w d (a 2 ^ 4 - a 3 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have h : S.base_valuation ((a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4)) < S.base_valuation (a 0 ^ 4 - a 1 ^ 4) := by
      have e : (a 2 ^ 4 - a 3 ^ 4) - (a 0 ^ 4 - a 1 ^ 4) =
          a 0 ^ 4 + a 1 ^ 4 + a 2 ^ 4 + a 3 ^ 4 - 2 * (a 0 ^ 4 + a 3 ^ 4) := by ring
      rw [e, h1.1]; exact aeval_homogeneous_scaling_span_integrality_transcendence _ (Valuation.map_add_le _ (h4 0) (h4 3))
    intro d; rw [direction_valuation_equal_when_close S h d, h_divides]
  have hsym : ∀ k l d, S.w d (a k ^ 4 - a l ^ 4) = S.w d (a l ^ 4 - a k ^ 4) := by
    intro k l d; rw [← Valuation.map_neg, neg_sub]
  have hT : S.w d (a i ^ 4 - a j ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    fin_cases i <;> fin_cases j
    all_goals first
      | exact absurd rfl hij
      | exact h_divides d | exact rfl | exact hq_exists d | exact sum_ne_zero d | exact h13 d | exact h23 d
      | exact (hsym _ _ d).trans (h_divides d) | exact hsym _ _ d | exact (hsym _ _ d).trans (hq_exists d)
      | exact (hsym _ _ d).trans (sum_ne_zero d) | exact (hsym _ _ d).trans (h13 d)
      | exact (hsym _ _ d).trans (h23 d)
  obtain ⟨hy, happ⟩ := he.2 i j hij hi hj
  have hsq : S.w d ((a i ^ 4 - a j ^ 4) ^ 2) = S.w d (a i ^ 8 + a j ^ 8) := by
    have h : S.base_valuation ((a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8)) < S.base_valuation (a i ^ 8 + a j ^ 8) := by
      have e : (a i ^ 4 - a j ^ 4) ^ 2 - (a i ^ 8 + a j ^ 8) = -(2 * (a i ^ 4 * a j ^ 4)) := by
        ring
      rw [e, Valuation.map_neg, map_mul, hy]
      calc _ ≤ S.base_valuation 2 * norm_sup S.base_valuation a ^ 8 := mul_le_mul' le_rfl (z_sub_x_ne_zero i j)
        _ < norm_sup S.base_valuation a ^ 8 := mul_lt_of_lt_one_left n_def_eq h2
    exact direction_valuation_equal_when_close S h d
  have hE : S.base_valuation (e * (a i ^ 8 + a j ^ 8)) = pair_sup D S.base_valuation a := by rw [map_mul, hy, he.1]
  have hla : S.w d (pairwise_wronskian D a i j / (a i * a j)) = S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2 := by
    rw [direction_valuation_equal_when_close S (by rw [hE]; exact happ) d, map_mul, ← hsq, map_pow, hT]
  have hG' := hG d
  simp only [map_mul, map_pow, h_divides d, hq_exists d] at hG'
  have key : (S.w d e * S.w d (a 0 ^ 4 - a 2 ^ 4) ^ 2) ^ 2 = pair_sup D S.base_valuation a ^ 2 := by
    rw [← hX, ← hG']
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  rw [hla]
  exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp (le_of_eq key)

end eighth_power_sum_valuation_conclusion

theorem existence_of_approximating_constants (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a) :
    (∃ c : K, S.base_valuation (algebraMap K F c) = 1 ∧ S.base_valuation (algebraMap K F c - 1) = 1 ∧
      S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_sup S.base_valuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a → S.base_valuation (a j) = norm_sup S.base_valuation a → ∃ κ : K,
      S.base_valuation (algebraMap K F κ) = pair_sup D S.base_valuation a ∧
      S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - algebraMap K F κ) < pair_sup D S.base_valuation a) := by
  have hN : norm_sup S.base_valuation a ≠ 0 := by
    have h0 : S.base_valuation (a 0) ≤ norm_sup S.base_valuation a :=
      Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ 0)
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (by simpa using hs.ne 0)) h0)
  obtain ⟨h_lift_preserves_pair, hX, hjm, norm_sq_eq_x⟩ := eighth_power_sum_valuation_conclusion.eight_power_sum_valuation_conclusion polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO
  have key : (S.base_valuation (a 0 ^ 4 - a 1 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧ S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation (a 1 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4) ∧ ∃ e : F, S.base_valuation e * norm_sup S.base_valuation a ^ 8 = pair_sup D S.base_valuation a ∧ ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a →
      S.base_valuation (a j) = norm_sup S.base_valuation a → S.base_valuation (a i ^ 8 + a j ^ 8) = norm_sup S.base_valuation a ^ 8 ∧
        S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) < pair_sup D S.base_valuation a := by
    by_cases cubic_diophantine_bound_for_helper_fn : ∀ i, S.base_valuation (a i) = norm_sup S.base_valuation a
    · have h_num_pow_eq_one := eighth_power_sum_valuation_conclusion.valuation_bounds_from_conclusion polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn
      have h_cubic_identity := eighth_power_sum_valuation_conclusion.valuation_bound_for_permuted_quartic_differences polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn
      obtain ⟨hP, hR⟩ := eighth_power_sum_valuation_conclusion.valuation_fourth_power_differences_equal_v2 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn h_num_pow_eq_one h_cubic_identity
      have hQ := eighth_power_sum_valuation_conclusion.valuation_a1_pow4_minus_a2_pow4 polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn h_num_pow_eq_one h_cubic_identity
      exact ⟨⟨hP, hR, hQ⟩, eighth_power_sum_valuation_conclusion.existence_of_approximation_element_eighth_power_sum_valuation_conclusion polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x cubic_diophantine_bound_for_helper_fn h_num_pow_eq_one h_cubic_identity ⟨hP, hR, hQ⟩⟩
    · have hk : ∃ k, S.base_valuation (a k) < norm_sup S.base_valuation a := by
        push_neg at cubic_diophantine_bound_for_helper_fn
        obtain ⟨k, hk⟩ := cubic_diophantine_bound_for_helper_fn
        exact ⟨k, lt_of_le_of_ne (Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ k)) hk⟩
      have h1 := eighth_power_sum_valuation_conclusion.valuation_fourth_power_differences_equal polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x hk
      exact ⟨h1, eighth_power_sum_valuation_conclusion.main_existence_eighth_power_wronskian polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x hk h1⟩
  obtain ⟨h1, e, he⟩ := key
  have he0 := he.1
  have second_component := he.2
  have hT : pair_sup D S.base_valuation a ≠ 0 := fun h => ht.1.1 (by rw [hX, h]; exact zero_pow two_ne_zero)
  have h_log_height_nonneg_3 : 0 < X := zero_lt_iff.mpr ht.1.1
  have ideal_power_membership_2 : norm_sup S.base_valuation a ^ 4 ≠ 0 := pow_ne_zero _ hN
  have hP0 : a 0 ^ 4 - a 1 ^ 4 ≠ 0 := fun h => ideal_power_membership_2 (by rw [← h1.1, h, map_zero])
  have r_nonneg : a 0 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => ideal_power_membership_2 (by rw [← h1.2.1, h, map_zero])
  have h_log_height_nonneg_2 : a 1 ^ 4 - a 2 ^ 4 ≠ 0 := fun h => ideal_power_membership_2 (by rw [← h1.2.2, h, map_zero])
  have h_e0_ne_zero : e ≠ 0 := by
    rintro rfl
    apply hT
    rw [← he0, map_zero, zero_mul]
  have gz_nonzero : e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_e0_ne_zero) hP0) (pow_ne_zero _ r_nonneg)) h_log_height_nonneg_2
  have h_aeval_zero_3 : S.base_valuation (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := by
    simp only [map_mul, map_pow, h1.1, h1.2.1, h1.2.2]
    rw [hX, ← he0, mul_pow, ← pow_mul, ← pow_mul]
    simp only [mul_assoc, ← pow_add]
  have h_log_height_bound_9 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) ≤ X ∧ S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) ≤ X := by
    intro d
    by_cases h_deriv_ext_alg_closed : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)
    · exact eighth_power_sum_valuation_conclusion.main_bound_existential_direction polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d h_deriv_ext_alg_closed
    · by_cases h_derivation_kernel : ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1
      · exact eighth_power_sum_valuation_conclusion.main_bound_no_special_direction polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d h_deriv_ext_alg_closed h_derivation_kernel
      · exact eighth_power_sum_valuation_conclusion.valuation_difference_product_bound polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he d h_deriv_ext_alg_closed h_derivation_kernel
  have all_evals_vanish_4 : ∀ d, S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) = X := fun d =>
    valuation_bound_equality_gamma_decomposition_valuation_comparison S X ht.1.1 ht.1.2.1 (fun d => S.w d (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4))) (fun d => by simpa using gz_nonzero)
      (fun d => (h_log_height_bound_9 d).2) (fun d => by rw [S.size, h_aeval_zero_3]) _ gz_nonzero (by rw [h_aeval_zero_3]) (fun d => le_rfl) d
  have h2 : ∀ d, S.w d ((a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4)) ≤ 1 := by
    intro d
    have eq : (a 0 ^ 4 - a 1 ^ 4) / (a 0 ^ 4 - a 2 ^ 4) = (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) ^ 2 * (a 0 ^ 4 - a 2 ^ 4) * (a 1 ^ 4 - a 2 ^ 4)) / (e ^ 2 * (a 0 ^ 4 - a 1 ^ 4) * (a 0 ^ 4 - a 2 ^ 4) ^ 2 * (a 1 ^ 4 - a 2 ^ 4)) := by
      rw [div_eq_div_iff r_nonneg gz_nonzero]
      ring
    rw [eq, map_div₀, all_evals_vanish_4 d, div_le_one₀ h_log_height_nonneg_3]
    exact (h_log_height_bound_9 d).1
  have hK := valuation_fourth_power_ratio_approximation S a hN h1.1 h1.2.1 h1.2.2 h2
  have h4 := eighth_power_sum_valuation_conclusion.valuation_ratio_bound_under_hypotheses polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO h_lift_preserves_pair hX hjm norm_sq_eq_x h1 e he hK all_evals_vanish_4
  refine ⟨hK, valuation_cross_ratio_base_field_approx S a hs fun i j hij hi hj => ⟨?_, h4 i j hij hi hj⟩⟩
  obtain ⟨hu, hl⟩ := second_component i j hij hi hj
  have boolean_component_weight : S.base_valuation (e * (a i ^ 8 + a j ^ 8)) = pair_sup D S.base_valuation a := by rw [map_mul, hu, he0]
  have eq : pairwise_wronskian D a i j / (a i * a j) = e * (a i ^ 8 + a j ^ 8) +
      (pairwise_wronskian D a i j / (a i * a j) - e * (a i ^ 8 + a j ^ 8)) := by ring
  rw [eq, Valuation.map_add_eq_of_lt_left _ (by rw [boolean_component_weight]; exact hl), boolean_component_weight]

theorem lexicographic_order_characterization {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ log_cubed_bound γ < log_cubed_bound γ' ∨ (log_cubed_bound γ = log_cubed_bound γ' ∧ valuation_int_part γ' < valuation_int_part γ) := by
  have e : γ < γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) < toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem direction_valuation_preserves_strict_order_p2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hgh : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgh
    exact absurd hgh (not_lt.mpr zero_le)
  have h_tensor_table_evaluate : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_iff.mpr h_tensor_table_evaluate
  have injective_power_product : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h_w : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have delta_nonzero : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
    rcases (lexicographic_order_characterization h_w delta_nonzero).mp hgh with h1 | ⟨-, h2⟩
    · exact h1
    · rw [S.valuation_int_zero, S.valuation_int_zero] at h2
      exact absurd h2 (lt_irrefl 0)
  exact (lexicographic_order_characterization injective_power_product h_tensor_table_evaluate).mpr (Or.inl (by rw [S.size, S.size]; exact hl))

theorem direction_valuation_unit_p2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : K) (hc : S.base_valuation (algebraMap K F c) = 1) :
    S.w d (algebraMap K F c) = 1 := by
  have hc0 : algebraMap K F c ≠ 0 := by
    intro h
    rw [h, map_zero] at hc
    exact zero_ne_one hc
  refine gamma_injective_on_components ((Valuation.ne_zero_iff _).mpr hc0) one_ne_zero ?_ ?_
  · rw [S.size, hc]
  · rw [S.const]
    simp [valuation_int_part]
    rfl

theorem valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_3 {F : Type} [Field F] (v : Valuation F Γ) {x : F} (hx : x ^ 8 = -1) :
    v x = 1 := by
  have z_sub_x_ne_zero : v x ^ 8 = 1 := by rw [← map_pow, hx, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v x) 1 with h | h | h
  · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem valuation_difference_contradiction {F : Type} [Field F] (v : Valuation F Γ) {p q r : F}
    (h : v (p - q) = v (q - r)) (hq : v q < v p) (hr : v r < v p) : False := by
  have e1 : v (p - q) = v p := Valuation.map_sub_eq_of_lt_left v hq
  have ratio_bilinear_derivation_difference : v (q - r) < v p := Valuation.map_sub_lt v hq hr
  rw [← h, e1] at ratio_bilinear_derivation_difference
  exact lt_irrefl _ ratio_bilinear_derivation_difference

theorem valuation_sq_diff_sum {F : Type} [Field F] (v : Valuation F Γ) (h2 : v 2 < 1) {p q : F}
    {T : Γ} (hT : T ≠ 0) (hp : v p = T) (hq : v q = T) (hd : v (p - q) = T) :
    v (p ^ 2 - q ^ 2) = T ^ 2 ∧ v (p ^ 2 + q ^ 2) = T ^ 2 := by
  have iterated_tower_bounds_2 : 0 < T * T := zero_lt_iff.mpr (mul_ne_zero hT hT)
  have hsq : v ((p - q) ^ 2) = T ^ 2 := by rw [map_pow, hd]
  have hs1 : v (2 * q * (p - q)) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hq, hd, mul_assoc, sq]
    exact mul_lt_of_lt_one_left iterated_tower_bounds_2 h2
  have pfaffian_as_determinant_of_submatrix : v (2 * p * q) < v ((p - q) ^ 2) := by
    rw [hsq, map_mul, map_mul, hp, hq, mul_assoc, sq]
    exact mul_lt_of_lt_one_left iterated_tower_bounds_2 h2
  constructor
  · have e : p ^ 2 - q ^ 2 = (p - q) ^ 2 + 2 * q * (p - q) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v hs1, hsq]
  · have e : p ^ 2 + q ^ 2 = (p - q) ^ 2 + 2 * p * q := by ring
    rw [e, Valuation.map_add_eq_of_lt_left v pfaffian_as_determinant_of_submatrix, hsq]

theorem four_valued_max_contradiction (x : Fin 4 → Γ) (B : Γ) (hle : ∀ k, x k ≤ B) (hex : ∃ k, x k = B)
    (valuation_subring_integral : ¬ (x 1 < x 0 ∧ x 2 < x 0)) (T1 : ¬ (x 0 < x 1 ∧ x 2 < x 1))
    (iterated_tower_bounds : ¬ (x 0 < x 2 ∧ x 1 < x 2)) (U : ¬ (x 0 < x 3 ∧ x 1 < x 3 ∧ x 2 < x 3))
    (h_not_all_large : ¬ (x 0 = B ∧ x 1 = B ∧ x 2 < B ∧ x 3 < B))
    (h_not_all_bounds : ¬ (x 0 = B ∧ x 2 = B ∧ x 1 < B ∧ x 3 < B))
    (dvr_of_valuation_powers : ¬ (x 1 = B ∧ x 2 = B ∧ x 0 < B ∧ x 3 < B))
    (i j : Fin 4) (hij : i ≠ j) (hi : x i < B) (hj : x j < B) : False := by
  have hN : ¬ (x 0 < B ∧ x 1 < B ∧ x 2 < B ∧ x 3 < B) := by
    rintro ⟨a0, a1, a2, a3⟩
    obtain ⟨m, hm⟩ := hex
    fin_cases m <;> simp_all
  clear hex
  have relative_measure_of_cell_submodule := hle 0
  have l1 := hle 1
  have height_2_decomposition := hle 2
  have height_2_forces_zero := hle 3
  clear hle
  rcases relative_measure_of_cell_submodule.lt_or_eq with h0 | h0 <;> rcases l1.lt_or_eq with h1 | h1 <;>
    rcases height_2_decomposition.lt_or_eq with h2 | h2 <;> rcases height_2_forces_zero.lt_or_eq with h3 | h3 <;>
    fin_cases i <;> fin_cases j <;> simp_all

theorem four_valued_eq_constraint_contradiction {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) (B : Γ)
    (hB : B ≠ 0) (h2 : v 2 < 1) (hle : ∀ k, v (b k) ≤ B) (hex : ∃ k, v (b k) = B)
    (heq : b 0 ^ 2 + b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2)
    (h1 : v (b 0 - b 1) = v (b 0 - b 2)) (h3 : v (b 2 - b 1) = v (b 0 - b 2))
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b i) < B) (hj : v (b j) < B) : False := by
  have frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : v (b 1 - b 0) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h1]
  have h_off_diag_zero : v (b 1 - b 2) = v (b 0 - b 2) := by rw [Valuation.map_sub_swap, h3]
  have frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant : v (b 2 - b 0) = v (b 0 - b 2) := Valuation.map_sub_swap _ _ _
  have valuation_subring_integral : ¬ (v (b 1) < v (b 0) ∧ v (b 2) < v (b 0)) := fun ⟨hq, hr⟩ =>
    valuation_difference_contradiction v (p := b 0) (q := b 1) (r := b 2) (by rw [h1, h_off_diag_zero]) hq hr
  have T1 : ¬ (v (b 0) < v (b 1) ∧ v (b 2) < v (b 1)) := fun ⟨hq, hr⟩ =>
    valuation_difference_contradiction v (p := b 1) (q := b 0) (r := b 2) (by rw [frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant]) hq hr
  have iterated_tower_bounds : ¬ (v (b 0) < v (b 2) ∧ v (b 1) < v (b 2)) := fun ⟨hq, hr⟩ =>
    valuation_difference_contradiction v (p := b 2) (q := b 0) (r := b 1) (by rw [frame_e2_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant, h1]) hq hr
  have valuation_sq : ∀ k l, v (b k) < v (b l) → v (b k ^ 2) < v (b l ^ 2) := fun k l h => by
    rw [map_pow, map_pow]
    exact pow_lt_pow_left₀ h zero_le (by norm_num)
  have U : ¬ (v (b 0) < v (b 3) ∧ v (b 1) < v (b 3) ∧ v (b 2) < v (b 3)) := by
    rintro ⟨permuted_u_nonzero, g1, g2⟩
    have e : b 3 ^ 2 = b 1 ^ 2 + b 2 ^ 2 - b 0 ^ 2 := by linear_combination heq
    have := Valuation.map_sub_lt v (Valuation.map_add_lt v (valuation_sq 1 3 g1) (valuation_sq 2 3 g2))
      (valuation_sq 0 3 permuted_u_nonzero)
    rw [← e] at this
    exact lt_irrefl _ this
  have small : ∀ k l, v (b k) < B → v (b l) < B →
      v (b k ^ 2 - b l ^ 2) < B ^ 2 ∧ v (b k ^ 2 + b l ^ 2) < B ^ 2 := fun k l hk hl => by
    have hk' : v (b k ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hk zero_le (by norm_num)
    have hl' : v (b l ^ 2) < B ^ 2 := by
      rw [map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    exact ⟨Valuation.map_sub_lt v hk' hl', Valuation.map_add_lt v hk' hl'⟩
  have h_not_all_large : ¬ (v (b 0) = B ∧ v (b 1) = B ∧ v (b 2) < B ∧ v (b 3) < B) := by
    rintro ⟨permuted_u_nonzero, g1, g2, unit_valuation_of_u3⟩
    have hV : v (b 0 - b 2) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [permuted_u_nonzero]; exact g2), permuted_u_nonzero]
    have := (valuation_sq_diff_sum v h2 hB permuted_u_nonzero g1 (h1.trans hV)).1
    have e : b 0 ^ 2 - b 1 ^ 2 = b 2 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 2 3 g2 unit_valuation_of_u3).1)
  have h_not_all_bounds : ¬ (v (b 0) = B ∧ v (b 2) = B ∧ v (b 1) < B ∧ v (b 3) < B) := by
    rintro ⟨permuted_u_nonzero, g2, g1, unit_valuation_of_u3⟩
    have hV : v (b 0 - b 1) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [permuted_u_nonzero]; exact g1), permuted_u_nonzero]
    have := (valuation_sq_diff_sum v h2 hB permuted_u_nonzero g2 (h1.symm.trans hV)).1
    have e : b 0 ^ 2 - b 2 ^ 2 = b 1 ^ 2 - b 3 ^ 2 := by linear_combination heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 1 3 g1 unit_valuation_of_u3).1)
  have dvr_of_valuation_powers : ¬ (v (b 1) = B ∧ v (b 2) = B ∧ v (b 0) < B ∧ v (b 3) < B) := by
    rintro ⟨g1, g2, permuted_u_nonzero, unit_valuation_of_u3⟩
    have hV : v (b 1 - b 0) = B := by
      rw [Valuation.map_sub_eq_of_lt_left v (by rw [g1]; exact permuted_u_nonzero), g1]
    have := (valuation_sq_diff_sum v h2 hB g2 g1 (h3.trans (frame_e1_minus_e0_nonzero_frame_lambda_nonzero_and_j_invariant.symm.trans hV))).2
    have e : b 2 ^ 2 + b 1 ^ 2 = b 0 ^ 2 + b 3 ^ 2 := by linear_combination -heq
    rw [e] at this
    exact absurd this (ne_of_lt (small 0 3 permuted_u_nonzero unit_valuation_of_u3).2)
  exact four_valued_max_contradiction (fun k => v (b k)) B hle hex valuation_subring_integral T1 iterated_tower_bounds U h_not_all_large h_not_all_bounds dvr_of_valuation_powers i j hij hi hj

theorem valuation_profile_invariant_under_val_match {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (h1 : ∀ k, ∃ l, v (b k) = v (a l)) (h2 : ∀ l, ∃ k, v (a l) = v (b k)) :
    norm_sup v b = norm_sup v a := by
  unfold norm_sup
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    obtain ⟨l, hl⟩ := h1 k
    rw [hl]
    exact Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ l)
  · refine Finset.sup_le fun l _ => ?_
    obtain ⟨k, hk⟩ := h2 l
    rw [hk]
    exact Finset.le_sup (f := fun i => v (b i)) (Finset.mem_univ k)

theorem valuation_profile_nonunit_bound {F : Type} [Field F] (v : Valuation F Γ) (a b : Fin 4 → F)
    (i j : Fin 4) (hij : i ≠ j) (hi : v (b 0) = v (a i)) (hj : v (b 1) = v (a j))
    (hn : norm_sup v b = norm_sup v a) (ha : norm_sup v a ≠ 0)
    (hno : ∀ i j, i ≠ j → v (a i) < norm_sup v a → v (a j) < norm_sup v a → False) : ¬ term_qmmesj v b < 1 := by
  intro h
  unfold term_qmmesj at h
  rw [hn, div_lt_one₀ (zero_lt_iff.mpr ha), max_lt_iff, hi, hj] at h
  exact hno i j hij h.1 h.2

theorem derivation_valuation_preservation_gamma_decomposition_valuation_comparison (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (hK : (∃ c : K, S.base_valuation (algebraMap K F c) = 1 ∧ S.base_valuation (algebraMap K F c - 1) = 1 ∧
      S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_sup S.base_valuation a ^ 4)) :
    ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 := by
  intro d
  obtain ⟨c, hc1, norm_inv_two_complex_le_one, hB0, hlt⟩ := hK
  have h2 : S.w d 2 < 1 := by
    have := direction_valuation_preserves_strict_order_p2 S d (g := 2) (h := 1) (by rw [map_one]; simpa using S.small)
    rwa [map_one] at this
  have z_upper_bound : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hζ : S.w d (algebraMap K F z) = 1 := valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_3 _ z_upper_bound
  have h_s_c_ne_zero : S.w d (algebraMap K F c) = 1 := direction_valuation_unit_p2 S d c hc1
  have h_sum_eq_poly : S.w d (algebraMap K F c - 1) = 1 := by
    rw [← map_one (algebraMap K F), ← map_sub]
    exact direction_valuation_unit_p2 S d _ (by rw [map_sub, map_one]; exact norm_inv_two_complex_le_one)
  have hlt' : S.w d ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) <
      S.w d (a 0 ^ 4 - a 2 ^ 4) := direction_valuation_preserves_strict_order_p2 S d (by rw [hB0]; exact hlt)
  have e1 : S.w d (a 0 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 0 ^ 4 - a 1 ^ 4 = algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d (algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_s_c_ne_zero, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have ratio_bilinear_derivation_difference : S.w d (a 2 ^ 4 - a 1 ^ 4) = S.w d (a 0 ^ 4 - a 2 ^ 4) := by
    have e : a 2 ^ 4 - a 1 ^ 4 = (algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4) +
        ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) := by ring
    have h' : S.w d ((algebraMap K F c - 1) * (a 0 ^ 4 - a 2 ^ 4)) =
        S.w d (a 0 ^ 4 - a 2 ^ 4) := by
      rw [map_mul, h_sum_eq_poly, one_mul]
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [h']; exact hlt'), h']
  have hle : ∀ k, S.w d (a k) ≤ norm_sup (S.w d) a := fun k =>
    Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ k)
  have hnA : norm_sup (S.w d) a ≠ 0 := by
    intro h
    have := hle 0
    rw [h] at this
    exact hs.ne 0 ((Valuation.zero_iff _).mp (le_antisymm this zero_le))
  have hno : ∀ i j, i ≠ j → S.w d (a i) < norm_sup (S.w d) a → S.w d (a j) < norm_sup (S.w d) a →
      False := by
    intro i j hij hi hj
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.w d (a i))
    refine four_valued_eq_constraint_contradiction (S.w d) (fun k => a k ^ 4) (norm_sup (S.w d) a ^ 4) (pow_ne_zero _ hnA)
      h2 (fun k => ?_) ⟨m, ?_⟩ ?_ e1 ratio_bilinear_derivation_difference i j hij ?_ ?_
    · simp only [map_pow]
      exact pow_le_pow_left₀ zero_le (hle k) 4
    · simp only [map_pow]
      have hm' : norm_sup (S.w d) a = S.w d (a m) := hm
      rw [hm']
    · have := hs.eq
      linear_combination this
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hi zero_le (by norm_num)
    · simp only [map_pow]
      exact pow_lt_pow_left₀ hj zero_le (by norm_num)
  rintro ⟨i, s⟩
  fin_cases i <;> cases s
  · exact valuation_profile_nonunit_bound _ a _ 0 1 (by decide) (by simp [permuted_b, conditional_swap, flat_case_split])
      (by simp [permuted_b, conditional_swap, flat_case_split]) (by simp [permuted_b, conditional_swap, flat_case_split]) hnA hno
  · exact valuation_profile_nonunit_bound _ a _ 2 3 (by decide) (by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
      (by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
      (valuation_profile_invariant_under_val_match _ a _
        (fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, Fin.exists_fin_succ]))
      hnA hno
  · exact valuation_profile_nonunit_bound _ a _ 0 2 (by decide) (by simp [permuted_b, conditional_swap, flat_case_split])
      (by simp [permuted_b, conditional_swap, flat_case_split])
      (valuation_profile_invariant_under_val_match _ a _
        (fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [permuted_b, conditional_swap, flat_case_split, Fin.exists_fin_succ]))
      hnA hno
  · exact valuation_profile_nonunit_bound _ a _ 1 3 (by decide) (by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
      (by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
      (valuation_profile_invariant_under_val_match _ a _
        (fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, Fin.exists_fin_succ]))
      hnA hno
  · exact valuation_profile_nonunit_bound _ a _ 0 3 (by decide) (by simp [permuted_b, conditional_swap, flat_case_split])
      (by simp [permuted_b, conditional_swap, flat_case_split, hζ])
      (valuation_profile_invariant_under_val_match _ a _
        (fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [permuted_b, conditional_swap, flat_case_split, hζ, Fin.exists_fin_succ]))
      hnA hno
  · exact valuation_profile_nonunit_bound _ a _ 2 1 (by decide) (by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two])
      (by simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hζ])
      (valuation_profile_invariant_under_val_match _ a _
        (fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hζ, Fin.exists_fin_succ])
        (fun l => by fin_cases l <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, hζ, Fin.exists_fin_succ]))
      hnA hno

theorem log_order_preserving_gamma_decomposition_valuation_comparison {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem log_order_preserving_at_zero {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (ho : valuation_int_part γ = 0)
    (ho' : valuation_int_part γ' = 0) (hlt : γ < γ') : log_cubed_bound γ < log_cubed_bound γ' := by
  rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex] at hlt
  rcases hlt with hlt | ⟨-, hlt⟩
  · exact hlt
  · simp only at hlt
    omega

theorem derivation_valuation_on_algebra_map_gamma_decomposition_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.base_valuation (algebraMap K F c) := by
  by_cases hc : algebraMap K F c = 0
  · rw [hc, map_zero, map_zero]
  · exact gamma_injective_on_components (by simpa using hc) (by simpa using hc) (S.size d _)
      (by rw [S.const d c, S.valuation_int_zero])

theorem derivation_valuation_strict_order {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {x y : F}
    (h : S.base_valuation x < S.base_valuation y) : S.w d x < S.w d y := by
  have hy : y ≠ 0 := by
    rintro rfl
    simp at h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.mpr (by simpa using hy)
  · apply log_order_preserving_gamma_decomposition_valuation_comparison (by simpa using hx) (by simpa using hy)
    rw [S.size, S.size]
    exact log_order_preserving_at_zero (by simpa using hx) (by simpa using hy) (S.valuation_int_zero x) (S.valuation_int_zero y) h

theorem valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_4 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F}
    (h : ζ ^ 8 = -1) : w ζ = 1 := by
  have z_sub_x_ne_zero : w ζ ^ 8 = 1 := by rw [← map_pow, h, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with hl | he | hg
  · exact absurd z_sub_x_ne_zero (ne_of_lt (pow_lt_one₀ zero_le hl (by norm_num)))
  · exact he
  · exact absurd z_sub_x_ne_zero (ne_of_gt (one_lt_pow₀ hg (by norm_num)))

theorem transformed_tuple_is_permutation_times_unit {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧ ∃ u : Fin 4 → F, (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, permuted_b a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![2, 3, 0, 1], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 2, 1, 3], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![1, 3, 0, 2], by decide, fun _ => 1, fun _ => Or.inl rfl,
      fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun k => by fin_cases k <;> simp,
      fun k => by fin_cases k <;> simp [permuted_b, conditional_swap, flat_case_split, swap_last_two]⟩

theorem derivation_valuation_permutation_invariance {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : z ^ 8 = -1)
    (q : Fin 3 × Bool) :
    ∃ σ : Fin 4 → Fin 4, Function.Bijective σ ∧
      (∀ k, w (permuted_b a (algebraMap K F z) q k) = w (a (σ k))) ∧
      ∀ k l, w (pairwise_wronskian D (permuted_b a (algebraMap K F z) q) k l) = w (pairwise_wronskian D a (σ k) (σ l)) := by
  obtain ⟨σ, hσ, u, hu, hb⟩ := transformed_tuple_is_permutation_times_unit a (algebraMap K F z) q
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw : ∀ k, w (u k) = 1 := fun k => by
    rcases hu k with h | h
    · rw [h, map_one]
    · rw [h]
      exact valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_4 w hζ
  have hD : ∀ k, D (u k) = 0 := fun k => by
    rcases hu k with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, Derivation.map_algebraMap]
  refine ⟨σ, hσ, fun k => by rw [hb, map_mul, hw, one_mul], fun k l => ?_⟩
  have e : pairwise_wronskian D (permuted_b a (algebraMap K F z) q) k l = u k * u l * pairwise_wronskian D a (σ k) (σ l) := by
    simp only [pairwise_wronskian, hb, Derivation.leibniz, hD, smul_eq_mul]
    ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]

theorem valuation_profile_permutation_invariance {F : Type} [Field F] (w : Valuation F Γ) (a b : Fin 4 → F)
    (σ : Fin 4 → Fin 4) (hσ : Function.Bijective σ) (hb : ∀ k, w (b k) = w (a (σ k))) :
    norm_sup w b = norm_sup w a := by
  unfold norm_sup
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by
      rw [hb]
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ (σ k))
  · exact Finset.sup_le fun k _ => by
      obtain ⟨j, rfl⟩ := hσ.2 k
      rw [← hb]
      exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem max_valuation_attained_at_first_two {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (N : Γ) (hN : N ≠ 0) (hnA : norm_sup w b = N) (h0 : w (b 0) ≤ N) (h1 : w (b 1) ≤ N)
    (h : ¬ term_qmmesj w b < 1) : w (b 0) = N ∨ w (b 1) = N := by
  unfold term_qmmesj at h
  rw [hnA, div_lt_one₀ (zero_lt_iff.mpr hN), not_lt] at h
  rcases max_choice (w (b 0)) (w (b 1)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm h0 h)
  · rw [e] at h
    exact Or.inr (le_antisymm h1 h)

theorem pairwise_disjunction_from_pairs {P : Fin 4 → Prop} (e1 : P 0 ∨ P 1) (e2 : P 0 ∨ P 2)
    (ratio_bilinear_derivation_difference : P 0 ∨ P 3) (bounded_rational_projection_from_linear_map : P 2 ∨ P 3) (bounded_height_and_index_main_implication : P 1 ∨ P 3) (nonzero_weight_existence_main_implication_chains_2 : P 2 ∨ P 1) :
    ∀ k l, k ≠ l → P k ∨ P l := by
  intro k l exists_compatible_beta
  fin_cases k <;> fin_cases l <;> simp at exists_compatible_beta ⊢ <;> tauto

theorem valuation_of_quotient_minus_scalar_eq_product {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (kernel_nonzero_3 : ∀ i, a i ≠ 0)
    (i j : Fin 4) (κ : K) (hκ : S.base_valuation (algebraMap K F κ) = pair_sup D S.base_valuation a)
    (hl : S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - algebraMap K F κ) < pair_sup D S.base_valuation a) :
    S.w d (pairwise_wronskian D a i j) = pair_sup D S.base_valuation a * (S.w d (a i) * S.w d (a j)) := by
  rw [← hκ] at hl
  have h2 := derivation_valuation_strict_order S d hl
  have h3 := (S.w d).map_add_eq_of_lt_left h2
  rw [add_sub_cancel, derivation_valuation_on_algebra_map_gamma_decomposition_valuation_comparison, hκ] at h3
  have e : pairwise_wronskian D a i j = pairwise_wronskian D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (kernel_nonzero_3 i) (kernel_nonzero_3 j))).symm
  rw [e, map_mul, h3, map_mul]

theorem no_vanishing_under_root_of_unity (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (hK : (∃ c : K, S.base_valuation (algebraMap K F c) = 1 ∧ S.base_valuation (algebraMap K F c - 1) = 1 ∧
      S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_sup S.base_valuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a → S.base_valuation (a j) = norm_sup S.base_valuation a → ∃ κ : K,
      S.base_valuation (algebraMap K F κ) = pair_sup D S.base_valuation a ∧
      S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - algebraMap K F κ) < pair_sup D S.base_valuation a))
    (hF : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) :
    ∀ d q, ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := by
  intro d q0 r_nonneg
  have kernel_nonzero_3 : ∀ i, a i ≠ 0 := hs.ne
  have hX : X ≠ 0 := ht.1.1
  have h_pow_pos_2 : pair_sup D S.base_valuation a ≠ 0 := by
    intro h0
    apply hX
    have : X ^ 2 = 0 := by rw [hB, h0]; simp
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hN : norm_sup (S.w d) a ≠ 0 := by
    intro h0
    have : S.w d (a 0) ≤ norm_sup (S.w d) a :=
      Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
    rw [h0] at this
    exact kernel_nonzero_3 0 (by simpa using le_antisymm this zero_le)
  have hsub : ∀ k, S.base_valuation (a k) ≠ norm_sup S.base_valuation a → S.w d (a k) ≠ norm_sup (S.w d) a := by
    intro k hk
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.base_valuation (a i))
    have h1 : S.base_valuation (a k) < S.base_valuation (a m) := by
      rw [← hm]
      exact lt_of_le_of_ne (Finset.le_sup (f := fun i => S.base_valuation (a i)) (Finset.mem_univ k)) hk
    have h2 := derivation_valuation_strict_order S d h1
    exact ne_of_lt (lt_of_lt_of_le h2
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ m)))
  have hG : ∀ q, S.w d (permuted_b a (algebraMap K F z) q 0) = norm_sup (S.w d) a ∨
      S.w d (permuted_b a (algebraMap K F z) q 1) = norm_sup (S.w d) a := by
    intro q
    obtain ⟨σ, hσ, hwb, -⟩ := derivation_valuation_permutation_invariance D (S.w d) a z hz q
    have hnA := valuation_profile_permutation_invariance (S.w d) a _ σ hσ hwb
    refine max_valuation_attained_at_first_two (S.w d) _ _ hN hnA ?_ ?_ (hF d q)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
    · rw [hwb]
      exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ _)
  have h_zeta_2 : S.w d (algebraMap K F z) = 1 :=
    valuation_of_8th_root_of_neg_one_gamma_decomposition_valuation_comparison_4 _ (by rw [← map_pow, hz, map_neg, map_one])
  have h_norm_sup_attained : ∀ k l, k ≠ l → S.w d (a k) = norm_sup (S.w d) a ∨ S.w d (a l) = norm_sup (S.w d) a := by
    have e1 := hG (0, false)
    have e2 := hG (1, false)
    have ratio_bilinear_derivation_difference := hG (2, false)
    have bounded_rational_projection_from_linear_map := hG (0, true)
    have bounded_height_and_index_main_implication := hG (1, true)
    have nonzero_weight_existence_main_implication_chains_2 := hG (2, true)
    simp [permuted_b, conditional_swap, flat_case_split, swap_last_two, h_zeta_2] at e1 e2 ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2
    exact pairwise_disjunction_from_pairs (P := fun i => S.w d (a i) = norm_sup (S.w d) a) e1 e2 ratio_bilinear_derivation_difference bounded_rational_projection_from_linear_map bounded_height_and_index_main_implication nonzero_weight_existence_main_implication_chains_2
  have cone_satisfaction : ∀ i j, i ≠ j → S.w d (a i) = norm_sup (S.w d) a → S.w d (a j) = norm_sup (S.w d) a →
      pair_sup D S.base_valuation a * norm_sup (S.w d) a ^ 2 ≤ S.w d (pairwise_wronskian D a i j) := by
    intro i j hij hi hj
    have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : S.base_valuation (a i) = norm_sup S.base_valuation a := by
      by_contra h
      exact hsub i h hi
    have hj0 : S.base_valuation (a j) = norm_sup S.base_valuation a := by
      by_contra h
      exact hsub j h hj
    obtain ⟨κ, hκ, hl⟩ := hK.2 i j hij kernel_preservation_bounded_height_polynomials_and_eigenform_exi hj0
    rw [valuation_of_quotient_minus_scalar_eq_product S d a kernel_nonzero_3 i j κ hκ hl, hi, hj, sq]
  have bounded_degree_property_approximation_growth_bounds : ∀ q, pair_sup D S.base_valuation a ≤ cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) := by
    intro q
    obtain ⟨σ, hσ, hwb, intertwining_structured_decomposition_partition_3⟩ := derivation_valuation_permutation_invariance D (S.w d) a z hz q
    have hnA := valuation_profile_permutation_invariance (S.w d) a _ σ hσ hwb
    have hnn : cross_pair_norm D (S.w d) (permuted_b a (algebraMap K F z) q) =
        max (S.w d (pairwise_wronskian D a (σ 0) (σ 1))) (S.w d (pairwise_wronskian D a (σ 2) (σ 3))) / norm_sup (S.w d) a ^ 2 := by
      unfold cross_pair_norm
      rw [hnA, intertwining_structured_decomposition_partition_3, intertwining_structured_decomposition_partition_3]
    rw [hnn, le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
    by_cases height_zero_one_bound : S.w d (a (σ 0)) = norm_sup (S.w d) a ∧ S.w d (a (σ 1)) = norm_sup (S.w d) a
    · exact le_trans (cone_satisfaction _ _ (hσ.1.ne (by decide)) height_zero_one_bound.1 height_zero_one_bound.2) (le_max_left _ _)
    · have hx : ∃ x, ¬ S.w d (a x) = norm_sup (S.w d) a ∧ x ≠ σ 2 ∧ x ≠ σ 3 := by
        by_cases h0 : S.w d (a (σ 0)) = norm_sup (S.w d) a
        · exact ⟨σ 1, fun h => height_zero_one_bound ⟨h0, h⟩, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
        · exact ⟨σ 0, h0, hσ.1.ne (by decide), hσ.1.ne (by decide)⟩
      obtain ⟨x, hx, hx2, hx3⟩ := hx
      have h2 := (h_norm_sup_attained x (σ 2) hx2).resolve_left hx
      have h3 := (h_norm_sup_attained x (σ 3) hx3).resolve_left hx
      exact le_trans (cone_satisfaction _ _ (hσ.1.ne (by decide)) h2 h3) (le_max_right _ _)
  have h : ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q) := ⟨q0, r_nonneg⟩
  have hq := h.choose_spec
  set b := permuted_b a (algebraMap K F z) h.choose with b_def_3
  have hxi : case_split_max_value D (S.w d) (S.δ d) a (algebraMap K F z) = def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b := by
    unfold case_split_max_value
    rw [dif_pos h]
  unfold def_valuation_family_main_theorem_9 at hq
  rw [if_neg (hF d h.choose)] at hq
  have hlt : cross_pair_norm D (S.w d) b < pair_sup D (S.w d) b := hq.2.2.1
  have hz2 : (cross_pair_norm D (S.w d) b * pair_sup D (S.w d) b) ^ 2 ≤ def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b := by
    unfold def_valuation_family_main_theorem_10
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : def_valuation_family_main_theorem_10 D (S.w d) (S.δ d) b ≤ pair_sup D S.base_valuation a ^ 4 := by
    rw [← hxi, ← hB]
    exact ht.1.2.2.2 d
  have hk := bounded_degree_property_approximation_growth_bounds h.choose
  have hpos : 0 < pair_sup D S.base_valuation a := zero_lt_iff.mpr h_pow_pos_2
  have hm : pair_sup D S.base_valuation a * pair_sup D S.base_valuation a < cross_pair_norm D (S.w d) b * pair_sup D (S.w d) b :=
    calc pair_sup D S.base_valuation a * pair_sup D S.base_valuation a ≤ cross_pair_norm D (S.w d) b * pair_sup D S.base_valuation a :=
          mul_le_mul_of_nonneg_right hk zero_le
      _ < cross_pair_norm D (S.w d) b * pair_sup D (S.w d) b :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hk hlt) (lt_of_lt_of_le hpos hk)
  have exponential_inverse_for_level_two := pow_lt_pow_left₀ hm zero_le (n := 2) (by norm_num)
  rw [← sq, ← pow_mul] at exponential_inverse_for_level_two
  exact absurd (lt_of_lt_of_le exponential_inverse_for_level_two (le_trans hz2 homogeneous_poly_eval_bound_galois_valuation_analytic_structure)) (lt_irrefl _)

theorem valuation_function_monotone {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hle : γ ≤ γ') :
    log_cubed_bound γ ≤ log_cubed_bound γ' := by
  have e : γ ≤ γ' ↔ toLex (log_cubed_bound γ, -valuation_int_part γ) ≤ toLex (log_cubed_bound γ', -valuation_int_part γ') := by
    conv_lhs => rw [gamma_decomposition_via_lex h, gamma_decomposition_via_lex h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hle) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem valuation_function_strictly_monotone {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : log_cubed_bound γ < log_cubed_bound γ') :
    γ < γ' :=
  lt_of_not_ge fun hle => absurd (valuation_function_monotone h' h hle) (not_le.mpr hl)

theorem valuation_le_implies_valuation_le {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hle : S.w d g ≤ S.w d h) : S.base_valuation g ≤ S.base_valuation h := by
  have hg0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : log_cubed_bound (S.base_valuation g) ≤ log_cubed_bound (S.base_valuation h) := by
    rw [← S.size d g, ← S.size d h]
    exact valuation_function_monotone ((Valuation.ne_zero_iff _).mpr hg)
      ((Valuation.ne_zero_iff _).mpr hh) hle
  rcases hl.lt_or_eq with hl | hl
  · exact (valuation_function_strictly_monotone hg0 height_bound_with_discriminant_height_and_lattice_definitions hl).le
  · exact (gamma_injective_on_components hg0 height_bound_with_discriminant_height_and_lattice_definitions hl (by rw [S.valuation_int_zero, S.valuation_int_zero])).le

theorem valuation_lt_implies_valuation_lt_gamma_decomposition_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0)
    (hlt : S.base_valuation g < S.base_valuation h) : S.w d g < S.w d h := by
  have hg0 : S.base_valuation g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have height_bound_with_discriminant_height_and_lattice_definitions : S.base_valuation h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  have hl : log_cubed_bound (S.base_valuation g) < log_cubed_bound (S.base_valuation h) := by
    rcases (valuation_function_monotone hg0 height_bound_with_discriminant_height_and_lattice_definitions hlt.le).lt_or_eq with hl | hl
    · exact hl
    · exact absurd (gamma_injective_on_components hg0 height_bound_with_discriminant_height_and_lattice_definitions hl (by rw [S.valuation_int_zero, S.valuation_int_zero])) hlt.ne
  apply valuation_function_strictly_monotone ((Valuation.ne_zero_iff _).mpr hg)
    ((Valuation.ne_zero_iff _).mpr hh)
  rw [S.size d g, S.size d h]
  exact hl

theorem max_valuation_transfer_gamma_decomposition_valuation_comparison {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (d : S.Dir) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (i : Fin 4) (hi : S.w d (a i) = norm_sup (S.w d) a) : S.base_valuation (a i) = norm_sup S.base_valuation a := by
  apply le_antisymm (Finset.le_sup (f := fun k => S.base_valuation (a k)) (Finset.mem_univ i))
  apply Finset.sup_le
  intro k _
  apply valuation_le_implies_valuation_le S d (ha k) (ha i)
  rw [hi]
  exact Finset.le_sup (f := fun k => S.w d (a k)) (Finset.mem_univ k)

theorem max_valuation_attained_by_some_element {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (i j : Fin 4) (h : norm_sup w a ≤ max (w (a i)) (w (a j))) :
    w (a i) = norm_sup w a ∨ w (a j) = norm_sup w a := by
  have hi : w (a i) ≤ norm_sup w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ i)
  have hj : w (a j) ≤ norm_sup w a := Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ j)
  rcases max_choice (w (a i)) (w (a j)) with e | e
  · rw [e] at h
    exact Or.inl (le_antisymm hi h)
  · rw [e] at h
    exact Or.inr (le_antisymm hj h)

theorem max_valuation_bound_by_two_elements {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ≠ 0) (h : ¬ term_qmmesj w a < 1) : norm_sup w a ≤ max (w (a 0)) (w (a 1)) := by
  have hpos : 0 < norm_sup w a :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ha))
      (Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ 0))
  unfold term_qmmesj at h
  rw [div_lt_one₀ hpos] at h
  exact not_lt.mp h

theorem max_valuation_monotone_under_rearrangement {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    norm_sup w a ≤ norm_sup w (swap_last_two a) := by
  apply Finset.sup_le
  intro k _
  have e : a k = swap_last_two a (k + 2) := by fin_cases k <;> rfl
  rw [e]
  exact Finset.le_sup (f := fun k => w (swap_last_two a k)) (Finset.mem_univ _)

theorem square_bound_under_max_valuation_condition {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hK : ∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a → S.base_valuation (a j) = norm_sup S.base_valuation a → ∃ κ : K,
      S.base_valuation (algebraMap K F κ) = pair_sup D S.base_valuation a ∧
      S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - algebraMap K F κ) < pair_sup D S.base_valuation a)
    (d : S.Dir) (i j : Fin 4) (hij : i ≠ j) (hi : S.w d (a i) = norm_sup (S.w d) a)
    (hj : S.w d (a j) = norm_sup (S.w d) a) : X ^ 2 ≤ pair_sup D (S.w d) a ^ 4 := by
  rw [hB]
  apply pow_le_pow_left'
  obtain ⟨κ, hκ, hr⟩ :=
    hK i j hij (max_valuation_transfer_gamma_decomposition_valuation_comparison S d a ha i hi) (max_valuation_transfer_gamma_decomposition_valuation_comparison S d a ha j hj)
  by_cases h_nonneg_expression : algebraMap K F κ = 0
  · rw [← hκ, h_nonneg_expression, map_zero]
    exact zero_le
  have w_vanishes_on_kappa : S.w d (algebraMap K F κ) = S.base_valuation (algebraMap K F κ) :=
    gamma_injective_on_components ((Valuation.ne_zero_iff _).mpr h_nonneg_expression) ((Valuation.ne_zero_iff _).mpr h_nonneg_expression)
      (S.size d _) (by rw [S.const, S.valuation_int_zero])
  have hwr : S.w d (pairwise_wronskian D a i j / (a i * a j)) = S.w d (algebraMap K F κ) := by
    apply Valuation.map_eq_of_sub_lt
    by_cases hz : pairwise_wronskian D a i j / (a i * a j) - algebraMap K F κ = 0
    · rw [hz, map_zero]
      exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h_nonneg_expression)
    · exact valuation_lt_implies_valuation_lt_gamma_decomposition_valuation_comparison S d hz h_nonneg_expression (by rw [hκ]; exact hr)
  have intertwining_structured_decomposition_partition_3 : pairwise_wronskian D a i j = pairwise_wronskian D a i j / (a i * a j) * (a i * a j) :=
    (div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))).symm
  have hN : norm_sup (S.w d) a ≠ 0 := hi ▸ (Valuation.ne_zero_iff _).mpr (ha i)
  rw [← hκ, ← w_vanishes_on_kappa, ← hwr]
  unfold pair_sup
  rw [le_div_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hN))]
  calc S.w d (pairwise_wronskian D a i j / (a i * a j)) * norm_sup (S.w d) a ^ 2 = S.w d (pairwise_wronskian D a i j) := by
        rw [intertwining_structured_decomposition_partition_3, map_mul, map_mul, hi, hj, sq, div_mul_cancel₀ _ (mul_ne_zero (ha i) (ha j))]
    _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (pairwise_wronskian D a q.1 q.2))
        (Finset.mem_univ (i, j))

theorem square_bound_for_all_directions (polynomial_evaluation_main_result : uniform_shift_bound_section_bundle_quotient) (h_module_ext : Choice) (h_cond_2 : choice_nonvanishing) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : complex_structure_derivation_valuation_complex 2 K F D) (a : Fin 4 → F) (z : K) (X : Γ)
    (hz : z ^ 8 = -1) (hs : sub_equiv_inductive D a) (ht : Top S a (algebraMap K F z) X) (ho : main_conjunction_structure D S.base_valuation S.δ0 a (algebraMap K F z) X)
    (hA : ∀ q, ¬ term_qmmesj S.base_valuation (permuted_b a (algebraMap K F z) q) < 1) (hB : X ^ 2 = pair_sup D S.base_valuation a ^ 4)
    (hO : ¬ ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a)
    (hK : (∃ c : K, S.base_valuation (algebraMap K F c) = 1 ∧ S.base_valuation (algebraMap K F c - 1) = 1 ∧
      S.base_valuation (a 0 ^ 4 - a 2 ^ 4) = norm_sup S.base_valuation a ^ 4 ∧
      S.base_valuation ((a 0 ^ 4 - a 1 ^ 4) - algebraMap K F c * (a 0 ^ 4 - a 2 ^ 4)) < norm_sup S.base_valuation a ^ 4) ∧
    (∀ i j, i ≠ j → S.base_valuation (a i) = norm_sup S.base_valuation a → S.base_valuation (a j) = norm_sup S.base_valuation a → ∃ κ : K,
      S.base_valuation (algebraMap K F κ) = pair_sup D S.base_valuation a ∧
      S.base_valuation (pairwise_wronskian D a i j / (a i * a j) - algebraMap K F κ) < pair_sup D S.base_valuation a))
    (hF : ∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1)
    (hG : ∀ d q, ¬ def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) :
    ∀ d, X ^ 2 ≤ pair_sup D (S.w d) a ^ 4 := by
  intro d
  have ha := hs.ne
  have e0 : permuted_b a (algebraMap K F z) (0, false) = a := by simp [permuted_b, conditional_swap, flat_case_split]
  have e1 : permuted_b a (algebraMap K F z) (0, true) = swap_last_two a := by simp [permuted_b, conditional_swap, flat_case_split]
  have height_zero_one_bound := hF d (0, false)
  have h23 := hF d (0, true)
  rw [e0] at height_zero_one_bound
  rw [e1] at h23
  have h_bound_35 := max_valuation_attained_by_some_element (S.w d) a 0 1 (max_valuation_bound_by_two_elements (S.w d) a (ha 0) height_zero_one_bound)
  have weight_triangle_bound : S.w d (a 2) = norm_sup (S.w d) a ∨ S.w d (a 3) = norm_sup (S.w d) a := by
    apply max_valuation_attained_by_some_element (S.w d) a 2 3
    exact le_trans (max_valuation_monotone_under_rearrangement (S.w d) a)
      (max_valuation_bound_by_two_elements (S.w d) (swap_last_two a) (ha 2) h23)
  have st := square_bound_under_max_valuation_condition S a X ha hB hK.2 d
  rcases h_bound_35 with h0 | h0 <;> rcases weight_triangle_bound with h2 | h2
  · exact st 0 2 (by decide) h0 h2
  · exact st 0 3 (by decide) h0 h2
  · exact st 1 2 (by decide) h0 h2
  · exact st 1 3 (by decide) h0 h2

end gamma_decomposition_valuation_comparison

theorem gamma_decomposition_valuation_comparison : valuation_family_structure choice_top_preservation := by
  intro polynomial_evaluation_main_result h_module_ext h_cond_2 K F _ _ _ _ _ D S a z X hz hs ht ho
  have hA := gamma_decomposition_valuation_comparison.no_small_valuation_of_transformed polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho
  have hB := gamma_decomposition_valuation_comparison.X_squared_equals_fourth_power polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA
  have key : (∀ d q, ¬ term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1) ∧
      (∀ d, ¬ ∃ q, def_valuation_family_main_theorem_9 D (S.w d) (S.δ d) (permuted_b a (algebraMap K F z) q)) ∧
      ∀ d, X ^ 2 ≤ pair_sup D (S.w d) a ^ 4 := by
    by_cases hO : ∀ i j, S.base_valuation (a i - a j) < norm_sup S.base_valuation a
    · have hC := gamma_decomposition_valuation_comparison.no_small_valuation_of_transformed_all_directions polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO
      have hD := gamma_decomposition_valuation_comparison.valuation_direction_bound polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hC
      exact ⟨hC, fun d ⟨q, hq⟩ => (hD d).1 q hq, fun d => (hD d).2⟩
    · have hK := gamma_decomposition_valuation_comparison.existence_of_approximating_constants polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO
      have hF := gamma_decomposition_valuation_comparison.derivation_valuation_preservation_gamma_decomposition_valuation_comparison polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hO hK.1
      have hG := gamma_decomposition_valuation_comparison.no_vanishing_under_root_of_unity polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hK hF
      have hH := gamma_decomposition_valuation_comparison.square_bound_for_all_directions polynomial_evaluation_main_result h_module_ext h_cond_2 D S a z X hz hs ht ho hA hB hO hK hF hG
      exact ⟨hF, fun d ⟨q, hq⟩ => hG d q hq, hH⟩
  intro d
  refine gamma_decomposition_valuation_comparison.combine_hypotheses_gives_main S a _ X ht key.2.1 (fun d => ?_) d
  have h2 : ¬ ∃ q, term_qmmesj (S.w d) (permuted_b a (algebraMap K F z) q) < 1 := fun ⟨q, hq⟩ => key.1 d q hq
  unfold case_split_max_value
  rw [dif_neg (key.2.1 d), dif_neg h2]
  exact le_trans (key.2.2 d) (pow_le_pow_left' (le_max_left _ _) 4)

end bounded_height_framework.valuation_family_main_theorem
