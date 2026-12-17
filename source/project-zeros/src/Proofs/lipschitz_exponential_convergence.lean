module

public import Proofs.dense_set_exp_log_bounds
public import Proofs.exponential_convergence_rate

@[expose] public section

namespace additive_combinatorics_sieve

open Real MeasureTheory Filter Topology NumberField


theorem subset_sum_approximation {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (valuation_matrix : set_has_positive_density_lower_bound 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (reduce_polynomial_identity_to_S : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + Real.log q) - S t| ≤ C * rexp (-σ * t))
    {η : ℝ} (hη : 0 < η) (eta_le_one : η ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p : ℝ in atTop,
      (∃ p' : ℝ, 2 * p ≤ p' ∧ p' ≤ 2 * p + 1 ∧ |S p' - S p| ≤ K * rexp (-(σ / 4) * p)) ∧
        ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 1 → |S s - S p| ≤ K * rexp (-(σ / 4) * p) + L * η := by
  obtain ⟨B, hB⟩ := dense_set_log_ratio_bound valuation_matrix (by positivity : 0 < 3 * A) hη (by positivity : 0 < σ / 2)
  obtain ⟨C, hC⟩ := reduce_polynomial_identity_to_S B
  obtain ⟨T, hT⟩ := eventually_atTop.1 hC
  set C₀ := max C 0 with hC₀
  have h_c0_nonneg : 0 ≤ C₀ := le_max_right _ _
  refine ⟨2 * C₀, by positivity, ?_⟩
  have h_j_bound_2 : ∀ᶠ p : ℝ in atTop, (p + 2) * rexp (-(σ / 4) * p) ≤ 1 := by
    have hlim := (tendsto_t_exp_neg_at_top (by positivity : 0 < σ / 4)).add
      ((tendsto_exp_neg_at_top (by positivity : 0 < σ / 4)).const_mul 2)
    rw [mul_zero, add_zero] at hlim
    exact (hlim.congr fun p => by ring).eventually (ge_mem_nhds zero_lt_one)
  filter_upwards [hB, h_j_bound_2, eventually_ge_atTop (max T 3)]
    with p ⟨q, hq, q', hq', h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy⟩ aeval_homogeneous_scaling_span_integrality_transcendence hp
  have hpT : T ≤ p := (le_max_left _ _).trans hp
  have hp3 : 3 ≤ p := (le_max_right _ _).trans hp
  have hp0 : 0 < p := by linarith
  set d := Real.log ((q' : ℝ) / q) with hd
  have moller_character_formula : 0 < d := lt_of_lt_of_le (Real.exp_pos _) h5
  have moller_column_decomposition : d ≤ 1 := reduction_coordinate_height_dichotomy.trans eta_le_one
  have zero_character_bounded_denominator : (0 : ℝ) < q := lt_of_lt_of_le (Real.exp_pos _) h1
  have q_ne_zero_6 : (0 : ℝ) < q' := lt_of_lt_of_le (Real.exp_pos _) h3
  have h_q_in_omega_set : d + Real.log q = Real.log q' := by
    rw [hd, Real.log_div q_ne_zero_6.ne' zero_character_bounded_denominator.ne']
    ring
  have p_adic_instances : 3 * A ≤ B := by
    have := Real.exp_le_exp.mp (h1.trans h2)
    nlinarith
  have hB0 : 0 ≤ B := by linarith
  have hadm : ∀ s : ℝ, p ≤ s → s ≤ 3 * p → ∀ r : ℕ, r ∈ 𝒬 → rexp (3 * A * p) ≤ r →
      (r : ℝ) ≤ rexp (B * p) → |S (s + Real.log r) - S s| ≤ C₀ * rexp (-σ * s) := by
    intro s hs1 pfaffian_as_determinant_of_submatrix r hr hr1 norm_inv_two_real_le_one
    have e1 : rexp (A * s) ≤ r := (Real.exp_le_exp.mpr (by nlinarith)).trans hr1
    have e2 : (r : ℝ) ≤ rexp (B * s) := norm_inv_two_real_le_one.trans (Real.exp_le_exp.mpr (by nlinarith))
    exact (hT s (hpT.trans hs1) r hr e1 e2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have house_one_le_one_house_function_and_theta_polynomials : ∀ s : ℝ, p ≤ s → s ≤ 2 * p + 2 →
      |S (s + d) - S s| ≤ 2 * C₀ * rexp (-σ * p) := by
    intro s hs1 pfaffian_as_determinant_of_submatrix
    have a1 := hadm (s + d) (by linarith) (by linarith) q hq h1 h2
    have a2 := hadm s hs1 (by linarith) q' hq' h3 h4
    rw [add_assoc, h_q_in_omega_set] at a1
    have choice_2_aI1_n1_le_k0_2T : C₀ * rexp (-σ * (s + d)) ≤ C₀ * rexp (-σ * p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h_c0_nonneg
    have choice_a_n1_bound : C₀ * rexp (-σ * s) ≤ C₀ * rexp (-σ * p) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) h_c0_nonneg
    calc |S (s + d) - S s| = |(S (s + d) - S (s + Real.log q')) + (S (s + Real.log q') - S s)| := by
          ring_nf
      _ ≤ |S (s + d) - S (s + Real.log q')| + |S (s + Real.log q') - S s| := abs_add_le _ _
      _ = |S (s + Real.log q') - S (s + d)| + |S (s + Real.log q') - S s| := by rw [abs_sub_comm]
      _ ≤ 2 * C₀ * rexp (-σ * p) := by linarith
  have h_result_4 : ∀ j : ℕ, p + j * d ≤ 2 * p + 2 →
      |S (p + j * d) - S p| ≤ j * (2 * C₀ * rexp (-σ * p)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hj' : p + j * d ≤ 2 * p + 2 := by nlinarith
      have hj0 : (0 : ℝ) ≤ j * d := by positivity
      have e := house_one_le_one_house_function_and_theta_polynomials (p + j * d) (by linarith) hj'
      have e' := ih hj'
      rw [show p + j * d + d = p + (j + 1) * d by ring] at e
      calc |S (p + (j + 1) * d) - S p|
          = |(S (p + (j + 1) * d) - S (p + j * d)) + (S (p + j * d) - S p)| := by ring_nf
        _ ≤ |S (p + (j + 1) * d) - S (p + j * d)| + |S (p + j * d) - S p| := abs_add_le _ _
        _ ≤ (j + 1) * (2 * C₀ * rexp (-σ * p)) := by linarith
  have h_inv_d_bound : 1 / d ≤ rexp ((σ / 2) * p) := by
    rw [one_div_le moller_character_formula (Real.exp_pos _), one_div, ← Real.exp_neg]
    rw [show -(σ / 2 * p) = -(σ / 2) * p by ring]
    exact h5
  have h_factorization_6 : ∀ j : ℕ, (j : ℝ) ≤ (p + 2) / d →
      j * (2 * C₀ * rexp (-σ * p)) ≤ 2 * C₀ * rexp (-(σ / 4) * p) := by
    intro j hj
    have exp_nilpotent_intertiner : rexp ((σ / 2) * p) * rexp (-σ * p) =
        rexp (-(σ / 4) * p) * rexp (-(σ / 4) * p) := by
      rw [← Real.exp_add, ← Real.exp_add]
      ring_nf
    calc j * (2 * C₀ * rexp (-σ * p)) ≤ (p + 2) / d * (2 * C₀ * rexp (-σ * p)) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
      _ ≤ (p + 2) * rexp ((σ / 2) * p) * (2 * C₀ * rexp (-σ * p)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_left h_inv_d_bound (by linarith)
      _ = 2 * C₀ * ((p + 2) * rexp (-(σ / 4) * p)) * rexp (-(σ / 4) * p) := by
          linear_combination (2 * C₀ * (p + 2)) * exp_nilpotent_intertiner
      _ ≤ 2 * C₀ * 1 * rexp (-(σ / 4) * p) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left aeval_homogeneous_scaling_span_integrality_transcendence (by positivity))
            (Real.exp_pos _).le
      _ = 2 * C₀ * rexp (-(σ / 4) * p) := by ring
  have h_derivation_kernel : p / d + 1 ≤ (p + 2) / d := by
    rw [add_div, show (2 : ℝ) / d = 2 * (1 / d) by ring]
    have : 1 ≤ 1 / d := by rw [le_div_iff₀ moller_character_formula]; linarith
    linarith
  refine ⟨⟨p + ⌈p / d⌉₊ * d, ?_, ?_, ?_⟩, ?_⟩
  · have := Nat.le_ceil (p / d)
    have : p ≤ ⌈p / d⌉₊ * d := by rwa [div_le_iff₀ moller_character_formula] at this
    linarith
  · have := Nat.ceil_lt_add_one (div_nonneg hp0.le moller_character_formula.le)
    have : (⌈p / d⌉₊ : ℝ) * d < p + d := by
      have h' := mul_lt_mul_of_pos_right this moller_character_formula
      rw [add_mul, div_mul_cancel₀ _ moller_character_formula.ne', one_mul] at h'
      exact h'
    linarith
  · have hlt := Nat.ceil_lt_add_one (div_nonneg hp0.le moller_character_formula.le)
    have hN : (⌈p / d⌉₊ : ℝ) ≤ (p + 2) / d := by linarith
    have h_det_nonzero : (⌈p / d⌉₊ : ℝ) * d ≤ p + 2 := by rwa [le_div_iff₀ moller_character_formula] at hN
    exact (h_result_4 _ (by linarith)).trans (h_factorization_6 _ hN)
  · intro s hs1 pfaffian_as_determinant_of_submatrix
    set j := ⌊(s - p) / d⌋₊ with hj
    have homogeneous_submodule_as_span : 0 ≤ (s - p) / d := div_nonneg (by linarith) moller_character_formula.le
    have hj1 : (j : ℝ) ≤ (s - p) / d := Nat.floor_le homogeneous_submodule_as_span
    have hj2 : (s - p) / d < j + 1 := Nat.lt_floor_add_one _
    have h_j_def : (j : ℝ) * d ≤ s - p := by rwa [le_div_iff₀ moller_character_formula] at hj1
    have h_j_le_d_plus_one : s - p < (j + 1) * d := by rwa [div_lt_iff₀ moller_character_formula] at hj2
    have hj0 : (0 : ℝ) ≤ j * d := by positivity
    have hjc : (j : ℝ) ≤ (p + 2) / d :=
      hj1.trans (div_le_div_of_nonneg_right (by linarith) moller_character_formula.le)
    have w := (h_result_4 j (by linarith)).trans (h_factorization_6 j hjc)
    have hl : dist (S s) (S (p + j * d)) ≤ L * dist s (p + j * d) :=
      hS.dist_le_mul s (Set.mem_Ici.mpr (by linarith)) (p + j * d)
        (Set.mem_Ici.mpr (by linarith))
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ s - (p + j * d))] at hl
    have hl' : L * (s - (p + j * d)) ≤ L * η :=
      mul_le_mul_of_nonneg_left (by nlinarith) L.coe_nonneg
    calc |S s - S p| = |(S s - S (p + j * d)) + (S (p + j * d) - S p)| := by ring_nf
      _ ≤ |S s - S (p + j * d)| + |S (p + j * d) - S p| := abs_add_le _ _
      _ ≤ 2 * C₀ * rexp (-(σ / 4) * p) + L * η := by linarith

theorem lipschitz_converges_exponentially {S : ℝ → ℝ} {L : NNReal} {𝒬 : Set ℕ} {A σ : ℝ}
    (hS : LipschitzOnWith L S (Set.Ici 0)) (valuation_matrix : set_has_positive_density_lower_bound 𝒬) (hA : 0 < A) (hσ : 0 < σ)
    (reduce_polynomial_identity_to_S : ∀ B : ℝ, ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, ∀ q ∈ 𝒬, rexp (A * t) ≤ q →
      (q : ℝ) ≤ rexp (B * t) → |S (t + Real.log q) - S t| ≤ C * rexp (-σ * t)) :
    ∃ ℓ C : ℝ, Tendsto S atTop (𝓝 ℓ) ∧ ∀ᶠ t : ℝ in atTop, |S t - ℓ| ≤ C * rexp (-σ * t) := by
  have h_deriv_bound_5 : CauchySeq S := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    set η := min 1 (ε / (2 * ((L : ℝ) + 1))) with eta_def_3
    have l_pos : (0 : ℝ) ≤ L := L.coe_nonneg
    have h_cc_nonzero : 0 < η := lt_min one_pos (by positivity)
    have eta_le_one : η ≤ 1 := min_le_left _ _
    have hypothesis_ref : (L : ℝ) * η < ε / 2 := by
      have h_eta_witness : η ≤ ε / (2 * ((L : ℝ) + 1)) := min_le_right _ _
      calc (L : ℝ) * η ≤ L * (ε / (2 * ((L : ℝ) + 1))) := mul_le_mul_of_nonneg_left h_eta_witness l_pos
        _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
    obtain ⟨K, hK0, h_bounded_coupling⟩ := subset_sum_approximation hS valuation_matrix hA hσ reduce_polynomial_identity_to_S h_cc_nonzero eta_le_one
    obtain ⟨T, hT⟩ := eventually_atTop.1 h_bounded_coupling
    have hr : ∀ᶠ t : ℝ in atTop, rexp (-(σ / 4) * t) ≤ 1 / 2 ∧
        K * (2 * rexp (-(σ / 4) * t)) < ε / 2 := by
      have h1 := tendsto_exp_neg_at_top (by positivity : 0 < σ / 4)
      have h2 := (h1.const_mul 2).const_mul K
      rw [mul_zero, mul_zero] at h2
      exact (h1.eventually (ge_mem_nhds (by norm_num))).and
        (h2.eventually (gt_mem_nhds (by positivity)))
    obtain ⟨t, ⟨hr1, norm_inv_two_real_le_one⟩, htT⟩ := (hr.and (eventually_ge_atTop (max T 1))).exists
    have h_t_mem_t : T ≤ t := (le_max_left _ _).trans htT
    have height_eq_one_when_in_ring : 1 ≤ t := (le_max_right _ _).trans htT
    set r := rexp (-(σ / 4) * t) with h_def_3
    have hr0 : 0 < r := Real.exp_pos _
    choose! iterate_99 n_le_x_2 h_norm_sq_bound_5 h_not_bounded using fun p (hp : T ≤ p) => (hT p hp).1
    set P : ℕ → ℝ := fun k => iterate_99^[k] t with hP
    have hPs : ∀ k : ℕ, P (k + 1) = iterate_99 (P k) := fun k => Function.iterate_succ_apply' iterate_99 k t
    have eval_homogenized : ∀ k : ℕ, t + k * t ≤ P k := by
      intro k
      induction k with
      | zero => simp [hP]
      | succ k ih =>
        rw [hPs]
        push_cast
        have transition_matrix_existence : (0 : ℝ) ≤ k * t := by positivity
        have := n_le_x_2 (P k) (h_t_mem_t.trans (by linarith))
        linarith
    have h_bound_65 : ∀ k : ℕ, t ≤ P k := fun k => by
      have := eval_homogenized k
      have transition_matrix_existence : (0 : ℝ) ≤ k * t := by positivity
      linarith
    have h_rexp_bound : ∀ k : ℕ, rexp (-(σ / 4) * P k) ≤ r ^ (k + 1) := by
      intro k
      rw [h_def_3, ← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (eval_homogenized k) (by positivity : (0 : ℝ) ≤ σ / 4)
      push_cast
      nlinarith
    have h_sum_bound_22 : ∀ n : ℕ, ∑ j ∈ Finset.range n, r ^ (j + 1) ≤ 2 * r := by
      intro n
      have e := geom_sum_mul r n
      have hsum : ∑ j ∈ Finset.range n, r ^ (j + 1) = r * ∑ j ∈ Finset.range n, r ^ j := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      have h_gram_schmidt_bot : 0 ≤ ∑ j ∈ Finset.range n, r ^ j :=
        Finset.sum_nonneg fun j _ => pow_nonneg hr0.le j
      have hg : (∑ j ∈ Finset.range n, r ^ j) * (1 - r) ≤ 1 := by
        have := pow_nonneg hr0.le n
        linarith
      have hg' : ∑ j ∈ Finset.range n, r ^ j ≤ 2 := by
        nlinarith [mul_nonneg h_gram_schmidt_bot (by linarith : (0 : ℝ) ≤ 1 / 2 - r)]
      rw [hsum]
      nlinarith
    have hinv : ∀ k : ℕ, |S (P k) - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) ∧
        ∀ s : ℝ, t ≤ s → s ≤ P k →
          |S s - S t| ≤ K * ∑ j ∈ Finset.range k, r ^ (j + 1) + L * η := by
      intro k
      induction k with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
        refine ⟨by simp [hP], fun s hs1 pfaffian_as_determinant_of_submatrix => ?_⟩
        have hst : s = t := le_antisymm (by simpa [hP] using pfaffian_as_determinant_of_submatrix) hs1
        rw [hst, sub_self, abs_zero]
        positivity
      | succ k ih =>
        obtain ⟨ih1, ih2⟩ := ih
        have factorial_degree_bound : T ≤ P k := h_t_mem_t.trans (h_bound_65 k)
        obtain ⟨-, h_claim⟩ := hT (P k) factorial_degree_bound
        have q_c0_pow_growth : |S (P (k + 1)) - S (P k)| ≤ K * r ^ (k + 1) := by
          rw [hPs]
          exact (h_not_bounded _ factorial_degree_bound).trans (mul_le_mul_of_nonneg_left (h_rexp_bound k) hK0)
        have hpos : 0 ≤ K * r ^ (k + 1) := by positivity
        rw [Finset.sum_range_succ, mul_add]
        refine ⟨?_, fun s hs1 pfaffian_as_determinant_of_submatrix => ?_⟩
        · calc |S (P (k + 1)) - S t| ≤ |S (P (k + 1)) - S (P k)| + |S (P k) - S t| :=
                abs_sub_le _ _ _
            _ ≤ _ := by linarith
        · rcases le_total s (P k) with hs | hs
          · have := ih2 s hs1 hs
            linarith
          · have h_respects_complexes : s ≤ 2 * P k + 1 := by
              rw [hPs] at pfaffian_as_determinant_of_submatrix
              linarith [h_norm_sq_bound_5 _ factorial_degree_bound]
            have hb := h_claim s hs h_respects_complexes
            have hb' : K * rexp (-(σ / 4) * P k) ≤ K * r ^ (k + 1) :=
              mul_le_mul_of_nonneg_left (h_rexp_bound k) hK0
            calc |S s - S t| ≤ |S s - S (P k)| + |S (P k) - S t| := abs_sub_le _ _ _
              _ ≤ _ := by linarith
    refine ⟨t, fun n hn => ?_⟩
    rw [Real.dist_eq]
    obtain ⟨-, h2⟩ := hinv ⌈n⌉₊
    have h_remaining_assumption : n ≤ P ⌈n⌉₊ := by
      have h3 := eval_homogenized ⌈n⌉₊
      have h4 := Nat.le_ceil n
      have h5 : (0 : ℝ) ≤ ((⌈n⌉₊ : ℕ) : ℝ) * (t - 1) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    have reduction_coordinate_height_dichotomy := h2 n hn h_remaining_assumption
    have h7 := mul_le_mul_of_nonneg_left (h_sum_bound_22 ⌈n⌉₊) hK0
    linarith
  obtain ⟨ℓ, hℓ⟩ := cauchySeq_tendsto_of_complete h_deriv_bound_5
  obtain ⟨B₀, hB₀⟩ := valuation_matrix.dense_set_exp_upper_bound hA
  obtain ⟨C, hC⟩ := reduce_polynomial_identity_to_S B₀
  have h_degree : ∀ᶠ t : ℝ in atTop, ∃ t' ≥ t + 1, |S t' - S t| ≤ C * rexp (-σ * t) := by
    filter_upwards [hB₀, hC, eventually_ge_atTop (1 / A)] with t ⟨q, hq, h1, h2⟩ h_c_le_t ht
    refine ⟨t + Real.log q, ?_, h_c_le_t q hq h1 h2⟩
    have nonvanishing_log_representation : A * t ≤ Real.log q := by
      rw [← Real.log_exp (A * t)]
      exact Real.log_le_log (Real.exp_pos _) h1
    have h_extra_19 : 1 ≤ A * t := by
      rw [div_le_iff₀ hA] at ht
      linarith
    linarith
  obtain ⟨C₁, hC₁⟩ := exponential_convergence_rate hσ one_pos hℓ
    (h_degree.mono fun t ⟨t', ht', h⟩ => ⟨t', ht', (le_abs_self _).trans h⟩)
  obtain ⟨C₂, hC₂⟩ := exponential_convergence_rate (G := fun t => -S t) hσ one_pos hℓ.neg
    (h_degree.mono fun t ⟨t', ht', h⟩ => ⟨t', ht', by
      show -S t' - -S t ≤ _
      rw [abs_sub_comm] at h
      linarith [le_abs_self (S t - S t')]⟩)
  refine ⟨ℓ, |C₁| + |C₂|, hℓ, ?_⟩
  filter_upwards [hC₁, hC₂] with t h1 h2
  have he := (Real.exp_pos (-σ * t)).le
  have e1 : C₁ * rexp (-σ * t) ≤ (|C₁| + |C₂|) * rexp (-σ * t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₁, abs_nonneg C₂]) he
  have e2 : C₂ * rexp (-σ * t) ≤ (|C₁| + |C₂|) * rexp (-σ * t) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₂, abs_nonneg C₁]) he
  rw [abs_le]
  constructor <;> linarith

end additive_combinatorics_sieve
