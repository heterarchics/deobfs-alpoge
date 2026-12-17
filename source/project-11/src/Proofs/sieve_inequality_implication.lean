import Proofs.growth_witness_sieve
import Proofs.scale_bound_inequality
import Proofs.weighted_comb_inequality

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace multivariate_polynomial_homogeneous
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions entropy_decomposition_determinant.measure_minkowski_constructions.growth_sequence_moments normed_smul_metric_space

def main_hypothesis_prop_multivariate_polynomial_homogeneous : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : probabilistic_independence_bounds.combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (l : ℝ),
  𝒥.variance_and_distance_property → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ probabilistic_independence_bounds.hi_embedding η x ≤ l) → 2 * k + 8 ≤ p →
  explicit_root_height_bound (pairing_map 𝒥) (∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η) α γ a k
    (η * (n * ∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def conclusion_prop : Prop := ∀ {A : adelic_structure} {d : entropy_structure A} {n : ℕ} (W : witness_data_multivariate_polynomial_homogeneous d n),
  (∀ P ∈ primes_in_interval_multivariate_polynomial_homogeneous W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → interleave_condition (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    explicit_root_height_bound (W.construct_jacket_instance P) (sum_lo_sq_times W.scale W.witness_sieve_set_construction) α γ a k (W.expr_d_parameterized_by_k_and_s k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.expr_d_parameterized_by_k_and_s k s ∧
      W.expr_d_parameterized_by_k_and_s k s ≤ n * ((nat_ceil_pow W.witness_degree W.scale : ℕ) : ℝ) ^ 2 / (2 * W.witness_log_scale ^ 2)

def implication_hypothesis_to_conclusion : Prop := main_hypothesis_prop_multivariate_polynomial_homogeneous → conclusion_prop

theorem main_hypothesis_holds_multivariate_polynomial_homogeneous_2 : main_hypothesis_prop_multivariate_polynomial_homogeneous := by
  intro n σ _ _ α γ kernel_nonzero a ha k p _ _ W η Λ 𝒥 l hK hη eta_bound hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, top_val_eq, parts⟩ := row_ops_weighted_comb.balanced_decomposition_existence kernel_nonzero ha
  have dep : ∀ (l : Λ) m, tag_of (fun j => row_ops_weighted_comb.lift_to_QD η Λ a (α, l, j)) (m + 1) ≤
      tag_of (fun j => row_ops_weighted_comb.lift_to_QD η Λ a (γ, l, j)) m := fun l m => by
    rw [row_ops_weighted_comb.weighted_eval_l2_norm_factorization, row_ops_weighted_comb.weighted_eval_l2_norm_factorization]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, pairing_map 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (row_ops_weighted_comb.span_single E α γ (reduce_mod_p_measure_minkowski_constructions (N v))) (row_ops_weighted_comb.lift_to_QD η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := row_ops_weighted_comb.decompose_mod_pn_via_val (N v)
    simpa only [one_mul, row_ops_weighted_comb.eq_comb_weighted_eval] using row_ops_weighted_comb.comb_invariant_row_op_equals_single_update hE kernel_nonzero 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := row_ops_weighted_comb.gen_sub_iterate hs
  simp only [label]
  rw [row_ops_weighted_comb.eq_comb_weighted_eval, row_ops_weighted_comb.eq_comb_weighted_eval, row_ops_weighted_comb.comb_invariant_row_op_equals_single_update hE kernel_nonzero 𝒥 hβ hχ dep,
    row_ops_weighted_comb.norm_squared_of_comb_equals_diagonal_bilinear 𝒥 hE, top_val_eq,
    row_ops_weighted_comb.weighted_mean_commutes_with_injective_reindexing hN fun t => 𝒥.comb (row_ops_weighted_comb.span_single E α γ t) (row_ops_weighted_comb.lift_to_QD η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := row_ops_weighted_comb.main_inequality_bound_row_ops_weighted_comb 𝒥 hE kernel_nonzero hK hη eta_bound hl (b := row_ops_weighted_comb.lift_to_QD η Λ b)
    (fun l m => by simp only [row_ops_weighted_comb.distance_p1X_2L, row_ops_weighted_comb.weighted_eval_l2_norm_factorization, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (row_ops_weighted_comb.norm_of_weighted_mean_bounded_by_sum (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      row_ops_weighted_comb.comb_energy_bound 𝒥 (row_ops_weighted_comb.single_row_update_preserves_independence hE kernel_nonzero t) hη eta_bound hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, probabilistic_independence_bounds.lo η x ^ 2 * probabilistic_independence_bounds.eval_option_pl_u η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (row_ops_weighted_comb.nonneg_on_zero_three hη eta_bound)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := row_ops_weighted_comb.inverse_fifth_root_bound (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (row_ops_weighted_comb.card_L_nonneg hη eta_bound hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem prime_near_power_bound {J : ℝ} {P : Nat.Primes} (hP : P ∈ primes_in_interval_multivariate_polynomial_homogeneous J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold primes_in_interval_multivariate_polynomial_homogeneous at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem key_real_inequality_multivariate_polynomial_homogeneous {n k t J lam sum_lo_sq_times m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (h_comp_cond : 0 ≤ sum_lo_sq_times) (h_entropy_bound_2 : sum_lo_sq_times ≤ 2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * sum_lo_sq_times) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * sum_lo_sq_times) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have left_kernel_of_one_minus_eps : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * sum_lo_sq_times) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem hypothesis_implies_conclusion_multivariate_polynomial_homogeneous : implication_hypothesis_to_conclusion := by
  intro twisted_period_cond A d n W
  have hT := W.good_set_exists
  have hη := inv_sq_bounds hT.cubic_growth_dominance
  obtain ⟨𝒥, jacket_instance, -⟩ := hT.construct_jacket_instance
  have hl : ∀ x ∈ W.witness_sieve_set_construction, 0 < x ∧
      probabilistic_independence_bounds.hi_embedding (inv_sq W.scale) x ≤ ((nat_ceil_pow W.witness_degree W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans le_nat_ceil_pow⟩
  refine ⟨fun P hP σ _ _ α γ a k kernel_nonzero ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := prime_near_power_bound hP
    obtain ⟨hK, hζ⟩ := jacket_instance P h₁ h₂
    have key := twisted_period_cond kernel_nonzero a ha k P (A.res P) (inv_sq W.scale) W.witness_sieve_set_construction (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold witness_data_multivariate_polynomial_homogeneous.expr_d_parameterized_by_k_and_s
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.witness_log_scale := W.cubic_growth_dominance.growth_bound.2.1
    have htJ : W.witness_log_scale ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.cubic_growth_dominance.h_growth_bound_4
    obtain ⟨hκ, kappa_comp_x_eq, -, hX⟩ := main_scale_bound_theorem W
    exact key_real_inequality_multivariate_polynomial_homogeneous (t := W.witness_log_scale) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (kappa_comp_x_eq.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end multivariate_polynomial_homogeneous
