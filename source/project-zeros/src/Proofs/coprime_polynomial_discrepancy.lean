module
public import Proofs.limiting_density_stabilization
public import Proofs.frobenius_weight_limit

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

namespace polynomial_discrepancy_bounds

theorem min_reflection_leq_midpoint (a b : ℤ) : min a (2 * b - a) ≤ b := by
  rcases le_total a b with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

section Field

variable {k : Type} [Field k]

theorem upper_bound_on_discrepancy (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    global_weighted_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (max_nat_degree f g : ℤ) := by
  have h : ∑ v ∈ N, local_contribution (a v) v v f g ≤ ∑ v ∈ N, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => local_contribution_le_a (a v) v v f g
  show ∑ v ∈ N, local_contribution (a v) (id v) (id v) f g - 2 * (max_nat_degree f g : ℤ) ≤ _
  exact sub_le_sub_right h _

theorem existence_of_coprime_polynomials_meeting_bound (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], optimal_coprime_pair a N f g := by
  classical
  obtain ⟨m, ⟨f, g, hfg, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ f g : k[X], IsCoprime f g ∧ global_weighted_sum a N f g = z)
      ⟨∑ v ∈ N, (a v : ℤ), by
        rintro z ⟨f, g, -, rfl⟩
        have h1 := upper_bound_on_discrepancy a N f g
        have h2 : (0 : ℤ) ≤ (max_nat_degree f g : ℤ) := by positivity
        linarith⟩
      ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  exact ⟨f, g, hfg, fun f' g' h' => hm _ ⟨f', g', h', rfl⟩⟩

theorem lower_bound_when_invariant_vanishes (a : OnePoint k → ℕ) {N : Finset (OnePoint k)} (hN : N.Nonempty)
    {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g = 0) :
    ∃ v ∈ N, global_weighted_sum a N f g ≤ 2 * (a v : ℤ) - ∑ u ∈ N, (a u : ℤ) := by
  classical
  have kernel_nonzero_2 : ∀ u, linear_combination_at_point u f g ≠ 0 → local_contribution (a u) u u f g ≤ -(a u : ℤ) := by
    intro u hu
    rw [local_contribution_formula_frobenius_polynomial_weights_3 _ _ _ hu]
    have h1 := single_le_degree hu (nat_degree_bound_by_resultant u f g) u
    have h2 : (boundary_weight_probabilistic_independence_bounds u (max_nat_degree f g) (linear_combination_at_point u f g) : ℤ) ≤ 0 := by
      have : boundary_weight_probabilistic_independence_bounds u (max_nat_degree f g) (linear_combination_at_point u f g) = 0 := by omega
      rw [this]; rfl
    exact min_le_of_right_le (by linarith)
  have sieve_nonzero_cond : global_weighted_sum a N f g = ∑ u ∈ N, local_contribution (a u) u u f g := by
    show ∑ u ∈ N, local_contribution (a u) (id u) (id u) f g - 2 * (max_nat_degree f g : ℤ) = _
    rw [hD]; simp
  by_cases hz : ∃ v ∈ N, linear_combination_at_point v f g = 0
  · obtain ⟨v, boolean_component_weight, cons_le_sum_pairs⟩ := hz
    refine ⟨v, boolean_component_weight, ?_⟩
    rw [sieve_nonzero_cond]
    have hs : ∑ u ∈ N, local_contribution (a u) u u f g ≤
        ∑ u ∈ N, ((if u = v then 2 * (a u : ℤ) else 0) - (a u : ℤ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with huv
      · have := local_contribution_le_a (a u) u u f g
        linarith
      · have := kernel_nonzero_2 u fun h0 => huv (coprime_vanishing_point_unique h h0 cons_le_sum_pairs)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos boolean_component_weight] at hs
    exact hs
  · push_neg at hz
    obtain ⟨v, boolean_component_weight⟩ := hN
    refine ⟨v, boolean_component_weight, ?_⟩
    rw [sieve_nonzero_cond]
    have hs : ∑ u ∈ N, local_contribution (a u) u u f g ≤ ∑ u ∈ N, -(a u : ℤ) :=
      Finset.sum_le_sum fun u hu => kernel_nonzero_2 u (hz u hu)
    rw [Finset.sum_neg_distrib] at hs
    have : (0 : ℤ) ≤ a v := Int.natCast_nonneg _
    linarith

end Field

variable {p : ℕ} [Fact p.Prime]

theorem power_of_p_bound_for_three_points (a : OnePoint (ZMod p) → ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) :
    ∃ i : ℕ, global_weighted_sum a N f g ≤ (p : ℤ) ^ i ∧ global_weighted_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (p : ℤ) ^ i := by
  classical
  have hl : ∀ v, linear_combination_at_point v f g ≠ 0 := fun v h0 => hD (coprime_resultant_zero_at_vanishing h h0)
  have sieve_nonzero_cond : global_weighted_sum a N f g = ∑ v ∈ N, min (a v : ℤ) (2 * (boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) : ℤ) - a v) -
      2 * (max_nat_degree f g : ℤ) := by
    show ∑ v ∈ N, local_contribution (a v) (id v) (id v) f g - 2 * (max_nat_degree f g : ℤ) = _
    congr 1
    exact Finset.sum_congr rfl fun v _ => local_contribution_formula_frobenius_polynomial_weights_3 _ _ _ (hl v)
  rw [sieve_nonzero_cond]
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := coprime_factorization_wronskian h hD
  have h_eventually : max_nat_degree f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [resultant_pow_mul, h0, mul_zero]
  refine ⟨i, ?_⟩
  simp_rw [wronskian_discriminant_scaling hc h_eventually i, resultant_pow_mul]
  have h_poly_identity := sum_local_multiplicity_bound hW N
  rw [h3] at h_poly_identity
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset _) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) by simp [hyz]), Finset.sum_singleton] at h_poly_identity ⊢
  push_cast
  have zero_character_bounded_denominator : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize boundary_weight_probabilistic_independence_bounds x (max_nat_degree f₀ g₀) (linear_combination_at_point x f₀ g₀) = o₁ at h_poly_identity ⊢
  generalize boundary_weight_probabilistic_independence_bounds y (max_nat_degree f₀ g₀) (linear_combination_at_point y f₀ g₀) = o₂ at h_poly_identity ⊢
  generalize boundary_weight_probabilistic_independence_bounds z (max_nat_degree f₀ g₀) (linear_combination_at_point z f₀ g₀) = tolerance_epsilon at h_poly_identity ⊢
  generalize max_nat_degree f₀ g₀ = D at h_poly_identity h_eventually ⊢
  generalize (p : ℤ) ^ i = q at zero_character_bounded_denominator ⊢
  have hs : (o₁ : ℤ) + o₂ + tolerance_epsilon ≤ 2 * D + 1 := by omega
  have hD1 : (1 : ℤ) ≤ D := by omega
  have hqs := mul_le_mul_of_nonneg_left hs zero_character_bounded_denominator
  have hq_remaining := mul_le_mul_of_nonneg_left hD1 zero_character_bounded_denominator
  have m₁ := min_reflection_leq_midpoint (a x : ℤ) (q * o₁)
  have m₂ := min_reflection_leq_midpoint (a y : ℤ) (q * o₂)
  have m₃ := min_reflection_leq_midpoint (a z : ℤ) (q * tolerance_epsilon)
  have n₁ := min_le_left (a x : ℤ) (2 * (q * o₁) - a x)
  have n₂ := min_le_left (a y : ℤ) (2 * (q * o₂) - a y)
  have n₃ := min_le_left (a z : ℤ) (2 * (q * tolerance_epsilon) - a z)
  constructor <;> nlinarith

theorem real_valued_discrepancy_bound {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : OnePoint (ZMod p) → ℝ≥0}
    (hsum : ∑ v ∈ N, ω v ≤ 1) (distance_triangle_ineq : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) (e : ℕ) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) : (global_weighted_sum (wt p ω e) N f g : ℝ) ≤ 1 / p * (p : ℝ) ^ e + 6 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have corollary_Q : 0 ≤ 1 / (p : ℝ) * (p : ℝ) ^ e := by positivity
  have h_sum_eq_6 : ∑ v ∈ N, (ω v : ℝ) ≤ 1 := by exact_mod_cast hsum
  have bound_monotone_exponent : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => upper_bound_frobenius_polynomial_weights p (ω v) e
  have hlo : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) + 6 := by
    have hs : ∑ v ∈ N, (p : ℝ) ^ e * (ω v : ℝ) ≤ ∑ v ∈ N, ((wt p ω e v : ℝ) + 2) :=
      Finset.sum_le_sum fun v _ => (lower_bound_frobenius_polynomial_weights p (ω v) e).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hN] at hs
    norm_num at hs
    linarith
  by_cases hD : max_nat_degree f g = 0
  · obtain ⟨v, boolean_component_weight, hle⟩ :=
      lower_bound_when_invariant_vanishes (wt p ω e) (Finset.card_pos.mp (by rw [hN]; norm_num)) h hD
    have h_cast_le : (global_weighted_sum (wt p ω e) N f g : ℝ) ≤ 2 * (wt p ω e v : ℝ) - ∑ u ∈ N, (wt p ω e u : ℝ) := by
      exact_mod_cast hle
    have hv1 : (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ω v := upper_bound_frobenius_polynomial_weights p (ω v) e
    have ht : 2 * (ω v : ℝ) ≤ ∑ u ∈ N, (ω u : ℝ) := by exact_mod_cast distance_triangle_ineq v boolean_component_weight
    have ht' := mul_le_mul_of_nonneg_left ht hpe.le
    linarith
  · obtain ⟨i, h1, h2⟩ := power_of_p_bound_for_three_points (wt p ω e) hN h hD
    have h_one_le_u_div : (global_weighted_sum (wt p ω e) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast h1
    have mul_bound : (global_weighted_sum (wt p ω e) N f g : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ i := by
      exact_mod_cast h2
    rcases lt_or_ge i e with hi | hi
    · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
      have h3 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
      linarith
    · have hpi : (p : ℝ) ^ e ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1 hi
      have h3 := mul_le_mul_of_nonneg_left h_sum_eq_6 hpe.le
      linarith

end polynomial_discrepancy_bounds

open polynomial_discrepancy_bounds

variable {p : ℕ} [Fact p.Prime]

theorem normalized_discrepancy_leq_one_over_p (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    {ω : OnePoint (ZMod p) → ℝ≥0} (hsum : ∑ v ∈ N, ω v ≤ 1) (distance_triangle_ineq : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) :
    (limiting_density N ω : ℝ) ≤ 1 / p := by
  have h_w_lt_one : ∀ e, ∃ f g : (ZMod p)[X], optimal_coprime_pair (wt p ω e) N f g := fun e => existence_of_coprime_polynomials_meeting_bound _ N
  choose f g hfg using h_w_lt_one
  have hlim := (tendsto_weighted_ratio_and_equality N ω f g hfg).1
  have hR : Tendsto (fun e : ℕ => 1 / (p : ℝ) + 6 / (p : ℝ) ^ e) atTop (𝓝 (1 / (p : ℝ))) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (p : ℝ)) atTop (𝓝 (1 / (p : ℝ)))).add
      (geometric_decay_to_zero (p := p) 6)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto' hlim hR fun e => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb := real_valued_discrepancy_bound hN hsum distance_triangle_ineq e (hfg e).1
  rw [div_le_iff₀ hpe, add_mul, div_mul_cancel₀ (6 : ℝ) hpe.ne']
  linarith

end spectral_character_approximation.Filter
