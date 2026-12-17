module
public import Proofs.frobenius_weight_limit
public import Proofs.partial_fraction_scaling

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace additive_combinatorics_sieve.frobenius_energy_measure
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds

section Field
variable {k : Type} [Field k]

theorem coprime_resultant_valuation_trivial {f g : k[X]} (h : IsCoprime f g) {v : OnePoint k}
    (boolean_component_weight : linear_combination_at_point v f g = 0 ∨ boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) ≠ 0) : reduce_modulo_place f g v = v := by
  induction v using OnePoint.rec with
  | infty =>
    have hf : f.coeff (max_nat_degree f g) = 0 := by
      rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
      · simp only [frobenius_polynomial_weights.one_point_transform_at_infinity] at boolean_component_weight
        simp [boolean_component_weight]
      · simp only [frobenius_polynomial_weights.one_point_transform_at_infinity, frobenius_polynomial_weights.degree_at_infinity] at boolean_component_weight
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    simp [reduce_modulo_place, slope_to_one_point, hf]
  | coe v =>
    have bounded_integral_power_and_root : g.eval v - v * f.eval v = 0 := by
      rcases boolean_component_weight with boolean_component_weight | boolean_component_weight
      · simp only [frobenius_polynomial_weights.one_point_transform_at_finite] at boolean_component_weight
        have := congrArg (Polynomial.eval v) boolean_component_weight
        simpa using this
      · simp only [frobenius_polynomial_weights.one_point_transform_at_finite, frobenius_polynomial_weights.eq_root_multiplicity] at boolean_component_weight
        have hr := (rootMultiplicity_pos'.mp (Nat.pos_of_ne_zero boolean_component_weight)).2
        simpa [IsRoot] using hr
    have hf : f.eval v ≠ 0 := by
      intro rational_in_zmultiples_implies_zero
      have hg0 : g.eval v = 0 := by rw [rational_in_zmultiples_implies_zero, mul_zero, sub_zero] at bounded_integral_power_and_root; exact bounded_integral_power_and_root
      obtain ⟨u, w, huw⟩ := h
      have := congrArg (Polynomial.eval v) huw
      simp [rational_in_zmultiples_implies_zero, hg0] at this
    have hg : g.eval v = v * f.eval v := sub_eq_zero.mp bounded_integral_power_and_root
    have hl : reduce_modulo_place f g (v : OnePoint k) = slope_to_one_point (f.eval v) (g.eval v) := rfl
    rw [hl, slope_to_one_point, if_neg hf, hg, mul_div_assoc, div_self hf, mul_one]

theorem coprime_resultant_valuation_nontrivial {f g : k[X]} (h : IsCoprime f g) (a : ℕ) {v : OnePoint k}
    (boolean_component_weight : reduce_modulo_place f g v ≠ v) : local_contribution a v v f g = -(a : ℤ) := by
  have h0 : linear_combination_at_point v f g ≠ 0 := fun h0 => boolean_component_weight (coprime_resultant_valuation_trivial h (Or.inl h0))
  have h1 : boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) = 0 := by
    by_contra h1
    exact boolean_component_weight (coprime_resultant_valuation_trivial h (Or.inr h1))
  rw [frobenius_polynomial_weights.local_contribution_formula_frobenius_polynomial_weights_3 a v v h0, h1]
  omega

open Classical in
theorem coprime_weighted_sum_bound (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) :
    global_weighted_sum a N f g ≤ ∑ v ∈ N with reduce_modulo_place f g v = v, (a v : ℤ) - ∑ v ∈ N with reduce_modulo_place f g v ≠ v, (a v : ℤ) -
      2 * max_nat_degree f g := by
  unfold global_weighted_sum approx_error
  rw [← Finset.sum_filter_add_sum_filter_not N (fun v => reduce_modulo_place f g v = v)]
  have h1 : ∑ v ∈ N with reduce_modulo_place f g v = v, local_contribution (a v) (id v) (id v) f g ≤
      ∑ v ∈ N with reduce_modulo_place f g v = v, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => frobenius_polynomial_weights.local_contribution_le_a _ _ _ _ _
  have h2 : ∑ v ∈ N with ¬ reduce_modulo_place f g v = v, local_contribution (a v) (id v) (id v) f g =
      ∑ v ∈ N with ¬ reduce_modulo_place f g v = v, -(a v : ℤ) :=
    Finset.sum_congr rfl fun v boolean_component_weight => coprime_resultant_valuation_nontrivial h (a v) (Finset.mem_filter.mp boolean_component_weight).2
  rw [h2, Finset.sum_neg_distrib]
  linarith

open Classical in
theorem fixed_point_card_bound (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hX : g ≠ f * X) :
    (N.filter fun v => reduce_modulo_place f g v = v).card ≤ max_nat_degree f g + 1 := by
  set D := max_nat_degree f g with hd_def
  set q := g - f * X with hq
  have zero_character_bounded_denominator : q ≠ 0 := sub_ne_zero.mpr hX
  have nat_degree_eq_d := frobenius_polynomial_weights.natDegree_le_fst f g
  have h_g_d_bound := frobenius_polynomial_weights.natDegree_le_snd f g
  have hcoeff : ∀ M, D ≤ M → q.coeff (M + 1) = - f.coeff M := by
    intro M hM
    rw [hq, coeff_sub, coeff_mul_X, coeff_eq_zero_of_natDegree_lt (by omega : g.natDegree < M + 1), zero_sub]
  have hq_remaining : q.natDegree ≤ D + 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
    rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
  have house_one_le_one_house_function_and_theta_polynomials : ∀ v ∈ N.filter fun v => reduce_modulo_place f g v = v, 1 ≤ boundary_weight_probabilistic_independence_bounds v (D + 1) q := by
    intro v boolean_component_weight
    have hfix := (Finset.mem_filter.mp boolean_component_weight).2
    induction v using OnePoint.rec with
    | infty =>
      have hf : f.coeff D = 0 := by
        by_contra hf
        have hl : reduce_modulo_place f g OnePoint.infty = slope_to_one_point (f.coeff D) (g.coeff D) := rfl
        rw [hl, slope_to_one_point, if_neg hf] at hfix
        exact OnePoint.coe_ne_infty _ hfix
      have h_nat_degree_le : q.natDegree ≤ D := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro M hM
        obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        rcases Nat.eq_or_lt_of_le (by omega : D ≤ M) with h_det_eq_d | h_det_eq_d
        · rw [hcoeff M (by omega), ← h_det_eq_d, hf, neg_zero]
        · rw [hcoeff M (by omega), coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < M), neg_zero]
      rw [frobenius_polynomial_weights.degree_at_infinity]
      omega
    | coe v =>
      have hl : reduce_modulo_place f g (v : OnePoint k) = slope_to_one_point (f.eval v) (g.eval v) := rfl
      have hf : f.eval v ≠ 0 := by
        intro rational_in_zmultiples_implies_zero
        rw [hl, slope_to_one_point, if_pos rational_in_zmultiples_implies_zero] at hfix
        exact OnePoint.coe_ne_infty _ hfix.symm
      rw [hl, slope_to_one_point, if_neg hf, OnePoint.coe_eq_coe] at hfix
      have hg : g.eval v = v * f.eval v := (div_eq_iff hf).mp hfix
      rw [frobenius_polynomial_weights.eq_root_multiplicity]
      apply Nat.one_le_iff_ne_zero.mpr
      apply Nat.pos_iff_ne_zero.mp
      apply (rootMultiplicity_pos zero_character_bounded_denominator).mpr
      simp [hq, IsRoot, hg, mul_comm]
  calc (N.filter fun v => reduce_modulo_place f g v = v).card
      = ∑ v ∈ N.filter (fun v => reduce_modulo_place f g v = v), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ v ∈ N.filter (fun v => reduce_modulo_place f g v = v), boundary_weight_probabilistic_independence_bounds v (D + 1) q := Finset.sum_le_sum house_one_le_one_house_function_and_theta_polynomials
    _ ≤ D + 1 := frobenius_polynomial_weights.sum_le_degree zero_character_bounded_denominator hq_remaining _

theorem zero_invariant_implies_not_fx {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g = 0) : g ≠ f * X := by
  rintro rfl
  have h1 : IsCoprime f (f * X ^ 1) := by rwa [pow_one]
  have := frobenius_polynomial_weights.resultant_f_times_x_pow_n h1
  rw [pow_one] at this
  omega

end Field

section Frobenius
variable {p : ℕ} [Fact p.Prime]

private theorem frobenius_iterate_as_expand (f : (ZMod p)[X]) (i : ℕ) : f ^ p ^ i = expand (ZMod p) (p ^ i) f := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, pow_mul, ih, ← ZMod.expand_card, ← expand_mul, mul_comm]

private theorem map_invariant_frobenius_power (f g : (ZMod p)[X]) (i : ℕ) : reduce_modulo_place (f ^ p ^ i) (g ^ p ^ i) = reduce_modulo_place f g := by
  rw [frobenius_iterate_as_expand, frobenius_iterate_as_expand, resultant_weighted_sum_bounds.expand_invariant]

private theorem nonzero_wronskian_lower_bound {f g : (ZMod p)[X]} (hW : wronskian f g ≠ 0) : 1 ≤ max_nat_degree f g := by
  have := frobenius_polynomial_weights.wronskian_degree_bound_frobenius_polynomial_weights_3 hW
  omega

theorem frobenius_decomposition {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) :
    ∃ (r : ℕ) (f₀ g₀ : (ZMod p)[X]), f = f₀ ^ p ^ r ∧ g = g₀ ^ p ^ r ∧ IsCoprime f₀ g₀ ∧
      wronskian f₀ g₀ ≠ 0 ∧ 1 ≤ max_nat_degree f₀ g₀ ∧ max_nat_degree f g = p ^ r * max_nat_degree f₀ g₀ ∧ reduce_modulo_place f g = reduce_modulo_place f₀ g₀ ∧
      ∀ v, boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) = p ^ r * boundary_weight_probabilistic_independence_bounds v (max_nat_degree f₀ g₀) (linear_combination_at_point v f₀ g₀) := by
  obtain ⟨r, f₀, g₀, rfl, rfl, h₀, hW⟩ := frobenius_polynomial_weights.coprime_factorization_wronskian h hD
  have h1 := nonzero_wronskian_lower_bound hW
  refine ⟨r, f₀, g₀, rfl, rfl, h₀, hW, h1, frobenius_polynomial_weights.resultant_pow_mul _ _ _, map_invariant_frobenius_power _ _ _, ?_⟩
  intro v
  exact frobenius_polynomial_weights.wronskian_discriminant_scaling h₀ (by omega) r v

private theorem nonzero_wronskian_nonzero_local {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0)
    (v : OnePoint (ZMod p)) : linear_combination_at_point v f g ≠ 0 :=
  fun hl => hD (frobenius_polynomial_weights.coprime_resultant_zero_at_vanishing h hl)

theorem frobenius_power_weighted_bound (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) {r : ℕ}
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (hW : wronskian f₀ g₀ ≠ 0) :
    global_weighted_sum a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ((N.card : ℤ) - 2) * p ^ r := by
  have h1 := nonzero_wronskian_lower_bound hW
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have total_coeff_degree := frobenius_polynomial_weights.resultant_pow_mul f₀ g₀ (p ^ r)
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : max_nat_degree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by
    rw [total_coeff_degree]; exact (Nat.mul_pos hpr (by omega)).ne'
  have h_poly_identity := frobenius_polynomial_weights.sum_local_multiplicity_bound hW N
  have log_height_bound : ∀ v ∈ N, local_contribution (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ((p ^ r : ℕ) : ℤ) * (boundary_weight_probabilistic_independence_bounds v (max_nat_degree f₀ g₀) (linear_combination_at_point v f₀ g₀) : ℤ) := by
    intro v _
    simp only [id]
    rw [frobenius_polynomial_weights.local_contribution_formula_frobenius_polynomial_weights_3 _ _ _ (nonzero_wronskian_nonzero_local hFG hD v),
      frobenius_polynomial_weights.wronskian_discriminant_scaling h (by omega) r v]
    push_cast
    rcases le_total (a v : ℤ) ((p : ℤ) ^ r * (boundary_weight_probabilistic_independence_bounds v (max_nat_degree f₀ g₀) (linear_combination_at_point v f₀ g₀) : ℤ)) with hc | hc
    · exact (min_le_left _ _).trans hc
    · exact (min_le_right _ _).trans (by linarith)
  unfold global_weighted_sum approx_error
  have hsum := Finset.sum_le_sum log_height_bound
  rw [← Finset.mul_sum] at hsum
  have h_main_result_5 : (∑ v ∈ N, (boundary_weight_probabilistic_independence_bounds v (max_nat_degree f₀ g₀) (linear_combination_at_point v f₀ g₀) : ℤ)) + 2 ≤ 2 * max_nat_degree f₀ g₀ + N.card := by
    exact_mod_cast h_poly_identity
  rw [total_coeff_degree]
  push_cast at hsum ⊢
  have hp0 : (0 : ℤ) ≤ (p : ℤ) ^ r := by positivity
  nlinarith

theorem frobenius_power_sum_bound (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    (f₀ g₀ : (ZMod p)[X]) :
    global_weighted_sum a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤ ∑ v ∈ N, (a v : ℤ) - 2 * p ^ r * max_nat_degree f₀ g₀ := by
  unfold global_weighted_sum approx_error
  rw [frobenius_polynomial_weights.resultant_pow_mul]
  have := Finset.sum_le_sum fun v (_ : v ∈ N) =>
    frobenius_polynomial_weights.local_contribution_le_a (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r)
  push_cast
  linarith

theorem unit_invariant_min_bound (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (r : ℕ)
    {f₀ g₀ : (ZMod p)[X]} (h : IsCoprime f₀ g₀) (h1 : max_nat_degree f₀ g₀ = 1) :
    global_weighted_sum a N (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      ∑ v ∈ N, min (a v : ℤ) (2 * p ^ r - a v) - 2 * p ^ r := by
  have hFG : IsCoprime (f₀ ^ p ^ r) (g₀ ^ p ^ r) := h.pow
  have total_coeff_degree : max_nat_degree (f₀ ^ p ^ r) (g₀ ^ p ^ r) = p ^ r := by
    rw [frobenius_polynomial_weights.resultant_pow_mul, h1, mul_one]
  have hpr : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
  have hD : max_nat_degree (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≠ 0 := by rw [total_coeff_degree]; exact hpr.ne'
  unfold global_weighted_sum approx_error
  rw [total_coeff_degree]
  push_cast
  have log_height_bound : ∀ v ∈ N, local_contribution (a v) (id v) (id v) (f₀ ^ p ^ r) (g₀ ^ p ^ r) ≤
      min (a v : ℤ) (2 * (p : ℤ) ^ r - a v) := by
    intro v _
    simp only [id]
    rw [frobenius_polynomial_weights.local_contribution_formula_frobenius_polynomial_weights_3 _ _ _ (nonzero_wronskian_nonzero_local hFG hD v)]
    have ho := frobenius_polynomial_weights.valuation_resultant_bound_frobenius_polynomial_weights_3 hFG hD v
    rw [total_coeff_degree] at ho
    have ho' : (boundary_weight_probabilistic_independence_bounds v (p ^ r) (linear_combination_at_point v (f₀ ^ p ^ r) (g₀ ^ p ^ r)) : ℤ) ≤ (p : ℤ) ^ r := by exact_mod_cast ho
    rw [total_coeff_degree]
    exact min_le_min le_rfl (by linarith)
  linarith [Finset.sum_le_sum log_height_bound]

end Frobenius

end additive_combinatorics_sieve.frobenius_energy_measure
