module
public import Proofs.coprime_pair_weighted_sum

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds

section integral_reduction_criterion
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem even_nat_double_half_eq_self {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem coprime_result_bounded_by_G (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → global_weighted_sum a N f g = 2 * G ∨ global_weighted_sum a N f g ≤ -(2 * G) := by
  rw [← even_nat_double_half_eq_self ha]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_polynomial_pair_with_determinant (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have cases := coprime_pair_bound (Set.injOn_id _) hG hs hs' hd hfg
  exact (em (f * y = g * x)).imp cases.1 cases.2

theorem nonneg_under_condition_resultant_weighted_sum_bounds_3 (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) : 0 ≤ global_weighted_sum a N f g := by
  obtain ⟨f₀, g₀, h₀, hp⟩ := exists_coprime_pair_nonneg a ha N
  exact hp.trans (h.2 f₀ g₀ h₀.1)

theorem positive_implies_condition (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < global_weighted_sum a N f g) : optimal_coprime_pair a N f g := by
  obtain ⟨G, hG⟩ := coprime_result_bounded_by_G ha N
  have e := hG f g h
  exact ⟨h, fun f' g' h' => by have := hG f' g' h'; omega⟩

theorem coprime_pair_height_or_weight_inequality (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) (h' : IsCoprime f' g') :
    reduce_modulo_place f g = reduce_modulo_place f' g' ∨ global_weighted_sum a N f' g' ≤ -global_weighted_sum a N f g := by
  by_cases hp' : 0 < global_weighted_sum a N f' g'
  · exact Or.inl (well_defined_on_proportional h.1 h' (positive_implies_proportional ha h.1 h' (hp'.trans_le (h.2 f' g' h')) hp'))
  obtain ⟨G, hG⟩ := coprime_result_bounded_by_G ha N
  have e := hG f g h.1
  have e' := hG f' g' h'
  have := nonneg_under_condition_resultant_weighted_sum_bounds_3 ha h
  right
  omega

theorem coprime_pair_height_equality_positive_weight (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) (h' : IsCoprime f' g')
    (hp : 0 < global_weighted_sum a N f' g') : reduce_modulo_place f g = reduce_modulo_place f' g' :=
  (coprime_pair_height_or_weight_inequality ha h h').resolve_right fun e => by
    have := nonneg_under_condition_resultant_weighted_sum_bounds_3 ha h
    omega

def sup_resultant_value (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ global_weighted_sum a N f g = x}

theorem weight_equals_global_weight (h : optimal_coprime_pair a N f g) : sup_resultant_value a N = global_weighted_sum a N f g := by
  rw [sup_resultant_value]
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem global_weight_lipschitz {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |sup_resultant_value a N - sup_resultant_value a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := exists_coprime_pair_nonneg a ha N
  obtain ⟨f', g', h', -⟩ := exists_coprime_pair_nonneg a' ha' N
  rw [weight_equals_global_weight h, weight_equals_global_weight h', abs_le]
  have l1 := abs_le.1 (lipschitz_in_exponent a a' N f g)
  have choice_q_H_pi_bound := abs_le.1 (lipschitz_in_exponent a a' N f' g')
  constructor <;> linarith [l1.1, l1.2, choice_q_H_pi_bound.1, choice_q_H_pi_bound.2, h.2 f' g' h'.1, h'.2 f g h.1]

theorem pairwise_weight_upper_bound (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    global_weighted_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have hc : ∀ v ∈ N, local_contribution (a v) (id v) (id v) f g ≤ a v := fun v _ => by
    unfold local_contribution
    split_ifs <;> omega
  rw [global_weighted_sum, approx_error]
  linarith [Finset.sum_le_sum hc, Int.natCast_nonneg (max_nat_degree f g)]
end integral_reduction_criterion

section Expand
variable {k : Type} [Field k]

theorem expand_scales (q : ℕ) (f g : k[X]) : max_nat_degree (expand k q f) (expand k q g) = q * max_nat_degree f g := by
  simp only [max_nat_degree, natDegree_expand, mul_comm _ q, Nat.mul_max_mul_left]

theorem expand_commutes (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    linear_combination_at_point l (expand k q f) (expand k q g) = expand k q (linear_combination_at_point l f g) := by
  rcases l with _ | v
  · rfl
  · show expand k q g - C v * expand k q f = expand k q (g - C v * f)
    rw [map_sub, map_mul, expand_C]

theorem root_multiplicity_pow_resultant_weighted_sum_bounds (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [zero_pow hn]
  clear hn
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih, add_one_mul]

variable {p : ℕ} [Fact p.Prime]

theorem expand_scales_modp_resultant_weighted_sum_bounds_2 (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    boundary_weight_probabilistic_independence_bounds b (p * D) (expand _ p q) = p * boundary_weight_probabilistic_independence_bounds b D q := by
  rcases b with _ | c
  · show p * D - (expand _ p q).natDegree = p * (D - q.natDegree)
    rw [natDegree_expand, mul_comm q.natDegree, mul_tsub]
  · show rootMultiplicity c (expand _ p q) = p * rootMultiplicity c q
    rw [ZMod.expand_card, root_multiplicity_pow_resultant_weighted_sum_bounds c q (Fact.out : p.Prime).ne_zero]

theorem expand_scales_modp_resultant_weighted_sum_bounds_3 (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    local_contribution (p * a) b l (expand _ p f) (expand _ p g) = p * local_contribution a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold local_contribution
  rw [expand_commutes, expand_scales, expand_scales_modp_resultant_weighted_sum_bounds_2]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    ring
  · push_cast
    rw [mul_min_of_nonneg _ _ (by positivity)]
    congr 1
    ring

theorem expand_scales_modp_resultant_weighted_sum_bounds_4 (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    global_weighted_sum (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * global_weighted_sum a N f g := by
  simp only [global_weighted_sum, approx_error, expand_scales_modp_resultant_weighted_sum_bounds_3, expand_scales]
  push_cast
  rw [mul_sub, Finset.mul_sum]
  ring

theorem expand_preserves_modp_resultant_weighted_sum_bounds_2 (f g : (ZMod p)[X]) : reduce_modulo_place (expand _ p f) (expand _ p g) = reduce_modulo_place f g := by
  funext s
  simp only [reduce_modulo_place, expand_scales, coeff_expand_mul' (Fact.out : p.Prime).pos, expand_eval, ZMod.pow_card]

theorem expand_preserves_modp_resultant_weighted_sum_bounds_3 {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : admissible_pair_condition n N b l D x y) :
    admissible_pair_condition (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨hx, hy, boolean_component_weight⟩ := h
  refine ⟨?_, ?_, fun v h_weight_cond => ?_⟩
  · rw [natDegree_expand, mul_comm]
    gcongr
  · rw [natDegree_expand, mul_comm]
    gcongr
  rw [expand_commutes, expand_eq_zero hp, expand_scales_modp_resultant_weighted_sum_bounds_2]
  exact (boolean_component_weight v h_weight_cond).imp id fun e => (mul_left_comm 2 p (n v)).trans_le (Nat.mul_le_mul_left p e)

theorem expand_commutes_modp {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    arithmetic_polynomial (fun v => p * n v) N b = expand _ p (arithmetic_polynomial n N b) := by
  rw [ZMod.expand_card, arithmetic_polynomial, arithmetic_polynomial, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rcases b v with _ | c
  · exact (one_pow p).symm
  · show (X - C c) ^ (2 * (p * n v)) = ((X - C c) ^ (2 * n v)) ^ p
    ring

theorem expand_preserves_modp_resultant_weighted_sum_bounds_4 {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : optimal_coprime_pair a N f g) : optimal_coprime_pair (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  obtain ⟨n, rfl⟩ : ∃ n : OnePoint (ZMod p) → ℕ, a = fun v => 2 * n v := ⟨_, (even_nat_double_half_eq_self ha).symm⟩
  have h0 := nonneg_under_condition_resultant_weighted_sum_bounds_3 ha h
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := exists_polynomial_pair_with_determinant n N id id (Set.injOn_id _)
  have hfg := coprime_pair_bound (Set.injOn_id _) hG hs hs' hd h.1
  rw [← global_weighted_sum] at hfg
  have independent_on_Z : 2 * (G : ℤ) ≤ global_weighted_sum (fun v => 2 * n v) N f g := by
    by_cases e : f * y = g * x
    · exact (hfg.1 e).ge
    · linarith [hfg.2 e]
  have hw : (fun v => p * (2 * n v)) = fun v => 2 * (p * n v) := funext fun v => by ring
  have key := expand_scales_modp_resultant_weighted_sum_bounds_4 (fun v => 2 * n v) N f g
  have hs1 := expand_preserves_modp_resultant_weighted_sum_bounds_3 hs
  have pfaffian_as_determinant_of_submatrix := expand_preserves_modp_resultant_weighted_sum_bounds_3 hs'
  rw [mul_tsub, Finset.mul_sum] at hs1
  rw [mul_add, Finset.mul_sum] at pfaffian_as_determinant_of_submatrix
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' = arithmetic_polynomial (fun v => p * n v) N id := by
    rw [expand_commutes_modp, ← hd, map_sub, map_mul, map_mul]
  have hG' : p * G ≤ ∑ v ∈ N, p * n v := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left p hG
  refine ⟨by rw [ZMod.expand_card, ZMod.expand_card]; exact h.1.pow, fun f' g' h' => ?_⟩
  have gp := coprime_pair_bound (Set.injOn_id _) hG' hs1 pfaffian_as_determinant_of_submatrix hd' h'
  rw [← global_weighted_sum] at gp
  rw [hw] at key ⊢
  rw [key]
  have := mul_le_mul_of_nonneg_left independent_on_Z (Int.natCast_nonneg p)
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · push_cast [gp.1 e]
    linarith
  · linarith [gp.2 e, Int.natCast_nonneg (p * G), Int.natCast_mul p G]
end Expand

end entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds
