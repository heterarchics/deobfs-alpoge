module

public import Proofs.coprime_polynomial_invariants

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds

section integral_reduction_criterion
variable {k : Type} [Field k] {a : OnePoint k → ℕ} {N : Finset (OnePoint k)} {f g f' g' : k[X]}

theorem even_nat_double_half_eq_self {ι : Type} {a : ι → ℕ} (ha : ∀ v, Even (a v)) : (fun v => 2 * (a v / 2)) = a :=
  funext fun v => Nat.two_mul_div_two_of_even (ha v)

theorem resultant_bounded_by_even_exponent (ha : ∀ v, Even (a v)) (N : Finset (OnePoint k)) :
    ∃ G : ℕ, ∀ f g : k[X], IsCoprime f g → global_weighted_sum a N f g = 2 * G ∨ global_weighted_sum a N f g ≤ -(2 * G) := by
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := existence_bounded_polynomial_pair (fun v => a v / 2) N id id (Set.injOn_id _)
  refine ⟨G, fun f g hfg => ?_⟩
  have key := coprime_pair_invariant_bound (Set.injOn_id _) hG h h' hd hfg
  rw [even_nat_double_half_eq_self ha] at key
  by_cases e : f * y = g * x
  · exact Or.inl (key.1 e)
  · exact Or.inr (key.2 e)

theorem nonneg_under_condition_resultant_weighted_sum_bounds_2 (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) : 0 ≤ global_weighted_sum a N f g := by
  obtain ⟨f₀, g₀, h₀, h0⟩ := nonneg_invariant_for_even_multiplicity a ha N
  exact h0.trans (h.2 f₀ g₀ h₀.1)

theorem positive_resultant_implies_condition (ha : ∀ v, Even (a v)) (h : IsCoprime f g) (hp : 0 < global_weighted_sum a N f g) : optimal_coprime_pair a N f g := by
  obtain ⟨G, hG⟩ := resultant_bounded_by_even_exponent ha N
  refine ⟨h, fun f' g' h' => ?_⟩
  have h1 := hG f g h
  have h2 := hG f' g' h'
  omega

theorem resultant_equality_or_sign_bound (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) (h' : IsCoprime f' g') :
    reduce_modulo_place f g = reduce_modulo_place f' g' ∨ global_weighted_sum a N f' g' ≤ -global_weighted_sum a N f g := by
  obtain ⟨G, hG⟩ := resultant_bounded_by_even_exponent ha N
  have h0 := nonneg_under_condition_resultant_weighted_sum_bounds_2 ha h
  have h1 := hG f g h.1
  have h2 := hG f' g' h'
  have h3 := h.2 f' g' h'
  by_cases hp : 0 < global_weighted_sum a N f' g'
  · exact Or.inl (invariant_well_defined_on_ratios h.1 h' (positive_invariant_uniqueness ha h.1 h' (by omega) hp))
  · right
    omega

theorem resultant_equality_under_positive_condition (ha : ∀ v, Even (a v)) (h : optimal_coprime_pair a N f g) (h' : IsCoprime f' g')
    (hp : 0 < global_weighted_sum a N f' g') : reduce_modulo_place f g = reduce_modulo_place f' g' := by
  have h0 := nonneg_under_condition_resultant_weighted_sum_bounds_2 ha h
  exact (resultant_equality_or_sign_bound ha h h').resolve_right (by omega)

def sup_resultant_value (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) : ℤ :=
  sSup {x | ∃ f g : k[X], IsCoprime f g ∧ global_weighted_sum a N f g = x}

theorem sup_resultant_attained (h : optimal_coprime_pair a N f g) : sup_resultant_value a N = global_weighted_sum a N f g := by
  refine IsGreatest.csSup_eq ⟨⟨f, g, h.1, rfl⟩, ?_⟩
  rintro _ ⟨f', g', h', rfl⟩
  exact h.2 f' g' h'

theorem sup_resultant_lipschitz_in_exponents {a' : OnePoint k → ℕ} (ha : ∀ v, Even (a v)) (ha' : ∀ v, Even (a' v)) :
    |sup_resultant_value a N - sup_resultant_value a' N| ≤ ∑ v ∈ N, |(a v : ℤ) - a' v| := by
  obtain ⟨f, g, h, -⟩ := nonneg_invariant_for_even_multiplicity a ha N
  obtain ⟨f', g', h', -⟩ := nonneg_invariant_for_even_multiplicity a' ha' N
  have h1 := abs_le.1 (invariant_lipschitz_in_multiplicity a a' N f g)
  have h2 := abs_le.1 (invariant_lipschitz_in_multiplicity a a' N f' g')
  have h3 := h.2 f' g' h'.1
  have h4 := h'.2 f g h.1
  rw [sup_resultant_attained h, sup_resultant_attained h', abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem resultant_upper_bound_by_exponent_sum (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    global_weighted_sum a N f g ≤ ∑ v ∈ N, (a v : ℤ) := by
  have h : ∑ v ∈ N, local_contribution (a v) (id v) (id v) f g ≤ ∑ v ∈ N, (a v : ℤ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    unfold local_contribution
    split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  unfold global_weighted_sum approx_error
  omega
end integral_reduction_criterion

section Expand
variable {k : Type} [Field k]

theorem resultant_expand_scales_by_q (q : ℕ) (f g : k[X]) : max_nat_degree (expand k q f) (expand k q g) = q * max_nat_degree f g := by
  simp only [max_nat_degree, natDegree_expand, mul_comm _ q, mul_max]

theorem resultant_commutes_with_expand (q : ℕ) (l : OnePoint k) (f g : k[X]) :
    linear_combination_at_point l (expand k q f) (expand k q g) = expand k q (linear_combination_at_point l f g) := by
  induction l using OnePoint.rec with
  | infty => rfl
  | coe v => simp [linear_combination_at_point]

theorem root_mul_pow (v : k) (q : k[X]) {n : ℕ} (hn : n ≠ 0) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  classical
  by_cases hq : q = 0
  · simp [hq, hn]
  rw [← count_roots, roots_pow, Multiset.count_nsmul, count_roots]

variable {p : ℕ} [Fact p.Prime]

theorem one_point_dim_expand_mul (b : OnePoint (ZMod p)) (D : ℕ) (q : (ZMod p)[X]) :
    local_deficiency b (p * D) (expand _ p q) = p * local_deficiency b D q := by
  induction b using OnePoint.rec with
  | infty => simp [local_deficiency, natDegree_expand, Nat.mul_sub, mul_comm p q.natDegree]
  | coe v =>
    change rootMultiplicity v _ = p * rootMultiplicity v q
    rw [ZMod.expand_card, root_mul_pow v q (Fact.out : p.Prime).ne_zero]

theorem one_point_witt_expand_mul (a : ℕ) (b l : OnePoint (ZMod p)) (f g : (ZMod p)[X]) :
    local_contribution (p * a) b l (expand _ p f) (expand _ p g) = p * local_contribution a b l f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  unfold local_contribution
  rw [resultant_commutes_with_expand, resultant_expand_scales_by_q, one_point_dim_expand_mul]
  simp only [expand_eq_zero hp]
  split_ifs
  · push_cast
    rfl
  · rw [mul_min_of_nonneg _ _ (Int.natCast_nonneg p)]
    push_cast
    congr 1
    ring

theorem one_point_sum_expand_mul (a : OnePoint (ZMod p) → ℕ) (N : Finset (OnePoint (ZMod p))) (f g : (ZMod p)[X]) :
    global_weighted_sum (fun v => p * a v) N (expand _ p f) (expand _ p g) = p * global_weighted_sum a N f g := by
  simp only [global_weighted_sum, approx_error, one_point_witt_expand_mul, resultant_expand_scales_by_q, mul_sub, Finset.mul_sum]
  push_cast
  ring

theorem one_point_resultant_expand_invariant (f g : (ZMod p)[X]) : reduce_modulo_place (expand _ p f) (expand _ p g) = reduce_modulo_place f g := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  funext s
  induction s using OnePoint.rec with
  | infty => simp [reduce_modulo_place, resultant_expand_scales_by_q, coeff_expand_mul' hp]
  | coe v => simp [reduce_modulo_place, expand_eval, ZMod.pow_card]

theorem one_point_condition_expand_preserved {ι : Type} {n : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint (ZMod p)} {D : ℕ}
    {x y : (ZMod p)[X]} (h : bounded_with_local_conditions n N b l D x y) :
    bounded_with_local_conditions (fun v => p * n v) N b l (p * D) (expand _ p x) (expand _ p y) := by
  obtain ⟨hx, hy, h⟩ := h
  refine ⟨?_, ?_, fun v boolean_component_weight => ?_⟩
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hx
  · rw [natDegree_expand, mul_comm]
    exact Nat.mul_le_mul_left p hy
  · rw [resultant_commutes_with_expand, one_point_dim_expand_mul]
    rcases h v boolean_component_weight with h | h
    · left
      rw [h, map_zero]
    · right
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left p h

theorem one_point_discriminant_expand {ι : Type} (n : ι → ℕ) (N : Finset ι) (b : ι → OnePoint (ZMod p)) :
    product_of_local_factors_probabilistic_independence_bounds (fun v => p * n v) N b = expand _ p (product_of_local_factors_probabilistic_independence_bounds n N b) := by
  rw [ZMod.expand_card, product_of_local_factors_probabilistic_independence_bounds, product_of_local_factors_probabilistic_independence_bounds, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  induction b v using OnePoint.rec with
  | infty => simp
  | coe c =>
    simp only [OnePoint.elim_some, ← pow_mul]
    congr 1
    ring

theorem one_point_even_condition_expand {a : OnePoint (ZMod p) → ℕ} (ha : ∀ v, Even (a v)) {N : Finset (OnePoint (ZMod p))}
    {f g : (ZMod p)[X]} (h : optimal_coprime_pair a N f g) : optimal_coprime_pair (fun v => p * a v) N (expand _ p f) (expand _ p g) := by
  have hp : (0 : ℤ) < p := Int.natCast_pos.2 (Fact.out : p.Prime).pos
  have hfg : IsCoprime (expand _ p f) (expand _ p g) := h.1.map (expand (ZMod p) p).toRingHom
  rcases (nonneg_under_condition_resultant_weighted_sum_bounds_2 ha h).lt_or_eq with h0 | h0
  · refine positive_resultant_implies_condition (fun v => (ha v).mul_left p) hfg ?_
    rw [one_point_sum_expand_mul]
    exact mul_pos hp h0
  refine ⟨hfg, fun f' g' h' => ?_⟩
  rw [one_point_sum_expand_mul, ← h0, mul_zero]
  obtain ⟨G, x, y, x', y', hG, hs, hs', hd⟩ := existence_bounded_polynomial_pair (fun v => a v / 2) N id id (Set.injOn_id _)
  have h_min_spec : G = 0 := by
    have key := coprime_pair_invariant_bound (Set.injOn_id _) hG hs hs' hd h.1
    rw [even_nat_double_half_eq_self ha] at key
    unfold global_weighted_sum at h0
    by_cases e : f * y = g * x
    · have := key.1 e
      omega
    · have := key.2 e
      omega
  subst h_min_spec
  have he := one_point_condition_expand_preserved hs
  have coroot_commutes_with_other_e := one_point_condition_expand_preserved hs'
  simp only [Nat.sub_zero, Nat.add_zero, Finset.mul_sum] at he coroot_commutes_with_other_e
  have hd' : expand _ p x * expand _ p y' - expand _ p y * expand _ p x' =
      product_of_local_factors_probabilistic_independence_bounds (fun v => p * (a v / 2)) N id := by
    rw [one_point_discriminant_expand, ← hd, map_sub, map_mul, map_mul]
  have key := coprime_pair_invariant_bound (G := 0) (Set.injOn_id _) (Nat.zero_le _) he coroot_commutes_with_other_e hd' h'
  have main_implication_one_holds_number_theoretic_transfer : (fun v => 2 * (p * (a v / 2))) = fun v => p * a v := funext fun v => by
    rw [mul_left_comm, Nat.two_mul_div_two_of_even (ha v)]
  rw [main_implication_one_holds_number_theoretic_transfer] at key
  by_cases e : f' * expand _ p y = g' * expand _ p x
  · exact (key.1 e).le.trans (by simp)
  · exact (key.2 e).trans (by simp)
end Expand

end entropy_decomposition_determinant.probabilistic_independence_bounds.resultant_weighted_sum_bounds
