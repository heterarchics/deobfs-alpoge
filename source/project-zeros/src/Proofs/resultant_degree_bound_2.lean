module
public import Proofs.weighted_local_contributions

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

variable {k : Type} [Field k]

@[simp] theorem one_point_transform_at_infinity (f g : k[X]) : linear_combination_at_point OnePoint.infty f g = f := rfl
@[simp] theorem one_point_transform_at_finite (v : k) (f g : k[X]) : linear_combination_at_point (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem degree_at_infinity (D : ℕ) (q : k[X]) : boundary_weight_probabilistic_independence_bounds OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem eq_root_multiplicity (v : k) (D : ℕ) (q : k[X]) :
    boundary_weight_probabilistic_independence_bounds (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem natDegree_le_fst (f g : k[X]) : f.natDegree ≤ max_nat_degree f g := le_max_left _ _
theorem natDegree_le_snd (f g : k[X]) : g.natDegree ≤ max_nat_degree f g := le_max_right _ _

theorem nat_degree_bound_by_resultant (l : OnePoint k) (f g : k[X]) :
    (linear_combination_at_point l f g).natDegree ≤ max_nat_degree f g := by
  cases l with
  | infty => exact natDegree_le_fst f g
  | coe v =>
    exact (natDegree_sub_le _ _).trans
      (max_le (natDegree_le_snd f g)
        ((natDegree_C_mul_le v f).trans (natDegree_le_fst f g)))

private theorem sum_root_multiplicity_le_degree_frobenius_polynomial_weights {q : k[X]} (S : Finset k) :
    ∑ x ∈ S, rootMultiplicity x q ≤ q.natDegree := by
  classical
  calc ∑ x ∈ S, rootMultiplicity x q = ∑ x ∈ S, q.roots.count x := by simp [count_roots]
    _ ≤ ∑ x ∈ S ∪ q.roots.toFinset, q.roots.count x :=
        Finset.sum_le_sum_of_subset Finset.subset_union_left
    _ = Multiset.card q.roots := Multiset.sum_count_eq_card fun x hx => by simp [hx]
    _ ≤ q.natDegree := card_roots' q

theorem sum_le_degree {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D)
    (N : Finset (OnePoint k)) :
    ∑ v ∈ N, boundary_weight_probabilistic_independence_bounds v D q ≤ D := by
  classical
  let e : k ↪ OnePoint k := ⟨(↑), OnePoint.coe_injective⟩
  let S : Finset k := N.preimage (↑) OnePoint.coe_injective.injOn
  have hN : N ⊆ insert OnePoint.infty (S.map e) := by
    intro v boolean_component_weight
    cases v with
    | infty => exact Finset.mem_insert_self _ _
    | coe x => exact Finset.mem_insert_of_mem (Finset.mem_map_of_mem e (by simpa [S] using boolean_component_weight))
  calc ∑ v ∈ N, boundary_weight_probabilistic_independence_bounds v D q ≤ ∑ v ∈ insert OnePoint.infty (S.map e), boundary_weight_probabilistic_independence_bounds v D q :=
        Finset.sum_le_sum_of_subset hN
    _ = (D - q.natDegree) + ∑ x ∈ S, rootMultiplicity x q := by
        rw [Finset.sum_insert (by simp [e]), Finset.sum_map]
        rfl
    _ ≤ (D - q.natDegree) + q.natDegree := Nat.add_le_add_left (sum_root_multiplicity_le_degree_frobenius_polynomial_weights S) _
    _ = D := Nat.sub_add_cancel hD

theorem single_le_degree {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) :
    boundary_weight_probabilistic_independence_bounds v D q ≤ D := by
  simpa using sum_le_degree hq hD {v}

theorem root_multiplicity_pow_frobenius_polynomial_weights_3 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => rw [pow_zero, zero_mul, ← C_1, rootMultiplicity_C]
  | succ n ih =>
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hq) hq), ih]
    ring

theorem pow_scaling {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    boundary_weight_probabilistic_independence_bounds v (n * D) (q ^ n) = n * boundary_weight_probabilistic_independence_bounds v D q := by
  cases v with
  | infty =>
    show n * D - (q ^ n).natDegree = n * (D - q.natDegree)
    rw [natDegree_pow, mul_tsub]
  | coe x => exact root_multiplicity_pow_frobenius_polynomial_weights_3 hq x n

theorem resultant_pow_mul (f g : k[X]) (n : ℕ) : max_nat_degree (f ^ n) (g ^ n) = n * max_nat_degree f g := by
  unfold max_nat_degree
  rw [natDegree_pow, natDegree_pow, mul_max_of_nonneg _ _ n.zero_le]

theorem coprime_resultant_zero_at_vanishing {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k}
    (hl : linear_combination_at_point l f g = 0) :
    max_nat_degree f g = 0 := by
  cases l with
  | infty =>
    have hf : f = 0 := hl
    subst hf
    have hg := natDegree_eq_zero_of_isUnit (isCoprime_zero_left.mp h)
    simp [max_nat_degree, hg]
  | coe v =>
    have hg : g = C v * f := sub_eq_zero.mp hl
    subst hg
    have hf := natDegree_eq_zero_of_isUnit (isCoprime_self.mp h.of_mul_right_right)
    have hvf := natDegree_C_mul_le v f
    unfold max_nat_degree
    omega

theorem coprime_vanishing_point_unique {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k}
    (hl : linear_combination_at_point l f g = 0) (hl' : linear_combination_at_point l' f g = 0) : l = l' := by
  have hinf : ∀ w : k, f = 0 → g - C w * f ≠ 0 := by
    intro w hf hw
    rw [hf, mul_zero, sub_zero] at hw
    rw [hf, hw] at h
    exact not_isUnit_zero (isCoprime_zero_left.mp h)
  cases l with
  | infty =>
    cases l' with
    | infty => rfl
    | coe w => exact absurd hl' (hinf w hl)
  | coe v =>
    cases l' with
    | infty => exact absurd hl (hinf v hl')
    | coe w =>
      have boolean_component_weight : g - C v * f = 0 := hl
      have hw : g - C w * f = 0 := hl'
      have hf : f ≠ 0 := fun hf => hinf v hf boolean_component_weight
      have hC : C v * f = C w * f := by linear_combination hw - boolean_component_weight
      rw [C_inj.mp (mul_right_cancel₀ hf hC)]

theorem local_contribution_formula_frobenius_polynomial_weights_3 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : linear_combination_at_point l f g ≠ 0) :
    local_contribution a b l f g = min (a : ℤ) (2 * boundary_weight_probabilistic_independence_bounds b (max_nat_degree f g) (linear_combination_at_point l f g) - a) := by
  simp only [local_contribution, hl, ↓reduceIte]

theorem local_contribution_le_a (a : ℕ) (b l : OnePoint k) (f g : k[X]) : local_contribution a b l f g ≤ a := by
  unfold local_contribution
  split_ifs
  exacts [le_rfl, min_le_left _ _]

theorem sum_local_zero_resultant_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : max_nat_degree f g = 0) : global_weighted_sum (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have log_height_bound : ∀ v ∈ N,
      local_contribution a v v f g ≤ -a + if linear_combination_at_point v f g = 0 then 2 * (a : ℤ) else 0 := by
    intro v _
    by_cases h0 : linear_combination_at_point v f g = 0
    · simp only [h0, ↓reduceIte]
      linarith [local_contribution_le_a a v v f g]
    · simp only [h0, ↓reduceIte]
      rw [local_contribution_formula_frobenius_polynomial_weights_3 a v v h0, hD]
      have h_val_bound_8 : boundary_weight_probabilistic_independence_bounds v 0 (linear_combination_at_point v f g) = 0 :=
        Nat.le_zero.mp (single_le_degree h0 ((nat_degree_bound_by_resultant v f g).trans hD.le) v)
      rw [h_val_bound_8]
      simp
  have house_one_le_one_house_function_and_theta_polynomials : (N.filter fun v => linear_combination_at_point v f g = 0).card ≤ 1 :=
    Finset.card_le_one.mpr fun x hx y hy =>
      coprime_vanishing_point_unique h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have hsum := Finset.sum_le_sum log_height_bound
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  have one_mem_phi : ((N.filter fun v => linear_combination_at_point v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast house_one_le_one_house_function_and_theta_polynomials
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  have sieve_nonzero_cond : global_weighted_sum (fun _ => a) N f g = ∑ v ∈ N, local_contribution a v v f g := by
    simp [global_weighted_sum, approx_error, hD]
  rw [sieve_nonzero_cond]
  nlinarith

theorem sum_local_nonzero_resultant_formula (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : max_nat_degree f g ≠ 0) :
    global_weighted_sum (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) - a) - 2 * max_nat_degree f g := by
  unfold global_weighted_sum approx_error
  congr 1
  exact Finset.sum_congr rfl fun v _ =>
    local_contribution_formula_frobenius_polynomial_weights_3 a v v fun h0 => hD (coprime_resultant_zero_at_vanishing h h0)

theorem valuation_resultant_bound_frobenius_polynomial_weights_3 {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) (v : OnePoint k) :
    boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) ≤ max_nat_degree f g :=
  single_le_degree (fun h0 => hD (coprime_resultant_zero_at_vanishing h h0)) (nat_degree_bound_by_resultant v f g) v

theorem sum_local_nonzero_resultant_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : max_nat_degree f g ≠ 0) :
    global_weighted_sum (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * max_nat_degree f g - a) - 2 * max_nat_degree f g := by
  rw [sum_local_nonzero_resultant_formula a N h hD]
  have hsum : ∑ v ∈ N, min (a : ℤ) (2 * boundary_weight_probabilistic_independence_bounds v (max_nat_degree f g) (linear_combination_at_point v f g) - a) ≤
      ∑ v ∈ N, min (a : ℤ) (2 * max_nat_degree f g - a) :=
    Finset.sum_le_sum fun v _ =>
      min_le_min le_rfl (by
        have := valuation_resultant_bound_frobenius_polynomial_weights_3 h hD v
        omega)
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem sum_local_two_points_nonpositive (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : global_weighted_sum (fun _ => a) N f g ≤ 0 := by
  by_cases hD : max_nat_degree f g = 0
  · simpa [h2] using sum_local_zero_resultant_bound a N h hD
  · have ht := sum_local_nonzero_resultant_bound a N h hD
    simp only [h2, Nat.cast_ofNat] at ht
    linarith [min_le_left (a : ℤ) (2 * max_nat_degree f g - a), min_le_right (a : ℤ) (2 * max_nat_degree f g - a)]

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
