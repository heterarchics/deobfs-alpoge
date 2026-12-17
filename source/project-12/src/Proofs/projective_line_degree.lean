module

public import Proofs.local_deficiency_weighted

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights

variable {k : Type} [Field k]

@[simp] theorem one_point_transform_at_infinity (f g : k[X]) : linear_combination_at_point OnePoint.infty f g = f := rfl
@[simp] theorem one_point_transform_at_finite (v : k) (f g : k[X]) : linear_combination_at_point (v : OnePoint k) f g = g - C v * f := rfl
@[simp] theorem degree_at_infinity (D : ℕ) (q : k[X]) : local_deficiency OnePoint.infty D q = D - q.natDegree := rfl
@[simp] theorem degree_at_finite_is_root_multiplicity (v : k) (D : ℕ) (q : k[X]) : local_deficiency (v : OnePoint k) D q = rootMultiplicity v q := rfl

theorem natDegree_le_fst (f g : k[X]) : f.natDegree ≤ max_nat_degree f g := le_max_left _ _
theorem natDegree_le_snd (f g : k[X]) : g.natDegree ≤ max_nat_degree f g := le_max_right _ _

theorem bilinear_degree_bound (l : OnePoint k) (f g : k[X]) : (linear_combination_at_point l f g).natDegree ≤ max_nat_degree f g := by
  induction l using OnePoint.rec with
  | infty => exact natDegree_le_fst f g
  | coe v =>
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_le_snd f g) ?_)
    exact (natDegree_C_mul_le _ _).trans (natDegree_le_fst f g)

theorem sum_root_multiplicities_le_degree {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (N : Finset (OnePoint k)) :
    ∑ v ∈ N, local_deficiency v D q ≤ D := by
  classical
  let S : Finset (OnePoint k) := q.roots.toFinset.map ⟨(↑), OnePoint.coe_injective⟩
  have hS : OnePoint.infty ∉ S := by simp [S]
  have h₁ : ∑ v ∈ N, local_deficiency v D q ≤ ∑ v ∈ insert OnePoint.infty S, local_deficiency v D q := by
    refine Finset.sum_le_sum_of_ne_zero fun v _ boolean_component_weight => ?_
    induction v using OnePoint.rec with
    | infty => exact Finset.mem_insert_self _ _
    | coe v =>
      refine Finset.mem_insert_of_mem (Finset.mem_map.2 ⟨v, ?_, rfl⟩)
      rw [Multiset.mem_toFinset, mem_roots hq]
      exact (rootMultiplicity_pos hq).1 (Nat.pos_of_ne_zero boolean_component_weight)
  have h₂ : ∑ v ∈ S, local_deficiency v D q = q.roots.card := by
    rw [Finset.sum_map, ← Multiset.toFinset_sum_count_eq]
    exact Finset.sum_congr rfl fun v _ => (count_roots q).symm
  rw [Finset.sum_insert hS, h₂, degree_at_infinity] at h₁
  have := card_roots' q
  omega

theorem root_multiplicity_le_degree_frobenius_polynomial_weights {D : ℕ} {q : k[X]} (hq : q ≠ 0) (hD : q.natDegree ≤ D) (v : OnePoint k) : local_deficiency v D q ≤ D := by
  simpa using sum_root_multiplicities_le_degree hq hD {v}

theorem root_multiplicity_pow_frobenius_polynomial_weights_2 {q : k[X]} (hq : q ≠ 0) (v : k) (n : ℕ) :
    rootMultiplicity v (q ^ n) = n * rootMultiplicity v q := by
  induction n with
  | zero => simp [rootMultiplicity_eq_zero]
  | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hq) hq), ih, Nat.succ_mul]

theorem valuation_power_scaling_frobenius_polynomial_weights {q : k[X]} (hq : q ≠ 0) (v : OnePoint k) (D n : ℕ) :
    local_deficiency v (n * D) (q ^ n) = n * local_deficiency v D q := by
  induction v using OnePoint.rec with
  | infty => rw [degree_at_infinity, degree_at_infinity, natDegree_pow, Nat.mul_sub]
  | coe v => exact root_multiplicity_pow_frobenius_polynomial_weights_2 hq v n

theorem resultant_power_scaling (f g : k[X]) (n : ℕ) : max_nat_degree (f ^ n) (g ^ n) = n * max_nat_degree f g := by
  rw [max_nat_degree, max_nat_degree, natDegree_pow, natDegree_pow, Nat.mul_max_mul_left]

theorem coprime_resultant_vanishes {f g : k[X]} (h : IsCoprime f g) {l : OnePoint k} (hl : linear_combination_at_point l f g = 0) :
    max_nat_degree f g = 0 := by
  induction l using OnePoint.rec with
  | infty =>
    obtain rfl : f = 0 := hl
    rw [max_nat_degree, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 h)]
    rfl
  | coe v =>
    obtain rfl : g = C v * f := sub_eq_zero.1 hl
    have hf : f.natDegree = 0 := natDegree_eq_zero_of_isUnit (h.isUnit_of_dvd (dvd_mul_left _ _))
    have := natDegree_C_mul_le v f
    rw [max_nat_degree]
    omega

theorem coprime_local_vanishing_unique {f g : k[X]} (h : IsCoprime f g) {l l' : OnePoint k} (hl : linear_combination_at_point l f g = 0)
    (hl' : linear_combination_at_point l' f g = 0) : l = l' := by
  have kernel_nonzero_3 : ¬ (f = 0 ∧ g = 0) := fun e => not_isCoprime_zero_zero (e.1 ▸ e.2 ▸ h)
  induction l using OnePoint.rec with
  | infty =>
    induction l' using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ⟨hl, by simpa [show f = 0 from hl] using hl'⟩ kernel_nonzero_3
  | coe v =>
    induction l' using OnePoint.rec with
    | infty => exact absurd ⟨hl', by simpa [show f = 0 from hl'] using hl⟩ kernel_nonzero_3
    | coe w =>
      have e : g = C v * f := sub_eq_zero.1 hl
      have e' : g = C w * f := sub_eq_zero.1 hl'
      have hf : f ≠ 0 := fun h0 => kernel_nonzero_3 ⟨h0, by simp [e, h0]⟩
      rw [C_injective (mul_right_cancel₀ hf (e.symm.trans e'))]

theorem local_contribution_formula_frobenius_polynomial_weights_2 (a : ℕ) (b l : OnePoint k) {f g : k[X]} (hl : linear_combination_at_point l f g ≠ 0) :
    local_contribution a b l f g = min (a : ℤ) (2 * local_deficiency b (max_nat_degree f g) (linear_combination_at_point l f g) - a) := ite_eq_right hl

theorem local_contribution_upper_bound_frobenius_polynomial_weights (a : ℕ) (b l : OnePoint k) (f g : k[X]) : local_contribution a b l f g ≤ a := by
  unfold local_contribution
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem global_sum_zero_resultant_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g)
    (hD : max_nat_degree f g = 0) : global_weighted_sum (fun _ => a) N f g ≤ (2 - N.card) * a := by
  classical
  have hc : ∀ v ∈ N, local_contribution a v v f g ≤ (if linear_combination_at_point v f g = 0 then 2 * (a : ℤ) else 0) - a := by
    intro v _
    split_ifs with boolean_component_weight
    · linarith [local_contribution_upper_bound_frobenius_polynomial_weights a v v f g]
    · have := root_multiplicity_le_degree_frobenius_polynomial_weights boolean_component_weight (bilinear_degree_bound v f g) v
      rw [local_contribution_formula_frobenius_polynomial_weights_2 a v v boolean_component_weight]
      refine (min_le_right _ _).trans ?_
      omega
  have hcard : (N.filter fun v => linear_combination_at_point v f g = 0).card ≤ 1 :=
    Finset.card_le_one.2 fun v boolean_component_weight w hw =>
      coprime_local_vanishing_unique h (Finset.mem_filter.1 boolean_component_weight).2 (Finset.mem_filter.1 hw).2
  have hs := Finset.sum_le_sum hc
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at hs
  have h_antidiag_card_bound : ((N.filter fun v => linear_combination_at_point v f g = 0).card : ℤ) ≤ 1 := by exact_mod_cast hcard
  have ha : (0 : ℤ) ≤ a := Int.natCast_nonneg a
  simp only [global_weighted_sum, approx_error, id, hD]
  nlinarith

theorem global_sum_nonzero_resultant_formula (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) :
    global_weighted_sum (fun _ => a) N f g =
      ∑ v ∈ N, min (a : ℤ) (2 * local_deficiency v (max_nat_degree f g) (linear_combination_at_point v f g) - a) - 2 * max_nat_degree f g := by
  simp only [global_weighted_sum, approx_error, id]
  congr 1
  exact Finset.sum_congr rfl fun v _ => local_contribution_formula_frobenius_polynomial_weights_2 a v v fun e => hD (coprime_resultant_vanishes h e)

theorem valuation_resultant_bound_frobenius_polynomial_weights_2 {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) (v : OnePoint k) :
    local_deficiency v (max_nat_degree f g) (linear_combination_at_point v f g) ≤ max_nat_degree f g :=
  root_multiplicity_le_degree_frobenius_polynomial_weights (fun e => hD (coprime_resultant_vanishes h e)) (bilinear_degree_bound v f g) v

theorem global_sum_nonzero_resultant_bound (a : ℕ) (N : Finset (OnePoint k)) {f g : k[X]} (h : IsCoprime f g) (hD : max_nat_degree f g ≠ 0) :
    global_weighted_sum (fun _ => a) N f g ≤ N.card * min (a : ℤ) (2 * max_nat_degree f g - a) - 2 * max_nat_degree f g := by
  rw [global_sum_nonzero_resultant_formula a N h hD, ← nsmul_eq_mul, ← Finset.sum_const]
  refine sub_le_sub_right (Finset.sum_le_sum fun v _ => min_le_min_left _ ?_) _
  have := valuation_resultant_bound_frobenius_polynomial_weights_2 h hD v
  omega

theorem global_sum_two_points_nonpositive (a : ℕ) {N : Finset (OnePoint k)} (h2 : N.card = 2) {f g : k[X]}
    (h : IsCoprime f g) : global_weighted_sum (fun _ => a) N f g ≤ 0 := by
  by_cases hD : max_nat_degree f g = 0
  · simpa [h2] using global_sum_zero_resultant_bound a N h hD
  · have := global_sum_nonzero_resultant_bound a N h hD
    rw [h2] at this
    omega

end entropy_decomposition_determinant.probabilistic_independence_bounds.frobenius_polynomial_weights
