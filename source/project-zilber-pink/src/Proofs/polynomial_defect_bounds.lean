module
public import Proofs.resultant_degree_bound

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

variable {k : Type} [Field k] {ι : Type}

open Classical in
def defect_one_point (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if linear_combination_at_point l f g = 0 then 0 else a - neg_log_valuation b (max_nat_degree f g) (linear_combination_at_point l f g)

def defect_sum_over_finite_set (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, defect_one_point (a v) (b v) (l v) f g + max_nat_degree f g

theorem identity_polynomial_degree_bounds_3 (a : ℕ) (b l : OnePoint k) (f g : k[X]) : local_contribution a b l f g = a - 2 * defect_one_point a b l f g := by
  unfold local_contribution defect_one_point
  split_ifs <;> omega

theorem sum_identity_polynomial_degree_bounds_3 (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    approx_error a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * defect_sum_over_finite_set a N b l f g := by
  simp only [approx_error, defect_sum_over_finite_set, identity_polynomial_degree_bounds_3, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast; ring

theorem natDegree_bound_polynomial_degree_bounds_3 (l : OnePoint k) (f g : k[X]) : (linear_combination_at_point l f g).natDegree ≤ max_nat_degree f g :=
  resultant_degree_bound_polynomial_degree_bounds_3_3 (D := max_nat_degree f g) l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem exists_nonzero_coprimality (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ poly_degree_bound_structure a N b l (defect_sum_over_finite_set a N b l f g) (c * f) (c * g) := by
  set m : ι → ℕ := fun v => defect_one_point (a v) (b v) (l v) f g
  have hc := product_polynomial_degree_bound_polynomial_degree_bounds_3 m N b
  refine ⟨product_of_local_factors_polynomial_degree_bounds_3 m N b, product_polynomial_nonzero m N b, ⟨?_, ?_, fun v boolean_component_weight => ?_⟩⟩
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_left _ _))
  · exact natDegree_mul_le.trans (add_le_add hc (le_max_right _ _))
  rw [resultant_mul_scalar]
  by_cases h0 : linear_combination_at_point (l v) f g = 0
  · rw [h0, mul_zero]; exact zero_poly_polynomial_degree_bounds_3 _ _ _
  have hq := natDegree_bound_polynomial_degree_bounds_3 (l v) f g
  refine ((product_polynomial_vanishes_at_factor m b boolean_component_weight).mul hc hq ((iff_zero_or_le hq).2 (Or.inr le_rfl))).mono ?_
  simp only [m, defect_one_point, h0, ↓reduceIte]; omega

theorem weight_sum_bound_polynomial_degree_bounds_3 (hb : Set.InjOn b N) (h : poly_degree_bound_structure a N b l D x y) (kernel_nonzero : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ defect_sum_over_finite_set a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_nonzero_coprimality a N b l f g
  refine hs.sum_beta_bound hb h ?_
  rw [show c * f * y - c * g * x = c * (f * y - g * x) by ring]
  exact mul_ne_zero hc (sub_ne_zero.2 kernel_nonzero)

theorem coprime_factorization_polynomial_degree_bounds_3 (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨u, w, huw⟩ := hfg
  exact ⟨u * x + w * y, by linear_combination (-x) * huw - w * e, by linear_combination (-y) * huw + u * e⟩

theorem natDegree_scaled_coprime {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    max_nat_degree (c * f) (c * g) = c.natDegree + max_nat_degree f g := by
  have h_val_bound_10 : ¬ (f = 0 ∧ g = 0) := fun ⟨hf, hg⟩ => not_isCoprime_zero_zero (hf ▸ hg ▸ hfg)
  unfold max_nat_degree
  by_cases hf : f = 0
  · have hg : g ≠ 0 := fun hg => h_val_bound_10 ⟨hf, hg⟩
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]; omega

theorem weight_bound_coprime_scaled (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : poly_degree_bound_structure a N b l D (c * f) (c * g)) : defect_sum_over_finite_set a N b l f g ≤ D := by
  have hl : max_nat_degree (c * f) (c * g) ≤ D := max_le h.standard_derivative_on_ratfunc h.vanishing_on_invertible_R_matrices
  rw [natDegree_scaled_coprime hc hfg] at hl
  obtain ⟨E, rfl⟩ : ∃ E, D = E + max_nat_degree f g := ⟨D - max_nat_degree f g, by omega⟩
  have h_ce_upper : c.natDegree ≤ E := by omega
  have boolean_component_weight : ∀ v ∈ N, divisibility_at_point (b v) E (defect_one_point (a v) (b v) (l v) f g) c := by
    intro v boolean_component_weight
    by_cases h0 : linear_combination_at_point (l v) f g = 0
    · simp only [defect_one_point, h0, ↓reduceIte]; exact zero_degree _ _ _
    have hq := natDegree_bound_polynomial_degree_bounds_3 (l v) f g
    have h1 := h.adic_complete_add_hom_zero v boolean_component_weight
    rw [resultant_mul_scalar, iff_le_polynomial_degree_bounds_3 (mul_ne_zero hc h0) (natDegree_mul_le.trans (add_le_add h_ce_upper hq)),
      mul_polynomial_degree_bounds_3_4 _ h_ce_upper hq hc h0] at h1
    rw [iff_le_polynomial_degree_bounds_3 hc h_ce_upper]; simp only [defect_one_point, h0, ↓reduceIte]; omega
  obtain ⟨e, -, he, -, -⟩ := product_polynomial_factorization (fun v => defect_one_point (a v) (b v) (l v) f g) b N hb hc h_ce_upper boolean_component_weight
  simp only [defect_sum_over_finite_set]; omega

theorem coprime_fraction_equals_degree (hb : Set.InjOn b N) (h : poly_degree_bound_structure a N b l D x y) (h' : poly_degree_bound_structure a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    defect_sum_over_finite_set a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := coprime_factorization_polynomial_degree_bounds_3 hfg e
  have hc : c ≠ 0 := by rintro rfl; simp at hd
  have kernel_nonzero : f * y' ≠ g * x' := fun e' => hd (by linear_combination c * e')
  have := weight_sum_bound_polynomial_degree_bounds_3 hb h' kernel_nonzero
  have := weight_bound_coprime_scaled hb hfg hc h
  omega

theorem exists_additive_equiv_composition (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hx, hy, hu⟩ := extract_gcd x y
  refine ⟨f, g, (gcd_isUnit_iff f g).1 hu, ?_⟩
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  ring

theorem homogeneous_coord_scale_invariant {u : k} (hu : u ≠ 0) (s t : k) : growth_factor_growth_sequence_moments (u * s) (u * t) = growth_factor_growth_sequence_moments s t := by
  unfold growth_factor_growth_sequence_moments
  rw [mul_div_mul_left _ _ hu]
  split_ifs <;> simp_all

theorem scalar_invariance_of_polynomial_degree_bounds_3_3 {u : k} (hu : u ≠ 0) (f g : k[X]) : reduce_modulo_place (C u * f) (C u * g) = reduce_modulo_place f g := by
  funext s
  simp only [reduce_modulo_place, max_nat_degree, natDegree_C_mul hu, coeff_C_mul, eval_mul, eval_C, homogeneous_coord_scale_invariant hu]

theorem lipschitz_in_a (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |local_contribution a b l f g - local_contribution a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold local_contribution
  split_ifs
  · exact le_rfl
  rw [abs_le, min_def, min_def]
  rcases abs_cases ((a : ℤ) - a') with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> constructor <;> omega

end entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds
