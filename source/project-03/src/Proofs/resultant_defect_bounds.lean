module

public import Proofs.resultant_degree_bounds_2

@[expose] public section

open Polynomial
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds

variable {k : Type} [Field k] {ι : Type}

open Classical in
def defect_one_point (a : ℕ) (b l : OnePoint k) (f g : k[X]) : ℕ :=
  if linear_combination_at_point l f g = 0 then 0 else a - local_deficiency b (max_nat_degree f g) (linear_combination_at_point l f g)

def defect_sum_over_finite_set (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) : ℕ :=
  ∑ v ∈ N, defect_one_point (a v) (b v) (l v) f g + max_nat_degree f g

theorem defect_single_point_formula (a : ℕ) (b l : OnePoint k) (f g : k[X]) : local_contribution a b l f g = a - 2 * defect_one_point a b l f g := by
  unfold local_contribution defect_one_point
  split_ifs
  · simp
  · omega

theorem defect_sum_formula (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    approx_error a N b l f g = (∑ v ∈ N, a v : ℕ) - 2 * defect_sum_over_finite_set a N b l f g := by
  simp only [approx_error, defect_sum_over_finite_set, defect_single_point_formula, Finset.sum_sub_distrib, ← Finset.mul_sum]
  push_cast
  ring

theorem nat_degree_bound_of_resultant (l : OnePoint k) (f g : k[X]) : (linear_combination_at_point l f g).natDegree ≤ max_nat_degree f g :=
  resultant_degree_bound_polynomial_degree_bounds_3_2 l (le_max_left _ _) (le_max_right _ _)

variable {a : ι → ℕ} {N : Finset ι} {b l : ι → OnePoint k} {D D' : ℕ} {x y x' y' f g : k[X]}

theorem exists_scaling_for_resultant_condition (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k) (f g : k[X]) :
    ∃ c : k[X], c ≠ 0 ∧ poly_degree_bound_structure a N b l (defect_sum_over_finite_set a N b l f g) (c * f) (c * g) := by
  classical
  have h : poly_degree_bound_structure (fun v => a v - defect_one_point (a v) (b v) (l v) f g) N b l (max_nat_degree f g) f g := by
    refine ⟨le_max_left _ _, le_max_right _ _, fun v _ => (valuation_ge_iff_eq_zero_or_le (nat_degree_bound_of_resultant _ f g)).2 ?_⟩
    unfold defect_one_point
    split_ifs with h0
    · exact Or.inl h0
    · exact Or.inr (by omega)
  exact ⟨_, product_of_local_factors_ne_zero _ N b, h.mul (product_of_local_factors_degree_bound _ N b) (fun v boolean_component_weight => local_factor_divisibility _ b boolean_component_weight)
    fun v _ => by omega⟩

theorem weight_sum_bound_via_resultant (hb : Set.InjOn b N) (h : poly_degree_bound_structure a N b l D x y) (kernel_nonzero : f * y ≠ g * x) :
    ∑ v ∈ N, a v ≤ defect_sum_over_finite_set a N b l f g + D := by
  obtain ⟨c, hc, hs⟩ := exists_scaling_for_resultant_condition a N b l f g
  refine hs.norm_finset_sum_le_padic_norm_bounds_and_embeddings hb h fun e => mul_ne_zero hc (sub_ne_zero.2 kernel_nonzero) ?_
  rw [← e]
  ring

theorem coprime_factorization_of_proportional_pair (hfg : IsCoprime f g) (e : f * y = g * x) : ∃ c, x = c * f ∧ y = c * g := by
  obtain ⟨p, q, hpq⟩ := hfg
  exact ⟨p * x + q * y, by linear_combination (-x) * hpq - q * e, by linear_combination (-y) * hpq + p * e⟩

theorem resultant_scales_by_degree {c : k[X]} (hc : c ≠ 0) (hfg : IsCoprime f g) :
    max_nat_degree (c * f) (c * g) = c.natDegree + max_nat_degree f g := by
  unfold max_nat_degree
  by_cases hf : f = 0
  · have hg : g ≠ 0 := hfg.ne_zero_or_ne_zero.resolve_left (not_not.2 hf)
    simp [hf, natDegree_mul hc hg]
  by_cases hg : g = 0
  · simp [hg, natDegree_mul hc hf]
  rw [natDegree_mul hc hf, natDegree_mul hc hg]
  omega

theorem defect_lower_bound_for_coprime_scaling (hb : Set.InjOn b N) (hfg : IsCoprime f g) {c : k[X]} (hc : c ≠ 0)
    (h : poly_degree_bound_structure a N b l D (c * f) (c * g)) : defect_sum_over_finite_set a N b l f g ≤ D := by
  have hD : c.natDegree + max_nat_degree f g ≤ D := resultant_scales_by_degree hc hfg ▸ max_le h.standard_derivative_on_ratfunc h.vanishing_on_invertible_R_matrices
  obtain ⟨E, rfl⟩ : ∃ E, D = E + max_nat_degree f g := ⟨D - max_nat_degree f g, by omega⟩
  have hE : c.natDegree ≤ E := by omega
  have boolean_component_weight : ∀ v ∈ N, divisibility_at_point (b v) E (defect_one_point (a v) (b v) (l v) f g) c := fun v boolean_component_weight => by
    unfold defect_one_point
    split_ifs with h0
    · exact valuation_ge_zero_of_any_poly _ _ _
    · have h1 := (valuation_ge_iff_le_valuation (resultant_mul_left_x (l v) c f g ▸ mul_ne_zero hc h0) (h.lifted_element_from_pair v)).1 (h.existence_nonzero_denominator v boolean_component_weight)
      rw [resultant_mul_left_x, valuation_mul_additive_polynomial_degree_bounds_3 _ hE (nat_degree_bound_of_resultant _ f g) hc h0] at h1
      exact (valuation_ge_iff_le_valuation hc hE).2 (by omega)
  obtain ⟨e, -, he, -⟩ := multi_point_factorization _ b N hb hc hE boolean_component_weight
  unfold defect_sum_over_finite_set
  omega

theorem resultant_equals_defect_when_complementary (hb : Set.InjOn b N) (h : poly_degree_bound_structure a N b l D x y) (h' : poly_degree_bound_structure a N b l D' x' y')
    (hD : D + D' = ∑ v ∈ N, a v) (hd : x * y' - y * x' ≠ 0) (hfg : IsCoprime f g) (e : f * y = g * x) :
    defect_sum_over_finite_set a N b l f g = D := by
  obtain ⟨c, rfl, rfl⟩ := coprime_factorization_of_proportional_pair hfg e
  have hc : c ≠ 0 := fun e => hd (by simp [e])
  have kernel_nonzero : f * y' ≠ g * x' := fun e => hd (by linear_combination c * e)
  have h1 := weight_sum_bound_via_resultant hb h' kernel_nonzero
  have h2 := defect_lower_bound_for_coprime_scaling hb hfg hc h
  omega

theorem exists_B_matching_F (x y : k[X]) : ∃ f g : k[X], IsCoprime f g ∧ f * y = g * x := by
  classical
  obtain ⟨f, g, hf, hg, hu⟩ := extract_gcd x y
  exact ⟨f, g, (gcd_isUnit_iff f g).1 hu, by linear_combination f * hg - g * hf⟩

theorem ratio_evaluation_identity {u : k} (hu : u ≠ 0) (s t : k) : boltzmann_factor (u * s) (u * t) = boltzmann_factor s t := by
  unfold boltzmann_factor
  by_cases hs : s = 0
  · simp [hs]
  · rw [ite_eq_right hs, ite_eq_right (mul_ne_zero hu hs), mul_div_mul_left _ _ hu]

theorem polynomial_resultant_scale_invariant {u : k} (hu : u ≠ 0) (f g : k[X]) : reduce_modulo_place (C u * f) (C u * g) = reduce_modulo_place f g := by
  funext s
  induction s using OnePoint.rec with
  | infty => simp [reduce_modulo_place, max_nat_degree, natDegree_C_mul hu, ratio_evaluation_identity hu]
  | coe v => simp [reduce_modulo_place, ratio_evaluation_identity hu]

theorem weight_function_lipschitz (a a' : ℕ) (b l : OnePoint k) (f g : k[X]) :
    |local_contribution a b l f g - local_contribution a' b l f g| ≤ |(a : ℤ) - a'| := by
  unfold local_contribution
  split_ifs
  · exact le_rfl
  · rw [abs_le]
    rcases abs_cases ((a : ℤ) - a') with h | h <;> omega

end entropy_decomposition_determinant.probabilistic_independence_bounds.polynomial_degree_bounds
