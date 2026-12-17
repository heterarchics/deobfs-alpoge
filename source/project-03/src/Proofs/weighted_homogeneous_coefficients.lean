module
public import Proofs.frobenius_weighted_homogeneity
public import Proofs.graded_ideal_witt_constructions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem coeff_weighted_homogeneous_component_mul {σ R : Type} [CommSemiring R] {w : σ → ℝ}
    {G : MvPolynomial σ R} {g : ℝ} (hG : G.IsWeightedHomogeneous w g) (A : MvPolynomial σ R) (c : ℝ)
    (d : σ →₀ ℕ) :
    (G * weightedHomogeneousComponent w c A).coeff d =
      if Finsupp.weight w d = g + c then (G * A).coeff d else 0 := by
  classical
  split_ifs with h
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · rfl
    · by_cases h_min_spec : G.coeff x.1 = 0
      · rw [h_min_spec, zero_mul, zero_mul]
      · exfalso
        apply h2
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG h_min_spec] at h
        linarith
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · by_cases h_min_spec : G.coeff x.1 = 0
      · rw [h_min_spec, zero_mul]
      · exfalso
        apply h
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG h_min_spec, h2]
    · rw [mul_zero]

theorem coefficient_shift_in_graded_ring_weighted_homogeneity_frobenius_approximation_3 : coefficient_shift_in_graded_ring_weighted_homogeneity_frobenius_approximation_2 := by
  intro p _ ω n F G A w g hF hG hsum
  classical
  have hom : ∀ {Q : computable_with_exp_bound (base_ring_p p) uniform_degree_two} {γ : ℝ}, Q ∈ weight_eq_submodule p uniform_degree_two (base_ring_p p) ω γ →
      Q.IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule uniform_degree_two => ω v.1.1 * monomial_weight p v) γ :=
    fun h _ hd => mem_valuation_set_iff_val_eq.1 h _ (mem_support_iff.2 hd)
  refine ⟨fun j => weightedHomogeneousComponent (fun v : tree_node_tree_pullback_submodule uniform_degree_two => ω v.1.1 * monomial_weight p v) (w - g j) (A j),
    fun j => mem_closed_sublevel_iff.2 fun m hm =>
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hm)).le, ?_⟩
  refine MvPolynomial.ext _ _ fun d => ?_
  have key := fun j => coeff_weighted_homogeneous_component_mul (hom (hG j)) (A j) (w - g j) d
  simp only [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.weight (fun v : tree_node_tree_pullback_submodule uniform_degree_two => ω v.1.1 * monomial_weight p v) d = w
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : tree_node_tree_pullback_submodule uniform_degree_two => ω v.1.1 * monomial_weight p v) (w - g j) (A j)).coeff d =
        (G j * A j).coeff d := fun j _ => by
      rw [key j]
      exact if_pos (by rw [h]; ring)
    rw [Finset.sum_congr rfl e, hsum, MvPolynomial.coeff_sum]
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : tree_node_tree_pullback_submodule uniform_degree_two => ω v.1.1 * monomial_weight p v) (w - g j) (A j)).coeff d = 0 :=
      fun j _ => by
        rw [key j]
        exact if_neg fun h' => h (by linarith)
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    by_contra kernel_nonzero
    exact h (hom hF kernel_nonzero)

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
