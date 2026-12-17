module
public import Proofs.frobenius_weighted_homogeneity
public import Proofs.graded_ideal_witt_constructions

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

theorem sum_of_weighted_homogeneous_is_weighted_homogeneous {σ R ι : Type} [CommSemiring R] {w : σ → ℝ} {m : ℝ} (s : Finset ι)
    (φ : ι → MvPolynomial σ R) (h : ∀ i ∈ s, (φ i).IsWeightedHomogeneous w m) :
    (∑ i ∈ s, φ i).IsWeightedHomogeneous w m := by
  classical
  intro d hd
  rw [MvPolynomial.coeff_sum] at hd
  obtain ⟨i, hi, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  exact h i hi kernel_nonzero

theorem weighted_homogeneous_sub_root_height_bounds_3 {σ R : Type} [CommRing R] {w : σ → ℝ} {m : ℝ} {φ ψ : MvPolynomial σ R}
    (hφ : φ.IsWeightedHomogeneous w m) (hψ : ψ.IsWeightedHomogeneous w m) :
    (φ - ψ).IsWeightedHomogeneous w m := by
  intro d hd
  rw [MvPolynomial.coeff_sub] at hd
  by_cases h : φ.coeff d = 0
  · rw [h, zero_sub, neg_ne_zero] at hd
    exact hψ hd
  · exact hφ h

theorem weighted_homogeneous_eq_weight {σ R : Type} [CommSemiring R] {w : σ → ℝ} {m m' : ℝ}
    {φ : MvPolynomial σ R} (h : φ.IsWeightedHomogeneous w m) (e : m = m') : φ.IsWeightedHomogeneous w m' :=
  e ▸ h

theorem wt_cast_to_real (a b : ℕ) (i : Fin 2) : pair_to_real_vector a b i = (bounded_height_framework.diophantine_approximation_bounds_2.wt a b i : ℝ) := by
  fin_cases i <;> simp [pair_to_real_vector, bounded_height_framework.diophantine_approximation_bounds_2.wt]

theorem wt_div_p_identity (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    pair_to_real_vector a b i * monomial_weight p (pair_to_fin2 i 0) = (bounded_height_framework.diophantine_approximation_bounds_2.wt a b i : ℝ) / p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : monomial_weight p (pair_to_fin2 i 0) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 2 := rfl
  rw [hd, zero_add, pow_one, wt_cast_to_real]
  field_simp <;> ring

theorem wt_identity_no_division (p : ℕ) [Fact p.Prime] (a b : ℕ) (i : Fin 2) :
    pair_to_real_vector a b i * monomial_weight p (pair_to_fin2 i 1) = (bounded_height_framework.diophantine_approximation_bounds_2.wt a b i : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : monomial_weight p (pair_to_fin2 i 1) = (p : ℝ) ^ 2 / (p : ℝ) ^ 2 := rfl
  rw [hd, div_self (pow_ne_zero 2 hp), mul_one, wt_cast_to_real]

theorem finsupp_weight_div_p (p : ℕ) [Fact p.Prime] (a b : ℕ) (m : Fin 2 →₀ ℕ) :
    Finsupp.weight (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) (m.mapDomain fun i => pair_to_fin2 i 0) =
      (Finsupp.weight (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) m : ℝ) / p := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp
  · intro f g hf hg
    rw [Finsupp.mapDomain_add, map_add, map_add, hf, hg, Nat.cast_add, add_div]
  · intro i k
    rw [Finsupp.mapDomain_single, Finsupp.weight_single, Finsupp.weight_single]
    have h : pair_to_real_vector a b (pair_to_fin2 i 0).1.1 * monomial_weight p (pair_to_fin2 i 0) = (bounded_height_framework.diophantine_approximation_bounds_2.wt a b i : ℝ) / p :=
      wt_div_p_identity p a b i
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]
    rw [h]
    ring

theorem lo_preserves_weighted_homogeneity {p : ℕ} [Fact p.Prime] (a b e : ℕ) {f : mv_poly_ring_weighted_homogeneity_frobenius_approximation p}
    (hf : f.IsWeightedHomogeneous (bounded_height_framework.diophantine_approximation_bounds_2.wt a b) e) :
    (lo p f).IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) ((e : ℝ) / p) := by
  classical
  rw [f.as_sum, map_sum]
  refine sum_of_weighted_homogeneous_is_weighted_homogeneous _ _ fun m hm => ?_
  rw [lo, rename_monomial]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [finsupp_weight_div_p, hf (mem_support_iff.1 hm)]

theorem specific_element_weighted_homogeneity (p : ℕ) [Fact p.Prime] (a b : ℕ) :
    (artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation p a b).IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) ((a : ℝ) + b) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have t1 := ((isWeightedHomogeneous_C (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) (b : base_ring_p p)).mul
    ((isWeightedHomogeneous_X (base_ring_p p) (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) (pair_to_fin2 1 0)).pow p)).mul
    (isWeightedHomogeneous_X (base_ring_p p) (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) (pair_to_fin2 0 1))
  have t2 := ((isWeightedHomogeneous_C (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) (a : base_ring_p p)).mul
    ((isWeightedHomogeneous_X (base_ring_p p) (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) (pair_to_fin2 0 0)).pow p)).mul
    (isWeightedHomogeneous_X (base_ring_p p) (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) (pair_to_fin2 1 1))
  have h0 : (bounded_height_framework.diophantine_approximation_bounds_2.wt a b 0 : ℝ) = a := by simp [bounded_height_framework.diophantine_approximation_bounds_2.wt]
  have h1 : (bounded_height_framework.diophantine_approximation_bounds_2.wt a b 1 : ℝ) = b := by simp [bounded_height_framework.diophantine_approximation_bounds_2.wt]
  have e1 : (0 : ℝ) + p • (pair_to_real_vector a b 1 * monomial_weight p (pair_to_fin2 1 0)) + pair_to_real_vector a b 0 * monomial_weight p (pair_to_fin2 0 1) = a + b := by
    rw [wt_div_p_identity, wt_identity_no_division, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  have e2 : (0 : ℝ) + p • (pair_to_real_vector a b 0 * monomial_weight p (pair_to_fin2 0 0)) + pair_to_real_vector a b 1 * monomial_weight p (pair_to_fin2 1 1) = a + b := by
    rw [wt_div_p_identity, wt_identity_no_division, nsmul_eq_mul, h0, h1]
    field_simp <;> ring
  unfold artin_schreier_polynomial_weighted_homogeneity_frobenius_approximation
  exact weighted_homogeneous_sub_root_height_bounds_3 (weighted_homogeneous_eq_weight t1 e1) (weighted_homogeneous_eq_weight t2 e2)

theorem namespace_weighted_homogeneity_frobenius_approximation : weighted_homogeneity_bound := by
  intro p _ a b E Q hQ
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hh : (pair_shift p a b Q).IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule uniform_degree_two => pair_to_real_vector a b v.1.1 * monomial_weight p v) ((E : ℝ) / p) := by
    rw [pair_shift, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
    refine sum_of_weighted_homogeneous_is_weighted_homogeneous _ _ fun j _ => ?_
    by_cases hj : p * (a + b) * j ≤ E
    · have e : ((E - p * (a + b) * j : ℕ) : ℝ) / p + j • ((a : ℝ) + b) = (E : ℝ) / p := by
        rw [Nat.cast_sub hj, nsmul_eq_mul]
        push_cast
        field_simp <;> ring
      rw [← e]
      exact (lo_preserves_weighted_homogeneity a b _ (hQ j).1).mul ((specific_element_weighted_homogeneity p a b).pow j)
    · rw [(hQ j).2 (not_le.1 hj), map_zero, zero_mul]
      intro d hd
      exact absurd (by simp) hd
  exact mem_closed_sublevel_iff.2 fun m hm => (hh (mem_support_iff.1 hm)).le

end bounded_height_framework.diophantine_approximation_bounds_2.polynomial_data_structure
