module
public import Proofs.sparse_poly_complexity
public import Proofs.bivariate_wronskian_recurrence
public import Proofs.bivariate_poly_eval
public import Proofs.bivariate_poly_expansion
public import Proofs.pair_polynomial_construction

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

namespace subadditive_monotone_functional

private theorem bivariate_swap_coeff_monomial_size_bound_group {R : Type} [CommRing R] (u : R[X][Y]) (j k : ℕ) :
    ((Bivariate.swap u).coeff j).coeff k = (u.coeff k).coeff j := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, coeff_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial]
      split_ifs <;> simp_all [coeff_monomial]

private theorem natDegree_bounded_by_support {S : Type} [Semiring S] {p : S[X]} {B : ℕ} (h : ∀ k, p.coeff k ≠ 0 → k ≤ B) :
    p.natDegree ≤ B :=
  natDegree_le_iff_coeff_eq_zero.mpr fun N hN => by
    by_contra h'
    have := h N h'
    omega

variable {R : Type} [CommRing R] (ν : subadditive_monotone_functional R) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b n d : ℕ} {u v w q : R[X][Y]}
include hG

private theorem iterated_size_bound (hB : ∀ k l, (u.coeff l).coeff k ≠ 0 → k ≤ G^[i] b ∧ l ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.half_module.size u ≤ G^[i + 2] b := by
  refine ν.iterated_poly_size_bound hG (natDegree_bounded_by_support fun l hl => ?_) (fun l => natDegree_bounded_by_support fun k hk => (hB k l hk).1) hc
  by_contra h
  exact hl (Polynomial.ext fun k => by_contra fun hk => h (hB k l hk).2)

private theorem coeff_index_bound (hu : ν.half_module.size u ≤ G^[i] b) {k l : ℕ} (h : (u.coeff l).coeff k ≠ 0) :
    k ≤ G^[i + 1] b ∧ l ≤ G^[i + 1] b := by
  have hl : u.coeff l ≠ 0 := fun h0 => h (by simp [h0])
  exact ⟨(le_natDegree_of_ne_zero h).trans (ν.natDegree_bounded_by_family hG (ν.poly_height_instance.coeff_bound_via_house hG hu l)),
    hG.up ((le_natDegree_of_ne_zero hl).trans (ν.poly_height_instance.natDegree_bounded_by_family hG hu)) (by omega)⟩

private theorem coeff_coeff_size_bound (hu : ν.half_module.size u ≤ G^[i] b) (k l : ℕ) : ν.size ((u.coeff l).coeff k) ≤ G^[i + 2] b :=
  ν.coeff_bound_via_house hG (ν.poly_height_instance.coeff_bound_via_house hG hu l) k

theorem swap_size_bound (hu : ν.half_module.size u ≤ G^[i] b) : ν.half_module.size (Bivariate.swap u) ≤ G^[i + 6] b := by
  refine hG.up (ν.iterated_size_bound hG (i := i + 2) (fun k l h => ?_) (fun k l => ?_)) (by omega)
  · rw [bivariate_swap_coeff_monomial_size_bound_group] at h
    obtain ⟨h1, h2⟩ := ν.coeff_index_bound hG hu h
    exact ⟨hG.up h2 (by omega), hG.up h1 (by omega)⟩
  · rw [bivariate_swap_coeff_monomial_size_bound_group]
    exact ν.coeff_coeff_size_bound hG hu l k

theorem transform_size_bound (hu : ν.half_module.size u ≤ G^[i] b) : ν.half_module.size (unary_op u) ≤ G^[i + 16] b := by
  unfold unary_op
  exact hG.up (ν.swap_size_bound hG (ν.poly_height_instance.derivative_size_bound hG (ν.swap_size_bound hG hu))) (by omega)

theorem binary_op_size_bound (hq : ν.half_module.size q ≤ G^[i] b) (hu : ν.half_module.size u ≤ G^[i] b) :
    ν.half_module.size (binary_op q u) ≤ G^[i + 18] b := by
  unfold binary_op
  exact hG.up (ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG
    (ν.half_module.dual_scalar_mul_le hG (hG.up (ν.poly_height_instance.derivative_size_bound hG hq) (by omega)) (ν.transform_size_bound hG hu))
    (ν.half_module.dual_scalar_mul_le hG (ν.transform_size_bound hG hq) (hG.up (ν.poly_height_instance.derivative_size_bound hG hu) (by omega)))) (by omega)

theorem ternary_operation_size_bound (hq : ν.half_module.size q ≤ G^[i] b) (hu : ν.half_module.size u ≤ G^[i] b)
    (boolean_component_weight : ν.half_module.size v ≤ G^[i] b) : ν.half_module.size (ternary_op q u v) ≤ G^[i + 20] b := by
  unfold ternary_op
  exact hG.up (ν.half_module.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG
    (ν.half_module.dual_scalar_mul_le hG (hG.up hu (by omega)) (ν.binary_op_size_bound hG hq boolean_component_weight))
    (ν.half_module.dual_scalar_mul_le hG (hG.up boolean_component_weight (by omega)) (ν.binary_op_size_bound hG hq hu))) (by omega)

omit ν in
theorem _root_.bounded_height_framework.V.algebraic_independence_bounding.good_function_structure_probabilistic_independence_bounds.finite_type_cardinality_bound (hd : d ≤ G^[i] b) : Nat.card (bounded_degree_index d) ≤ G^[i + 2] b := by
  have h1 : Nat.card (bounded_degree_index d) ≤ (d + 1) * (d + 1) :=
    (Finite.card_subtype_le _).trans (by simp)
  have h2 : (d + 1) * (d + 1) ≤ G^[i + 1] b := by
    rw [← sq]
    exact hG.iterate_grow_power_bound (by omega) (by omega)
  exact hG.up (h1.trans h2) (by omega)

theorem sum_over_coefficients_size_bound {A : bounded_degree_index d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.half_module.size (sum_monomial_from_coefficients A) ≤ G^[i + 4] b := by
  unfold sum_monomial_from_coefficients
  have hc : (Finset.univ : Finset (bounded_degree_index d)).card ≤ G^[i + 2] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.finite_type_cardinality_bound hd
  refine hG.up (ν.half_module.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG hc fun t _ => ?_) (by omega)
  have h1 : t.1.1.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.1.isLt).trans hd
  have h2 : t.1.2.val ≤ G^[i] b := (Nat.lt_succ_iff.mp t.1.2.isLt).trans hd
  exact ν.poly_height_instance.monomial_size_bound_monomial_size_bound_group_3 hG (hG.up h2 (by omega)) (ν.monomial_size_bound_monomial_size_bound_group_3 hG h1 (hA t))

theorem product_over_coefficients_size_bound {A : bounded_degree_index d → R} (hd : d ≤ G^[i] b) (hA : ∀ t, ν.size (A t) ≤ G^[i] b) :
    ν.half_module.size (variable_renaming_is_polynomial A) ≤ G^[i + 5] b := by
  unfold variable_renaming_is_polynomial
  have h1 := ν.sum_over_coefficients_size_bound hG (A := fun t => if t.1.2.val < d then A t else 0) hd
    (fun t => ν.size_ite_le_iterated_bound hG (hA t) (ν.size_zero_le_iterated_bound hG))
  have h2 := ν.half_module.two_pow_q_le_C hG (ν.poly_height_instance.indeterminate_size_bound hG (i := i + 2) (b := b)) (hG.up hd (show i ≤ i + 3 by omega))
  exact ν.half_module.norm_add_le_of_le_padic_norm_bounds_and_embeddings hG h2 h1

theorem coefficient_extraction_size_bound (hu : ν.half_module.size u ≤ G^[i] b) (t : bounded_degree_index d) :
    ν.size (coefficient_extraction_linear_recurrence_and_polynomial_bounds d u t) ≤ G^[i + 2] b := by
  unfold coefficient_extraction_linear_recurrence_and_polynomial_bounds
  exact ν.coeff_coeff_size_bound hG hu _ _

theorem monomial_size_bound_monomial_size_bound_group_2 {k l : ℕ} (hk : k ≤ G^[i] b) (hl : l ≤ G^[i] b) :
    ν.half_module.size (monomial l (monomial k (1 : R))) ≤ G^[i + 2] b :=
  ν.poly_height_instance.monomial_size_bound_monomial_size_bound_group_3 hG (hG.up hl (by omega)) (ν.monomial_size_bound_monomial_size_bound_group_3 hG hk (ν.lam_ge_1 hG))

theorem monomial_pair_construction_size_bound (hn : n ≤ G^[i] b) (a : Fin (n + 1) × Fin (n - 1)) :
    ν.half_module.size (specific_monomial_is_polynomial R n a) ≤ G^[i + 2] b := by
  unfold specific_monomial_is_polynomial
  exact ν.monomial_size_bound_monomial_size_bound_group_2 hG ((Nat.lt_succ_iff.mp a.1.isLt).trans hn)
    ((a.2.isLt.le.trans (Nat.sub_le n 1)).trans hn)

theorem algebra_element_polynomial_eval_size_bound {S : Type} [CommRing S] [Algebra R S] (μ : subadditive_monotone_functional S)
    (hμ : ∀ r, μ.size (algebraMap R S r) ≤ ν.size r) {x y z : S} (hd : d ≤ G^[i] b)
    (hq : ν.half_module.size q ≤ G^[i] b) (hx : μ.size x ≤ G^[i] b) (hy : μ.size y ≤ G^[i] b) (hz : μ.size z ≤ G^[i] b) :
    μ.size (poly_homogeneous_eval d q x y z) ≤ G^[i + 8] b := by
  unfold poly_homogeneous_eval
  have moller_column_decomposition : d + 1 ≤ G^[i + 1] b :=
    le_trans (by simp) (hG.iterate_grow_power_bound (i := i) (b := b) (x := d + 1) (y := 1) (by omega) (by omega))
  refine hG.up (μ.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (i := i + 7) ?_ fun j hj => μ.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (i := i + 6) ?_ fun k hk => ?_) (by omega)
  · rw [Finset.card_range]
    exact hG.up moller_column_decomposition (by omega)
  · rw [Finset.card_range]
    exact hG.up ((Nat.sub_le _ _).trans moller_column_decomposition) (by omega)
  · have hj' := Finset.mem_range.mp hj
    have hk' := Finset.mem_range.mp hk
    have h_j_def : j ≤ G^[i + 2] b := hG.up ((show j ≤ d by omega).trans hd) (by omega)
    have factorial_divisibility_preservation : k ≤ G^[i + 2] b := hG.up ((show k ≤ d by omega).trans hd) (by omega)
    have h_extra_46 : d - k - j ≤ G^[i + 2] b := hG.up ((show d - k - j ≤ d by omega).trans hd) (by omega)
    have ha : μ.size (algebraMap R S ((q.coeff j).coeff k)) ≤ G^[i + 2] b := (hμ _).trans (ν.coeff_coeff_size_bound hG hq k j)
    have hy' := μ.two_pow_q_le_C hG (hG.up hy (show i ≤ i + 2 by omega)) factorial_divisibility_preservation
    have hz' := μ.two_pow_q_le_C hG (hG.up hz (show i ≤ i + 2 by omega)) h_j_def
    have hx' := μ.two_pow_q_le_C hG (hG.up hx (show i ≤ i + 2 by omega)) h_extra_46
    have h1 := μ.dual_scalar_mul_le hG (hG.up ha (show i + 2 ≤ i + 3 by omega)) hy'
    have h2 := μ.dual_scalar_mul_le hG h1 (hG.up hz' (by omega))
    exact μ.dual_scalar_mul_le hG h2 (hG.up hx' (by omega))

theorem polynomial_operation_size_bound (hd : d ≤ G^[i] b) (hq : ν.half_module.size q ≤ G^[i] b) (hw : ν.half_module.size w ≤ G^[i] b)
    (hu : ν.half_module.size u ≤ G^[i] b) (boolean_component_weight : ν.half_module.size v ≤ G^[i] b) :
    ν.half_module.size (poly_homogeneous_eval d q w u v) ≤ G^[i + 8] b := by
  have hμ : ∀ r, ν.half_module.size (algebraMap R R[X][Y] r) ≤ ν.size r := fun r => by
    rw [show algebraMap R R[X][Y] r = C (C r) by simp [Polynomial.algebraMap_apply]]
    exact (ν.poly_height_instance.height_C_le _).trans (ν.height_C_le r)
  exact ν.algebra_element_polynomial_eval_size_bound hG ν.half_module hμ hd hq hw hu boolean_component_weight

theorem determinant_size_bound {ι : Type} [Fintype ι] [DecidableEq ι] {r : gowers_sphere_energy_bounds ι → R} (hι : Nat.card ι ≤ G^[i] b)
    (hr : ∀ t, ν.size (r t) ≤ G^[i] b) (a : pair_with_distinct_indices ι) : ν.poly_height_instance.size (pair_polynomial_construction r a) ≤ G^[i + 5] b := by
  simp only [pair_polynomial_construction, tree_data_witt_verschiebung_filtration_2.teichmuller_polynomial]
  have hc : (Finset.univ : Finset ι).card ≤ G^[i + 3] b := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact hG.up hι (by omega)
  refine hG.up (ν.poly_height_instance.valuation_prod_le_prod hG hc fun l _ => ?_) (by omega)
  unfold tree_data_witt_verschiebung_filtration_2.branch_polynomial_from_map
  refine ν.poly_height_instance.size_ite_le_iterated_bound hG ?_ ?_
  · exact hG.up (ν.poly_height_instance.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ν.indeterminate_size_bound hG (i := i)) (hG.up (ν.constant_poly_size_bound hG (hr _)) (by omega))) (by omega)
  · exact ν.poly_height_instance.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG (ν.poly_height_instance.lam_ge_1 hG)
      (ν.poly_height_instance.dual_scalar_mul_le hG (hG.up (ν.constant_poly_size_bound hG (hr _)) (show i ≤ i + 1 by omega)) (ν.indeterminate_size_bound hG (i := i)))

theorem coeffwise_bound_implies_size_bound (hu : poly_degree_le d u) (hd : d ≤ G^[i] b)
    (hc : ∀ k l, ν.size ((u.coeff l).coeff k) ≤ G^[i] b) : ν.half_module.size u ≤ G^[i + 2] b := by
  refine ν.iterated_size_bound hG (fun k l h => ?_) hc
  have := hu k l h
  exact ⟨(show k ≤ d by omega).trans hd, (show l ≤ d by omega).trans hd⟩

end subadditive_monotone_functional

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
