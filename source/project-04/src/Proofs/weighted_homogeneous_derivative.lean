module
public import Proofs.degree_bound_ideal

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem monotone_in_c_weighted_homogeneous_derivative_embedding {c c' : ℝ} (h : c ≤ c') (Q : computable_with_exp_bound K dep) : ideal_from_degree_bound p c Q ≤ ideal_from_degree_bound p c' Q :=
  Ideal.span_mono fun _ ⟨I, hI, hx⟩ => ⟨I, hI.trans h, hx⟩

omit [Fintype ι] [DecidableEq ι] in
theorem D_in {c : ℝ} {I : grid_index_type dep} (h : max_fiber_cardinality p 1 I ≤ c) (Q : computable_with_exp_bound K dep) : D p K I Q ∈ ideal_from_degree_bound p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem zero_is_zero_graded_ideal_witt_constructions (ω : ι → ℝ) : max_fiber_cardinality p ω (0 : grid_index_type dep) = 0 := map_zero _

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem witt_vector_single_valuation (v : tree_node_tree_pullback_submodule dep) (k : ℕ) : max_fiber_cardinality p 1 (Finsupp.single v k) = k * monomial_weight p v :=
  (Finsupp.weight_single _ v k).trans (by rw [nsmul_eq_mul, Pi.one_apply, one_mul])

omit [Fintype ι] [DecidableEq ι] in
theorem mem_weighted_homogeneous_self {c : ℝ} (h : 0 ≤ c) (Q : computable_with_exp_bound K dep) : Q ∈ ideal_from_degree_bound p c Q := by
  have h0 : D p K (0 : grid_index_type dep) Q ∈ ideal_from_degree_bound p c Q := D_in (by rw [zero_is_zero_graded_ideal_witt_constructions]; exact h) Q
  rwa [diameter_zero] at h0

omit [Fintype ι] [DecidableEq ι] in
theorem weight_one_nonneg (a : grid_index_type dep) : 0 ≤ max_fiber_cardinality p 1 a := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => zero_le_one) a

theorem weight_one_additive {I J L : grid_index_type dep} (h : predicate_closed_under_iterate p L = predicate_closed_under_iterate p I + predicate_closed_under_iterate p J) : max_fiber_cardinality p 1 L = max_fiber_cardinality p 1 I + max_fiber_cardinality p 1 J := by
  rw [weighted_sum_fintype_formula, weighted_sum_fintype_formula, weighted_sum_fintype_formula, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h, Pi.add_apply, Nat.cast_add]
  ring

theorem derivative_weighted_homogeneous_composition (I J : grid_index_type dep) (Q : computable_with_exp_bound K dep) : D p K I (D p K J Q) ∈ ideal_from_degree_bound p (max_fiber_cardinality p 1 J + max_fiber_cardinality p 1 I) Q := by
  rw [← Module.End.mul_apply, hasse_derivative_product_formula, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  exact Ideal.mul_mem_left _ _ (D_in (by rw [weight_one_additive hL, add_comm]) Q)

theorem derivative_shifts_weighted_homogeneous {c : ℝ} {Q R : computable_with_exp_bound K dep} (h : R ∈ ideal_from_degree_bound p c Q) (I : grid_index_type dep) :
    D p K I R ∈ ideal_from_degree_bound p (c + max_fiber_cardinality p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, left_kernel_of_one_minus_eps, rfl⟩ := hx
    exact monotone_in_c_weighted_homogeneous_derivative_embedding (by linarith) Q (derivative_weighted_homogeneous_composition I J Q)
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, hasse_derivative_mul]
    refine Ideal.sum_mem _ fun q hq => Ideal.mul_mem_left _ _ (monotone_in_c_weighted_homogeneous_derivative_embedding ?_ Q (hx q.2))
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hq, weighted_sum_additive_in_finsupp]
    linarith [weight_one_nonneg (p := p) q.1]

theorem iterated_derivative_weighted_homogeneous (I : grid_index_type dep) (k : ℕ) (Q : computable_with_exp_bound K dep) : (D p K I ^ k) Q ∈ ideal_from_degree_bound p (k * max_fiber_cardinality p 1 I) Q := by
  induction k with
  | zero => simpa using mem_weighted_homogeneous_self le_rfl Q
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul]
    exact derivative_shifts_weighted_homogeneous ih I

theorem iterated_derivative_preserves_weighted_homogeneous (I : grid_index_type dep) (k : ℕ) {Q : computable_with_exp_bound K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) :
    (D p K I ^ k) Q ∈ weight_eq_submodule p dep K 1 (γ - k * max_fiber_cardinality p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem weighted_homogeneous_degree_nonneg {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ weight_eq_submodule p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := support_nonempty.2 hQ
  rw [← mem_valuation_set_iff_val_eq.1 h a ha]
  exact weight_one_nonneg a

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_in_weight_space (ω : ι → ℝ) (a : grid_index_type dep) (c : K) : monomial a c ∈ weight_eq_submodule p dep K ω (max_fiber_cardinality p ω a) := by
  classical
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  rfl

section cohomology_at_zero
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : computable_with_exp_bound K dep →ₗ[K] computable_with_exp_bound K dep :=
  weightedHomogeneousComponent (fun v : tree_node_tree_pullback_submodule dep => (1 : ι → ℝ) v.1.1 * monomial_weight p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem mem_implies_is_weighted_homogeneous {Q : computable_with_exp_bound K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule dep => (1 : ι → ℝ) v.1.1 * monomial_weight p v) Q γ :=
  fun a ha => mem_valuation_set_iff_val_eq.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem comp_same_degree_id {Q : computable_with_exp_bound K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) : comp p dep K γ Q = Q :=
  (mem_implies_is_weighted_homogeneous h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem comp_wrong_degree_zero {Q : computable_with_exp_bound K dep} {γ δ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) (hδ : δ ≠ γ) : comp p dep K δ Q = 0 :=
  (mem_implies_is_weighted_homogeneous h).weightedHomogeneousComponent_ne δ hδ

theorem comp_mul_decomposition {c γ δ : ℝ} {Q R : computable_with_exp_bound K dep} (hQ : Q ∈ weight_eq_submodule p dep K 1 γ) (h : R ∈ ideal_from_degree_bound p c Q) (B : computable_with_exp_bound K dep) :
    comp p dep K δ (R * B) ∈
      Submodule.span K {x | ∃ I : grid_index_type dep, max_fiber_cardinality p 1 I ≤ c ∧ ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    induction B using MvPolynomial.induction_on' with
    | add B B' hB hB' => rw [mul_add, map_add]; exact Submodule.add_mem _ hB hB'
    | monomial a b =>
      by_cases h0 : D p K I Q = 0
      · rw [h0, zero_mul, map_zero]; exact Submodule.zero_mem _
      have hD := derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I hQ
      have hx := mul_mem_valuation_set_graded_ideal_witt_constructions_4 hD (monomial_in_weight_space 1 a b)
      by_cases hδ : δ = γ - max_fiber_cardinality p 1 I + max_fiber_cardinality p 1 a
      · rw [← hδ] at hx
        rw [comp_same_degree_id hx]
        refine Submodule.subset_span ⟨I, hI, _, mem_closed_sublevel_iff.2 fun a' ha' => ?_, rfl⟩
        linarith [mem_valuation_set_iff_val_eq.1 (monomial_in_weight_space (p := p) 1 a b) a' ha', weighted_homogeneous_degree_nonneg h0 hD]
      · rw [comp_wrong_degree_zero hx hδ]; exact Submodule.zero_mem _
  | zero => rw [zero_mul, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul, map_add]; exact Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx =>
    rw [smul_eq_mul, mul_comm A, mul_assoc]
    exact hx _
end cohomology_at_zero

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
