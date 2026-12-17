module
public import Proofs.bounded_degree_ideal

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

omit [Fintype ι] [DecidableEq ι] in
theorem norm_ball_monotone_weighted_homogeneous_derivative_embedding {c c' : ℝ} (h : c ≤ c') (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : ideal_from_bounded_degree_elements p c Q ≤ ideal_from_bounded_degree_elements p c' Q :=
  Ideal.span_le.2 fun _ ⟨I, hI, e⟩ => Ideal.subset_span ⟨I, hI.trans h, e⟩

omit [Fintype ι] [DecidableEq ι] in
theorem D_in {c : ℝ} {I : spanning_communicator_condition dep} (h : degree_2 p 1 I ≤ c) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : D p K I Q ∈ ideal_from_bounded_degree_elements p c Q :=
  Ideal.subset_span ⟨I, h, rfl⟩

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem R_zero_is_unit (ω : ι → ℝ) : degree_2 p ω (0 : spanning_communicator_condition dep) = 0 := by simp [degree_2]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem weight_of_single_finsupp (v : tree_node_tree_pullback_submodule dep) (k : ℕ) : degree_2 p 1 (Finsupp.single v k) = k * dvd_map p v := by
  simp [degree_2, Finsupp.weight_single, nsmul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem mem_ball_self_2 {c : ℝ} (h : 0 ≤ c) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : Q ∈ ideal_from_bounded_degree_elements p c Q := by
  simpa [D_zero] using D_in (p := p) (I := (0 : spanning_communicator_condition dep)) (by simpa [R_zero_is_unit] using h) Q

omit [Fintype ι] [DecidableEq ι] in
theorem ghost_component_nonneg (a : spanning_communicator_condition dep) : 0 ≤ degree_2 p 1 a := weighted_sum_nonneg_graded_ideal_witt_constructions (fun _ => by norm_num) a

theorem norm_additive_on_decomposition {I J L : spanning_communicator_condition dep} (h : iterated_power_tower_bounded_height_finiteness p L = iterated_power_tower_bounded_height_finiteness p I + iterated_power_tower_bounded_height_finiteness p J) :
    degree_2 p 1 L = degree_2 p 1 I + degree_2 p 1 J := by
  simp only [weight_one_eval_formula, h, Pi.add_apply, Nat.cast_add, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem derivative_in_ball (I J : spanning_communicator_condition dep) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    D p K I (D p K J Q) ∈ ideal_from_bounded_degree_elements p (degree_2 p 1 J + degree_2 p 1 I) Q := by
  rw [show D p K I (D p K J Q) = (D p K I * D p K J) Q from rfl, derivation_product_formula_graded_ideal_witt_constructions, LinearMap.sum_apply]
  refine Ideal.sum_mem _ fun L hL => ?_
  rw [LinearMap.smul_apply, smul_eq_C_mul]
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hL
  exact Ideal.mul_mem_left _ _ (D_in ((norm_additive_on_decomposition hL).le.trans (add_comm _ _).le) Q)

theorem derivative_shifts_ball {c : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : R ∈ ideal_from_bounded_degree_elements p c Q) (I : spanning_communicator_condition dep) :
    D p K I R ∈ ideal_from_bounded_degree_elements p (c + degree_2 p 1 I) Q := by
  induction h using Submodule.span_induction generalizing I with
  | mem x hx =>
    obtain ⟨J, left_kernel_of_one_minus_eps, rfl⟩ := hx
    exact norm_ball_monotone_weighted_homogeneous_derivative_embedding (by linarith) Q (derivative_in_ball I J Q)
  | zero => simp
  | add x y _ _ hx hy => simpa only [map_add] using Ideal.add_mem _ (hx I) (hy I)
  | smul A x _ hx =>
    rw [smul_eq_mul, D_mul_eq_sum_antidiagonal]
    refine Ideal.sum_mem _ fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
    refine Ideal.mul_mem_left _ _ (norm_ball_monotone_weighted_homogeneous_derivative_embedding ?_ Q (hx q.2))
    rw [← hq', total_degree_add]
    linarith [ghost_component_nonneg (p := p) q.1]

theorem iterated_deriv_apply_in_weighted_type (I : spanning_communicator_condition dep) (k : ℕ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    (D p K I ^ k) Q ∈ ideal_from_bounded_degree_elements p (k * degree_2 p 1 I) Q := by
  induction k with
  | zero => simpa using mem_ball_self_2 (p := p) le_rfl Q
  | succ k ih => simpa [pow_succ', add_mul] using derivative_shifts_ball ih I

theorem iterated_deriv_decreases_weight (I : spanning_communicator_condition dep) (k : ℕ) {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) :
    (D p K I ^ k) Q ∈ weight_eq_submodule p dep K 1 (γ - k * degree_2 p 1 I) := by
  induction k with
  | zero => simpa using h
  | succ k ih => simpa [pow_succ', add_mul, sub_add_eq_sub_sub] using mem_set5_div_grade I ih

omit [Fintype ι] [DecidableEq ι] in
theorem weight_bound_nonneg_weighted_homogeneous_derivative_embedding {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (hQ : Q ≠ 0) (h : Q ∈ weight_eq_submodule p dep K 1 γ) : 0 ≤ γ := by
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hQ
  linarith [mem_gr_bner_basis_criterion.1 h a (mem_support_iff.2 ha), ghost_component_nonneg (p := p) a]

omit [Fact p.Prime] [Fintype ι] [DecidableEq ι] in
theorem monomial_in_weighted_type (ω : ι → ℝ) (a : spanning_communicator_condition dep) (c : K) :
    monomial a c ∈ weight_eq_submodule p dep K ω (degree_2 p ω a) := by
  intro b hb
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset hb)
  rfl

section adjusted_value
open Classical in
variable (p dep K) in
def comp (δ : ℝ) : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₗ[K] main_hypotheses_bundle_automorphic_transfer_framework_2 K dep :=
  weightedHomogeneousComponent (fun v : tree_node_tree_pullback_submodule dep => (1 : ι → ℝ) v.1.1 * dvd_map p v) δ

omit [Fintype ι] [DecidableEq ι] in
theorem mem_implies_is_weighted_homogeneous {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) :
    IsWeightedHomogeneous (fun v : tree_node_tree_pullback_submodule dep => (1 : ι → ℝ) v.1.1 * dvd_map p v) Q γ :=
  fun a ha => mem_gr_bner_basis_criterion.1 h a (mem_support_iff.2 ha)

omit [Fintype ι] [DecidableEq ι] in
theorem comp_same_degree_id {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) : comp p dep K γ Q = Q :=
  (mem_implies_is_weighted_homogeneous h).weightedHomogeneousComponent_same

omit [Fintype ι] [DecidableEq ι] in
theorem comp_vanishes_at_different_weight {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ δ : ℝ} (h : Q ∈ weight_eq_submodule p dep K 1 γ) (hδ : δ ≠ γ) :
    comp p dep K δ Q = 0 :=
  (mem_implies_is_weighted_homogeneous h).weightedHomogeneousComponent_ne δ hδ

theorem comp_product_in_span {c γ δ : ℝ} {Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (hQ : Q ∈ weight_eq_submodule p dep K 1 γ) (h : R ∈ ideal_from_bounded_degree_elements p c Q)
    (B : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : comp p dep K δ (R * B) ∈
      Submodule.span K
        {x | ∃ I : spanning_communicator_condition dep, degree_2 p 1 I ≤ c ∧ ∃ A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 δ, x = D p K I Q * A} := by
  induction h using Submodule.span_induction generalizing B with
  | mem x hx =>
    obtain ⟨I, hI, rfl⟩ := hx
    rw [B.as_sum, Finset.mul_sum, map_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rcases eq_or_ne (D p K I Q) 0 with h0 | h0
    · simp [h0]
    have hD := mem_set5_div_grade I hQ
    have hm := monomial_in_weighted_type (p := p) 1 a (B.coeff a)
    by_cases hδ : δ = γ - degree_2 p 1 I + degree_2 p 1 a
    · subst hδ
      rw [comp_same_degree_id (mem_set5_mul_add_grade hD hm)]
      refine Submodule.subset_span
        ⟨I, hI, monomial a (B.coeff a), mem_closed_sublevel_iff.2 fun a' ha' => ?_, rfl⟩
      linarith [mem_gr_bner_basis_criterion.1 hm a' ha', weight_bound_nonneg_weighted_homogeneous_derivative_embedding h0 hD]
    · rw [comp_vanishes_at_different_weight (mem_set5_mul_add_grade hD hm) hδ]; exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ hx hy => simpa only [add_mul, map_add] using Submodule.add_mem _ (hx B) (hy B)
  | smul A x _ hx => rw [smul_eq_mul, mul_assoc, mul_left_comm]; exact hx _
end adjusted_value

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
