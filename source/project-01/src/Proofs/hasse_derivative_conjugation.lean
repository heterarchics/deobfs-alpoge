module
public import Proofs.poly_variable_substitution

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : tree_node_tree_pullback_submodule dep}

theorem hasse_derivative_product_rule (x : tree_node_tree_pullback_submodule dep) (Q R : computable_with_exp_bound K dep) :
    D p K (Finsupp.single x 1) (Q * R) = Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  rw [derivative_single_variable_expansion x (Q * R), derivative_single_variable_expansion x Q, derivative_single_variable_expansion x R, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [pderiv_mul]
  ring

omit [Fintype ι] in
theorem hasse_derivative_single_in_ideal (hy : y.1.2 + 1 = dep y.1.1) (x u : tree_node_tree_pullback_submodule dep) :
    D p K (Finsupp.single x 1) (X u) ∈ exists_nonvanishing_homogeneous K y := by
  refine supported_mono ?_ (derivative_single_variable_cases x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have := u.2
  rw [← h1] at this
  omega

theorem hasse_derivative_preserves_ideal (hy : y.1.2 + 1 = dep y.1.1) (x : tree_node_tree_pullback_submodule dep) {a : computable_with_exp_bound K dep} (ha : a ∈ exists_nonvanishing_homogeneous K y) :
    D p K (Finsupp.single x 1) a ∈ exists_nonvanishing_homogeneous K y := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact hasse_derivative_single_in_ideal hy x u
  | algebraMap c =>
    rw [derivative_single_variable_expansion]
    exact sum_mem fun u _ => by rw [algebraMap_eq, pderiv_C, mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [hasse_derivative_product_rule]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem hasse_derivative_eq_pderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : computable_with_exp_bound K dep) : D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [derivative_single_variable_expansion, Finset.sum_eq_single y, (derivative_single_variable_cases y y).1 rfl, one_mul]
  · intro u _ hu
    rw [(derivative_single_variable_cases y u).2.1, zero_mul]
    by_contra h
    obtain ⟨h1, h2⟩ := not_or.1 h
    have h1 : u.1.1 = y.1.1 := not_not.1 h1
    have := u.2
    rw [h1] at this
    exact hu (Subtype.ext (Prod.ext h1 (by omega)))
  · simp

variable (K y) in
def conj (E : Module.End K (computable_with_exp_bound K dep)) : Polynomial (exists_nonvanishing_homogeneous K y) →+ Polynomial (exists_nonvanishing_homogeneous K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conj_apply_hasse_derivative_conjugation_saturation (E : Module.End K (computable_with_exp_bound K dep)) (f : Polynomial (exists_nonvanishing_homogeneous K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conj_iterate (E : Module.End K (computable_with_exp_bound K dep)) (i : ℕ) (Q : computable_with_exp_bound K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', ih, conj_apply_hasse_derivative_conjugation_saturation, eval_theta_inverse, pow_succ', Module.End.mul_apply]

theorem conj_hasse_derivative_is_ring_hom (hy : y.1.2 + 1 = dep y.1.1) (x : tree_node_tree_pullback_submodule dep) : derivation_on_polynomial_ring (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by
    rw [conj_apply_hasse_derivative_conjugation_saturation, conj_apply_hasse_derivative_conjugation_saturation, conj_apply_hasse_derivative_conjugation_saturation, map_mul, hasse_derivative_product_rule, map_add, map_mul, map_mul, theta_eval_inverse, theta_eval_inverse]
  const a := ⟨⟨_, hasse_derivative_preserves_ideal hy x a.2⟩, by rw [conj_apply_hasse_derivative_conjugation_saturation, eval_const_eq_id]; exact theta_sends_subalgebra_to_C ⟨_, hasse_derivative_preserves_ideal hy x a.2⟩⟩
  var := ⟨⟨_, hasse_derivative_single_in_ideal hy x y⟩, by rw [conj_apply_hasse_derivative_conjugation_saturation, eval_var_eq_X]; exact theta_sends_subalgebra_to_C ⟨_, hasse_derivative_single_in_ideal hy x y⟩⟩

theorem iterated_derivative_weight_bound {ω : ι → ℝ} {γ : ℝ} {Q : computable_with_exp_bound K dep} (h : Q ∈ weight_eq_submodule p dep K ω γ) (I : spanning_communicator_condition dep) (i : ℕ) :
    (D p K I ^ i) Q ∈ weight_eq_submodule p dep K ω (γ - i * degree_2 p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
    exact derivative_mem_valuation_set_graded_ideal_witt_constructions_3 I ih

omit [Fintype ι] [DecidableEq ι] in
theorem at_y_eq_one (hy : y.1.2 + 1 = dep y.1.1) : adjugate_times_eval p y = 1 := by
  rw [adjugate_times_eval, hy, div_self (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))]

theorem linear_in_measure {ω : ι → ℝ} {I J : spanning_communicator_condition dep} {k : ℕ} (h : iterated_power_tower_bounded_height_finiteness p J = k • iterated_power_tower_bounded_height_finiteness p I) :
    degree_2 p ω J = k * degree_2 p ω I := by
  rw [weight_one_eval_formula, weight_one_eval_formula, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
  ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem iterated_derivative_in_span_ideal (I : spanning_communicator_condition dep) (i : ℕ) {c : ℝ} (h : i * degree_2 p 1 I ≤ c) (Q : computable_with_exp_bound K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : spanning_communicator_condition dep, degree_2 p 1 J ≤ c ∧ x = D p K J Q} := by
  have hE := deriv_pow_mem_span_mul_ball (p := p) (K := K) I i
  generalize D p K I ^ i = E at hE
  induction hE using Submodule.span_induction with
  | mem E hE =>
    obtain ⟨J, left_kernel_of_one_minus_eps, rfl⟩ := hE
    exact Ideal.subset_span ⟨J, (linear_in_measure left_kernel_of_one_minus_eps).trans_le h, rfl⟩
  | zero => exact zero_mem _
  | add E E' _ _ hE h_k_exists_2 => exact add_mem hE h_k_exists_2
  | smul a E _ hE =>
    rw [LinearMap.smul_apply, smul_eq_C_mul]
    exact Ideal.mul_mem_left _ _ hE

theorem posdef_matrix_cholesky [CharP K p] {y : tree_node_tree_pullback_submodule dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : tree_node_tree_pullback_submodule dep, adjugate_times_eval p x * p = 1 ∧ ∀ Q : computable_with_exp_bound K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, j⟩, hj⟩ := y
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy0
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hy' : j + 1 + 1 = dep l := hy
    change (p : ℝ) ^ (j + 1) / (p : ℝ) ^ dep l * p = 1
    rw [← hy', div_mul_eq_mul_div, ← pow_succ, div_self (pow_ne_zero _ hp)]
  · rw [divided_power_operator_frobenius l j 1 hj]
    exact hasse_derivative_eq_pderiv hy Q

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
