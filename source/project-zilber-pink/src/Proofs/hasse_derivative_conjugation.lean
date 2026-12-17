module
public import Proofs.theta_epsilon_separation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

section ring
variable {K : Type} [CommRing K] {y : tree_node_tree_pullback_submodule dep}

theorem derivation_leibniz_single_graded_ideal_witt_constructions (x : tree_node_tree_pullback_submodule dep) (Q R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    D p K (Finsupp.single x 1) (Q * R) =
      Q * D p K (Finsupp.single x 1) R + R * D p K (Finsupp.single x 1) Q := by
  simp only [derivative_of_single_finsupp_expansion x (Q * R), derivative_of_single_finsupp_expansion x Q, derivative_of_single_finsupp_expansion x R, pderiv_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Fintype.sum_congr _ _ fun u => by ring

omit [Fintype ι] in
theorem derivation_single_in_ideal (hy : y.1.2 + 1 = dep y.1.1) (x u : tree_node_tree_pullback_submodule dep) :
    D p K (Finsupp.single x 1) (X u) ∈ bounded_prime_predicate K y := by
  refine supported_mono ?_ (derivation_single_on_X x u).2.2
  rintro t ⟨h1, h2⟩ rfl
  have hu := u.2
  rw [← h1] at hu
  omega

theorem derivation_preserves_ideal_hasse_derivative_conjugation_saturation (hy : y.1.2 + 1 = dep y.1.1) (x : tree_node_tree_pullback_submodule dep) {a : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep}
    (ha : a ∈ bounded_prime_predicate K y) : D p K (Finsupp.single x 1) a ∈ bounded_prime_predicate K y := by
  have h1 := derivation_leibniz_single_graded_ideal_witt_constructions (p := p) x (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) 1
  rw [mul_one, one_mul] at h1
  have h0 : D p K (Finsupp.single x 1) 1 = 0 := by linear_combination -h1
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨u, -, rfl⟩ := ha; exact derivation_single_in_ideal hy x u
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, h0, smul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | mul a b ha' hb' ha hb => rw [derivation_leibniz_single_graded_ideal_witt_constructions]; exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

theorem derivation_equals_pderiv (hy : y.1.2 + 1 = dep y.1.1) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    D p K (Finsupp.single y 1) Q = pderiv y Q := by
  rw [derivative_of_single_finsupp_expansion, Fintype.sum_eq_single y, (derivation_single_on_X y y).1 rfl, one_mul]
  intro u hu
  refine mul_eq_zero_of_left ((derivation_single_on_X y u).2.1 (or_iff_not_imp_left.2 fun h => ?_)) _
  have hl := not_not.1 h
  have hu' := u.2
  rw [hl] at hu'
  exact lt_of_le_of_ne (by omega) fun e => hu (Subtype.ext (Prod.ext hl e))

variable (K y) in
def conj (E : Module.End K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) : Polynomial (bounded_prime_predicate K y) →+ Polynomial (bounded_prime_predicate K y) :=
  AddMonoidHom.mk' (fun f => θ K y (E (ε K y f))) fun f g => by rw [map_add, map_add, map_add]

omit [Fintype ι] in
theorem conj_apply_hasse_derivative_conjugation_saturation (E : Module.End K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (f : Polynomial (bounded_prime_predicate K y)) :
    conj K y E f = θ K y (E (ε K y f)) := rfl

omit [Fintype ι] in
theorem conjugation_iterate_theta (E : Module.End K (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep)) (i : ℕ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    (conj K y E)^[i] (θ K y Q) = θ K y ((E ^ i) Q) := by
  have h : Function.Semiconj (θ K y) E (conj K y E) := fun Q => by rw [conj_apply_hasse_derivative_conjugation_saturation, epsilon_theta_left_inverse]
  rw [← (h.iterate_right i).eq, Module.End.pow_apply]

theorem conjugated_derivation_multiplicative (hy : y.1.2 + 1 = dep y.1.1) (x : tree_node_tree_pullback_submodule dep) :
    principal_element_conditions (conj K y (D p K (Finsupp.single x 1))) where
  mul f g := by simp only [conj_apply_hasse_derivative_conjugation_saturation, map_mul, derivation_leibniz_single_graded_ideal_witt_constructions, map_add, theta_epsilon_right_inverse]
  const a := ⟨⟨_, derivation_preserves_ideal_hasse_derivative_conjugation_saturation hy x a.2⟩, by rw [conj_apply_hasse_derivative_conjugation_saturation, epsilon_maps_constant]; exact theta_on_ideal_element ⟨_, _⟩⟩
  var := ⟨⟨_, derivation_single_in_ideal hy x y⟩, by rw [conj_apply_hasse_derivative_conjugation_saturation, epsilon_maps_polynomial_X]; exact theta_on_ideal_element ⟨_, _⟩⟩

theorem iterated_deriv_shifts_weight {ω : ι → ℝ} {γ : ℝ} {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : Q ∈ weight_eq_submodule p dep K ω γ) (I : spanning_communicator_condition dep)
    (i : ℕ) : (D p K I ^ i) Q ∈ weight_eq_submodule p dep K ω (γ - i * degree_2 p ω I) := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    have e : γ - ↑(i + 1) * degree_2 p ω I = γ - i * degree_2 p ω I - degree_2 p ω I := by push_cast; ring
    rw [pow_succ', Module.End.mul_apply, e]
    exact mem_set5_div_grade I ih

omit [Fintype ι] [DecidableEq ι] in
theorem unit_normalization_for_special_pair (hy : y.1.2 + 1 = dep y.1.1) : dvd_map p y = 1 := by
  rw [dvd_map, hy]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))

theorem weight_linear_in_scaling {ω : ι → ℝ} {I J : spanning_communicator_condition dep} {k : ℕ} (h : iterated_power_tower_bounded_height_finiteness p J = k • iterated_power_tower_bounded_height_finiteness p I) :
    degree_2 p ω J = k * degree_2 p ω I := by
  rw [weight_one_eval_formula, weight_one_eval_formula, h, Finset.mul_sum]
  exact Fintype.sum_congr _ _ fun l => by simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
end ring

variable {K : Type} [Field K] [Infinite K]

theorem iterated_deriv_in_spanned_ideal (I : spanning_communicator_condition dep) (i : ℕ) {c : ℝ} (h : i * degree_2 p 1 I ≤ c) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :
    (D p K I ^ i) Q ∈ Ideal.span {x | ∃ J : spanning_communicator_condition dep, degree_2 p 1 J ≤ c ∧ x = D p K J Q} := by
  have hS : {E | ∃ J : spanning_communicator_condition dep, iterated_power_tower_bounded_height_finiteness p J = i • iterated_power_tower_bounded_height_finiteness p I ∧ E = D p K J} ⊆
      ((Ideal.span {x | ∃ J : spanning_communicator_condition dep, degree_2 p 1 J ≤ c ∧ x = D p K J Q}).restrictScalars K).comap
        (LinearMap.applyₗ Q) := by
    rintro _ ⟨J, left_kernel_of_one_minus_eps, rfl⟩
    show D p K J Q ∈ Ideal.span _
    exact Ideal.subset_span ⟨J, (weight_linear_in_scaling left_kernel_of_one_minus_eps).trans_le h, rfl⟩
  exact Submodule.span_le.2 hS (div_power_span_property (p := p) (K := K) I i)

theorem posdef_matrix_cholesky [CharP K p] {y : tree_node_tree_pullback_submodule dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0) :
    ∃ x : tree_node_tree_pullback_submodule dep, dvd_map p x * p = 1 ∧
      ∀ Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep, (D p K (Finsupp.single x 1) ^ p) Q = pderiv y Q := by
  obtain ⟨⟨l, _ | j⟩, hj⟩ := y
  · exact (hy0 rfl).elim
  refine ⟨⟨(l, j), by dsimp only at hj ⊢; omega⟩, ?_, fun Q => ?_⟩
  · rw [← unit_normalization_for_special_pair (p := p) hy]
    simp only [dvd_map, div_mul_eq_mul_div, ← pow_succ]
  · rw [frobenius_div_power_coeff l j 1 hj]
    exact derivation_equals_pderiv hy Q

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.hasse_derivative_conjugation_saturation
