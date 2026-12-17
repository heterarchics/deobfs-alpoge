module
public import Proofs.graded_witt_derivations
import Proofs.hasse_derivative_conjugation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {K : Type} [Field K]

variable (p) in
def ideal_from_bounded_degree_elements (c : ℝ) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) : Ideal (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :=
  Ideal.span {x | ∃ I : spanning_communicator_condition dep, degree_2 p 1 I ≤ c ∧ x = D p K I Q}

theorem existence_of_bounded_degree_nonzero_element [CharP K p] [Infinite K] {y : tree_node_tree_pullback_submodule dep} (hy : y.1.2 + 1 = dep y.1.1)
    (hy0 : y.1.2 ≠ 0)
    {Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ weight_eq_submodule p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ ideal_from_bounded_degree_elements p 1 Q ∧
      Q₁ ∈ supported K {u : tree_node_tree_pullback_submodule dep | u ≠ y} := by
  open hasse_derivative_conjugation_saturation in
  obtain ⟨x, hx, hxp⟩ := posdef_matrix_cholesky (p := p) (K := K) hy hy0
  have hdx : degree_2 p 1 (Finsupp.single x 1) = dvd_map p x := by simp [weight_of_single_finsupp]
  let T := conj K y (D p K (Finsupp.single x 1))
  have hT : principal_element_conditions T := conjugated_derivation_multiplicative hy x
  have h_cd_positive (g : Polynomial (bounded_prime_predicate K y)) : T^[p] g = Polynomial.derivative g := by
    rw [← theta_epsilon_right_inverse g, conjugation_iterate_theta, hxp, theta_commutes_with_derivative_hasse_derivative_conjugation_saturation_3]
  have is_match_at (i : ℕ) : T^[i] (θ K y Q) = θ K y ((D p K (Finsupp.single x 1) ^ i) Q) :=
    conjugation_iterate_theta _ i Q
  have rational_in_zmultiples_implies_zero : θ K y Q ≠ 0 := fun h => hQ (by simpa [h] using (epsilon_theta_left_inverse (y := y) Q).symm)
  have total_coeff_degree : ((θ K y Q).natDegree : ℝ) ≤ γ := by
    obtain ⟨a, ha⟩ := support_nonempty.2 fun h =>
      rational_in_zmultiples_implies_zero (Polynomial.leadingCoeff_eq_zero.1 (ZeroMemClass.coe_eq_zero.1 h))
    have h1 := mem_gr_bner_basis_criterion.1 (coeff_weight_bound_hasse_derivative_conjugation_saturation_3 hγ (θ K y Q).natDegree) a ha
    have h2 := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := 1) (fun _ => zero_le_one) a
    simp only [h1, Pi.one_apply, unit_normalization_for_special_pair hy, one_mul, mul_one] at h2
    linarith
  have hlt : (θ K y Q).natDegree < p := by exact_mod_cast total_coeff_degree.trans_lt hp
  haveI : CharP (bounded_prime_predicate K y) p := charP_of_injective_algebraMap' K p
  refine ⟨((Matrix.of fun i k : Fin ((θ K y Q).natDegree + 1) => (T^[i] (θ K y Q)).coeff k).det :
    main_hypotheses_bundle_automorphic_transfer_framework_2 K dep), ∑ i : Fin ((θ K y Q).natDegree + 1), (γ - i * dvd_map p x - i), fun h =>
    hT.one_point_det_ne_zero h_cd_positive rational_in_zmultiples_implies_zero hlt (ZeroMemClass.coe_eq_zero.1 h), ?_, ?_, ?_, Subtype.property _⟩
  · rw [← Subalgebra.coe_val, AlgHom.map_det]
    refine det_in_weighted_set (c := fun k => (k : ℝ)) fun i k => ?_
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Subalgebra.coe_val, is_match_at]
    convert coeff_weight_bound_hasse_derivative_conjugation_saturation_3 (y := y) (iterated_deriv_shifts_weight hγ (Finsupp.single x 1) i) k using 2
    simp [hdx, unit_normalization_for_special_pair hy]
  · have h_diag_bound_2 : 0 ≤ γ := (Nat.cast_nonneg _).trans total_coeff_degree
    refine (Finset.sum_le_card_nsmul _ _ γ fun i _ => ?_).trans ?_
    · nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ), (weight_positive_graded_ideal_witt_constructions (p := p) x).le]
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith) h_diag_bound_2
  · obtain ⟨g, hg⟩ := coefficient_matrix_determinant_as_linear_combination fun i : Fin ((θ K y Q).natDegree + 1) =>
      hT.differential_operator_iterate_degree_bound (θ K y Q) i
    have he := congrArg (ε K y) hg
    rw [epsilon_maps_constant, map_sum] at he
    rw [he]
    refine Ideal.sum_mem _ fun i _ => ?_
    simp only [map_smul, is_match_at, epsilon_theta_left_inverse]
    refine Ideal.mul_mem_left _ _ (iterated_deriv_in_spanned_ideal _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := by exact_mod_cast (Nat.lt_succ_iff.1 i.2).trans hlt.le
    rw [hdx]
    nlinarith [(weight_positive_graded_ideal_witt_constructions (p := p) x).le]

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
