module
public import Proofs.divided_power_submodule
import Proofs.hasse_derivative_conjugation

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]

variable (p) in
def ideal_from_degree_bound (c : ℝ) (Q : computable_with_exp_bound K dep) : Ideal (computable_with_exp_bound K dep) := Ideal.span {x | ∃ I : grid_index_type dep, dual_vector_sum_formula p 1 I ≤ c ∧ x = D p K I Q}

theorem ideal_membership_reduction [CharP K p] [Infinite K] {y : tree_node_tree_pullback_submodule dep} (hy : y.1.2 + 1 = dep y.1.1) (hy0 : y.1.2 ≠ 0)
    {Q : computable_with_exp_bound K dep} {γ : ℝ} (hQ : Q ≠ 0) (hγ : Q ∈ weight_eq_submodule p dep K 1 γ) (hp : γ < p) :
    ∃ Q₁ γ₁, Q₁ ≠ 0 ∧ Q₁ ∈ weight_eq_submodule p dep K 1 γ₁ ∧ γ₁ ≤ (γ + 1) * γ ∧ Q₁ ∈ ideal_from_degree_bound p 1 Q ∧
      Q₁ ∈ supported K {u : tree_node_tree_pullback_submodule dep | u ≠ y} := by
  obtain ⟨x, hx, hxp⟩ := hasse_derivative_conjugation_saturation.alg_closed_root_near_val (p := p) (K := K) hy hy0
  set E := D p K (Finsupp.single x 1) with hE
  set f := hasse_derivative_conjugation_saturation.θ K y Q with hf
  have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hQ (by rw [← hasse_derivative_conjugation_saturation.eval_theta_inverse (y := y) Q, ← hf, h, map_zero])
  have hdy : (1 : ι → ℝ) y.1.1 * monomial_weight p y = 1 := by rw [hasse_derivative_conjugation_saturation.at_y_eq_one hy, Pi.one_apply, one_mul]
  have hdx : dual_vector_sum_formula p 1 (Finsupp.single x 1) = monomial_weight p x := by
    rw [hasse_derivative_conjugation_saturation.witt_vector_single_valuation, Pi.one_apply, Nat.cast_one, one_mul, one_mul]
  have hd : (f.natDegree : ℝ) ≤ γ := by
    have h0 : (f.coeff f.natDegree : computable_with_exp_bound K dep) ≠ 0 := fun h =>
      rational_in_zmultiples_implies_zero (Polynomial.leadingCoeff_eq_zero.1 (Subtype.ext h))
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have h1 := mem_valuation_set_iff_val_eq.1 (hasse_derivative_conjugation_saturation.coeff_weight_bound_hasse_derivative_conjugation_saturation_2 hγ f.natDegree) a ha
    have h2 := weighted_sum_nonneg_graded_ideal_witt_constructions (p := p) (ω := 1) (fun _ => zero_le_one) a
    rw [h1, hdy] at h2
    linarith
  have factorial_smul_divided_power : f.natDegree < p := by exact_mod_cast hd.trans_lt hp
  have : CharP (hasse_derivative_conjugation_saturation.twisted_all_steps_in_complement K y) p := charP_of_injective_algebraMap (algebraMap K (hasse_derivative_conjugation_saturation.twisted_all_steps_in_complement K y)).injective p
  have distance_triangle_ineq : hasse_derivative_conjugation_saturation.derivation_on_polynomial_ring (hasse_derivative_conjugation_saturation.conj K y E) := hasse_derivative_conjugation_saturation.conj_hasse_derivative_is_ring_hom hy x
  have bounded_integral_power_and_root (g : Polynomial (hasse_derivative_conjugation_saturation.twisted_all_steps_in_complement K y)) : (hasse_derivative_conjugation_saturation.conj K y E)^[p] g = Polynomial.derivative g := by
    rw [← hasse_derivative_conjugation_saturation.theta_eval_inverse g, hasse_derivative_conjugation_saturation.conj_iterate, hxp, hasse_derivative_conjugation_saturation.theta_commutes_with_derivative_hasse_derivative_conjugation_saturation_2]
  set M := Matrix.of fun i k : Fin (f.natDegree + 1) => ((hasse_derivative_conjugation_saturation.conj K y E)^[i] f).coeff k with hM
  refine ⟨(M.det : hasse_derivative_conjugation_saturation.twisted_all_steps_in_complement K y), ∑ i : Fin (f.natDegree + 1), (γ - i * monomial_weight p x - i), ?_, ?_, ?_, ?_, M.det.2⟩
  · exact fun h => distance_triangle_ineq.one_point_matrix_det_ne_zero bounded_integral_power_and_root rational_in_zmultiples_implies_zero factorial_smul_divided_power (Subtype.ext h)
  · have det_bound_divisibility : ((M.det : hasse_derivative_conjugation_saturation.twisted_all_steps_in_complement K y) : computable_with_exp_bound K dep) = ((hasse_derivative_conjugation_saturation.twisted_all_steps_in_complement K y).val.mapMatrix M).det :=
      AlgHom.map_det (hasse_derivative_conjugation_saturation.twisted_all_steps_in_complement K y).val M
    rw [det_bound_divisibility]
    refine hasse_derivative_conjugation_saturation.det_in_weight_space (c := fun k => (k : ℝ)) fun i k => ?_
    have := hasse_derivative_conjugation_saturation.coeff_weight_bound_hasse_derivative_conjugation_saturation_2 (y := y) (hasse_derivative_conjugation_saturation.iterated_derivative_weight_bound hγ (Finsupp.single x 1) i) k
    rwa [hdy, hdx, mul_one, ← hasse_derivative_conjugation_saturation.conj_iterate] at this
  · have h_diag_bound : 0 ≤ γ := (Nat.cast_nonneg _).trans hd
    calc ∑ i : Fin (f.natDegree + 1), (γ - i * monomial_weight p x - i) ≤ ∑ _i : Fin (f.natDegree + 1), γ :=
          Finset.sum_le_sum fun i _ => by
            have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
            have h2 := mul_nonneg h1 (weight_positive_graded_ideal_witt_constructions (p := p) x).le
            linarith
      _ = (f.natDegree + 1) * γ := by simp
      _ ≤ (γ + 1) * γ := by gcongr
  · obtain ⟨g, hg⟩ := hasse_derivative_conjugation_saturation.exists_coefficient_determinant_linear_combination fun i : Fin (f.natDegree + 1) => distance_triangle_ineq.degree_preserving_map_iterate_nat_degree_le f i
    rw [← hasse_derivative_conjugation_saturation.eval_const_eq_id, hM, hg, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, hasse_derivative_conjugation_saturation.conj_iterate, hasse_derivative_conjugation_saturation.eval_theta_inverse]
    refine Ideal.mul_mem_left _ _ (hasse_derivative_conjugation_saturation.iterated_derivative_in_span_ideal _ _ ?_ Q)
    have hi : ((i : ℕ) : ℝ) ≤ p := Nat.cast_le.2 (Nat.lt_succ_iff.1 i.2 |>.trans factorial_smul_divided_power.le)
    rw [hdx, ← hx, mul_comm]
    exact mul_le_mul_of_nonneg_left hi (weight_positive_graded_ideal_witt_constructions x).le

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
