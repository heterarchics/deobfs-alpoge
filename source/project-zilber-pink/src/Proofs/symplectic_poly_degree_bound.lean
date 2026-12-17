import Proofs.analytic_growth_bounds_4
import Proofs.polydisc_topology_properties

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
open almost_complex_lattice_automorphic Matrix Complex Filter Topology MvPolynomial

theorem height_of_evaluation {r r' b : ℕ} {P : MvPolynomial (Fin r) ℂ} {Q : Fin r → MvPolynomial (Fin r') ℂ} (p : P.totalDegree ≤ b)
    (h : ∀ l, (Q l).totalDegree ≤ b) : (aeval Q P).totalDegree ≤ b * b := by
  rw [aeval_def, eval₂_eq']
  refine totalDegree_finsetSum_le fun m hm => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun l _ => (totalDegree_pow _ _).trans
    (Nat.mul_le_mul_left _ (h l))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (((Finsupp.sum_fintype m (fun _ e => e) fun _ => rfl).symm.trans_le (le_totalDegree hm)).trans p)
theorem ev {r r' : ℕ} (P : MvPolynomial (Fin r) ℂ) (Q : Fin r → MvPolynomial (Fin r') ℂ) (x : V r') :
    eval x (aeval Q P) = eval (fun l => eval x (Q l)) P := by
  induction P using MvPolynomial.induction_on <;> simp_all
theorem error_bound_for_injective_evaluation {r : ℕ} {f : ℂ → V r} {f' : V r} (h : ∀ i, HasDerivAt (f · i) (f' i) 0) (P : MvPolynomial (Fin r) ℂ) :
    HasDerivAt (fun u => eval (f u) P) (∑ i, f' i * eval (f 0) (pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq => simpa only [map_add, mul_add, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.fun_mul (h i)).congr_deriv ?_
    simp [Derivation.leibniz, pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum, apply_ite, add_comm,
      mul_comm, mul_left_comm]

theorem existence_of_characterization_data (c2 : galois_descent_framework.structure_nonempty_galois_descent_framework) : rank_preserving_integrality := by
  intro D M M' b r r' q O O' ψ ψ' G G' S₀ S₁ Q hb dvd_map group_span_via_action f dq h b' l
  obtain ⟨K⟩ := c2 D
  obtain ⟨Ω, one_le_I_one, one_le_two_pow_nat⟩ := f.shift_deriv
  obtain ⟨Γ, g1, g2⟩ := f.gl_int_to_matrix_R
  have bound_iterated : 65536 ≤ b := hb
  have nb : (b + 2) * b ≤ b' := (evaluation_norm_bound (by omega) le_rfl le_rfl).2.2.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans ((rational_num_bound hb).trans l))
  have e : ∀ y ∈ O', ∀ P, eval (ψ' y) (aeval Q P) = eval (ψ y) P := fun y hy P => by
    rw [ev, ← funext (h y hy).2.2.1]
  have g : ∀ y ∈ O', nat_poly_bound_growth_bound_predicates b (‖y‖ + ‖ψ y‖) ≤ nat_poly_bound_growth_bound_predicates b' (‖y‖ + ‖ψ' y‖) := fun y hy => by
    have a := (h y hy).2.2.2
    have := norm_nonneg y
    have := norm_nonneg (ψ' y)
    have k_leq_R_bound : (65536 : ℝ) ≤ b := by exact_mod_cast bound_iterated
    refine le_trans ?_ (binomial_power_inequality (b := b) (by omega) (by nlinarith) nb (by positivity))
    rw [nat_poly_bound_growth_bound_predicates] at a
    rw [nat_poly_bound_growth_bound_predicates, pow_mul, pow_add]
    have integer_matrix_one : (b : ℝ) ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    have total_scale : 1 + ‖y‖ ≤ b * (1 + (‖y‖ + ‖ψ' y‖)) := by nlinarith
    generalize (b : ℝ) * (1 + (‖y‖ + ‖ψ' y‖)) = Z at a integer_matrix_one total_scale
    have power_p_minus_one_in_closure : Z ≤ Z ^ b := le_self_pow₀ (by linarith) (by omega)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [sq, ← mul_assoc, mul_comm]
    exact mul_le_mul (by nlinarith) integer_matrix_one (by linarith) (by nlinarith)
  refine ⟨⟨f.jet_implies.1.trans (by nlinarith), fun y hy => f.jet_implies.2 y (group_span_via_action hy)⟩, fun γ m u y hy => f.inv γ ((show D.tag_of M' ≤ D.tag_of M from
    Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 dvd_map).trans (a.2 i j)⟩) m) u y (group_span_via_action hy), fun y hy => f.fl y (group_span_via_action hy),
    ⟨fun j => of fun i k => ∑ l, pderiv j (Q l) * aeval Q (Ω l i k), fun j i k => totalDegree_finsetSum_le
      (s := Finset.univ) (f := fun l => pderiv j (Q l) * aeval Q (Ω l i k)) fun l _ =>
      (totalDegree_mul _ _).trans ((add_le_add ((pderiv_total_degree_bound_analytic_diophantine_approximation _ _).trans (dq l)) (height_of_evaluation (one_le_I_one l i k) dq)).trans (by nlinarith)),
      fun β e1 e2 i k => ?_⟩, ⟨Γ.map (aeval Q), fun i k => (height_of_evaluation (g1 i k) dq).trans (by nlinarith), fun y hy =>
      (g2 y (group_span_via_action hy)).trans (Matrix.ext fun i k => (e y hy _).symm)⟩,
    fun y hy i k => ⟨(f.to_onnf_abbrev y (group_span_via_action hy) i k).1.trans (g y hy), (f.to_onnf_abbrev y (group_span_via_action hy) i k).2.trans (g y hy)⟩⟩
  have h0 := e1.self_of_nhds
  have d : ∀ j, DifferentiableAt ℂ (fun u => ψ' (β u) j) 0 := fun j =>
    (((galois_descent_framework.matrix_flow_and_coordinate_transform.analyticity_equiv K (h _ h0).1).1 ((h _ h0).2.1 j)).differentiableAt.comp 0
      (base_structure_exists K (e1.mono fun u hu => (h _ hu).1) e2)).congr_of_eventuallyEq (e1.mono fun u hu => by
        show _ = ψ' (K.pt (K.cd (β u))) j; rw [(K.bij.2 _ (h _ hu).1).2.1])
  have c : ∀ l, deriv (fun u => ψ (β u) l) 0 = ∑ j, deriv (fun u => ψ' (β u) j) 0 * eval (ψ' (β 0)) (pderiv j (Q l)) := fun l =>
    (EventuallyEq.deriv_eq (e1.mono fun u hu => (h _ hu).2.2.1 l)).trans
      (error_bound_for_injective_evaluation (f := fun u => ψ' (β u)) (fun j => (d j).hasDerivAt) (Q l)).deriv
  rw [one_le_two_pow_nat β (e1.mono fun u hu => group_span_via_action hu) e2]
  refine congrArg (fun X : algebraic_structure_data_centralizer_adjoin_approximation q => (G (β 0) * X : complex_matrix_analytic_diophantine_approximation D.n q) i k) (Matrix.ext fun i k => ?_)
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, of_apply, map_sum, map_mul, e _ h0, c, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.symplectic_change_of_basis
