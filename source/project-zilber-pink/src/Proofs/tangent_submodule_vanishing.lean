import Proofs.polynomial_interpolation_transfer
import Proofs.chart_directional_derivative
import Proofs.bounded_function_subalgebra

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
open Matrix Module Topology
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (analytic_on_chart_iff)

theorem perm_from_sum_elim (lie_hypotheses_imply_charts_automorphic_forms_approximation_3 : good_tuple_structure_polynomial_representation_and_determinant_solvers.holomorphic_chart_existence) {D : data_bundle_almost_complex_lattice_automorphic} (C : D.galois_descent_data_approximation_admissibility) (c : group_action_analytic_solution.chart_data_structure D) {U y} (n : D.compatible_tau_lie U y) : ∃ T : Submodule ℂ (Fin c.N → ℂ),
    finrank ℂ T = D.product_height U y ∧ ∀ g, D.smooth_decay_condition g → (∀ x ∈ D.shifted_set U y, g x = 0) → ∀ v ∈ T, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) v = 0 := by
  have b := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨r, Φ, height_zero_real, e, m, d, i⟩ := lie_hypotheses_imply_charts_automorphic_forms_approximation_3 D 3 _ _ _ three_pos dvd_rfl b U y n
  have B := Metric.ball_mem_nhds (0 : Fin (D.product_height U y) → ℂ) height_zero_real
  have ψ : HasFDerivAt (fun w => c.cd (Φ w)) (fderiv ℂ (fun w => c.cd (Φ w)) 0) 0 := (differentiableAt_pi.2 fun p =>
    (d (c.cd · p) ((analytic_on_chart_iff c).2 ((differentiable_apply p).differentiableOn.congr fun v h =>
      congrFun (c.bij.1 v h).2 p))).differentiableAt B).hasFDerivAt
  generalize fderiv ℂ (fun w => c.cd (Φ w)) 0 = T at ψ
  have k : ∀ g, D.smooth_decay_condition g → HasFDerivAt (fun w => g (Φ w)) ((fderiv ℂ (fun v => g (c.pt v)) (c.cd y)).comp T) 0 := fun g h =>
    (HasFDerivAt.comp (g := fun v => g (c.pt v)) 0 (by rw [e]; exact (((analytic_on_chart_iff c).1 h).differentiableAt
      (c.op.1.mem_nhds (c.bij.2 y n.1).1)).hasFDerivAt) ψ).congr_of_eventuallyEq (Filter.mem_of_superset B fun w a =>
        congrArg g (c.bij.2 _ (m w a).1).2.1.symm)
  refine ⟨T.toLinearMap.range, (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun v z => ?_)).trans
    (finrank_fin_fun ℂ), ?_⟩
  · let L : (Fin (D.product_height U y + 1) → ℂ) →L[ℂ] Fin (D.product_height U y) → ℂ := .pi fun p => .proj p.succ
    have := ((hasFDerivAt_apply (𝕜 := ℂ) 0 0).const_add (1 : ℂ)).smul (HasFDerivAt.comp (0 : Fin (D.product_height U y + 1) → ℂ)
      (hasFDerivAt_pi.2 fun j => k _ (b.jet_implies j).1) L.hasFDerivAt)
    refine congrArg Fin.tail (i 1 one_ne_zero (a₁ := Fin.cons 0 v) (a₂ := 0) ((DFunLike.congr_fun this.fderiv _).trans
      (.trans (funext fun j => ?_) (map_zero _).symm)))
    simp [show L (Fin.cons 0 v) = v from rfl, show T v = 0 from z]
  rintro g h z _ ⟨v, rfl⟩
  exact DFunLike.congr_fun ((k g h).unique ((hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq
    (Filter.mem_of_superset B fun w a => z _ (m w a)))) v

theorem tangent_space_def {S : zeta_measure_structure} (lie_hypotheses_imply_charts_automorphic_forms_approximation_3 : good_tuple_structure_polynomial_representation_and_determinant_solvers.holomorphic_chart_existence) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (h_algebraic_props : algebraic_properties) : auxiliary_condition_b S := fun _ =>
  ⟨0, fun D Γ M w Ξ Y s 𝔇 β h x δ _ ch dl _ U y₀ n _ => by
  classical
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨ω, hω⟩ := lift_basis_to_chart_coordinates c L.lie_algebra_property_instance L.lie_instance ch.growth_rate_existence.1
  have ho := fun r => ((h_algebraic_props D M w).2.1 r).1
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ m, P m ↔ ∃ (g : Fin m → PerfectoidData D M w) (j : Fin m → var_index_type D), (∀ a, (∃ k, g a ∈ upper_triangle_function M w Γ k) ∧
      ∀ y ∈ D.shifted_set U y₀, of_Over_pair (g a) y = 0) ∧ ∃ y ∈ D.shifted_set U y₀, of_Over_pair (of fun a b => δ (j b) (g a)).det y ≠ 0 := ⟨_, fun _ => .rfl⟩
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ m, P m → m + D.product_height U y₀ ≤ W.derivation_as_end D := fun m p => by
    obtain ⟨g, j, g1, y, u, z⟩ := (hP m).1 p
    obtain ⟨n', e⟩ := (galois_gl_finite_fiber_3 D U y₀ n).1 y u
    obtain ⟨T, t1, t2⟩ := perm_from_sum_elim lie_hypotheses_imply_charts_automorphic_forms_approximation_3 (S.C D) c n'
    have := (show LinearIndependent ℂ fun a => (⟨(fderiv ℂ (fun v => of_Over_pair (g a) (c.pt v)) (c.cd y)).toLinearMap,
      (Submodule.mem_dualAnnihilator _).2 (t2 _ (ho _) fun x v => (g1 a).2 x ⟨v.1, sub_add_sub_cancel x y y₀ ▸ add_mem v.2 u.2⟩)⟩ :
        T.dualAnnihilator) from Fintype.linearIndependent_iff.2 fun a o => by
      rw [evaluation_eq_specialization u.1, AlgHom.map_det] at z
      refine congrFun (eq_zero_of_vecMul_eq_zero z (funext fun b => ?_))
      choose k hk using fun a => (g1 a).1
      have o' : ∑ i, a i • (Fin.cons (k i * of_Over_pair (g i) y) fun p => W.prime_span_is_prime D (β p) (of_Over_pair (g i)) y : var_index_type D → ℂ) = 0 := funext
        (Fin.cases (by simp [fun i => (g1 i).2 y u]) fun p => by
          simpa [← hω, fun i => chart_directional_derivative_equals_fderiv c u.1 (ω p) (((analytic_on_chart_iff c).1 (ho (g i))).differentiableAt
            (c.op.1.mem_nhds (c.bij.2 y u.1).1))] using congrArg (·.1 (ω p)) o)
      have := congrArg (fun v => h y * cramer (of fun j => (Fin.cons (s y j) fun p => W.prime_span_is_prime D (β p) (s · j) y : var_index_type D → ℂ))ᵀ v (j b)) o'
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, mul_zero, Finset.mul_sum,
        smul_eq_mul] at this
      refine (Finset.sum_congr rfl fun i _ => ?_).trans this
      rw [mul_left_comm, cramer_transpose_apply]
      exact congrArg _ ((evaluation_eq_specialization u.1 _).symm.trans ((dl (j b)).2 _ _ (Submodule.span_mono (by
        exact fun _ ⟨f, p, q⟩ => ⟨f, ⟨p.1, fun γ o => p.2 γ (ch.tag_of.1.2.2.1 o)⟩, q⟩) (hk i)) y u.1))).fintype_card_le_finrank
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq T
    have := (lifted_basis_is_independent c L.lie_algebra_property_instance L.lie_instance ch.growth_rate_existence.1 hω).2
    simp only [Fintype.card_fin, finrank_fin_fun] at *
    omega
  obtain ⟨m, p, q⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => ¬ P m) (not_not.2 ((hP 0).2 ⟨default, default,
    fun a => a.elim0, y₀, ⟨n.1, sub_self y₀ ▸ zero_mem _⟩, by rw [evaluation_eq_specialization n.1]; simp⟩)) ⟨W.derivation_as_end D + 1, fun p => by have := extract_witness_from_existential_bounded_field_degree_framework _ p; omega⟩
  obtain ⟨g, j, g1, y, u, z⟩ := (hP m).1 (not_not.1 p)
  refine ⟨Finset.univ.image j, (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin m)) _).trans
    (extract_witness_from_existential_bounded_field_degree_framework m (not_not.1 p)), fun k g₀ a b i => ((le_H_plus_one_times_pi D U y₀ n).2.2.2.2.2.2.2.1 _ _ (ho _) (ho _) fun y u => by_contra fun o =>
      q ((hP _).2 ⟨Fin.cons g₀ g, Fin.cons i j, Fin.cases ⟨⟨k, a⟩, fun y u => (b y u).1⟩ g1, y, u, fun z => o ?_⟩)).resolve_right
        fun o => z (o y u)⟩
  rw [evaluation_eq_specialization u.1, det_succ_row_zero, Fin.sum_univ_succ, map_add, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [map_mul, map_mul, mul_assoc]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_left ((evaluation_eq_specialization u.1 _).symm.trans
      ((b y u).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))) _), add_zero, Fin.val_zero, pow_zero, one_mul, map_mul] at z
  rw [evaluation_eq_specialization u.1, evaluation_eq_specialization u.1]
  exact z⟩

end almost_complex_lattice_automorphic.analytic_functions_and_graded_rings.A
