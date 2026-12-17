import Proofs.smooth_deriv_bounds
import Proofs.algebraic_elimination_height
import Proofs.integral_coeff_homogeneity
import Proofs.algebraic_closure_nullstellensatz
import Proofs.equivariant_homomorphism
set_option autoImplicit false
noncomputable section

namespace almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
open Matrix Complex Filter Topology
open MvPolynomial hiding funext
open W (structure_ambient_group_axioms bounded_integral_element_conjecture_hypothesis_coercions integrality_conditions_main)
open W.scaled_power_adjoin_integral
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (analytic_on_chart_iff analytic_implies_continuous_galois_analytic_approximation zero_mem_V)
open almost_complex_lattice_automorphic.transfer_structure_congruence.Ab (lam apply_group_element_at_index)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C)

theorem lie_algebra_map_preserves_property (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) {D₀ D : data_bundle_almost_complex_lattice_automorphic} (c₀ : chart_data_structure D₀) (c : chart_data_structure D) {g : Matrix (Fin D.n) (Fin D₀.n) ℝ}
    (a : ∀ x, g * ad D₀.L ℝ x = ad D.L ℝ (g *ᵥ x) * g) (b : ∀ y ∈ D₀.X, g *ᵥ y ∈ D.X) {f : vec_2 D.n ℝ → ℂ} (h : D.smooth_decay_condition f) :
    D₀.smooth_decay_condition fun x => f (g *ᵥ x) := by
  have m := fun x (hx : x ∈ c₀.Ω) => b _ (c₀.bij.1 x hx).1
  refine (analytic_on_chart_iff c₀).2 ((((analytic_on_chart_iff c).1 h).comp (f := fun v => c.cd (g *ᵥ c₀.pt v)) (fun v h => ?_)
    fun v boolean_component_weight => (c.bij.2 _ (m v boolean_component_weight)).1).congr fun v boolean_component_weight => congrArg f (c.bij.2 _ (m v boolean_component_weight)).2.1.symm)
  obtain ⟨G, e, -⟩ := apply_group_element_at_index c hc ce (m v h)
  obtain ⟨F, -, hF⟩ := group_action_analytic_solution.bilinear_symplectic_bounds.left c
  have ga : g.map ofReal * D₀.embed_right_real (c₀.pt v) = D.embed_right_real (g *ᵥ c₀.pt v) * g.map ofReal := by
    rw [data_bundle_almost_complex_lattice_automorphic.embed_right_real, data_bundle_almost_complex_lattice_automorphic.embed_right_real, L.ad_complex_lifts_real, L.ad_complex_lifts_real]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofRealHom) (a _)).trans Matrix.map_mul)
  have gp : g.map ofReal * D₀.pm (c₀.pt v) = D.pm (g *ᵥ c₀.pt v) * g.map ofReal := by
    simp only [data_bundle_almost_complex_lattice_automorphic.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, ← Matrix.mul_assoc, ga]
    simp only [Matrix.mul_assoc, ga]
  have o := c₀.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c₀.analytic.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c₀.pt v) v ((group_action_analytic_solution.analytic_matrix_valued_functions.linear_combination_of_evaluations (F.restrictScalars ℝ) _).comp
      (group_action_analytic_solution.analytic_matrix_valued_functions.analytic_at_coe_map hc ce zero_mem_V (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, double_poly_map, -⟩ := c.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (g *ᵥ c₀.pt v)) v
    (c.analytic.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c.bij.2 _ (m x hx)).2.1))
  refine (hasFDerivAt_of_restrictScalars ℝ (f' := LinearMap.toContinuousLinearMap (G * (g.map ofReal *
    (D₀.pm (c₀.pt v) * c₀.B))).mulVecLin) d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)).differentiableAt.differentiableWithinAt
  have e2 : fderiv ℝ c.pt (c.cd (g *ᵥ c₀.pt v)) (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w) = g *ᵥ fderiv ℝ c₀.pt v w :=
    congrArg (· w) e1
  have l := lam c hc ce m1 (fderiv ℝ (fun v => c.cd (g *ᵥ c₀.pt v)) v w)
  rw [e2, double_poly_map, show ∀ u, unit_conjugate (g *ᵥ u) = g.map ofReal *ᵥ unit_conjugate u from fun u => funext (RingHom.map_mulVec ofRealHom g u),
    mulVec_mulVec, ← gp, ← mulVec_mulVec, lam c₀ hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem pullback_preserves_quadratic_form_packing_bounds {A A' κ : Type} [Fintype κ] {X : Set A} {X' : Set A'} {B k a} {b : A → κ → ℂ} (h : structure_ambient_group_axioms X B k a b) {g : A' → A}
    (m : ∀ y ∈ X', g y ∈ X) : structure_ambient_group_axioms X' B k (fun y => a (g y)) fun y => b (g y) :=
  h.imp fun _ q => ⟨q.1, q.2.1, fun y e => q.2.2.1 _ (m y e), q.2.2.2⟩
theorem monotonicity_in_bound {A κ : Type} [Fintype κ] {X : Set A} {B B' k a a'} {b : A → κ → ℂ} (h : structure_ambient_group_axioms X B k a b) (l : B ≤ B')
    (e : ∀ y ∈ X, a' y = a y) : structure_ambient_group_axioms X B' k a' b := h.imp fun _ q => ⟨q.1, q.2.1, fun y m => e y m ▸ q.2.2.1 y m, fun σ x t z =>
  (q.2.2.2 σ x t z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 l) (by positivity))⟩

theorem pull (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : rational_pullback_bounds_axioms := by
  rintro D₀ D infinite_place_coefficient_data κ _ _ θ z α w w' B ⟨hm, w_is_grade_zero, w_of_EE_identity, e_base_sequence, j, hj, ring_int_embedding, d⟩
  refine ⟨fun x hx η eta_pos n ⟨_, s, s0, h⟩ => ?_, fun k B' F hF vec_val_fin_to_nat_valued => ?_⟩
  · obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq (s ^ w' * j x) w_is_grade_zero
    exact ⟨n, t, ne_zero_pow w_is_grade_zero.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ s0) (ring_int_embedding x hx))), fun i => root_bound w_is_grade_zero (by positivity) (by
      rw [mul_pow, e, mul_assoc]; exact le_implies_bound_relation (le_pointwise_from_family (d i) hx) h)⟩
  obtain ⟨c₀, -⟩ := matrix_entry_bound_conjTranspose D₀
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have f : D₀.smooth_decay_condition fun x => F (integrality_conditions_main α x) := lie_algebra_map_preserves_property hc ce c₀ c (L.hom_equivariance_of_ad hm) hm.2 hF
  have d1 := (W.algebraic_closure_elimination.algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 w_is_grade_zero (pullback_preserves_quadratic_form_packing_bounds (g := integrality_conditions_main α) vec_val_fin_to_nat_valued hm.2)).2.1
  have d2 := (W.algebraic_closure_elimination.algebraic_closure_main_theorem _ _ κ _ _ 0 _ _ _ _ 0 w_is_grade_zero d1).2.2.2.2 j
  refine ⟨_, (analytic_on_chart_iff c₀).2 ((((analytic_on_chart_iff c₀).1 hj).pow k).mul (((analytic_on_chart_iff c₀).1 f).pow w)),
    (W.algebraic_closure_elimination.algebraic_closure_main_theorem _ _ _ _ _ B _ _ _ _ θ w_of_EE_identity d2).1 d, fun x hx => ⟨fun e => eq_zero_of_pow_eq_zero
      ((mul_eq_zero.1 e).resolve_left (pow_ne_zero _ (ring_int_embedding x hx))), fun m o => ?_⟩⟩
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 w_is_grade_zero
  exact (hasDeriv_mul (hasDeriv_linear_map _ hm.2 o) (hasDeriv_zero_of_continuous (((analytic_implies_continuous_galois_analytic_approximation c₀ hj x hx).pow k).mul ((analytic_implies_continuous_galois_analytic_approximation c₀ f x hx).pow w)))).congr_left
    fun y => (mul_left_comm _ _ _).trans (congrArg _ (pow_succ' _ _).symm)

theorem nonzero_element_existence {κ : Type} [Fintype κ] {q : MvPolynomial κ ℂ} {j : ℕ} (h : q.IsHomogeneous j) (z : q ∈ small_leading_coefficient κ) :
    ∃ A : ℝ, ∀ (σ : ℂ ≃+* ℂ) x, ‖eval₂Hom σ.toRingHom x q‖ ≤ A * ‖x‖ ^ j := by
  choose A hA using fun μ => (((minpoly ℤ (q.coeff μ)).rootSet_finite ℂ).image norm).bddAbove
  refine ⟨∑ μ ∈ q.support, A μ, fun σ x => ?_⟩
  rw [coe_eval₂Hom, eval₂_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun μ m => ?_
  have := hA μ ⟨σ (q.coeff μ), (minpoly.monic (coeff_is_integral_in_integral_coeff_subring z μ)).mem_rootSet.2 ((Polynomial.aeval_algHom_apply
    σ.toRingHom.toIntAlgHom _ _).trans (by rw [minpoly.aeval, map_zero])), rfl⟩
  rw [norm_mul, norm_prod, h.degree_eq_sum_deg_support m, ← Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul this (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) _)) (by positivity) ((norm_nonneg _).trans this)

open Z.A in
theorem galois_orbit_height_bound : Galois_orbit_height_prop := by
  rintro A κ _ Y k a b ⟨P, monomial_to_poly, ho, z⟩ st
  classical
  obtain ⟨B, s, hB⟩ := finite_set_in_subalgebra_with_nonvanishing ((Finset.range P.natDegree).biUnion fun m => (P.coeff m).coeffs).finite_toSet
  obtain ⟨φ, -⟩ := hB 1 one_ne_zero
  choose! G hG using fun m (q : m ∈ Finset.range P.natDegree) => coeffs_in_subalgebra_lift B (a := P.coeff m) fun c e =>
    s (Finset.mem_biUnion.2 ⟨m, q, e⟩)
  have key : ∀ x ∈ Y, a x ^ P.natDegree + ∑ m ∈ Finset.range P.natDegree,
      aeval (b x) (map (φ : B →+* algebraic_closure_Q_in_C) (G m)) * a x ^ m = 0 := fun x hx => by
    have := aeval_vanishing_preserves_degree_bound B φ (η := fun o : Option κ => o.elim (a x) (b x)) (G := X none ^ P.natDegree +
      ∑ m ∈ Finset.range P.natDegree, rename some (G m) * X none ^ m) (galois_invariant_ideal_membership_valuation_integrality_and_nullstellensatz _ _ _ fun σ c => by
        obtain ⟨x', q, t, e1, e2⟩ := st σ c x hx
        have := (W.countability_and_automorphisms.homogeneous_scaling_identity (RingHom.id ℂ) (fun n => (ho n).1) t _ _).trans (mul_eq_zero_of_right _ (z x' q))
        rw [← e2, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ_comm, monomial_to_poly.coeff_natDegree, map_one, one_mul] at this
        simp only [map_add, map_sum, map_mul, map_pow, map_X, eval_X, map_rename, eval_rename]
        exact (congrArg _ (Finset.sum_congr rfl fun m q => congrArg (· * _) (congrArg₂ (fun u p => eval u p) e1 (hG m q)))).trans
          this)
    simp only [map_add, map_sum, map_mul, map_pow, map_X, aeval_X, map_rename, aeval_rename] at this
    exact this
  have : Algebra.IsAlgebraic ℤ algebraic_closure_Q_in_C := ⟨fun c => (isAlgebraic_algebraMap_iff (algebraMap algebraic_closure_Q_in_C ℂ).injective).1
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (element_is_algebraic_over_integers c))⟩
  obtain ⟨N, triangular_action_conditions, hN⟩ := Algebra.IsAlgebraic.exists_integral_multiples (R := ℤ)
    ((Finset.range P.natDegree).biUnion fun m => (map (φ : B →+* algebraic_closure_Q_in_C) (G m)).coeffs)
  obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (mul_self_nonneg N)
  have discriminant_of_z : (d : ℂ) = N * N := by exact_mod_cast hd.symm
  have hq : ∀ m ∈ Finset.range P.natDegree, (C ((d : ℂ) ^ (P.natDegree - m)) * map (algebraMap algebraic_closure_Q_in_C ℂ)
      (map (φ : B →+* algebraic_closure_Q_in_C) (G m))).IsHomogeneous ((P.natDegree - m) * k) ∧ C ((d : ℂ) ^ (P.natDegree - m)) *
        map (algebraMap algebraic_closure_Q_in_C ℂ) (map (φ : B →+* algebraic_closure_Q_in_C) (G m)) ∈ small_leading_coefficient κ := fun m q => ⟨((((hG m q ▸ (ho m).1 :
      (map (algebraMap B ℂ) (G m)).IsHomogeneous _).of_map Subtype.val_injective).map _).map _).C_mul _, main_result_91 fun μ => by
    obtain ⟨i, e⟩ := Nat.exists_eq_add_one.2 (Nat.sub_pos_of_lt (Finset.mem_range.1 q))
    rw [coeff_C_mul, coeff_map, e, pow_succ, mul_assoc]
    refine ((isIntegral_natCast d).pow i).mul ?_
    by_cases n : (map (φ : B →+* algebraic_closure_Q_in_C) (G m)).coeff μ = 0
    · rw [n, map_zero, mul_zero]; exact isIntegral_zero
    · have := map_isIntegral_int (algebraMap algebraic_closure_Q_in_C ℂ) (hN _ (Finset.mem_biUnion.2 ⟨m, q, coeff_mem_coeffs μ n⟩))
      rw [zsmul_eq_mul, map_mul, map_intCast] at this
      rw [discriminant_of_z, mul_assoc]
      exact (isIntegral_intCast N).mul this⟩
  choose! H hH using fun m q => nonzero_element_existence (hq m q).1 (hq m q).2
  have c1 : 1 ≤ 1 + ∑ m ∈ Finset.range P.natDegree, |H m| := le_add_of_nonneg_right (by positivity)
  refine ⟨d, _, Int.natCast_pos.1 (hd ▸ mul_self_pos.2 triangular_action_conditions), bounded_root_growth_condition Y _ _ k _ _ b _ id _ (fun m => Finset.mem_range.1) hq
    (fun x hx => ?_) (zero_le_one.trans c1) (fun σ x m q => (hH m q σ x).trans ?_)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))⟩
  · rw [← mul_zero ((d : ℂ) ^ P.natDegree), ← key x hx, mul_add, mul_pow, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun m q => ?_)
    rw [map_mul, eval_C, eval_map, ← aeval_def, id, mul_pow, mul_mul_mul_comm, ← pow_add,
      Nat.sub_add_cancel (Finset.mem_range.1 q).le]
  · rw [mul_pow, ← pow_mul, mul_comm k]
    exact mul_le_mul_of_nonneg_right ((((le_abs_self _).trans (Finset.single_le_sum (f := fun m => |H m|)
      (fun _ _ => abs_nonneg _) q)).trans (le_add_of_nonneg_left zero_le_one)).trans
        (le_self_pow₀ c1 (Nat.sub_pos_of_lt (Finset.mem_range.1 q)).ne')) (by positivity)

end almost_complex_lattice_automorphic.schwarz_vanishing_approximation.Q
