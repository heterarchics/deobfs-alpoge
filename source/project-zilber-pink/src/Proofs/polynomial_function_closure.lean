import Proofs.coroot_sum_transfer
import Proofs.separation_degree_bound
import Proofs.galois_eigenvalue_adjoint
import Proofs.lie_group_action_analytic

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
open Matrix almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.integral_lift_result almost_complex_lattice_automorphic.transfer_structure_congruence.bounded_approximation_properties
open frobenius_lift_framework (is_clearable_by_scaling)
open W (integrality_conditions_main embedding_data_automorphic_transfer_framework)
open galois_descent_framework.galois_eigenvalue_adjoint_action (iff_bijective_x)
variable {D : data_bundle_almost_complex_lattice_automorphic} {U V : nat_le_mul_class D.n} {x y : vec_2 D.n ℝ} {t : vec_2 D.n ℚ} {γ : gl_int D.n} {δ : sq_matrix D.n ℚ} {M N d : ℕ} {f g : ℕ → ℕ}

def polynomial_growth_bound_matrix_dominated_growth (f : ℕ → ℕ) : Prop := ∃ p : Polynomial ℕ, ∀ T, f T = p.eval T
theorem polynomial_growth_bound_matrix_dominated_growth.identity_is_polynomial_growth : polynomial_growth_bound_matrix_dominated_growth fun T => T := ⟨.X, fun _ => Polynomial.eval_X.symm⟩
theorem polynomial_growth_bound_matrix_dominated_growth.ring_hom_agreement_on_vanishing_elements (a : ℕ) : polynomial_growth_bound_matrix_dominated_growth fun _ => a := ⟨.C a, fun _ => Polynomial.eval_C.symm⟩
theorem polynomial_growth_bound_matrix_dominated_growth.add (a : polynomial_growth_bound_matrix_dominated_growth f) (b : polynomial_growth_bound_matrix_dominated_growth g) : polynomial_growth_bound_matrix_dominated_growth fun T => f T + g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p + q, fun T => by rw [Polynomial.eval_add, ← a, ← b]⟩
theorem polynomial_growth_bound_matrix_dominated_growth.mul (a : polynomial_growth_bound_matrix_dominated_growth f) (b : polynomial_growth_bound_matrix_dominated_growth g) : polynomial_growth_bound_matrix_dominated_growth fun T => f T * g T := by
  exact a.elim fun p a => b.elim fun q b => ⟨p * q, fun T => by rw [Polynomial.eval_mul, ← a, ← b]⟩
theorem polynomial_growth_bound_matrix_dominated_growth.pow (a : polynomial_growth_bound_matrix_dominated_growth f) (k : ℕ) : polynomial_growth_bound_matrix_dominated_growth fun T => f T ^ k := by
  exact a.elim fun p a => ⟨p ^ k, fun T => by rw [Polynomial.eval_pow, ← a]⟩
theorem polynomial_growth_bound_matrix_dominated_growth.le (a : polynomial_growth_bound_matrix_dominated_growth f) : ∃ c : ℕ, ∀ (T : ℕ) (s : ℝ), 0 ≤ s → T ≤ s + 1 → f T ≤ (s + 2) ^ c := by
  obtain ⟨p, a⟩ := a
  obtain ⟨c, h⟩ := polynomial_nat_bounded_by_power p
  refine ⟨2 * c, fun T s s0 l => (Nat.cast_le.2 (a T ▸ h T)).trans ?_⟩
  rw [pow_mul, Nat.cast_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by push_cast; nlinarith) c

theorem dimension_monotone_in_submodule : D.product_height U x ≤ D.n := by
  exact (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ))
theorem homomorphism_yields_map (h : D.Hom D δ) (d : is_clearable_by_scaling N δ) : D.matroid_isomorphism D δ := by
  exact ⟨(rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 d.2.1.isUnit)).trans (Fintype.card_fin _), rfl, h⟩
theorem fixed_point_under_eigenvalue_condition (h : ∀ b, ad D.L ℚ t *ᵥ b = 0 → δ *ᵥ b = b) (k : spectral_sl2_analytic D x t) : integrality_conditions_main δ x = x := by
  exact (real_span_le_iff (W := LinearMap.eqLocus (map_to_real_x δ).mulVecLin .id)).2 (fun b m => (coe_matrix_vecMul_commute δ b).trans (congrArg int_to_rat_coe (h b m)))
    (galois_descent_framework.galois_eigenvalue_adjoint_action.equiv_extension_pointwise_iff.2 x k)
theorem map_complex_of_real_commutes (δ : sq_matrix D.n ℚ) : matrix_determinant_diophantine_approximation.map_ofReal_formula δ = (map_to_real_x δ).map Complex.ofReal := by
  exact Matrix.ext fun _ _ => (Complex.ofReal_ratCast _).symm
theorem galois_image_membership (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (lv : F.theta_abelian_variety_heights) (h : D.matroid_isomorphism D δ) (d : is_clearable_by_scaling N δ) (g : γ ∈ D.tag_of (3 * N ^ 2)) :
    ∃ γ' ∈ D.tag_of 3, frobenius_lift_framework.map_int_to_rat γ'.1 * δ = δ * frobenius_lift_framework.map_int_to_rat γ.1 := by
  obtain ⟨-, d0, A, B, a, b⟩ := d
  have u := mul_nonsing_inv δ d0.isUnit
  have u' := nonsing_inv_mul δ d0.isUnit
  have k : ∀ β ∈ D.tag_of (3 * N ^ 2), ∃ T : sq_matrix D.n ℤ, congruent_mod_n 3 T 1 ∧ (Int.castRingHom ℚ).mapMatrix T = δ * gl_int_to_matrix_R ℚ β * δ⁻¹ := fun β m => by
    choose S s using (((lv D _).1 β).1 m).2
    have e : gl_int_to_matrix_R ℚ β = 1 + (3 * N ^ 2 : ℚ) • (Int.castRingHom ℚ).mapMatrix (of S) := Matrix.ext fun i j => by
      simpa [sub_eq_iff_eq_add', one_apply] using congrArg (Int.cast : ℤ → ℚ) (s i j)
    refine ⟨1 + 3 • (A * of S * B), fun i j => ⟨(A * of S * B) i j, by
      rw [add_sub_cancel_left, Matrix.smul_apply, nsmul_eq_mul]⟩, ?_⟩
    rw [map_add, map_one, map_nsmul, map_mul, map_mul, show (Int.castRingHom ℚ).mapMatrix A = _ from a,
      show (Int.castRingHom ℚ).mapMatrix B = _ from b, e, mul_add, add_mul, mul_one, u]
    simp only [smul_mul_assoc, mul_smul_comm]
    module
  obtain ⟨T, c, e⟩ := k γ g
  obtain ⟨T', -, e'⟩ := k _ (inv_mem g)
  have i : T * T' = 1 := map_injective (Int.castRingHom ℚ).injective_int (show (Int.castRingHom ℚ).mapMatrix _ =
    (Int.castRingHom ℚ).mapMatrix _ by
      rw [map_mul, map_one, e, e']
      linear_combination (norm := noncomm_ring) δ * gl_int_to_matrix_R ℚ γ * u' * gl_int_to_matrix_R ℚ γ⁻¹ * δ⁻¹ + δ * (gl_int_to_matrix_R_inv (R := ℚ) γ).1 * δ⁻¹ + u)
  refine ⟨⟨T, T', i, mul_eq_one_comm.1 i⟩, ((lv D 3).1 _).2 ⟨galois_descent_framework.K.unit_norm_lift cn ?_, c⟩, (congrArg (· * δ) e).trans (by
    rw [mul_assoc, u', mul_one]; rfl)⟩
  have r := iff_bijective_x.1 h
  rw [show gl_int_to_matrix_R ℝ _ = map_to_real_x ((Int.castRingHom ℚ).mapMatrix T) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, e, rat_det_mul, rat_det_mul,
    ← inv_eq_right_inv (galois_descent_framework.K.rational_matrix_inverse_product h)]
  exact matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.G.uniformly_expressible_family.mul r (iff_bijective_x.1 ((lv D 1).2 γ (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g)))) ((cn D).2.1 _ r).1
theorem via_mul_vec_lin (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (lv : F.theta_abelian_variety_heights) (action_preserves_subspace_and_rank : F.axiom_equivariance) (g : γ ∈ D.tag_of 3) (o : D.compatible_tau_lie V y)
    (h : schmidt_subspace_conditions D (D.tag_of M) (V.map (int_vec_to_rat γ).mulVecLin) (multiplicative_action_instance γ y) d) : schmidt_subspace_conditions D (D.tag_of M) V y d := by
  obtain ⟨-, a, b⟩ := bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g) o
  have g' := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition (inv_mem g)
  rw [schmidt_subspace_conditions, b, ← a] at h
  refine fun k f m => (h k _ fun i => ((property_B_monotone_in_R D).2.2 _ k _ g').2.1 M (m i)).imp fun s e => ⟨e.1, fun z q => ?_⟩
  have := e.2 _ ⟨z, q, rfl⟩
  simp only [matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one, ← mul_div_assoc, ← Finset.sum_div] at this
  exact (div_eq_zero_iff.1 this).resolve_right (pow_ne_zero _ (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn g' (bounded_lattice_approximation.action_preserves_parabolic (group_action_analytic_solution.polynomial_data_structure.membership_implies_condition g) q.1)).1)
theorem lo {M' : ℕ} (a : M ∣ M') : D.tag_of M' ≤ D.tag_of M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, approx_cong_of_dvd a h.2⟩
theorem divisibility_transfer_parametric_polynomial_construction_3 {M' d' : ℕ} (h : schmidt_subspace_conditions D (D.tag_of M') V y d) (a : M ∣ M') (b : d ≤ d') : schmidt_subspace_conditions D (D.tag_of M) V y d' := by
  exact fun k => etale_subring_valuation.separates_monotone (h k) (fun f m => ⟨m.1, fun γ c => m.2 γ (lo a c)⟩) le_rfl (Nat.mul_le_mul_right _ b)
theorem pair_shift {S : zeta_measure_structure} (coefficient_true_branch : matrix_determinant_diophantine_approximation.parametric_transfer_property S) (c : matrix_determinant_diophantine_approximation.exists_good_decomposition_basis_existence_decomposition D) : ∃ w r z Δ, embedding_data_automorphic_transfer_framework D 3 w (r := r) z Δ := by
  obtain ⟨_, _, _, h⟩ := coefficient_true_branch D c D.n
  obtain ⟨_, _, _, _, _, _, _, _, c⟩ := c
  obtain ⟨w, e, -⟩ := (h D 1 ((transpose_relation D.L ℤ).det.natAbs + 3) 3 c.cut.exists_decomposition.1 le_rfl ⟨⟨1, one_pos, by omega, fun i j => by
    rw [one_apply]; split_ifs <;> rfl⟩, by simp, by simp, fun y m => Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) coe_matrix_one).trans
      (one_mulVec y)) m, by simp, fun v _ => Submodule.subset_span ⟨1, v, by simp, by simp⟩⟩ three_pos dvd_rfl le_add_self).1
  exact ⟨w, _, _, _, e⟩
theorem gen (le_H_plus_one_times_pi : F.gram_matrix_determinant) (o : D.compatible_tau_lie U y) (m : E.transfer_relation_at_N D U) : ∃ P : MvPolynomial (Fin D.n) ℚ, P.totalDegree ≤ D.n ∧
    (∃ a ∈ U, MvPolynomial.eval a P ≠ 0) ∧ ∀ t ∈ U, MvPolynomial.eval t P ≠ 0 → ∀ b, ad D.L ℚ t *ᵥ b = 0 → b ∈ U ⊔ D.exists_commute U := by
  have gamma_bound_to_self_bound := (le_H_plus_one_times_pi D U y o).2.2.2.1
  have st : ∀ a ∈ U, ∀ b ∈ U ⊔ D.exists_commute U, ad D.L ℚ a *ᵥ b ∈ U := fun a h => (sup_le (c := U.comap (ad D.L ℚ a).mulVecLin) (o.2.1 a h)
    fun b k => show ad D.L ℚ a *ᵥ b ∈ U from (mem_iff_ad_zero.1 k a h).symm ▸ U.zero_mem :)
  obtain ⟨N, bounded_of_succ⟩ := (le_H_plus_one_times_pi D (U ⊔ D.exists_commute U) y ⟨o.1, fun a h b k => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨b, p', b', q', rfl⟩ := Submodule.mem_sup.1 k
    rw [ad_additive_adjoint_structure_constants, add_mulVec, mulVec_add (ad D.L ℚ a'), ad_antisymmetric_simultaneous_diagonalization_lie a' b, mem_iff_ad_zero.1 q b p', neg_zero, zero_add]
    exact Submodule.add_mem_sup (st a p _ k) (gamma_bound_to_self_bound.2.1 _ q _ q'), fun a h => by
    obtain ⟨a, p, a', q, rfl⟩ := Submodule.mem_sup.1 h
    rw [coe_add_2, mulVec_add, real_span_sup]
    exact Submodule.add_mem_sup (o.2.2 a p) (gamma_bound_to_self_bound.2.2 a' q)⟩).1
  obtain ⟨v, predicate_from_base_condition⟩ := existence_of_v_under_D bounded_of_succ
  have z := fun b p q => infimum_is_bot predicate_from_base_condition (x := b) ⟨p, q⟩
  obtain ⟨triangular_action_conditions, pj⟩ := integral_element_characterization.1 predicate_from_base_condition
  replace st := fun a h b k => Submodule.mem_sup_left (T := D.exists_commute U) (st a h b k)
  rw [E.transfer_relation_at_N] at m
  generalize U ⊔ D.exists_commute U = W at *
  generalize transfer_structure_congruence.map_int_to_rat v = π at pj
  have sp : ∀ a ∈ U, ∀ b ∈ ad_injective_via_dot_product D W, ad D.L ℚ a *ᵥ b ∈ ad_injective_via_dot_product D W := fun a h b k => annihilator_membership_transfer_structure_congruence.2 fun w q =>
    (ad_skew_orthogonality a b w).trans (neg_eq_zero.2 (annihilator_membership_transfer_structure_congruence.1 k _ (st a h w q)))
  have e : ∀ b, ((N : ℚ) • (1 : sq_matrix D.n ℚ) - π) *ᵥ b = (N : ℚ) • b - π *ᵥ b := fun b => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  simp only [e] at pj
  obtain ⟨G, g1, g2⟩ : ∃ G : sq_matrix D.n (MvPolynomial (Fin D.n) ℚ), (∀ i j, (G i j).totalDegree ≤ 1) ∧ ∀ a b,
      G.map (MvPolynomial.eval a) *ᵥ b = ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b := by
    refine ⟨of fun i j => ∑ l, ((D.L.c l).map Int.cast * ((N : ℚ) • 1 - π) : sq_matrix D.n ℚ) i j • .X l + .C (π i j), fun i j =>
      (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_finsetSum_le fun l _ =>
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X l).le) (by simp)), fun a b => ?_⟩
    rw [← e, mulVec_mulVec, ← add_mulVec, ad, Finset.sum_mul]
    exact congrArg (· *ᵥ b) (Matrix.ext fun i j => by simp [Matrix.sum_apply, mul_comm])
  have k : ∀ a, MvPolynomial.eval a G.det ≠ 0 ↔ ∀ b, ad D.L ℚ a *ᵥ ((N : ℚ) • b - π *ᵥ b) + π *ᵥ b = 0 → b = 0 := fun a => by
    rw [RingHom.map_det, Ne, ← exists_mulVec_eq_zero_iff]
    simp only [RingHom.mapMatrix_apply, g2, not_exists, not_and', not_not]
  refine ⟨G.det, ?_, m.imp fun a h => ⟨h.1, (k a).2 fun b q => ?_⟩, fun t h n b q => ?_⟩
  · rw [det_apply]
    exact MvPolynomial.totalDegree_finsetSum_le fun s _ => (MvPolynomial.totalDegree_smul_le _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => g1 _ i).trans (by simp)))
  · have r : π *ᵥ b = 0 := z _ (pj b).1 (eq_neg_of_add_eq_zero_right q ▸ neg_mem (sp a h.1 _ (pj b).2))
    have s := (pj b).2
    rw [r, sub_zero] at q s
    exact (smul_eq_zero.1 (z _ (h.2 _ ((add_zero _).symm.trans q)) s)).resolve_left (Nat.cast_ne_zero.2 triangular_action_conditions.ne')
  · have s := (pj b).2
    have r : ad D.L ℚ t *ᵥ _ = 0 := z _ (by
      rw [mulVec_sub, mulVec_smul, q, smul_zero, zero_sub]; exact neg_mem (st t h _ (pj b).1)) (sp t h _ s)
    have r' : π *ᵥ _ = 0 := z _ (pj _).1 (sub_sub_cancel ((N : ℚ) • _) (π *ᵥ _) ▸ sub_mem (Submodule.smul_mem _ _ s) (pj _).2)
    exact (nat_scalar_mem_iff_mem triangular_action_conditions).1 (sub_eq_zero.1 ((k t).1 n _ (by rw [r', sub_zero, mulVec_smul, r, smul_zero, add_zero])) ▸ (pj b).1)
theorem orbit_set_def (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (o : D.compatible_tau_lie U x) {a : vec_2 D.n ℤ} (p : transfer_structure_congruence.root_data_structure D U a x) (label_set : D.compatible_tau_lie V x)
    (z : ∀ b, b ∈ V ↔ ad D.L ℚ (cast_vec_int_to_rat a) *ᵥ b = 0) (h : V ≤ U ⊔ D.exists_commute U) : D.shifted_set (D.exists_commute U) x = D.shifted_set V x ∧ D.product_height (D.exists_commute U) x = D.product_height V x := by
  have gamma_bound_to_self_bound := (le_H_plus_one_times_pi D U x o).2.2.2.1
  have le : D.exists_commute U ≤ V := fun b m => (z b).2 (mem_iff_ad_zero.1 m _ p.1)
  obtain ⟨s, t⟩ := (galois_gl_finite_fiber_3 D _ x gamma_bound_to_self_bound).2.1 V label_set fun w m => ⟨m.1, real_span_mono.2 le m.2⟩
  have k : D.product_height V x ≤ D.product_height (D.exists_commute U) x := Nat.div_le_div_right (Submodule.finrank_mono fun w m => ⟨by
    refine neg_mem_iff.1 (ad_y_squared_neg_one o.1 m.2 ▸ ad_real_span_closure gamma_bound_to_self_bound.2.2 _ (ad_real_span_closure (fun b q => ?_) w m.1))
    obtain ⟨u, q_bracket_bound, v, pm_identity, rfl⟩ := Submodule.mem_sup.1 (h q)
    rw [coe_add_2, mulVec_add, p.2 u q_bracket_bound (by
      rw [ad_antisymmetric_simultaneous_diagonalization_lie, neg_eq_zero, ← z]; exact (add_mem_cancel_right (le pm_identity)).1 q), zero_add]
    exact gamma_bound_to_self_bound.2.2 v pm_identity, m.2⟩)
  exact ⟨t k, le_antisymm s k⟩

theorem main_result_parametric_polynomial_construction_3 (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (property_B_monotone_in_R : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (galois_gl_finite_fiber_3 : F.galois_gl_finite_fiber) (action_preserves_subspace_and_rank : F.axiom_equivariance) (re : self_referential_property) (monomial_inverse_map : def_integral_approximation_bound) (S : zeta_measure_structure) :
    main_hypothesis_bundle_1 S := by
  intro coefficient_true_branch sum_of_coefficients el fx top_level_sigma_equals_base D cr
  obtain ⟨w, r, z, Δ, E⟩ := pair_shift coefficient_true_branch cr
  obtain ⟨c, PP, c0, re⟩ := re D
  choose C monomial_inverse_map using fun P => existence_of_bounded_coefficients_bounded_approximation_properties_3 (D := D) monomial_inverse_map P c0
  obtain ⟨c1, sum_of_coefficients⟩ := sum_of_coefficients D
  obtain ⟨c2, el⟩ := el D
  obtain ⟨abs_le_one_cases, fx⟩ := fx D.n 1
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (transpose_relation D.L ℤ p.1 p.2).natAbs
  obtain ⟨Y, hY, indexed_family_pullback_along_sigma⟩ : ∃ Y : ℕ → ℕ, (∀ T, Y T = (PP.sup C * T ^ 2 + D.n + 2) ^ c1) ∧ polynomial_growth_bound_matrix_dominated_growth Y := ⟨_, fun _ => rfl, by
    repeat' first | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow⟩
  obtain ⟨e, he⟩ := polynomial_growth_bound_matrix_dominated_growth.le (f := fun T => (Δ + D.n) ^ (4 * D.n) * (Δ + T * (3 * ((D.n * (Y T * (D.n * (s * Y T))) + 2) ^ c2) ^ 2) + 2) ^ abs_le_one_cases)
    (by repeat' first | exact indexed_family_pullback_along_sigma | exact .identity_is_polynomial_growth | exact .ring_hom_agreement_on_vanishing_elements _ | apply polynomial_growth_bound_matrix_dominated_growth.add | apply polynomial_growth_bound_matrix_dominated_growth.mul | apply polynomial_growth_bound_matrix_dominated_growth.pow)
  refine ⟨e, fun y U B M o de over_morphism_component_properties M0 block_matrix_type => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := group_action_analytic_solution.polynomial_data_structure.membership_implies_condition hγ
  refine via_mul_vec_lin cn property_B_monotone_in_R lv action_preserves_subspace_and_rank hγ (le_H_plus_one_times_pi D U y o).2.2.2.1 ?_
  replace o := (bounded_lattice_approximation.transpose_2 lv action_preserves_subspace_and_rank g o).1
  replace de := bounded_lattice_approximation.map_preserves_dependence g de
  replace over_morphism_component_properties : almost_complex_lattice_automorphic.E.transfer_relation_at_N D (U.map (int_vec_to_rat γ).mulVecLin) := over_morphism_component_properties.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : gl_int_to_matrix_R ℚ γ *ᵥ gl_int_to_matrix_R ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (gl_int_to_matrix_R_inv γ).1, one_mulVec]
    rw [← map_mulVecLin_commutes g, ← Submodule.map_sup]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (gl_int_to_matrix_R_inv γ).2, ← mulVec_mulVec, parabolic_automorphism_structure.commutator_x (ad_int_equivariance g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  rw [map_mulVecLin_commutes g]
  generalize U.map (int_vec_to_rat γ).mulVecLin = U at o de over_morphism_component_properties
  generalize multiplicative_action_instance γ y = y at o hr
  obtain ⟨G, g1, g2, eta2_over_eta3_cubed⟩ := gen le_H_plus_one_times_pi o over_morphism_component_properties
  obtain ⟨t, x, m, p, n, b⟩ := sum_of_coefficients U y _ _ G o (integral_lift_result.mono (monomial_inverse_map P U y B hr o de).1 (Nat.mul_le_mul (Finset.le_sup hP)
    (Nat.pow_le_pow_left (Nat.le_add_right B M) 2))) g1 g2
  replace b : ∀ i, |t i| ≤ Y (B + M) := fun i => by rw [hY]; exact_mod_cast b i
  obtain ⟨δ, N, n1, shift_two, degree_triple, -, square_cubic_bound⟩ := (el x m.1 t _ (computable_snd_snd_triple p)).2 (extract_witness_from_existential_bounded_field_degree_framework b fun i => extract_witness_from_existential_bounded_field_degree_framework (fun j =>
    (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b)
  obtain ⟨d, d1, d2⟩ := fx D w r z Δ N (M * (3 * N ^ 2)) 1 (fun _ => x) (fun _ _ => δ) le_rfl E (by have := degree_triple.1; positivity)
    (dvd_mul_left _ _) (fun _ => ⟨m.1, fun _ => ⟨shift_two, degree_triple, fixed_point_under_eigenvalue_condition (fun b => (square_cubic_bound b).2) (computable_snd_snd_triple p)⟩⟩) (Function.injective_of_subsingleton _)
  have z : ∀ b, b ∈ fixed_point_subgroup (fun _ : Fin 1 => δ) ↔ _ := fun b => Iff.trans (by simp [fixed_point_subgroup, sub_mulVec, sub_eq_zero]) (square_cubic_bound b)
  obtain ⟨l1, choice_q_H_pi_bound⟩ := orbit_set_def le_H_plus_one_times_pi galois_gl_finite_fiber_3 ((galois_gl_finite_fiber_3 D U y o).1 x m).1 p (strong_implies_weak_condition (d2 0).1) z fun b q => eta2_over_eta3_cubed _ p.1 n b ((z b).1 q)
  have k := (d2 0).2
  rw [schmidt_subspace_conditions, ← l1, ← choice_q_H_pi_bound] at k
  rw [Fin.sum_univ_one] at d1
  refine divisibility_transfer_parametric_polynomial_construction_3 (top_level_sigma_equals_base D w r _ Δ M _ y x _ E M0 block_matrix_type (le_H_plus_one_times_pi D U y o).2.2.2.1 ⟨m.1, real_span_mono.2 (order_reversal le_rfl) m.2⟩
    (divisibility_transfer_parametric_polynomial_construction_3 k (dvd_mul_right _ _) d1)) dvd_rfl (le_trans ?_ (by
      exact_mod_cast he (B + M) (B + M : ℕ) (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)))
  have := Nat.le_add_left M B
  gcongr

end almost_complex_lattice_automorphic.lie_adjugation_intertwining.matrix_eigenspace_communication
