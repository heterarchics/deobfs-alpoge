import Proofs.jordan_homomorphism_algebra
import Proofs.padic_bound_composition
import Proofs.lie_trace_cubic_relation
import Proofs.adjoint_intertwining_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.irreducible_triple_structure.jordan_homomorphism_decomposition
open almost_complex_lattice_automorphic Matrix almost_complex_lattice_automorphic.L Function structured_decomposition_partition
open W (irreducibility_and_nonzero)
open matrix_determinant_diophantine_approximation (map_int_to_rat poly_degree_bound_structure filtration_pair domain_regular_axiom)
open matrix_entrywise_analytic_complex_structure_analytic_matrices.P (zero_mem_V bool_flag_fin4)
section
variable {S j n : ℕ} (b : growth_param_conditions S) {K : Type} [Field K] {x y : K} {H D : data_bundle_almost_complex_lattice_automorphic}
include b
theorem approx_star : tower_exp_and_integral_bounds.nat_poly_bound_growth_bound_predicates^[4] (A j S) ≤ A (j + 1) S := (tower_exp_and_integral_bounds.iterated_map_bound_bounded_k (gl_scaling_invariance.tower_one_lower_bound b)).trans_eq gl_scaling_invariance.tower_law_A.symm
theorem bounded_mul_F (h : vanishing_ideal_cone_geometry (A j S) x) (k : vanishing_ideal_cone_geometry (A j S) y) : vanishing_ideal_cone_geometry (A (j + 1) S) (x * y) := elem_pred_monotone (tower_exp_and_integral_bounds.set_closed_under_mul_representation_galois_scaled_hom h k (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num))) (approx_star b)
theorem sum_in_next_level (h : vanishing_ideal_cone_geometry (A j S) x) (k : vanishing_ideal_cone_geometry (A j S) y) : vanishing_ideal_cone_geometry (A (j + 1) S) (x + y) := elem_pred_monotone (tower_exp_and_integral_bounds.bounded_add_tower_exp_and_integral_bounds h k (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num))) (approx_star b)
theorem bounded_sub_F (h : vanishing_ideal_cone_geometry (A j S) x) (k : vanishing_ideal_cone_geometry (A j S) y) : vanishing_ideal_cone_geometry (A (j + 2) S) (x - y) := by
  have o : 1 ≤ A j S := gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num)
  have := sum_in_next_level b (elem_pred_monotone h (ackermann_level_ordering j.le_succ S)) (bounded_mul_F b (tower_exp_and_integral_bounds.alpha_k_is_integer (c := -1) (by rw [abs_neg, abs_one]; exact_mod_cast o) o) k)
  rwa [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at this
theorem finite_sum_in_next_level (l : n ≤ S) {f : Fin n → K} (h : ∀ i, vanishing_ideal_cone_geometry (A j S) (f i)) : vanishing_ideal_cone_geometry (A (j + 1) S) (∑ i, f i) :=
  elem_pred_monotone (tower_exp_and_integral_bounds.bounded_finsum ((Finset.card_fin n).trans_le (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l)) fun i _ => h i) (approx_star b)
theorem matrix_product_in_two_levels_up {σ τ : Type} {P : Matrix σ (Fin n) ℚ} {Q : Matrix (Fin n) τ ℚ} (l : n ≤ S) (h : neighborhood_structure (A j S) P) (k : neighborhood_structure (A j S) Q) :
    neighborhood_structure (A (j + 2) S) (P * Q) := fun i t => finite_sum_in_next_level b l fun a => bounded_mul_F b (h i a) (k a t)
theorem matrix_vector_product_in_two_levels_up {n' : ℕ} {P : Matrix (Fin n') (Fin n) ℚ} {v : vec_2 n ℝ} (l : n ≤ S) (h : neighborhood_structure S P) (s : ∀ i, vanishing_ideal_cone_geometry (A j S) (v i)) (i) :
    vanishing_ideal_cone_geometry (A (j + 2) S) ((map_to_real_x P *ᵥ v) i) := finite_sum_in_next_level b l fun a => bounded_mul_F b (elem_pred_monotone (K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℝ) (h i a)) (bound_A_monotone j S)) (s a)
theorem level_three_matrix_membership (s : choice_admissibility D.L S) : neighborhood_structure (A 3 S) (transpose_relation D.L ℚ) := fun i k => by
  have o : 1 ≤ S := le_trans (by norm_num) b
  show vanishing_ideal_cone_geometry _ (((D.L.c i * D.L.c k).trace : ℤ) : ℚ)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Int.cast_sum, Int.cast_mul]
  exact finite_sum_in_next_level b s.1 fun a => finite_sum_in_next_level b s.1 fun t => bounded_mul_F (j := 0) b (tower_exp_and_integral_bounds.alpha_k_is_integer (s.2 ..) o) (tower_exp_and_integral_bounds.alpha_k_is_integer (s.2 ..) o)
theorem countable_alg_closed {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {q : ℚ} (transformed_z : choice_admissibility H.L S) (h_remaining_16 : choice_admissibility D.L S) (s : irreducibility_and_nonzero H) (h : neighborhood_structure (A 3 S) φ)
    (k : φᵀ * transpose_relation D.L ℚ * φ = q • transpose_relation H.L ℚ) (q0 : 0 ≤ q) {Z : ℕ} (l : A 8 S ≤ Z) :
    ∃ a : ℕ, (Z.factorial : ℝ) * q = a ∧ a ≤ Z.factorial * Z := by
  obtain ⟨i, t, n⟩ : ∃ i t, transpose_relation H.L ℚ i t ≠ 0 := by
    by_contra! z
    have : NeZero H.n := ⟨(descent_approximation_framework.transfer_data_structure_weight_decomposition_proximity.p_is_nonunit s).ne'⟩
    exact M_nonsingular (R := ℚ) H.mem (by rw [show transpose_relation H.L ℚ = 0 from Matrix.ext z, det_zero])
  have a := matrix_product_in_two_levels_up b h_remaining_16.1 (matrix_product_in_two_levels_up b h_remaining_16.1 (P := φᵀ) (fun i j => h j i) (level_three_matrix_membership b h_remaining_16)) (degree_bound_structure_monotone_in_ring h (ackermann_level_ordering (by omega) S)) i t
  rw [k, Matrix.smul_apply, smul_eq_mul] at a
  have := bounded_mul_F b a (K.dependence_transfer.property_preserved_under_inverse (elem_pred_monotone (level_three_matrix_membership b transformed_z i t) (ackermann_level_ordering (by omega) S)))
  rw [mul_inv_cancel_right₀ n] at this
  obtain ⟨d, u⟩ := (K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (K.dependence_transfer.algebraic_element_preserved_forward (Rat.castHom ℂ) this)).2.2.2.2.2.2 q rfl
  obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos (d.trans l)
  refine ⟨c * q.num.natAbs, ?_, Nat.mul_le_mul (Nat.le_of_dvd Z.factorial_pos (Dvd.intro_left _ hc.symm))
    ((Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le u)).trans l)⟩
  rw [hc, Nat.cast_mul, Nat.cast_mul, Nat.cast_natAbs, abs_of_nonneg (Rat.num_nonneg.2 q0), mul_comm (q.den : ℝ), mul_assoc]
  exact congrArg _ (by exact_mod_cast q.den_mul_eq_num)
end
variable {F : ℕ → ℕ} {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ}
theorem c_vertex_element (h : orthogonal_decomposition_approximation_hypotheses_valuation_definitions F) (s : bounded_integral_element_bounded_integrality D R) : ∃ m E π ι, direct_sum_decomposition (m := m) D E π ι ∧ ∀ j, choice_admissibility (E j).L (F R) ∧ neighborhood_structure (F R) (π j) ∧ neighborhood_structure (F R) (ι j) := by
  obtain ⟨m, E, π, ι, a, p⟩ := h D R s
  have x := fun j => ad_mul_vec_swap_right (a j).2.2.2.2.1 zero_mem_V
  refine ⟨m, fun j => bool_flag_fin4 (x j), π, ι, ⟨fun j => ⟨fun e => (a j).2.1.1 ?_, (a j).2.1.2⟩, fun j => ⟨(a j).2.2.2.2.1.1, fun y t =>
    (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.localized_domain_carrier_is_X (x j)).ge ((a j).2.2.2.2.1.2 y t)⟩, fun j => (a j).2.2.2.2.2.1, fun i j => (a j).2.2.2.2.2.2 i, fun y t =>
      (Finset.sum_congr rfl fun j _ => (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y) (rat_det_mul (ι j) (π j)).symm)).trans (p y t),
        fun _ => rfl⟩, fun j => ⟨(a j).1.2.1, (a j).2.2.1, (a j).2.2.2.1⟩⟩
  obtain ⟨g, g', -, -, u, f⟩ := Z.ultraproduct_germs_and_hyperfilter.exists_inverse_pair_acting_on_y0 (x j)
  rw [← one_mulVec (E j).y₀, ← mul_eq_one_comm.1 u, ← mulVec_mulVec, f.trans e, mulVec_zero]
theorem identity_lift_in_equivalence_class {M w r Z : ℕ} {η : vec_2 D.n ℝ → Fin r → ℂ} (h : galois_descent_framework.cartan_matrix_condition M w η) (l : w ≤ Z) {ι : Type} [Finite ι] (v : ι → vec_2 D.n ℝ)
    (m : ∀ i, v i ∈ D.X) : ∃ g ∈ integral_dependence_pred D (D.tag_of M) Z.factorial, ∀ i, g (v i) ≠ 0 := by
  obtain ⟨⟨𝒯, a, -⟩, w_is_grade_zero, f, -⟩ := h
  obtain ⟨t, ht⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℂ) (fun i => η (v i)) fun i => a.model.ne _ (m i)
  obtain ⟨e, he⟩ := Nat.dvd_factorial w_is_grade_zero l
  have s : (∑ i, (t fun j => if i = j then 1 else 0) • fun y => η y i) ∈ integral_dependence_pred D (D.tag_of M) w :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (f i)
  refine ⟨_ ^ e, ⟨pow_mem (S := matrix_entrywise_analytic_complex_structure_analytic_matrices.P.symplectic_family_condition D) s.1 e, fun γ c y u => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ c y u, mul_pow, ← pow_mul, he]⟩, fun i => pow_ne_zero e fun z => ht i (Eq.trans ?_ z)⟩
  rw [LinearMap.pi_apply_eq_sum_univ, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem field_property_under_hypotheses (cn : matrix_entrywise_analytic_complex_structure_analytic_matrices.image_density_property) (proj_second_component : domain_regular_axiom) (property_downward : descent_approximation_framework.joint_property_prop) (g : fast_growing_structure F) : main_conclusion_from_hypotheses_approximation_hypotheses_valuation_definitions F := fun de p_lifts_to_ring hs D D' α z M R s s' lv sq az p => by
  obtain ⟨m, E, π, ι, c, e⟩ := c_vertex_element de s
  have h : structure_jordan_hom_data D D' (map_to_real_x α) z := ⟨flattening_exists.phi_preserves_bracket p.lie, p.exists_commute.1, p.mem⟩
  have r := eval_le_constant_bound g R
  have b : growth_param_conditions (F R) := le_trans s.1 r
  have r1 := bound_A_monotone 9 (F R)
  have r2 : F (A 9 (F R)) ≤ F (F (F R)) := g.mono (g.le _)
  have minimum_exponential_sum_implies_zero_derivative := (eval_le_constant_bound g _).trans r2
  have bound_on_exponential_expression := s.2.1.1.trans r
  have y0_in_domain_X : ∀ i, vanishing_ideal_cone_geometry (A 0 (F R)) (D.y₀ i) := fun i => elem_pred_monotone (s.2.2 (i, ())) r
  have one_le_y_x := fun j => matrix_vector_product_in_two_levels_up b bound_on_exponential_expression (e j).2.1 y0_in_domain_X
  have norm_estimate_quadratic_remainder : ∀ j, bounded_integral_element_bounded_integrality (E j) (A 9 (F R)) := fun j => ⟨gl_scaling_invariance.tower_one_lower_bound b, ⟨(e j).1.1.trans r1, fun i k t => ((e j).1.2 i k t).trans (Nat.cast_le.2 r1)⟩,
    fun i => by rw [c.b j]; exact elem_pred_monotone (one_le_y_x j i.1) (ackermann_level_ordering (by omega) _)⟩
  have h_cont_diff_eventually := fun j => matrix_product_in_two_levels_up (j := 0) b bound_on_exponential_expression (degree_bound_structure_monotone_in_ring sq r) (e j).2.2
  choose q real_inner_product_compatibility using fun j => flattening_exists.morphism_scalar_multiple_result (E j) D' _ (c.s j) (p_adic_span_submodule c p.lie j)
  choose a ad_orthogonality al using fun j => countable_alg_closed b (e j).1 (contracted_sum_monotone_in_ring s' r).2.1 (c.s j) (degree_bound_structure_monotone_in_ring (h_cont_diff_eventually j) (ackermann_level_ordering (by omega) _)) (real_inner_product_compatibility j) (twisted_form_nonneg c h p.lie (real_inner_product_compatibility j))
    ((ackermann_level_ordering (by omega) _).trans minimum_exponential_sum_implies_zero_derivative)
  choose Γ l1 choice_q_H_pi_bound using fun j => p_lifts_to_ring (E j) D' _ (trace_sequence π ι α z j D.y₀) M _ (norm_estimate_quadratic_remainder j) (contracted_sum_monotone_in_ring s' (r.trans r1)) (c.s j) (good_parameters_monotone_in_ring lv (r.trans r1))
    (degree_bound_structure_monotone_in_ring (h_cont_diff_eventually j) (ackermann_level_ordering (by omega) _)) (fun i => sum_in_next_level b (matrix_vector_product_in_two_levels_up b bound_on_exponential_expression (degree_bound_structure_monotone_in_ring sq r) (fun t => bounded_sub_F b (elem_pred_monotone (y0_in_domain_X t) (ackermann_level_ordering (by omega) _))
      (matrix_vector_product_in_two_levels_up b (e j).1.1 (e j).2.2 (one_le_y_x j) t)) i.1) (elem_pred_monotone (az i) (r.trans (bound_A_monotone 8 _)))) (p_adic_span_submodule c p.lie j) (c_k_in_T c h j _) (image_in_domain c h zero_mem_V _ zero_mem_V)
  have n' := s'.2.1.1.trans (r.trans (r1.trans minimum_exponential_sum_implies_zero_derivative))
  have h_norm_eq_3 := bound_on_exponential_expression.trans (r1.trans minimum_exponential_sum_implies_zero_derivative)
  have bounded_of_succ := fun j => property_R_monotone_with_params (S := structure_equiv_lift (π j)) (fun β i => c.bounded_of_succ (fun j => coprime_denominator_is_trivial (degree_bound_structure_monotone_in_ring (e j).2.1 (r1.trans minimum_exponential_sum_implies_zero_derivative)))
    (fun j => coprime_denominator_is_trivial (degree_bound_structure_monotone_in_ring (e j).2.2 (r1.trans minimum_exponential_sum_implies_zero_derivative))) dvd_rfl i j) (l1 j).2.1.ne'
  have theta_specialization : ∀ j, ∃ w r η, w ≤ F (F (F R)) ∧ galois_descent_framework.cartan_matrix_condition (D := E j) 3 w (r := r) η := fun j =>
    let ⟨w, r, η, _, u, v, _⟩ := hs _ _ (norm_estimate_quadratic_remainder j) _ le_rfl 3 1 ⟨three_pos, dvd_rfl, gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num)⟩ one_pos (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num))
    ⟨w, r, η, (le_self_add.trans u).trans r2, v.1⟩
  have o : ∀ {x}, x ≤ A 5 (F (F (F R))) → x ≤ iterate_99 F R := fun t => tower_bound_triple_composition g t
  replace b : growth_param_conditions (F (F (F R))) := le_trans b (r1.trans minimum_exponential_sum_implies_zero_derivative)
  generalize F (F (F R)) = Z at r2 ad_orthogonality al n' h_norm_eq_3 bounded_of_succ theta_specialization o b
  have f1 := gl_scaling_invariance.A_factorial_bound b (j := 0) (le_refl Z)
  have u : ∀ {x i j}, x ≤ A i Z → i ≤ j → x ≤ A j Z := fun t l => t.trans (ackermann_level_ordering l Z)
  refine ⟨(⨅ j, polynomial_nat_bounded_by_power (structure_equiv_lift (π j)) (D.tag_of (3 * (Z.factorial * Z.factorial))) (Γ j)) ⊓ D.tag_of (3 * (Z.factorial * Z.factorial)),
    Z.factorial * Z.factorial * Z.factorial, Z.factorial * Z * Z.factorial * Z.factorial, subgroup_index_bound_monotone_in_ring (bounded_rel_index_implies_property (Y := Z ^ m) inf_le_right ?_
      (by positivity) (dvd_mul_right _ _)) (o (gl_scaling_invariance.filter_mul_step b (u (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b (j := 0) (le_refl Z) (c.m_leq_D_n.trans h_norm_eq_3)) (by omega))
        (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num)) (gl_scaling_invariance.filter_mul_step b f1 f1)) (u (gl_scaling_invariance.nat_poly_bound_growth_bound_predicates b (j := 0) h_norm_eq_3 (gl_scaling_invariance.ring_hom_agreement_on_vanishing_elements b (by norm_num))) (by omega))))),
    by positivity, o (gl_scaling_invariance.ad b (u (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.filter_mul_step b f1 f1) (u f1 (by omega))) (by omega))
      (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.filter_mul_step b (gl_scaling_invariance.filter_mul_step b f1 (bound_A_monotone 1 Z)) (u f1 (by omega))) (u f1 (by omega)))), fun Ξ t => index_type_constructor c h p.lie cn proj_second_component property_downward lv.2.1 real_inner_product_compatibility ad_orthogonality n'
        (fun j => Nat.mul_le_mul_right _ (al j)) (fun β i => ?_) t fun j => ?_⟩
  · rw [Subgroup.inf_relIndex_right]
    exact ⟨Subgroup.relIndex_iInf_ne_zero fun j => (bounded_of_succ j).1, (Subgroup.relIndex_iInf_le _).trans ((Finset.prod_le_pow_card _ _ _
      fun j _ => (bounded_of_succ j).2.trans ((l1 j).2.2.trans r2)).trans_eq (by rw [Finset.card_fin]))⟩
  · refine ⟨la (Subgroup.mem_inf.1 i).2, fun j => ?_⟩
    obtain ⟨-, δ, d, k⟩ := mem_projection_iff.1 (Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 i).1 j)
    exact ⟨δ, (l1 j).1 d, k, choice_q_H_pi_bound j δ d⟩
  · obtain ⟨w, r, η, v, k⟩ := theta_specialization j
    obtain ⟨f, x, y⟩ := identity_lift_in_equivalence_class k v (fun i : Ξ => map_to_real_x (π j) *ᵥ i.1) fun i => ad_mul_vec_swap_right (c.h j) (t i.2)
    exact ⟨f, x, fun i m => y ⟨i, m⟩⟩
end fast_growing_bounds_algebraic.irreducible_triple_structure.jordan_homomorphism_decomposition
