import Proofs.coefficient_state_sequence
import Proofs.algebraic_closure_intertwining
import Proofs.homogeneous_poly_scaling_bounds_2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open Matrix Complex MvPolynomial automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.N.bounded_integrality matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open almost_complex_lattice_automorphic.transfer_structure_congruence (taylor_determinant SL determinant_cross_symmetry nonvanishing_jacobian_condition)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (eval_pair_in)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.bordered_matrix_and_killing_form (fromBlocks_2 det_border_extension)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open fast_growing_bounds_algebraic.gl_scaling_invariance (base_three_property_automorphism_valuation_transfer up tower_one_lower_bound ring_hom_agreement_on_vanishing_elements A_composition_law_bounded_growth_height_transcendence A_monotone_lie_algebra_determinant_bounds monotone_nat_index)
open fast_growing_bounds_algebraic.transcendence_flatness_framework (coefficient_zero_on_inr property_N p_is_unit abs_bound mem_A_j_div_mem_A_j cauchy_approximation ratio_of_values_A1 mulVec_single_diag approx_of_leq_R main_hypothesis_bundle_cyclotomic_field_height_bounds cyclotomic_field_class enhanced_hypothesis_with_factorial_unit polynomial_growth_bound_approximation_growth_bounds)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {c : chart_data_structure D} {k : ℕ} {α : sq_matrix D.n ℚ} {y : vec_2 D.n ℝ} {ζ z : ℂ} {A : Type} [CommRing A] [Algebra ℂ A]
  {R : derivation_eval_structure A c.N} {τ : symplectic_family_condition D →ₐ[ℂ] A} {e e' : A} {B : Matrix (Fin D.n) (Fin c.N) ℂ} {G : Matrix (Fin c.N) (Fin D.n) ℂ} {ν : ℂ}
  (X : root_system_parameters c y R τ e B G ν)
  (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (cn : image_density_property) (lv : almost_complex_lattice_automorphic.F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : almost_complex_lattice_automorphic.F.gram_matrix_determinant) (field_special_element_in_closure : almost_complex_lattice_automorphic.F.special_element_in_closure) (combined_symplectic_specialization_result : almost_complex_lattice_automorphic.F.product_ideal_membership_ideal_membership_bounds)
  (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (wz : nonvanishing_jacobian_condition) (disjoint_complement_and_subgroup : determinant_cross_symmetry) (sl : SL) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (w : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D 3 (C.θ 3) k) (g : diophantine_approximation_condition_form_preservation_diophantine C c k ζ z) (h : D.matrix_entrywise_bounded_analytic y)
  {i₀ : Fin (C.r 3)} {I : Fin (c.N + 1) → Fin (C.r 3)} (h0 : coefficient_true_branch C i₀ y ≠ 0) (hI : taylor_determinant c (witt_vector_twist C 3 ∘ I) y ≠ 0)
  (he : e' = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • e ^ k)
include X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he
theorem existence_homogeneous_polynomial_relations (a : D.matroid_isomorphism D α) {M k' : ℕ} (p : 0 < M) (d : 3 ∣ M) (f₁ : ∀ i, D.symplectic_change_of_basis M k (e_is_idempotent α k (coefficient_true_branch C i))) (w' : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M (C.θ M) k')
    {t₀ : Fin (C.r M)} (n0 : witt_vector_twist C M t₀ y ≠ 0) : ∃ (Γ : Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3)) → A) (P : MvPolynomial _ ℂ)
    (Q : _ → Fin (c.N + 1) → MvPolynomial _ ℂ), (P.IsHomogeneous ((c.N + 1) * (k' + k) + 1) ∧
      ∀ t r, (Q t r).IsHomogeneous ((c.N + 1) * (k' + k) + 1)) ∧
    (∀ q, R.ev (Γ q) = proportional_entries_from (C.θ M) t₀ y q.1 * (h_lift_zmod C k α q.2 y / coefficient_true_branch C i₀ y)) ∧
    (∃ ω, ∀ q (f : symplectic_family_condition D), f.1 = real_to_complex C k M α q → Γ q = τ f * ω) ∧ R.ev (aeval Γ P) = 1 ∧
    (∀ j (f : symplectic_family_condition D), f.1 = h_lift_zmod C k α j → Γ (t₀, j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (t₀, .inl (I r)) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (t₀, .inl (I r))) := by
  haveI := X.dom
  have index_three := (C.base M p d).1
  have paired_weight_bracket_h_e_op_o : ∀ j, D.symplectic_change_of_basis M k (h_lift_zmod C k α j) := Sum.rec (fun i => divisibility_preserves_modular_property lv d (componentwise_preserves_property w i)) f₁
  have twist_map := fun J => iterated_product_property c wo (F := real_to_complex C k M α ∘ J) fun _ => bounded_fn_mul (componentwise_preserves_property w' _) (paired_weight_bracket_h_e_op_o _)
  have vanishing_propagation := (product_function_factorization c (α := α) hc ce cn w w' t₀ I h.1).trans_ne (mul_ne_zero (pow_ne_zero _ n0) hI)
  have al := fun x m => ratio_of_products_nonvanishing c (x := x) a2 hc ce cn lv field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w p d w' g m a t₀ I
  have ar := fun x m => theta_entry_algebraicity (C := C) (x := x) a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk p d m a t₀
  let m : _ → symplectic_family_condition D := fun t => ⟨witt_vector_twist C M t, index_three.jet_implies t⟩
  let η : _ → symplectic_family_condition D := fun j => ⟨h_lift_zmod C k α j, (paired_weight_bracket_h_e_op_o j).1⟩
  let H : _ × _ → A := fun q => e ^ (k' + k) * τ (m q.1 * η q.2)
  have hD : ∀ J, (R.ideal_map_preservation (H ∘ J)).det = ν • (e ^ ((c.N + 1) * (k' + k) + 1) * τ ⟨_, (twist_map J).1⟩) := fun J =>
    (X.wr (k' + k) (fun i => m (J i).1 * η (J i).2) _ rfl).symm
  generalize hb : (fun r => (t₀, Sum.inl (I r))) = b at vanishing_propagation al
  generalize (c.N + 1) * (k' + k) + 1 = j at twist_map hD ⊢
  choose Q q_bracket_bound pm_identity using fun J => (w'.2 j fun x => taylor_determinant c (real_to_complex C k M α ∘ J) x * taylor_determinant c (real_to_complex C k M α ∘ b) x ^ (k' - 1)).1
    (by rw [mul_decompose_succ w'.1]; exact bounded_fn_mul (twist_map J) (power_preserves_property_diagonalization_polynomial_relations (twist_map b) _))
  have hs : ∀ x, witt_vector_twist C M t₀ x ≠ 0 → ∀ Q : MvPolynomial _ ℂ, Q.IsHomogeneous j →
      eval (C.θ M x) Q = witt_vector_twist C M t₀ x ^ j * eval (proportional_entries_from (C.θ M) t₀ x) Q := fun x n Q q =>
    (congrArg (eval · Q) (funext fun j => (mul_div_cancel₀ _ n).symm)).trans (solution_constraints.hom_preserves_smul q _ _)
  obtain ⟨l, Λ, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := proj (Fin (C.r M)) (right_ne_zero_of_mul ((hs y n0 _ (q_bracket_bound b)).symm.trans_ne
    ((pm_identity b y h.1).symm.trans_ne (mul_ne_zero vanishing_propagation (pow_ne_zero _ vanishing_propagation)))))
  have ev_negation_identity := fun J => (m_divisible_by_three _).1 _ (q_bracket_bound J)
  have vec_mul_matrix_col_expansion : ∀ Q x, (aeval m Q).1 x = eval (C.θ M x) Q := fun Q x => aeval_map_subtype_eq_aeval ((Pi.evalAlgHom ℂ _ x).comp (symplectic_family_condition D).val) m Q
  have rel : ∀ J, τ (aeval m (map algebraic_closure_Q_in_C.subtype (Λ (Q b))) * ⟨_, (twist_map J).1⟩ - aeval m (map algebraic_closure_Q_in_C.subtype (Λ (Q J))) * ⟨_, (twist_map b).1⟩) = 0 :=
    fun J => (X.ev _).2.2 (den c le_H_plus_one_times_pi field_special_element_in_closure (Subtype.prop _) (mul_mem (m t₀).2 (twist_map b).1) h.1 (mul_ne_zero n0 vanishing_propagation) fun x o n => by
      obtain ⟨n1, shift_two⟩ : witt_vector_twist C M t₀ x ≠ 0 ∧ taylor_determinant c (real_to_complex C k M α ∘ b) x ≠ 0 := mul_ne_zero_iff.1 n
      have e : eval (proportional_entries_from (C.θ M) t₀ x) (Q J) = eval (proportional_entries_from (C.θ M) t₀ x) (Q b) *
          (taylor_determinant c (real_to_complex C k M α ∘ J) x / taylor_determinant c (real_to_complex C k M α ∘ b) x) := mul_left_cancel₀ (pow_ne_zero j n1) (by
        rw [← mul_assoc, ← hs x n1 _ (q_bracket_bound J), ← hs x n1 _ (q_bracket_bound b), ← pm_identity J x o.1, ← pm_identity b x o.1]
        field_simp)
      change (aeval m _).1 x * taylor_determinant c (real_to_complex C k M α ∘ J) x - (aeval m _).1 x * taylor_determinant c (real_to_complex C k M α ∘ b) x = 0
      rw [vec_mul_matrix_col_expansion, vec_mul_matrix_col_expansion, hs x n1 _ (ev_negation_identity b), hs x n1 _ (ev_negation_identity J), (m_divisible_by_three _).2 _ (ar x o), (m_divisible_by_three _).2 _ (ar x o), e, choice_q_H_pi_bound _ _ (al x o J)]
      field_simp
      ring)
  have e0 := X.ne.1
  obtain ⟨omega_singleton, hω⟩ := (X.loc (e ^ k' * τ (m t₀)) (by
    rw [map_mul, map_pow, (X.ev _).1]; exact mul_ne_zero (pow_ne_zero _ e0) n0)).exists_left_inv
  obtain ⟨ω, h_omega_ge_half⟩ : ∃ ω, ω = (R.ev e ^ k * coefficient_true_branch C i₀ y)⁻¹ • omega_singleton := ⟨_, rfl⟩
  have h_eval_expand : ∀ q, R.ev (ω * H q) = proportional_entries_from (C.θ M) t₀ y q.1 * (h_lift_zmod C k α q.2 y / coefficient_true_branch C i₀ y) := fun q => by
    have := congrArg R.ev hω
    rw [map_mul, map_one] at this
    simp only [h_omega_ge_half, H, map_mul, map_pow, map_smul, eq_inv_of_mul_eq_one_left this, (X.ev _).1, smul_eq_mul]
    change _ * (_ * witt_vector_twist C M t₀ y)⁻¹ * (_ * (witt_vector_twist C M q.1 y * h_lift_zmod C k α q.2 y)) = witt_vector_twist C M q.1 y / witt_vector_twist C M t₀ y * _
    field_simp
    ring
  let Q' := fun J => rename (fun t => (t, Sum.inl (β := Fin (C.r 3)) i₀)) (map algebraic_closure_Q_in_C.subtype (Λ (Q J)))
  have volume_bound_measure : ∀ J, aeval (fun q => ω * H q) (Q' J) =
      τ (aeval m (map algebraic_closure_Q_in_C.subtype (Λ (Q J)))) * (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j := fun J => by
    rw [aeval_rename, aeval_map_subtype_eq_aeval, ← matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_scaled_homogeneous_graded_module_integrality _ _ (ev_negation_identity J)]
    exact congrArg (aeval · _) (funext fun t => by simp only [Function.comp, H, map_mul]; ring)
  have zero_pos_def : (R.ideal_map_preservation (H ∘ b)).det ≠ 0 := fun q => by
    have := congrArg R.ev q
    rw [hD, map_smul, map_mul, map_pow, (X.ev _).1, map_zero] at this
    exact mul_ne_zero X.ne.2 (mul_ne_zero (pow_ne_zero _ e0) vanishing_propagation) this
  have key : ∀ t (x : A) (y : _ → A), (R.ideal_map_preservation (H ∘ b)).det * x = ∑ r, (R.ideal_map_preservation (Function.update (H ∘ b) r (H t))).det * y r →
      aeval (fun q => ω * H q) (Q' b) * x = ∑ r, aeval (fun q => ω * H q) (Q' (Function.update b r t)) * y r :=
    fun t x y q => mul_left_cancel₀ zero_pos_def (by
      rw [mul_left_comm, q, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have := rel (Function.update b r t)
      rw [map_sub, map_mul, map_mul] at this
      rw [← Function.comp_update, hD, hD, volume_bound_measure, volume_bound_measure, Algebra.smul_def, Algebra.smul_def]
      linear_combination (ω * e ^ (k' + k) * τ (η (.inl i₀))) ^ j * algebraMap ℂ A ν * e ^ j * y r * this)
  have ac : ∀ J ν, vanishing_ideal_cone_geometry ((Q' J).coeff ν) := fun J ν => by
    simp only [Q', ← map_rename, coeff_map]; exact iff_is_algebraic.1 (Subtype.prop _)
  refine ⟨fun q => ω * H q, Q' b, fun t r => Q' (Function.update b r t),
    ⟨(ev_negation_identity _).rename_isHomogeneous, fun _ _ => (ev_negation_identity _).rename_isHomogeneous⟩, h_eval_expand, ⟨ω * e ^ (k' + k), fun q f o => ?_⟩, ?_, fun j f q => ?_, fun t => ?_⟩
  · obtain rfl : f = m q.1 * η q.2 := Subtype.ext o
    exact (mul_assoc _ _ _).symm.trans (mul_comm _ _)
  · rw [aeval_map_subtype_eq_aeval, aeval_rename, ← l1, ← (m_divisible_by_three _).2 _ (ar y h)]
    exact congrArg (eval · _) (funext fun t => (h_eval_expand _).trans ((congrArg _ (div_self h0)).trans (mul_one _)))
  · obtain rfl : f = η j := Subtype.ext q
    simp only [H, he, h_omega_ge_half, map_mul, smul_mul_assoc]
    exact congrArg _ (by linear_combination e ^ k * τ (η j) * hω)
  obtain ⟨c1, c2⟩ := det_divides_d_power_n R (H ∘ b) (H t)
  subst hb
  refine ⟨key t _ _ ?_, fun a => key t _ _ ?_⟩
  · rw [mul_left_comm, c1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => mul_left_comm _ _ _
  · simp only [Derivation.leibniz, smul_eq_mul]
    rw [mul_add, mul_left_comm, ← mul_assoc _ (H t), c1, c2, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by simp only [Function.comp]; ring

variable {t : Fin (C.r 3) → symplectic_family_condition D} (ht : ∀ i, (t i).1 = coefficient_true_branch C i) (a : D.matroid_isomorphism D α) (b : map_submodule_by_linear D α y = y) (ch : almost_complex_lattice_automorphic.N.arc_relation_property) (h_algebra_closure_prop : matrix_entrywise_analytic_complex_structure_analytic_matrices.algebra_closure_property)
  (good_dim : F.bounded_linear_independence_cardinality_center_axioms_and_special_points) (pd : fast_growing_bounds_algebraic.transcendence_flatness_framework.degree_reduction_with_derivation) {normalized_valuation_ratio_diophantine_approximation_and_valuation : ℕ} (J₀ : main_hypothesis_bundle_cyclotomic_field_height_bounds C c k normalized_valuation_ratio_diophantine_approximation_and_valuation ζ z y α)
include ht a b ch h_algebra_closure_prop good_dim pd J₀
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem existence_bounded_index_polynomial_relations : ∃ (ι : Type) (_ : Fintype ι) (Γ : ι → A) (u : Fin (C.r 3) ⊕ Fin (C.r 3) → ι) (P : MvPolynomial ι ℂ)
    (Q : ι → Fin (c.N + 1) → MvPolynomial ι ℂ), (Fintype.card ι ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ fast_growing_bounds_algebraic.analytic_path_structure (fast_growing_bounds_algebraic.A 70 normalized_valuation_ratio_diophantine_approximation_and_valuation) P ∧ ∀ t r, fast_growing_bounds_algebraic.analytic_path_structure (fast_growing_bounds_algebraic.A 70 normalized_valuation_ratio_diophantine_approximation_and_valuation) (Q t r)) ∧
    (∀ t, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (R.ev (Γ t))) ∧ R.ev (aeval Γ P) = 1 ∧ (∀ j (f : symplectic_family_condition D), f.1 = h_lift_zmod C k α j → Γ (u j) = e' * τ f) ∧
    ∀ t, aeval Γ P * Γ t = ∑ r, aeval Γ (Q t r) * Γ (u (.inl (I r))) ∧
      ∀ a, aeval Γ P * R.d a (Γ t) = ∑ r, aeval Γ (Q t r) * R.d a (Γ (u (.inl (I r)))) := by
  classical
  haveI := X.dom
  obtain ⟨M, k', p, d, w', sz, f₁, col_dot_symm, ⟨n0, s, s0, e2_matrix_product⟩, h_m_prop, one_point_to_pair_snd⟩ := J₀.one_point_to_pair_snd
  obtain ⟨sd, cm, sα, n1⟩ := J₀.sd
  have f_preserves_bound := sd.1
  obtain ⟨integer_matrix_one, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound⟩ : k ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ k' ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ C.r 3 ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ C.r M ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation ∧ c.N ≤ normalized_valuation_ratio_diophantine_approximation_and_valuation := by omega
  obtain ⟨t₀, n0⟩ : ∃ t, witt_vector_twist C M t y ≠ 0 := Function.ne_iff.1 n0
  obtain ⟨Γ, P, Q, p0, p1, ⟨ω, p2⟩, two_pow_le_ack_three, pow_four_le_two_pow, ad_H_is_diagonalizable⟩ := existence_homogeneous_polynomial_relations X a2 hc ce cn lv le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup sl pc hk w g h h0 hI he a p d f₁ w' n0
  obtain ⟨l, l1, choice_q_H_pi_bound⟩ : ∃ l, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 4 normalized_valuation_ratio_diophantine_approximation_and_valuation) l ∧ ∀ i, e_is_idempotent α k (coefficient_true_branch C i) y = l * coefficient_true_branch C i y := by
    obtain ⟨ψ, s1, s2⟩ := X.sub α a b
    refine ⟨(G * le_pow_base_bound α * B).det ^ k, cauchy_approximation f_preserves_bound ?_ (base_three_property_automorphism_valuation_transfer integer_matrix_one), fun i => mul_left_cancel₀ (pow_ne_zero k X.ne.1) ?_⟩
    · rw [show G * le_pow_base_bound α * B = 1 + G * ((le_pow_base_bound α - 1) * B) by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, X.gb.1, Matrix.mul_assoc, add_sub_cancel], det_one_add_mul_comm,
        Matrix.mul_assoc, X.gb.2]
      exact fast_growing_bounds_algebraic.transcendence_flatness_framework.pm_det_satisfies sd cm.2 sα
    have := congrArg R.ev (s2 k (t i) ⟨_, (f₁ i).1⟩ (by rw [ht]))
    rw [map_smul, (s1 _).1, map_mul, map_mul, map_pow, (X.ev _).1, (X.ev _).1, ht, smul_eq_mul] at this
    exact this.trans (mul_left_comm _ _ _)
  obtain ⟨t₁, P₀, t1, h1⟩ : ∃ (t₁ : ℂ) (P₀ : _ → MvPolynomial (Fin (C.r M)) ℂ), t₁ ≠ 0 ∧ ∀ j, (P₀ j).IsHomogeneous k ∧
      fast_growing_bounds_algebraic.analytic_path_structure (fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (P₀ j) ∧ ∀ x ∈ D.X, coefficient_true_branch C i₀ x ^ (k' - 1) * h_lift_zmod C k α j x = t₁ * eval (C.θ M x) (P₀ j) := by
    obtain ⟨⟨t₁, P₁, t1, h1⟩, t₂, P₂, t2, h2⟩ := one_point_to_pair_snd i₀
    have q_bracket_bound : ∀ j, fast_growing_bounds_algebraic.analytic_path_structure (fast_growing_bounds_algebraic.A 0 normalized_valuation_ratio_diophantine_approximation_and_valuation) (P₁ j) := fun j => ⟨(h1 j).1.totalDegree_le.trans integer_matrix_one, (h1 j).2.1⟩
    have pm_identity : ∀ j, fast_growing_bounds_algebraic.analytic_path_structure (fast_growing_bounds_algebraic.A 0 normalized_valuation_ratio_diophantine_approximation_and_valuation) (P₂ j) := fun j => ⟨(h2 j).1.totalDegree_le.trans integer_matrix_one, (h2 j).2.1⟩
    have countable_mv_polynomial : Fintype.card (Fin (C.r M)) ≤ fast_growing_bounds_algebraic.A 0 normalized_valuation_ratio_diophantine_approximation_and_valuation := (Fintype.card_fin _).trans_le four_vector_interleave
    have e1 := (h1 i₀).2.2 y h.1
    have e2 := (h2 i₀).2.2 y h.1
    have g_inverse_lipschitz : eval (C.θ M y) (P₂ i₀) ≠ 0 := right_ne_zero_of_mul (e2.symm.trans_ne (mul_ne_zero (pow_ne_zero _ h0)
      (div_ne_zero (b.symm ▸ h0) (pow_ne_zero _ (eval_nonvanishing cn a h.1)))))
    have : fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 6 normalized_valuation_ratio_diophantine_approximation_and_valuation) (t₂ / t₁) := by
      convert mem_A_j_div_mem_A_j f_preserves_bound (abs_bound f_preserves_bound l1 (property_N (mulVec_single_diag f_preserves_bound countable_mv_polynomial (v := s • C.θ M y) (q_bracket_bound i₀) e2_matrix_product))) (property_N (mulVec_single_diag f_preserves_bound countable_mv_polynomial (v := s • C.θ M y) (pm_identity i₀) e2_matrix_product)) using 1
      simp only [choice_q_H_pi_bound] at e1 e2
      rw [solution_constraints.hom_preserves_smul (h1 i₀).1, solution_constraints.hom_preserves_smul (h2 i₀).1, div_eq_div_iff t1 (mul_ne_zero (pow_ne_zero _ s0) g_inverse_lipschitz)]
      linear_combination s ^ k * l * e1 - s ^ k * e2
    refine ⟨t₁, Sum.elim P₁ fun j => MvPolynomial.C (t₂ / t₁) * P₂ j, t1, Sum.rec (fun j => ⟨(h1 j).1, p_is_unit (q_bracket_bound j), (h1 j).2.2⟩)
      fun j => ⟨(h2 j).1.C_mul _, p_is_unit (fast_growing_bounds_algebraic.transcendence_flatness_framework.approx_const f_preserves_bound this (p_is_unit (pm_identity j))), fun x m => ((h2 j).2.2 x m).trans ?_⟩⟩
    rw [Sum.elim_inr, map_mul, eval_C, ← mul_assoc, mul_div_cancel₀ _ t1]
  have v0 : ∀ q, fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry (fast_growing_bounds_algebraic.A 9 normalized_valuation_ratio_diophantine_approximation_and_valuation) (R.ev (Γ q)) := fun q => by
    rw [p1]
    refine abs_bound f_preserves_bound (property_N (ratio_of_values_A1 f_preserves_bound (x := C.θ M y) ⟨Function.ne_iff.2 ⟨t₀, n0⟩, s, s0, e2_matrix_product⟩ q.1 t₀)) ?_
    obtain ⟨_, i | i⟩ := q
    · exact property_N (ratio_of_values_A1 f_preserves_bound h_m_prop i i₀)
    · change fast_growing_bounds_algebraic.vanishing_ideal_cone_geometry _ (e_is_idempotent α k (coefficient_true_branch C i) y / _)
      rw [choice_q_H_pi_bound, mul_div_assoc]
      exact property_N (abs_bound f_preserves_bound l1 (property_N (ratio_of_values_A1 f_preserves_bound h_m_prop i i₀)))
  have paired_weight_bracket_h_e_op_o : ∀ q, D.symplectic_change_of_basis M (k' + k) (real_to_complex C k M α q) := fun q => bounded_fn_mul (componentwise_preserves_property w' _)
    (Sum.rec (motive := fun j => D.symplectic_change_of_basis M k (h_lift_zmod C k α j)) (fun i => divisibility_preserves_modular_property lv d (componentwise_preserves_property w i)) f₁ q.2)
  let φ : _ → symplectic_family_condition D := fun q => ⟨_, (paired_weight_bracket_h_e_op_o q).1⟩
  have vec_mul_matrix_col_expansion : ∀ {κ : Type} (u : κ → _) (f : MvPolynomial κ ℂ) x, (aeval (fun o => φ (u o)) f).1 x = eval (fun o => real_to_complex C k M α (u o) x) f :=
    fun u f x => aeval_map_subtype_eq_aeval ((Pi.evalAlgHom ℂ _ x).comp (symplectic_family_condition D).val) _ f
  have omega_ne_zero_x : ω ≠ 0 := fun o => by
    have := p1 (t₀, .inl i₀)
    rw [p2 _ (φ _) rfl, o, mul_zero, map_zero] at this
    exact mul_ne_zero (div_ne_zero n0 n0) (div_ne_zero h0 h0) this.symm
  have twist_unit : ∀ {κ : Type} (u : κ → _) e (f : MvPolynomial κ ℂ), f.IsHomogeneous e →
      (aeval (fun o => Γ (u o)) f = 0 ↔ ∀ x ∈ D.X, eval (fun o => real_to_complex C k M α (u o) x) f = 0) := fun u e f o => by
    rw [funext fun q => p2 (u q) (φ _) rfl, matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.aeval_scaled_homogeneous_graded_module_integrality _ _ o, ← aeval_map_subtype_eq_aeval, mul_eq_zero, or_iff_left (pow_ne_zero _ omega_ne_zero_x), (X.ev _).2]
    simp only [vec_mul_matrix_col_expansion]
  have h_cont_diff_2 : Fintype.card (Fin (C.r M) × (Fin (C.r 3) ⊕ Fin (C.r 3))) ≤ fast_growing_bounds_algebraic.A 2 normalized_valuation_ratio_diophantine_approximation_and_valuation := by
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    exact by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound
  have key := pd A _ R X.dom _ Γ (fun r => (t₀, .inl (I r))) (fun p => ∃ x, fast_growing_bounds_algebraic.transcendence_flatness_framework.theta_span_condition_cyclotomic_field_height_bounds D (C.θ M) x ∧ ∃ s : ℂ, ∀ q,
    p q = s * (x q.1 * eval x (P₀ q.2))) (fast_growing_bounds_algebraic.A 30 normalized_valuation_ratio_diophantine_approximation_and_valuation) _ P Q (tower_one_lower_bound f_preserves_bound) (Nat.lt_of_add_one_le (by repeat' first | exact base_three_property_automorphism_valuation_transfer ‹_› | exact up ‹_› | exact ring_hom_agreement_on_vanishing_elements f_preserves_bound (by decide) | with_reducible first | apply fast_growing_bounds_algebraic.gl_scaling_invariance.ad f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.filter_mul_step f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.nat_poly_bound_growth_bound_predicates f_preserves_bound | apply fast_growing_bounds_algebraic.gl_scaling_invariance.A_factorial_bound f_preserves_bound)) (by
      have B := tower_one_lower_bound f_preserves_bound (j := 9)
      have : fast_growing_bounds_algebraic.K.sc_reaches_class (fast_growing_bounds_algebraic.K.iterated_ack_right_bound B) (C.r M) 0 := ⟨base_three_property_automorphism_valuation_transfer four_vector_interleave⟩
      have : fast_growing_bounds_algebraic.K.sc_reaches_class (fast_growing_bounds_algebraic.K.iterated_ack_right_bound B) (C.r 3) 0 := ⟨base_three_property_automorphism_valuation_transfer power_p_minus_one_in_closure⟩
      have : fast_growing_bounds_algebraic.K.sc_reaches_class (fast_growing_bounds_algebraic.K.iterated_ack_right_bound B) normalized_valuation_ratio_diophantine_approximation_and_valuation 0 := ⟨base_three_property_automorphism_valuation_transfer le_rfl⟩
      have := (fast_growing_bounds_algebraic.K.class_bounded_equivalence.of_exists_and_bound (s := fast_growing_bounds_algebraic.K.iterated_ack_right_bound B) col_dot_symm).comp
      have := fun j => fast_growing_bounds_algebraic.K.transcendental_witness.mv_polynomial_eval (s := fast_growing_bounds_algebraic.K.iterated_ack_right_bound B) (h1 j).2.1
      exact fast_growing_bounds_algebraic.K.P.approx_relation_monotone_approximation_and_algebraic_transfer (fast_growing_bounds_algebraic.K.valuation_bound_implies_coverage B) (A_composition_law_bounded_growth_height_transcendence.trans_le (A_monotone_lie_algebra_determinant_bounds (by decide))))
    (fun _ ⟨x, m, s, e⟩ s' _ => ⟨x, m, s' * s, fun q => by rw [Pi.smul_apply, e, smul_eq_mul, mul_assoc s']⟩)
    (fun e f o => (twist_unit id e f o).trans ⟨?g1, fun H => ?g2⟩) ?eta2_over_eta3_cubed (fun q => ?analytic_zeta_polynomial_dependence_result) (fun q => property_N (v0 q)) p0 ⟨two_pow_le_ack_three, ad_H_is_diagonalizable⟩
  case g1 =>
    rintro H p ⟨_, ⟨x, m, s', -, rfl⟩, s, e⟩
    rw [show p = (s * s' * s' ^ k * coefficient_true_branch C i₀ x ^ (k' - 1) / t₁) • fun o => real_to_complex C k M α (id o) x from funext fun q => by
      rw [e, solution_constraints.hom_preserves_smul (h1 _).1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff t1]
      change _ = _ * (C.θ M x q.1 * h_lift_zmod C k α q.2 x)
      linear_combination -(s * s' * s' ^ k * C.θ M x q.1) * (h1 q.2).2.2 x m, solution_constraints.hom_preserves_smul o, H x m, mul_zero]
  case g2 =>
    refine fun x m => (vec_mul_matrix_col_expansion id f x).symm.trans ((divisor_x_is_variable le_H_plus_one_times_pi _ (power_preserves_property_diagonalization_polynomial_relations (power_preserves_property_diagonalization_polynomial_relations (componentwise_preserves_property w i₀) (k' - 1)) e).1 _ (aeval (fun o => φ (id o)) f).2
      fun x m => ?_).resolve_left (fun q => pow_ne_zero _ (pow_ne_zero _ h0) (q y h.1)) x m)
    rw [vec_mul_matrix_col_expansion, ← solution_constraints.hom_preserves_smul o]
    refine H _ ⟨_, ⟨x, m, 1, one_ne_zero, (one_smul _ _).symm⟩, t₁, fun q => ?_⟩
    change coefficient_true_branch C i₀ x ^ (k' - 1) * (C.θ M x q.1 * h_lift_zmod C k α q.2 x) = _
    linear_combination C.θ M x q.1 * (h1 q.2).2.2 x m
  case eta2_over_eta3_cubed =>
    rw [show (Γ ∘ fun r => (t₀, .inl (I r))) = (fun i => e' * τ (t i)) ∘ I from funext fun r => pow_four_le_two_pow _ _ (ht _)]
    exact fun q => determinant_nonzero_diagonalization_polynomial_relations X wo w h0 hI he ht (by rw [← ev_of_matrix_det_eq_det, q, map_zero])
  case analytic_zeta_polynomial_dependence_result =>
    obtain ⟨f, f_i_nonzero, v⟩ := transfer_structure_congruence.polynomial_vanishing_transfer.rel h_algebra_closure_prop good_dim p d (matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.eval_top_equals_cN ch le_H_plus_one_times_pi c)
      (G := fun o => real_to_complex C k M α (o.elim q fun r => (t₀, .inl (I r)))) fun o => paired_weight_bracket_h_e_op_o _
    obtain ⟨n, f', q0, o, u⟩ := E.top f_i_nonzero
    exact ⟨n, f', q0, o, (twist_unit _ n f' o).2 fun x m => u _ (v x m)⟩
  obtain ⟨P', Q', r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := key
  rw [A_composition_law_bounded_growth_height_transcendence] at r1
  exact ⟨_, _, Γ, fun j => (t₀, j), P', Q', ⟨h_cont_diff_2, r1⟩, v0, r2, pow_four_le_two_pow, minimum_exponential_sum_implies_zero_derivative⟩
end almost_complex_lattice_automorphic.transcendence_flatness_framework.P
