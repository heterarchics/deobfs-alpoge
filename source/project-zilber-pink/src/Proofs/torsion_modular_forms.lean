import Proofs.modular_form_growth
import Proofs.polynomial_matrix_determinant
import Proofs.lie_norm_main_result
import Proofs.lie_algebra_closure_action
import Proofs.orthogonality_matrix_construction
import Proofs.lie_algebra_nonsingular

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.L
open almost_complex_lattice_automorphic.transcendence_flatness_framework (vanishing_ideal_cone_geometry)
open almost_complex_lattice_automorphic.transcendence_flatness_framework.P (iff_is_algebraic)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.group_action_analytic_solution.polynomial_data_structure (membership_implies_condition)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open W (irreducibility_and_nonzero embedding_data_automorphic_transfer_framework is_zariski_dense_subset nonvanishing_up_to_scalar definable_by_bounded_degree_polynomials)
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k k' : ℕ} {f f' : vec_2 D.n ℝ → ℂ}

theorem compatible_structure_canonical_family (p : 0 < M) (d : 3 ∣ M) : filtration_pair D (D.tag_of M) ((D.tag_of M).relIndex (D.tag_of 3)) := by
  have : NeZero M := ⟨p.ne'⟩
  let ψ : sq_matrix D.n ℤ →+* sq_matrix D.n (ZMod M) := (Int.castRingHom (ZMod M)).mapMatrix
  have : Finite (sq_matrix D.n (ZMod M)) := inferInstanceAs (Finite (Fin D.n → Fin D.n → ZMod M))
  have le : ((Units.map ψ.toMonoidHom).comp (D.tag_of 3).subtype).ker ≤ (D.tag_of M).subgroupOf (D.tag_of 3) := fun γ h => by
    have z : ψ (γ.1.1 - 1) = 0 := by rw [map_sub, map_one, sub_eq_zero]; exact congrArg Units.val h
    exact Subgroup.subset_closure ⟨membership_implies_condition γ.2, fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 (congrFun₂ z i j)⟩
  exact ⟨Subgroup.closure_mono fun γ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩,
    Nat.pos_of_ne_zero (Subgroup.finiteIndex_of_le le).index_ne_zero, le_rfl⟩
theorem bounded_fn_mul (h : D.symplectic_change_of_basis M k f) (h' : D.symplectic_change_of_basis M k' f') : D.symplectic_change_of_basis M (k + k') fun y => f y * f' y :=
  ⟨(symplectic_family_condition D).mul_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, pow_add, mul_mul_mul_comm]⟩
theorem predicate_subtractive (h : D.symplectic_change_of_basis M k f) (h' : D.symplectic_change_of_basis M k f') : D.symplectic_change_of_basis M k fun y => f y - f' y :=
  ⟨(symplectic_family_condition D).sub_mem h.1 h'.1, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, h'.2 γ m y hy, mul_sub]⟩
theorem power_of_bounded_function_q_submodule_and_formal_series (h : D.symplectic_change_of_basis M k f) (a : ℕ) : D.symplectic_change_of_basis M (k * a) fun y => f y ^ a :=
  ⟨(symplectic_family_condition D).pow_mem h.1 a, fun γ m y hy => by
    beta_reduce
    rw [h.2 γ m y hy, mul_pow, pow_mul]⟩
theorem rational_span_real_membership {r : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (s : Span D D.X (D.symplectic_change_of_basis M k) z) :
    D.symplectic_change_of_basis M k f ↔ ∃ f' ∈ Submodule.span ℂ (Set.range fun i y => z y i), Set.EqOn f f' D.X := by
  refine ⟨fun h => ?_, fun ⟨f', m, e⟩ => ?_⟩
  · obtain ⟨b, hb⟩ := s.2 f h
    exact ⟨_, (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨b, rfl⟩, fun y hy => (hb y hy).trans (Finset.sum_apply y _ fun i => b i • fun y => z y i).symm⟩
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 m
  refine ⟨membership_preserved_on_X (sum_mem (S := symplectic_family_condition D) fun i _ => (symplectic_family_condition D).smul_mem (s.1 i).1 (b i)) e, fun γ m y hy => ?_⟩
  rw [e hy, e (group_action_preserves_subset (membership_implies_condition m) hy), Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (congrArg (b i * ·) ((s.1 i).2 γ m y hy)).trans (mul_left_comm _ _ _)
theorem field_special_element_in_closure : F.special_element_in_closure := f_property_from_hypotheses lie_algebra_property_instance lie_instance
theorem x_subset_closure_of_support : D.X ⊆ closure {x | D.matrix_entrywise_bounded_analytic x} := fun x hx =>
  closure_mono (fun _ => And.right) ((field_special_element_in_closure D).2.2 ⊤ x ⟨hx, fun _ _ _ _ => trivial, mem_real_span_top⟩)
theorem has_transition {κ : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ} {x : vec_2 D.n ℝ} {i : κ} (n : θ x i ≠ 0) {Q : MvPolynomial κ ℂ}
    (q : Q.IsHomogeneous k) : eval (θ x) Q = θ x i ^ k * eval (proportional_entries_from θ i x) Q :=
  (congrArg (eval · Q) (show θ x = θ x i • proportional_entries_from θ i x from _root_.funext fun _ => (mul_div_cancel₀ _ n).symm)).trans (solution_constraints.hom_preserves_smul q _ _)

theorem matrix_integral_at_zero_level (eigenvalue_bracket_orthogonality : divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation) (c : chart_data_structure D) (b : growth_param_conditions D) {w r Δ g e : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} (E : embedding_data_automorphic_transfer_framework D M w z Δ) (integer_matrix_norm_bound : ∀ y ∈ D.X, z y ≠ 0)
    {A : Set _} {B : ℝ} (property_embedding_monotone_in_R : is_zariski_dense_subset D M (2 * w) A) (hA : ∀ y ∈ A, D.sd y = 0 ∧ nonvanishing_up_to_scalar B (z y)) {κ ι : Type} [Fintype κ] {θ : vec_2 D.n ℝ → κ → ℂ}
    (wt : good_tuple_structure_polynomial_representation_and_determinant_solvers.p_adic_condition D M θ k) (al : ∀ x, D.matrix_entrywise_bounded_analytic x → ∃ i, θ x i ≠ 0 ∧ ∀ j, vanishing_ideal_cone_geometry (proportional_entries_from θ i x j)) {G : ι → vec_2 D.n ℝ → ℂ} (g1 : ∀ J, D.symplectic_change_of_basis M g (G J))
    (g2 : ∀ y ∈ D.X, ∃ J, G J y ≠ 0) (eta2_over_eta3_cubed : ∀ x, D.matrix_entrywise_bounded_analytic x → ∀ I J, vanishing_ideal_cone_geometry (G I x / G J x)) (holds_quadratic_form_packing_bounds : w + g = k * e) :
    ∃ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous e ∧ ∀ μ, IsAlgebraic ℚ ((P i).coeff μ)) ∧
      (∃ y ∈ D.X, ∃ i, eval (θ y) (P i) ≠ 0) ∧ ∀ y ∈ D.X, ∃ s : ℂ, (fun i => eval (θ y) (P i)) = s • z y := by
  choose P p1 p2 using fun i J => (wt.2 e _).1 (holds_quadratic_form_packing_bounds ▸ bounded_fn_mul (E.theta_specialization i) (g1 J))
  obtain ⟨x₀, x0⟩ := closure_nonempty_iff.1 ⟨_, x_subset_closure_of_support (zero_mem_V (D := D))⟩
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 (integer_matrix_norm_bound x₀ x0.1)
  obtain ⟨J₀, shift_two⟩ := g2 x₀ x0.1
  obtain ⟨c₀, degree_triple, square_cubic_bound⟩ := al x₀ x0
  obtain ⟨l, Λ, l1, choice_q_H_pi_bound, m_divisible_by_three⟩ := transcendence_flatness_framework.P.proj κ (right_ne_zero_of_mul (((p2 i₀ J₀ x₀ x0.1).trans (has_transition degree_triple (p1 i₀ J₀))).symm.trans_ne
    (mul_ne_zero n1 shift_two)))
  have q_bracket_bound := fun i J => (m_divisible_by_three (P i J)).1 e (p1 i J)
  have key : ∀ x, D.matrix_entrywise_bounded_analytic x → ∀ i I j J α β, vanishing_ideal_cone_geometry α → vanishing_ideal_cone_geometry β → z x i * G I x * α = z x j * G J x * β →
      eval (θ x) (map algebraic_closure_Q_in_C.subtype (Λ (P i I))) * α = eval (θ x) (map algebraic_closure_Q_in_C.subtype (Λ (P j J))) * β := fun x h i I j J α β a a' u => by
    obtain ⟨t, t1, t2⟩ := al x h
    rw [p2 i I x h.1, p2 j J x h.1, has_transition t1 (p1 i I), has_transition t1 (p1 j J), mul_assoc, mul_assoc] at u
    rw [has_transition t1 (q_bracket_bound i I), has_transition t1 (q_bracket_bound j J), mul_assoc, mul_assoc, (m_divisible_by_three _).2 _ t2, (m_divisible_by_three _).2 _ t2, ← choice_q_H_pi_bound _ _ a, ← choice_q_H_pi_bound _ _ a',
      mul_left_cancel₀ (pow_ne_zero _ t1) u]
  have triple_product_cubic_bound : eval (θ x₀) (map algebraic_closure_Q_in_C.subtype (Λ (P i₀ J₀))) ≠ 0 := by
    rw [has_transition degree_triple (q_bracket_bound _ _), (m_divisible_by_three _).2 _ square_cubic_bound, l1, mul_one]; exact pow_ne_zero _ degree_triple
  have pm_identity : ∀ i μ, IsAlgebraic ℚ ((map algebraic_closure_Q_in_C.subtype (Λ (P i J₀))).coeff μ) := fun i μ => by
    rw [coeff_map]; exact iff_is_algebraic.1 (Subtype.prop _)
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin r → ι → MvPolynomial κ ℂ, ∀ i J, map algebraic_closure_Q_in_C.subtype (Λ (P i J)) = Q i J := ⟨_, fun _ _ => rfl⟩
  simp only [hQ] at q_bracket_bound pm_identity key triple_product_cubic_bound
  have scale_integer_matrix : ∀ i J, D.symplectic_change_of_basis M (w + g) fun y => eval (θ y) (Q i J) := fun i J => holds_quadratic_form_packing_bounds ▸ (wt.2 e _).2 ⟨_, q_bracket_bound i J, fun _ _ => rfl⟩
  have : Nonempty ι := ⟨J₀⟩
  choose! τ hτ using g2
  have con : ∀ i I J, Set.EqOn (fun x => eval (θ x) (Q i I) * G J x) (fun x => eval (θ x) (Q i J) * G I x) D.X := fun i I J =>
    Set.EqOn.of_subset_closure (s := {x | D.matrix_entrywise_bounded_analytic x}) (fun x h => by
      have := key x h i I i J _ _ (eta2_over_eta3_cubed x h J (τ x)) (eta2_over_eta3_cubed x h I (τ x)) (by ring)
      rwa [mul_div_assoc', mul_div_assoc', div_left_inj' (hτ x h.1)] at this) (analytic_implies_continuous_galois_analytic_approximation c (bounded_fn_mul (scale_integer_matrix i I) (g1 J)).1.1)
      (analytic_implies_continuous_galois_analytic_approximation c (bounded_fn_mul (scale_integer_matrix i J) (g1 I)).1.1) (fun _ q => q.1) x_subset_closure_of_support
  obtain ⟨u, hu⟩ : ∃ u : Fin r → vec_2 D.n ℝ → ℂ, ∀ i J, ∀ y ∈ D.X, eval (θ y) (Q i J) = u i y * G J y :=
    ⟨fun i y => eval (θ y) (Q i (τ y)) / G (τ y) y, fun i J y hy => by
      rw [div_mul_eq_mul_div, eq_div_iff (hτ y hy)]; exact con i J (τ y) hy⟩
  have triple_y_one_one_y_inv : ∀ i, D.symplectic_change_of_basis M w (u i) := fun i => equivariant_function_characterization_filtered_ring_approximation.1 (eigenvalue_bracket_orthogonality D _ _ w g _ _ _ E.pos.1 b (compatible_structure_canonical_family E.pos.2.1 E.pos.2.2.1) (equivariant_function_characterization_filtered_ring_approximation.2 (scale_integer_matrix i J₀))
    (equivariant_function_characterization_filtered_ring_approximation.2 (g1 J₀)) ⟨x₀, x0.1, shift_two⟩ ((analytic_on_chart_iff c).2 fun v boolean_component_weight => by
      have n := hτ _ (c.bij.1 v boolean_component_weight).1
      have a := analytic_on_nhd_composition c (g1 (τ (c.pt v))).1.1 v boolean_component_weight
      exact (((analytic_on_nhd_composition c (scale_integer_matrix i (τ (c.pt v))).1.1 v boolean_component_weight).div a n).congr (((a.continuousAt.eventually_ne n).and
        (c.op.1.eventually_mem boolean_component_weight)).mono fun v' m => (div_eq_iff m.1).2
          (hu i _ _ (c.bij.1 v' m.2).1))).differentiableAt.differentiableWithinAt) (hu i J₀))
  refine ⟨fun i => Q i J₀, fun i => ⟨q_bracket_bound i J₀, pm_identity i⟩, ⟨x₀, x0.1, i₀, triple_product_cubic_bound⟩, fun y hy => ?_⟩
  obtain ⟨j, n⟩ := Function.ne_iff.1 (integer_matrix_norm_bound y hy)
  refine ⟨u j y * G J₀ y / z y j, _root_.funext fun i => ?_⟩
  have par := property_embedding_monotone_in_R.2 _ (two_mul w).ge _ (predicate_subtractive (bounded_fn_mul (triple_y_one_one_y_inv i) (E.theta_specialization j)) (bounded_fn_mul (triple_y_one_one_y_inv j) (E.theta_specialization i))) (fun x m => by
    obtain ⟨a1, -, s, s0, a2⟩ := hA x m
    have hx := property_embedding_monotone_in_R.1 m
    have := key x (((field_special_element_in_closure D).2.1 x hx).2 a1) i (τ x) j (τ x) _ _ ((a2 j).1.isAlgebraic.extendScalars Int.cast_injective)
      ((a2 i).1.isAlgebraic.extendScalars Int.cast_injective) (by ring)
    rw [hu _ _ x hx, hu _ _ x hx] at this
    exact mul_left_cancel₀ (mul_ne_zero (hτ x hx) s0) (by linear_combination this)) y hy
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff n, hu _ _ y hy]
  linear_combination G J₀ y * par

theorem span_inclusion (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (combined_symplectic_specialization_result : F.product_ideal_membership_ideal_membership_bounds) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (wo : group_action_analytic_solution.jacobian_determinant_bound_group_action_analytic_solution) (disjoint_complement_and_subgroup : transfer_structure_congruence.determinant_cross_symmetry) (pc : transfer_structure_congruence.expressible_by_small_circuit) (hk : transfer_structure_congruence.tensor_extension_with_matrix_compatibility) (eigenvalue_bracket_orthogonality : divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation) (S : zeta_measure_structure) : theta_condition S :=
  fun D M w r z Δ A B b E sp property_embedding_monotone_in_R hA => by
  generalize S.C D = C
  obtain ⟨-, p, d, w_is_grade_zero, -⟩ := E.pos
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  have le_H_plus_one_times_pi := main_result_assembly_simultaneous_diagonalization_lie lie_algebra_property_instance lie_instance arc_relation_property_instance eventual_algebraicity_holds
  have wz := transfer_structure_congruence.Ab.lie_algebra_result lie_algebra_property_instance lie_instance le_H_plus_one_times_pi
  have bs := (C.base M p d).1
  obtain ⟨k, wt⟩ := bs.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero wt.1.ne'
  obtain ⟨a, a0, ha⟩ := transcendence_flatness_framework.P.theta_power_homogeneous_poly c a2 field_property_instance le_H_plus_one_times_pi field_special_element_in_closure combined_symplectic_specialization_result wo wz disjoint_complement_and_subgroup pc hk p d wt
  obtain ⟨⟨β, hβ⟩, -⟩ := smoothness_elimination_density.lie_algebra_main.lie_main_result lie_algebra_property_instance lie_instance matrix_entry_bound_conjTranspose D
  have al : ∀ x, D.matrix_entrywise_bounded_analytic x → ∃ i, C.θ M x i ≠ 0 ∧ ∀ j, vanishing_ideal_cone_geometry (proportional_entries_from (C.θ M) i x j) := fun x h => (Function.ne_iff.1 (bs.model.ne x h.1)).imp
    fun i n => ⟨n, transcendence_flatness_framework.P.theta_entry_algebraicity a2 field_special_element_in_closure combined_symplectic_specialization_result pc hk p d h ((field_property_instance D 1).2 1 (membership_implies_condition (D.tag_of 1).one_mem)) i⟩
  have theta_specialization : ∀ i, D.symplectic_change_of_basis M (k + 1) fun y => C.θ M y i := fun i =>
    mul_one (k + 1) ▸ (wt.2 1 _).2 ⟨X i, isHomogeneous_X ℂ i, fun y _ => (eval_X i).symm⟩
  refine ⟨w_is_grade_zero, fun f => rational_span_real_membership sp, w * (1 + k * (c.N + 1)), matrix_integral_at_zero_level eigenvalue_bracket_orthogonality c b E (fun y hy n => ?_) property_embedding_monotone_in_R hA wt al
    (G := fun (J : Fin (c.N + 1) → _) y => transfer_structure_congruence.taylor_determinant c (fun i x => C.θ M x (J i)) y ^ (k * w))
    (fun J => power_of_bounded_function_q_submodule_and_formal_series (wo D c M _ (fun i x => C.θ M x (J i)) fun i => theta_specialization _) _) (fun y hy => ?_) (fun x h I J => ?_) (by ring)⟩
  · obtain ⟨J, left_kernel_of_one_minus_eps⟩ := E.derivative_injectivity β hβ y hy
    exact left_kernel_of_one_minus_eps (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  · have : ∃ J : Fin (c.N + 1) → _, transfer_structure_congruence.taylor_determinant c (fun i x => C.θ M x (J i)) y ≠ 0 := by
      first | exact (wz D M _ _ _ p d bs c y hy).2 | exact (wz D M _ _ _ bs c y hy).2 | exact (wz D M _ _ _ p bs c y hy).2
    exact this.imp fun J n => pow_ne_zero _ n
  obtain ⟨i, n, t⟩ := al x h
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := ha I
  obtain ⟨Q', r1, r2, minimum_exponential_sum_implies_zero_derivative⟩ := ha J
  have ev : ∀ Q : MvPolynomial _ ℂ, (∀ ν, vanishing_ideal_cone_geometry (Q.coeff ν)) → eval (proportional_entries_from (C.θ M) i x) Q ∈ algebraic_closure_Q_in_C := fun Q h => by
    rw [eval_eq]
    exact sum_mem fun ν _ => mul_mem (iff_is_algebraic.2 (h ν)) (prod_mem fun j _ => pow_mem (iff_is_algebraic.2 (t j)) _)
  rw [← div_pow]
  refine (IsAlgebraic.of_pow wt.1 ?_).pow _
  rw [div_pow, ev_negation_identity x h.1, minimum_exponential_sum_implies_zero_derivative x h.1, mul_div_mul_left _ _ a0, has_transition n q_bracket_bound, has_transition n r1, mul_div_mul_left _ _ (pow_ne_zero _ n)]
  exact iff_is_algebraic.1 (div_mem (ev Q pm_identity) (ev Q' r2))

end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
