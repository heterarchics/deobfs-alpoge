import Proofs.matrix_rat_complex_coercion
import Proofs.theta_series_fiber
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
open Matrix Complex matrix_quadratic_form_bounds Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (upper_triangle_function sym transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution)
open matrix_quadratic_form_bounds.number_theoretic_transfer (shift_le_out bounded_by_iterated relation_path_of_length weight_split_data compatible_family_truncated_gauge_approximation sub_module_closure_inductive Eqv conjugated_representation)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open matrix_quadratic_form_bounds.number_theoretic_transfer.G

theorem main_result_step_two (delta_eq_difference : good_uniformization_hypotheses.s_unit_equation_bound) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (le_H_plus_one_times_pi : gram_matrix_determinant) (lie_algebra_decomp : axiom_dimension_formula) (existence_bound_lie_auxiliary : gaussian_sum_period_domain.polynomial_bound_lie_element) (sum_bounded_by_next_growth : number_theoretic_transfer.bounded_communicator_existence) (paired_weight_bracket_h_e_op_o : number_theoretic_transfer.smooth_function_bound_prop) (main_hypothesis_set_four_conjunction : number_theoretic_transfer.vanishing_propagation_prop) : zero_sum_existence := by
  intro g r
  obtain ⟨κ, hκ⟩ := existence_bound_lie_auxiliary g 1 one_pos
  obtain ⟨C, hC, hT⟩ := sum_bounded_by_next_growth g
  obtain ⟨cF, hF⟩ := paired_weight_bracket_h_e_op_o g
  obtain ⟨c₂, h₂⟩ := main_hypothesis_set_four_conjunction g
  obtain ⟨e, he⟩ := exists_nat_ceil_dominates_power C (2 * κ + 4)
  refine ⟨(e + 1) * (2 * cF + 1 + c₂), ?_⟩
  intro Γ _ ρ π 𝒯 A B ε N 𝔥 𝔮 T₀ F hA hB hN hS exists_integer_valued_element_sharing_kernel hq h0 hm hb hact adic_complete_add_hom_zero hε P_holds_for_algebra_map
  have top_divides_y0 : ∀ τ, matrix_quadratic_form_bounds.good_sequence_properties 𝔥 τ → matrix_quadratic_form_bounds.compatible_tau_lie 𝔥 τ := fun τ h => ((lie_algebra_decomp g τ).2.1 𝔥 h).1
  have a0 := hq _ h0
  obtain ⟨N', hD, hN'⟩ := (hκ 𝔥 _ (top_divides_y0 _ a0)).2 N (by positivity) fun x hx => Submodule.span_mono (by
    rintro y ⟨h1, z, h2, h3⟩
    exact ⟨h1, z, h3.symm, fun i j => by exact_mod_cast h2 i j⟩) (exists_integer_valued_element_sharing_kernel hx)
  obtain ⟨v, boolean_component_weight⟩ := ((le_H_plus_one_times_pi g 𝔥 _ (top_divides_y0 _ a0)).2.2.2.1 N').1 hD
  have x1 : B ≤ B ^ (e + 1) := le_self_pow₀ (by linarith) (Nat.succ_ne_zero _)
  have card_le_two_pow_T : shift_le_out (B ^ (e + 1)) v := by
    refine bound_mono_real ((hT 𝔥 _ N' v (top_divides_y0 _ a0) boolean_component_weight).2.2.1 B (by linarith) hb.2.2.1)
      (le_trans ?_ ((he B hB).trans (pow_le_pow_right₀ (by linarith) (Nat.le_succ _))))
    have : (N' : ℝ) ≤ B ^ (2 * κ) := by
      rw [pow_mul]; exact hN'.trans (pow_le_pow_left₀ (by positivity) (by nlinarith) κ)
    rw [pow_add, ← mul_assoc]
    gcongr
  rw [pow_mul] at P_holds_for_algebra_map
  generalize B ^ (e + 1) = X at x1 card_le_two_pow_T P_holds_for_algebra_map
  have hX : 2 ≤ X := hB.trans x1
  obtain ⟨Φ, hΦ, field_element_property_2⟩ := hF (number_theoretic_transfer.int_to_real_matrix v)
  have hw : ∀ T ∈ extended_siegel_domain g r, good_uniformization_hypotheses.restrict_upper (delta_i T) ∈ transcendence_flatness_framework g ∧ upper_to_real_block (good_uniformization_hypotheses.restrict_upper (delta_i T)) = cast_to_complex (delta_i T) := fun T hT => by
    have e1 := (delta_eq_difference g).1 (delta_i T) hT.2
    exact ⟨by change sym _ ∈ symm_implies g; rw [e1]; exact hT.2, congrArg cast_to_complex e1⟩
  have key := h₂ Γ (fun _ => π) 𝒯 A X (X ^ cF * (X ^ cF * X * ε)) v F hA hX
    (fun γ hγ => ⟨bound_mono_real (hS γ hγ).1 x1, bound_mono_real (hS γ hγ).2 x1⟩) card_le_two_pow_T _ hm (bound_mono_real hb.2.2.1 x1)
    (hT 𝔥 _ N' v (top_divides_y0 _ a0) boolean_component_weight).1 (le_trans (le_of_eq (by ring)) P_holds_for_algebra_map) fun γ ⟨L, w_of_EE_identity, w_of_WEx_identity⟩ => by
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := adic_complete_add_hom_zero γ ⟨L, w_of_EE_identity.trans (by nlinarith), w_of_WEx_identity⟩
      rw [← hact, ← (hw _ bound_iterated.1).2]
      refine ((field_element_property_2 _ (hw _ bound_iterated.1).1).2 X _ hX (by rw [(hw _ bound_iterated.1).2]; exact bound_mono_real bound_iterated.2.2.1 x1)).2 fun p q => ?_
      refine k_leq_R_bound (fun T => Φ (good_uniformization_hypotheses.restrict_upper (delta_i T)) p q) _
        (fun T hT => (hΦ p q).comp (differentiable_pi.2 fun a => hT _ _))
        (fun T hT => ((field_element_property_2 _ (hw _ hT.1).1).2 X X hX (by rw [(hw _ hT.1).2]; exact bound_mono_real hT.2.2.1 x1)).1
          (entrywise_bound_int_cast_iff.2 card_le_two_pow_T) p q) fun T h => ?_
      rw [(field_element_property_2 _ (hw _ h.1).1).1 (by rw [(hw _ h.1).2]; exact (hT 𝔥 _ N' v (top_divides_y0 _ (hq T h)) boolean_component_weight).1)]
      rfl
  intro τ hτ
  obtain ⟨-, -, d1, d2, -⟩ := (lie_algebra_decomp g _).2.1 𝔥 a0
  exact (d2 _).1 ((d1 _).2 ⟨F.mem τ hτ false, a0.2.1,
    ((choice_cp_log_q_bound g).2.2.1 𝔥 _).1 ((hT 𝔥 _ N' v (top_divides_y0 _ a0) boolean_component_weight).2.2.2.1 _ (key τ hτ))⟩)

theorem conjugation_map_apply {G : ℕ} (γ : multiplicative_submultiplicative G) {𝔩 coset_elem : Lie G} (h : matrix_quadratic_form_bounds.compatible_data (omega_is_good γ.1) 𝔩 coset_elem) (hle : coset_elem ≤ 𝔩) : coset_elem = 𝔩 := by
  have e : ∀ A : matrix_over G ℚ, conjugate_by_gamma_group_action_analytic_solution ℚ γ A = omega_is_good γ.1 * A * (omega_is_good γ.1)⁻¹ := fun A => by rw [← norm_inv_unit]; rfl
  let φ : 𝔩.toSubmodule →ₗ[ℚ] 𝔩.toSubmodule :=
    { toFun := fun A => ⟨omega_is_good γ.1 * A.1 * (omega_is_good γ.1)⁻¹, hle ((h A.1).1 A.2)⟩
      map_add' := fun A B => Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun c A => Subtype.ext (by simp) }
  have hi : Function.Injective φ := fun A B hAB => Subtype.ext (by
    rw [← group_action_inv_right γ A.1, ← group_action_inv_right γ B.1, e A.1, e B.1]
    exact congrArg (fun x : 𝔩.toSubmodule => conjugate_by_gamma_group_action_analytic_solution ℚ γ⁻¹ x.1) hAB)
  refine le_antisymm hle fun A hA => ?_
  obtain ⟨B, hB⟩ := LinearMap.injective_iff_surjective.1 hi ⟨A, hA⟩
  have : omega_is_good γ.1 * B.1 * (omega_is_good γ.1)⁻¹ = A := congrArg Subtype.val hB
  exact this ▸ (h B.1).1 B.2

theorem opaque_transitive_lie_membership_conclusion (choice_q_H_pi_bound : symplectic_action_axiom) (double_poly_map : symplectic_embedding_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) (torus_properties_from_vanishing : torus_properties) : h_apply_property_8 := by
  intro g r c₀ Γ _ ρ π 𝒯 A a lam Y D T hT h P hP
  obtain ⟨n1, shift_two, degree_triple, square_cubic_bound⟩ := torus_properties_from_vanishing g r T (D.mem hT)
  have hb : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  have h1 : ∀ γ ∈ A, ∀ x ∈ lie_subalgebra_construction ⊥ T, conjugate_by_gamma_group_action_analytic_solution ℚ (ρ γ) x ∈ lie_subalgebra_construction ⊥ T := fun γ hγ x hx => by
    have a1 := (((transfer_integral_closure g r).2.2 T (D.mem hT)).2.2.2.2.2 ⊥ hb).1
    have a2 := a1.kernel_membership_iff_stability.1 (shift_two (n1.kernel_membership_iff_stability.2 (h γ hγ)))
    have a3 := (galois_analytic_div g r _ ((double_poly_map g r).2.2.1 _ (D.h_fixes_low_vectors γ).1).1).2.2.1 ⊥ T (D.mem hT)
    rw [← (choice_q_H_pi_bound (g + r)).1] at a3
    have a_le_t_minus_invR_times_J_with_Q := conjugation_map_apply _ a3 (sup_le (((transfer_integral_closure g r).2.2 _ a2.1).2.1 _ a2.2.2) le_sup_right)
    have ackermann_bound_by_A := (square_cubic_bound _ (D.h_fixes_low_vectors γ).1 x).1 hx
    rw [lie_subalgebra_construction, a_le_t_minus_invR_times_J_with_Q, ← norm_inv_unit] at ackermann_bound_by_A
    exact ackermann_bound_by_A
  have h2 : ∀ γ, ∀ x ∈ lie_subalgebra_construction ⊥ T, conjugate_by_gamma_group_action_analytic_solution ℚ (ρ γ) x ∈ lie_subalgebra_construction ⊥ T := fun γ => by
    have : γ ∈ Submonoid.closure A := D.gen ▸ Submonoid.mem_top γ
    induction this using Submonoid.closure_induction with
    | mem γ hγ => exact h1 γ hγ
    | one => intro x hx; rwa [map_one, mul_right_one]
    | mul γ δ _ _ a b => intro x hx; rw [map_mul, mul_right_mul]; exact a _ (b x hx)
  obtain ⟨p1, -, -, p2, -⟩ := (transfer_integral_closure g r).2.2 P (D.mem hP)
  refine p1.up (fun x hx => degree_triple x (p1.2.1 x hx) ((p2 _ n1.2.1).1 ⟨D.mem hP, n1.2.1, fun y hy => ?_⟩ hx)) n1.2.1
  have a1 : _ ∈ cons_bit (lie_subalgebra_construction ⊥ T) := D.mon (lie_subalgebra_construction ⊥ T).toSubmodule (fun x hx => ⟨n1.2.1 x hx, fun γ => h2 γ x hx⟩) P hP T hT y hy
  have a2 := ((((transfer_integral_closure g r).2.2 T (D.mem hT)).2.2.1 _ n1).1).2.2 y hy
  convert add_mem a1 a2 using 1
  noncomm_ring

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.growth_bound_def
