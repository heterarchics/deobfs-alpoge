import Proofs.symplectic_growth_bounds
import Proofs.growth_bound_predicates_2
import Proofs.lattice_point_approximation
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.Sc]
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
open Matrix Complex Filter Topology Metric automorphic_forms_lie_algebra.B almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.transfer_structure_congruence.Ab almost_complex_lattice_automorphic.transcendence_flatness_framework.P
open almost_complex_lattice_automorphic.W (prime_span_is_prime derivation_as_end Int is_good_basis irreducibility_and_nonzero theta_functoriality commutant_of_lie_element cartan_matrix_condition embedding_data_automorphic_transfer_framework p_adic_norm_formula section_data compatible_subring_structure symplectic_structure isomorphism_intertwining number_field_height_bounds_2 integrality_conditions_main over_morphism_component_properties denominators_bounded_by)
open almost_complex_lattice_automorphic.group_action_analytic_solution (chart_data_structure)
open almost_complex_lattice_automorphic.transfer_structure_congruence.polynomial_vanishing_transfer (cons_vector_def eval_pair_in)
open almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt (analytic_at_subalgebra_matrix_regularity_and_sqrt)
open MvPolynomial (eval aeval IsHomogeneous)
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
variable {D : data_bundle_almost_complex_lattice_automorphic} {M k w j : ℕ} {f : vec_2 D.n ℝ → ℂ} {Γ : Subgroup (gl_int D.n)} {κ : Type}
theorem main_structural_result_from_lie_algebra_properties (ch : N.arc_relation_property) (hc : Lie.main_structural_properties) (ce : Lie.coefficient_integral_formula) (lv : F.theta_abelian_variety_heights) (le_H_plus_one_times_pi : F.gram_matrix_determinant) (cn : image_density_property) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) (mul_e2_eq_self : divisibility_base_property) (bp : conjecture_exponent_40_approximation)
    (fs : descent_approximation_framework.matrix_interpolation_property_descent_approximation_framework) (j_sigma_mul_epsilon_sigma : conjecture_exponent_16_extension) (eigenvalue_bracket_orthogonality : divisibility_of_factors_in_function_ring_matrix_determinant_diophantine_approximation) (inverse_determinant_scalar : linear_independence_bound_exponent_48) (pr : compact_escape_bound) : conjecture_exponent_56_span_bound := by
  intro w₀ p₀ D₀ y₀ t₀ wronskian_growth_bound n
  obtain ⟨c₁, H₁⟩ := bp n
  obtain ⟨c₂, H₂⟩ := j_sigma_mul_epsilon_sigma n
  obtain ⟨c₃, H₃⟩ := inverse_determinant_scalar D₀ wronskian_growth_bound.exists_decomposition.1 n
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_one_of_ne_zero (mul_pos p₀ c₂.succ_pos).ne'
  have h_eq_10 := fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.shift_le_x.relation_monotone_zero_level (j.le_succ.trans hj.ge)
  obtain ⟨e, he⟩ : fast_growing_bounds_algebraic.flat_instance_indexed_norm_entropy_fiber.rho_structure fun W => W ^ c₁ * (j + 1) + W ^ c₃ * (W ^ n ^ 2 * (W ^ c₁ * (j + 1) + 1) ^ n) := .of_exists_and_bound <| show rho_structure _ from by pb
  refine ⟨e, (), trivial, fun D ι X t s_iota_equals_s_e_iota hn quarter_min _ M p d => ?_⟩
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨w, r₁, w_is_grade_zero, w_of_EE_identity, z₁, f₁, b₁⟩ := H₁ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 M p d
  obtain ⟨s, s1, -, -, s2⟩ := main_interpolation_existence lv fs p d w_is_grade_zero f₁ b₁
  replace H₂ := H₂ D X hn s_iota_equals_s_e_iota quarter_min.2.2.2.2.1 M w s p d w_is_grade_zero s1 (fun k f => s2 M k f p) (w * (j + 1)) (by
    rw [← hj, mul_comm]; exact Nat.mul_le_mul_left _ (c₂.le_succ.trans (Nat.le_mul_of_pos_left _ p₀)))
  replace H₃ := fun M' k n f p (a : ∀ i, D.symplectic_change_of_basis M' k (f i)) => H₃ D ι X _ _ k n f s_iota_equals_s_e_iota hn quarter_min (compatible_structure_canonical_family lv p) fun i => meet_infimum_predicate_transfer (a i)
  replace he := he (X + M + 2) (by omega)
  have n0_times_c0_cubed_bound : (X + 2) ^ c₃ ≤ (X + M + 2) ^ c₃ := Nat.pow_le_pow_left (by omega) _
  refine ⟨w * (j + 1), hj ▸ ⟨w * c₂.succ, by ring⟩, fun r z li ⟨f₂, sp⟩ => ?_⟩
  have w_of_WEx_identity : 0 < w * (j + 1) := by positivity
  have pr := fun β J b => pr D M _ r z β J p d f₂ b
  have fin2_to_int_embedding : ∀ k f, D.symplectic_change_of_basis M (w * (j + 1) * k) f → ∃ C' : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C' * ‖z y‖ ^ k := fun k f a => by
    obtain ⟨C, hC⟩ := b₁ _ f (mul_assoc w _ k ▸ a)
    choose b hb using fun i => sp _ (mul_comm (j + 1) w ▸ power_preserves_property_diagonalization_polynomial_relations (f₁ i) (j + 1))
    refine ⟨|C| * (r * ‖b‖) ^ k, fun y m => (hC y m).trans ?_⟩
    rw [mul_assoc, ← mul_pow, pow_mul]
    refine mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) ?_ k) (by positivity) (abs_nonneg C)
    have e := Real.rpow_inv_natCast_pow (x := r * ‖b‖ * ‖z y‖) (by positivity) j.succ_ne_zero
    refine le_of_le_of_eq (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      le_of_pow_le_pow_left₀ j.succ_ne_zero (by positivity) ?_) _) e
    rw [e, ← norm_pow, show z₁ y i ^ j.succ = _ from hb i y m]
    exact (norm_sum_le_of_le _ fun l _ => norm_mul_le_of_le ((norm_le_pi_norm _ l).trans (norm_le_pi_norm b i))
      (norm_le_pi_norm _ l)).trans_eq (by simp [mul_assoc])
  have one : D.smooth_decay_condition fun _ => 1 := ((symplectic_family_condition D).one_mem).1
  refine ⟨⟨s_iota_equals_s_e_iota, p, d, w_of_WEx_identity, le_trans (add_le_add (Nat.mul_le_mul_right _ w_of_EE_identity) ((H₃ M _ r _ p f₂ li).trans ?_)) he⟩, f₂,
    fun y m y' m' ⟨u, u0, hu⟩ => ?_, fun β b y m => one_point_case_split_teichmuller_lift_aggregation (fun i => Fin.cons (z y i) fun p => prime_span_is_prime D (β p) (z · i) y) fun u q => ?_,
    fun M' k f p a => is_integral_adjoin (s2 M' _ f p (mul_assoc w _ k ▸ a)) fun Q q => sp _ (homogeneous_mv_poly_bound s1 q), fun M' k n f p a l =>
      (H₃ M' k n f p a l).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (n0_times_c0_cubed_bound.trans (le_trans (le_add_left
        (Nat.le_mul_of_pos_right _ (by positivity))) he)))), fun β J ε q b => decay_estimate_outside_compact cn (pr β J b).2.1 (mul_comm _ _) (Nat.succ_ne_zero _)
          (fun C => (pr β J b).2.2 C w_of_WEx_identity fin2_to_int_embedding) q, fun y m => ?_, fun k f g φ a b o q => or_iff_not_imp_left.2 fun n => ?_⟩
  · rw [mul_assoc]
    exact Nat.mul_le_mul n0_times_c0_cubed_bound (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega)
      (Nat.pow_le_pow_left hn 2))) ((Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.mul_le_mul_right _ w_of_EE_identity)) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)))))
  · have t : ∀ f, D.symplectic_change_of_basis M (w * (j + 1)) f → f y' = u * f y := fun f a => by
      obtain ⟨b, hb⟩ := sp f a
      rw [hb y m, hb y' m', hu, dotProduct_smul, smul_eq_mul]
    have n := section_value_nonzero mul_e2_eq_self p d (fun k f => s2 M k f p) m
    obtain ⟨i, hi⟩ := Function.ne_iff.1 n
    have e : s y = (s y' i ^ j / (u * s y i ^ j)) • s y' := funext fun l => by
      have := t _ (by rw [mul_add_one, mul_comm]; exact bounded_fn_mul (power_preserves_property_diagonalization_polynomial_relations (s1 i) j) (s1 l))
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (mul_ne_zero u0 (pow_ne_zero _ hi))]
      linear_combination -this
    obtain ⟨f, a, -, b, -, q⟩ := H₂ y m _ one
    exact (q y' m' ⟨_, fun z => n (by rw [e, z, zero_smul]), e⟩).resolve_left ((t f a).trans_ne (by rwa [b, mul_one]))
  · choose v boolean_component_weight using fun p => group_action_analytic_solution.bordered_matrix_and_killing_form.matrix_image c hc ce (β p)
    replace boolean_component_weight := fun p => (boolean_component_weight p).trans (b.2 p)
    obtain ⟨m1, -⟩ := c.bij.2 y m
    have o := c.op.1.eventually_mem m1
    have k : ∀ g, D.smooth_decay_condition g → g y * u 0 + ∑ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) * u p.succ = 0 := fun g tau_f_in_valuation_ring => by
      obtain ⟨f, a, -, e1, e2, -⟩ := H₂ y m g tau_f_in_valuation_ring
      obtain ⟨l, hl⟩ := sp f a
      have g_inverse_lipschitz : ∀ p, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) (v p) = ∑ i, l i * prime_span_is_prime D (β p) (z · i) y := fun p => by
        rw [← pderiv_equals c tau_f_in_valuation_ring m, boolean_component_weight, ← e2 _ (b.2 p), ← boolean_component_weight, pderiv_equals c a.1.1 m, ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
          (((analytic_on_chart_iff c).1 (f₂ i).1.1).differentiableAt (c.op.1.mem_nhds m1)).hasFDerivAt.const_mul (l i)).congr_of_eventuallyEq
            (f₁ := fun v => f (c.pt v)) (o.mono fun x h => hl _ (c.bij.1 x h).1)).fderiv, ContinuousLinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => congrArg (l i * ·) (pderiv_equals c (f₂ i).1.1 m _).symm
      simp only [dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at q
      simp only [← e1, hl y m, g_inverse_lipschitz, dotProduct, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, ← mul_add, q, mul_zero]
    have u0 : u 0 = 0 := by simpa using k _ one
    refine funext (Fin.cases u0 (Fintype.linearIndependent_iff.1 b.1 _ ?_))
    have : ∑ p : Fin (derivation_as_end D), u p.succ • v p = 0 := funext fun i => by
      have e : ∀ x ∈ c.Ω, c.cd (c.pt x) i = x i := fun x h => congrFun (c.bij.1 x h).2 i
      have := k (c.cd · i) ((analytic_on_chart_iff c).2 ((differentiable_apply i).differentiableOn.congr e))
      rw [((hasFDerivAt_apply i _).congr_of_eventuallyEq (f₁ := fun v => c.cd (c.pt v) i) (o.mono e)).fderiv] at this
      simpa [u0, mul_comm] using this
    simpa only [mulVec_sum, mulVec_smul, boolean_component_weight, mulVec_zero] using congrArg (c.B *ᵥ ·) this
  · obtain ⟨f, a, b, e, -⟩ := H₂ y m _ one
    obtain ⟨l, hl⟩ := sp f a
    have n := (hl y m).symm.trans_ne (e.trans_ne one_ne_zero)
    obtain ⟨i, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    refine ⟨l, n, fun ε q => (decay_estimate_outside_compact cn b (a := 1) (e := 1) rfl one_ne_zero (fun C => (pr (c.B.col ∘ Fin.cast (dimension_equality_under_conditions ch le_H_plus_one_times_pi c)) (fun _ => i)
      ⟨(mulVec_injective_iff.1 c.op.2.2.2.1).comp _ (Fin.cast_injective _), fun p => funext fun a =>
        congrFun₂ c.op.2.2.2.2 a _⟩).2.2 C w_of_WEx_identity fin2_to_int_embedding) q).imp fun K h => ⟨h.1, h.2.1, fun x m => ?_⟩⟩
    simpa only [pow_one, hl x m.1] using h.2.2 x m
  · obtain ⟨r, θ, 𝒯, b'⟩ := mul_e2_eq_self D M p d
    obtain ⟨k', -, triple_y_one_one_y_inv⟩ := b'.full
    have := equivariant_function_characterization_filtered_ring_approximation.1 (eigenvalue_bracket_orthogonality D _ _ 0 k f g φ s_iota_equals_s_e_iota (tower_one_lower_bound wronskian_growth_bound.exists_decomposition.2.1 quarter_min) (compatible_structure_canonical_family lv p) (meet_infimum_predicate_transfer ((zero_add k).symm ▸ a)) (meet_infimum_predicate_transfer b)
      (by simpa using n) o q)
    obtain ⟨P, p1, p2⟩ := (triple_y_one_one_y_inv 0 φ).1 ⟨this.1, fun γ i => this.2 γ ⟨i, transfer_structure_congruence.set_antitone_in_M d i⟩⟩
    have e : ∀ y ∈ D.X, φ y = eval 0 P := fun y m => by
      rw [p2 y m, ← zero_smul ℂ (θ y), solution_constraints.hom_preserves_smul p1, pow_zero, one_mul]
    exact fun y m => (e y m).trans (e _ zero_mem_V).symm
end almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.J
