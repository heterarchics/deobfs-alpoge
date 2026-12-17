import Proofs.lie_algebra_complexification_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.galois_finite_fiber_bound
open Matrix Complex matrix_quadratic_form_bounds theta_series_lie_algebra.pade_approximation_main Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (is_product_function g r ℚ)} {L : Sub r} {T T' : triplet_structure (g + r)}
variable (l1 : inverse_sq_list) (m1 : seminorm_axioms) (galois_division_valuation : complex_conjugation_axioms) (hT : T ∈ extended_siegel_domain g r)
include l1 m1 galois_division_valuation hT

theorem rank_formula_two_times_dim (choice_b_le_T : transfer_data_structure_lie_adjugation_intertwining) (hd : hypothesis_structure_nonzero_weights 𝔩 𝔥 B L) (hn : compatible_tau_lie 𝔩 T) :
    2 * product_height 𝔩 T = 2 * matrix_quadratic_form_bounds.product_height 𝔥 (delta_i T) + finrank ℚ B + 2 * finrank ℚ L := by
  have h := implies_lie_algebra_complexification l1 m1 galois_division_valuation hT hd hn
  have ge := eigenvector_in_graded_component (galois_division_valuation g r T hT).1
  obtain ⟨delta_eq_difference, h_decay_2, -⟩ := (l1 g).1 (delta_i T) hT.2
  have analytic : ∀ a, a ∈ mono_order (delta_i T) ↔ cast_to_complex (delta_i T) * a + a * cast_to_complex (delta_i T) = 0 := fun a => .rfl
  have theta_composition_analytic : ∀ a, cast_to_complex (delta_i T) * a - a * cast_to_complex (delta_i T) ∈ mono_order (delta_i T) := fun a => (analytic _).2 (by
    rw [mul_sub, sub_mul, ← mul_assoc, delta_eq_difference, mul_assoc a, delta_eq_difference]; noncomm_ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(real_span_lie 𝔥 ⊓ mono_order (delta_i T)) × extend_scalars_submodule_theta_series_lie_algebra ℝ B × extend_scalars_submodule_theta_series_lie_algebra ℂ L) →ₗ[ℝ] triplet_structure (g + r),
      ∀ x, Φ x = ev_as_linear_map T (submodule_of_sub 0 (real_cast_bound_at_level x.1.1) (real_cast_bound_at_level x.2.1.1) x.2.2.1) :=
    ⟨⟨⟨fun x => ev_as_linear_map T (submodule_of_sub 0 (real_cast_bound_at_level x.1.1) (real_cast_bound_at_level x.2.1.1) x.2.2.1), fun x y => by
      rw [← map_add, tuple_add _ _ _ _ _ _ _ _ m1, add_zero]; congr 2 <;> ext <;> simp [real_cast_bound_at_level]⟩, fun t x => by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul, tuple_smul _ _ _ _ _ m1, mul_zero]
      refine congrArg (ev_as_linear_map T) ?_
      congr 1 <;> ext <;> simp [real_cast_bound_at_level]⟩, fun _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩⟩ e => by
    have e1 := (ge _).2 ((hΦ _).symm.trans e)
    have property_B_monotone_in_R := h_element_is_nilpotent h.1.2.1 a1
    obtain rfl : a = 0 := by
      obtain ⟨X, Y, e2⟩ := bracket_existence_complex l1 m1 galois_division_valuation hT 0 property_B_monotone_in_R (real_cast_bound_at_level b) S
      obtain ⟨X', Y', g_inverse_lipschitz⟩ := bracket_existence_complex l1 m1 galois_division_valuation hT 0 (commutator_of_antisymmetric h_decay_2 property_B_monotone_in_R) X Y
      rw [e2, g_inverse_lipschitz, tuple_smul _ _ _ _ _ m1, tuple_eq_iff _ _ _ _ _ _ _ _ m1] at e1
      have eventually_property_c_at_top : cast_to_complex (delta_i T) * a - a * cast_to_complex (delta_i T) = 0 := by
        ext i j
        simpa [real_cast_bound_at_level, -ofReal_sub, -Matrix.sub_apply] using congrArg (fun M => (M i j).im) e1.2.1
      have bounded_height_and_index_main_implication : (2 : ℝ) • (cast_to_complex (delta_i T) * (cast_to_complex (delta_i T) * a)) = 0 := by
        rw [two_smul, ← mul_add, ← mul_zero (cast_to_complex (delta_i T)), ← (analytic a).1 a2, ← sub_eq_zero.1 eventually_property_c_at_top]
      simpa [← mul_assoc, delta_eq_difference] using bounded_height_and_index_main_implication
    have k : ∀ (b : is_product_function g r ℂ) (S : neighborhood_structure r ℂ), ⁅to_onnf_abbrev T, submodule_of_sub 0 0 b S⁆ = submodule_of_sub 0 0 (real_cast_bound_at_level (cast_to_complex (delta_i T)) * b - I • b)
        (make_tuple (I • real_cast_bound_at_level (abs_ev T) - real_cast_bound_at_level (cast_to_complex (delta_i T) * abs_ev T)) b - (2 * I) • S) := fun b S => by
      rw [(galois_division_valuation g r T hT).2.2.1, bracket_formula _ _ _ _ _ _ m1 (a := real_cast_bound_at_level _) (antisymmetric_map ofRealHom h_decay_2) zero_is_central]; simp
    simp only [map_zero_matrix_real, k, tuple_smul _ _ _ _ _ m1, tuple_eq_iff _ _ _ _ _ _ _ _ m1] at e1
    obtain rfl : b = 0 := by
      have e2 := e1.2.2.1
      rw [Matrix.mul_sub, Matrix.mul_smul, ← complexify_preserves_matrix_mul, ← complexify_preserves_matrix_mul, ← Matrix.mul_assoc, delta_eq_difference] at e2
      ext i j
      have := congrArg (fun M => (M i j).re) e2
      simp [real_cast_bound_at_level] at this
      show b i j = 0
      linarith
    obtain rfl : S = 0 := by
      have e2 := e1.2.2.2
      simp only [map_zero_matrix_real, Matrix.mul_zero, smul_zero, sub_zero, bracket_right_zero, zero_sub] at e2
      ext i j
      have g_inverse_lipschitz : -(2 * I * -(2 * I * S i j)) = 2 * I * -(2 * I * S i j) := congrFun (congrFun e2 i) j
      show S i j = 0
      linear_combination (-1 / 8 : ℂ) * g_inverse_lipschitz + S i j * I_mul_I
    rfl
  have p1 : ∀ a ∈ real_span_lie 𝔥, a ∈ mono_order (delta_i T) → ∀ b ∈ extend_scalars_submodule_theta_series_lie_algebra ℝ B, ∀ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ L, ev_as_linear_map T (submodule_of_sub 0 (real_cast_bound_at_level a) (real_cast_bound_at_level b) S) ∈ LinearMap.range Φ :=
    fun a a1 a2 b hb S hS => ⟨(⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩), hΦ _⟩
  have p2 : ∀ a (b : is_product_function g r ℂ) (S : neighborhood_structure r ℂ), a ∈ mono_order (delta_i T) → submodule_of_sub 0 (real_cast_bound_at_level a) b S ∈ cons_bit 𝔩 → ev_as_linear_map T (submodule_of_sub 0 (real_cast_bound_at_level a) b S) ∈ LinearMap.range Φ :=
    fun a b S a2 hm => by
      obtain ⟨a1, hb, hS⟩ := hd.unit_conjugate.1 hm
      obtain ⟨bound_iterated, k_leq_R_bound⟩ := complex_decomposition_graded_complex_eigenspace hb
      convert sub_mem (p1 a a1 a2 _ bound_iterated S hS) (p1 0 (zero_mem _) (zero_mem _) _ (h.snd_2 k_leq_R_bound) _
        (piecewise_on_A_equals_gamma.2 ⟨h.T_maps_B_to_L k_leq_R_bound, h.commutator_maps_B_to_L l1 hT k_leq_R_bound⟩)) using 1
      have e := (ge (submodule_of_sub 0 (real_cast_bound_at_level 0) (real_cast_bound_at_level (b.map im)) 0)).1
      rw [ad_commutator_expansion l1 m1 galois_division_valuation hT zero_is_central, ← map_smul, tuple_smul _ _ _ _ _ m1, ← sub_eq_zero, ← map_sub] at e
      rw [← sub_eq_zero, ← e, ← map_sub, ← map_sub]
      simp only [tuple_sub _ _ _ _ _ _ _ _ m1, map_zero_matrix_real, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, sub_self,
        mul_zero, sub_sub_cancel]
      clear * -
      congr 2
      ext i j
      simp [real_cast_bound_at_level, Complex.ext_iff]
      ring
  have t_is_divisible_by_p : LinearMap.range Φ = (idempotent_trace_decomposition 𝔩 T).restrictScalars ℝ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact hΦ x ▸ linear_map_preserves_span_from_rationals (U := 𝔩.toSubmodule) (V := idempotent_trace_decomposition 𝔩 T) (ev_as_linear_map T) (fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩)
        (hd.unit_conjugate.2 ⟨x.1.2.1, real_matrix_lifts_to_complex x.2.1.2, x.2.2.2⟩)
    refine one_smul ℂ x ▸ (?_ : ∀ t : ℂ, t • x ∈ LinearMap.range Φ) 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => exact fun t => smul_add t x y ▸ add_mem (a t) (b t)
    | smul s x _ a => exact fun t => smul_smul t s x ▸ a (t * s)
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have c1 : ⁅to_onnf_abbrev T, toC A⁆ ∈ cons_bit 𝔩 := hn.2.2 A hA
      have c2 : ⁅to_onnf_abbrev T, ⁅to_onnf_abbrev T, toC A⁆⁆ ∈ cons_bit 𝔩 := linear_map_preserves_span_from_rationals (U := 𝔩.toSubmodule) (LieAlgebra.ad ℂ _ (to_onnf_abbrev T)) hn.2.2 c1
      have e1 := (ge (toC A)).1
      have e2 := (ge ⁅to_onnf_abbrev T, toC A⁆).1
      rw [e1] at e2
      obtain ⟨c, a, v, S, property_B_monotone_in_R, -, eA⟩ := (iff_decomposition m1).1 (hn.2.1 A hA)
      obtain ⟨X, Y, g_inverse_lipschitz⟩ := bracket_existence_complex l1 m1 galois_division_valuation hT c (a := toR a) (antisymmetric_map (Rat.castHom ℝ) property_B_monotone_in_R) (real_cast_bound_at_level (map_to_real_x v)) (real_cast_bound_at_level (map_to_real_x S))
      obtain ⟨X', Y', eventually_property_c_at_top⟩ := bracket_existence_complex l1 m1 galois_division_valuation hT 0 (commutator_of_antisymmetric h_decay_2 (b := toR a) (antisymmetric_map (Rat.castHom ℝ) property_B_monotone_in_R)) X Y
      rw [← toC_rational, ← eA] at g_inverse_lipschitz
      rw [g_inverse_lipschitz] at c1 c2 e1 e2
      rw [eventually_property_c_at_top] at c2 e2
      intro t
      convert add_mem (Submodule.smul_mem _ (-t.im / 2) (p2 _ _ _ (theta_composition_analytic _) c1))
        (Submodule.smul_mem _ (-t.re / 4) (p2 _ _ _ (theta_composition_analytic _) c2)) using 1
      rw [e1, e2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (t.re : ℂ) * I_mul_I - re_add_im t
  have f := LinearMap.finrank_range_of_inj inj
  have f2 : ∀ {k : Type} [Fintype k] (W : Submodule ℂ (Matrix k k ℂ)), finrank ℝ W = 2 * finrank ℂ W :=
    fun W => by rw [← finrank_mul_finrank ℝ ℂ W, finrank_real_complex]
  rw [t_is_divisible_by_p, finrank_prod, finrank_prod, f2 (extend_scalars_submodule_theta_series_lie_algebra ℂ L), matrix_subspace_finrank_eq, matrix_subspace_finrank_eq, ((choice_b_le_T g (delta_i T) hT.2).2.2.2 𝔥 h.1).2.2.2] at f
  exact ((f2 (idempotent_trace_decomposition 𝔩 T)).symm.trans f).trans (add_assoc _ _ _).symm

omit hT in
theorem main_result_stabilizer_classification (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (choice_b_le_T : transfer_data_structure_lie_adjugation_intertwining) (double_poly_map : symplectic_embedding_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (galois_analytic_div : symplectic_action_axioms_theta_series_lie_algebra) : stabilizer_classification_axioms := by
  intro g r T hT
  obtain ⟨ad, least, -⟩ := (transfer_integral_closure g r).2.2 T hT
  have inequality_n_times_h_over_Q : ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, is_block_upper_triangular A) → central_element g r ∈ 𝔩.normalizer → hypothesis_structure_nonzero_weights 𝔩 (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩) ∧
      principal_element_conditions (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩) ∧ mk false (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩) ≤ 𝔩 ∧
      (central_element g r ∈ 𝔩 → 𝔩 = mk true (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩)) := fun 𝔩 hp hw => by
    have hd : hypothesis_structure_nonzero_weights 𝔩 (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩) := fun a v S => ⟨fun h => (adjusted_value m1 hp hw h).imp_left (diagonal_component_membership m1 hp).2,
      fun h => element_in_set_under_condition m1 ((diagonal_component_membership m1 hp).1 h.1) h.2.1 h.2.2⟩
    have sp : anti_commuting_with_J (zeta_eval_pair 𝔩) := fun a ha => (exists_decomposition_symm m1 (hp _ ((diagonal_component_membership m1 hp).1 ha))).1
    have k := fun a (ha : a ∈ zeta_eval_pair 𝔩) v (boolean_component_weight : v ∈ poly_q_is 𝔩) v' (hv' : v' ∈ poly_q_is 𝔩) => (hd _ _ _).1
      (bracket_formula _ _ _ _ _ _ m1 (sp a ha) zero_is_central ▸ 𝔩.lie_mem ((hd a v 0).2 ⟨ha, boolean_component_weight, zero_mem _⟩) ((vector_component_membership m1).1 hv'))
    have ht : principal_element_conditions (zeta_eval_pair 𝔩) (poly_q_is 𝔩) (p_ne_two_jet_integral_uniqueness 𝔩) := ⟨sp, fun S hS => (exists_decomposition_symm m1 (hp _ ((symmetric_component_membership m1).1 hS))).2,
      fun a ha v boolean_component_weight => by simpa using (k a ha 0 (zero_mem _) v boolean_component_weight).2.1,
      fun v boolean_component_weight v' hv' => by simpa using (k 0 (zero_mem _) v boolean_component_weight v' hv').2.2⟩
    refine ⟨hd, ht, fun A hA => ?_, fun w => LieSubalgebra.ext _ _ fun A => ?_⟩
    · obtain ⟨c, hc, a, ha, v, boolean_component_weight, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ ht).1 A).1 hA
      exact hc rfl ▸ (hd a v S).2 ⟨ha, boolean_component_weight, hS⟩
    have sh : ∀ c a v S, submodule_of_sub c a v S ∈ 𝔩 ↔ submodule_of_sub 0 a v S ∈ 𝔩 := fun c a v S => by
      have := 𝔩.toSubmodule.sub_mem_iff_left (x := submodule_of_sub c a v S) (𝔩.smul_mem c w)
      rw [central_element, tuple_smul _ _ _ _ _ m1, tuple_sub _ _ _ _ _ _ _ _ m1] at this
      simpa using this.symm
    rw [((m1 g r).2.2.2 _ _ _ _ ht).1]
    refine ⟨fun hA => ?_, fun ⟨c, _, a, ha, v, boolean_component_weight, S, hS, e⟩ => e ▸ (sh c a v S).2 ((hd a v S).2 ⟨ha, boolean_component_weight, hS⟩)⟩
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (iff_decomposition m1).1 (hp A hA)
    obtain ⟨ha, boolean_component_weight, hS⟩ := (hd a v S).1 ((sh c a v S).1 hA)
    exact ⟨c, nofun, a, ha, v, boolean_component_weight, S, hS, rfl⟩
  refine ⟨?_, fun 𝔥 B L ht => ⟨true_case_iff_decomposition m1 galois_division_valuation hT ht, implies_lie_algebra_complexification l1 m1 galois_division_valuation hT (mk_satisfies_conditions m1 _ ht).1, false_case_implies_target l1 m1 galois_division_valuation hT ht⟩,
    fun 𝔩 hp hw => ?_, fun w => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
    have combined_map_normalized_theta_component : ψ 1 = 1 := by simpa using LinearMap.congr_fun hψ 1
    obtain ⟨v, S, h⟩ : ∃ v S, submodule_of_sub 1 0 v S ∈ minimal_sub_object T := by
      have h := (matrix_in_subspace_iff_q_linear_map (U := (minimal_sub_object T).toSubmodule)).1 ad.2.2 (ψ ∘ₗ imLm.restrictScalars ℚ)
      rw [(galois_division_valuation g r T hT).2.2.1] at h
      have h' := (congrArg (· ∈ minimal_sub_object T) (map_ring_hom_special_eigenspace_transform_2 (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom _ _ _ _)).mp h
      rw [show (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom I = 1 from combined_map_normalized_theta_component,
        show (real_cast_bound_at_level (cast_to_complex (delta_i T))).map (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom = 0 from
          Matrix.ext fun _ _ => map_zero ψ] at h'
      exact ⟨_, _, h'⟩
    have hs := (exists_decomposition_symm m1 (ad.2.1 _ h)).2.smul (-(2 : ℚ)⁻¹)
    have u : ∀ T : triplet_structure (g + r), combined_lie_algebra ⊥ T = minimal_sub_object T := fun T => sup_eq_left.2 fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
      rw [(Submodule.mem_bot ℚ).1 hS, mk_zero_x m1]
      exact zero_mem _
    have matrix_conjugate := (galois_analytic_div g r _ (block_matrix_property double_poly_map (one_mem _) (-v) hs)).2.2.1 ⊥ T hT
    rw [u, u] at matrix_conjugate
    refine ⟨-v, _, hs, ?_⟩
    convert (matrix_conjugate _).1 h using 1
    rw [conjugation_formula_zero_a double_poly_map (one_mem _) (-v) hs, central_element]
    clear * -
    simp [bilinear_map_equality, bracket_self_zero_bounded_integer_lifts_and_rational_submodules, smul_smul]
  · obtain ⟨hd, ht, h1, h2⟩ := inequality_n_times_h_over_Q 𝔩 hp hw
    refine ⟨ht, h1, h2, fun hn => ?_⟩
    have h := implies_lie_algebra_complexification l1 m1 galois_division_valuation hT hd hn
    exact ⟨false_case_implies_target l1 m1 galois_division_valuation hT ht h, Set.ext fun T' => and_congr_right (difference_iff_component_membership l1 m1 galois_division_valuation hT hd ht h),
      rank_formula_two_times_dim l1 m1 galois_division_valuation hT choice_b_le_T hd hn⟩
  · obtain ⟨hd, ht, -, h2⟩ := inequality_n_times_h_over_Q (minimal_sub_object T) ad.2.1 ((minimal_sub_object T).le_normalizer w)
    obtain ⟨a, b⟩ := (true_case_iff_decomposition m1 galois_division_valuation hT ht).1 (h2 w ▸ ad)
    obtain ⟨c, d⟩ := (choice_cp_log_q_bound g).2.2.2.2 (delta_i T) hT.2
    have le := d _ a.2.2
    have ht' : principal_element_conditions (matrix_quadratic_form_bounds.minimal_sub_object (delta_i T)) (poly_q_is (minimal_sub_object T)) (p_ne_two_jet_integral_uniqueness (minimal_sub_object T)) := ⟨c.2.1, ht.2.1, fun x hx => ht.2.2.1 x (le hx), ht.2.2.2⟩
    exact le_antisymm (fun x hx => (((mk_satisfies_conditions m1 _ ht').1 x 0 0).1 (least _ ((true_case_iff_decomposition m1 galois_division_valuation hT ht').2 ⟨c, b⟩).2.2
      ((hd x 0 0).2 ⟨hx, zero_mem _, zero_mem _⟩))).1) le

end theta_series_lie_algebra.galois_finite_fiber_bound
