import Proofs.theta_series_torus_lattice
import Proofs.gaussian_sum_frame_bounds

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule
open Matrix Complex NumberField matrix_quadratic_form_bounds matrix_quadratic_form_bounds.gaussian_sum_period_domain
open bilinear_form_shift_operator (alternating_bilinear_form_siegel_parabolic_covering norm_sq_of_bounded_degree evaluate_over_D hermitian_complex_structure Std commutant_of_J)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem lie_subalgebra_closed_under_bracket (𝔩 : Lie g) {a b} (ha : a ∈ 𝔩) (hb : b ∈ 𝔩) : a * b - b * a ∈ 𝔩 := 𝔩.lie_mem ha hb
theorem mem_ad_stabilizer_iff (𝔩 : Lie g) (a) : a ∈ 𝔩.normalizer ↔ ∀ b ∈ 𝔩, a * b - b * a ∈ 𝔩 := 𝔩.mem_normalizer_iff a

theorem iff_decomposition (m1 : seminorm_axioms) (transfer_integral_closure : orbit_stabilizer_axioms) (A : matrix_over (g + r) ℚ) : A ∈ LieSubalgebra.lieSpan ℚ _ {A : matrix_over (g + r) ℚ | is_block_upper_triangular A} ↔
    ∃ c a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ A = submodule_of_sub c a v S := by
  obtain ⟨𝔭, h, -⟩ := (transfer_integral_closure g r).2.1
  rw [show {A : matrix_over (g + r) ℚ | is_block_upper_triangular A} = 𝔭 from Set.ext fun A => (h A).symm, LieSubalgebra.lieSpan_eq, h]
  exact ⟨fun ⟨a, c, h⟩ => ⟨-c, ((m1 g r).2.1 ℚ A _).1 ⟨a, by simpa using h⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩

theorem centralizer_commutation_characterization (f : Frame) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) (a : matrix_over g ℚ) : a ∈ commutant_of_J (-cast_to_complex τ) ↔ ∀ m ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, m * a = a * m := by
  obtain ⟨am, le⟩ := (f.analytic_coord_subalg g).2.2.2.2 τ hτ
  obtain ⟨𝔷, integer_matrix_one, total_scale⟩ := (f.analytic_coord_subalg g).2.2.2.1 {a}
  simp only [Set.mem_singleton_iff, forall_eq] at integer_matrix_one total_scale
  simp only [commutant_of_J, Set.mem_setOf, neg_mul, mul_neg, neg_inj, ← integer_matrix_one]
  exact ⟨fun h => le 𝔷 ((total_scale _).2 h), fun h => (total_scale _).1 (Submodule.span_mono (Set.image_mono h) am.2.2)⟩

theorem lip_value_monotonicity (f : Frame) {τ : triplet_structure g} {𝔩} (h : reduction_data_lie_adjugation_intertwining 𝔩 τ) (a : matrix_over g ℚ) :
    (∀ m ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, a * m - m * a ∈ matrix_quadratic_form_bounds.minimal_sub_object τ) ↔ ∃ b ∈ 𝔩, a - b ∈ commutant_of_J (-cast_to_complex τ) := by
  have hτ := h.1.1.1
  obtain ⟨am, le⟩ := (f.analytic_coord_subalg g).2.2.2.2 τ hτ
  have en := centralizer_commutation_characterization f hτ
  refine ⟨fun H => ?_, fun ⟨b, hb, e⟩ m hm => ?_⟩
  · have no := ((f.lie_decomp g τ).2.1 _ am).1
    obtain ⟨N, triangular_action_conditions, D⟩ := (f.gram_det g _ τ no).2.2.1
    obtain ⟨e, z, e0, hz⟩ := bilinear_form_shift_operator.rational_finite_set_common_denominator a
    obtain ⟨B, hB, o⟩ := D z
    have hc := (matrix_quadratic_form_bounds.minimal_sub_object τ).smul_mem ((N : ℚ) * e)⁻¹ hB
    replace o : ∀ Y ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ((a - ((N : ℚ) * e)⁻¹ • omega_is_good B) * Y).trace = 0 := fun Y hY => by
      have := congrArg (((N : ℚ) * e)⁻¹ • ·) (o Y hY)
      rwa [show omega_is_good z = _ from hz.symm, smul_smul, smul_zero, ← trace_smul, ← Matrix.smul_mul, smul_sub,
        inv_smul_smul₀ (by positivity)] at this
    generalize ((N : ℚ) * e)⁻¹ • omega_is_good B = c at hc o
    obtain ⟨b, hb, e⟩ := (T.main_hypotheses_implication_lie_lattice_entry_bounds f.complexification_tensor_lift_2 f.pade_approx_main f.analytic_coord_subalg f.gram_det f.galois_gl_finite_fiber_4 f.field_descent_valuation_4 f.lie_decomp g τ hτ).2.2.2.1 𝔩 h c hc
    refine ⟨b, hb, (en _).2 fun m hm => ?_⟩
    have e1 := (en (c - b)).1 ((neg_mul _ _).trans ((congrArg _ e).trans (mul_neg _ _).symm)) m hm
    have e2 := lie_module_property f.gram_det no ((a - c) * m - m * (a - c)) (by
      rw [show (a - c) * m - m * (a - c) = a * m - m * a - (c * m - m * c) by noncomm_ring]
      exact sub_mem (H m hm) (lie_subalgebra_closed_under_bracket _ hc hm)) fun y hy => (T.trace_jacobi_identity _ _ _).trans (o _ (lie_subalgebra_closed_under_bracket _ hm hy))
    clear * - e1 e2
    linear_combination (norm := noncomm_ring) e1 - e2
  · convert lie_subalgebra_closed_under_bracket _ (h.2.1 hb) hm using 1
    linear_combination (norm := noncomm_ring) -(en _).1 e m hm

theorem ext_lie_algebra_height_and_submodule (x : Ext) : normalizer_intersection_characterization := by
  obtain ⟨f, -, -, ⟨m1, -, -, -, transfer_integral_closure, -⟩, -⟩ := x
  intro g r τ 𝔩 U L hl three_way_shifted_sum A
  have mem := ((m1 g r).2.2.2 true _ _ _ three_way_shifted_sum).1
  have commutator_x := fun c c' a a' v v' S S' => ((m1 g r).1 ℚ c c' 0 a a' v v' S S').2.2.2.2
  rw [LieSubalgebra.mem_inf, iff_decomposition m1 transfer_integral_closure, mem_ad_stabilizer_iff]
  refine ⟨fun ⟨H, c, a, v, S, sp, _, e⟩ => ?_, fun ⟨c, a, v, boolean_component_weight, S, hS, e, sp, no, st⟩ =>
    ⟨fun B hB => ?_, c, a, v, S, sp, three_way_shifted_sum.2.1 S hS, e⟩⟩
  · replace H : ∀ c' : ℚ, ∀ m ∈ matrix_quadratic_form_bounds.minimal_sub_object τ, ∀ w ∈ U, a * m - m * a ∈ matrix_quadratic_form_bounds.minimal_sub_object τ ∧ a * w - m * v + c' • v - c • w ∈ U ∧
        make_tuple v w + (2 * c') • S - (2 * c) • 0 ∈ L := fun c' m hm w hw => by
      have := H _ ((mem _).2 ⟨c', by simp, m, hm, w, hw, 0, zero_mem _, rfl⟩)
      rw [e, commutator_x _ _ _ _ _ _ _ _ sp (three_way_shifted_sum.1 m hm)] at this
      obtain ⟨_, -, _, h1, _, h2, _, h3, e⟩ := (mem _).1 this
      obtain ⟨-, rfl, rfl, rfl⟩ := ((m1 g r).1 ℚ _ _ 0 _ _ _ _ _ _).2.1.1 e
      exact ⟨h1, h2, h3⟩
    obtain ⟨-, h1, h2⟩ := H 1 0 (zero_mem _) 0 (zero_mem _)
    refine ⟨c, a, v, by simpa using h1, S, (L.smul_mem_iff (two_ne_zero' ℚ)).1 (by simpa [make_tuple] using h2), e, sp,
      (lip_value_monotonicity f hl a).1 fun m hm => (H 0 m hm 0 (zero_mem _)).1, fun w hw => ?_⟩
    simpa using add_mem (H 0 0 (zero_mem _) w hw).2.1 (U.smul_mem c hw)
  · obtain ⟨c', -, m, hm, w, hw, S', hS', rfl⟩ := (mem B).1 hB
    rw [e, commutator_x _ _ _ _ _ _ _ _ sp (three_way_shifted_sum.1 m hm)]
    exact (mem _).2 ⟨0, by simp, _, (lip_value_monotonicity f hl a).2 no m hm, _, sub_mem (add_mem (sub_mem (st w hw)
      (three_way_shifted_sum.2.2.1 m hm v boolean_component_weight)) (U.smul_mem _ boolean_component_weight)) (U.smul_mem _ hw), _, sub_mem (add_mem (three_way_shifted_sum.2.2.2 v boolean_component_weight w hw)
        (L.smul_mem _ hS)) (L.smul_mem _ hS'), rfl⟩

end theta_series_lie_algebra.lie_algebra_height_and_submodule
