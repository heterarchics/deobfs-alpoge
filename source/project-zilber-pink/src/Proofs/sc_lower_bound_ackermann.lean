import Proofs.iterate_degree_bound
import Proofs.bounded_complex_properties_2

set_option autoImplicit false
namespace fast_growing_bounds_algebraic.J
open almost_complex_lattice_automorphic
variable {F : Sc} {D : data_bundle_almost_complex_lattice_automorphic} {R : ℕ}
def formal_implicit_function (F : Sc) : Prop := ∀ R, A 9 R ≤ F R
theorem a_9_le_g_r (g : fast_growing_structure F) : formal_implicit_function F := g.le
theorem complex_majorant_iff_re_im : K.ranking_property ℂ := K.P.to_mvpolynomial ℂ
theorem ranking_property_over_real : K.ranking_property ℝ := K.P.to_mvpolynomial ℝ
theorem f_i_nonzero (g : fast_growing_extends_ackermann F) {k : ℕ} (R : ℕ) (h : k ≤ 13 := by decide) : ack k R ≤ F R := (ack_mono_left R h).trans (g.f_i_nonzero R)
theorem iterate_preserves_domain (g : fast_growing_structure F) (s : bounded_integral_element_bounded_integrality D R) (j : ℕ) : bounded_integral_element_bounded_integrality D (F^[j] R) := sd_bounded_by_dim s (iterated_ack5_le_ack6 g j.zero_le R)
theorem unfold_98 (F : Sc) (R : ℕ) : iterate_99 F R = F (F^[98] R) := Function.iterate_succ_apply' F 98 R
theorem unfold_97 (F : Sc) (R : ℕ) : iterate_99 F R = F (F (F^[97] R)) := (unfold_98 F R).trans (congrArg F (Function.iterate_succ_apply' F 97 R))
theorem unfold_96 (F : Sc) (R : ℕ) : iterate_99 F R = F (F (F (F^[96] R))) := (unfold_97 F R).trans (congrArg (F <| F ·) (Function.iterate_succ_apply' F 96 R))
theorem compatible_structure_from_base (b : growth_param_conditions R) : OpSubgroupStructure 3 R := ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
theorem sc_growth_lower_bound (g : fast_growing_structure F) (R : ℕ) : R + 2 ≤ F R :=
  (show R + 2 ≤ A 1 R from le_trans (by omega) (add_lt_ack 6 R).le).trans ((gl_scaling_invariance.A_monotone_lie_algebra_determinant_bounds (by decide)).trans (g.le R))
theorem ack_bound_ackermann_iterate_bounds_2 (g : fast_growing_structure F) {j : ℕ} (h : j ≤ 882 := by decide) : A j (F R) ≤ iterate_99 F R := gl_scaling_invariance.A_compose_function_bound g h
end fast_growing_bounds_algebraic.J
