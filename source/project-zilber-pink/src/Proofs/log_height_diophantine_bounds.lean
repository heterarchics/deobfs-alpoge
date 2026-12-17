import Proofs.uniform_growth_lower_bound

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.Z.spectral_gap_data
open Matrix MvPolynomial Filter Topology almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C proportional_entries_from)
open theta_series_lie_algebra (limit_point_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (minimal_height_height_bounds_and_theta_series_approximation normalized_log_discriminant_height_bounds_and_theta_series_approximation)
open Module (finrank)
variable (h0 : theta_series_lie_algebra.height_bounds_and_theta_series_approximation.quotient_ker_one_minus_sigma_mod_range) {k : vector_field_and_frame_conditions} [NumberField k]
theorem log_height_nonneg_height_bounds_and_convergence_limits (k : vector_field_and_frame_conditions) [NumberField k] : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
include h0
theorem log_height_via_complex_embedding {κ : Type} [Fintype κ] {w : κ → k} (n : w ≠ 0) : minimal_height_height_bounds_and_theta_series_approximation (fun i => (w i : ℂ)) * finrank ℚ k = Height.logHeight w := by
  have d : (finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [((h0.1 κ fun i => (w i : ℂ)).1 (Height.logHeight w / finrank ℚ k)
    ⟨k, ‹_›, w, 1, one_ne_zero, n, fun i => (one_mul _).symm, (div_mul_cancel₀ _ d).symm⟩).1, div_mul_cancel₀ _ d]
theorem weight_entry_bound {κ : Type} [Fintype κ] {w : κ → k} {c : κ} (e : w c = 1) (b : κ) :
    Height.logHeight₁ (w b) / finrank ℚ k ≤ minimal_height_height_bounds_and_theta_series_approximation fun i => (w i : ℂ) := by
  have d : (0 : ℝ) < finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  rw [div_le_iff₀ d, log_height_via_complex_embedding h0 (fun z => one_ne_zero (e.symm.trans (congrFun z c))), Height.logHeight₁_eq_logHeight, ← e]
  exact le_of_eq_of_le (congrArg _ (funext fun i => by fin_cases i <;> rfl)) (Height.logHeight_comp_le ![b, c] w)
theorem nonzero_element_existence (l_fixes_vector_c : bilinear_form_shift_operator.uniform_scaling_bound) {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {y : vec_2 D.n ℝ} (h : C.monotone_predicate_le k y) {c₁ : Fin (C.r 3)} (n : C.θ 3 y c₁ ≠ 0) {η : ℝ}
    (eta_pos : 0 ≤ η) (b : minimal_height_height_bounds_and_theta_series_approximation (proportional_entries_from (C.θ 3) c₁ y) * finrank ℚ k ≤ η) : C.bounded_growth_embeddings k y η := by
  obtain ⟨w, hw⟩ : ∃ w : Fin (C.r 3) → k, proportional_entries_from (C.θ 3) c₁ y = fun i => (w i : ℂ) := ⟨fun i => ⟨_, h.2.2.2 i c₁⟩, rfl⟩
  have w_is_grade_zero : w ≠ 0 := fun z => div_ne_zero n n ((congrFun hw c₁).trans (by rw [z]; rfl))
  obtain ⟨s, s0, hs⟩ := l_fixes_vector_c k _ w w_is_grade_zero
  rw [hw, log_height_via_complex_embedding h0 w_is_grade_zero] at b
  refine ⟨eta_pos, s / C.θ 3 y c₁, div_ne_zero (fun z => s0 (Subtype.ext z)) n, fun i => ?_⟩
  have e : s / C.θ 3 y c₁ * C.θ 3 y i = algebraMap k ℂ (s * w i) := by
    rw [map_mul, div_mul_eq_mul_div, mul_div_assoc]
    exact congrArg _ (congrFun hw i)
  rw [e]
  exact ⟨(s * w i).2, map_isIntegral_int _ (hs i).1, fun σ => ((hs i).2 (σ.toRingHom.comp (algebraMap k ℂ))).trans (Real.exp_le_exp.2 b)⟩

end almost_complex_lattice_automorphic.Z.spectral_gap_data
