import Proofs.abelian_variety_transfer
import Proofs.graded_valuation_growth
import Proofs.homogeneous_vanishing_height
import Proofs.fast_growing_iterate_bounds

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial valuation_height_bounds_3.derivation_height_main
  bounded_height_framework.V.algebraic_independence_bounding

namespace transfer_property_three

theorem size_le_iff {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (g : ℕ) : G (G g) ≤ G' g :=
  left_kernel_of_one_minus_eps.lift.le (i := 2) le_rfl (by norm_num)

theorem bound_by_exponential {G G' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') {g d e : ℕ} {h Z L : ℝ} (hh : 0 ≤ h) (hL : 1 ≤ L)
    (hz : ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h ≤ Z + (shifted_bound_function_algebraic_independence_bounding G (G g) d : ℝ) * L) :
    ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ Z + (G' (g + d) : ℝ) * L := by
  have hG := left_kernel_of_one_minus_eps.1
  have h_g_dominates : (g : ℝ) ≤ (G g : ℕ) := by exact_mod_cast (hG.lower_tail_sup g).le
  have hε : 1 / ((G g : ℕ) + 1 : ℝ) ≤ 1 / (g + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hc : shifted_bound_function_algebraic_independence_bounding G (G g) d ≤ G' (g + d) := by
    have h1 : G g ≤ G^[1] (g + d) := hG.1 (by omega)
    have h2 : d ≤ G^[1] (g + d) := (hG.le_iterate_self 1 (g + d)).trans' (by omega)
    have h3 : G (G g + d) ≤ G^[3] (g + d) := hG.iterate_bound_apply_g (hG.c_plus_8_le_C h1 h2)
    exact left_kernel_of_one_minus_eps.lift.le h3 (by norm_num)
  have hc' : (shifted_bound_function_algebraic_independence_bounding G (G g) d : ℝ) ≤ G' (g + d) := by exact_mod_cast hc
  calc ((e : ℝ) - 1 / (g + 1 : ℝ)) * h ≤ ((e : ℝ) - 1 / ((G g : ℕ) + 1 : ℝ)) * h :=
        mul_le_mul_of_nonneg_right (by linarith) hh
    _ ≤ Z + (shifted_bound_function_algebraic_independence_bounding G (G g) d : ℝ) * L := hz
    _ ≤ Z + (G' (g + d) : ℝ) * L := by gcongr

theorem discriminant_log_bound_iterated_function_inequality (F : Type) [Field F] [NumberField F] : 1 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  linarith

end transfer_property_three

open implies_opaque_from_opaque finite_place_norm_bounds_2 transfer_property_three growth_function_bounds_and_valuation_monotonicity in
theorem namespace_instantiation_abelian_variety_computability : transfer_property_three := by
  intro model_bounded_2 presentation main_result_180 holds_for_zero_special_polynomials_evaluation isometry_equivariance_of_bilinear_form G G' left_kernel_of_one_minus_eps resize invariant_2 g K _ θ A r c hc s e hs hsS kernel_nonzero h_main_bound_4
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, h_condition_5, _, _, hf⟩ :=
    main_presentation_construction model_bounded_2 presentation main_result_180 resize hc
  have hirr := empty_set_implies main_result_180 hρ hΛ hf
  obtain ⟨cyclotomic_field_class, _, _, o, ξ, h_inr_eq_one, gauge_condition, hadj, hξ⟩ := surj_units_and_elements (E := hypothesis_bundle_discriminant_height_main) hρ hirr
  have xi_in_variety : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → hypothesis_bundle_discriminant_height_main, nonzero_common_zero ρ y → aeval y q = 0) :=
    fun q m hq => homogeneous_vanishing_equivalence hρ hirr h_inr_eq_one hξ hq
  have hgen := evaluation_vector_satisfies_good_point (ω := ω) hρ hΛ h_inr_eq_one gauge_condition hadj xi_in_variety
  have co_intertwining := existence_iff_vanishing hρ hΛ hf
  have h_aeval_ne_zero_14 : aeval ξ s ≠ 0 := by
    obtain ⟨P, y, hy, hsy⟩ := kernel_nonzero
    exact fun h => hsy ((xi_in_variety s e hs).1 h y ((co_intertwining y).1 ⟨P, hy⟩))
  have h_hermite_conditions : ω.hermite_reduction_conditions ξ s := fun b _ hb => radical_ideal_from_homogeneous_divisibility hρ (hξ b hb) hs fun g m hg hgs j => by
    obtain ⟨t, ht⟩ := h_main_bound_4 g m hg (fun P y hy hsy => hgs y ((co_intertwining y).1 ⟨P, hy⟩) hsy) j
    exact ⟨t, fun y hy h_rxj_in_o => by obtain ⟨P, hP⟩ := (co_intertwining y).2 hy; exact ht P y hP h_rxj_in_o⟩
  have h_special_poly_eval := holds_for_zero_special_polynomials_evaluation K r (Fin n) ρ hρ ω G₁ span closed cyclotomic_field_class o ξ hgen hΛ Unit (fun _ => s) (fun _ => ⟨e, hs⟩)
    ⟨(), h_aeval_ne_zero_14⟩
  have h_isometry_equivariance := isometry_equivariance_of_bilinear_form K r (Fin n) ρ hρ ω G₁ span closed cyclotomic_field_class o ξ hgen hΛ
  obtain ⟨q, m, q_in_set, hq, h_aeval_eq_q, h⟩ := invariant_2 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed h_condition_5 cyclotomic_field_class o ξ hgen h_isometry_equivariance s e hs
    (monotone_in_L (left_kernel_of_one_minus_eps.1.lower_tail_sup g).le hsS) h_hermite_conditions h_special_poly_eval
  refine ⟨q, m, monotone_in_L (size_le_iff left_kernel_of_one_minus_eps g) q_in_set, hq, ?_, fun F _ exp_upper_bound P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_aeval_eq_q ((xi_in_variety q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (co_intertwining y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion exp_upper_bound).toRingHom.toAlgebra
  haveI : IsScalarTower K F hypothesis_bundle_discriminant_height_main := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F hypothesis_bundle_discriminant_height_main := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F hypothesis_bundle_discriminant_height_main z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨preimage_indices f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [mem_preimage_iff_x, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((mem_preimage_iff_x f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (aeval_rep_vanishes_iff ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [omega_vanishing hΛ, mul_zero, add_zero] at hz'
    exact .inr (bound_by_exponential left_kernel_of_one_minus_eps (logHeight_nonneg z) (discriminant_log_bound_iterated_function_inequality F) hz')

end abelian_variety_computability
