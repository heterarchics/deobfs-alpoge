module
public import Proofs.implicit_function_lift

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.complex_graph_edges
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module
open bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field

namespace field_degree_monotonicity_and_bounds

theorem iterate_monotone_teichmuller_lift_construction_3 {G : ℕ → ℕ} (hG : valuation_structure_valuation_core_properties G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have fiber_product_construction : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le fiber_product_construction k b)

theorem iterate_lift_bounded_by_lift {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (iterate_monotone_teichmuller_lift_construction_3 hL.1 hi b).trans (hL.2 b)

theorem integrality_degree_monotone_polynomial_homogenization_lift {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : main_estimates_and_descent e H) (he : e ≤ e') : main_estimates_and_descent e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem evaluation_exponent_monotone {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : has_small_degree_annihilator e t) (he : e ≤ e') :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, integrality_degree_monotone_polynomial_homogenization_lift hb he, hz⟩

theorem monotone_number_field_degree_bound {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : height_bound_exists_diophantine_approximation_framework_2 e r t) (he : e ≤ e') : height_bound_exists_diophantine_approximation_framework_2 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem algebraic_independence_projection {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : zero_preserving_map (Sum.elim c' x') (Sum.elim c x)) : zero_preserving_map x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem log_discriminant_nonneg_field_lifting_and_implicit_function (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem height_nonneg_height_reduction_main_theorem {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end field_degree_monotonicity_and_bounds

open field_degree_monotonicity_and_bounds in
theorem field_prop_lift_preservation_main_theorem : main_theorem_implication_field_lifting_and_implicit_function := by
  intro hTU h_intro_20 h_intro_ctx h_bound_28 h_ideal_gen_prop auxiliary_inequality_main_result h_extra_hypothesis_3 polynomial_evaluation_main_result h_equivariant_perm G G' hL intro_hypothesis_2 a_mem_q h_fiber_count h_meromorphic_entries hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT h_extra_12 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', good_subring_structure, h_norm_le_t, h_intro_32, hSp, h_delta_bound_4⟩ := h_fiber_count g σ ν F ρ S x v c hcard hρ hS hT h_extra_12
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (evaluation_exponent_monotone (h_intro_ctx G hG intro_hypothesis_2 g σ ν F S X c' x' c x h_intro_32 hSp hind)
      (iterate_lift_bounded_by_lift hL (by norm_num) g))
  obtain ⟨v', hT', hv', left_kernel_of_one_minus_eps⟩ := h_ideal_gen_prop G hG intro_hypothesis_2 a_mem_q g σ ν ρ S X c' x' hcard hρ h_intro_32 h_delta_bound_4
    (h_intro_20 σ ν X.K F ρ x' x (algebraic_independence_projection hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, shift_deriv, x₀, e, hFG, h_coord_eq, det_ratio_eq⟩ := h_extra_hypothesis_3 hTU h_equivariant_perm σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, h_extra_17, h_g_prop_2, hrel⟩ :=
    polynomial_evaluation_main_result G hG intro_hypothesis_2 hSR g σ ν S X c' x' v' good_subring_structure K₀ ι shift_deriv x₀ e hcard h_norm_le_t h_intro_32 hv' left_kernel_of_one_minus_eps hFG h_coord_eq det_ratio_eq
  rcases h_bound_28 G hG intro_hypothesis_2 h_meromorphic_entries g σ ν S X c' x' 𝒢 h_intro_32 h_extra_17 F c x hSp with hE | ⟨z, h_z_mem, coeff_complex_height_bound, hzx⟩
  · exact .inr (.inl (evaluation_exponent_monotone hE (iterate_lift_bounded_by_lift hL (by norm_num) g)))
  have complex_sign_to_zmod2 := auxiliary_inequality_main_result hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => h_z_mem _ (h_g_prop_2 s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast iterate_lift_bounded_by_lift hL (by norm_num) g'
  refine .inr (.inr (monotone_number_field_degree_bound (hrel F g' r hg' hr z x v c h_z_mem hzx coeff_complex_height_bound complex_sign_to_zmod2 hV ?_ ?_)
    (iterate_lift_bounded_by_lift hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (log_discriminant_nonneg_field_lifting_and_implicit_function F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (height_nonneg_height_reduction_main_theorem _)).trans (hc j)

end bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.Field.complex_graph_edges
