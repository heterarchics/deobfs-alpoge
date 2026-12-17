module
public import Proofs.algebraic_height_bounds_setup

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3
open Polynomial

theorem monic_polynomial_root_lifts_through_ring_hom (s : ℕ) (χ : integral_closure_of_poly_in_alg_closure s →+* ℂ) (c : ℂ) :
    ∀ (n : ℕ) (q : Polynomial (integral_closure_of_poly_in_alg_closure s)), q.natDegree = n → q.Monic → (q.map χ).IsRoot c →
      ∃ y, q.IsRoot y ∧ χ y = c := by
  intro n
  induction n with
  | zero =>
    intro q total_coeff_degree hq hc
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq total_coeff_degree, Polynomial.map_one] at hc
    simp at hc
  | succ n ih =>
    intro q total_coeff_degree hq hc
    set ι := algebraMap (integral_closure_of_poly_in_alg_closure s) (algebraic_closure_of_rational_function_field_algebraic_height_bounds_5 s)
    have h_deriv_degree_le : (q.map ι).natDegree = n + 1 := by rw [hq.natDegree_map, total_coeff_degree]
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (q.map ι)
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)).ne'
    have h_z_in_analytic : IsIntegral (integral_closure_of_poly_in_alg_closure s) z := ⟨q, hq, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz⟩
    have h_coord : IsIntegral (mv_poly_over_int s) z := isIntegral_trans z h_z_in_analytic
    let y₁ : integral_closure_of_poly_in_alg_closure s := ⟨z, h_coord⟩
    have hy₁ : q.IsRoot y₁ := by
      apply Subtype.val_injective
      change ι (q.eval y₁) = ι 0
      rw [map_zero, ← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact hz
    set q₁ := q /ₘ (X - C y₁)
    have hfac : (X - C y₁) * q₁ = q := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hy₁
    have hq₁ : q₁.Monic := Polynomial.Monic.of_mul_monic_left (Polynomial.monic_X_sub_C y₁) (by rw [hfac]; exact hq)
    have q1_nat_degree : q₁.natDegree = n := by
      rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C y₁), total_coeff_degree, Polynomial.natDegree_X_sub_C]
      omega
    have map_commutes_homogeneous_component_linear_forms_and_integrality_conditions : (q.map χ).eval c = (c - χ y₁) * (q₁.map χ).eval c := by
      rw [← hfac, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    rw [Polynomial.IsRoot, map_commutes_homogeneous_component_linear_forms_and_integrality_conditions] at hc
    rcases mul_eq_zero.mp hc with h | h
    · exact ⟨y₁, hy₁, (sub_eq_zero.mp h).symm⟩
    · obtain ⟨y, hy, hyc⟩ := ih q₁ q1_nat_degree hq₁ h
      refine ⟨y, ?_, hyc⟩
      rw [Polynomial.IsRoot, ← hfac, Polynomial.eval_mul]
      rw [Polynomial.IsRoot] at hy
      rw [hy, mul_zero]

theorem root_existence_lift_proposition : root_existence_lift := fun s q χ c hq hc =>
  monic_polynomial_root_lifts_through_ring_hom s χ c q.natDegree q rfl hq hc

end bounded_height_framework_2.height_bound_implications.algebraic_height_bounds_3
