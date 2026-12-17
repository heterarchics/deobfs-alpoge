module
public import Proofs.singular_weierstrass_reduction

@[expose] public section

namespace valuation_height_bounds_4.weierstrass_curve_modular_arithmetic

open valuation_height_bounds_4.abc_discriminant_gcd WeierstrassCurve

private lemma discriminant_of_standard_form (A B : ℤ) : (weierstrass_curve_from_int A B).Δ = -16 * (elliptic_curve_discriminant A B : ℚ) := by
  simp only [weierstrass_curve_from_int, elliptic_curve_discriminant, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

private lemma j_invariant_well_defined_weierstrass_curve_modular_arithmetic (hinv : invariant_under_variable_change_prop)
    {E E' : WeierstrassCurve ℚ} (h : iso_class_mk E = iso_class_mk E') :
    global_conductor E = global_conductor E' := by
  obtain ⟨C, hC⟩ := Quotient.exact h
  rw [← hC, hinv]

theorem main_bijection_implication_holds : main_bijection_implication := by
  intro hex huniq hinv hfac X
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨A, B⟩ ⟨h_main_bound_2, hD, hX⟩
    refine ⟨weierstrass_curve_from_int A B, rfl, ?_, ?_⟩
    · rw [discriminant_of_standard_form]
      exact mul_ne_zero (by norm_num) (by exact_mod_cast hD)
    · rwa [hfac A B h_main_bound_2 hD]
  · rintro ⟨A, B⟩ ⟨h_main_bound_2, -, -⟩ ⟨A', B'⟩ ⟨h_map_degree, -, -⟩ h
    obtain ⟨rfl, rfl⟩ := huniq A B A' B' h_main_bound_2 h_map_degree h
    rfl
  · rintro _ ⟨E, rfl, hE, hX⟩
    obtain ⟨A, B, h_main_bound_2, hD, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := hex E hE
    refine ⟨(A, B), ⟨h_main_bound_2, hD, ?_⟩, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩
    rwa [← hfac A B h_main_bound_2 hD, j_invariant_well_defined_weierstrass_curve_modular_arithmetic hinv nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat]

end valuation_height_bounds_4.weierstrass_curve_modular_arithmetic
