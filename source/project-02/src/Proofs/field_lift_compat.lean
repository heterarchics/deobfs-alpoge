import Proofs.diophantine_valuation_frame

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures main_approximation_theorem Polynomial
open smooth_proper_integral_curve (lindelof_integral scheme_pullback_condition quadratic_extension_data sum_log_height_coefficients)
open scoped Classical

namespace field_lift_compat

variable {F E : Type} [Field F] [Field E] [Algebra F dual_algebraic_closure_Q] [Algebra E dual_algebraic_closure_Q]

def indicator_one (hFE : is_rational_over F ≤ is_rational_over E) (a : F) : E := (hFE _ ⟨a, rfl⟩ : is_rational_over E (up a)).choose

theorem lift_algebra_map_compat_field_lift_compat (hFE : is_rational_over F ≤ is_rational_over E) (a : F) :
    algebraMap E dual_algebraic_closure_Q (indicator_one hFE a) = algebraMap F dual_algebraic_closure_Q a :=
  (hFE _ ⟨a, rfl⟩ : is_rational_over E (up a)).choose_spec

def pair_shift (hFE : is_rational_over F ≤ is_rational_over E) : F →+* E where
  toFun := indicator_one hFE
  map_one' := (algebraMap E dual_algebraic_closure_Q).injective (by rw [lift_algebra_map_compat_field_lift_compat, map_one, map_one])
  map_mul' a b := (algebraMap E dual_algebraic_closure_Q).injective (by
    rw [map_mul, lift_algebra_map_compat_field_lift_compat, lift_algebra_map_compat_field_lift_compat, lift_algebra_map_compat_field_lift_compat, map_mul])
  map_zero' := (algebraMap E dual_algebraic_closure_Q).injective (by rw [lift_algebra_map_compat_field_lift_compat, map_zero, map_zero])
  map_add' a b := (algebraMap E dual_algebraic_closure_Q).injective (by
    rw [map_add, lift_algebra_map_compat_field_lift_compat, lift_algebra_map_compat_field_lift_compat, lift_algebra_map_compat_field_lift_compat, map_add])

theorem lift_up_compat (hFE : is_rational_over F ≤ is_rational_over E) (a : F) : up (pair_shift hFE a) = up a := lift_algebra_map_compat_field_lift_compat hFE a

end field_lift_compat

theorem field_lift_compat : statement_triple_implies_k := by
  intro h_extend_w hPL h_intro_var_20 h_symplectic_invariance h_intro_38 N₀ g ε hε
  obtain ⟨A, hA⟩ := h_intro_var_20 N₀ ((N₀ + 1) ^ 2) 1 g ε hε (by nlinarith) one_pos
  refine ⟨A, ?_⟩
  intro F K _ _ _ _ _ _ C j h_p_bound_3 n P X s b V h_intro_var_49 h_lower_bound_12 h_height_bound_37 h hh
  obtain ⟨f, Z, hf, h_deformation, hV⟩ := h_height_bound_37
  obtain ⟨Z', hZ'⟩ := hA F K n P X s b f h_lower_bound_12 hf h_deformation
  obtain ⟨E, _, _, _, hFE, h_pow_le_e⟩ := (hPL.plain F).2.1 (Z ∪ Z')
  obtain ⟨T, -⟩ := hPL.ext E
  obtain ⟨γ, γ', h_gamma_bound_9, ideal_restriction_norm_bound⟩ := hZ' E hFE (fun a ha => h_pow_le_e a (by simp [ha])) T
  have bound_monotone_exponent := hV E T (fun a ha => h_pow_le_e a (by simp [ha]))
  let _ : Algebra F E := (field_lift_compat.pair_shift hFE).toAlgebra
  have hcomp : ∀ a : F, up (algebraMap F E a) = up a := field_lift_compat.lift_up_compat hFE
  obtain ⟨⟨C', p, hp⟩, -⟩ := h_extend_w F E C
  obtain ⟨j', h_obtain_j_prime, h_j_prime_2⟩ := h_intro_38 F K C j h_p_bound_3 n P h_intro_var_49 E C' p hcomp hp
  have hXE : P.is_fixed E X.x := by
    intro σ hσ
    apply h_lower_bound_12.rat σ
    intro a
    obtain ⟨c, hc⟩ := hFE _ ⟨a, rfl⟩
    rw [← hc, hσ c]
  have hX : X.x ∈ Set.range j' := (h_j_prime_2 _).1 hXE
  have hvol := (h_symplectic_invariance E K C' j' h_obtain_j_prime X 1 (finrank F E * h) hX one_pos).1 (hh E C' p hp)
  have h_set_eq_singleton : {y | P.is_fixed E y} = Set.range j' := Set.ext h_j_prime_2
  rw [h_set_eq_singleton] at h_gamma_bound_9
  have hle := hvol g f γ γ' h_gamma_bound_9
  have hmul : (finrank ℚ E : ℝ) = finrank ℚ F * finrank F E := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hpos : (0 : ℝ) < finrank F E := by exact_mod_cast Module.finrank_pos
  have key : (finrank F E : ℝ) * (finrank ℚ F * V) ≤
      (finrank F E : ℝ) * (h + finrank ℚ F * (ε * ht b + A)) := by
    rw [hmul] at bound_monotone_exponent ideal_restriction_norm_bound
    nlinarith
  exact le_of_mul_le_mul_left key hpos

end bounded_height_framework.scheme_height_bounds.diophantine_approximation_main_3
