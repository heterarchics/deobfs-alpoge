import Proofs.companion_matrix_encoding
import Proofs.theta_series_derivative

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms.solution_search_encoding

open Finset Matrix

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem ring_hom_commutes_with_solution_search_encoding (φ : R →+* S) (ζ : R) (y : pair_of_fin_functions (Fin g) M → R) :
    φ (indicator_map ζ y l u) = indicator_map (φ ζ) (φ ∘ y) l u := by
  simp only [indicator_map, map_sum, map_mul, map_pow, Function.comp_apply]

theorem smul_setoid_compat (ζ c : R) (y : pair_of_fin_functions (Fin g) M → R) :
    indicator_map ζ (c • y) l u = c * indicator_map ζ y l u := by
  simp only [indicator_map, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem inverse_matrix_scaling (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : valid_kahler_potential Ω) :
    indicator_map (complex_exponential_factor (1 / M ^ 2)) (eval_quadratic_form_on_lattice M Ω) l u = gauss_kernel_twist 1 (scaled_lattice_vector_matrix_quadratic_forms_3 M u) (gauss_sum_shifted Ω)
      (scaled_lattice_vector_matrix_quadratic_forms_3 M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := shift_decomposition_mod_m (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : scaled_lattice_vector_matrix_quadratic_forms_3 M l + scaled_lattice_vector_matrix_quadratic_forms_3 M u = scale_lattice_point r + cast_integer_to_real_pair q := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, ← smul_add, ← lattice_map_additive_gaussian_sum_identities, hq, lattice_map_additive_gaussian_sum_identities,
      lattice_map_smul_gaussian_sum_identities, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← canonical_rep_formula]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _)
      (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : pair_of_fin_functions (Fin g) M => sub_module_monotone_structure M (l + u) (pair_nat_to_int_cast r')) =
    {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : complex_exponential_factor (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = complex_exponential_factor (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← exp_int_mul_2,
      Int.emod_def]
    refine periodic_mod_two (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [indicator_map, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [gauss_kernel_twist, e, theta_shift_transformation_gaussian_sum_identities h, ← integer_power_neg_one, ← is_additive_to_multiplicative,
    ← mul_assoc, ← is_additive_to_multiplicative, eval_quadratic_form_on_lattice]
  congr 2
  rw [canonical_rep_formula r, scaled_lattice_vector_matrix_quadratic_forms_3, scaled_lattice_vector_matrix_quadratic_forms_3, bilinear_smul_left,
    bilinear_smul_right, bilinear_smul_right, bilinear_on_lattice_components,
    bilinear_on_lattice_components,
    dotProduct_comm q.1 (pair_nat_to_int_cast r).2, dotProduct_comm q.2 (pair_nat_to_int_cast r).1]
  push_cast
  field_simp
  ring

end matrix_quadratic_forms.solution_search_encoding
