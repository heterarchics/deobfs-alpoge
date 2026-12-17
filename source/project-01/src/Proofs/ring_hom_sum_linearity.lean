import Proofs.matrix_rank_congruence_sum
import Proofs.gaussian_sum_height_bound

namespace matrix_quadratic_forms_2.solution_search_encoding

open Finset Matrix ring_automorphism_lifting.K

variable {R S : Type} [CommRing R] [CommRing S] {g M : ℕ} (l u : (Fin g → ℤ) × (Fin g → ℤ))

theorem ring_hom_compat_hensel_lift_main_2 (φ : R →+* S) (ζ : R) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → R) : φ (indicator_map ζ y l u) = indicator_map (φ ζ) (φ ∘ y) l u := by
  simp only [indicator_map, map_sum, map_mul, map_pow, Function.comp_apply]

theorem smul_setoid_compat (ζ c : R) (y : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → R) : indicator_map ζ (c • y) l u = c * indicator_map ζ y l u := by
  simp only [indicator_map, mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

theorem matrix_identity (hM : M ≠ 0) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : symmetric_positive_definite_imaginary Ω) :
    indicator_map (ex (1 / M ^ 2)) (evaluate_quadratic_form M Ω) l u = sqrt_eight_lambda_eta 1 (main_result_degree_four M u) (relation_data_fast_growing_bounds_algebraic Ω) (main_result_degree_four M l) := by
  have := NeZero.mk hM
  have M₁ : (M : ℂ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℤ) ≠ 0 := NeZero.ne _
  obtain ⟨r, hr⟩ := approximation_hypotheses_valuation_definitions.subgroup_map (m := M) (l + u)
  obtain ⟨q, hq⟩ := hr 0
  rw [show approximation_hypotheses_valuation_definitions.up (0 : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) = 0 from rfl, zero_add, zero_add] at hq
  have e : main_result_degree_four M l + main_result_degree_four M u = scaled_y0 r + lattice_span q := by
    rw [main_result_degree_four, main_result_degree_four, ← smul_add, ← approximation_hypotheses_valuation_definitions.isogeny_addition_formula, hq, approximation_hypotheses_valuation_definitions.isogeny_addition_formula, approximation_hypotheses_valuation_definitions.embed_int_smul, smul_add, Int.cast_natCast,
      inv_smul_smul₀ (NeZero.ne _), ← approximation_hypotheses_valuation_definitions.eq_scaled_up]
  have one {a b : Fin M} {x : ℤ} (d : (M : ℤ) ∣ (a : ℕ) + M * x - (b : ℕ)) : b = a := by
    have := (Int.modEq_iff_dvd.2 d).trans (Int.modEq_add_fac_self (a := (a : ℕ)) (t := x))
    exact Fin.ext ((Int.natCast_modEq_iff.1 this).eq_of_lt_of_lt b.2 a.2)
  have quotient (a : Fin M) (x : ℤ) : ((a : ℕ) + M * x) / M = x := by
    rw [Int.add_mul_ediv_left _ _ M₂, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.2 a.2), zero_add]
  have f : (univ.filter fun r' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M => sub_module_monotone_structure M (l + u) (approximation_hypotheses_valuation_definitions.up r')) = {r} := by
    refine eq_singleton_iff_unique_mem.2 ⟨mem_filter.2 ⟨mem_univ _, fun i => ?_⟩, fun r' b => ?_⟩
    · simp [hq]
    · have c := (mem_filter.1 b).2
      rw [hq] at c
      exact Prod.ext (funext fun i => one (c i).1) (funext fun i => one (c i).2)
  have q₁ : (fun i => (l + u).1 i / M) = q.1 := hq ▸ funext fun i => quotient (r.1 i) (q.1 i)
  have q₂ : (fun i => (l + u).2 i / M) = q.2 := hq ▸ funext fun i => quotient (r.2 i) (q.2 i)
  have power (n : ℤ) : ex (1 / M ^ 2) ^ (n % (2 * M ^ 2)).toNat = ex (n * (1 / M ^ 2)) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), ← ex_mul_pow, Int.emod_def]
    refine approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (-(n / (2 * M ^ 2))) ?_
    generalize n / (2 * M ^ 2) = k
    push_cast
    field_simp
    ring
  rw [indicator_map, f, sum_singleton]
  simp only [q₁, q₂, power]
  rw [sqrt_eight_lambda_eta, e, gaussian_shift_identity_complex_exponential_fundamentals h, ← approximation_hypotheses_valuation_definitions.exp_int_one, ← approximation_hypotheses_valuation_definitions.ex_additive_law, ← mul_assoc, ← approximation_hypotheses_valuation_definitions.ex_additive_law, evaluate_quadratic_form]
  congr 2
  rw [approximation_hypotheses_valuation_definitions.eq_scaled_up r, main_result_degree_four, main_result_degree_four, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula,
    dotProduct_comm q.1 (approximation_hypotheses_valuation_definitions.up r).2, dotProduct_comm q.2 (approximation_hypotheses_valuation_definitions.up r).1]
  push_cast
  field_simp
  ring

end matrix_quadratic_forms_2.solution_search_encoding
