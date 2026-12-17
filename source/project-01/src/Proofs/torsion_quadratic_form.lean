import Proofs.lattice_basis_function
import Proofs.lattice_eigenvalue_theta

namespace matrix_quadratic_forms_2.height_approximation_main.symplectic_form_nondegeneracy

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem membership_in_orbit_characterization {z : Fin g → ℂ} : z ∈ lattice_from_period_matrix_abelian_variety_classification Ω ↔ ∃ l, affine_transform Ω (lattice_span l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i => (v i : ℂ)) =
      affine_transform Ω (lattice_span (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [affine_transform, lattice_span, cast_to_complex, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, ratio_le_sum_cross⟩ => ⟨_, (e v).symm.trans ratio_le_sum_cross⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

theorem pairing_bilinear_form_integer (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) {l : pair_of_rational_vectors (Fin g)} (hl : l ∈ growth_condition_transcendence_degree_bounds_6 (Fin g)) :
    ∃ z : ℤ, ((2 : ℕ) : ℚ) * cross_term_matrix (project_to_tail b) l = z := by
  obtain ⟨m, rfl⟩ := mem_lattice_iff_exists_pair.1 hl
  refine ⟨∑ i, ((b.1 i : ℕ) : ℤ) * m.2 i - ∑ i, ((b.2 i : ℕ) : ℤ) * m.1 i, ?_⟩
  simp only [cross_term_matrix, project_to_tail, pair_to_element_conversion, dotProduct]
  push_cast
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_ <;> ring

theorem quadratic_form_on_torsion (sym_implies : symmetric_positive_definite_imaginary Ω) (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 2) :
    is_periodic_function_matrix_quadratic_forms Ω (growth_condition_transcendence_degree_bounds_6 (Fin g)) (2 ^ 2) (embed_option_sigma Ω 2 (project_to_tail b)) := by
  have := growth_bound_scaling (sym_implies.c_prime_is_valid.sqrt_eight_lambda_eta sym_implies (replace_form (project_to_tail b))) ((2 : ℕ) : ℝ)
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := pairing_bilinear_form_integer b hl
  rw [theta_series_even_rank_simplification sym_implies even_two hl, hz, approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (t := 0) z (by simp)]
  simp [ex]

theorem dual_basis_of_independent (sym_implies : symmetric_positive_definite_imaginary Ω) {y : V (Fin g)} (hy : ∀ l, y ≠ lattice_span l) : ∃ F₁ F₂ : V (Fin g) → ℂ,
    is_periodic_function_matrix_quadratic_forms Ω (growth_condition_transcendence_degree_bounds_6 (Fin g)) (2 ^ 2) F₁ ∧ is_periodic_function_matrix_quadratic_forms Ω (growth_condition_transcendence_degree_bounds_6 (Fin g)) (2 ^ 2) F₂ ∧ F₁ 0 = 0 ∧ F₁ y ≠ 0 ∧
      F₂ 0 ≠ 0 := by
  classical
  have embed_real_vector : ∀ a b, embed_option_sigma Ω 2 (project_to_tail b) a = to_int_finsupp 2 Ω a b := fun a b => by rw [embed_option_sigma, eval_inclusion]; rfl
  have E := module_property_of_basis_function sym_implies even_two two_ne_zero
  obtain ⟨P, hP⟩ := sym_implies.lift_equiv_from_images
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, to_int_finsupp 2 Ω 0 b₀ ≠ 0 := Function.ne_iff.1 (by
    rw [sym_implies.gaussian_power_formula]
    exact smul_ne_zero (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _) (E.ne_zero _))
  obtain ⟨b, hb⟩ : ∃ b, to_int_finsupp 2 Ω 0 b₀ * to_int_finsupp 2 Ω y b - to_int_finsupp 2 Ω 0 b * to_int_finsupp 2 Ω y b₀ ≠ 0 := by
    by_contra! h
    have lin : to_int_finsupp 2 Ω y = (to_int_finsupp 2 Ω y b₀ / to_int_finsupp 2 Ω 0 b₀) • to_int_finsupp 2 Ω 0 := funext fun b' => by
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hb₀]
      linear_combination h b'
    rw [sym_implies.gaussian_power_formula, sym_implies.gaussian_power_formula, smul_smul, ← eq_inv_smul_iff₀ (approximation_hypotheses_valuation_definitions.exp_complex_nonzero _), smul_smul] at lin
    have mem := (E.fibre _ _).1 ⟨_, lin⟩
    rw [show affine_transform Ω 0 = 0 by rw [← hP, map_zero], sub_zero] at mem
    obtain ⟨l, hl⟩ := membership_in_orbit_characterization.1 mem
    rw [← hP] at hl
    exact hy l (P.injective hl).symm
  have m : ∀ b, embed_option_sigma Ω 2 (project_to_tail b) ∈ eigenvalue_eigenspace_submodule Ω (growth_condition_transcendence_degree_bounds_6 (Fin g)) (2 ^ 2) := quadratic_form_on_torsion sym_implies
  refine ⟨to_int_finsupp 2 Ω 0 b₀ • embed_option_sigma Ω 2 (project_to_tail b) - to_int_finsupp 2 Ω 0 b • embed_option_sigma Ω 2 (project_to_tail b₀), embed_option_sigma Ω 2 (project_to_tail b₀),
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (m b)) (Submodule.smul_mem _ _ (m b₀)), m b₀, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, embed_real_vector]
    ring
  · simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, embed_real_vector] using hb
  · rwa [embed_real_vector]

end matrix_quadratic_forms_2.height_approximation_main.symplectic_form_nondegeneracy
