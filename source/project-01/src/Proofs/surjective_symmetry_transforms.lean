import Proofs.theta_matrix_transformation
import Proofs.theta_series_transformations

namespace matrix_quadratic_forms_2

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework_2.gaussian_theta_transformations

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {P Q : matrix_vector_pair g}

private theorem surjective_symmetry_with_phase (hM : M ≠ 0) (f : V (Fin g) → V (Fin g))
    (h₁ : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, congruent_mod_lattice_matrix_quadratic_forms_2 M (f (scaled_y0 b)) 0)
    (h₂ : ∀ b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, ∃ b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M, congruent_mod_lattice_matrix_quadratic_forms_2 1 (f (scaled_y0 b')) (scaled_y0 b)) :
    ∃ (σ : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (η : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M → ℂ), Function.Surjective σ ∧
      (∀ b, η b ^ (4 * M ^ 2) = 1) ∧ (∀ b, congruent_mod_lattice_matrix_quadratic_forms_2 1 (f (scaled_y0 b)) (scaled_y0 (σ b))) ∧ ∀ e Ω z b,
        bilinear_form_evaluation_matrix_quadratic_forms b • theta_series_term_matrix_quadratic_forms e Ω z (f (scaled_y0 b)) = η b • bilinear_form_evaluation_matrix_quadratic_forms (σ b) • theta_series_term_matrix_quadratic_forms e Ω z (scaled_y0 (σ b)) := by
  have h₃ (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : ∃ (b' : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) (l : _), f (scaled_y0 b) = scaled_y0 b' + lattice_span l := by
    obtain ⟨b', l, e⟩ := (h₁ b).congruence_one_map_shift hM
    exact ⟨b', l, by simpa [main_result_degree_four, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₃
  have h₄ (b) : congruent_mod_lattice_matrix_quadratic_forms_2 1 (f (scaled_y0 b)) (scaled_y0 (σ b)) := ⟨l b, by simp [hσ, main_result_degree_four]⟩
  refine ⟨σ, fun b => bilinear_form_evaluation_matrix_quadratic_forms b * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (scaled_y0 (σ b)) (lattice_span (l b))) / bilinear_form_evaluation_matrix_quadratic_forms (σ b),
    fun b => (h₂ b).imp fun b' e => b_eq_b_of_equiv ((h₄ b').symm.trans e), fun b => ?_, h₄, fun e Ω z b => ?_⟩
  · have k (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : bilinear_form_evaluation_matrix_quadratic_forms b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, root_of_unity_order_bound_matrix_quadratic_forms, one_pow]
    rw [div_pow, mul_pow, k, k, show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, ex_power_eq_one hM]
    simp
  · rw [hσ, theta_lattice_shift_matrix_quadratic_forms, smul_smul, smul_smul, div_mul_cancel₀ _ (show bilinear_form_evaluation_matrix_quadratic_forms (σ b) ≠ 0 from approximation_hypotheses_valuation_definitions.exp_complex_nonzero _)]

theorem symmetry_data_matrix_quadratic_forms_2.even_dim_transform_exists (T : symmetry_data_matrix_quadratic_forms_2 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : isogeny_structure g M, ∀ Ω W κ a, symmetric_positive_definite_imaginary Ω → symmetric_positive_definite_imaginary W → T.interchange_condition Ω W κ →
      s.perm_preserves_agreement_sets (Ω, affine_transform Ω a) (W, affine_transform W (T.map a)) := by
  obtain ⟨γ, hγ, hφ⟩ := T.phase_map_decomposition
  obtain ⟨σ, η, hσ, hη, hc, height_bound_bilinear⟩ := surjective_symmetry_with_phase hM γ.map (fun b => ((γ.congruence_iff_mapped M _ _).2
    (base_point_in_lattice hM dvd_rfl b)).trans (γ.map_zero.relation_even_power_from_two h₂ hM))
    fun b => γ.congruence_even_map_quotient hM h₂ (base_point_in_lattice hM dvd_rfl b)
  have k (b : extended_index_type_sieve_bilinear_intersection_axioms (Fin g) M) : (γ.phase (scaled_y0 b) * η b) ^ (4 * M ^ 2) = 1 := by
    rw [mul_pow, hη, show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, approximation_hypotheses_valuation_definitions.eq_scaled_up, ← main_result_degree_four, γ.root_of_unity_inner_product M _ h₂, one_pow,
      one_mul]
  refine ⟨⟨σ, σ, Sum.elim (fun b => γ.phase (scaled_y0 b) * η b) fun b => γ.phase (scaled_y0 b) * η b, hσ, hσ,
    fun r => by cases r <;> exact k _, fun χ hχ q hq => ?_⟩, fun Ω W κ a sym_implies hW h => ?_⟩
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc'⟩ := hχ q ((γ.congruence_iff_mapped 4 _ _).1 (hq.trans (γ.map_zero.relation_even_power_from_two (by decide) four_ne_zero).symm))
    exact ⟨c, ((hc _).symm.val_aeval_dvd two_ne_zero (one_dvd 2)).trans ((γ.congruence_iff_mapped 2 _ _).2 hc')⟩
  obtain ⟨d₁, B₁, d₁₀, t₁, e₁⟩ := theta_transformation_existence_matrix_quadratic_forms sym_implies 0 a
  obtain ⟨B₂, t₂, e₂⟩ := h.theta_transform_under_lattice_map sym_implies hW
  obtain ⟨d₃, B₃, h_unipotent_basis, t₃, e₃⟩ := theta_transformation_existence_matrix_quadratic_forms hW (affine_transform W (T.map a)) (-T.map a)
  have z₃ : affine_transform W (T.map a) + affine_transform W (-T.map a) = 0 := by
    rw [← neg_one_smul ℝ (T.map a), omega_form_smul]
    simp
  rw [zero_add] at e₁
  rw [z₃] at e₃
  refine ⟨κ, d₁ * κ * d₃, h.1, mul_ne_zero (mul_ne_zero d₁₀ h.1) h_unipotent_basis, B₃ * B₂ * B₁, by simpa using (t₃.mul t₂).mul t₁,
    fun r => ?_⟩
  rcases r with b | b
  · change _ = κ • ((γ.phase (scaled_y0 b) * η b) • derivative_coefficient_map M _ (.inl (σ b))) ᵥ* _
    rw [theta_inl_evaluation sym_implies, theta_inl_evaluation hW, mul_smul, ← height_bound_bilinear, (e₁ _).1, e₂, (e₃ _).1, hφ, hγ]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    ring
  · change _ = (d₁ * κ * d₃) • ((γ.phase (scaled_y0 b) * η b) • derivative_coefficient_map M _ (.inr (σ b))) ᵥ* _
    rw [theta_inr_evaluation sym_implies, theta_inr_evaluation hW, mul_smul (γ.phase _), ← height_bound_bilinear, (e₁ _).2, e₂, (e₃ _).2, hφ, hγ, map_add,
      add_assoc, neg_add_cancel_left]
    simp only [smul_vecMul, vecMul_vecMul, smul_smul, Matrix.mul_assoc]
    congr 1
    have e : ex (sym (scaled_y0 b) a) * ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map a + T.map (scaled_y0 b))) *
        ex (sym (T.map a + (T.map (scaled_y0 b) + main_result_degree_four 2 T.pair_of_fin2)) (-T.map a)) =
        ex (sym (main_result_degree_four 2 T.pair_of_fin2) (T.map (scaled_y0 b))) := by
      rw [← approximation_hypotheses_valuation_definitions.ex_additive_law, ← approximation_hypotheses_valuation_definitions.ex_additive_law, ← ofReal_add, ← ofReal_add, ← T.sym_map (scaled_y0 b)]
      congr 2
      simp only [sym, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg, add_dotProduct, dotProduct_add,
        dotProduct_neg, dotProduct_comm (T.map a).2]
      ring
    linear_combination bilinear_form_evaluation_matrix_quadratic_forms b * d₁ * κ * d₃ * e

theorem translation_symmetry_exists (hM : M ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ s : isogeny_structure g M,
    ∀ Ω z, symmetric_positive_definite_imaginary Ω → s.perm_preserves_agreement_sets (Ω, z + affine_transform Ω (main_result_degree_four M l)) (Ω, z) := by
  have h₀ : congruent_mod_lattice_matrix_quadratic_forms_2 M (main_result_degree_four M l) 0 := ⟨l, sub_zero _⟩
  obtain ⟨σ, η, hσ, hη, -, height_bound_bilinear⟩ := surjective_symmetry_with_phase hM (main_result_degree_four M l + ·) (fun b => (congruence_add_quotient_lift _ b).trans h₀)
    fun b => (((base_point_in_lattice hM dvd_rfl b).trans h₀.symm).congruence_one_map_shift hM).imp fun _ => congruent_mod_lattice_matrix_quadratic_forms_2.symm
  refine ⟨⟨id, σ, Sum.elim (fun _ => 1) fun b => ex (sym (scaled_y0 b) (main_result_degree_four M l)) * η b, Function.surjective_id, hσ,
    fun r => ?_, fun _ h => h⟩, fun Ω z sym_implies => ?_⟩
  · rcases r with b | b
    · exact one_pow _
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [Sum.elim_inr, mul_pow, hη, mul_one, approximation_hypotheses_valuation_definitions.eq_scaled_up, main_result_degree_four, approximation_hypotheses_valuation_definitions.sym_smul_left_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_smul_right_theta_exponential_symmetry, approximation_hypotheses_valuation_definitions.sym_of_embed_pair_formula]
    generalize (approximation_hypotheses_valuation_definitions.up b).1 ⬝ᵥ l.2 - (approximation_hypotheses_valuation_definitions.up b).2 ⬝ᵥ l.1 = k
    rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (2 * k)]
    congr 1
    push_cast
    field_simp
    ring
  obtain ⟨d, B, d₀, t, e⟩ := theta_transformation_existence_matrix_quadratic_forms sym_implies z (main_result_degree_four M l)
  refine ⟨1, d, one_ne_zero, d₀, B, t, fun r => ?_⟩
  rcases r with b | b
  · change _ = (1 : ℂ) • ((1 : ℂ) • derivative_coefficient_map M _ (.inl b)) ᵥ* _
    rw [theta_inl_evaluation sym_implies, theta_inl_evaluation sym_implies, one_smul, one_smul, smul_vecMul, ← (e _).1]
  · change _ = d • ((ex (sym (scaled_y0 b) (main_result_degree_four M l)) * η b) • derivative_coefficient_map M _ (.inr (σ b))) ᵥ* _
    rw [theta_inr_evaluation sym_implies, theta_inr_evaluation sym_implies, mul_smul, ← height_bound_bilinear, (e _).2]
    simp only [smul_vecMul, smul_smul]
    congr 1
    ring

end matrix_quadratic_forms_2
