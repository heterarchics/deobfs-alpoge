module

public import Proofs.vertex_decomposition_bound
public import Proofs.galois_field_decomposition
public import Proofs.diophantine_approximation_bounds_3
public import Proofs.eigenvalue_count_regulator_bounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_approximation_bound_vertex_modification_approximation_bound (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → quotient_valid_sections L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : product_finite_type → vec_mod_q E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ → f a τ i ≠ 0 →
      is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * F) q → uniform_random_variable X →
      inner_product_form (E.S.residual_map (E.ℛ.sieve_map_definition (E.weighted_step_function (E.single_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F
                          (E.galois_action_shift (τ, i)))) q X))
        (E.S.residual_map (E.ℛ.sieve_map_definition (E.weighted_step_function (modify_at_vertex E (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F (E.galois_action_shift (τ, i)))) q X)) ≤
        (E.Z ^ k)⁻¹ := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := spectral_character_approximation.main_structure_spectral_character_approximation.matrix_constrained_approximation_bound hH 0 k
  refine ⟨c₁, fun E hE ι _ _ f n m F Λ q _ X a τ i hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4 h_domain hX => ?_⟩
  obtain ⟨-, h_height_bound_17, h_ring, -, -, decomp_divisibility, h_cast_le, h_derivative, hdR, hap, h_sum_bound_15, h_val_le_one, h_decomp_bound_3⟩ := decomposition_bound_and_divisibility E hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4
  have hS : E.good_norm_condition m F q := E.double_F_counting_implies_F_counting h_domain
  have hm1 : 1 ≤ m := hI.n_at_least_one.trans hI.n_le_m
  have left_kernel_of_one_minus_eps : E.family_independence (fun _ : Option Empty => X) := by
    unfold main_structure_spectral_character_approximation.family_independence
    exact entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map hX (Equiv.funUnique (Option Empty) _).symm
  have hpr : ∀ j : Option Empty, probability_x (fun ω => E.lift_to_power F ((fun _ : Option Empty => X) j) ω ≠
      E.matrix_transformed_family 1 F (fun _ : Option Empty => X) j ω) ≤ E.sc.τ / 16 := by
    intro j
    have e : ∀ ω, E.matrix_transformed_family 1 F (fun _ : Option Empty => X) j ω = E.lift_to_power F X ω := by
      intro ω
      have hj : j = default := Subsingleton.elim j default
      subst hj
      simp only [main_structure_spectral_character_approximation.matrix_transformed_family]
      rw [Fintype.sum_unique, Matrix.one_apply_eq, one_smul]
    simp only [e, ne_eq, not_true_eq_false]
    have h0 : probability_x (fun _ : product_finite_type => False) = 0 := by simp [probability_x]
    rw [h0]
    have := E.sc.tau_positive_2
    positivity
  have h := h₁ E hE (μ := Empty) m F (single_embedding_indicator (E.galois_action_shift (τ, i)).1 (E.galois_action_shift (τ, i)).2 F)
    (indicator_on_active_vertices E F (E.galois_action_shift (τ, i)))
    (fun _ => E.weighted_step_function (E.single_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F (E.galois_action_shift (τ, i))))
    (fun _ => E.weighted_step_function (modify_at_vertex E (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F (E.galois_action_shift (τ, i)))) 1 (fun _ => q) (fun _ => q)
    (fun _ => X) (fun _ => X) (Or.inl rfl) (by simp) hm1 hI.m_le_z hI.m_leq_D_n h_derivative hdR hap h_sum_bound_15 h_val_le_one h_decomp_bound_3
    (fun _ => h_height_bound_17) (fun _ => h_ring) (fun _ => decomp_divisibility) (fun _ => h_cast_le) (fun _ => hS) (fun _ => hS) left_kernel_of_one_minus_eps left_kernel_of_one_minus_eps hpr
  simpa [main_structure_spectral_character_approximation.product_construction_diophantine_approximation_main_10, Finset.univ_unique, finprod_singleton] using h

end spectral_character_approximation.main_structure_spectral_character_approximation.vertex_modification_approximation_bound

end
