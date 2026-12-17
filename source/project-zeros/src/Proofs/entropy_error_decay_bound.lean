module

public import Proofs.iterated_sequence_build
public import Proofs.galois_field_decomposition
public import Proofs.sieve_inequality_estimate
public import Proofs.exponential_threshold_sequence_2
public import Proofs.weighted_sum_approximation_bound
public import Proofs.approximation_error_bound_9

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem beta_Z_power_decay (E : main_structure_spectral_character_approximation L) (k : ℕ) : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have one_point_weighted_sum_probabilistic_independence_bounds : (100 : ℝ) ≤ E.Z := E.lower_bound_z
  have h_set_eq_2 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h3 : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 h_set_eq_2.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hβ : 0 ≤ E.g.β := E.g.beta_pos_x.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

theorem main_inequality_under_hypothesis (hH : field_galois_approximation.uniform_nonempty_property L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → quotient_valid_sections L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : product_finite_type → vec_mod_q E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.good_family_conditions_diophantine_approximation_main_10 f n m F Λ → f a τ i ≠ 0 →
      is_admissible_packing E.w E.sc m q → E.size_condition_diophantine_approximation_main_10_3 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → uniform_random_variable X →
      E.eta_times_n1_minus_one * ∑ j ∈ Finset.range (f a τ i), E.build_scaled_sequence (sum_family f) (E.galois_action_shift (τ, i)) (E.reverse_step_index i) j -
          (Real.sqrt E.N₁)⁻¹ * norm_from_origin (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i (f a τ i))) q X) *
            norm_from_origin (E.weighted_sum_motive (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) F X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.sieve_map_definition (E.mk_word (single_embedding_indicator τ i (f a τ i))) q X)
          (E.S.base_point (E.A • E.ℛ.sieve_map_definition (E.weighted_step_function (E.multi_pair_truncation (E.build_sequence_diophantine_approximation_main_10 (sum_family f)) F)) q X)) := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := main_approximation_bounds.main_sum_bound_main_approximation_bounds hH (k + 2)
  obtain ⟨c₂, h₂⟩ := multilinear_component_sum hH (k + 2)
  obtain ⟨c₃, h₃⟩ := main_approximation_bounds.approximation_error_bound_main_approximation_bounds hH (k + 2)
  refine ⟨max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ f n m F Λ q _ X a τ i hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4 h_domain h_upsilon_sq_bound hX => ?_⟩
  have h_approx_condition : E.valid_encoding_structure_conditional_midpoint_protocol c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_prob_indep_bound_5 : E.valid_encoding_structure_conditional_midpoint_protocol c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have w_unipotent : E.valid_encoding_structure_conditional_midpoint_protocol c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc1 : 1 ≤ max (max c₁ c₂) (max c₃ 1) := le_trans (le_max_right _ _) (le_max_right _ _)
  have index_lt_bound : i + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup := hI.alg_closure_degree_bound a τ i bilinear_form_add_left_pointwise_product_bilinear_shift
  have h_dim_extension : i < E.alg_closure_zmod_p_unitary_approximation_setup := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_dim_extension⟩
  have hV : E.galois_action_shift (τ, i) ∈ E.product_of_G := by
    unfold product_of_G
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, sum_family f τ' j ≠ 0 → j + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup := by
    intro τ' j h
    unfold sum_family at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.alg_closure_degree_bound b τ' j hb
  have wronskian_vanishing_membership : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have jac_det_field : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.lower_bound_z
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) (max c₃ 1) := le_self_pow₀ jac_det_field (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have in_tsch_eval : f a τ i ≤ F := by
    calc f a τ i ≤ sum_family f τ i := Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
      _ ≤ E.fiber_sum (sum_family f) (E.galois_action_shift (τ, i)) := by
          unfold fiber_sum
          have exponential_inverse_for_level_two : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.alg_closure_zmod_p_unitary_approximation_setup).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.galois_action_shift x = E.galois_action_shift (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sum_family f x.1 x.2)
            (fun _ _ => Nat.zero_le _) exponential_inverse_for_level_two
      _ ≤ F := hI.flat_sum_bounded_by_M _
  have hm1 : 1 ≤ m := hI.n_at_least_one.trans hI.n_le_m
  have e₁ := h₁ E h_approx_condition f n m F Λ q X a τ i hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4 h_domain h_upsilon_sq_bound hX
  have e₂ := h₂ E h_prob_indep_bound_5 m F q (E.build_sequence_diophantine_approximation_main_10 (sum_family f) (E.galois_action_shift (τ, i))) τ i (f a τ i) X hm1 hI.h_f_le_m
    hI.m_le_z hI.m_leq_D_n (E.antitone_and_nonneg (sum_family f) hV).1
    (fun j => (E.sum_bound_by_f_times_Lambda hI hV j).trans hI.h_field_bound_2)
    (fun j hj => E.value_zero_beyond_threshold (sum_family f) hV ((hI.flat_sum_bounded_by_M _).trans hj))
    (fun j _ => (E.consecutive_difference_bound (sum_family f) hf wronskian_vanishing_membership hV j).1)
    (fun j => (E.consecutive_difference_bound (sum_family f) hf wronskian_vanishing_membership hV j).2) index_lt_bound in_tsch_eval h_sieve_bound_4 h_domain h_upsilon_sq_bound hX
  have e₃ := h₃ E w_unipotent f n m F Λ q X a τ i hI bilinear_form_add_left_pointwise_product_bilinear_shift h_sieve_bound_4 h_domain h_upsilon_sq_bound hX
  have e₄ := beta_Z_power_decay E k
  linarith

end spectral_character_approximation.main_structure_spectral_character_approximation

end
