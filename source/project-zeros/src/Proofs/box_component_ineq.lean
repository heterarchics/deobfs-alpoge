module
public import Proofs.sieve_integral_inequality
public import Proofs.approximation_transfer_bound
public import Proofs.pair_cone_evaluation_properties
public import Proofs.cone_construction_properties
public import Proofs.norm_transfer_embedding
public import Proofs.group_action_independence
public import Proofs.good_regime_eventual_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.box_component_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Cone entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations spectral_character_approximation.global_zeta_properties spectral_character_approximation.canonical_submodule_pair additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding

variable {Pl h_pl_type σ : Type} [Fintype Pl] [Fintype h_pl_type] [Fintype σ] [DecidableEq σ]

open Classical in
theorem spectral_bound_with_error_terms (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (e : root_continuity_and_factorization Pl h_pl_type σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, decreasing_truncated_sequence_prop n (st α)) (h_swap_eq_sum : st_monotone_gap_condition e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_card_bound_8 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → product_finite_type → ZMod ((P : ℕ) ^ n)) (hE : uniform_random_variable fun o α => E α o)
    {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_lo_bound_2 : (σ' : ℝ) ≤ lo)
    (neg_twice_imag_part : Fin k → (w.A.res P).M.F) {t δ₁ variance_bound_structured_weight_definitions : ℝ} (ht : 0 ≤ t)
    (hxr : ∀ v, ∃ exists_derivative_operator : (w.core P).W'.M.F, exists_coloring_stabilizer_probabilistic_independence_bounds_3 exists_derivative_operator ∧
      dist (neg_twice_imag_part v) ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ exists_derivative_operator)) ≤ t)
    (hnx : ∀ v, norm_from_origin (neg_twice_imag_part v) ≤ variance_bound_structured_weight_definitions) (s : ℤ) (yr : (w.A.res P).M.F)
    (hyr : dist yr ((w.core P).core_morphism_map (span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ t)
    (int_vec_to_real_vec_bounded_lattice_approximation : Fin k → (w.A.res P).M.F) (hzr : ∀ v, dist (int_vec_to_real_vec_bounded_lattice_approximation v) (σ' • neg_twice_imag_part v) ≤ δ₁)
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hsize : 8 * √(n : ℝ) * (k * (σ' * (variance_bound_structured_weight_definitions + t))) ≤ (P : ℕ)) :
    ∀ z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F, (∀ v, z (int_to_onepoint_embedding P ν v) = int_vec_to_real_vec_bounded_lattice_approximation v) →
      k * σ' * sum_st_diagonal n st - sum_st_difference_up_lo e n st - 2 * Fintype.card Pl -
          (k * (δ₁ + σ' * t) * norm_from_origin yr + t * (k * (σ' * (variance_bound_structured_weight_definitions + t)))) ≤
        inner_product_form (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (int_to_onepoint_embedding P ν)) z ((s : algebraic_closure_zmod P) : OnePoint (algebraic_closure_zmod P))) yr := by
  intro z hz
  choose exists_derivative_operator h_u_distinct hd using hxr
  set nested_bool_fin_sum_type : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x => span_of_finset_pairwise Finset.univ (Sum.elim
    (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) x)
    (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) with hBt
  set C : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hC
  let zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F := fun x =>
    if h : ∃ v, (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = x then σ' • (nested_bool_fin_sum_type x ⊞₂ exists_derivative_operator h.choose) else 0
  have coeff_complex_height_bound : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
      σ' • (nested_bool_fin_sum_type (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ exists_derivative_operator v) := by
    intro v
    have h : ∃ v', (((ν v' : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) =
        (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := ⟨v, rfl⟩
    have boolean_component_weight : h.choose = v := hinj (OnePoint.coe_injective h.choose_spec)
    simp only [zc, dif_pos h, boolean_component_weight]
  have weak_diff_bound : ∀ α, uniform_random_variable (E α) := fun α =>
    hE.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) α) fun x => ⟨fun _ => x, rfl⟩)
  have kernel_nonzero_2 : ∀ π, e.up π ≠ e.lo π := by
    intro π h
    have := e.injective h
    simp at this
  have h_cover_result : ∀ π, uniform_random_variable (shifted_pair (E (e.up π)) (E (e.lo π))) := by
    intro π
    refine hE.comp (surjective_add_hom_is_measurable ((Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.up π)).prod
      (Pi.evalAddMonoidHom (fun _ : σ => ZMod ((P : ℕ) ^ n)) (e.lo π))) fun x => ?_)
    refine ⟨fun α => if α = e.up π then x.1 else x.2, ?_⟩
    simp [(kernel_nonzero_2 π).symm]
  have reverse_direction : ∀ v, zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = span_of_finset_pairwise Finset.univ (Sum.elim
        (fun π => cone_construction_cone_evaluation_decomposition_2 (w.sys P h_card_bound_8) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => mollifier_function_construction (w.sys P h_card_bound_8) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ σ' • exists_derivative_operator v := by
    intro v
    rw [coeff_complex_height_bound v, normed_smul_metric_space.smul_dist_add, hBt, entropy_decomposition_determinant.probabilistic_independence_bounds.scalar_mul_sum_commutes]
    congr 2
    funext j
    rcases j with π | i
    · exact (additive_combinatorics_sieve.Cone.step_function_structure_matrix_step_filtration_foundations.cone_map_smul (w.sys P h_card_bound_8) (hst _) (hst _) σ' (h_cover_result π) _).symm
    · exact (cone_construction_smul (w.sys P h_card_bound_8) (hst _) σ' (weak_diff_bound _)).symm
  have hIP : ∀ v, exists_coloring_stabilizer_probabilistic_independence_bounds_3 (σ' • exists_derivative_operator v) := by
    intro v
    obtain ⟨I, hI⟩ := h_u_distinct v
    exact ⟨I, weighted_triple_approximation.scalar_mul_preserves_vanishing hI σ'⟩
  have extended_node_to_base : ∀ v, norm_from_origin (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ σ' * (variance_bound_structured_weight_definitions + t) := by
    intro v
    rw [coeff_complex_height_bound v, normed_smul_metric_space.norm_smul_nnreal]
    have h1 := filtration_data_field_galois_approximation.norm_triangle_ineq_norm_group_action_properties ((w.core P).core_morphism_map
      (nested_bool_fin_sum_type (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ exists_derivative_operator v)) (neg_twice_imag_part v)
    rw [((w.core P).embedding_preserves_gram_and_norm (nested_bool_fin_sum_type (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ exists_derivative_operator v)
      (nested_bool_fin_sum_type (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ exists_derivative_operator v)).2, dist_comm] at h1
    have h2 : norm_from_origin (nested_bool_fin_sum_type (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ exists_derivative_operator v) ≤ variance_bound_structured_weight_definitions + t := by
      have := hd v
      linarith [hnx v]
    exact mul_le_mul_of_nonneg_left h2 σ'.2
  have hsum : ∑ x ∈ C, norm_from_origin (zc x) ≤ k * (σ' * (variance_bound_structured_weight_definitions + t)) := by
    rw [hC, Finset.sum_image (fun a _ b _ h => hinj (OnePoint.coe_injective h))]
    calc ∑ v, norm_from_origin (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        ≤ ∑ _v : Fin k, (σ' : ℝ) * (variance_bound_structured_weight_definitions + t) := Finset.sum_le_sum fun v _ => extended_node_to_base v
      _ = k * (σ' * (variance_bound_structured_weight_definitions + t)) := by simp
  have h_total_degree : 8 * √(n : ℝ) * norm_from_origin (fibonacci_map_zmod_p (P : ℕ) C zc (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ) := by
    refine le_trans ?_ hsize
    exact mul_le_mul_of_nonneg_left ((norm_subadditivity_norm_transfer_and_onepoint_embedding C zc _).trans hsum) (by positivity)
  have key := sieve_main_inequality_box_component_bounds w e st n hst h_swap_eq_sum hle hsupp hlo hlh hhi hs1 P h_card_bound_8 hLp E hE ν hinj σ' h_lo_bound_2 zc
    (fun v => ⟨σ' • exists_derivative_operator v, hIP v, reverse_direction v⟩) s hp h_total_degree
  set δ : ℝ := max (δ₁ + σ' * t) 0 with h_det_eq_6
  have h_delta_nonneg_3 : 0 ≤ δ := le_max_right _ _
  have h_extra_34 : ∀ v, dist (z (int_to_onepoint_embedding P ν v)) ((w.core P).core_morphism_map (zc (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) ≤ δ := by
    intro v
    rw [hz v, coeff_complex_height_bound v, Core.nnonneg_smul]
    refine le_trans ?_ (le_max_left _ _)
    calc dist (int_vec_to_real_vec_bounded_lattice_approximation v) (σ' • (w.core P).core_morphism_map (nested_bool_fin_sum_type (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ exists_derivative_operator v))
        ≤ dist (int_vec_to_real_vec_bounded_lattice_approximation v) (σ' • neg_twice_imag_part v) + dist (σ' • neg_twice_imag_part v)
            (σ' • (w.core P).core_morphism_map (nested_bool_fin_sum_type (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ⊞₂ exists_derivative_operator v)) :=
          dist_triangle _ _ _
      _ ≤ δ₁ + σ' * t := by
          rw [normed_smul_metric_space.dist_smul_nnreal]
          exact add_le_add (hzr v) (mul_le_mul_of_nonneg_left (hd v) σ'.2)
  have log_bound_8 := lower_bound_via_approximation_transfer w P ν s zc _ key z h_delta_nonneg_3 h_extra_34 yr hyr
  have h_k_delta_bound : (k : ℝ) * δ * norm_from_origin yr ≤ k * (δ₁ + σ' * t) * norm_from_origin yr := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have h0 : 0 ≤ δ₁ := dist_nonneg.trans (hzr ⟨0, hk⟩)
      rw [h_det_eq_6, max_eq_left (by positivity)]
  have ht' : t * ∑ x ∈ C, norm_from_origin (zc x) ≤ t * (k * (σ' * (variance_bound_structured_weight_definitions + t))) := mul_le_mul_of_nonneg_left hsum ht
  linarith

end spectral_character_approximation.box_component_bounds
