module
public import Proofs.schwarz_lemma_bounds_2
public import Proofs.algebraic_independent_ratios
public import Proofs.schwarz_lemma_weight_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

private theorem real_inequality_bound_transfer {X J B B' c N : ℝ} (h : X ≤ J + B) (hc : c ≤ N) (hB : 0 ≤ B') :
    X - N - B ≤ J - c + B' := by
  linarith

private theorem real_inequality_bound_transfer_2 {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - B ≤ J - c + B' := by
  linarith

private theorem real_inequality_sum_bound {S A B C Y E₀ D presentation_data_pade_approximation_main : ℝ} (hS : S = A + B - C) (quadratic_form_decomp : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ presentation_data_pade_approximation_main) : A + B ≤ Y + presentation_data_pade_approximation_main := by
  linarith

theorem complexity_bound_main_estimate (hPL : product_formula_axiom) (h_intro_var2 : dual_basis_prop) (k_div_r_nonneg : module_rank_equals_dimension)
    (hFE : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (hCF : form_wedge_decomposition) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G)
    (all_evals_vanish : ranked_field_data G) (hBC : simplified_dichotomy G) (cramer_rule_det : derivation_wronskian_in_arrangement G) (h_analytic_6 : lower_bound_on_determinant_valuation G)
    (u_ne_zero_2 : lower_bound_with_archimedean_correction G) (sum_nonneg_2 : height_bound_via_algebraic_independence_valuation_wronskian_derivation_main G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (formally_smooth_4 : schmidt_subspace_theorem_scheme e err)
    {E : ℕ → ℕ → ℕ} {continuous_derivation_structure : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (combined_bound_expr G e g d) ≤ E g d)
    (intro_hypothesis_8 : ∀ g d (L : ℝ), 0 ≤ L → err (scaled_triple_iterate G g) d L +
      (d * G (triple_iterate_succ G g) + 2 * d * Real.log (G (triple_iterate_succ G g)).factorial) ≤ continuous_derivation_structure g d L) :
    generalized_height_inequality_with_error E continuous_derivation_structure := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have cone_satisfaction := monotone_growth_bound hG
  obtain ⟨h1, h_iterated_bound_4, hpos, seq_bound, hab, e2_intertwining, h_final_5⟩ := helper_function_ordering hG e g (finrank ℚ F)
  have h_cond := cone_satisfaction (combined_bound_expr G e g (finrank ℚ F))
  have h_eval_factorization := hE g (finrank ℚ F)
  have wronskian_valuation_bounds_2 := cone_satisfaction (triple_iterate_succ G g)
  have hgg := cone_satisfaction g
  have one_le_g_g : G g ≤ triple_iterate_succ G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans h_iterated_bound_4)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, element_in_b, hgen⟩ := all_evals_vanish k V q s 𝒜 F P (hP 0)
  rcases hgen (combined_bound_expr G e g (finrank ℚ F)) (structure_degree_bound_monotone (by omega) h𝒜) with hx | hz
  · exact Or.inl (eval_vanishes_monotone h_eval_factorization hx)
  have h_z_pow_mem : ∀ b ≤ combined_bound_expr G e g (finrank ℚ F), exponent_bound_membership b 𝒜.τ z := fun b hb =>
    condition_antitone_in_exponent hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | h_w_lt_one
  · exact Or.inl (eval_vanishes_monotone (by omega) hx)
  obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := (h_intro_var2 k V 𝒜.τ 𝒜.independent).2
  have hxc := x_composed_with_index_shift_equals_tau 𝒜 shift_deriv
  have h_bounded_dependence_36 : ∀ b f, bounded_dependence_with_constant b 𝒜.τ f → bounded_dependence_with_constant b ((construct_pair_from_basis 𝒜 shift_deriv).x ∘ index_shift_succ_schwarz_lemma_height_bounds 𝒜) f := by
    intro b f hf
    rw [hxc]
    exact hf
  have hxg : ∀ b, exponent_bound_membership b 𝒜.τ z → exponent_bound_membership b ((construct_pair_from_basis 𝒜 shift_deriv).x ∘ index_shift_succ_schwarz_lemma_height_bounds 𝒜) z := by
    intro b hb
    rw [hxc]
    exact hb
  have hcomp : z.val ∘ (construct_pair_from_basis 𝒜 shift_deriv).x ∘ index_shift_succ_schwarz_lemma_height_bounds 𝒜 = P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ := by
    funext i
    rw [← element_in_b]
    exact congrArg z.val (congrFun hxc i)
  have hxe : ∀ b, bounded_algebraic_dependence b (z.val ∘ (construct_pair_from_basis 𝒜 shift_deriv).x ∘ index_shift_succ_schwarz_lemma_height_bounds 𝒜) →
      bounded_algebraic_dependence b (P.gen_element_of_index_schanuel_main_existence ∘ 𝒜.τ) := by
    intro b hb
    rw [hcomp] at hb
    exact hb
  rcases sum_nonneg_2 (triple_iterate_succ G g) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) (q + 1) s m 𝒜.t a σ
      (degree_bound_from_schwarz_lemma_height_bounds h𝒜 h1 shift_deriv) (by omega) hA.1 (by omega)
      (fun i j => h_bounded_dependence_36 _ _ <| evaluation_divisibility_monotone (by omega) (h𝒜.2 i j))
      (fun i => ⟨nonvanishing_on_dense (hU i) (ha i).1,
        h_bounded_dependence_36 _ _ <| evaluation_divisibility_monotone (by omega) (ha i).2⟩)
      (fun l => h_bounded_dependence_36 _ _ <| evaluation_divisibility_monotone (by omega) (hσ l)) hA.2.1
      (algebraic_independent_ratios hA)
      (fun i O hO l => sigma_times_power_in_valuation_subring hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (h_z_pow_mem _ h_final_5)) with hx | h_log_height_sum
  · exact Or.inl (eval_vanishes_monotone (by omega) (hxe _ hx))
  rcases formally_smooth_4 (scaled_triple_iterate G g) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜)
      (degree_bound_from_schwarz_lemma_height_bounds h𝒜 (by omega) shift_deriv) (dual_basis_property_schwarz_lemma_height_bounds 𝒜 shift_deriv homogeneous_poly_deriv_at_zero) F z
      (hxg _ (h_z_pow_mem _ e2_intertwining))
      with hx | hsum
  · exact Or.inl (eval_vanishes_monotone (by omega) (hxe _ hx))
  right
  intro c T D h hc hD
  rw [← element_in_b]
  have hb : ∀ (w : theory_with_continuous_lub F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (bound_factorial (triple_iterate_succ G g)) := by
    intro w j
    rw [element_in_b]
    exact (h_w_lt_one w (c w) (hc w) j).trans (bound_monotone_in_exponent_schwarz_lemma_height_bounds hPL w one_le_g_g)
  have witness_exists_5 : exponent_bound_membership (G g) 𝒜.τ z := h_z_pow_mem _ (by omega)
  have h_nonneg_expression : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (valuation_nonzero_on_invertible_pair hG hS 𝒜.independent witness_exists_5 (hκ i).2 (nonvanishing_on_dense (hU i) (hκ i).1)).2.2.2
  have phi_bound : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_phi_prop_3 : z.val φ ≠ 0 := (valuation_nonzero_on_invertible_pair hG hS 𝒜.independent witness_exists_5 hφ phi_bound).2.2.2
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ w : T, z.val (h w) ≠ 0 := fun w =>
    (valuation_nonzero_on_invertible_pair hG hS 𝒜.independent witness_exists_5 (hD w).2.2
      (nonvanishing_on_dense (hU _) (hD w).2.1)).2.2.2
  obtain ⟨hfin, h_f_property_3⟩ := weight_sum_decomposition_schwarz_lemma_height_bounds hPL (fun i => z.val (κ i)) h_nonneg_expression (z.val φ) h_phi_prop_3 c T
    (fun w => z.val (h w)) height_bound_with_discriminant_height_and_lattice_definitions (bound_factorial (G (triple_iterate_succ G g)))
  have h_closed_bound := hPL F
  have h_log_nonneg_16 : ∀ (w : theory_with_continuous_lub F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (h_closed_bound.2.1 w N 1).1
  have h_correction_bound : ∀ (w : theory_with_continuous_lub F) {ι : Type} (u : ι → F), archimedean_correction_term w u ≤ w.place_weight_place_norm_weight_bound := by
    intro w ι u
    unfold archimedean_correction_term
    split
    · exact le_rfl
    · exact (h_closed_bound.2.1 w 1 1).2.2.1
  have key := hsum (local_height_correction_term (fun i => z.val (κ i)) (z.val φ) c T (fun w => z.val (h w))
    (bound_factorial (G (triple_iterate_succ G g)))) hfin (fun w => by
      by_cases hw : w ∈ T
      · obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ := schwarz_lemma_extended_bound hG hS cramer_rule_det h_analytic_6 𝒜 h𝒜 shift_deriv homogeneous_poly_deriv_at_zero hK hφ (hκ (c w))
          (hU (c w)) (hD ⟨w, hw⟩).1 (hD ⟨w, hw⟩).2 z (h_z_pow_mem _ h_final_5) w (hb w)
        refine ⟨u, fun i => h_bounded_dependence_36 _ _ <| evaluation_divisibility_monotone (by omega) (hu i), left_kernel_of_one_minus_eps, ?_⟩
        simp only [local_height_correction_term, hw, ↓reduceDIte, ↓reduceIte]
        exact real_inequality_bound_transfer hle (h_correction_bound w _) (h_log_nonneg_16 w _)
      · obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ := schwarz_lemma_main_bound k_div_r_nonneg hFE hCF hG hS u_ne_zero_2 𝒜 h𝒜 shift_deriv homogeneous_poly_deriv_at_zero hK hφ
          (hκ (c w)) (hU (c w)) z (h_z_pow_mem _ h_final_5) w (hb w)
        refine ⟨u, fun i => h_bounded_dependence_36 _ _ <| evaluation_divisibility_monotone (by omega) (hu i), left_kernel_of_one_minus_eps, ?_⟩
        simp only [local_height_correction_term, hw, ↓reduceDIte, ↓reduceIte, mul_one, sub_zero]
        exact real_inequality_bound_transfer_2 hle (h_log_nonneg_16 w _))
  have h_alg_indep_apply : 0 ≤ logHeight (z.val ∘ (construct_pair_from_basis 𝒜 shift_deriv).x) := by
    refine log_height_nonneg_schwarz_lemma_height_bounds hPL _ 0 ?_
    change z.val ((construct_pair_from_basis 𝒜 shift_deriv).x 0) = 1
    rw [(construct_pair_from_basis 𝒜 shift_deriv).x_zero]
    simp only [bounded_height_framework.V.pointed_stalk_hom.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have h_minkowski_growth := real_inequality_transfer_schwarz_lemma_height_bounds h_alg_indep_apply hpos hab (h_log_height_sum c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_applied_7 := intro_hypothesis_8 g (finrank ℚ F) _ hL
  have hR : (((bound_factorial (G (triple_iterate_succ G g)) : ℕ+) : ℕ) : ℝ) = ((G (triple_iterate_succ G g)).factorial : ℝ) :=
    rfl
  rw [hR] at h_f_property_3
  exact real_inequality_sum_bound h_f_property_3 h_minkowski_growth h_applied_7

end bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
