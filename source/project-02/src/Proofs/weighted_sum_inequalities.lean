module
public import Proofs.valuation_height_inequalities
public import Proofs.schwarz_lemma_weight_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.geometric_height_bound_statements
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties proper_integral_group_object_etale_derivations_galois_spectrum

namespace schwarz_lemma_height_bounds
open bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds

section Sum
variable {F : Type} [Field F] [NumberField F]

open Classical in
def modified_weighted_sum_function {ι : Type} (κ : ι → F) (φ : F) (c : valuation_subring_data_reduced_basis_valuation F → ι) (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (x : T → ℝ) (R : ℕ+)
    (w : valuation_subring_data_reduced_basis_valuation F) : ℝ :=
  germ_weight_function κ φ c T (fun _ => 1) R w + if hw : w ∈ T then x ⟨w, hw⟩ else 0

theorem modified_weighted_sum_identity (hPL : main_hypotheses_bundle_main_approximation_theorem) {ι : Type} [Finite ι] (κ : ι → F) (hκ : ∀ i, κ i ≠ 0) (φ : F) (hφ : φ ≠ 0)
    (c : valuation_subring_data_reduced_basis_valuation F → ι) (T : Finset (valuation_subring_data_reduced_basis_valuation F)) (x : T → ℝ) (R : ℕ+) :
    (modified_weighted_sum_function κ φ c T x R).support.Finite ∧ ∑ᶠ w, modified_weighted_sum_function κ φ c T x R w =
      (∑ᶠ w : valuation_subring_data_reduced_basis_valuation F, -Real.log (w.norm (κ (c w)))) + ∑ w : T, (x w - w.1.cone_height) -
        2 * finrank ℚ F * Real.log (R : ℕ) := by
  classical
  obtain ⟨hfin, hsum⟩ := germ_weight_sum_decomposition hPL κ hκ φ hφ c T (fun _ => 1) (fun _ => one_ne_zero) R
  set X : valuation_subring_data_reduced_basis_valuation F → ℝ := fun w => if hw : w ∈ T then x ⟨w, hw⟩ else 0 with hX
  have vanishing_outside_t : ∀ w, w ∉ T → X w = 0 := fun w hw => by simp only [hX, hw, ↓reduceDIte]
  have h_last_mul_zero : X.support.Finite := T.finite_toSet.subset fun w hw => by
    by_contra hT
    exact hw (vanishing_outside_t w (Finset.mem_coe.not.mp hT))
  have hXs : ∑ᶠ w, X w = ∑ w : T, x w := by
    rw [finsum_eq_sum_of_support_subset X (s := T) fun w hw => by
      by_contra hT
      exact hw (vanishing_outside_t w (Finset.mem_coe.not.mp hT)), ← Finset.sum_coe_sort T X]
    exact Finset.sum_congr rfl fun w _ => by simp only [hX, w.2, ↓reduceDIte]
  have heq : modified_weighted_sum_function κ φ c T x R = fun w => germ_weight_function κ φ c T (fun _ => 1) R w + X w := by
    funext w
    simp only [modified_weighted_sum_function, hX]
  refine ⟨heq ▸ (hfin.union h_last_mul_zero).subset (Function.support_add _ _), ?_⟩
  rw [heq, finsum_add_distrib hfin h_last_mul_zero, hsum, hXs]
  simp only [norm_one_is_one hPL, Real.log_one, neg_zero, zero_sub, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  ring

end Sum

private theorem real_inequality_rearrangement {A C L L' J B B' c N : ℝ} (h : A - C * L + L' ≤ J + B) (hc : c ≤ N)
    (hB : 0 ≤ B') : A - N - B + (-C * L + L') ≤ J - c + B' := by
  linarith

private theorem real_inequality_trivial_bound {X J B B' c : ℝ} (h : X ≤ J - c + B) (hB : 0 ≤ B') :
    X - 0 - B + 0 ≤ J - c + B' := by
  linarith

private theorem real_inequality_sum_bound {S A B C Y E₀ D presentation_data_pade_approximation_main : ℝ} (hS : S = A + B - C) (quadratic_form_decomp : S ≤ Y + (E₀ + D))
    (hE : E₀ + (D + C) ≤ presentation_data_pade_approximation_main) : A + B ≤ Y + presentation_data_pade_approximation_main := by
  linarith

theorem cone_bound_transfer_height_valuation_inequalities (hPL : main_hypotheses_bundle_main_approximation_theorem) (h_intro_var2 : dual_basis_prop) (k_div_r_nonneg : module_rank_equals_dimension)
    (hFE : derivations_injective_exterior_pairing_kahler_differential_scheme_theory_2) (hCF : form_wedge_decomposition) (h_transpose_commute : geometric_valuation_bound_statement) {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G)
    (hS : has_nat_size.entropy_admissibility G) (all_evals_vanish : ranked_field_data G) (hBC : simplified_dichotomy G) (shift_span_pair_third : pair_height_bound_statement_geometric_height_bound_statements G)
    (u_ne_zero_2 : lower_bound_with_archimedean_correction G) (sum_nonneg_3 : germ_sum_height_bound G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ} (formally_smooth_4 : schmidt_subspace_theorem_scheme e err)
    {E : ℕ → ℕ → ℕ} {continuous_derivation_structure : ℕ → ℕ → ℝ → ℝ} (hE : ∀ g d, G (combined_bound_expr G e g d) ≤ E g d)
    (intro_hypothesis_10 : ∀ g d (L : ℝ), 0 ≤ L → err (scaled_triple_iterate G g) d L +
      (d * G (triple_iterate_succ G g) + 2 * d * Real.log (G (triple_iterate_succ G g)).factorial) ≤ continuous_derivation_structure g d L) :
    generalized_height_inequality_with_error E continuous_derivation_structure := by
  intro g k _ _ V q s 𝒜 K A φ κ a m σ h𝒜 hK hφ hκ hA hm hσ ha F _ _ _ P hP
  have cone_satisfaction := monotone_growth_bound hG
  obtain ⟨h1, h_iterated_bound_8, hpos, seq_bound, hab, e2_intertwining, h_final_9⟩ := tower_inequalities hG e g (finrank ℚ F)
  have h_cond := cone_satisfaction (combined_bound_expr G e g (finrank ℚ F))
  have h_eval_factorization := hE g (finrank ℚ F)
  have wronskian_valuation_bounds := cone_satisfaction (triple_iterate_succ G g)
  have hgg := cone_satisfaction g
  have one_le_g_g : G g ≤ triple_iterate_succ G g :=
    (hG.1 (Nat.le_of_succ_le hgg)).trans ((hG.1 (hG.1 (Nat.le_of_succ_le hgg))).trans h_iterated_bound_8)
  have hqs : q + s ≤ g := h𝒜.1
  have hU : ∀ i, ∃ x, x ∈ (𝒜.U i).1 := fun i => ⟨P.pt, hP i⟩
  obtain ⟨z, element_in_b, hgen⟩ := all_evals_vanish k V q s 𝒜 F P (hP 0)
  rcases hgen (combined_bound_expr G e g (finrank ℚ F)) (size_monotone_inductive_step_arithmetic (by omega) h𝒜) with hx | hz
  · exact Or.inl (eval_vanishes_monotone h_eval_factorization hx)
  have h_z_pow_mem : ∀ b ≤ combined_bound_expr G e g (finrank ℚ F), exponent_bound_membership b 𝒜.τ z := fun b hb =>
    condition_antitone_in_exponent hb hz
  rcases hBC g k V q s 𝒜 h𝒜 F P hP with hx | h_w_lt_one
  · exact Or.inl (eval_vanishes_monotone (by omega) hx)
  obtain ⟨shift_deriv, homogeneous_poly_deriv_at_zero⟩ := (h_intro_var2 k V 𝒜.τ 𝒜.independent).2
  have hxc := x_composed_with_index_shift_equals_tau 𝒜 shift_deriv
  have h_bounded_dependence_38 : ∀ b f, bounded_dependence_with_constant b 𝒜.τ f → bounded_dependence_with_constant b ((construct_pair_from_basis 𝒜 shift_deriv).x ∘ index_shift_succ_schwarz_lemma_height_bounds 𝒜) f := by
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
  rcases sum_nonneg_3 (triple_iterate_succ G g) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜) (q + 1) s m 𝒜.t a σ
      (degree_bound_from_schwarz_lemma_height_bounds h𝒜 h1 shift_deriv) (by omega) hA.1 (by omega)
      (fun i j => h_bounded_dependence_38 _ _ <| evaluation_divisibility_monotone (by omega) (h𝒜.2 i j))
      (fun i => ⟨nonzero_on_dense_open (hU i) (ha i).1,
        h_bounded_dependence_38 _ _ <| evaluation_divisibility_monotone (by omega) (ha i).2⟩)
      (fun l => h_bounded_dependence_38 _ _ <| evaluation_divisibility_monotone (by omega) (hσ l)) hA.2.1
      (algebraic_independent_ratios hA)
      (fun i O hO l => sigma_times_power_in_valuation_subring hA 𝒜 (ha i).1 O hO l) F z
      (hxg _ (h_z_pow_mem _ h_final_9)) with hx | h_log_height_sum
  · exact Or.inl (eval_vanishes_monotone (by omega) (hxe _ hx))
  rcases formally_smooth_4 (scaled_triple_iterate G g) (construct_pair_from_basis 𝒜 shift_deriv) (index_shift_succ_schwarz_lemma_height_bounds 𝒜)
      (degree_bound_from_schwarz_lemma_height_bounds h𝒜 (by omega) shift_deriv) (dual_basis_property_schwarz_lemma_height_bounds 𝒜 shift_deriv homogeneous_poly_deriv_at_zero) F z
      (hxg _ (h_z_pow_mem _ e2_intertwining))
      with hx | hsum
  · exact Or.inl (eval_vanishes_monotone (by omega) (hxe _ hx))
  right
  intro c T Y W discriminant_coeff h j hc hD
  rw [← element_in_b]
  have hb : ∀ (w : valuation_subring_data_reduced_basis_valuation F) j, w.norm (z.val (𝒜.t (c w) j)) ≤
      w.bound (nat_factorial (triple_iterate_succ G g)) := by
    intro w j
    rw [element_in_b]
    exact (h_w_lt_one w (c w) (hc w) j).trans (bound_monotone_in_exponent_schwarz_lemma_height_bounds hPL w one_le_g_g)
  have witness_exists_4 : exponent_bound_membership (G g) 𝒜.τ z := h_z_pow_mem _ (by omega)
  have h_nonneg_expression : ∀ i, z.val (κ i) ≠ 0 := fun i =>
    (ring_hom_invertible_nonzero hG hS 𝒜.independent witness_exists_4 (hκ i).2 (nonzero_on_dense_open (hU i) (hκ i).1)).2.2.2
  have phi_bound : φ ≠ 0 := by
    rintro rfl
    exact hK.1 (zero_smul _ _)
  have h_phi_prop_3 : z.val φ ≠ 0 := (ring_hom_invertible_nonzero hG hS 𝒜.independent witness_exists_4 hφ phi_bound).2.2.2
  set x : T → ℝ := fun w => -(discriminant_coeff w : ℝ) * Real.log (⨆ i, w.1.norm (z.val (h w i))) +
    Real.log (⨆ i, w.1.norm (z.val (j w i))) with h_x_def
  obtain ⟨hfin, h_f_property_5⟩ := modified_weighted_sum_identity hPL (fun i => z.val (κ i)) h_nonneg_expression (z.val φ) h_phi_prop_3 c T x
    (nat_factorial (G (triple_iterate_succ G g)))
  have h_closed_bound := hPL F
  have h_log_nonneg_18 : ∀ (w : valuation_subring_data_reduced_basis_valuation F) N, 0 ≤ Real.log (w.bound N) := fun w N =>
    Real.log_nonneg (h_closed_bound.2.1 w N 1).1
  have h_correction_bound : ∀ (w : valuation_subring_data_reduced_basis_valuation F) {ι : Type} (u : ι → F), cone_relative_height w u ≤ w.cone_height := by
    intro w ι u
    unfold cone_relative_height
    split
    · exact le_rfl
    · exact (h_closed_bound.2.1 w 1 1).2.2.1
  have key := hsum (modified_weighted_sum_function (fun i => z.val (κ i)) (z.val φ) c T x (nat_factorial (G (triple_iterate_succ G g)))) hfin
    (fun w => by
      by_cases hw : w ∈ T
      · have h_denominator_bound := hD ⟨w, hw⟩
        obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ := main_height_inequality_height_valuation_inequalities hPL h_transpose_commute hG hS shift_span_pair_third 𝒜 h𝒜 shift_deriv homogeneous_poly_deriv_at_zero hK hφ (hκ (c w))
          (hU (c w)) h_denominator_bound.1 h_denominator_bound.2.1 h_denominator_bound.2.2.1 h_denominator_bound.2.2.2.1 h_denominator_bound.2.2.2.2 z (h_z_pow_mem _ h_final_9) w (hb w)
        refine ⟨u, fun i => h_bounded_dependence_38 _ _ <| evaluation_divisibility_monotone (by omega) (hu i), left_kernel_of_one_minus_eps, ?_⟩
        simp only [modified_weighted_sum_function, germ_weight_function, hw, ↓reduceDIte, ↓reduceIte, mul_one, h_x_def]
        exact real_inequality_rearrangement hle (h_correction_bound w _) (h_log_nonneg_18 w _)
      · obtain ⟨u, hu, left_kernel_of_one_minus_eps, hle⟩ := schwarz_lemma_main_bound k_div_r_nonneg hFE hCF hG hS u_ne_zero_2 𝒜 h𝒜 shift_deriv homogeneous_poly_deriv_at_zero hK hφ
          (hκ (c w)) (hU (c w)) z (h_z_pow_mem _ h_final_9) w (hb w)
        refine ⟨u, fun i => h_bounded_dependence_38 _ _ <| evaluation_divisibility_monotone (by omega) (hu i), left_kernel_of_one_minus_eps, ?_⟩
        simp only [modified_weighted_sum_function, germ_weight_function, hw, ↓reduceDIte, ↓reduceIte, mul_one]
        exact real_inequality_trivial_bound hle (h_log_nonneg_18 w _))
  have h_alg_indep_apply : 0 ≤ logHeight (z.val ∘ (construct_pair_from_basis 𝒜 shift_deriv).x) := by
    refine bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds.log_height_nonneg_schwarz_lemma_height_bounds hPL _ 0 ?_
    change z.val ((construct_pair_from_basis 𝒜 shift_deriv).x 0) = 1
    rw [(construct_pair_from_basis 𝒜 shift_deriv).x_zero]
    simp only [bounded_height_framework.V.pointed_stalk_hom.val]
    split
    · exact map_one z.φ
    · exact absurd (one_mem _) ‹_›
  have h_minkowski_growth := real_inequality_transfer_schwarz_lemma_height_bounds h_alg_indep_apply hpos hab (h_log_height_sum c hb) key
  have hL : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have h_applied_15 := intro_hypothesis_10 g (finrank ℚ F) _ hL
  have hR : (((nat_factorial (G (triple_iterate_succ G g)) : ℕ+) : ℕ) : ℝ) = ((G (triple_iterate_succ G g)).factorial : ℝ) :=
    rfl
  rw [hR] at h_f_property_5
  exact real_inequality_sum_bound h_f_property_5 h_minkowski_growth h_applied_15

end schwarz_lemma_height_bounds

theorem lift_preserves_conjunction_instance : schwarz_lemma_height_bounds := by
  intro hPL h_intro_var2 k_div_r_nonneg hFE hCF h_transpose_commute G G' hL hS all_evals_vanish hBC shift_span_pair_third u_ne_zero_2 sum_nonneg_3
  exact ⟨fun formally_smooth_4 => schwarz_lemma_height_bounds.cone_bound_transfer_height_valuation_inequalities hPL h_intro_var2 k_div_r_nonneg hFE hCF h_transpose_commute hL.1 hS all_evals_vanish hBC shift_span_pair_third u_ne_zero_2 sum_nonneg_3
      formally_smooth_4 (fun g d => (bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds.lift_bound_with_log_factorial hL g d).1)
      (fun g d L l_pos => (bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds.lift_bound_with_log_factorial hL g d).2 L l_pos),
    fun formally_smooth_4 => schwarz_lemma_height_bounds.cone_bound_transfer_height_valuation_inequalities hPL h_intro_var2 k_div_r_nonneg hFE hCF h_transpose_commute hL.1 hS all_evals_vanish hBC shift_span_pair_third u_ne_zero_2 sum_nonneg_3
      formally_smooth_4 (fun g d => (bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds.lift_growth_estimates_d1 hL g d).1)
      (fun g d L l_pos => (bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds.lift_growth_estimates_d1 hL g d).2 L l_pos)⟩

end bounded_height_framework.distance_completeness.geometric_height_bound_statements
