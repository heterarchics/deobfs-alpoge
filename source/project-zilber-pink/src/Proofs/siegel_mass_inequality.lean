module
public import Proofs.sieve_data_structure
public import Proofs.field_energy_height_bound
import Proofs.field_column_add_transform
import Proofs.field_finset_weight_equality
import Proofs.reduction_mod_prime_power
import Proofs.counting_estimate_valuation
import Proofs.cone_construction_bound
import Proofs.vojta_integral_functional
import Proofs.norm_transfer_gauss_sum
import Proofs.cone_module_rational_approx
import Proofs.bounded_integer_lift

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_ker_projection : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → saturation_set → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

open Classical in
theorem main_inequality_large (hI : sieve_data_structure_field_galois_approximation w ω n T poly_bounded_at h_lo_nonneg τ tau_val ε e₁ R B j scaled_ker_projection b k V cN D) (h3 : 3 * τ ≤ tau_val)
    {P : Nat.Primes} (h_weighted_homog_sum : P ∈ ω.S) (poly_map_2 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n))
    (span_eps_eq_span_h : w.evasion_condition_field_sieve_construction_2 P n τ poly_map_2 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_membership : ∀ v, dist (w.truncated_composition_in_kernel P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
      (update_add_multiple_additive_combinatorics_sieve poly_map_2 (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.gamma_existence_2 P 1 (scaled_ker_projection • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (main_hypothesis_bundle_instance : 1 ≤ t) (ht : t ≤ poly_bounded_at) {Θ : Type} [Fintype Θ] (Z : saturation_set → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : probability_x (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ tau_val / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_is_integral_5 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, measurable_wrt (V (some γ)) Z)
    (E₁ : w.matrix_family_structure (k + 1)) (h_degree_shift_eq : ∀ v : Fin k, E₁.parameterized_level_map v.castSucc = modified_weights ((cN v : ℤ) : 𝓞 L))
    (h_degree_shift_eq_2 : E₁.parameterized_level_map (Fin.last k) = modified_weights (scaled_ker_projection • u)) (h_z_agrees : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.truncated_composition_in_kernel P (E₁.z (Fin.last k))) (t.toNNReal • gamma_condition (w.A.res P) Z) ≤ 3)
    (diag_conjugator_low_eigenvalue : ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ nd : Fin (k + 1) → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E₁.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.truncated_composition_in_kernel P (E₁.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : L × L), p ≠ 0 →
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ p_adic_norm_formula ((E₁.h w.W.mass).box_sum_over_finite_set p) ^ 2 + 1) :
    2 * k * weighted_sum_with_integral n b j scaled_ker_projection A₀ t - error_bound_expression_additive_combinatorics_sieve poly_bounded_at T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      p_adic_norm_formula ((E₁.h w.W.mass).box_sum_over_finite_set (0, 1)) ^ 2 - p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hP : P ∈ w.multiplicative_submultiplicative := hI.hω (Finset.mem_coe.2 h_weighted_homog_sum)
  have hk := hI.hk
  have hT := hI.hT
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have g_nonzero_tau := hI.hτ
  have tau_le_bound := hI.tau_le_bound
  have h_approx_nonneg : 0 ≤ poly_bounded_at := by linarith only [hI.homogeneous_approx_bound]
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  have c_choice_2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have card_aut_eq_card_w : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have h_is_integral_20 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
    rw [Fintype.card_prod]
    push_cast
    rw [card_aut_eq_card_w, mul_comm]
    exact hI.hcard
  have h_support_finite : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_weighted_homog_sum)⟩
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_membership ⟨0, by omega⟩)
  obtain ⟨κ', hκ'⟩ : ∃ κ' : σ₀ ⊕ σ₁ → Θ → 𝓞 L, ∀ γ ∈ A₀, ∀ o, V (some γ) o = κ' γ (Z o) :=
    ⟨fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0, fun γ hγ o => by
      have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
      simp only [dif_pos h]
      exact hA γ hγ _ _ h.choose_spec.symm⟩
  obtain ⟨s, hs, E', h_prop_5, -, -, h_extra_12, h_theta_diff_2, boundary_support_union, h_poly_coeff_nonneg⟩ :=
    main_modification_existence w hP h7 n j scaled_ker_projection b hI.heq hI.hb V poly_map_2 span_eps_eq_span_h u Z κ (τ' := tau_val / 3) hκ A₀ κ' hκ'
  obtain ⟨scaled_partial_sum_probabilistic_independence_bounds_3, h_size_bound_7, scaled_sum_eq_2⟩ : ∃ scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ, ((scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.gamma_existence_2 P 1 (scaled_ker_projection • u) ∧
      probability_x (fun o => linear_combination_mod_pn E' ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
        (some scaled_partial_sum_probabilistic_independence_bounds_3) o ≠ w.gamma_existence_2 P n (scaled_ker_projection • κ (Z o))) ≤ 2 * τ + tau_val / 3 := by
    rcases Nat.eq_zero_or_pos n with quadratic_form_real_part_nonnegativity | hn1
    · subst quadratic_form_real_part_nonnegativity
      refine ⟨((w.gamma_existence_2 P 1 (scaled_ker_projection • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (linear_combination_mod_pn E' ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
            (some (((w.gamma_existence_2 P 1 (scaled_ker_projection • u)).val : ℕ) : ℤ)) o ≠ w.gamma_existence_2 P 0 (scaled_ker_projection • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : probability_x (fun o => linear_combination_mod_pn E' ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) (some (((w.gamma_existence_2 P 1 (scaled_ker_projection • u)).val : ℕ) : ℤ)) o ≠
              w.gamma_existence_2 P 0 (scaled_ker_projection • κ (Z o))) = 0 := by
          unfold probability_x
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [g_nonzero_tau, tau_le_bound]
    · refine ⟨s, ?_, h_theta_diff_2⟩
      rw [← w.reduction_compatible_with_projection hP (j := 1) (n := n) hn1 (scaled_ker_projection • u), ← hs, map_intCast]
  have integrality_under_hasse_derivative_property : ∀ v, ((scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← h_size_bound_7, w.reduction_of_integer_cast hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (scaled_partial_sum_probabilistic_independence_bounds_3 - cN v) (P : ℕ)).1 (by push_cast; rw [h, sub_self])
  set state_type_bounded_approximation_arrays : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_det_nonzero
  have coeff_zero_injective : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : state_type_bounded_approximation_arrays.card = k := by
    rw [h_det_nonzero, Finset.card_image_of_injective _ coeff_zero_injective]
    simp
  have infty_not_in_good_set : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ state_type_bounded_approximation_arrays := by simp [h_det_nonzero]
  have h_one_point_eq : one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3) = ((scaled_partial_sum_probabilistic_independence_bounds_3 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := rfl
  have val_trunc_prod : ∀ v, ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ≠ one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3) := by
    intro v h
    rw [h_one_point_eq] at h
    exact integrality_under_hasse_derivative_property v (OnePoint.coe_injective h).symm
  have h_not_good_data : one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3) ∉ state_type_bounded_approximation_arrays := by
    rw [h_det_nonzero, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact val_trunc_prod v h
  have h_compat : ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) ∉ field_finset_construction A₀ scaled_ker_projection := by simp [field_finset_construction]
  have h_index_j : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) ∉ field_finset_construction A₀ scaled_ker_projection := by simp [field_finset_construction, h_is_integral_5]
  have h_fderiv2_bound : 2 * τ + tau_val / 3 ≤ tau_val := by linarith only [h3]
  have h_weight_membership_2 : ∀ α ∈ field_finset_construction A₀ scaled_ker_projection, probability_x (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.gamma_existence_2 P n (α.2 • κ θ)) fun γ => w.gamma_existence_2 P n (α.2 • κ' γ θ)) α (Z o)) ≤ tau_val := by
    rintro ⟨h_alpha_le_one, h_max_image⟩ hα
    simp only [field_finset_construction, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', h_in_image, rfl, rfl⟩
    · exact (h_poly_coeff_nonneg γ hγ h_max_image).trans tau_le_bound
    · exact (boundary_support_union τ'' h_in_image).trans h_fderiv2_bound
  obtain ⟨hcong, hnorm, -, -⟩ := main_construction_bound_field_valuation_galois (w.sys P h7) b state_type_bounded_approximation_arrays (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)) w.implies_cohomological_bound_hypotheses_3 (by linarith only [hT]) (hI.hn P h_weighted_homog_sum)
    (by simp) h_is_integral_20 hI.hb hI.b_le_approximation h_support_finite hI.hint infty_not_in_good_set (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.sieve_nonzero_cond) (by linarith only [hI.homogeneous_approx_bound]) E' h_prop_5
  set x := cone_construction_additive_combinatorics_sieve (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) with h_x_def
  have power_ineq_hy1 := main_counting_estimate_field_valuation_galois (w.sys P h7) b state_type_bounded_approximation_arrays (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)) w.implies_cohomological_bound_hypotheses_3 (by linarith only [hT]) (hI.hn P h_weighted_homog_sum) (by simp) h_is_integral_20
    hI.hb hI.b_le_approximation h_support_finite hI.hint infty_not_in_good_set (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.sieve_nonzero_cond)
    (le_trans g_nonzero_tau tau_le_bound) hI.h_bound_11 E' h_prop_5 (some scaled_partial_sum_probabilistic_independence_bounds_3) h_not_good_data Z one_point_weighted_sum_probabilistic_independence_bounds hΘ (field_finset_construction A₀ scaled_ker_projection) h_compat h_index_j
    (fun θ => w.gamma_existence_2 P n (scaled_ker_projection • κ θ)) (fun α θ => α.1.elim (w.gamma_existence_2 P n (α.2 • κ θ)) fun γ => w.gamma_existence_2 P n (α.2 • κ' γ θ))
    (scaled_sum_eq_2.trans h_fderiv2_bound) h_weight_membership_2 t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [main_hypothesis_bundle_instance])]; exact ht)
  have specialized_vector := power_ineq_hy1 OnePoint.infty
  rw [hNcard, weight_function_equality_sieve_extension_and_house_invariance w.implies_cohomological_bound_hypotheses_3 b j scaled_ker_projection hI.hb h_support_finite hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [main_hypothesis_bundle_instance] : (0 : ℝ) ≤ t)] at specialized_vector
  have hx0 : p_adic_norm_formula (x 0) ≤ poly_bounded_at * T := by
    have hF : (fun o α => update_add_multiple_additive_combinatorics_sieve E' ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [update_add_multiple_additive_combinatorics_sieve]
    have h1 := Cone.cone_norm_bound (w.sys P h7) hI.hb (ϱ := poly_bounded_at.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_approx_nonneg).2 (hI.b_le_approximation α 0 μ)) h_prop_5
    have h_nonempty_5 : x 0 = Cone.cone_module_from_family (w.sys P h7) n b fun o α => E' α o := by
      rw [h_x_def, cone_construction_additive_combinatorics_sieve, hF]
    rw [h_nonempty_5]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_approx_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ h_approx_nonneg
    have log_witness_bound : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul h_is_integral_20 (hI.hn P h_weighted_homog_sum) log_witness_bound valuation_subring_integral
      _ = T := Real.sqrt_mul_self valuation_subring_integral
  have hxs : ∀ s, p_adic_norm_formula (x s) ≤ poly_bounded_at * T := by
    intro s
    have e : p_adic_norm_formula (x s) = p_adic_norm_formula (x 0) :=
      (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have norm_select_bound : ∀ u, p_adic_norm_formula (one_point_elim_weight x u) ≤ poly_bounded_at * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [one_point_elim_weight, OnePoint.elim_infty]; rw [p_adic_norm_formula, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (algebraic_closure_zmod P) := entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)
  let nd : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let v_mapping : Fin (k + 1) → OnePoint (algebraic_closure_zmod P) := fun v => Fin.lastCases (ρ (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp coeff_zero_injective
  have exists_witness : ∀ v, nd v ≠ ρ (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) := fun v h => val_trunc_prod v (ρ.injective h)
  have h_injective_5 : Function.Injective v_mapping := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [v_mapping, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (exists_witness u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [v_mapping, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (exists_witness u)
      | cast u' => simp only [v_mapping, Fin.lastCases_castSucc] at h; rw [hnd h]
  have hN : Finset.univ.image nd = state_type_bounded_approximation_arrays.map ρ := by
    rw [h_det_nonzero, Finset.map_eq_image, Finset.image_image]
    rfl
  have cone_hypothesis : Finset.univ.image v_mapping = (insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays).map ρ := by
    rw [Finset.map_insert, ← hN]
    ext r
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', v_mapping,
      Fin.lastCases_castSucc, Fin.lastCases_last]
    tauto
  have h_linear_form_apply : ∀ c : ℤ, linear_form_apply_field_galois_approximation (w.ι P hP) (modified_weights ((c : ℤ) : 𝓞 L))
      (matrix_step_filtration_foundations.scaled_y0 (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.scaled_y0, modified_weights]
  have hPK : ((P : ℕ) : algebraic_closure_zmod P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (scaled_ker_projection • u) = ((scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ) : algebraic_closure_zmod P) := by
    rw [w.iota_def P hP, ← w.reduction_congruence_equiv hP 1 (scaled_ker_projection • u), ← h_size_bound_7, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have h_linear_form_zero : linear_form_apply_field_galois_approximation (w.ι P hP) (modified_weights (scaled_ker_projection • u)) (matrix_step_filtration_foundations.scaled_y0 (ρ (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)))) = 0 := by
    simp [ρ, entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.scaled_y0, modified_weights, one_point_zmod_conversion, hι]
  set analytic_functions_and_graded_rings := integer_lift_and_matrix_construction.mk_bounded_matrix w cN D hI.hg hI.hfin (by omega) with bounded_matrix_def
  have h_degree_shift_zero : ∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (analytic_functions_and_graded_rings.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0 := fun v => h_linear_form_apply (cN v)
  have h_div_in_range : ∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E₁.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (v_mapping v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_degree_shift_eq_2]; simp only [v_mapping, Fin.lastCases_last]; exact h_linear_form_zero
    | cast v => rw [h_degree_shift_eq v]; simp only [v_mapping, Fin.lastCases_castSucc]; exact h_linear_form_apply (cN v)
  let g_function_construction : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.truncated_composition_in_kernel P (D.z v)) 0
  have h_fixed_point : ∀ v, g_function_construction (nd v) = w.truncated_composition_in_kernel P (analytic_functions_and_graded_rings.z v) := fun v => hnd.extend_apply _ _ _
  let h_z_mem_e : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := Function.extend v_mapping (fun v => w.truncated_composition_in_kernel P (E₁.z v)) 0
  have h_z_bounded : ∀ v, h_z_mem_e (v_mapping v) = w.truncated_composition_in_kernel P (E₁.z v) := fun v => h_injective_5.extend_apply _ _ _
  have h_zero_at_special : p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 ≤ p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty)) ^ 2 :=
    (large_sieve_inequality_additive_combinatorics_sieve_2 w ω hI.hω analytic_functions_and_graded_rings).1 P hP nd hnd h_degree_shift_zero g_function_construction h_fixed_point (ρ OnePoint.infty) (0, 1) (by simp)
  have ideal_norm_bound := diag_conjugator_low_eigenvalue hP v_mapping h_injective_5 h_div_in_range h_z_mem_e h_z_bounded (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • gamma_condition (w.core P).W' Z with h_adjoin_def_2
  let twist_map : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun r => (w.core P).core_morphism_map (one_point_elim_weight x (Function.invFun ρ r))
  let h_field_map : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun r =>
    (w.core P).core_morphism_map (Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁ (Function.invFun ρ r))
  have h_mono_product_eq : ∀ v, twist_map (nd v) = (w.core P).core_morphism_map (x (cN v)) := by
    intro v
    simp only [twist_map, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).core_morphism_map (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_surj_8 : ∀ v, dist (w.truncated_composition_in_kernel P (D.z v)) (twist_map (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).core_morphism_map (x (cN v)) = w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E' ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.unfold_core w.omega_is_good P h7]
      rfl
    rw [h_mono_product_eq, e, h_extra_12]
    exact h_membership v
  have mono_product_eq : ∀ v, h_field_map (v_mapping v.castSucc) = twist_map (nd v) := by
    intro v
    simp only [h_field_map, twist_map, v_mapping, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (val_trunc_prod v)]
  have hF₁ : (w.core P).core_morphism_map F₁ = t.toNNReal • gamma_condition (w.A.res P) Z := by
    rw [h_adjoin_def_2, Core.nnonneg_smul, Core.localized_construction _ one_point_weighted_sum_probabilistic_independence_bounds.1]
  have d_le_b : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) twist_map (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (g_function_construction (nd v)) (twist_map (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [h_fixed_point]; exact h_surj_8 v
      _ = k * e₁ := by simp
  have h_val_nonneg : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_z_mem_e (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_injective_5 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (h_z_mem_e (v_mapping v.castSucc)) (h_field_map (v_mapping v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [h_z_bounded, mono_product_eq, h_z_agrees]; exact h_surj_8 v
        _ = k * e₁ := by simp
    · rw [h_z_bounded]
      simp only [h_field_map, v_mapping, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have h_left_kernel_8 : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) state_type_bounded_approximation_arrays (one_point_elim_weight x) OnePoint.infty) =
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) twist_map (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : limit_of_frobenius_twists (P : ℕ) (state_type_bounded_approximation_arrays.map ρ) twist_map (ρ OnePoint.infty) = (w.core P).core_morphism_map
        (limit_of_frobenius_twists (P : ℕ) (state_type_bounded_approximation_arrays.map ρ) (fun r => one_point_elim_weight x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      commorphism_preserves_weighted_sum (P : ℕ) (state_type_bounded_approximation_arrays.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).theta_log_map Unit)
    rw [hhom, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
    rfl
  have h_choice_8 : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) (insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays)
      (Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁) OnePoint.infty) =
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty)) := by
    rw [cone_hypothesis]
    have hhom : limit_of_frobenius_twists (P : ℕ) ((insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays).map ρ) h_field_map (ρ OnePoint.infty) =
        (w.core P).core_morphism_map (limit_of_frobenius_twists (P : ℕ) ((insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays).map ρ)
          (fun r => Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      commorphism_preserves_weighted_sum (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).theta_log_map Unit)
    rw [hhom, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
    rfl
  have h_intro_var_36 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ 2 * T := by
    refine (entropy_upper_bound_log_card one_point_weighted_sum_probabilistic_independence_bounds.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have h_mul_le_16 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have norm_origin_bound : p_adic_norm_formula F₁ ≤ t * T := by
    rw [h_adjoin_def_2, norm_smul_nnreal, Real.coe_toNNReal _ (by linarith only [main_hypothesis_bundle_instance])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [main_hypothesis_bundle_instance])
    calc p_adic_norm_formula (gamma_condition (w.core P).W' Z) = √(p_adic_norm_formula (gamma_condition (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
      _ = √(entropy_decomposition_determinant.probabilistic_independence_bounds.H Z) := by rw [norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_intro_var_36
      _ ≤ T := h_mul_le_16
  have h_le_max : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) state_type_bounded_approximation_arrays (one_point_elim_weight x) OnePoint.infty) ≤ k * (poly_bounded_at * T) := by
    refine (norm_transfer_and_onepoint_embedding.norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => norm_select_bound u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have a_prime_leq_m : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) (insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays)
      (Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁) OnePoint.infty) ≤ k * (poly_bounded_at * T) + t * T := by
    refine (norm_transfer_and_onepoint_embedding.norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    rw [Finset.sum_insert h_not_good_data, Function.update_self, add_comm]
    refine add_le_add ?_ norm_origin_bound
    refine (Finset.sum_le_card_nsmul state_type_bounded_approximation_arrays _ (poly_bounded_at * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_not_good_data hu)]; exact norm_select_bound u
    · rw [hNcard, nsmul_eq_mul]
  rw [h_left_kernel_8, h_choice_8] at specialized_vector
  rw [h_left_kernel_8] at h_le_max
  rw [h_choice_8] at a_prime_leq_m
  set A := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_z_mem_e (ρ OnePoint.infty)) with hA
  set A' := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty)) with hA'
  set B₀ := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty)) with hB₀
  set B' := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) twist_map (ρ OnePoint.infty)) with hB'
  have exp_cancel : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_z_mem_e (ρ OnePoint.infty)) 0
    rw [dist_comm] at h_val_nonneg
    simp only [hA, hA', p_adic_norm_formula] at this ⊢
    linarith
  have h_lin_form_bound : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) twist_map (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', p_adic_norm_formula] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [transition_matrix_existence]
  have hQ : 0 ≤ poly_bounded_at * T := by positivity
  have h_in_z_a : (k : ℝ) * (poly_bounded_at * T) + t * T ≤ 2 * k * (poly_bounded_at * T) := by
    have : t * T ≤ poly_bounded_at * T := mul_le_mul_of_nonneg_right ht valuation_subring_integral
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have square_diff_bound := norm_transfer_and_onepoint_embedding.square_difference_bound_norm_transfer_and_onepoint_embedding (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) (by positivity) exp_cancel a_prime_leq_m
  have h_square_bound := norm_transfer_and_onepoint_embedding.square_upper_bound (norm_nonneg_normed_cone_structure_3 _) h_lin_form_bound h_le_max (by positivity)
  have h1 : 2 * ((k : ℝ) * (poly_bounded_at * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
    have := mul_le_mul h_in_z_a hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
    have h_busemann_retraction_2 : poly_bounded_at ≤ poly_bounded_at * T := by nlinarith only [hT, hI.homogeneous_approx_bound]
    have : e₁ * e₁ ≤ (e₁ + 3) * (poly_bounded_at * T) := mul_le_mul (by linarith) (hI.he₁.trans h_busemann_retraction_2) he₀ (by linarith)
    have transfer_prop_a : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this transfer_prop_a]
  have h_g3_fixed : 2 * ((k : ℝ) * (poly_bounded_at * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (poly_bounded_at * T) ≤ k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (poly_bounded_at * T))
      linarith only [this]
    linarith only [this]
  have h_nonneg_product_30 : 0 ≤ 10 * poly_bounded_at ^ 2 * T := by positivity
  have mul_le_scaled_3 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by positivity
  unfold error_bound_expression_additive_combinatorics_sieve
  linarith only [ideal_norm_bound, h_zero_at_special, square_diff_bound, h_square_bound, specialized_vector, h1, h2', h_g3_fixed, h_nonneg_product_30, mul_le_scaled_3]

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
