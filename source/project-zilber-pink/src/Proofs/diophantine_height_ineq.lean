module
public import Proofs.sieve_data_structure
public import Proofs.field_energy_height_bound
public import Proofs.symplectic_diophantine_approx
public import Proofs.field_weight_exchange
import Proofs.counting_estimate_valuation
import Proofs.cone_construction_bound
import Proofs.vojta_integral_functional
import Proofs.norm_transfer_gauss_sum
import Proofs.cone_module_rational_approx
import Proofs.bounded_matrix_enrichment
import Proofs.convolution_measure_bounds

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T poly_bounded_at h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {scaled_ker_projection : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → saturation_set → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

open Classical in
theorem main_height_inequality_diophantine_approximation_symplectic (hI : sieve_data_structure_field_galois_approximation w ω n T poly_bounded_at h_lo_nonneg τ tau_val ε e₁ R B j scaled_ker_projection b k V cN D) (h3 : 3 * τ ≤ tau_val)
    {P : Nat.Primes} (h_weighted_homog_sum : P ∈ ω.S) (poly_map_2 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → saturation_set → ZMod ((P : ℕ) ^ n))
    (span_eps_eq_span_h : w.evasion_condition_field_sieve_construction_2 P n τ poly_map_2 V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_membership : ∀ v, dist (w.truncated_composition_in_kernel P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
      (update_add_multiple_additive_combinatorics_sieve poly_map_2 (none, scaled_ker_projection) (some (.inr j), scaled_ker_projection) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {t : ℝ} (main_hypothesis_bundle_instance : 1 ≤ t) (ht : t ≤ poly_bounded_at) {Θ : Type} [Fintype Θ] (Z : saturation_set → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : proper_analytic_action_data Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : probability_x (fun o => κ (Z o) ≠ V (some (.inr j)) o) ≤ tau_val / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_is_integral_5 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, measurable_wrt (V (some γ)) Z)
    (E₁ : w.matrix_family_structure (k + 1)) (h_degree_shift_eq : ∀ v : Fin k, E₁.parameterized_level_map v.castSucc = modified_weights ((cN v : ℤ) : 𝓞 L))
    (h_degree_shift_eq_2 : E₁.parameterized_level_map (Fin.last k) = symplectic_matrix) (h_z_agrees : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.truncated_composition_in_kernel P (E₁.z (Fin.last k))) (t.toNNReal • gamma_condition (w.A.res P) Z) ≤ 3)
    (diag_conjugator_low_eigenvalue : ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ nd : Fin (k + 1) → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E₁.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.truncated_composition_in_kernel P (E₁.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : L × L), p ≠ 0 →
        p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ p_adic_norm_formula ((E₁.h w.W.mass).box_sum_over_finite_set p) ^ 2 + 1) :
    2 * k * weighted_sum_with_integral n b j scaled_ker_projection A₀ t - error_bound_expression_additive_combinatorics_sieve poly_bounded_at T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      p_adic_norm_formula ((E₁.h w.W.mass).box_sum_over_finite_set (0, 1)) ^ 2 - p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 := by
  have hk := hI.hk
  have hT := hI.hT
  have mult_submult_prop : P ∈ w.multiplicative_submultiplicative := hI.hω (Finset.mem_coe.2 h_weighted_homog_sum)
  have h_card_bound_6 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P h_weighted_homog_sum
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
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
  have he₀ : 0 ≤ e₁ := le_trans dist_nonneg (h_membership ⟨0, by omega⟩)
  have g_nonzero_tau := hI.hτ
  have h_nonneg_24 : 0 ≤ tau_val := g_nonzero_tau.trans hI.tau_le_bound
  have cube_leq_square : τ ≤ tau_val / 3 := by linarith only [h3]
  set N' : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with h_n_prime_def
  have coeff_zero_injective : Function.Injective fun v => ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have h_card_eq_k : N'.card = k := by
    rw [h_n_prime_def, Finset.card_image_of_injective _ coeff_zero_injective]
    simp
  have infty_not_in_good_set : (OnePoint.infty : OnePoint (ZMod (P : ℕ))) ∉ N' := by simp [h_n_prime_def]
  have h_support_finite : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) :=
    fun α m μ h => ⟨(hI.hsupp α m μ h).1, lt_of_lt_of_le (hI.hsupp α m μ h).2 (hI.prime_lower_bound P h_weighted_homog_sum)⟩
  have trunc_error_bound_2 : proper_analytic_action_data fun o (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => poly_map_2 α o := by convert span_eps_eq_span_h.1
  obtain ⟨hcong, hnorm, -, -⟩ := main_construction_bound_field_valuation_galois (w.sys P h_card_bound_6) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)) w.implies_cohomological_bound_hypotheses_3 (by linarith only [hT]) (hI.hn P h_weighted_homog_sum)
    (by simp) h_is_integral_20 hI.hb hI.b_le_approximation h_support_finite hI.hint infty_not_in_good_set (by rw [h_card_eq_k]; exact hk)
    (by rw [h_card_eq_k]; exact hI.sieve_nonzero_cond) (by linarith only [hI.homogeneous_approx_bound]) poly_map_2 trunc_error_bound_2
  set x := cone_construction_additive_combinatorics_sieve (w.sys P h_card_bound_6) n b poly_map_2 ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) with h_x_def
  let f : σ₀ ⊕ σ₁ → Θ → 𝓞 L := fun γ θ => if h : ∃ o, Z o = θ then V (some γ) h.choose else 0
  have hf : ∀ γ ∈ A₀, ∀ o, V (some γ) o = f γ (Z o) := by
    intro γ hγ o
    have h : ∃ o', Z o' = Z o := ⟨o, rfl⟩
    simp only [f]
    rw [dif_pos h]
    exact hA γ hγ o h.choose h.choose_spec.symm
  let h_main_bound_5 : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → Θ → ZMod ((P : ℕ) ^ n) := fun α θ =>
    if α.1 = some (.inr j) then w.gamma_existence_2 P n (α.2 • κ θ) else α.1.elim 0 fun γ => w.gamma_existence_2 P n (α.2 • f γ θ)
  let infinite_place_coefficient_data : Θ → ZMod ((P : ℕ) ^ n) := fun θ => w.gamma_existence_2 P n (scaled_ker_projection • κ θ)
  have prob_bound : ∀ τ'', probability_x (fun o => poly_map_2 (some (.inr j), τ'') o ≠ w.gamma_existence_2 P n (τ'' • κ (Z o))) ≤ tau_val := by
    intro τ''
    refine (bounded_matrix_enrichment.outer_measure_subadditivity_bounded_matrix_enrichment (B := fun o => poly_map_2 (some (.inr j), τ'') o ≠ w.gamma_existence_2 P n (τ'' • V (some (.inr j)) o))
      (C := fun o => κ (Z o) ≠ V (some (.inr j)) o) ?_ (span_eps_eq_span_h.2 _ _) hκ).trans (by linarith only [cube_leq_square, h_nonneg_24])
    intro o h
    by_contra hc
    push_neg at hc
    exact h (by rw [hc.1, hc.2])
  have hL : probability_x (fun o => linear_combination_mod_pn poly_map_2 ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
      none o ≠ infinite_place_coefficient_data (Z o)) ≤ tau_val := prob_bound scaled_ker_projection
  have h_compat := bounded_matrix_enrichment.none_not_mem A₀ j scaled_ker_projection
  have h_index_j := bounded_matrix_enrichment.inr_j_not_mem h_is_integral_5 scaled_ker_projection
  have h_weight_membership_2 : ∀ α ∈ field_enrichment_set A₀ j scaled_ker_projection, probability_x (fun o => poly_map_2 α o ≠ h_main_bound_5 α (Z o)) ≤ tau_val := by
    rintro ⟨a, τ''⟩ hα
    rcases bounded_matrix_enrichment.mem_characterization_bounded_matrix_enrichment hα with ⟨γ, hγ, ha⟩ | ⟨ha, hl⟩
    · simp only at ha
      subst ha
      have kernel_nonzero : (some γ : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := fun he => h_is_integral_5 (Option.some_injective _ he ▸ hγ)
      have h_kappa_2 : ∀ o, h_main_bound_5 (some γ, τ'') (Z o) = w.gamma_existence_2 P n (τ'' • V (some γ) o) := fun o => by
        simp only [h_main_bound_5, if_neg kernel_nonzero, Option.elim_some]
        rw [hf γ hγ o]
      refine le_trans (additive_combinatorics_sieve.monotone_additive_combinatorics_sieve_4 fun o h => ?_) ((span_eps_eq_span_h.2 (some γ) τ'').trans (by linarith only [cube_leq_square, h_nonneg_24]))
      rwa [h_kappa_2 o] at h
    · simp only at ha
      subst ha
      set τ₂ := τ''
      have h_kappa_2 : ∀ o, h_main_bound_5 (some (.inr j), τ₂) (Z o) = w.gamma_existence_2 P n (τ₂ • κ (Z o)) := fun o => by
        simp only [h_main_bound_5, if_pos rfl]
      refine le_trans (additive_combinatorics_sieve.monotone_additive_combinatorics_sieve_4 fun o h => ?_) (prob_bound τ₂)
      rwa [h_kappa_2 o] at h
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ t := by linarith only [main_hypothesis_bundle_instance]
  have power_ineq_hy1 := main_counting_estimate_field_valuation_galois (w.sys P h_card_bound_6) b N' (i := ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)) w.implies_cohomological_bound_hypotheses_3 (by linarith only [hT]) (hI.hn P h_weighted_homog_sum) (by simp) h_is_integral_20
    hI.hb hI.b_le_approximation h_support_finite hI.hint infty_not_in_good_set (by rw [h_card_eq_k]; exact hk) (by rw [h_card_eq_k]; exact hI.sieve_nonzero_cond) h_nonneg_24 hI.h_bound_11
    poly_map_2 trunc_error_bound_2 none (by simpa [one_point_zmod_conversion] using infty_not_in_good_set) Z one_point_weighted_sum_probabilistic_independence_bounds hΘ (field_enrichment_set A₀ j scaled_ker_projection) h_compat h_index_j infinite_place_coefficient_data h_main_bound_5 hL h_weight_membership_2 t.toNNReal
    (by rw [Real.coe_toNNReal _ height_of_finite_family_nonneg]; exact ht)
  have wi' := power_ineq_hy1 OnePoint.infty
  have hgm := field_weight_exchange_identity w.implies_cohomological_bound_hypotheses_3 (p := (P : ℕ)) (n := n) b j scaled_ker_projection hI.hb h_support_finite (fun m μ => (hI.hint m μ).1) A₀ h_is_integral_5
    height_of_finite_family_nonneg
  have hgp : one_point_zmod_conversion (P : ℕ) none = OnePoint.infty := rfl
  have h_kernel_membership : cone_bound_expression (P : ℕ) n b ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
      (field_enrichment_set A₀ j scaled_ker_projection) t.toNNReal = weighted_sum_with_integral n b j scaled_ker_projection A₀ t := by
    exact hgm
  rw [h_kernel_membership, h_card_eq_k, hgp] at wi'
  have h_core_morphism : ∀ v, (w.core P).core_morphism_map (x (cN v)) = w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve poly_map_2 ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
      ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.unfold_core w.omega_is_good P h_card_bound_6]
    rfl
  have h_val_cast : ∀ v, x (((cN v : ZMod P)).val : ℤ) = x (cN v) := fun v =>
    hcong _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have h_approx_nonneg : 0 ≤ poly_bounded_at := by linarith only [hI.homogeneous_approx_bound]
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  have hx0 : p_adic_norm_formula (x 0) ≤ poly_bounded_at * T := by
    have hF : (fun o α => update_add_multiple_additive_combinatorics_sieve poly_map_2 ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => poly_map_2 α o := by
      funext o α
      simp [update_add_multiple_additive_combinatorics_sieve]
    have h1 := Cone.cone_norm_bound (w.sys P h_card_bound_6) hI.hb (ϱ := poly_bounded_at.toNNReal) (F := fun o α => poly_map_2 α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_approx_nonneg).2 (hI.b_le_approximation α 0 μ)) (by convert span_eps_eq_span_h.1)
    have h_nonempty_5 : x 0 = Cone.cone_module_from_family (w.sys P h_card_bound_6) n b fun o α => poly_map_2 α o := by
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
  have infinity_fixed_by_embedding : entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) (K := algebraic_closure_zmod P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from]
  have h_embedding_eq_2 : ∀ v, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v =
      entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.cast_commutes_with_map P (cN v)).symm
  have h_embedding_injective : Function.Injective (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN) := fun a a' h => by
    rw [h_embedding_eq_2, h_embedding_eq_2] at h
    exact coeff_zero_injective ((entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)).injective h)
  have c_maps_into_pair : ∀ v, Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) (K := algebraic_closure_zmod P)) (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v) =
      ((cN v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [h_embedding_eq_2]; exact Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)).injective _
  have h_inv_fun_infty : Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ) (K := algebraic_closure_zmod P)) OnePoint.infty = OnePoint.infty := by
    rw [← infinity_fixed_by_embedding]; exact Function.leftInverse_invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)).injective _
  have h_map_embedding_eq : N'.map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) = Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN) := by
    rw [h_n_prime_def, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (h_embedding_eq_2 v).symm
  have h_map_embedding : (insert OnePoint.infty N').map (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) =
      Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN) := by
    rw [Finset.map_insert, h_map_embedding_eq]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ',
      additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend, Fin.lastCases_castSucc, Fin.lastCases_last, infinity_fixed_by_embedding]
    tauto
  set z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F :=
    Function.extend (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN) (fun v => w.truncated_composition_in_kernel P (D.z v)) 0 with z_def
  have hz : ∀ v, z (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v) = w.truncated_composition_in_kernel P (D.z v) := fun v => h_embedding_injective.extend_apply _ _ v
  set zero_mem_I := Function.update z OnePoint.infty (w.truncated_composition_in_kernel P (E₁.z (Fin.last k))) with h_zero_def
  have coe_ne_infty_2 : ∀ v, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, zero_mem_I (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN v) = w.truncated_composition_in_kernel P (E₁.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [h_zero_def, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend]
    | cast u => simp [h_zero_def, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend, Function.update_of_ne (coe_ne_infty_2 u), hz, h_z_agrees]
  set F₁ := t.toNNReal • gamma_condition (w.core P).W' Z with h_adjoin_def_2
  set twist_map : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun s =>
    (w.core P).core_morphism_map (one_point_elim_weight x (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) s)) with hfw
  set h_one_point_map : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun s =>
    (w.core P).core_morphism_map (Function.update (one_point_elim_weight x) OnePoint.infty F₁ (Function.invFun (entropy_decomposition_determinant.probabilistic_independence_bounds.proportional_entries_from (P : ℕ)) s))
    with h_with_2
  have mono_product_eq_cone : ∀ v, twist_map (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v) = w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve poly_map_2
      ((none : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), scaled_ker_projection) (cN v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, c_maps_into_pair]
    rw [← h_core_morphism, ← h_val_cast]
    rfl
  have int_extend_eq_mono : ∀ v, h_one_point_map (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN v.castSucc) = twist_map (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v) := by
    intro v
    simp only [h_with_2, hfw, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend, Fin.lastCases_castSucc, c_maps_into_pair]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have loc_instance : Loc Z := one_point_weighted_sum_probabilistic_independence_bounds.1
  have h_injective_15 : Function.Injective (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend] at h; exact absurd h.symm (coe_ne_infty_2 u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend] at h; exact absurd h (coe_ne_infty_2 u)
      | cast u' => simp only [additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend, Fin.lastCases_castSucc] at h; rw [h_embedding_injective h]
  have d_le_b : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) z OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) twist_map OnePoint.infty) ≤ k * e₁ := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_embedding_injective h]
    calc ∑ v, dist (z (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v)) (twist_map (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, mono_product_eq_cone]; exact h_membership v
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).core_morphism_map F₁ = t.toNNReal • gamma_condition (w.A.res P) Z := by
    rw [h_adjoin_def_2, Core.nnonneg_smul, Core.localized_construction _ loc_instance]
  have h_val_nonneg : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN)) zero_mem_I OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN)) h_one_point_map OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_injective_15 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (zero_mem_I (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN v.castSucc))
            (h_one_point_map (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, int_extend_eq_mono, h_z_agrees, mono_product_eq_cone]; exact h_membership v
        _ = k * e₁ := by simp
    · rw [hzI]
      simp only [h_with_2, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend, Fin.lastCases_last, h_inv_fun_infty, Function.update_self]
      rw [hF₁]; exact hy
  have norm_select_bound : ∀ u, p_adic_norm_formula (one_point_elim_weight x u) ≤ poly_bounded_at * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [one_point_elim_weight, OnePoint.elim_infty]; rw [p_adic_norm_formula, dist_self]; positivity
    | coe a => exact hxs _
  have h_intro_var_36 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ 2 * T := by
    refine (entropy_upper_bound_log_card loc_instance).trans ?_
    rcases eq_or_ne (Fintype.card Θ : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hΘ).trans (by rw [Real.log_exp])
  have norm_origin_bound : p_adic_norm_formula F₁ ≤ t * √(2 * T) := by
    rw [h_adjoin_def_2, norm_smul_nnreal, Real.coe_toNNReal _ height_of_finite_family_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ height_of_finite_family_nonneg
    calc p_adic_norm_formula (gamma_condition (w.core P).W' Z) = √(p_adic_norm_formula (gamma_condition (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
      _ = √(entropy_decomposition_determinant.probabilistic_independence_bounds.H Z) := by rw [norm_sq_W_eq_H loc_instance]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_intro_var_36
  have h_le_max : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) N' (one_point_elim_weight x) OnePoint.infty) ≤ k * (poly_bounded_at * T) := by
    refine (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => norm_select_bound u).trans ?_
    rw [h_card_eq_k, nsmul_eq_mul]
  have a_prime_leq_m : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) (insert OnePoint.infty N') (Function.update (one_point_elim_weight x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (poly_bounded_at * T) + t * √(2 * T) := by
    refine (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    rw [Finset.sum_insert infty_not_in_good_set, Function.update_self, add_comm]
    refine add_le_add ?_ norm_origin_bound
    refine (Finset.sum_le_card_nsmul N' _ (poly_bounded_at * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact infty_not_in_good_set hu)]; exact norm_select_bound u
    · rw [h_card_eq_k, nsmul_eq_mul]
  have h_left_kernel_8 : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) N' (one_point_elim_weight x) OnePoint.infty) =
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) twist_map OnePoint.infty) := by
    rw [bounded_matrix_enrichment.core_map_invariance w P, h_map_embedding_eq, infinity_fixed_by_embedding]
  have h_choice_8 : p_adic_norm_formula (fibonacci_map_zmod_p (P : ℕ) (insert OnePoint.infty N') (Function.update (one_point_elim_weight x) OnePoint.infty F₁)
      OnePoint.infty) = p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN)) h_one_point_map OnePoint.infty) := by
    rw [bounded_matrix_enrichment.core_map_invariance w P, h_map_embedding, infinity_fixed_by_embedding]
  rw [h_left_kernel_8, h_choice_8] at wi'
  rw [h_left_kernel_8] at h_le_max
  rw [h_choice_8] at a_prime_leq_m
  set E := bounded_matrix_enrichment.mk_bounded_matrix w cN D hI.hg hI.hfin (by omega) with h_e_def_2
  have height_bound_bilinear : ∀ v, linear_form_apply_field_galois_approximation (w.ι P mult_submult_prop) (E.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN v)) = 0 := by
    intro v
    simp [h_e_def_2, bounded_matrix_enrichment.mk_bounded_matrix, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.scaled_y0, modified_weights]
  have h_lf_vanishes : ∀ v, linear_form_apply_field_galois_approximation (w.ι P mult_submult_prop) (E₁.parameterized_level_map v) (matrix_step_filtration_foundations.scaled_y0 (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_degree_shift_eq_2]; simp [additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.scaled_y0, symplectic_matrix]
    | cast u => rw [h_degree_shift_eq]; simp [additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend, additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.scaled_y0, modified_weights]
  have h_zero_at_special : p_adic_norm_formula (D.prime_power_vanishing.box_sum_over_finite_set (0, 1)) ^ 2 ≤
      p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) z OnePoint.infty) ^ 2 :=
    (large_sieve_inequality_additive_combinatorics_sieve_2 w ω hI.hω E).1 P mult_submult_prop (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN) h_embedding_injective height_bound_bilinear z hz OnePoint.infty (0, 1)
      (by simp)
  have ideal_norm_bound := diag_conjugator_low_eigenvalue mult_submult_prop (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN) h_injective_15 h_lf_vanishes zero_mem_I hzI OnePoint.infty (0, 1) (by simp)
  set bound_chain_for := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN)) zero_mem_I OnePoint.infty)
  set norm_diff_eq := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN)) h_one_point_map OnePoint.infty)
  set exponential_growth_bounds_4 := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) z OnePoint.infty)
  set norm_sub_mul_eq := p_adic_norm_formula (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) twist_map OnePoint.infty)
  have exp_cancel : norm_diff_eq - (k * e₁ + 3) ≤ bound_chain_for := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN)) h_one_point_map OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_extend P cN)) zero_mem_I OnePoint.infty) 0
    rw [dist_comm] at h_val_nonneg
    simp only [bound_chain_for, norm_diff_eq, p_adic_norm_formula] at this ⊢
    linarith
  have h_lin_form_bound : exponential_growth_bounds_4 ≤ norm_sub_mul_eq + k * e₁ := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) z OnePoint.infty)
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image (additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.int_to_onepoint_embedding P cN)) twist_map OnePoint.infty) 0
    simp only [exponential_growth_bounds_4, norm_sub_mul_eq, p_adic_norm_formula] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ poly_bounded_at * T := by positivity
  have h_mul_le_16 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left valuation_subring_integral]; nlinarith only [hT]
  have h_in_z_a : (k : ℝ) * (poly_bounded_at * T) + t * √(2 * T) ≤ 2 * k * (poly_bounded_at * T) := by
    have : t * √(2 * T) ≤ poly_bounded_at * T := mul_le_mul ht h_mul_le_16 (Real.sqrt_nonneg _) h_approx_nonneg
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have square_diff_bound := additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.square_difference_bound_norm_transfer_and_onepoint_embedding (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) (by positivity) exp_cancel a_prime_leq_m
  have h_square_bound := additive_combinatorics_sieve.norm_transfer_and_onepoint_embedding.square_upper_bound (norm_nonneg_normed_cone_structure_3 _) h_lin_form_bound h_le_max (by positivity)
  have h1 : 2 * ((k : ℝ) * (poly_bounded_at * T) + t * √(2 * T)) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (poly_bounded_at * T) := by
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
  linarith only [ideal_norm_bound, h_zero_at_special, square_diff_bound, h_square_bound, wi', h1, h2', h_g3_fixed, h_nonneg_product_30, mul_le_scaled_3]

end additive_combinatorics_sieve.Field.field_galois_approximation.diophantine_approximation_symplectic
