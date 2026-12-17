module
public import Proofs.weighted_sum_sieve_data
public import Proofs.field_energy_height_bound
import Proofs.field_column_add_transform
import Proofs.field_finset_weight_equality
import Proofs.reduction_modulo_prime_power
import Proofs.field_valuation_counting
import Proofs.cone_construction_bound
import Proofs.rat_integral_functional
import Proofs.norm_transfer_embedding
import Proofs.cone_module_rational_approx
import Proofs.bounded_integer_matrix_lift

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space matrix_step_filtration_foundations additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : main_construction_data_additive_combinatorics_sieve L} {ω : prime_weight_structure} {n : ℕ} {T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] {j : σ₁} {approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L}
  {b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {k : ℕ} {V : Option (σ₀ ⊕ σ₁) → product_finite_type → 𝓞 L}
  {cN : Fin k → ℤ} {D : matrix_step_filtration_foundations.matrix_step_function_data_structure w.W.M k}

open Classical in
theorem main_inequality_large (hI : sieve_data_structure_field_galois_approximation w ω n T homogeneous_approximation h_lo_nonneg τ tau_val ε e₁ R B j approximation_step_frobenius_approximation_convergence b k V cN D) (h3 : 3 * τ ≤ tau_val)
    {P : Nat.Primes} (h_weighted_homog_sum : P ∈ ω.S) (poly_map : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (span_eps_eq_span_h : w.evasion_condition_field_sieve_construction_2 P n τ poly_map V) (hinj : Function.Injective fun v => (cN v : ZMod (P : ℕ)))
    (h_membership : ∀ v, dist (w.residual_map P (D.z v)) (w.omega_is_good.cone_module_from_family P n b
      (update_add_multiple_additive_combinatorics_sieve poly_map (none, approximation_step_frobenius_approximation_convergence) (some (.inr j), approximation_step_frobenius_approximation_convergence) (cN v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : 𝓞 L) (hu : ∀ v, w.sieve_map_definition P 1 (approximation_step_frobenius_approximation_convergence • u - ((cN v : ℤ) : 𝓞 L)) ≠ 0)
    {t : ℝ} (height_eq_one_when_in_ring : 1 ≤ t) (ht : t ≤ homogeneous_approximation) {Θ : Type} [Fintype Θ] (Z : product_finite_type → Θ) (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) (κ : Θ → 𝓞 L)
    (hκ : probability_x (fun o => κ (Z o) ≠ V none o + u * V (some (.inr j)) o) ≤ tau_val / 3) (A₀ : Finset (σ₀ ⊕ σ₁))
    (h_is_integral_2 : .inr j ∉ A₀) (hA : ∀ γ ∈ A₀, measurable_wrt (V (some γ)) Z)
    (E₁ : w.matrix_family_structure (k + 1)) (h_degree_shift_eq : ∀ v : Fin k, E₁.parameterized_level_map v.castSucc = upper_unipotent_matrix_field_valuation_galois ((cN v : ℤ) : 𝓞 L))
    (h_degree_shift_eq_2 : E₁.parameterized_level_map (Fin.last k) = upper_unipotent_matrix_field_valuation_galois (approximation_step_frobenius_approximation_convergence • u)) (h_z_agrees : ∀ v : Fin k, E₁.z v.castSucc = D.z v)
    (hy : dist (w.residual_map P (E₁.z (Fin.last k))) (t.toNNReal • kernel_quotient_path_construction (w.A.res P) Z) ≤ 3)
    (ideal_restriction_norm_bound : ∀ hP : P ∈ w.multiplicative_submultiplicative, ∀ nd : Fin (k + 1) → OnePoint (algebraic_closure_zmod P), Function.Injective nd →
      (∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E₁.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0) → ∀ (z : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F),
      (∀ v, z (nd v) = w.residual_map P (E₁.z v)) → ∀ (s : OnePoint (algebraic_closure_zmod P)) (p : L × L), p ≠ 0 →
        norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) z s) ^ 2 ≤ norm_from_origin ((E₁.h w.W.mass).support_pair p) ^ 2 + 1) :
    2 * k * weighted_sum_with_integral n b j approximation_step_frobenius_approximation_convergence A₀ t - error_bound_expression_additive_combinatorics_sieve homogeneous_approximation T tau_val e₁ (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L))) k ≤
      norm_from_origin ((E₁.h w.W.mass).support_pair (0, 1)) ^ 2 - norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.prime_lower_bound_2 P h_weighted_homog_sum
  have hP : P ∈ w.multiplicative_submultiplicative := hI.hω (Finset.mem_coe.2 h_weighted_homog_sum)
  have hk := hI.hk
  have hT := hI.hT
  have transition_matrix_existence : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have g_nonzero_tau := hI.hτ
  have tau_le_bound := hI.tau_le_bound
  have h_approx_nonneg : 0 ≤ homogeneous_approximation := by linarith only [hI.homogeneous_approx_bound]
  have valuation_subring_integral : 0 ≤ T := by linarith only [hT]
  have c_choice_2 : (1 : ℝ) ≤ Fintype.card (Option (σ₀ ⊕ σ₁)) := by
    have : 0 < Fintype.card (Option (σ₀ ⊕ σ₁)) := Fintype.card_pos
    exact_mod_cast this
  have card_aut_eq_card_w : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Module.finrank ℚ L := by
      rw [← Nat.card_eq_fintype_card]
      exact IsGalois.card_aut_eq_finrank ℚ L
    rw [h1, Module.finrank_eq_card_basis w.b]
  have h_is_integral_16 : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T := by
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
  obtain ⟨s, hs, E', h_prop_4, -, -, h_extra_9, h_theta_diff, boundary_support_union, h_poly_coeff_nonneg⟩ :=
    main_modification_existence w hP h7 n j approximation_step_frobenius_approximation_convergence b hI.heq hI.hb V poly_map span_eps_eq_span_h u Z κ (τ' := tau_val / 3) hκ A₀ κ' hκ'
  obtain ⟨scaled_partial_sum_probabilistic_independence_bounds_3, h_size_bound_4, scaled_sum_eq⟩ : ∃ scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ, ((scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ) : ZMod ((P : ℕ) ^ 1)) = w.sieve_map_definition P 1 (approximation_step_frobenius_approximation_convergence • u) ∧
      probability_x (fun o => linear_combination_mod_pn E' ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
        (some scaled_partial_sum_probabilistic_independence_bounds_3) o ≠ w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • κ (Z o))) ≤ 2 * τ + tau_val / 3 := by
    rcases Nat.eq_zero_or_pos n with quadratic_form_real_part_nonnegativity | hn1
    · subst quadratic_form_real_part_nonnegativity
      refine ⟨((w.sieve_map_definition P 1 (approximation_step_frobenius_approximation_convergence • u)).val : ℤ), ?_, ?_⟩
      · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      · have hsub : Subsingleton (ZMod ((P : ℕ) ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
        have hz : ∀ o, ¬ (linear_combination_mod_pn E' ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
            (some (((w.sieve_map_definition P 1 (approximation_step_frobenius_approximation_convergence • u)).val : ℕ) : ℤ)) o ≠ w.sieve_map_definition P 0 (approximation_step_frobenius_approximation_convergence • κ (Z o))) :=
          fun o h => h (Subsingleton.elim _ _)
        have h0 : probability_x (fun o => linear_combination_mod_pn E' ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
            ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) (some (((w.sieve_map_definition P 1 (approximation_step_frobenius_approximation_convergence • u)).val : ℕ) : ℤ)) o ≠
              w.sieve_map_definition P 0 (approximation_step_frobenius_approximation_convergence • κ (Z o))) = 0 := by
          unfold probability_x
          simp only [hz, Set.setOf_false, MeasureTheory.measureReal_empty]
        rw [h0]
        linarith only [g_nonzero_tau, tau_le_bound]
    · refine ⟨s, ?_, h_theta_diff⟩
      rw [← w.reduction_compatible_with_projection hP (j := 1) (n := n) hn1 (approximation_step_frobenius_approximation_convergence • u), ← hs, map_intCast]
  have integrality_under_hasse_derivative_property : ∀ v, ((scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ) : ZMod (P : ℕ)) ≠ ((cN v : ℤ) : ZMod (P : ℕ)) := by
    intro v h
    apply hu v
    rw [map_sub, ← h_size_bound_4, w.reduction_of_integer_cast hP 1 (cN v), ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, pow_one]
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
  have h_compat : ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) ∉ field_finset_construction A₀ approximation_step_frobenius_approximation_convergence := by simp [field_finset_construction]
  have h_index_j : ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) ∉ field_finset_construction A₀ approximation_step_frobenius_approximation_convergence := by simp [field_finset_construction, h_is_integral_2]
  have h_fderiv2_bound : 2 * τ + tau_val / 3 ≤ tau_val := by linarith only [h3]
  have h_weight_membership : ∀ α ∈ field_finset_construction A₀ approximation_step_frobenius_approximation_convergence, probability_x (fun o => E' α o ≠ (fun (α : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) θ =>
      α.1.elim (w.sieve_map_definition P n (α.2 • κ θ)) fun γ => w.sieve_map_definition P n (α.2 • κ' γ θ)) α (Z o)) ≤ tau_val := by
    rintro ⟨h_alpha_le_one, h_max_image⟩ hα
    simp only [field_finset_construction, Finset.mem_union, Finset.mem_product, Finset.mem_image, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and, Prod.mk.injEq] at hα
    rcases hα with ⟨γ, hγ, rfl⟩ | ⟨τ'', h_in_image, rfl, rfl⟩
    · exact (h_poly_coeff_nonneg γ hγ h_max_image).trans tau_le_bound
    · exact (boundary_support_union τ'' h_in_image).trans h_fderiv2_bound
  obtain ⟨hcong, hnorm, -, -⟩ := main_construction_bound_field_valuation_galois (w.sys P h7) b state_type_bounded_approximation_arrays (i := ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)) w.rational_linear_map_integrality (by linarith only [hT]) (hI.hn P h_weighted_homog_sum)
    (by simp) h_is_integral_16 hI.hb hI.b_le_approximation h_support_finite hI.hint infty_not_in_good_set (by rw [hNcard]; exact hk)
    (by rw [hNcard]; exact hI.sieve_nonzero_cond) (by linarith only [hI.homogeneous_approx_bound]) E' h_prop_4
  set x := cone_construction_additive_combinatorics_sieve (w.sys P h7) n b E' ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
    ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) with h_x_def
  have power_ineq_hy1 := main_counting_estimate_field_valuation_galois (w.sys P h7) b state_type_bounded_approximation_arrays (i := ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence))
    (j := ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)) w.rational_linear_map_integrality (by linarith only [hT]) (hI.hn P h_weighted_homog_sum) (by simp) h_is_integral_16
    hI.hb hI.b_le_approximation h_support_finite hI.hint infty_not_in_good_set (by rw [hNcard]; exact hk) (by rw [hNcard]; exact hI.sieve_nonzero_cond)
    (le_trans g_nonzero_tau tau_le_bound) hI.h_bound_11 E' h_prop_4 (some scaled_partial_sum_probabilistic_independence_bounds_3) h_not_good_data Z one_point_weighted_sum_probabilistic_independence_bounds hΘ (field_finset_construction A₀ approximation_step_frobenius_approximation_convergence) h_compat h_index_j
    (fun θ => w.sieve_map_definition P n (approximation_step_frobenius_approximation_convergence • κ θ)) (fun α θ => α.1.elim (w.sieve_map_definition P n (α.2 • κ θ)) fun γ => w.sieve_map_definition P n (α.2 • κ' γ θ))
    (scaled_sum_eq.trans h_fderiv2_bound) h_weight_membership t.toNNReal (by rw [Real.coe_toNNReal _ (by linarith only [height_eq_one_when_in_ring])]; exact ht)
  have specialized_vector := power_ineq_hy1 OnePoint.infty
  rw [hNcard, weight_function_equality_sieve_extension_and_house_invariance w.rational_linear_map_integrality b j approximation_step_frobenius_approximation_convergence hI.hb h_support_finite hI.heq (fun m μ => (hI.hint m μ).1) A₀
    (by linarith only [height_eq_one_when_in_ring] : (0 : ℝ) ≤ t)] at specialized_vector
  have hx0 : norm_from_origin (x 0) ≤ homogeneous_approximation * T := by
    have hF : (fun o α => update_add_multiple_additive_combinatorics_sieve E' ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) (((0 : ℤ) : ZMod ((P : ℕ) ^ n))) α o) =
        fun o α => E' α o := by
      funext o α
      simp [update_add_multiple_additive_combinatorics_sieve]
    have h1 := Cone.cone_norm_bound (w.sys P h7) hI.hb (ϱ := homogeneous_approximation.toNNReal) (F := fun o α => E' α o)
      (fun α μ _ => (Real.le_toNNReal_iff_coe_le h_approx_nonneg).2 (hI.b_le_approximation α 0 μ)) h_prop_4
    have h_nonempty_3 : x 0 = Cone.cone_module_from_family (w.sys P h7) n b fun o α => E' α o := by
      rw [h_x_def, cone_construction_additive_combinatorics_sieve, hF]
    rw [h_nonempty_3]
    refine h1.trans ?_
    rw [Real.coe_toNNReal _ h_approx_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ h_approx_nonneg
    have log_witness_bound : 0 ≤ (n : ℝ) * Real.log ((P : ℕ) : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le))
    calc √((Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) * n * Real.log ((P : ℕ) : ℝ)) ≤ √(T * T) := by
          apply Real.sqrt_le_sqrt
          rw [mul_assoc]
          exact mul_le_mul h_is_integral_16 (hI.hn P h_weighted_homog_sum) log_witness_bound valuation_subring_integral
      _ = T := Real.sqrt_mul_self valuation_subring_integral
  have hxs : ∀ s, norm_from_origin (x s) ≤ homogeneous_approximation * T := by
    intro s
    have e : norm_from_origin (x s) = norm_from_origin (x 0) :=
      (pow_left_inj₀ (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 (by rw [hnorm s, hnorm 0])
    rw [e]
    exact hx0
  have norm_select_bound : ∀ u, norm_from_origin (one_point_elim_weight x u) ≤ homogeneous_approximation * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [one_point_elim_weight, OnePoint.elim_infty]; rw [norm_from_origin, dist_self]; positivity
    | coe a => exact hxs _
  let ρ : OnePoint (ZMod (P : ℕ)) ↪ OnePoint (algebraic_closure_zmod P) := entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k (P : ℕ)
  let nd : Fin k → OnePoint (algebraic_closure_zmod P) := fun v => ρ ((cN v : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
  let v_mapping : Fin (k + 1) → OnePoint (algebraic_closure_zmod P) := fun v => Fin.lastCases (ρ (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3))) nd v
  have hnd : Function.Injective nd := ρ.injective.comp coeff_zero_injective
  have exists_witness : ∀ v, nd v ≠ ρ (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) := fun v h => val_trunc_prod v (ρ.injective h)
  have h_injective_3 : Function.Injective v_mapping := by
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
  have h_linear_form_apply : ∀ c : ℤ, linear_form_apply_field_galois_approximation (w.ι P hP) (upper_unipotent_matrix_field_valuation_galois ((c : ℤ) : 𝓞 L))
      (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (ρ ((c : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) = 0 := by
    intro c
    simp [ρ, entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, upper_unipotent_matrix_field_valuation_galois]
  have hPK : ((P : ℕ) : algebraic_closure_zmod P) = 0 := by
    rw [← map_natCast (algebraMap (ZMod (P : ℕ)) (algebraic_closure_zmod P)), ZMod.natCast_self, map_zero]
  have hι : w.ι P hP (approximation_step_frobenius_approximation_convergence • u) = ((scaled_partial_sum_probabilistic_independence_bounds_3 : ℤ) : algebraic_closure_zmod P) := by
    rw [w.iota_def P hP, ← w.sieve_map_unfold hP 1 (approximation_step_frobenius_approximation_convergence • u), ← h_size_bound_4, ← Int.cast_natCast, ZMod.val_intCast, Int.emod_def]
    push_cast
    simp [hPK]
  have h_linear_form_zero : linear_form_apply_field_galois_approximation (w.ι P hP) (upper_unipotent_matrix_field_valuation_galois (approximation_step_frobenius_approximation_convergence • u)) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (ρ (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)))) = 0 := by
    simp [ρ, entropy_decomposition_determinant.probabilistic_independence_bounds.onepoint_embedding_zmodp_to_k, linear_form_apply_field_galois_approximation, matrix_step_filtration_foundations.def_height_bounds_and_constructions_3, upper_unipotent_matrix_field_valuation_galois, one_point_zmod_conversion, hι]
  set analytic_functions_and_graded_rings := integer_lift_and_matrix_construction.mk_bounded_matrix w cN D hI.hg hI.hfin (by omega) with bounded_matrix_def
  have h_degree_shift_zero : ∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (analytic_functions_and_graded_rings.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (nd v)) = 0 := fun v => h_linear_form_apply (cN v)
  have h_div_in_range : ∀ v, linear_form_apply_field_galois_approximation (w.ι P hP) (E₁.parameterized_level_map v) (matrix_step_filtration_foundations.def_height_bounds_and_constructions_3 (v_mapping v)) = 0 := by
    intro v
    induction v using Fin.lastCases with
    | last => rw [h_degree_shift_eq_2]; simp only [v_mapping, Fin.lastCases_last]; exact h_linear_form_zero
    | cast v => rw [h_degree_shift_eq v]; simp only [v_mapping, Fin.lastCases_castSucc]; exact h_linear_form_apply (cN v)
  let g_function_construction : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := Function.extend nd (fun v => w.residual_map P (D.z v)) 0
  have h_fixed_point_3 : ∀ v, g_function_construction (nd v) = w.residual_map P (analytic_functions_and_graded_rings.z v) := fun v => hnd.extend_apply _ _ _
  let h_z_mem_e : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := Function.extend v_mapping (fun v => w.residual_map P (E₁.z v)) 0
  have h_z_bounded : ∀ v, h_z_mem_e (v_mapping v) = w.residual_map P (E₁.z v) := fun v => h_injective_3.extend_apply _ _ _
  have h_zero_at_special : norm_from_origin (D.mk_step_function_data.support_pair (0, 1)) ^ 2 ≤ norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty)) ^ 2 :=
    (large_sieve_inequality_additive_combinatorics_sieve_2 w ω hI.hω analytic_functions_and_graded_rings).1 P hP nd hnd h_degree_shift_zero g_function_construction h_fixed_point_3 (ρ OnePoint.infty) (0, 1) (by simp)
  have ideal_norm_bound := ideal_restriction_norm_bound hP v_mapping h_injective_3 h_div_in_range h_z_mem_e h_z_bounded (ρ OnePoint.infty) (0, 1) (by simp)
  set F₁ := t.toNNReal • kernel_quotient_path_construction (w.core P).W' Z with h_adjoin_def_2
  let mono_product_construction : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun r => (w.core P).core_morphism_map (one_point_elim_weight x (Function.invFun ρ r))
  let h_field_map : OnePoint (algebraic_closure_zmod P) → (w.A.res P).M.F := fun r =>
    (w.core P).core_morphism_map (Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁ (Function.invFun ρ r))
  have h_mono_product_eq : ∀ v, mono_product_construction (nd v) = (w.core P).core_morphism_map (x (cN v)) := by
    intro v
    simp only [mono_product_construction, nd]
    rw [Function.leftInverse_invFun ρ.injective]
    show (w.core P).core_morphism_map (x (((cN v : ZMod (P : ℕ)).val : ℕ) : ℤ)) = _
    rw [hcong _ (cN v) ((ZMod.intCast_eq_intCast_iff _ _ _).1 (by simp))]
  have h_surj_10 : ∀ v, dist (w.residual_map P (D.z v)) (mono_product_construction (nd v)) ≤ e₁ := by
    intro v
    have e : (w.core P).core_morphism_map (x (cN v)) = w.omega_is_good.cone_module_from_family P n b (update_add_multiple_additive_combinatorics_sieve E' ((none : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence)
        ((some (.inr j) : Option (σ₀ ⊕ σ₁)), approximation_step_frobenius_approximation_convergence) (cN v : ZMod ((P : ℕ) ^ n))) := by
      rw [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.unfold_core w.omega_is_good P h7]
      rfl
    rw [h_mono_product_eq, e, h_extra_9]
    exact h_membership v
  have mono_product_eq : ∀ v, h_field_map (v_mapping v.castSucc) = mono_product_construction (nd v) := by
    intro v
    simp only [h_field_map, mono_product_construction, v_mapping, Fin.lastCases_castSucc, nd]
    rw [Function.leftInverse_invFun ρ.injective, Function.update_of_ne (val_trunc_prod v)]
  have hF₁ : (w.core P).core_morphism_map F₁ = t.toNNReal • kernel_quotient_path_construction (w.A.res P) Z := by
    rw [h_adjoin_def_2, Core.nnonneg_smul, Core.localized_construction _ one_point_weighted_sum_probabilistic_independence_bounds.1]
  have d_le_b : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) mono_product_construction (ρ OnePoint.infty)) ≤ k * e₁ := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hnd h]
    calc ∑ v, dist (g_function_construction (nd v)) (mono_product_construction (nd v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [h_fixed_point_3]; exact h_surj_10 v
      _ = k * e₁ := by simp
  have h_val_nonneg : dist (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_z_mem_e (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty)) ≤ k * e₁ + 3 := by
    refine (sum_dist_le_sum_dist _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => h_injective_3 h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (h_z_mem_e (v_mapping v.castSucc)) (h_field_map (v_mapping v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [h_z_bounded, mono_product_eq, h_z_agrees]; exact h_surj_10 v
        _ = k * e₁ := by simp
    · rw [h_z_bounded]
      simp only [h_field_map, v_mapping, Fin.lastCases_last]
      rw [Function.leftInverse_invFun ρ.injective, Function.update_self, hF₁]
      exact hy
  have h_left_kernel_7 : norm_from_origin (fibonacci_map_zmod_p (P : ℕ) state_type_bounded_approximation_arrays (one_point_elim_weight x) OnePoint.infty) =
      norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) mono_product_construction (ρ OnePoint.infty)) := by
    rw [hN]
    have hhom : limit_of_frobenius_twists (P : ℕ) (state_type_bounded_approximation_arrays.map ρ) mono_product_construction (ρ OnePoint.infty) = (w.core P).core_morphism_map
        (limit_of_frobenius_twists (P : ℕ) (state_type_bounded_approximation_arrays.map ρ) (fun r => one_point_elim_weight x (Function.invFun ρ r)) (ρ OnePoint.infty)) :=
      commorphism_preserves_weighted_sum (P : ℕ) (state_type_bounded_approximation_arrays.map ρ) _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).is_pow_of_succ Unit)
    rw [hhom, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
    rfl
  have h_choice_7 : norm_from_origin (fibonacci_map_zmod_p (P : ℕ) (insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays)
      (Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁) OnePoint.infty) =
      norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty)) := by
    rw [cone_hypothesis]
    have hhom : limit_of_frobenius_twists (P : ℕ) ((insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays).map ρ) h_field_map (ρ OnePoint.infty) =
        (w.core P).core_morphism_map (limit_of_frobenius_twists (P : ℕ) ((insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays).map ρ)
          (fun r => Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁ (Function.invFun ρ r))
          (ρ OnePoint.infty)) :=
      commorphism_preserves_weighted_sum (P : ℕ) _ _ (ρ OnePoint.infty) (w.core P).φ ((w.core P).is_pow_of_succ Unit)
    rw [hhom, ((w.core P).embedding_preserves_gram_and_norm _ 0).2]
    rfl
  have h_intro_var_19 : entropy_decomposition_determinant.probabilistic_independence_bounds.H Z ≤ 2 * T := by
    refine (entropy_upper_bound_log_card one_point_weighted_sum_probabilistic_independence_bounds.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card Θ) with h0 | h0
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith only [hT]
    · exact (Real.log_le_log (by exact_mod_cast h0) hΘ).trans (by rw [Real.log_exp])
  have h_mul_le_26 : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith only [hT])]; nlinarith only [hT]
  have norm_origin_bound : norm_from_origin F₁ ≤ t * T := by
    rw [h_adjoin_def_2, norm_smul_nnreal, Real.coe_toNNReal _ (by linarith only [height_eq_one_when_in_ring])]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith only [height_eq_one_when_in_ring])
    calc norm_from_origin (kernel_quotient_path_construction (w.core P).W' Z) = √(norm_from_origin (kernel_quotient_path_construction (w.core P).W' Z) ^ 2) := (Real.sqrt_sq (norm_nonneg_normed_cone_structure_3 _)).symm
      _ = √(entropy_decomposition_determinant.probabilistic_independence_bounds.H Z) := by rw [norm_sq_W_eq_H one_point_weighted_sum_probabilistic_independence_bounds.1]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt h_intro_var_19
      _ ≤ T := h_mul_le_26
  have h_le_max_3 : norm_from_origin (fibonacci_map_zmod_p (P : ℕ) state_type_bounded_approximation_arrays (one_point_elim_weight x) OnePoint.infty) ≤ k * (homogeneous_approximation * T) := by
    refine (norm_transfer_and_onepoint_embedding.norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => norm_select_bound u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have a_prime_leq_m : norm_from_origin (fibonacci_map_zmod_p (P : ℕ) (insert (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) state_type_bounded_approximation_arrays)
      (Function.update (one_point_elim_weight x) (one_point_zmod_conversion (P : ℕ) (some scaled_partial_sum_probabilistic_independence_bounds_3)) F₁) OnePoint.infty) ≤ k * (homogeneous_approximation * T) + t * T := by
    refine (norm_transfer_and_onepoint_embedding.norm_subadditivity_norm_transfer_and_onepoint_embedding _ _ _).trans ?_
    rw [Finset.sum_insert h_not_good_data, Function.update_self, add_comm]
    refine add_le_add ?_ norm_origin_bound
    refine (Finset.sum_le_card_nsmul state_type_bounded_approximation_arrays _ (homogeneous_approximation * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact h_not_good_data hu)]; exact norm_select_bound u
    · rw [hNcard, nsmul_eq_mul]
  rw [h_left_kernel_7, h_choice_7] at specialized_vector
  rw [h_left_kernel_7] at h_le_max_3
  rw [h_choice_7] at a_prime_leq_m
  set A := norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_z_mem_e (ρ OnePoint.infty)) with hA
  set A' := norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty)) with hA'
  set B₀ := norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty)) with hB₀
  set B' := norm_from_origin (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) mono_product_construction (ρ OnePoint.infty)) with hB'
  have exp_cancel : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_field_map (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image v_mapping) h_z_mem_e (ρ OnePoint.infty)) 0
    rw [dist_comm] at h_val_nonneg
    simp only [hA, hA', norm_from_origin] at this ⊢
    linarith
  have h_lin_form_bound : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) g_function_construction (ρ OnePoint.infty))
      (limit_of_frobenius_twists (P : ℕ) (Finset.univ.image nd) mono_product_construction (ρ OnePoint.infty)) 0
    simp only [hB₀, hB', norm_from_origin] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by linarith only [transition_matrix_existence]
  have hQ : 0 ≤ homogeneous_approximation * T := by positivity
  have h_in_z_a : (k : ℝ) * (homogeneous_approximation * T) + t * T ≤ 2 * k * (homogeneous_approximation * T) := by
    have : t * T ≤ homogeneous_approximation * T := mul_le_mul_of_nonneg_right ht valuation_subring_integral
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have square_diff_bound := norm_transfer_and_onepoint_embedding.square_difference_bound_norm_transfer_and_onepoint_embedding (norm_nonneg_normed_cone_structure_3 _) (norm_nonneg_normed_cone_structure_3 _) (by positivity) exp_cancel a_prime_leq_m
  have h_square_bound := norm_transfer_and_onepoint_embedding.square_upper_bound (norm_nonneg_normed_cone_structure_3 _) h_lin_form_bound h_le_max_3 (by positivity)
  have h1 : 2 * ((k : ℝ) * (homogeneous_approximation * T) + t * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (homogeneous_approximation * T) := by
    have := mul_le_mul h_in_z_a hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (homogeneous_approximation * T) := by
    have h_busemann_retraction_2 : homogeneous_approximation ≤ homogeneous_approximation * T := by nlinarith only [hT, hI.homogeneous_approx_bound]
    have : e₁ * e₁ ≤ (e₁ + 3) * (homogeneous_approximation * T) := mul_le_mul (by linarith) (hI.he₁.trans h_busemann_retraction_2) he₀ (by linarith)
    have transfer_prop_a : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this transfer_prop_a]
  have h_g3_fixed : 2 * ((k : ℝ) * (homogeneous_approximation * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (homogeneous_approximation * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (homogeneous_approximation * T) ≤ k ^ 2 * (e₁ + 3) * (homogeneous_approximation * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (homogeneous_approximation * T))
      linarith only [this]
    linarith only [this]
  have h_nonneg_product_33 : 0 ≤ 10 * homogeneous_approximation ^ 2 * T := by positivity
  have mul_le_scaled_3 : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (homogeneous_approximation * T) := by positivity
  unfold error_bound_expression_additive_combinatorics_sieve
  linarith only [ideal_norm_bound, h_zero_at_special, square_diff_bound, h_square_bound, specialized_vector, h1, h2', h_g3_fixed, h_nonneg_product_33, mul_le_scaled_3]

end additive_combinatorics_sieve.Field.field_galois_approximation.sieve_extension_and_house_invariance
