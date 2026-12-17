module
public import Proofs.zmod_tuple_bijections
public import Proofs.equidistribution_height_bound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.measure_cardinality_and_power_bounds

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter

theorem outer_measure_countable_subadditivity {ι : Type} [Fintype ι] (A : ι → product_finite_type → Prop) :
    probability_x (fun o => ∃ i, A i o) ≤ ∑ i, probability_x (A i) := by
  unfold probability_x
  have e : {o : product_finite_type | ∃ i, A i o} = ⋃ i, {o | A i o} := by ext; simp
  rw [e]
  exact measureReal_iUnion_fintype_le _

theorem outer_measure_monotone_crt_zmod_function_equivalences {A B : product_finite_type → Prop} (h : ∀ o, A o → B o) : probability_x A ≤ probability_x B := by
  unfold probability_x
  exact measureReal_mono (fun o ho => h o ho) (measure_ne_top _ _)

theorem non_divisible_elements_bound (N N₁ : ℕ) [NeZero N] :
    (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card ≤ N₁ := by
  calc (Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card
      ≤ (Finset.Ico (N - N₁) N).card := by
        refine Finset.card_le_card_of_injOn (fun a => a.val) ?_ ?_
        · intro a ha
          have ha' : N ≤ a.val + N₁ := by simpa using ha
          have hl := ZMod.val_lt a
          simp only [Finset.mem_coe, Finset.mem_Ico, Finset.coe_Ico, Set.mem_Ico]
          omega
        · intro a _ b _ h
          exact ZMod.val_injective N h
    _ = N - (N - N₁) := Nat.card_Ico _ _
    _ ≤ N₁ := by omega

theorem outer_measure_zmod_large_val_bound {N N₁ : ℕ} [NeZero N] {ξ : product_finite_type → ZMod N} (hξ : uniform_random_variable ξ) :
    probability_x (fun o => N ≤ (ξ o).val + N₁) ≤ (N₁ : ℝ) / N := by
  rw [probability_of_preimage hξ (fun a : ZMod N => N ≤ a.val + N₁)]
  unfold gl_index_type.probability_x
  rw [ZMod.card]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have h' : ((Finset.univ.filter fun a : ZMod N => N ≤ a.val + N₁).card : ℝ) ≤ N₁ := by
    exact_mod_cast non_divisible_elements_bound N N₁
  convert div_le_div_of_nonneg_right h' hN.le using 3
  congr 1
  ext a
  simp

theorem power_lower_bound_16 {T a : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : 1 / 1000 ≤ a) : 16 ≤ T ^ a := by
  have h0 : (16 : ℝ) ^ (1000 : ℕ) ≤ (10 : ℝ) ^ 5000 := by
    calc (16 : ℝ) ^ (1000 : ℕ) ≤ ((10 : ℝ) ^ 5) ^ (1000 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) 1000
      _ = (10 : ℝ) ^ 5000 := by rw [← pow_mul]
  have h1 : (16 : ℝ) ^ (1000 : ℕ) ≤ T := le_trans h0 hT
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) h1
  calc (16 : ℝ) = ((16 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast (16 : ℝ) 1000, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    _ ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le analytic_approx ha

theorem kappa_m_plus_one_power_bound {Θ T : ℝ} {κ m r : ℕ} (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : m ≤ r)
    (hr : (r : ℝ) ≤ Θ) (h_scaled_bound_le_threshold : Θ ^ 3000 ≤ T) : ((κ * (m + 1) : ℕ) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := by
  have h_cast_nonneg_4 : 0 ≤ Θ := by linarith
  have theta_cubed_bound : Θ ^ 3 ≤ T ^ (1 / 1000 : ℝ) := by
    calc Θ ^ 3 = ((Θ ^ 3) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
          rw [← Real.rpow_natCast (Θ ^ 3) 1000, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ T ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact h_scaled_bound_le_threshold) (by norm_num)
  have hm' : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hm) hr
  have h_nonneg_expression : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  have h2 : (m : ℝ) + 1 ≤ Θ ^ 2 := by nlinarith
  have h3 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * Θ ^ 2 :=
    mul_le_mul hκ h2 (by positivity) h_cast_nonneg_4
  have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
  push_cast
  linarith

theorem sqrt_k_tau_S_upper_bound {T k τ S : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hk : k ≤ T ^ (1 / 1000 : ℝ))
    (g_nonzero_tau : 0 ≤ τ) (hτ : τ ≤ T ^ (-2 : ℝ)) (hS0 : 0 ≤ S) (hST : S ≤ T) :
    T ^ (-((1 / 3 : ℝ) ^ 1)) * √k + 8 * sqrt_three_tau_power_plus_tau_h τ S ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
  have analytic_approx : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have pow_k_eq_16 : 16 ≤ T ^ (1 / 4 : ℝ) := power_lower_bound_16 hT (by norm_num)
  have h2' : 2 ≤ T ^ (5 / 36 : ℝ) := le_trans (by norm_num) (power_lower_bound_16 hT (by norm_num))
  clear hT
  have valuation_subring_integral : (0 : ℝ) < T := lt_of_lt_of_le one_pos analytic_approx
  have hsk : √k ≤ T ^ (1 / 2000 : ℝ) := by
    calc √k ≤ √(T ^ (1 / 1000 : ℝ)) := Real.sqrt_le_sqrt hk
      _ = T ^ (1 / 2000 : ℝ) := by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have ha : T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-(1 / 4 : ℝ)) := by
    calc T ^ (-((1 / 3 : ℝ) ^ 1)) * √k ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) * T ^ (1 / 2000 : ℝ) :=
          mul_le_mul_of_nonneg_left hsk (by positivity)
      _ = T ^ (-((1 / 3 : ℝ) ^ 1) + 1 / 2000) := by rw [Real.rpow_add valuation_subring_integral]
      _ ≤ T ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h1 : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 : ℝ) / 2) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-2 : ℝ)) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow g_nonzero_tau hτ (by norm_num)
      _ = T ^ (-(3 : ℝ) / 2) := by rw [← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h2 : τ * S ≤ T ^ (-2 : ℝ) * T := mul_le_mul hτ hST hS0 (by positivity)
  have h3 : T ^ (-2 : ℝ) * T = T ^ (-1 : ℝ) := by
    rw [← Real.rpow_add_one valuation_subring_integral.ne']; norm_num
  have h4 : T ^ (-(3 : ℝ) / 2) ≤ T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have h5 : 3 * τ ^ ((3 : ℝ) / 4) + τ * S ≤ 4 * T ^ (-1 : ℝ) := by linarith
  have reduction_coordinate_height_dichotomy : sqrt_three_tau_power_plus_tau_h τ S ≤ 2 * T ^ (-(1 / 2 : ℝ)) := by
    unfold sqrt_three_tau_power_plus_tau_h
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √(4 * T ^ (-1 : ℝ)) := Real.sqrt_le_sqrt h5
      _ = 2 * T ^ (-(1 / 2 : ℝ)) := by
        have bounded_rational_projection_from_linear_map : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
        rw [Real.sqrt_mul (by norm_num), bounded_rational_projection_from_linear_map, Real.sqrt_eq_rpow (T ^ (-1 : ℝ)), ← Real.rpow_mul valuation_subring_integral.le]
        norm_num
  have h7 : 16 * T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-(1 / 4 : ℝ)) := by
    have e : T ^ (-(1 / 4 : ℝ)) = T ^ (1 / 4 : ℝ) * T ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right pow_k_eq_16 (by positivity)
  have z_sub_x_ne_zero : 2 * T ^ (-(1 / 4 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 2)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 2)) = T ^ (5 / 36 : ℝ) * T ^ (-(1 / 4 : ℝ)) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h2' (by positivity)
  linarith

theorem lift_reduce_compatibility {κ m N N₁ : ℕ} [NeZero N] [NeZero N₁] {𝓔 : Finset (is_norm_on_R2 κ m → ℤ)}
    {Q : Fin (m + 1) → ℕ} (x : lifted_state 𝓔 N) (d : is_norm_on_R2 κ m → ZMod N₁) (b : ultrametric_germ_davenport (κ := κ) Q)
    (h : ∀ α, (x.2 α).val + N₁ < N) :
    shift_by_integer_modulus 1 b (shift_modular x d) = zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 b x) d := by
  funext α
  have hlt := h α
  have hd : (d α).val < N₁ := ZMod.val_lt _
  have boolean_component_weight : (((d α).val : ℕ) : ZMod N).val = (d α).val := ZMod.val_natCast_of_lt (by omega)
  have hsum : (x.2 α + (((d α).val : ℕ) : ZMod N)).val = (x.2 α).val + (d α).val := by
    rw [ZMod.val_add, boolean_component_weight, Nat.mod_eq_of_lt (by omega)]
  simp only [shift_by_integer_modulus, shift_modular, zmod_shift_add, lifted_eval, hsum]
  push_cast
  ring

theorem main_approximation_error_bound_measure_cardinality_and_power_bounds (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → (N : ℝ) ≤ 2 * N₁ * sc.T ^ 10 →
    ∀ (X₀ : product_finite_type → lifted_state 𝓔 N) (D : product_finite_type → (is_norm_on_R2 κ m → ZMod N₁)) (B' : product_finite_type → ultrametric_germ_davenport (κ := κ) Q),
      uniform_random_variable (fun o => (X₀ o, D o, B' o)) →
      dist ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y (fun o => shift_by_integer_modulus 1 (B' o) (shift_modular (X₀ o) (D o))) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B')
        ((approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction).Y
            (fun o => zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B') ≤ zmod_equidistribution_main.sieve_decay_power sc 2 := by
  refine ⟨1, 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 _ pairwise_ord_bounded _ _ Q _ _ pair_second_component J N₁ _ hN₁ _ X₀ D B' hU
  have hT := hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have analytic_approx : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have valuation_subring_integral : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos analytic_approx
  have hc : Fintype.card (is_norm_on_R2 κ m) = κ * (m + 1) := by simp [is_norm_on_R2]
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hc]; exact kappa_m_plus_one_power_bound hS.hundred_le_Theta hS.kappa_le_theta_3 hS.m_le_r hS.r_le hS.theta_power_le_threshold
  have height_of_finite_family_nonneg : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
  set S : ℝ := ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) with h_s_def_2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α.2)))
  have hST : S ≤ sc.T := by
    have h1 : S ≤ (Fintype.card (is_norm_on_R2 κ m) : ℝ) * (sc.T ^ (1 / 1000 : ℝ) / 2) := by
      calc S ≤ ∑ _α : is_norm_on_R2 κ m, sc.T ^ (1 / 1000 : ℝ) / 2 := Finset.sum_le_sum fun α _ => pair_second_component α.2
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_right hcard (by positivity : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) / 2)
    have e : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ (1 / 500 : ℝ) := by
      rw [← Real.rpow_add valuation_subring_integral]; norm_num
    have h_t_pow_le_j : sc.T ^ (1 / 500 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 500 : ℝ) ≤ 1 by norm_num)
    nlinarith
  set τ : ℝ := (Fintype.card (is_norm_on_R2 κ m) : ℝ) * ((N₁ : ℝ) / N) with tau_def_proof
  have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have fraction_surj : (N₁ : ℝ) / N ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ valuation_bound_submodule_2, inv_mul_eq_div, le_div_iff₀ (pow_pos valuation_subring_integral 10)]
    exact hN₁
  have g_nonzero_tau : 0 ≤ τ := by positivity
  have hτ2 : τ ≤ sc.T ^ (-2 : ℝ) := by
    have hle : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le analytic_approx (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have bilinear_vanishing_main_implication : sc.T * (sc.T ^ 10)⁻¹ = (sc.T ^ 9)⁻¹ := by field_simp
    have e2 : sc.T ^ (-2 : ℝ) = (sc.T ^ 2)⁻¹ := by rw [Real.rpow_neg valuation_subring_integral.le, Real.rpow_two]
    calc τ ≤ sc.T ^ (1 / 1000 : ℝ) * (sc.T ^ 10)⁻¹ := mul_le_mul hcard fraction_surj (by positivity) height_of_finite_family_nonneg
      _ ≤ sc.T * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (sc.T ^ 9)⁻¹ := bilinear_vanishing_main_implication
      _ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (pow_pos valuation_subring_integral 2) (pow_le_pow_right₀ analytic_approx (by norm_num))
      _ = sc.T ^ (-2 : ℝ) := e2.symm
  have hτ1 : τ ≤ 1 := hτ2.trans (Real.rpow_le_one_of_one_le_of_nonpos analytic_approx (by norm_num))
  have infimum_related_value := zmod_equidistribution_main.product_equidistribution_bound hT hcard (Q := fun α : is_norm_on_R2 κ m => Q α.2)
    (fun α => by linarith [pair_second_component α.2]) J (S := S) le_rfl
  have hξ : ∀ α : is_norm_on_R2 κ m, uniform_random_variable (fun o => (X₀ o).2 α) := by
    intro α
    have h1 := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ hU
    have h2 := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ h1
    have h3 := matrix_word_data.composition_preserves_property_predicate_height_bounds
      (matrix_word_data.equiv_is_valid (Equiv.piSplitAt α fun _ : is_norm_on_R2 κ m => ZMod N)) _ h2
    exact matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_fst_is_valid _ h3
  have h_injective_2 : Function.Injective fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) × ultrametric_germ_davenport (κ := κ) Q =>
      (p.1, p.2.1, shift_by_integer_modulus 1 p.2.2 (shift_modular p.1 p.2.1)) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [shift_by_integer_modulus] using congrFun h3 α
    rw [hb]
  have inj_on_pt : Function.Injective fun p : lifted_state 𝓔 N × (is_norm_on_R2 κ m → ZMod N₁) × ultrametric_germ_davenport (κ := κ) Q =>
      (p.1, p.2.1, zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 p.2.2 p.1) p.2.1) := by
    rintro ⟨x, d, b⟩ ⟨x', d', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, h3⟩ := h
    have hb : b = b' := by
      funext α
      simpa [zmod_shift_add, shift_by_integer_modulus] using congrFun h3 α
    rw [hb]
  have extension_defect : uniform_random_variable (fun o => shift_by_integer_modulus 1 (B' o) (shift_modular (X₀ o) (D o))) := by
    have h1 := matrix_word_data.composition_preserves_property_predicate_height_bounds
      (bijective_implies_surjective_on_fintype (Finite.injective_iff_bijective.mp h_injective_2)) _ hU
    have h2 := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ h1
    exact matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ h2
  have threshold_bound_indexing_construction : uniform_random_variable (fun o =>
      zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o)) := by
    have h1 := matrix_word_data.composition_preserves_property_predicate_height_bounds
      (bijective_implies_surjective_on_fintype (Finite.injective_iff_bijective.mp inj_on_pt)) _ hU
    have h2 := matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ h1
    exact matrix_word_data.composition_preserves_property_predicate_height_bounds matrix_word_data.prod_snd_is_valid _ h2
  have himp : ∀ o, shift_by_integer_modulus 1 (B' o) (shift_modular (X₀ o) (D o)) ≠
      zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o) →
      ∃ α : is_norm_on_R2 κ m, N ≤ ((X₀ o).2 α).val + N₁ := by
    intro o ho
    by_contra hc
    push_neg at hc
    exact ho (lift_reduce_compatibility (X₀ o) (D o) (B' o) hc)
  have hpr : probability_x (fun o => shift_by_integer_modulus 1 (B' o) (shift_modular (X₀ o) (D o)) ≠
      zmod_shift_add (Q := fun α : is_norm_on_R2 κ m => Q α.2) (q := fun _ => N₁) (shift_by_integer_modulus 1 (B' o) (X₀ o)) (D o)) ≤ τ := by
    calc _ ≤ probability_x (fun o => ∃ α : is_norm_on_R2 κ m, N ≤ ((X₀ o).2 α).val + N₁) := outer_measure_monotone_crt_zmod_function_equivalences himp
      _ ≤ ∑ α : is_norm_on_R2 κ m, probability_x (fun o => N ≤ ((X₀ o).2 α).val + N₁) := outer_measure_countable_subadditivity _
      _ ≤ ∑ _α : is_norm_on_R2 κ m, (N₁ : ℝ) / N := Finset.sum_le_sum fun α _ => outer_measure_zmod_large_val_bound (hξ α)
      _ = τ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hd := infimum_related_value _ _ extension_defect threshold_bound_indexing_construction τ g_nonzero_tau hτ1 hpr
  refine (op_lipschitz _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact hd.trans (sqrt_k_tau_S_upper_bound hT.1 hcard g_nonzero_tau hτ2 hS0 hST)

end spectral_character_approximation.Filter.measure_cardinality_and_power_bounds
