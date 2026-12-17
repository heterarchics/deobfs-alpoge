import Proofs.modular_form_differentiability

set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.extended_scheme_height_properties
open bounded_height_framework_2.gaussian_theta_transformations Matrix Complex MvPolynomial

theorem mod_rep_exists (g M : ℕ) (hM : 0 < M) : vanishing_of_twisted_eval g M hM := by
  obtain ⟨hdesc, gaussian_transformations⟩ := main_composite_theorem_gaussian_theta_transformations alternative_main_conclusion
    main_structural_result_proved main_convergence_prop_gaussian_theta_transformations_2 main_result_21
    galois_equivariance_implies_polynomial_action_gaussian_theta_transformations_3 main_result_gaussian_theta_transformations_24
    (fun g M => main_result_gaussian_theta_transformations_17 (g := g) (M := M)) main_result_gaussian_theta_transformations_18
    fourier_uniqueness_theorem (fun g M => main_result_gaussian_theta_transformations_2 (g := g) (M := M))
    subfield_span_property_holds main_theorem_gaussian_theta_transformations_3 main_result_97
  exact main_implication_vanishing_gaussian_theta_transformations_2 closure_under_ring_maps_and_twists_gaussian_theta_transformations_2 g M hM (hdesc g M) (gaussian_transformations g M hM)

theorem int_mod_decomposition {L : ℕ} (hL : 0 < L) (y : ℤ) : ∃ (a : Fin L) (p : ℤ), y = (a : ℕ) + L * p := by
  have hz : (0 : ℤ) < L := by exact_mod_cast hL
  have h1 := Int.emod_lt_of_pos y hz
  have h2 := Int.emod_nonneg y hz.ne'
  refine ⟨⟨(y % L).toNat, by omega⟩, y / L, ?_⟩
  show y = ((y % L).toNat : ℤ) + _
  rw [Int.toNat_of_nonneg h2, Int.emod_add_mul_ediv]

theorem galois_action_preserves_algebraic_structure : galois_action_property_matrix_quadratic_form_bounds := by
  intro g
  obtain ⟨M₂, p₂, h₂⟩ := zero_locus_covering_property_holds g
  refine ⟨4 * M₂, by positivity, fun L hL hd σ k hk τ hτ => ?_⟩
  have two_le_W3_two_pow_2 : 4 ∣ L := dvd_trans ⟨M₂, rfl⟩ hd
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  obtain ⟨⟨k', hk'⟩, t, eval2_hom_from_base⟩ := int_mod_decomposition (L := 2 * L ^ 2) (by positivity) k
  have h_k_eq : (k : ℂ) = k' + 2 * L ^ 2 * t := by exact_mod_cast eval2_hom_from_base
  have hσ : ∀ n : ℤ, σ (ex (n / (2 * L ^ 2))) = ex (n * k / (2 * L ^ 2)) := by
    intro n
    rw [div_eq_mul_one_div, exp_integer_power, map_zpow₀, hk, ← exp_integer_power, mul_div_assoc]
  have h_pos_zero_two : σ (root_of_unity_gaussian_theta_transformations L 1) = root_of_unity_gaussian_theta_transformations L k' := by
    have e1 : root_of_unity_gaussian_theta_transformations L 1 = ex ((2 : ℤ) / (2 * L ^ 2)) := by
      rw [root_of_unity_gaussian_theta_transformations, ex]; congr 1; push_cast; field_simp
    rw [e1, hσ, root_of_unity_gaussian_theta_transformations, ex, exp_eq_exp_iff_exists_int]
    refine ⟨2 * t, ?_⟩
    rw [h_k_eq]; push_cast; field_simp
  have hcop : Nat.Coprime k' L := by
    have hp : IsPrimitiveRoot (root_of_unity_gaussian_theta_transformations L 1) (L ^ 2) := by
      have := Complex.isPrimitiveRoot_exp (L ^ 2) (by positivity)
      simpa [root_of_unity_gaussian_theta_transformations] using this
    have hq := hp.map_of_injective (f := σ) σ.injective
    have e : root_of_unity_gaussian_theta_transformations L k' = root_of_unity_gaussian_theta_transformations L 1 ^ k' := by
      rw [root_of_unity_gaussian_theta_transformations, root_of_unity_gaussian_theta_transformations, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [h_pos_zero_two, e] at hq
    exact Nat.Coprime.coprime_dvd_right (dvd_pow_self L two_ne_zero)
      ((hp.pow_iff_coprime (by positivity) k').1 hq)
  obtain ⟨w, hw⟩ := equivariant_permutation_exists_gaussian_theta_transformations_3 g L hL k' hcop
  have hε : ∀ c : derivation_rank_kernel_structure g L, twisting_factor L k' c ≠ 0 := fun c => exp_ne_zero _
  obtain ⟨T, hT, hχ⟩ := nonvanishing_on_divisible_level_holds g L hL two_le_W3_two_pow_2 τ hτ
  have hχ' : ∀ c ∈ T, theta_series_zero_linear_term L τ c ≠ 0 := by
    rw [product_of_variables_gaussian_theta_transformations, map_prod, Finset.prod_ne_zero_iff] at hχ
    exact fun c hc => by simpa [eval_tau_at_c] using hχ c hc
  obtain ⟨τ', hτ', s, e⟩ := h₂ L hL (dvd_trans ⟨4, by ring⟩ hd)
    (fun c => σ (theta_series_zero_linear_term L τ (w.symm c)) / twisting_factor L k' (w.symm c))
    (fun P hP => by
      have := mod_rep_exists g L hL σ k' hcop h_pos_zero_two w hw τ hτ 0 (rename Sum.inl P) (by
        rintro _ ⟨ρ, hρ, z, s, r, rfl⟩
        have := hP _ ⟨ρ, hρ, s, rfl⟩
        rw [aeval_rename]
        exact this)
      rw [eval_rename] at this
      exact this)
    ⟨_, finset_preservation_under_sigma_permutation g L hL k' two_le_W3_two_pow_2 hcop w hw T hT, by
      rw [product_of_variables_gaussian_theta_transformations, map_prod, Finset.prod_map, Finset.prod_ne_zero_iff]
      intro c hc
      simpa [hε] using hχ' c hc⟩
  have e' : ∀ c, σ (theta_series_zero_linear_term L τ c) = twisting_factor L k' c * (s * theta_series_zero_linear_term L τ' (w c)) := by
    intro c
    have := congrFun e (w c)
    simp only [Equiv.symm_apply_apply, Pi.smul_apply, smul_eq_mul, eval_tau_at_c] at this
    rw [← this, mul_div_cancel₀ _ (hε c)]
  refine ⟨τ', hτ', s, fun h0 => ?_, fun y => ?_⟩
  · obtain ⟨c, hc, -⟩ := hT.2.2.2 (show ((0, 0) : (Fin g → ℕ) × (Fin g → ℕ)) ∈ _ from fun j => by simp)
    have := e' c
    rw [h0, zero_mul, mul_zero, map_eq_zero] at this
    exact hχ' c hc this
  · choose a p hp using fun j => int_mod_decomposition hL (-y (.inr j))
    choose b q hq using fun j => int_mod_decomposition hL (y (.inl j))
    have hp' : ∀ j, -(y (.inr j) : ℂ) = (a j : ℕ) + L * p j := fun j => by exact_mod_cast hp j
    have hq' : ∀ j, (y (.inl j) : ℂ) = (b j : ℕ) + L * q j := fun j => by exact_mod_cast hq j
    have h_block_mul_vec : ∀ j, ((fromBlocks (k • 1) 0 0 1 : real_matrix g ℤ) *ᵥ y) (.inl j) = k * y (.inl j) := by
      intro j; simp [fromBlocks_mulVec, smul_mulVec]
    have yr : ∀ j, ((fromBlocks (k • 1) 0 0 1 : real_matrix g ℤ) *ᵥ y) (.inr j) = y (.inr j) := by
      intro j; simp [fromBlocks_mulVec]
    have hdm : ∀ j, ((k' * (b j : ℕ) % L : ℕ) : ℂ) + L * ((k' * (b j : ℕ) / L : ℕ) : ℂ) = k' * (b j : ℕ) :=
      fun j => by exact_mod_cast Nat.mod_add_div (k' * (b j : ℕ)) L
    rw [formula_submodule_weight_bounds τ _ (a, b) p q (fun j => by push_cast; field_simp; linear_combination hp' j)
        (fun j => by push_cast; field_simp; linear_combination hq' j),
      formula_submodule_weight_bounds τ' _ (w (a, b)) p (fun j => ((k' * (b j : ℕ) / L : ℕ) : ℤ) + 2 * L * t * (b j : ℕ) + k * q j)
        (fun j => by
          rw [hw, yr]; show _ = ((a j : ℕ) : ℂ) / L + _
          push_cast; field_simp; linear_combination hp' j)
        (fun j => by
          rw [hw, h_block_mul_vec]; show _ = ((k' * (b j : ℕ) % L : ℕ) : ℂ) / L + _
          have := hdm j
          generalize (k' * (b j : ℕ) % L : ℕ) = u at this ⊢
          generalize (k' * (b j : ℕ) / L : ℕ) = v at this ⊢
          push_cast; field_simp
          linear_combination (k : ℂ) * hq' j - this + ((b j : ℕ) : ℂ) * h_k_eq),
      map_mul, e']
    have e1 : ∑ j, (((((y (.inr j) : ℚ) / L : ℚ)) : ℂ) * ((((y (.inl j) : ℚ) / L : ℚ)) : ℂ) / 2 +
        ((a j : ℕ) : ℂ) / L * q j) =
        ((∑ j, (y (.inr j) * y (.inl j) + 2 * L * (a j : ℕ) * q j) : ℤ) : ℂ) / (2 * L ^ 2) := by
      push_cast
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    rw [e1, hσ, ← mul_assoc, mul_left_comm]
    congr 2
    rw [twisting_factor, ex, ex, ← exp_add, exp_eq_exp_iff_exists_int]
    refine ⟨-∑ j, 2 * t * (a j : ℕ) * (b j : ℕ), ?_⟩
    simp only [h_block_mul_vec, yr, hw, cone_element_scalar_mult]
    rw [← mul_add, mul_comm _ (2 * (Real.pi : ℂ) * I), ← mul_add]
    congr 1
    rw [Int.cast_neg, Int.cast_sum, Int.cast_sum, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    generalize (k' * (b j : ℕ) / L : ℕ) = v
    push_cast; field_simp; ring

end matrix_quadratic_form_bounds.extended_scheme_height_properties
