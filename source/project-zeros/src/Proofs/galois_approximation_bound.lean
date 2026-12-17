module
public import Proofs.galois_field_construction_2
public import Proofs.twist_house_invariance
public import Proofs.independent_family_cone
public import Proofs.projection_contraction_props
public import Proofs.additive_combinatorics_sieve
public import Proofs.family_independence_lemmas
public import Proofs.probabilistic_independence_bounds_4

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace additive_combinatorics_sieve.Field.field_galois_approximation
open entropy_decomposition_determinant normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds additive_combinatorics_sieve.Field

theorem approximation_bound_additive_combinatorics_sieve (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : main_separation_property L) :
    ∃ cS : ℕ, ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (approximation_step_frobenius_approximation_convergence : L ≃ₐ[ℚ] L) {σ : Type} [Fintype σ]
    [DecidableEq σ] (S : σ → CoefficientData g) (hi : σ → ℝ) (q : σ → ℕ) [∀ α, NeZero (q α)]
    (J : ∀ α, w.field_sieve_data sc approximation_step_frobenius_approximation_convergence (q α) (S α).iterative_join) (p : place_type_measure_minkowski_constructions L) (s : σ → ℝ)
    (ST : auxiliary_structure_for_main_construction w sc g approximation_step_frobenius_approximation_convergence S hi q J p s cS),
    (∀ α, (S α).morphism_structure (hi α)) → (∀ α i, (S α).f i ≤ sc.n) → ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    (Fintype.card σ : ℝ) ≤ sc.T → (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (U : ∀ α, product_finite_type → vec_mod_q w.D (ST.exponent_bound α)) (divisibility_witness : ∀ α, product_finite_type → vec_mod_q w.D (ST.D α * ST.h ^ 2)),
      uniform_random_variable (fun ω α => (U α ω, divisibility_witness α ω)) →
      dist ((w.pair_equiv_fin_mul p).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) U ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness))
        ((w.pair_equiv_fin_mul p).base_point (w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal)
            (fun α => w.elementary_row_map approximation_step_frobenius_approximation_convergence (U α) fun o => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence (divisibility_witness α) o)) ⊞₂
          w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness)) ≤
        Fintype.card σ * g.β / sc.T ^ 3 := by
  obtain ⟨c, hc⟩ := main_galois_module_estimate L hS
  refine ⟨c, ?_⟩
  intro w sc g approximation_step_frobenius_approximation_convergence σ _ _ S hi q _ J p s ST h_remaining_16 hf wronskian_vanishing_membership hcard hs π pi_ne_zero_2 aeval_ne_zero h_irred_factor hπi U divisibility_witness hU
  obtain ⟨h_omega_ge_half, hn', h_log_ratio, hY', hT'⟩ := ST.h_sc_conditions
  have sieve_card_bound : w.full_approximation_property_field_sieve_construction c ST.sc' g := ST.param_constraints_2
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_indep_family_2 : sc.T ≤ sc.T ^ 3 := by
    have h3 : 0 ≤ sc.T * (sc.T - 1) * (sc.T + 1) :=
      mul_nonneg (mul_nonneg valuation_subring_integral.le (by linarith)) (by linarith)
    nlinarith [h3]
  have valuation_bound_9 : (1 : ℝ) ≤ ST.sc'.T := by rw [hT']; linarith
  have hβ : 0 < g.β := by
    obtain ⟨-, -, h_bound_122, -⟩ := sieve_card_bound.1.2
    exact lt_of_lt_of_le (pow_pos (by linarith) _) h_bound_122
  have h_poly_coeff_nonneg : 0 < g.β * ST.sc'.T := mul_pos hβ (by linarith)
  have h_theta : ((p.1.P : ℕ) : ℝ) ≤ ST.sc'.T := by rw [hT']; exact wronskian_vanishing_membership.trans h_indep_family_2
  have house_le_t : NumberField.house (π : L) ≤ ST.sc'.T := by rw [hT']; exact h_irred_factor.trans h_indep_family_2
  have h_house_bound_2 : NumberField.house ((π : L)⁻¹) ≤ ST.sc'.T := by rw [hT']; exact hπi.trans h_indep_family_2
  have hIn : w.tendsto_to_zero_transverse_tendsto ST.sc'.ω := sieve_card_bound.2.2.1.2.1
  have supported_by_k_3 : w.supported_by_K_only ^ 10 ≤ sc.T ^ 3 := by rw [← hT']; exact sieve_card_bound.2.2.2
  have hd : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have h_supported_by_k_2 : (1 : ℝ) ≤ w.supported_by_K_only := moller_column_decomposition.trans hd
  have c_lt_length : w.supported_by_K_only ≤ sc.T := by
    by_contra h
    push_neg at h
    have h1 : sc.T ^ 10 < w.supported_by_K_only ^ 10 := pow_lt_pow_left₀ h valuation_subring_integral.le (by norm_num)
    have h2 : sc.T ^ 3 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    linarith
  have open_set_result : w.supported_by_K_only ^ 4 ≤ sc.T ^ 2 := by
    by_contra h
    push_neg at h
    have h1 : (sc.T ^ 2) ^ 5 < (w.supported_by_K_only ^ 4) ^ 5 := pow_lt_pow_left₀ h (by positivity) (by norm_num)
    have h2 : (w.supported_by_K_only ^ 10) ^ 2 ≤ (sc.T ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) supported_by_k_3 2
    have h3 : sc.T ^ 6 ≤ sc.T ^ 10 := pow_le_pow_right₀ analytic_approx (by norm_num)
    rw [← pow_mul, ← pow_mul] at h1 h2
    norm_num at h1 h2
    linarith
  have h_antidiag_card_bound : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ ST.sc'.T := by
    rw [hT']
    have h1 : (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul (hd.trans c_lt_length) (by linarith) (by positivity) valuation_subring_integral.le
    nlinarith
  have h_house_bound_5 : ∀ α, 4 * (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 * NumberField.house (π : L) *
      ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ ST.sc'.τ * ST.exponent_bound α := by
    intro α
    have height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ NumberField.house (π : L) := NumberField.house_nonneg _
    have a1 : (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 ≤ w.supported_by_K_only ^ 4 := by
      calc (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 ≤ w.supported_by_K_only * w.supported_by_K_only ^ 3 :=
            mul_le_mul_of_nonneg_right hd (by positivity)
        _ = w.supported_by_K_only ^ 4 := by ring
    have hk : (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 3 := by
      calc (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 * NumberField.house (π : L) ≤ sc.T ^ 2 * sc.T :=
            mul_le_mul (a1.trans open_set_result) h_irred_factor height_bound_with_discriminant_height_and_lattice_definitions (by positivity)
        _ = sc.T ^ 3 := by ring
    have zero_character_bounded_denominator : (0 : ℝ) ≤ ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    calc 4 * (Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 * NumberField.house (π : L) * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ)
        = 4 * ((Fintype.card w.D : ℝ) * w.supported_by_K_only ^ 3 * NumberField.house (π : L)) *
          ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by ring
      _ ≤ 4 * sc.T ^ 3 * ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) := by gcongr
      _ ≤ ST.sc'.τ * ST.exponent_bound α := ST.h_sieve_bound_3 α
  have hf' : ∀ α i, (S α).f i ≤ ST.sc'.n := by rw [hn']; exact hf
  have hs' : ∀ α, s α = 0 ∨ g.β / ST.sc'.T ≤ s α ∧ s α ≤ g.β * ST.sc'.T := by
    intro α
    rcases hs α with h | ⟨h1, h2⟩
    · exact Or.inl h
    · right
      rw [hT']
      exact ⟨le_trans (div_le_div_of_nonneg_left hβ.le valuation_subring_integral h_indep_family_2) h1,
        h2.trans (mul_le_mul_of_nonneg_left h_indep_family_2 hβ.le)⟩
  obtain ⟨span_of_rational_lattice, h_val_bound_6⟩ : ∃ span_of_rational_lattice : Finset σ → ∀ α, product_finite_type → vec_mod_q w.D (ST.exponent_bound α), span_of_rational_lattice = fun A α =>
      if α ∈ A then w.elementary_row_map approximation_step_frobenius_approximation_convergence (U α) (fun o => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence (divisibility_witness α) o)) else U α := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Finset σ → σ ⊕ σ → product_finite_type → 𝓞 L,
      V = fun A k => k.elim (fun α => w.twisted_module_map 1 (span_of_rational_lattice A α)) (fun α => w.twisted_module_map 1 (divisibility_witness α)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : Finset σ → w.W.M.F, x = fun A => span_of_finset_pairwise Finset.univ fun k : σ ⊕ σ => k.elim
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.torsion_character_quotient_representation α).Y (span_of_rational_lattice A α))
      (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.is_special_element_def α).Y (divisibility_witness α)) := ⟨_, rfl⟩
  have h_intro_22 : ∀ A : Finset σ, uniform_random_variable (fun ω α => (span_of_rational_lattice A α ω, divisibility_witness α ω)) := by
    intro A
    let e : (∀ α, vec_mod_q w.D (ST.exponent_bound α) × vec_mod_q w.D (ST.D α * ST.h ^ 2)) ≃
        (∀ α, vec_mod_q w.D (ST.exponent_bound α) × vec_mod_q w.D (ST.D α * ST.h ^ 2)) :=
      { toFun := fun t α => (if α ∈ A then add_basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (t α).1 (-(π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (t α).2))
            else (t α).1, (t α).2)
        invFun := fun t α => (if α ∈ A then (t α).1 - basis_repr_to_zmod (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (ST.exponent_bound α) (-(π * lift_vec_to_O (w.basis_poly_term approximation_step_frobenius_approximation_convergence) (t α).2))
            else (t α).1, (t α).2)
        left_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, add_basis_repr_to_zmod]
        right_inv := fun t => by
          funext α
          by_cases h : α ∈ A <;> simp [h, add_basis_repr_to_zmod] }
    have h := independent_family_measure.indep_equiv_map hU e
    convert h using 2 with ω
    funext α
    by_cases hα : α ∈ A <;> simp [h_val_bound_6, e, hα, main_construction_data_additive_combinatorics_sieve.elementary_row_map, main_construction_data_additive_combinatorics_sieve.twisted_module_map]
  have h_lift_preserves_pair : ∀ A α, uniform_random_variable (span_of_rational_lattice A α) ∧ uniform_random_variable (divisibility_witness α) ∧ Indep (span_of_rational_lattice A α) (divisibility_witness α) := fun A α =>
    indep_pair_iff_probabilistic_independence_bounds_3.1 ((indep_pi_iff.1 (h_intro_22 A)).1 α)
  have pred_trace : ∀ A, w.good_reduction_element ST.sc' (restrict_to_automorphism approximation_step_frobenius_approximation_convergence fun k : σ ⊕ σ => k.elim
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 0)
      (fun α => weighted_indicator_sum_additive_combinatorics_sieve g (S α) (hi α) (s α) ((p.1.P : ℕ)) (g.β * ST.sc'.T) 1)) (V A) (x A) := by
    intro A
    rw [hV, hx]
    exact ST.h_main_bound_8 (span_of_rational_lattice A) divisibility_witness (fun α => (h_lift_preserves_pair A α).1) (fun α => (h_lift_preserves_pair A α).2.1)
  have apply_extension : ∀ A : Finset σ, ∀ P' ∈ ST.sc'.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P' : ℕ) ^ ST.sc'.n),
      w.evasion_condition_field_sieve_construction_2 P' ST.sc'.n (ST.sc'.τ / 4) E (V A) := by
    intro A P' hP'
    let mod_p_ring_hom : σ ⊕ σ → ℕ := fun k => k.elim ST.exponent_bound (fun α => ST.D α * ST.h ^ 2)
    haveI q_in_weight_submodule : ∀ k, NeZero (mod_p_ring_hom k) := fun k => by
      cases k with
      | inl α => exact ST.ne_zero_all α
      | inr α => exact ST.h_d_h_sq_ne_zero α
    let X : (k : σ ⊕ σ) → product_finite_type → vec_mod_q w.D (mod_p_ring_hom k) := fun k => match k with
      | .inl α => span_of_rational_lattice A α
      | .inr α => divisibility_witness α
    let e : (∀ α, vec_mod_q w.D (ST.exponent_bound α) × vec_mod_q w.D (ST.D α * ST.h ^ 2)) ≃ (∀ k, vec_mod_q w.D (mod_p_ring_hom k)) :=
      { toFun := fun t k => match k with
          | .inl α => (t α).1
          | .inr α => (t α).2
        invFun := fun u α => (u (.inl α), u (.inr α))
        left_inv := fun t => rfl
        right_inv := fun u => by
          funext k
          cases k <;> rfl }
    have hX : uniform_random_variable fun ω k => X k ω := by
      have h := independent_family_measure.indep_equiv_map (h_intro_22 A) e
      convert h using 2 with ω
      funext k
      cases k <;> rfl
    have h_weighted_homog_sum : P' ∈ w.multiplicative_submultiplicative := hIn (Finset.mem_coe.2 hP')
    have h_diag : (P' : ℝ) ≤ ST.sc'.Y := (ST.sc'.scaled_component_has P' hP').2
    have hP2 : (2 : ℝ) ≤ (P' : ℝ) := by exact_mod_cast P'.2.two_le
    have log_height_nonneg : 0 < ST.sc'.Y := by linarith
    have map_witt_vector_eq : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ ST.sc'.Y ^ ST.sc'.n := by
      push_cast
      exact pow_le_pow_left₀ (by linarith) h_diag _
    have hτ1 : ST.sc'.τ ≤ 1 := by
      refine ST.τ''.2.2.2.trans ?_
      exact inv_le_one_of_one_le₀ (one_le_pow₀ analytic_approx)
    have g_nonzero_tau : 0 < ST.sc'.τ := ST.sc'.tau_positive_2
    have h_det_norm_lower_bound : ∀ k, 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n ≤ ST.sc'.τ * (mod_p_ring_hom k : ℝ) := by
      intro k
      cases k with
      | inl α =>
        have h1 := ST.cardinality_bound_7 α
        have h2 := ST.scaled_bound_inequality α
        have h3 : ((ST.D α * ST.h ^ 2 : ℕ) : ℝ) ≤ (ST.exponent_bound α : ℝ) :=
          le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ valuation_bound_9)) h2
        exact h1.trans (mul_le_mul_of_nonneg_left h3 g_nonzero_tau.le)
      | inr α => exact ST.cardinality_bound_7 α
    set B : ℝ := 4 * (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n / ST.sc'.τ with b_def
    have hB0 : 0 < B := by positivity
    have h_y_b : ST.sc'.Y ^ ST.sc'.n ≤ B := by
      rw [b_def, le_div_iff₀ g_nonzero_tau]
      have h_strict_witness : 0 ≤ ST.sc'.Y ^ ST.sc'.n := by positivity
      nlinarith
    have hPQ : (P' : ℕ) ^ ST.sc'.n ≤ ⌈B⌉₊ := by
      have : ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ) ≤ (⌈B⌉₊ : ℝ) := (map_witt_vector_eq.trans h_y_b).trans (Nat.le_ceil _)
      exact_mod_cast this
    have hQ : ∀ k, ⌈B⌉₊ ≤ mod_p_ring_hom k := fun k =>
      Nat.ceil_le.2 ((div_le_iff₀ g_nonzero_tau).2 (by linarith [h_det_norm_lower_bound k]))
    obtain ⟨E, hE⟩ := w.existence_of_modular_bound h_weighted_homog_sum ST.sc'.n ⌈B⌉₊ hPQ hQ X hX
    have ym_lo_le_q : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil _
    have h_log_height_nonneg_2 : (0 : ℝ) < (⌈B⌉₊ : ℝ) := hB0.trans_le ym_lo_le_q
    have h_sum_bound_3 : (Fintype.card w.D : ℝ) * ((P' : ℕ) ^ ST.sc'.n : ℕ) / (⌈B⌉₊ : ℝ) ≤ ST.sc'.τ / 4 := by
      rw [div_le_iff₀ h_log_height_nonneg_2]
      have hBe : ST.sc'.τ / 4 * B = (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := by
        rw [b_def]; field_simp
      calc (Fintype.card w.D : ℝ) * ((((P' : ℕ) ^ ST.sc'.n : ℕ)) : ℝ)
          ≤ (Fintype.card w.D : ℝ) * ST.sc'.Y ^ ST.sc'.n := mul_le_mul_of_nonneg_left map_witt_vector_eq (by positivity)
        _ = ST.sc'.τ / 4 * B := hBe.symm
        _ ≤ ST.sc'.τ / 4 * (⌈B⌉₊ : ℝ) := mul_le_mul_of_nonneg_left ym_lo_le_q (by positivity)
    unfold main_construction_data_additive_combinatorics_sieve.evasion_condition_field_sieve_construction_2 at hE ⊢
    refine ⟨E, hE.1, fun k τ' => ?_⟩
    have h_k_upper_2 : V A k = w.twisted_module_map 1 (X k) := by rw [hV]; cases k <;> rfl
    rw [h_k_upper_2]
    exact (hE.2 k τ').trans h_sum_bound_3
  have key := hc w ST.sc' g sieve_card_bound approximation_step_frobenius_approximation_convergence p h_theta π pi_ne_zero_2 aeval_ne_zero house_le_t h_house_bound_2 σ h_antidiag_card_bound S hi h_remaining_16 hf' s hs' ST.exponent_bound
    (fun α => ST.D α * ST.h ^ 2) ST.y_pow_times_beta_pow_le ST.scaled_bound_inequality h_house_bound_5 ST.log_sum_bound U divisibility_witness hU V
    (fun A α => by
      rw [hV, h_val_bound_6]
      simp only [Sum.elim_inl]
      split_ifs <;> rfl)
    (fun A α => by rw [hV]; rfl) apply_extension x pred_trace
  haveI : w.W.IsDense := w.tomasking_structure.toExt.is_dense_field_ext
  have h_nonpos_special : ∀ (t : ℝ≥0) (y : w.W.M.F), is_nonpositive_on_special_set y → is_nonpositive_on_special_set (t • y) := fun t y hy =>
    (w.tomasking_structure.toExt.norm_add_nonneg_smul).2.2 t y hy
  have hsplit : ∀ A, (g.β * ST.sc'.T).toNNReal • x A =
      w.weighted_operator_sum ST.torsion_character_quotient_representation (fun α => (s α).toNNReal) (span_of_rational_lattice A) ⊞₂ w.weighted_operator_sum ST.is_special_element_def (fun α => (s α).toNNReal) divisibility_witness := by
    intro A
    have hI := independence_of_sum_injections (Z := span_of_rational_lattice A) (Z' := divisibility_witness) (indep_pi_iff.1 (h_intro_22 A)).2 fun α => (h_lift_preserves_pair A α).2.2
    obtain ⟨K, hK, hmem, -⟩ := exists_normed_set_containing_family (W := w.W) hI
      (x := fun k : σ ⊕ σ => k.elim
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.torsion_character_quotient_representation α).Y (span_of_rational_lattice A α))
        (fun α => (s α / (g.β * ST.sc'.T)).toNNReal • (ST.is_special_element_def α).Y (divisibility_witness α))) fun k => by
      cases k with
      | inl α =>
        have hu := (h_lift_preserves_pair A α).1
        simp only [Sum.elim_inl]
        exact ⟨h_nonpos_special _ _ ((ST.torsion_character_quotient_representation α).apply_satisfies _ hu), (fixed_set_of_cocycle_nonempty_closed (X := w.W.M.F) (span_of_rational_lattice A α)).1.smul _ _ ((ST.torsion_character_quotient_representation α).fix _ hu)⟩
      | inr α =>
        have hu := (h_lift_preserves_pair A α).2.1
        simp only [Sum.elim_inr]
        exact ⟨h_nonpos_special _ _ ((ST.is_special_element_def α).apply_satisfies _ hu), (fixed_set_of_cocycle_nonempty_closed (X := w.W.M.F) (divisibility_witness α)).1.smul _ _ ((ST.is_special_element_def α).fix _ hu)⟩
    have h_deg : ∀ α, (g.β * ST.sc'.T).toNNReal * (s α / (g.β * ST.sc'.T)).toNNReal = (s α).toNNReal := by
      intro α
      rw [← Real.toNNReal_mul h_poly_coeff_nonneg.le, mul_div_cancel₀ _ h_poly_coeff_nonneg.ne']
    rw [hx]
    simp only []
    rw [finite_sum_sum_type_decompose hK hmem, smul_dist_add, scalar_mul_sum_commutes, scalar_mul_sum_commutes]
    simp only [main_construction_data_additive_combinatorics_sieve.weighted_operator_sum, Sum.elim_inl, Sum.elim_inr, smul_smul, h_deg]
  have e0 : span_of_rational_lattice ∅ = U := by
    funext α
    simp [h_val_bound_6]
  have e1 : span_of_rational_lattice Finset.univ = fun α => w.elementary_row_map approximation_step_frobenius_approximation_convergence (U α) fun o => -(π * w.twisted_module_map approximation_step_frobenius_approximation_convergence (divisibility_witness α) o) := by
    funext α
    simp [h_val_bound_6]
  rw [hsplit, hsplit, e0, e1] at key
  refine key.trans (le_of_eq ?_)
  rw [hT']
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation
