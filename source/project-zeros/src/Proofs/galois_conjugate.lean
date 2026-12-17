module

public import Proofs.sieve_cone_construction
public import Proofs.sieve_cone_approximation
public import Proofs.sieve_cone_convolution_3
public import Proofs.coordinate_sigma_measurability
public import Proofs.sieve_bound_transfer
public import Proofs.crt_lifting_equiv
public import Proofs.conjugate_unit_difference
public import Proofs.shift_measure_transfer
public import Proofs.cone_sum_triangularization
public import Proofs.smooth_number_mu_bound
public import Proofs.large_sieve_bound_3
public import Proofs.projection_contraction_props
public import Proofs.repr_coefficient_house_bound
public import Proofs.field_galois_approximation_2
public import Proofs.zmod_lift_independence
public import Proofs.top_bound_squared_inequality
public import Proofs.perturbation_approximation_transfer

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem base_main_existence (w₀ : main_construction_data_additive_combinatorics_sieve L) {ϖ : 𝓞 L} (hgen : IntermediateField.adjoin ℚ {((ϖ : 𝓞 L) : L)} = ⊤)
    (hconj : ∀ τ τ' : L ≃ₐ[ℚ] L, τ ≠ τ' → τ • ϖ ≠ τ' • ϖ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : main_construction_data_additive_combinatorics_sieve L, w.tomasking_structure = w₀.tomasking_structure →
    ∀ {ω : prime_weight_structure} {S G : ℝ}, w.ultrafilter_growth_data ω S G → (∀ P ∈ ω.S, C ≤ (P : ℝ)) →
    ∀ {n N k M r : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ) {c₀ : ℝ≥0}, 0 < c₀ → c₀ ≤ 1 →
    (Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S →
    (∀ P ∈ ω.S, r < (P : ℕ)) → ∀ {β₀ : ℝ}, parameter_conditions ω n k f β₀ h η →
    ∀ {q₁ q₂ m : ℕ} [NeZero q₁] [NeZero q₂], q₂ = q₁ * m → C ^ r * S ^ 30 ≤ m → valuation_and_integral_element_tools ω S n q₁ →
    w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₁) →
    w.parameter_size_constraints_complexity_degree_bounds ω S n (fun _ : (Fin N × Fin k × Fin M) × Fin (r + 1) => q₂) →
    bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • combined_weight_element_with_hbar (n := k) f h η r h ν.1.1 ν.1.2) →
    ∀ {R B e δ : ℝ}, R ≤ S ^ 6 → B + S ^ 40 ≤ G → 0 ≤ e → e ≤ 1 → δ ≤ S⁻¹ ^ 10 →
    ∀ τ : L ≃ₐ[ℚ] L,
    corner_distance_structure w ω S n (κ := Fin N × Fin k × Fin M) q₂ (fun β i => c₀ • combined_weight_element_with_hbar (n := k) f h η r h β i) (fun P _ => w.sieve_map_definition P n (τ • ϖ)) R B e δ →
    uniform_distribution_property w ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
        c₀ • combined_weight_element_with_hbar (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2))
      (fun _ => q₁) (B + S ^ 40) (e + 1 / S) := by
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨C₁, hC₁, hfr⟩ := shift_measure_transfer.exists_extension_mod_p_pow w₀ ϖ
  obtain ⟨C₂, hC₂, h_product_bound_7⟩ := shift_measure_transfer.distinct_conjugates_unit_difference ϖ hconj
  refine ⟨max (max C₁ C₂) 8, by positivity, ?_⟩
  intro w hw ω S G hreg h_transpose_commute n N k M r f h η c₀ hc₀ h_c0_le_one hcard h_aeval_in_p_2 β₀ h_ball_bound_2 q₁ q₂ m _ _ hq hm h_det_norm_lower_bound h_param_constraints_13 h_remaining
    hst R B e δ hR h_bound_ge he0 he1 hδ τ box_extension_bound
  subst hq
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hinv : S⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ hS0 (by norm_num)]; linarith
  have sigma_zero_result : (0 : ℝ) ≤ S⁻¹ := by positivity
  have house_pow_le_pow_house : ∀ a b : ℕ, a ≤ b → S⁻¹ ^ b ≤ S⁻¹ ^ a := fun a b hab =>
    pow_le_pow_of_le_one sigma_zero_result (by linarith) hab
  have h_inv_submult : ∀ a : ℕ, S * S⁻¹ ^ (a + 1) = S⁻¹ ^ a := fun a => by
    rw [pow_succ, mul_comm (S⁻¹ ^ a), ← mul_assoc, mul_inv_cancel₀ hS0.ne', one_mul]
  have hω : w.tendsto_to_zero_transverse_tendsto ω := hreg.2.1
  have hD : (Fintype.card w.D : ℝ) ≤ S := hreg.card_D_le_S
  have l_prime_exists : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have card_fin_arrow : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have e1 : Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L)) =
        Fintype.card (((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) := by
      simp only [Fintype.card_prod]; ring
    rw [e1]; exact hcard
  have h_card_le_injective : (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) ≤ S := by
    refine le_trans ?_ card_fin_arrow
    rw [Fintype.card_prod (Fin (r + 1) × (Fin N × Fin k × Fin M))]
    exact_mod_cast Nat.le_mul_of_pos_right _ l_prime_exists
  set C := max (max C₁ C₂) 8 with h_c_def_3
  have spectrum_map_comp : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have implication_chain : C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have h_mv_poly_subst_adjoin : (8 : ℝ) ≤ C := le_max_right _ _
  have cramer_rule_det : (1 : ℝ) ≤ C ^ r := one_le_pow₀ (by linarith)
  have index_membership : C ^ r * S ^ 30 ≤ (m : ℝ) := hm
  have h_self_pow : (1 : ℝ) ≤ S ^ 30 := one_le_pow₀ hS1
  have hm1 : (1 : ℝ) ≤ m := by nlinarith
  haveI : NeZero m := ⟨by intro h0; rw [h0] at hm1; norm_num at hm1⟩
  have hrS : ∀ _ : (Fin N × Fin k × Fin M), ((r : ℝ) + 1) ≤ S := by
    intro infinite_place_coefficient_data
    have hf := (h_remaining (infinite_place_coefficient_data, 0)).1
    have hD1 : (1 : ℝ) ≤ Fintype.card w.D := by
      have : Nonempty w.D := (w.basis_poly_term 1).index_nonempty
      exact_mod_cast Fintype.card_pos
    have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
    have integrality_iff_real_cast : (m : ℝ) ≤ ((q₁ * m : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_left (by positivity) integral_valued_implies_bounded_denominator
    have h_log_inverse_eq : Real.log m ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_le_log (by linarith) integrality_iff_real_cast
    have h_log_nonneg_59 : 0 ≤ Real.log ((q₁ * m : ℕ) : ℝ) := Real.log_nonneg (by linarith)
    have h_log_le_7 : Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := le_trans (le_mul_of_one_le_left h_log_nonneg_59 hD1) hf
    have entropy_subadditive : (8 : ℝ) ^ r ≤ m := by
      have h1 : (8 : ℝ) ^ r ≤ C ^ r := pow_le_pow_left₀ (by norm_num) h_mv_poly_subst_adjoin r
      exact h1.trans (le_trans (le_mul_of_one_le_right (by positivity) h_self_pow) index_membership)
    have h_log_decomposition : (r : ℝ) * Real.log 8 ≤ Real.log m := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) entropy_subadditive
    have z_sub_x_ne_zero : (2 : ℝ) < Real.log 8 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have he := Real.exp_one_lt_d9
      have he0 := Real.exp_pos 1
      have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [this]
      nlinarith
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have radius_bound_2 : (r : ℝ) * 2 ≤ (r : ℝ) * Real.log 8 := mul_le_mul_of_nonneg_left z_sub_x_ne_zero.le hr0
    linarith
  obtain ⟨X₀, T, matrix_block_diagonal_support, J, -, -, hU, -, block_exists, hoff⟩ :=
    existence_decomposition_with_dependence (r := r) (ν := (Fin N × Fin k × Fin M)) (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → vec_mod_q w.D m) (Γ := vec_mod_q w.D q₁) ∅
  set a'' : Nat.Primes → (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
    fun _ x => c₀ • combined_weight_element_with_hbar (n := k) f h η r h x.1.2 (if x.2 = τ then x.1.1 else Fin.rev x.1.1) with ha''
  have h_cov : bounded_coefficient_condition_additive_combinatorics_sieve ω S n a'' := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, card_fin_arrow, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2)
    · exact (hst.1 P hP).2 ((x.1.2, if x.2 = τ then x.1.1 else Fin.rev x.1.1), x.2) j μ
  have hXs : uniform_random_variable fun o (y : (Fin N × Fin k × Fin M) × Fin (r + 1)) => X₀ (y.2, y.1) o :=
    uniform_random_variable.equiv_reindex (E := fun x o => X₀ x o) hU.fst_2 (i := fun y : (Fin N × Fin k × Fin M) × Fin (r + 1) => (y.2, y.1))
      (fun y y' h_eval_pair => by
        simp only [Prod.mk.injEq] at h_eval_pair
        exact Prod.ext h_eval_pair.2 h_eval_pair.1)
  have ideal_sheaf_prop : bounded_coefficient_condition_additive_combinatorics_sieve ω S n (fun _ (ν : ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L)) =>
      c₀ • combined_weight_element_with_hbar (n := k) f h η r h ν.1.1 (if ν.2 = τ then ν.1.2 else Fin.rev ν.1.2)) := by
    refine ⟨fun P hP => ⟨fun x => ?_, fun x j μ => ?_⟩, hcard, hst.2.2⟩
    · exact (hst.1 P hP).1 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2)
    · exact (hst.1 P hP).2 ((x.1.1, if x.2 = τ then x.1.2 else Fin.rev x.1.2), x.2) j μ
  refine shift_measure_transfer.sieve_main_bound_transfer (X := fun y => X₀ (y.2, y.1)) ideal_sheaf_prop hω hXs ?_
  let eqv : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) ≃ ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) :=
    (Equiv.prodComm _ _).prodCongr (Equiv.refl _)
  suffices log_bound_8 : w.approximation_with_fixed_radius ω S n a'' (scaled_pair_of_spectral_projections w X₀) (B + S ^ 40) (e + 1 / S) by
    exact main_construction_data_additive_combinatorics_sieve.approximation_with_fixed_radius.equiv_reindex h_cov log_bound_8 eqv
  obtain ⟨Z, c, h_mem_z, fr_bound⟩ := hfr w hw X₀ T hU
  obtain ⟨y, hy, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat⟩ := box_extension_bound Z (by convert h_mem_z)
  have hH : H (shifted_pair (fun o x => X₀ x o) T) ≤ S ^ 2 := by
    have zero_character_bounded_denominator : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    have hm0 : (0 : ℝ) < m := by linarith
    have hqm : (1 : ℝ) ≤ (q₁ : ℝ) * m := by
      have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ q₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q₁)
      nlinarith
    have hcd : (Fintype.card ((Fin (r + 1) × (Fin N × Fin k × Fin M) → vec_mod_q w.D q₁) ×
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → vec_mod_q w.D m)) : ℝ) =
        (((q₁ : ℝ) * m) ^ Fintype.card w.D) ^ Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) := by
      simp only [Fintype.card_prod, Fintype.card_fun, w.card_finite_type_eq_q_pow]
      push_cast
      rw [mul_pow, mul_pow]
    rw [uniform_random_variable.H hU, hcd, Real.log_pow, Real.log_pow]
    rcases Nat.eq_zero_or_pos (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M))) with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, zero_mul]; positivity
    · obtain ⟨x₀⟩ : Nonempty (Fin (r + 1) × (Fin N × Fin k × Fin M)) := Fintype.card_pos_iff.1 hpos
      have hf : (Fintype.card w.D : ℝ) * Real.log ((q₁ * m : ℕ) : ℝ) ≤ S := (h_remaining (x₀.2, 0)).1
      rw [Nat.cast_mul] at hf
      have h_last_bound_3 : 0 ≤ (Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hqm)
      calc (Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) *
            ((Fintype.card w.D : ℝ) * Real.log ((q₁ : ℝ) * m)) ≤ S * S := mul_le_mul h_card_le_injective hf h_last_bound_3 hS0.le
        _ = S ^ 2 := by ring
  have h_poly_identity : ∀ P : Nat.Primes, ∃ F : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      P ∈ ω.S →
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.twisted_module_map 1 (X₀ x)) ∧
      Indep (fun o i => F i o) T ∧
      ∀ (A : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, decreasing_truncated_sequence_prop n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (Fin (r + 1) × (Fin N × Fin k × Fin M) → vec_mod_q w.D m) →
          ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') →
        dist (foldl_step_construction (w.A.res P) matrix_block_diagonal_support ϱ (w.omega_is_good.cone_module_from_family P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o)))
          (w.omega_is_good.cone_module_from_family P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
    intro P
    by_cases hP : P ∈ ω.S
    · haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
      obtain ⟨F, Q, hF, affine_theta_formula, h_norm_bound_13⟩ := main_approximation_theorem_sieve_cone_convolution_main_constructions w (hω hP) (ω.prime_lower_bound_2 P hP) (n := n) (r := r) (ν := (Fin N × Fin k × Fin M))
        (Θ := Fin (r + 1) × (Fin N × Fin k × Fin M) → vec_mod_q w.D m) (S := S) hS (q₁ := q₁) (h_det_norm_lower_bound P hP) card_fin_arrow X₀ (T := T) hU hH matrix_block_diagonal_support block_exists hoff
      refine ⟨F, fun _ => ⟨hF, ?_, fun A hA ϱ h_kernel_cond h_poly_coeff_nonneg u φ hφ => ?_⟩⟩
      · exact affine_theta_formula.indep_2.mono (independent_family_measure.indep_left _ _) (independent_family_measure.indep_self T)
      · exact h_norm_bound_13 A hA ϱ h_kernel_cond h_poly_coeff_nonneg u (fun i t Y _ => φ i t Y)
          (fun i t Y Y' _ _ hY _ => hφ i t Y Y' hY)
    · exact ⟨fun _ _ => 0, fun h => absurd h hP⟩
  choose F hF using h_poly_identity
  have hε₁ : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ S⁻¹ ^ 30 := by
    intro P hP
    have hb := h_det_norm_lower_bound P hP
    have h_find_spec : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have zero_character_bounded_denominator : (0 : ℝ) < q₁ := lt_of_lt_of_le (by positivity) hb
    rw [div_le_iff₀ zero_character_bounded_denominator]
    push_cast
    have h31 : S ^ 31 ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
    have hs : S⁻¹ ^ 30 * S ^ 31 = S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ n ≤ S * ((P : ℕ) : ℝ) ^ n := by gcongr
      _ = S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) := by
          rw [show S⁻¹ ^ 30 * (((P : ℕ) : ℝ) ^ n * S ^ 31) = (S⁻¹ ^ 30 * S ^ 31) * ((P : ℕ) : ℝ) ^ n by ring, hs]
      _ ≤ S⁻¹ ^ 30 * q₁ := by
          gcongr
          exact (mul_le_mul_of_nonneg_left h31 h_find_spec.le).trans hb
  have hε₂ : 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r / m ≤ 4 * S⁻¹ ^ 28 := by
    have hm0 : (0 : ℝ) < m := by linarith
    rw [div_le_iff₀ hm0]
    have h_bound_iterate : C₁ ^ r ≤ C ^ r := pow_le_pow_left₀ (by linarith) spectrum_map_comp r
    have hs : S⁻¹ ^ 28 * S ^ 30 = S * S := by
      rw [inv_pow, ← div_eq_inv_mul, div_eq_iff (by positivity)]; ring
    calc 4 * ((Fintype.card (Fin (r + 1) × (Fin N × Fin k × Fin M)) : ℝ) * Fintype.card w.D) * C₁ ^ r
        ≤ 4 * (S * S) * C ^ r := by gcongr
      _ = 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) := by
          rw [show 4 * S⁻¹ ^ 28 * (C ^ r * S ^ 30) = 4 * (S⁻¹ ^ 28 * S ^ 30) * C ^ r by ring, hs]
      _ ≤ 4 * S⁻¹ ^ 28 * m := by gcongr
  have span_eps_eq_span_h : ∀ P ∈ ω.S, w.evasion_condition_field_sieve_construction_2 P n (additive_combinatorics_sieve.delta_i S)
      (fun y o => cone_evaluation_bounds.binomial_power_matrix (-w.sieve_map_definition P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.sieve_map_definition P n (y.2 • ((q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2)
      (fun ν => w.twisted_module_map 1 (Z ν)) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have spectrum_map_composition_2 : uniform_random_variable (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_obtain_5 := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨spectrum_map_composition_2, hU.snd, (hF P hP).2.1⟩
    have h1 := shift_measure_transfer.modular_shift_transfer w (hω hP) ϖ X₀ T Z c fr_bound (F P) (hF P hP).1 h_obtain_5
    refine ⟨h1.1, fun α τ' => (h1.2 α τ').trans ?_⟩
    have hr : ((r : ℝ) + 1) ≤ S := hrS α.1
    have e1 := hε₁ P hP
    have e2 : ((r : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁) ≤ S⁻¹ ^ 29 := by
      rw [← h_inv_submult 29]
      exact mul_le_mul hr e1 (by positivity) hS0.le
    have eval_rename_sum_inr_eq_aeval_map : S⁻¹ ^ 28 ≤ S⁻¹ ^ 20 * (1 / 100) := by
      rw [show (28 : ℕ) = 20 + 8 from rfl, pow_add]
      exact mul_le_mul_of_nonneg_left ((house_pow_le_pow_house 1 8 (by norm_num)).trans (by rw [pow_one]; exact hinv))
        (by positivity)
    have bounded_rational_projection_from_linear_map : S⁻¹ ^ 29 ≤ S⁻¹ ^ 28 := house_pow_le_pow_house 28 29 (by norm_num)
    have bounded_height_and_index_main_implication := hε₂
    refine le_trans (add_le_add bounded_height_and_index_main_implication e2) ?_
    have nonzero_weight_existence_main_implication_chains_2 : (0 : ℝ) ≤ S⁻¹ ^ 20 := by positivity
    unfold additive_combinatorics_sieve.delta_i
    linarith
  obtain ⟨schwarz_lemma_monotonicity, h_e_eq_zero⟩ : ∃ schwarz_lemma_monotonicity : ∀ P : Nat.Primes, ((Fin N × Fin k × Fin M) × Fin (r + 1)) × (L ≃ₐ[ℚ] L) → product_finite_type →
      ZMod ((P : ℕ) ^ n), ∀ P, schwarz_lemma_monotonicity P = fun y o => cone_evaluation_bounds.binomial_power_matrix (-w.sieve_map_definition P n (y.2 • ϖ)) (fun i => F P ((i, y.1.1), y.2) o +
        w.sieve_map_definition P n (y.2 • ((q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (T o (i, y.1.1)) -
          ((q₁ * m : ℕ) : 𝓞 L) * c (T o) (i, y.1.1)))) y.1.2 := ⟨_, fun _ => rfl⟩
  have hc0 := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat schwarz_lemma_monotonicity (fun P hP => by rw [h_e_eq_zero P]; exact span_eps_eq_span_h P hP)
  have existence_special_eigenvector : ∀ P ∈ ω.S, ∃ (u : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
      (φ : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) →
        (Fin (r + 1) × (Fin N × Fin k × Fin M) → vec_mod_q w.D m) →
        ((Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
      (∀ i t (Y Y' : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)),
        (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → φ i t Y = φ i t Y') ∧
      construct_modular_element w P n (fun β i => c₀ • combined_weight_element_with_hbar (n := k) f h η r h β i) (fun _ => w.sieve_map_definition P n (τ • ϖ)) (schwarz_lemma_monotonicity P) =
        w.omega_is_good.cone_module_from_family P n (a'' P) (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have spectrum_map_composition_2 : uniform_random_variable (fun o i => F P i o) := by convert (hF P hP).1.1
    have h_obtain_5 := indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨spectrum_map_composition_2, hU.snd, (hF P hP).2.1⟩
    rw [h_e_eq_zero P]
    exact shift_measure_transfer.existence_of_unit_and_phi_decomposition w (ω.prime_lower_bound_2 P hP) (fun β i => c₀ • combined_weight_element_with_hbar (n := k) f h η r h β i)
      (fun κ i => (hst.1 P hP).1 ((κ, i), τ)) (fun κ => shift_measure_transfer.smooth_number_scaled_membership h_ball_bound_2 c₀ r κ P)
      (fun τ' => w.sieve_map_definition P n (τ' • ϖ)) τ
      (fun τ' kernel_nonzero_2 => h_product_bound_7 w P (hω hP) (implication_chain.trans (h_transpose_commute P hP)) n τ τ' (Ne.symm kernel_nonzero_2)) (F P) T
      (fun y t => w.sieve_map_definition P n (y.2 • ((q₁ : 𝓞 L) * lift_vec_to_O (w.basis_poly_term 1) (t y.1) - ((q₁ * m : ℕ) : 𝓞 L) * c t y.1))) h_obtain_5
  have eval_sum_result : S⁻¹ ^ 10 ≤ S⁻¹ ^ 9 * (1 / 100) := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
  have hd_one_one := house_pow_le_pow_house 10 11 (by norm_num)
  have h_sub_ne_zero : (0 : ℝ) ≤ S⁻¹ ^ 9 := by positivity
  have h12 := house_pow_le_pow_house 10 12 (by norm_num)
  have h_num_den_bound := house_pow_le_pow_house 2 9 (by norm_num)
  have h_coe_to_nnreal_le : ((S.toNNReal : ℝ≥0) : ℝ) ≤ S := by rw [Real.coe_toNNReal _ hS0.le]
  have h_s_pow_le_lam : (0 : ℝ) ≤ S ^ 40 := by positivity
  have pow_six_le_pow_seven : S ^ 6 ≤ S ^ 7 := pow_le_pow_right₀ hS1 (by norm_num)
  obtain ⟨y₂, hy₂, hc₂⟩ : ∃ y₂ : w.W.M.F, w.IsRat y₂ (S ^ 7) (B + S ^ 40) ∧
      approximation_bound_exists_sieve_cone_convolution_main_constructions w ω y₂ (fun P => w.omega_is_good.cone_module_from_family P n (a'' P) (F P)) e (S⁻¹ ^ 9) := by
    rcases isEmpty_or_nonempty (Fin N × Fin k × Fin M) with hν | ⟨⟨infinite_place_coefficient_data⟩⟩
    · refine ⟨y, ⟨hy.fin, hy.mean, hy.range.mono (hR.trans pow_six_le_pow_seven), hy.ht.trans (le_add_of_nonneg_right h_s_pow_le_lam)⟩,
        perturbation_approximation.perturbation_preserves_approximation_perturbation_approximation (η := 0) hc0 (fun P hP => ?_) le_rfl (by linarith)⟩
      obtain ⟨u, φ, -, heq⟩ := existence_special_eigenvector P hP
      have hfe : (fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o) = F P :=
        funext fun x => isEmptyElim x.1.2
      dsimp only
      rw [heq, hfe]
      exact (dist_self _).le
    · have hr1 : ((r : ℝ) + 1) ≤ S := hrS infinite_place_coefficient_data
      have h_volume_ne_top : ∀ j, norm_from_origin ((matrix_block_diagonal_support j).top w.W) ^ 2 ≤ S ^ 2 := fun j =>
        top_bound_squared.top_eval_bound w X₀ T hU hH (matrix_block_diagonal_support j) j (block_exists j)
      have hb_cast_k : ∀ b ∈ (List.finRange (r + 1)).map (fun j => (matrix_block_diagonal_support j, S.toNNReal)),
          norm_from_origin (b.1.top w.W) ^ 2 ≤ S ^ 2 ∧ (b.2 : ℝ) ≤ S := by
        intro b hb
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
        exact ⟨h_volume_ne_top j, h_coe_to_nnreal_le⟩
      have hlen : (((List.finRange (r + 1)).map fun j => (matrix_block_diagonal_support j, S.toNNReal)).length : ℝ) = (r : ℝ) + 1 := by
        simp
      have h31 : ((r : ℝ) + 1) * S ^ 30 ≤ S ^ 40 :=
        calc ((r : ℝ) + 1) * S ^ 30 ≤ S * S ^ 30 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 31 := by ring
          _ ≤ S ^ 40 := pow_le_pow_right₀ hS1 (by norm_num)
      have h5 : ((r : ℝ) + 1) * S ^ 4 ≤ S ^ 5 :=
        calc ((r : ℝ) + 1) * S ^ 4 ≤ S * S ^ 4 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          _ = S ^ 5 := by ring
      have h_pow_le_pow : S ^ 5 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
      have h_pow_six_bound_2 : S ^ 6 + S ^ 6 ≤ S ^ 7 := by
        have : S ^ 7 = S * S ^ 6 := by ring
        have reduction_coordinate_height_dichotomy : 0 ≤ S ^ 6 := by positivity
        have h2 : 2 * S ^ 6 ≤ S * S ^ 6 := mul_le_mul_of_nonneg_right (by linarith) reduction_coordinate_height_dichotomy
        linarith
      obtain ⟨y', hy', hc'⟩ := approximation_bound_exists_sieve_cone_convolution_main_constructions.list_step hreg hy hR (by linarith) hc0
        ((List.finRange (r + 1)).map fun j => (matrix_block_diagonal_support j, S.toNNReal)) (by rw [hlen]; exact hr1) hb_cast_k
        (by rw [hlen]; linarith)
      have h13 : S ^ (-13 : ℝ) = S⁻¹ ^ 13 := by
        rw [Real.rpow_neg hS0.le, show (13 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      have h_poly_coeff_nonneg : ∀ P ∈ ω.S, ∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ), a'' P i 0 μ ≤ S.toNNReal :=
        fun P hP i μ _ => by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hS0.le]
          exact (h_cov.1 P hP).2 i 0 μ
      have h_norm_bound_13 : ∀ P ∈ ω.S, dist (((List.finRange (r + 1)).map fun j => (matrix_block_diagonal_support j, S.toNNReal)).foldr
            (fun b z => spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step (w.A.res P) b.1 b.2 z)
            (construct_modular_element w P n (fun β i => c₀ • combined_weight_element_with_hbar (n := k) f h η r h β i) (fun _ => w.sieve_map_definition P n (τ • ϖ)) (schwarz_lemma_monotonicity P)))
          (w.omega_is_good.cone_module_from_family P n (a'' P) (F P)) ≤ 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 := by
        intro P hP
        obtain ⟨u, φ, hφ, heq⟩ := existence_special_eigenvector P hP
        rw [heq]
        have h1 := (hF P hP).2.2 (a'' P) (fun i => (h_cov.1 P hP).1 i) S.toNNReal h_coe_to_nnreal_le (h_poly_coeff_nonneg P hP) u φ hφ
        have h2 : ∀ z, ((List.finRange (r + 1)).map fun j => (matrix_block_diagonal_support j, S.toNNReal)).foldr
            (fun b z => spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.single_step (w.A.res P) b.1 b.2 z) z = foldl_step_construction (w.A.res P) matrix_block_diagonal_support S.toNNReal z := by
          intro z
          simp only [foldl_step_construction, List.foldl_reverse, List.foldr_map]
        have h3 := h2 (w.omega_is_good.cone_module_from_family P n (a'' P) fun x o => (u x : ZMod ((P : ℕ) ^ n)) * F P x o + φ x (T o) fun j => F P j o)
        refine (le_of_eq (congrArg (fun z => dist z (w.omega_is_good.cone_module_from_family P n (a'' P) (F P))) h3)).trans ?_
        refine h1.trans (le_of_eq ?_)
        rw [h13]
      have card_tau_bound : 6 * ((r : ℝ) + 1) * S⁻¹ ^ 13 ≤ 6 * S⁻¹ ^ 12 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 13 by positivity)
        rw [h_inv_submult 12] at this
        linarith
      have h_num_pow_eq_one : ((r : ℝ) + 1) * S⁻¹ ^ 12 ≤ S⁻¹ ^ 11 := by
        have := mul_le_mul_of_nonneg_right hr1 (show (0 : ℝ) ≤ S⁻¹ ^ 12 by positivity)
        rw [h_inv_submult 11] at this
        exact this
      have h_y2_prop : w.IsRat y' (S ^ 7) (B + S ^ 40) := ⟨hy'.fin, hy'.mean, hy'.range.mono ?_, hy'.ht.trans ?_⟩
      · refine ⟨y', h_y2_prop, perturbation_approximation.perturbation_preserves_approximation_perturbation_approximation hc' h_norm_bound_13 (by positivity) ?_⟩
        rw [hlen]; linarith
      · rw [hlen]; linarith
      · rw [hlen]; linarith
  obtain ⟨g, hg0, independent_on_Z, hm⟩ := hc₂
  have hε : ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / q₁ ≤ additive_combinatorics_sieve.delta_i S := fun P hP => by
    unfold additive_combinatorics_sieve.delta_i; exact (hε₁ P hP).trans (house_pow_le_pow_house 20 30 (by norm_num))
  have h_local_analytic_frac : ∀ α, Loc (scaled_pair_of_spectral_projections w X₀ α) := fun α => (hU.fst_2).1.pair_relation_base (fun o o' h_support_finite_8 => by
    have h' : X₀ α.1 o = X₀ α.1 o' := congrFun h_support_finite_8 α.1
    simp only [scaled_pair_of_spectral_projections, main_construction_data_additive_combinatorics_sieve.twisted_module_map, h'])
  have h_24 : ∀ P ∈ ω.S, ∃ E : (Fin (r + 1) × (Fin N × Fin k × Fin M)) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.valid_modular_assignment P n (additive_combinatorics_sieve.delta_i S) E (scaled_pair_of_spectral_projections w X₀) := fun P hP =>
    ⟨F P, by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans (hε P hP)⟩
  have weight_decomp_proximity : ∀ P ∈ ω.S, w.valid_modular_assignment P n (4 * additive_combinatorics_sieve.delta_i S) (F P) (scaled_pair_of_spectral_projections w X₀) := fun P hP =>
    ⟨by convert (hF P hP).1.1, fun i => ((hF P hP).1.2 i.1 i.2).trans ((hε P hP).trans (by unfold additive_combinatorics_sieve.delta_i; linarith [show (0 : ℝ) ≤ S⁻¹ ^ 20 by positivity]))⟩
  exact w.main_counting_simplified hreg ⟨h_local_analytic_frac, h_cov.2.1, fun P hP => ⟨(h_cov.1 P hP).1, (h_cov.1 P hP).2, h_cov.2.2 P hP, h_24 P hP⟩⟩ hy₂ le_rfl F weight_decomp_proximity hg0 (by linarith) independent_on_Z
    (prime_weight_structure.weight_exception_sum_bound.mono (ω := ω) hm le_rfl fun P _ hd => hd.trans (by linarith))

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
