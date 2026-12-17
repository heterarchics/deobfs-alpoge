module

public import Proofs.diophantine_approximation_stability
public import Proofs.bilinear_integral_bound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_Z (E : main_structure_spectral_character_approximation L) : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
  have h5 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
    have := E.lower_bound_on_M
    exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
  have h1 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by exact_mod_cast Nat.lt_two_pow_self
  have h2 := pow_le_pow_left₀ (by norm_num) h5 (Fintype.card E.w.D)
  linarith [E.pow_le]

theorem card_aut_le_Z (E : main_structure_spectral_character_approximation L) : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ E.Z := by
  have h1 : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card E.w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← NumberField.RingOfIntegers.rank,
      Module.finrank_eq_card_basis (E.w.basis_poly_term 1)]
  rw [h1]
  exact card_le_Z E

theorem exists_cubic_bound_on_automorphism_distance : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m : ℕ) (a : bounded_measurable_function L), bounded_measurable_function.is_pull_family E.g m a → (m : ℝ) ≤ E.Z → automorphism_family_distance m a a ≤ E.Z ^ 3 := by
  refine ⟨0, fun E _ m a ha hm => ?_⟩
  have k_eta_bound_2 : (E.g.K : ℝ) * E.g.η ≤ E.Z := by
    have := Real.add_one_le_exp ((E.g.K : ℝ) * E.g.η)
    linarith [E.exp_neg_keta_le_three_pow]
  have h_nonneg_product_38 : 0 ≤ (E.g.K : ℝ) * E.g.η := mul_nonneg (Nat.cast_nonneg _) E.g.h_eta_pos_4.le
  have one_point_weighted_sum_probabilistic_independence_bounds : 0 ≤ E.Z := by linarith [E.lower_bound_z]
  calc automorphism_family_distance m a a = ∑ τ, weighted_integral_sum_additive_combinatorics_sieve m (a τ) (a τ) := rfl
    _ ≤ ∑ alg_hom : L ≃ₐ[ℚ] L, (m : ℝ) * (E.g.K * E.g.η) :=
        Finset.sum_le_sum fun τ _ => bilinear_form_bound_additive_combinatorics_sieve_3 (ha τ).2.1 (ha τ).2.2 (ha τ).1.1
    _ = Fintype.card (L ≃ₐ[ℚ] L) * ((m : ℝ) * (E.g.K * E.g.η)) := by simp
    _ ≤ E.Z * (E.Z * E.Z) :=
        mul_le_mul (card_aut_le_Z E) (mul_le_mul hm k_eta_bound_2 h_nonneg_product_38 one_point_weighted_sum_probabilistic_independence_bounds) (mul_nonneg (Nat.cast_nonneg _) h_nonneg_product_38) one_point_weighted_sum_probabilistic_independence_bounds
    _ = E.Z ^ 3 := by ring

theorem log_le_sqrt_implies_abs_bound {x Z : ℝ} (h : Real.log x ≤ Real.sqrt Z) : |x| ≤ Real.exp (Real.sqrt Z) := by
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, abs_zero]
    exact (Real.exp_pos _).le
  · rw [← Real.exp_log (abs_pos.2 hx), Real.log_abs]
    exact Real.exp_le_exp.2 h

theorem existence_of_threshold_c_top : ∃ c : ℕ, ∀ E : main_structure_spectral_character_approximation L, E.valid_encoding_structure_conditional_midpoint_protocol c →
    ∀ (m : ℕ) (a : bounded_measurable_function L), 1 ≤ m → m ≤ E.sc.n → (m : ℝ) ≤ E.Z → bounded_measurable_function.is_pull_family E.g m a → E.parameter_size_constraints_complexity_degree_bounds m a E.top := by
  refine ⟨8, fun E hE m a h1 h2 h3 ha => ⟨h1, h2, h3, ha, ?_, ?_⟩⟩
  · have one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ E.Z := E.lower_bound_z
    have hY := log_le_sqrt_implies_abs_bound E.h_log_bound_2
    have hlo := log_le_sqrt_implies_abs_bound E.log_bound_sqrt
    have hs : Real.sqrt E.Z ≤ E.Z := by
      calc Real.sqrt E.Z ≤ Real.sqrt (E.Z ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = E.Z := Real.sqrt_sq (by linarith)
    have hle : E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := by
      calc E.sc.Y ^ m * E.sc.lo ≤ |E.sc.Y ^ m * E.sc.lo| := le_abs_self _
        _ = |E.sc.Y| ^ m * |E.sc.lo| := by rw [abs_mul, abs_pow]
        _ ≤ Real.exp (Real.sqrt E.Z) ^ m * Real.exp (Real.sqrt E.Z) :=
            mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hY m) hlo (abs_nonneg _) (by positivity)
        _ = Real.exp ((m + 1) * Real.sqrt E.Z) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]
            ring_nf
    have exp_nilpotent_intertiner : (m + 1) * Real.sqrt E.Z ≤ ⌈2 * E.Z ^ 2⌉₊ := by
      have := Real.sqrt_nonneg E.Z
      calc (m + 1) * Real.sqrt E.Z ≤ (E.Z + E.Z) * E.Z := mul_le_mul (by linarith) hs this (by linarith)
        _ = 2 * E.Z ^ 2 := by ring
        _ ≤ ⌈2 * E.Z ^ 2⌉₊ := Nat.le_ceil _
    have hN : ⌈2 * E.Z ^ 2⌉₊ ≤ ⌈E.Z ^ 5⌉₊ := by
      apply Nat.ceil_mono
      have h_g3_fixed : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z ^ 3 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      nlinarith
    have hP : (3 : ℝ) ≤ (E.P : ℝ) := by
      have h5 : 5 ≤ E.P := E.lower_bound_on_M
      exact_mod_cast (by omega : 3 ≤ E.P)
    calc E.sc.Y ^ m * E.sc.lo ≤ Real.exp ((m + 1) * Real.sqrt E.Z) := hle
      _ ≤ Real.exp (⌈2 * E.Z ^ 2⌉₊ : ℕ) := Real.exp_le_exp.2 exp_nilpotent_intertiner
      _ = Real.exp 1 ^ ⌈2 * E.Z ^ 2⌉₊ := (Real.exp_one_pow _).symm
      _ ≤ 3 ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (Real.exp_pos _).le
          (Real.exp_one_lt_d9.le.trans (by norm_num)) _
      _ ≤ (E.P : ℝ) ^ ⌈2 * E.Z ^ 2⌉₊ := pow_le_pow_left₀ (by norm_num) hP _
      _ ≤ (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := pow_le_pow_right₀ (by linarith) hN
      _ = (E.top : ℝ) := by rw [main_structure_spectral_character_approximation.top, Nat.cast_pow]
  · have one_point_weighted_sum_probabilistic_independence_bounds : 100 ≤ E.Z := E.lower_bound_z
    have hT : E.Z ^ 8 ≤ E.sc.T := hE.2.1
    have h5 : 5 ≤ E.P := E.lower_bound_on_M
    have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (by omega : 0 < E.P)
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast (by omega : 1 ≤ E.P)
    have h_log_bound_166 : Real.log E.Z ≤ E.Z := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < E.Z)
      linarith
    have h_log_nonneg_35 : 0 ≤ Real.log E.Z := Real.log_nonneg (by linarith)
    have hD : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]
      exact Real.log_le_log (pow_pos hP0 _) E.pow_le
    have hc : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [main_structure_spectral_character_approximation.top, Nat.cast_pow, Real.log_pow]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z :=
          mul_le_mul hc (hD.trans h_log_bound_166) (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1))
            (by positivity)
      _ ≤ E.Z ^ 8 := by
          have e1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
          have e0 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
          have e2 : E.Z ^ 2 * E.Z ^ 6 = E.Z ^ 8 := by ring
          have bounded_rational_projection_from_linear_map := mul_le_mul_of_nonneg_right e0 (by positivity : (0 : ℝ) ≤ E.Z ^ 6)
          have eval_rename_sum_inr_eq_aeval_map : (E.Z ^ 5 + 1) * E.Z = E.Z ^ 6 + E.Z := by ring
          linarith
      _ ≤ E.sc.T := hT

end spectral_character_approximation.main_structure_spectral_character_approximation.crt_combining_and_approximation_framework

end
