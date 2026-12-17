module
public import Proofs.extended_index_valuation

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.valuation_weight_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem s_norm_definitions.stabilizer_is_valid {B Y G q : ℝ} {n j e c : ℕ} (hB : 2 ≤ B) (hY : 1 ≤ Y) (wronskian_valuation_bounds : 1 ≤ G)
    (hG : G ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : e + 12 * n + 17 ≤ c * (n + 1))
    (hq : Y * B ^ (c * (n + 1)) ≤ q) : (Y * B ^ e + G ^ (n + 3)) * G ^ j ≤ q := by
  have hB1 : (1 : ℝ) ≤ B := by linarith
  have h_min_spec : (0 : ℝ) ≤ G := by linarith
  have log_height_nonneg_2 : (0 : ℝ) ≤ Y := by linarith
  have h1 : G ^ j ≤ B ^ (8 * n + 4) := by
    calc G ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ h_min_spec hG j
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h2 : G ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc G ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ h_min_spec hG _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have hA : Y * B ^ e * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc Y * B ^ e * G ^ j ≤ Y * B ^ e * B ^ (8 * n + 4) :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg log_height_nonneg_2 (by positivity))
      _ = Y * B ^ (e + (8 * n + 4)) := by rw [pow_add]; ring
      _ ≤ Y * B ^ (e + 12 * n + 16) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 (by omega)) log_height_nonneg_2
  have hC : G ^ (n + 3) * G ^ j ≤ Y * B ^ (e + 12 * n + 16) := by
    calc G ^ (n + 3) * G ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h2 h1 (pow_nonneg h_min_spec j) (by positivity)
      _ = B ^ (12 * n + 16) := by rw [← pow_add]; ring_nf
      _ ≤ B ^ (e + 12 * n + 16) := pow_le_pow_right₀ hB1 (by omega)
      _ ≤ Y * B ^ (e + 12 * n + 16) := le_mul_of_one_le_left (by positivity) hY
  have hE : Y * B ^ (e + 12 * n + 16) * B ≤ q := by
    calc Y * B ^ (e + 12 * n + 16) * B = Y * B ^ (e + 12 * n + 17) := by rw [pow_succ]; ring
      _ ≤ Y * B ^ (c * (n + 1)) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hc) log_height_nonneg_2
      _ ≤ q := hq
  have h_y_b : 0 ≤ Y * B ^ (e + 12 * n + 16) := mul_nonneg log_height_nonneg_2 (by positivity)
  calc (Y * B ^ e + G ^ (n + 3)) * G ^ j = Y * B ^ e * G ^ j + G ^ (n + 3) * G ^ j := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) + Y * B ^ (e + 12 * n + 16) := add_le_add hA hC
    _ = Y * B ^ (e + 12 * n + 16) * 2 := by ring
    _ ≤ Y * B ^ (e + 12 * n + 16) * B := mul_le_mul_of_nonneg_left hB h_y_b
    _ ≤ q := hE

theorem existence_large_lower_bound (cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA commuting_subalgebra_def : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, saturation_set → uniform_ball w.D (q α)) (V : ∀ α, saturation_set → Θ α) (Ps : Finset (transcendental_witness L)) (s : κ → transcendental_witness L → ℝ),
      tiling_data_structure w c sc g σ iA commuting_subalgebra_def S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
      ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n, extended_index_modulus (Ps := Ps) g sc.T sc.n q γ ≠ 0 ∧
        sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ extended_index_modulus (Ps := Ps) g sc.T sc.n q γ ∧
        (Fintype.card w.D : ℝ) * Real.log (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ) ≤ sc.T := by
  refine ⟨30 * cF + 100, ?_⟩
  intro c hc w sc g σ κ _ _ iA commuting_subalgebra_def S q _ Θ _ _ X V Ps s hH nonvanishing_log_representation
  obtain ⟨⟨-, ⟨-, -, h_bound_114, -⟩⟩, -⟩ := hH.jacobian_u_bound_exp
  have analytic_approx_3 : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have one_le_exp_beta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ analytic_approx_3) h_bound_114
  have beta_ne_zero : (0 : ℝ) < g.β := g.beta_pos_x
  have h_equivariant_perm : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left valuation_subring_integral.le one_le_exp_beta
  have etale_lifting_3 : (2 : ℝ) ≤ g.β * sc.T := by linarith [sc.sc_T_lower_bound]
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have hY : (1 : ℝ) ≤ sc.Y := by
    obtain ⟨P, hP⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
      (by rw [sc.ω.gaussian_sum_one_dim_bound]; norm_num)
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.prime_lower_bound_2 P hP
    have h_diag : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.scaled_component_has P hP).2
    linarith
  have h_strict_witness : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ hY
  have h_weights_transform : (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ (g.β * sc.T) ^ (30 * cF) := by
    rw [Real.rpow_natCast, pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_exp_beta (by norm_num)) (by positivity)
  have key : ∀ γ : extended_index_type_main_existence_theorem κ Ps sc.n,
      sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ : ℝ) ∧
        ∃ a, extended_index_modulus (Ps := Ps) g sc.T sc.n q γ ≤ q a := by
    rintro (a | ⟨p, a, j⟩)
    · refine ⟨?_, a, le_rfl⟩
      show _ ≤ ((q a : ℕ) : ℝ)
      calc sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1
              (le_trans (by omega : 30 * cF ≤ c) (Nat.le_mul_of_pos_right c (Nat.succ_pos _))))
              (by linarith)
        _ ≤ q a := hH.side a
    · show _ ≤ ((approximation_numerator (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n (q a) (j.1 + 1) : ℕ) : ℝ) ∧
        ∃ a', approximation_numerator (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n (q a) (j.1 + 1) ≤ q a'
      have hP2 : 2 ≤ prime_ideal_degree p.1 := p.1.1.P.2.two_le
      obtain ⟨-, -, wronskian_vanishing_membership, -⟩ := hH.prime_count_in_range p.1 p.2
      have hd : 1 ≤ Fintype.card w.D := by haveI := w.ω.index_nonempty; exact Fintype.card_pos
      have hP1 : (1 : ℝ) ≤ (prime_ideal_degree p.1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ prime_ideal_degree p.1)
      have p_dim : (prime_ideal_degree p.1 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ hP1 (by omega)) wronskian_vanishing_membership
      have hX : cubic_parameter g sc.T = (g.β * sc.T) ^ 3 := rfl
      have hX1 : 1 < cubic_parameter g sc.T := by rw [hX]; exact one_lt_pow₀ (by linarith) (by norm_num)
      obtain ⟨h_power_bound_10, h_power_bound_2, -⟩ := power_bound_properties hP2 hX1
      have wronskian_valuation_bounds : (1 : ℝ) ≤ (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) := by linarith
      have h_implication_3 : (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
        calc (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) ≤ (prime_ideal_degree p.1 : ℝ) * cubic_parameter g sc.T := h_power_bound_2.le
          _ ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
            rw [hX]; exact mul_le_mul_of_nonneg_right (p_dim.trans h_equivariant_perm) (by positivity)
          _ = (g.β * sc.T) ^ 4 := by ring
      obtain ⟨hb1, hb2⟩ := approximation_error_bounds_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n (q a) (j.1 + 1)
      have hs : (scaled_power_cubed (prime_ideal_degree p.1) (cubic_parameter g sc.T) sc.n : ℝ) =
          (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) ^ (sc.n + 3) := by
        rw [scaled_power_cubed, Nat.cast_pow]
      rw [hs] at hb2
      have hk := s_norm_definitions.stabilizer_is_valid (e := 30 * cF) (c := c) etale_lifting_3 h_strict_witness wronskian_valuation_bounds h_implication_3 (j := j.1 + 1)
        (by have := j.2; omega)
        (by have h1 := Nat.mul_le_mul_right sc.n (show 100 ≤ c by omega); nlinarith) (hH.side a)
      have h_eval_split_2 : (0 : ℝ) < (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) ^ (j.1 + 1) := pow_pos (by linarith) _
      refine ⟨le_of_mul_le_mul_right (by nlinarith [hk, hb2]) h_eval_split_2, a, ?_⟩
      have gamma_pos_2 : 0 < power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) := by
        have h0 : (0 : ℝ) < (power_bound_main_existence_theorem (prime_ideal_degree p.1) (cubic_parameter g sc.T) : ℝ) := by linarith
        exact_mod_cast h0
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos gamma_pos_2 _)) hb1
  intro γ
  obtain ⟨hM, a, hle⟩ := key γ
  have hM1 : (1 : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
    one_le_mul_of_one_le_of_one_le h_strict_witness (one_le_pow₀ hB1)
  have hpos : (0 : ℝ) < extended_index_modulus (Ps := Ps) g sc.T sc.n q γ := by linarith
  refine ⟨by exact_mod_cast hpos.ne', ?_, ?_⟩
  · calc sc.Y ^ sc.n * (g.β * sc.T ^ 30) ^ (cF : ℝ) ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cF) :=
          mul_le_mul_of_nonneg_left h_weights_transform (by linarith)
      _ ≤ _ := hM
  · calc (Fintype.card w.D : ℝ) * Real.log (extended_index_modulus (Ps := Ps) g sc.T sc.n q γ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (q a) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hpos (by exact_mod_cast hle)) (by positivity)
      _ ≤ sc.T := nonvanishing_log_representation a

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.valuation_weight_bounds
