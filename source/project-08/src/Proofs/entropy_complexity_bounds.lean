module

public import Proofs.entropy_multilinear_bounds
public import Proofs.weighted_cut_and_ceil_exp
public import Proofs.integral_sum_val_inequality
public import Proofs.entropy_embedding_bounds
import Proofs.error_bound_rate_estimate
import Proofs.approximation_error_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding approximation_error_bounds

private theorem entropy_subadditivity_bound_entropy_decomposition_determinant_2 {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : valuation_class_entropy_decomposition_determinant_2 Λ} (hF : F.universal_approximation_implies_ordering) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : subexponential_approximation growth_class_entropy_decomposition_determinant_2.growth_class_universal_entropy_decomposition_determinant_2 S (add_params (power_2 a T₁) (power_2 β T₂))) :
    F.val (mk_valuation_data_entropy_decomposition_determinant S id) ≤ a * F.val (mk_valuation_data_entropy_decomposition_determinant T₁ id) + β * F.val (mk_valuation_data_entropy_decomposition_determinant T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (valuation_class_entropy_decomposition_determinant_2.cell_lifting_data.le' hF ((h₁.1.power_2 _).add_params (h₂.1.power_2 _)) (mul_ne_zero_2 (tensor_power_nonzero_in_good_family h₁.2 _) (tensor_power_nonzero_in_good_family h₂.2 _)) h id).trans
    (F.entropy_subadditive ..)

private theorem flat_entropy_complexity_bound {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (augmented_label → Q) → ℚ} (hL : matrix_split_data L e b) (h_sum_bound_3 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : encoding_bound_condition ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.universal_approximation_implies_ordering)
    (hc₁ : ∀ D : (augmented_label → Q) → ℚ, (F.reindex_T pair_to_l2_point).val (mk_valuation_data_entropy_decomposition_determinant (canonical_chain m D) id) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant D euclidean_single_signed) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.reindex_T pair_to_l2_point).val (mk_valuation_data_entropy_decomposition_determinant (lift_monotone_x (valid_edge_pairs_finset m) edge_pair_distance u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (mk_valuation_data_entropy_decomposition_determinant (L 0) euclidean_single_signed) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := stochastic_process_integral_existence (L 0)
  have h₁ : Integral (canonical_chain m D) ∧ canonical_chain m D ≠ 0 := ⟨lift_preserves_integrality hint, lift_preserves_nonzero hm hD0⟩
  have h₂ := And.intro (weighted_cut_integral_averaging (E := valid_edge_pairs_finset m) (len := edge_pair_distance) (ρ := Real.log (Fintype.card Q)))
    (weighted_cut_nonzero (len := edge_pair_distance) (ρ := Real.log (Fintype.card Q)) (edge_pairs_nonempty hm))
  have hle := witness_existence_under_bound hL h_sum_bound_3 (fun h k hh => multi_source_entropy_bound hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have complex_sign_to_zmod2 := entropy_subadditivity_bound_entropy_decomposition_determinant_2 (F := F.reindex_T pair_to_l2_point) (valuation_class_entropy_decomposition_determinant_2.cell_lifting_data.reindex_T hF pair_to_l2_point) h₁ h₂ hle
  have ideal_restriction_norm_bound := combined_entropy_lower_bound (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at ideal_restriction_norm_bound
  push_cast at *
  linarith

theorem entropy_lower_bound_existence (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.universal_approximation_implies_ordering → ∀ (D : (augmented_label → Q) → ℚ) (Z : (augmented_label → Q) → ℤ),
      (∀ z, |(tensor_balance_indicator Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant D euclidean_single_signed) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, asymptotic_entropy_bound_2⟩ := ((asymptotic_entropy_bound hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := main_bound_with_constant_c hm
  set β := ⌈error_bound_expression_approximation_error_bounds_3_3 ε' m q (ρ + 2) + 1⌉₊
  have nonvanishing_log_representation : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((nonvanishing_log_representation.eventually_ge_atTop (Real.log 2 / ε')).and (nonvanishing_log_representation.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, bound_holds, hconst⟩ := hq₀ _ hQ
  have card_lower_bound_2 : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans card_lower_bound_2) (Nat.le_ceil K)
  have key := flat_entropy_complexity_bound (approximation_error_bound_approximation_error_bounds_3 card_lower_bound_2 hE hD') (exponential_inequality_approximation_error_bounds_3 (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 bound_holds) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have local_cont_diff_congruence_2 : F.val (mk_valuation_data_entropy_decomposition_determinant (three_component_tuple D Z 0) euclidean_single_signed) = F.val (mk_valuation_data_entropy_decomposition_determinant D euclidean_single_signed) := F.smul two_ne_zero D euclidean_single_signed
  have h_error_bound_eq : error_bound_expression_approximation_error_bounds_3_3 ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [error_bound_expression_approximation_error_bounds_3_3, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ error_bound_expression_approximation_error_bounds_3_3 ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (error_bound_nonnegativity hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [local_cont_diff_congruence_2, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 asymptotic_entropy_bound_2) hu
  rw [h_error_bound_eq] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end entropy_decomposition_determinant
