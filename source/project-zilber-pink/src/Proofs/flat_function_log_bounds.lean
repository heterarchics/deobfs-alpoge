module

public import Proofs.valuation_asymptotic_bounds
public import Proofs.weighted_cut_function
public import Proofs.valuation_integral_inequality
public import Proofs.signed_embedding_metric
import Proofs.approximation_error_bounds_2
import Proofs.diophantine_approximation_bounds_2

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding approximation_error_bounds

private theorem flat_function_linear_bound {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ]
    {X Y₁ Y₂ : Λ → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
    {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ} {F : valuation_class_entropy_decomposition_determinant_3 Λ} (hF : F.universal_approximation_implies_ordering)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) {a β : ℕ}
    (h : sign_type_approximation_property growth_class_entropy_decomposition_determinant_3.predicate_invariant_under_lift S (proj_second_component (nat_poly_bound_growth_bound_predicates a T₁) (nat_poly_bound_growth_bound_predicates β T₂))) :
    F.val (approx_of_leq_R S id) ≤ a * F.val (approx_of_leq_R T₁ id) + β * F.val (approx_of_leq_R T₂ id) := by
  refine (valuation_class_entropy_decomposition_determinant_3.cell_lifting_data.le' hF ((h₁.1.nat_poly_bound_growth_bound_predicates a).proj_second_component (h₂.1.nat_poly_bound_growth_bound_predicates β))
    (mul_ne_zero_2 (tensor_power_nonzero h₁.2 a) (tensor_power_nonzero h₂.2 β)) h id).trans ?_
  exact (F.matrix_mul_span_mem _ _ id).trans_eq (by rw [F.pow, F.pow])

private theorem flat_function_log_bound {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ}
    {ε e b c : ℝ} {L : Fin 3 → (augmented_label → Q) → ℚ} (hL : matrix_split_data L e b)
    (h_sum_bound_4 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hb : entropy_bound_property ε m q) (hm : 0 < m) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (hβ : error_bound_expression_approximation_error_bounds_3_3 ε m q (ρ + 2) + 1 ≤ β) (F : Flat)
    (hF : F.universal_approximation_implies_ordering)
    (hc₁ : ∀ D : (augmented_label → Q) → ℚ,
      (F.preimage_2 pair_to_l2_point).val (approx_of_leq_R (tensor_step_sup m D) id) ≤ F.val (approx_of_leq_R D euclidean_single_signed) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u →
      (F.preimage_2 pair_to_l2_point).val (approx_of_leq_R (lift_is_valuation (valid_edge_pairs_finset m) edge_pair_distance u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (approx_of_leq_R (L 0) euclidean_single_signed) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, d_is_integral, hD0, h_etale_chart⟩ := integral_diagonal_preservation (L 0)
  have h₁ : Integral (tensor_step_sup m D) ∧ tensor_step_sup m D ≠ 0 := ⟨integral_preserved_under_scaling d_is_integral, integral_nonzero_under_scaling hm hD0⟩
  have h := flat_function_linear_bound (valuation_class_entropy_decomposition_determinant_3.cell_lifting_data.preimage_2 hF pair_to_l2_point) h₁
    ⟨weighted_cut_integral_averaging, weight_function_nonzero_entropy_decomposition_determinant (relation_nonempty hm)⟩ (main_result_specialized hL h_sum_bound_4
      (fun _ _ hh p G => main_entropy_bound_with_D hb hm hh hε hu L (fun G y => (h_etale_chart _ G y).ge) p G) h₁
      ⟨weighted_cut_integral_averaging, weight_function_nonzero_entropy_decomposition_determinant (relation_nonempty hm)⟩ hε hm hβ)
  have h0 := two_type_metric_lower_bound_combined (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h0
  have h3 :=
    mul_le_mul_of_nonneg_left ((hc₁ D).trans_eq (by rw [h_etale_chart])) (Nat.cast_nonneg (2 * m + 1))
  have h4 :=
    mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) (Nat.cast_nonneg β)
  push_cast at h h0 h3 ⊢
  linarith

theorem flat_function_lower_log_bound (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ,
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q], q₀ ≤ Fintype.card Q → ∀ F : Flat, F.universal_approximation_implies_ordering →
      ∀ (D : (augmented_label → Q) → ℚ) (Z : (augmented_label → Q) → ℤ),
      (∀ z, |(tensor_balance_indicator Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (approx_of_leq_R D euclidean_single_signed) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1
  set ε' := ε / (10 * ((ρ + 2 : ℕ) : ℝ)) with hε'
  have hε'0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, h_iterate_bound_8⟩ := ((asymptotic_val_bound hε'0).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop ⌈7 / ε⌉₊))).exists
  obtain ⟨c, hc⟩ := sublinear_uniform_shift hm
  have hr := epsilon_function_nonneg (m := m) (q := q) hε'0.le (show 1 ≤ ρ + 2 by omega)
  set β := ⌈error_bound_expression_approximation_error_bounds_3_3 ε' m q (ρ + 2) + 1⌉₊
  have h_norm_sq : (β : ℝ) ≤ error_bound_expression_approximation_error_bounds_3_3 ε' m q (ρ + 2) + 2 := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ error_bound_expression_approximation_error_bounds_3_3 ε' m q (ρ + 2) + 1 by linarith)]
  refine ⟨max (2 * 3 ^ (ρ + 2)) ⌈Real.exp (max (Real.log 2 / ε') ((2 * m + 1 + β) * c))⌉₊,
    fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  have card_lower_bound_3 : 2 ≤ Fintype.card Q :=
    le_trans (by have := Nat.one_le_pow (ρ + 2) 3 (by norm_num); omega) (le_of_max_le_left hQ)
  haveI : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have mat_vec_eq_delta : (1 : ℝ) ≤ Fintype.card Q := Nat.one_le_cast.2 (by omega)
  have hML := (Real.le_log_iff_exp_le (zero_lt_one.trans_le mat_vec_eq_delta)).2
    ((Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hQ))
  have hu := (div_le_iff₀' hε'0).1 ((le_max_left _ _).trans hML)
  have hS := diophantine_approximation_bound_approximation_error_bounds_3_3 card_lower_bound_3 hE fun z => (hD z).trans (by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le mat_vec_eq_delta (Nat.le_ceil K))
  have hV := flat_function_log_bound (ρ := ρ) (β := β) hS (exp_decay_monotone_bound (by exact_mod_cast le_of_max_le_left hQ))
    hb hm hε'0.le hu (Nat.le_ceil _) F hF (fun D => (hc F).1 Q D) (hc F).2
  rw [cone_target_map, Matrix.cons_val_zero, F.smul two_ne_zero] at hV
  have h7 := (div_le_iff₀ hε).1 (Nat.ceil_le.1 h_iterate_bound_8)
  set L := Real.log (Fintype.card Q)
  have l_pos : 0 ≤ L := Real.log_natCast_nonneg _
  have eval_sum_result : 10 * ε' * m * ((ρ + 2 : ℕ) : ℝ) * L = ε * m * L := by rw [hε']; field_simp
  have h_lattice_closed_2 := mul_le_mul_of_nonneg_right h_norm_sq l_pos
  unfold error_bound_expression_approximation_error_bounds_3_3 at h_lattice_closed_2
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  push_cast at hML
  linarith [(le_max_right _ _).trans hML, mul_nonneg (sub_nonneg.2 h7) l_pos, mul_nonneg hε.le l_pos]

end entropy_decomposition_determinant
