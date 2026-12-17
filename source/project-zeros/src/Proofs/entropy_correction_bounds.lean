module

public import Proofs.signed_embedding_metric

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace approximation_error_bounds

def entropy_bound_property (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ) (τ : graph_size_index_function (2 * m * h) k)
    (μ : dense_embedding_data (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) (σ : ℝ), metric_lower_bound_property F.d →
    (∀ α, F.val (mk_problem_instance (L 0) (target α)) ≤ σ) →
    F.val (mk_problem_instance (sigma_reindexed_sum L τ) fun e => inverse_index_map (reduce_scale e)) +
        h * k * q * Real.log (Fintype.card Q) * corner_pair_distance_sum F.d ≤
      ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev resolution_approximation_system (g k : ℕ) := {p : graph_size_index_function g k × (dense_embedding_data g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def filter_finset_by_bool {g k : ℕ} (p : resolution_approximation_system g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem cardinality_of_approximation_error_bounds_3 (g : ℕ) : Fintype.card (dense_embedding_data g) = g ^ 2 := by
  simp

theorem upper_bound_approximation_error_bounds_3 {g k : ℕ} (p : resolution_approximation_system g k) : filter_finset_by_bool p ≤ k * g ^ 2 := by
  refine (sum_le_card_nsmul _ _ k fun s _ => Nat.le_of_lt_succ (p.1.2 s).2).trans ?_
  rw [card_univ, cardinality_of_approximation_error_bounds_3, smul_eq_mul, mul_comm]

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def pushforward_operator (q : ℕ) (B : (weighted_family (2 * m * h) → Fin k → Q) → ℚ) :
    (Parameters m → (weighted_family (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  of_product (push (fun e => inverse_index_map (reduce_scale e)) B) (pi_conjugates_u m (Fin (h * k * q) → Q))

noncomputable def entropy_correction_term (ε : ℝ) (q : ℕ) (p : resolution_approximation_system (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - filter_finset_by_bool p) * 4 / (2 * m * h : ℕ) +
    (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem entropy_correction_nonneg (hε : 0 ≤ ε) (p : resolution_approximation_system (2 * m * h) k) : 0 ≤ entropy_correction_term ε q p := by
  have : (filter_finset_by_bool p : ℝ) ≤ k * ((2 * m * h : ℕ) : ℝ) ^ 2 := by exact_mod_cast upper_bound_approximation_error_bounds_3 p
  exact add_nonneg (div_nonneg (by nlinarith) (Nat.cast_nonneg _)) (by positivity)

theorem val_bound_with_entropy [Nonempty Q] (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) (B : (weighted_family (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (mk_problem_instance (pushforward_operator q B) id) ≤
      F.val (mk_problem_instance B fun e => inverse_index_map (reduce_scale e)) +
        h * k * q * Real.log (Fintype.card Q) * corner_pair_distance_sum F.d := by
  refine (F.rpow_mul_bound _ _ id).trans (le_of_eq ?_)
  rw [F.push', single_type_metric_identity_embedding_value, Function.id_comp, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Real.log_pow]
  push_cast
  ring

theorem sum_log_binomial_bound {g : ℕ} (μ : dense_embedding_data g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  refine (sum_le_card_nsmul _ _ (k * Real.log 2) fun s _ => ?_).trans (by simp)
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s))
    (by exact_mod_cast Nat.choose_le_two_pow k (μ s))

theorem main_entropy_bound_approximation_error_bounds_3 [Nonempty Q] (hb : entropy_bound_property ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (augmented_label → Q) → ℚ)
    (p : resolution_approximation_system (2 * m * h) k) (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) (σ : ℝ) (hF : metric_lower_bound_property F.d)
    (hσ : ∀ α, F.val (mk_problem_instance (L 0) (target α)) ≤ σ) :
    F.val (mk_problem_instance (pushforward_operator q (sigma_reindexed_sum L p.1.1)) id) ≤
      filter_finset_by_bool p / (2 * m * h : ℕ) * σ + entropy_correction_term ε q p * Real.log (Fintype.card Q) := by
  have hb' := hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ
  have hd := val_bound_with_entropy (q := q) F (sigma_reindexed_sum L p.1.1)
  have hc := sum_log_binomial_bound (k := k) (fun s => (p.1.2 s : ℕ)) fun s =>
    Nat.le_of_lt_succ (p.1.2 s).2
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := Nat.cast_pos.2 (Nat.mul_pos (Nat.mul_pos two_pos hm) hh)
  have h4 : 4 * (∑ s, Real.log (k.choose (p.1.2 s))) / (2 * m * h : ℕ) ≤
      4 * (ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q)) := by
    rw [div_le_iff₀ hg]
    nlinarith [mul_le_mul_of_nonneg_left hu
      (by positivity : (0 : ℝ) ≤ ((2 * m * h : ℕ) : ℝ) ^ 2 * k)]
  simp only [entropy_correction_term, filter_finset_by_bool, Nat.cast_sum]
  linear_combination hd + hb' + h4

theorem main_entropy_bound_with_D [Nonempty Q] (hb : entropy_bound_property ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (augmented_label → Q) → ℚ)
    {D : (augmented_label → Q) → ℚ} (hD : ∀ (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) y, F.val (mk_problem_instance (L 0) y) ≤ F.val (mk_problem_instance D y))
    (p : resolution_approximation_system (2 * m * h) k)
    (F : valuation_class_entropy_decomposition_determinant_3 (Parameters m)) :
    F.val (mk_problem_instance (pushforward_operator q (sigma_reindexed_sum L p.1.1)) id) ≤
      filter_finset_by_bool p / (2 * m * h : ℕ) * F.val (mk_problem_instance (index_block m D) id) +
      entropy_correction_term ε q p * F.val (mk_problem_instance (lift_is_valuation (valid_edge_pairs_finset m) edge_pair_distance (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs0, theorem_aux, hsg⟩ := F.unique_index (edge_weights_positive hm)
  have hU := Real.log_natCast_nonneg (Fintype.card Q)
  have key : ∀ s' > s, F.val (mk_problem_instance (pushforward_operator q (sigma_reindexed_sum L p.1.1)) id) ≤ filter_finset_by_bool p / (2 * m * h : ℕ) *
      F.val (mk_problem_instance (index_block m D) id) + entropy_correction_term ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs0.trans_lt hs'
    have hi : 0 ≤ s'⁻¹ := inv_nonneg.2 h0.le
    have hoff := scaled_difference_bound_approximation_error_bounds_3 F h0 fun e he =>
      (theorem_aux e he).trans (mul_le_mul_of_nonneg_right hs'.le (edge_weights_positive hm e he).le)
    have := main_entropy_bound_approximation_error_bounds_3 hb hm hh hu L p (F.scaling s'⁻¹ hi)
      (s'⁻¹ * F.val (mk_problem_instance (index_block m D) id)) hoff
      fun α => by
        rw [valuation_class_entropy_decomposition_determinant_3.smul_val_apply]
        exact mul_le_mul_of_nonneg_left ((hD F _).trans (metric_value_bound_under_scaling F D α)) hi
    rw [valuation_class_entropy_decomposition_determinant_3.smul_val_apply, inv_mul_le_iff₀ h0, mul_add, mul_left_comm,
      mul_inv_cancel_left₀ h0.ne'] at this
    linarith
  refine (ge_of_tendsto (x := 𝓝[>] s)
    ((Continuous.tendsto (f := fun s' : ℝ => _ + _ * s') (by fun_prop) s).mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun s' hs' => key s' hs')).trans ?_
  have := mul_le_mul_of_nonneg_left (hsg _ hU) (entropy_correction_nonneg (q := q) hε p)
  linarith

end approximation_error_bounds

end entropy_decomposition_determinant
