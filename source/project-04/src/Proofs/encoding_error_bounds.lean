module

public import Proofs.entropy_embedding_bounds

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

open weierstrass_curve_lattice_embedding

namespace approximation_error_bounds

def encoding_bound_condition (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ) (τ : full_structural_bundle_height_bound_conjectures_3 (2 * m * h) k)
    (μ : transcendence_data_transcendence_height_bounds_2 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : valuation_class_entropy_decomposition_determinant_2 (bounded_by_Q m)) (σ : ℝ), metric_lower_bound_property F.d →
    (∀ α, F.val (mk_valuation_data_entropy_decomposition_determinant (L 0) (target α)) ≤ σ) →
    F.val (mk_valuation_data_entropy_decomposition_determinant (transport_object L τ) fun e => inverse_index_map (edge_div_nat_map e)) + h * k * q * Real.log (Fintype.card Q) * corner_pair_distance_sum F.d ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev resolution_approximation_system (g k : ℕ) := {p : full_structural_bundle_height_bound_conjectures_3 g k × (transcendence_data_transcendence_height_bounds_2 g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def filter_indices_by_bool {g k : ℕ} (p : resolution_approximation_system g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_of_index_type (g : ℕ) : Fintype.card (transcendence_data_transcendence_height_bounds_2 g) = g ^ 2 := by simp

theorem sum_bounded_by_k_g_sq {g k : ℕ} (p : resolution_approximation_system g k) : filter_indices_by_bool p ≤ k * g ^ 2 := by
  have : filter_indices_by_bool p ≤ ∑ _s : transcendence_data_transcendence_height_bounds_2 g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, card_of_index_type, smul_eq_mul, mul_comm] at this

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def pushforward_operator (q : ℕ) (B : (weighted_family (2 * m * h) → Fin k → Q) → ℚ) :
    (bounded_by_Q m → (weighted_family (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  add_params (push (fun e => inverse_index_map (edge_div_nat_map e)) B) (const_map_witt_vector_valuation_filtration_2 m (Fin (h * k * q) → Q))

noncomputable def error_bound_expression_approximation_error_bounds_3_2 (ε : ℝ) (q : ℕ) (p : resolution_approximation_system (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - filter_indices_by_bool p) * 4 / (2 * m * h : ℕ) + (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem error_bound_nonneg (hε : 0 ≤ ε) (p : resolution_approximation_system (2 * m * h) k) : 0 ≤ error_bound_expression_approximation_error_bounds_3_2 ε q p := by
  have : (0 : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 - filter_indices_by_bool p := sub_nonneg.2 (by exact_mod_cast sum_bounded_by_k_g_sq p)
  unfold error_bound_expression_approximation_error_bounds_3_2
  positivity

theorem pushforward_approximation_inequality [Nonempty Q] (F : valuation_class_entropy_decomposition_determinant_2 (bounded_by_Q m)) (B : (weighted_family (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (pushforward_operator q B) id) ≤
      F.val (mk_valuation_data_entropy_decomposition_determinant B fun e => inverse_index_map (edge_div_nat_map e)) + h * k * q * Real.log (Fintype.card Q) * corner_pair_distance_sum F.d := by
  refine (F.entropy_subadditive _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [entropy_evaluation_formula]
  simp [mul_comm]

theorem log_binomial_sum_bound {g : ℕ} (μ : transcendence_data_transcendence_height_bounds_2 g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  have : ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s : transcendence_data_transcendence_height_bounds_2 g, k * Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, card_of_index_type, nsmul_eq_mul, Nat.cast_pow] at this

theorem main_approximation_bound_approximation_error_bounds_3 [Nonempty Q] (hb : encoding_bound_condition ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (augmented_label → Q) → ℚ) (p : resolution_approximation_system (2 * m * h) k)
    (F : valuation_class_entropy_decomposition_determinant_2 (bounded_by_Q m)) (σ : ℝ) (hF : metric_lower_bound_property F.d) (hσ : ∀ α, F.val (mk_valuation_data_entropy_decomposition_determinant (L 0) (target α)) ≤ σ) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (pushforward_operator q (transport_object L p.1.1)) id) ≤
      filter_indices_by_bool p / (2 * m * h : ℕ) * σ + error_bound_expression_approximation_error_bounds_3_2 ε q p * Real.log (Fintype.card Q) := by
  refine (pushforward_approximation_inequality F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have bound_holds := log_binomial_sum_bound (fun s => (p.1.2 s : ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← filter_indices_by_bool, error_bound_expression_approximation_error_bounds_3_2]
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := by positivity
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1 : names / g ≤ ε * k * g * u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ g ^ 2 * k)
    nlinarith
  have h2 : (filter_indices_by_bool p * σ + (k * g ^ 2 - filter_indices_by_bool p) * (4 * u) + 4 * names) / g =
      filter_indices_by_bool p / g * σ + (k * g ^ 2 - filter_indices_by_bool p) * 4 / g * u + 4 * (names / g) := by ring
  rw [h2]
  nlinarith

theorem multi_source_entropy_bound [Nonempty Q] (hb : encoding_bound_condition ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (augmented_label → Q) → ℚ) {D : (augmented_label → Q) → ℚ}
    (hD : ∀ (F : valuation_class_entropy_decomposition_determinant_2 (bounded_by_Q m)) y, F.val (mk_valuation_data_entropy_decomposition_determinant (L 0) y) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant D y)) (p : resolution_approximation_system (2 * m * h) k)
    (F : valuation_class_entropy_decomposition_determinant_2 (bounded_by_Q m)) :
    F.val (mk_valuation_data_entropy_decomposition_determinant (pushforward_operator q (transport_object L p.1.1)) id) ≤ filter_indices_by_bool p / (2 * m * h : ℕ) * F.val (mk_valuation_data_entropy_decomposition_determinant (canonical_chain m D) id) +
      error_bound_expression_approximation_error_bounds_3_2 ε q p * F.val (mk_valuation_data_entropy_decomposition_determinant (lift_monotone_x (valid_edge_pairs_finset m) edge_pair_distance (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.unique_threshold_index (edge_distances_positive hm)
  have hu0 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := error_bound_nonneg (q := q) hε p
  have h_mul_le_mul_17 := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key : ∀ s', s < s' → F.val (mk_valuation_data_entropy_decomposition_determinant (pushforward_operator q (transport_object L p.1.1)) id) ≤
      filter_indices_by_bool p / (2 * m * h : ℕ) * F.val (mk_valuation_data_entropy_decomposition_determinant (canonical_chain m D) id) + error_bound_expression_approximation_error_bounds_3_2 ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs.trans_lt hs'
    have hF := lipschitz_scaling_gives_valid_function F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (edge_distances_positive hm e he).le)
    have := main_approximation_bound_approximation_error_bounds_3 hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (lift_val_dominates_target_val _ D α)
    rw [valuation_class_entropy_decomposition_determinant_2.scaling_val, valuation_class_entropy_decomposition_determinant_2.scaling_val, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun s' => filter_indices_by_bool p / (2 * m * h : ℕ) * F.val (mk_valuation_data_entropy_decomposition_determinant (canonical_chain m D) id) +
      error_bound_expression_approximation_error_bounds_3_2 ε q p * Real.log (Fintype.card Q) * s') (𝓝[>] s) (𝓝 (filter_indices_by_bool p / (2 * m * h : ℕ) *
        F.val (mk_valuation_data_entropy_decomposition_determinant (canonical_chain m D) id) + error_bound_expression_approximation_error_bounds_3_2 ε q p * Real.log (Fintype.card Q) * s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith

end approximation_error_bounds

end entropy_decomposition_determinant
