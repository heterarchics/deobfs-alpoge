module

public import Proofs.conditional_projection_equiv
public import Proofs.weighted_integral_cone
public import Proofs.additive_combinatorics_sieve_11
public import Proofs.additive_sieve_properties

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.smooth_number_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

def diophantine_approximation_triple (c : ℕ) (s : sieve_parameter_context) (g : Parameters) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) : Prop :=
  main_hypothesis_bundle_main_sieve_estimate c s g ∧ (g.β * s.T) ^ c ≤ s.G ∧ q₀.Prime ∧ (q₀ : ℝ) ≤ s.T ∧ l + L ≤ g.K ∧
    Real.exp (L * g.η) ≤ q₀ * (1 - 1 / s.T) ∧ m ≤ s.n ∧ decreasing_truncated_sequence_prop m a ∧ (∀ j μ, a j μ ≤ 1) ∧ g.consistent_weighting a ∧
    (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.pairing_map i) ∧ (q₀ : ℝ) ^ m * s.T ^ c ≤ q ∧
    Real.log q ≤ s.T / 4

theorem diophantine_approximation_triple.mono {c c' : ℕ} (h : c' ≤ c) {s : sieve_parameter_context} {g : Parameters} {q₀ l L m : ℕ} {a : ℕ → ℝ → ℝ≥0} {q : ℕ}
    (hs : diophantine_approximation_triple c s g q₀ l L m a q) : diophantine_approximation_triple c' s g q₀ l L m a q := by
  obtain ⟨hR, hG, h1, h2, h3, h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, hq, nonvanishing_log_representation⟩ := hs
  have hT : 1 ≤ s.T := by linarith [s.sc_T_lower_bound]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hR.2.2.2.1
  refine ⟨main_hypothesis_bundle_main_sieve_estimate.mono h hR, (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ hT) h).trans hG, h1, h2, h3,
    h4, h5, reduction_coordinate_height_dichotomy, h7, z_sub_x_ne_zero, h_sub_ne_zero, le_trans ?_ hq, nonvanishing_log_representation⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT h) (by positivity)

def rescaled_structure (sc : sieve_parameter_context) (k : ℕ) (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) :
    sieve_parameter_context where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10))
  lo := sc.lo
  Y := sc.Y
  scaled_component_has := sc.scaled_component_has
  n_at_least_one := sc.n_at_least_one
  log_bound_34 := sc.log_bound_34.trans (by linarith [sc.sc_T_lower_bound])
  sc_T_lower_bound := by linarith [sc.sc_T_lower_bound]
  t_upper_bound := le_max_left _ _
  chain_edge_lengths_positive := by have := sc.sc_T_lower_bound; positivity
  linear_log_cubic_bound := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.sc_T_lower_bound]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  tau_positive_2 := sc.tau_positive_2
  tau_le_bound_2 := by
    have hT : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
    refine sc.tau_le_bound_2.trans (pow_le_pow_left₀ (div_nonneg sc.chain_edge_lengths_positive.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  scale_bound := by
    have hT : 0 < sc.T := by linarith [sc.sc_T_lower_bound]
    have wronskian_valuation_bounds_2 : 1 ≤ sc.G := by linarith [sc.sc_T_lower_bound]
    have he0 := sc.chain_edge_lengths_positive
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by positivity
    have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
      refine max_le (by linarith) ?_
      calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le wronskian_valuation_bounds_2 (by norm_num)
        _ = sc.G := Real.rpow_one _
    have hm0 : 0 ≤ max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) := le_max_of_le_left (by linarith)
    refine le_trans (pow_le_pow_left₀ (div_nonneg hm0 hpos.le) ?_ 20) sc.scale_bound
    rw [div_le_div_iff₀ hpos he0]
    nlinarith

theorem tenth_root_bound_smooth_number_approximation {x G : ℝ} (hx : 0 ≤ x) (h : x ^ 10 ≤ G) : x ≤ G ^ ((1 : ℝ) / 10) := by
  have h1 := Real.rpow_le_rpow (by positivity) h (by norm_num : (0 : ℝ) ≤ 1 / 10)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul hx, show ((10 : ℕ) : ℝ) * (1 / 10) = 1 by norm_num,
    Real.rpow_one] at h1

theorem tenth_root_power_identity {G : ℝ} (hG : 0 ≤ G) : (G ^ ((1 : ℝ) / 10)) ^ 10 = G := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hG, show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

def zmod_projection_map (Q₀ q : ℕ) (z : ZMod Q₀ × ZMod q) : ZMod Q₀ := z.1 + (((z.2.val : ℤ)) : ZMod Q₀)

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

def eventually_exists_b_g {s : sieve_parameter_context} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.field_sieve_data s Q₀ a) (q : ℕ) [NeZero q] :
    approximation_data_field_sieve_construction w (ZMod Q₀ × ZMod q) :=
  approximation_data_field_sieve_construction.cycle_add
    (approximation_data_field_sieve_construction.preimage_2 J₀.toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (zmod_projection_map Q₀ q) fun Z one_point_weighted_sum_probabilistic_independence_bounds =>
      (show uniform_random_variable (shifted_pair (fun o => (Z o).1) fun o => (Z o).2) from one_point_weighted_sum_probabilistic_independence_bounds).add_shift (fun x : ZMod q => (((x.val : ℤ)) : ZMod Q₀)) |>.fst_2)
    (approximation_data_field_sieve_construction.preimage_2 (approximation_data_field_sieve_construction.scaled_cycle 1) Prod.fst fun Z one_point_weighted_sum_probabilistic_independence_bounds =>
      (show uniform_random_variable (shifted_pair (fun o => (Z o).1) fun o => (Z o).2) from one_point_weighted_sum_probabilistic_independence_bounds).fst_2)

theorem product_index_Y_evaluation {s : sieve_parameter_context} {Q₀ : ℕ} [NeZero Q₀] {a : ℕ → ℝ → ℝ≥0} (J₀ : w.field_sieve_data s Q₀ a) (q : ℕ) [NeZero q]
    (B₀ : product_finite_type → ZMod Q₀) (X : product_finite_type → ZMod q) :
    (eventually_exists_b_g J₀ q).Y (shifted_pair B₀ X) = J₀.Y (shift_label B₀ (lift_vec_to_O X)) ⊞₂ kernel_quotient_path_construction w.A.toadmissible_structure_entropy_decomposition_determinant B₀ := by
  simp only [eventually_exists_b_g, approximation_data_field_sieve_construction.cycle_add, approximation_data_field_sieve_construction.preimage_2, approximation_data_field_sieve_construction.scaled_cycle, one_smul]
  rfl

end spectral_character_approximation.smooth_number_approximation
