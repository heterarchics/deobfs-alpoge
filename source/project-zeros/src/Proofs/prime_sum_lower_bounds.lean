module
public import Proofs.spectral_frame_parameters
import Proofs.spectral_character_bound_2
import Proofs.theta_prime_sum_bound
import Proofs.uniform_random_var_equiv
import Proofs.independent_family_props
import Proofs.kernel_equivariance_local
import Proofs.convex_cone_partial_sums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

namespace prime_interval_bounds

theorem log_primes_lower_bound_prime_interval_bounds {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ ∑ P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x), Real.log P := by
  classical
  have hmem : ∀ P : Nat.Primes, P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primes_up_to_additive_combinatorics_sieve_2 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primes_up_to_additive_combinatorics_sieve_2 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : ∑ P ∈ primes_in_interval_additive_combinatorics_sieve x (4 * x), Real.log P =
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  rw [heq]
  exact additive_combinatorics_sieve.chebyshev_theta_lower_bound.sum_log_primes_lower_bound hx

theorem prime_in_interval_bounded {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (hP : P ∈ primes_in_interval_additive_combinatorics_sieve x y) : (P : ℝ) ≤ y := by
  have h1 : P ∈ primes_up_to_additive_combinatorics_sieve_2 y := (Finset.mem_filter.mp hP).1
  have h2 : (P : ℕ) < ⌊y⌋₊ + 1 :=
    Finset.mem_range.mp ((Finset.mem_subtype (p := Nat.Prime) (a := P)).mp h1)
  have h3 : (P : ℕ) ≤ ⌊y⌋₊ := by omega
  have h4 : ((P : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h3
  exact h4.trans (Nat.floor_le hy)

theorem weighted_avg_pigeonhole {Ps : Finset Nat.Primes} (f : Nat.Primes → ℝ) (X Y : ℝ)
    (hL : 0 < ∑ P ∈ Ps, Real.log P)
    (h : -X - (∑ P ∈ Ps, Real.log P) * Y ≤ ∑ P ∈ Ps, Real.log P * f P) :
    ∃ P ∈ Ps, -X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y ≤ f P := by
  by_contra kernel_nonzero_2
  push_neg at kernel_nonzero_2
  have hne' : Ps.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
    · rw [h0, Finset.sum_empty] at hL
      exact absurd hL (lt_irrefl 0)
    · exact h0
  have hlt : ∑ P ∈ Ps, Real.log P * f P <
      ∑ P ∈ Ps, Real.log P * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) :=
    Finset.sum_lt_sum_of_nonempty hne' fun P hP =>
      mul_lt_mul_of_pos_left (kernel_nonzero_2 P hP) (Real.log_pos (by exact_mod_cast P.2.one_lt))
  rw [← Finset.sum_mul] at hlt
  have hinv := mul_inv_cancel₀ hL.ne'
  have e : (∑ P ∈ Ps, Real.log P) * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) =
      -X - (∑ P ∈ Ps, Real.log P) * Y := by
    linear_combination (-X) * hinv
  linarith

theorem eval_invariance_under_g_transform (w : main_construction_data_additive_combinatorics_sieve) {sc : sieve_parameter_context} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (N : ℕ) (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1))
    (hX : uniform_random_variable fun ω k => X k ω) (g : equiv_relabeling_as_monodromy_matrix) :
    w.apply_pl_b_to_v P (w.build_mf_from_j_x N J fun k => loc_action g (X k)) (w.build_mf_scaled_t N t Ω P A fun k => loc_action g (X k)) =
      w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N t Ω P A X) := by
  have hU : ∀ k, uniform_random_variable (X k) := ((indep_pi_iff (E := X)).mp hX).1
  have h_build_mf_eq : w.build_mf_from_j_x N J (fun k => loc_action g (X k)) = g • w.build_mf_from_j_x N J X := by
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_from_j_x main_construction_data_additive_combinatorics_sieve.multi_sieve_apply
    rw [smul_finite_sum]
    refine congrArg (span_of_finset_pairwise Finset.univ) (funext fun k => ?_)
    exact ((J k.1).eqv g (X k) (hU k)).symm
  have h_subsolution : w.build_mf_scaled_t N t Ω P A (fun k => loc_action g (X k)) = g • w.build_mf_scaled_t N t Ω P A X := by
    unfold main_construction_data_additive_combinatorics_sieve.build_mf_scaled_t
    rw [smul_finite_sum]
    refine congrArg (span_of_finset_pairwise _) (funext fun k => ?_)
    have hl : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) :=
      Loc.comp (hU k).1 (fun v : ZMod (q k.1) => ((v.val : ZMod (P : ℕ)), v.val / Ω k.1))
    rw [smul_comm g t.toNNReal, W_equivariance g hl]
    rfl
  have e1 := w.A.pl_action_and_bilinear_form P g (w.build_mf_scaled_t N t Ω P A X) (w.build_mf_from_j_x N J X) ((w.A.pl P).base_point (w.build_mf_scaled_t N t Ω P A X))
  unfold main_construction_data_additive_combinatorics_sieve.apply_pl_b_to_v
  rw [h_build_mf_eq, h_subsolution, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, admissible_structure_entropy_decomposition_determinant.smul_eq_smul_def, e1.1, e1.2]

end prime_interval_bounds

theorem log_primes_sum_lower_bound_large_T {T : ℝ} (hT : 4 * 10 ^ 6 ≤ T) (E : Finset Nat.Primes)
    (hE : (E.card : ℝ) * Real.log T ≤ T / 8) :
    T / 8 ≤ ∑ P ∈ primes_in_interval_additive_combinatorics_sieve (T / 4) T \ E, Real.log P := by
  classical
  have hx : (10 : ℝ) ^ 6 ≤ T / 4 := by linarith
  have top_val_eq := prime_interval_bounds.log_primes_lower_bound_prime_interval_bounds hx
  rw [show 4 * (T / 4) = T by ring] at top_val_eq
  have valuation_subring_integral : 0 ≤ T := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (primes_in_interval_additive_combinatorics_sieve (T / 4) T) (fun P => P ∈ E)
    fun P : Nat.Primes => Real.log P
  have opaque_X_property_from_group_data : ∑ P ∈ (primes_in_interval_additive_combinatorics_sieve (T / 4) T).filter (fun P => P ∈ E), Real.log P ≤ (E.card : ℝ) * Real.log T := by
    calc ∑ P ∈ (primes_in_interval_additive_combinatorics_sieve (T / 4) T).filter (fun P => P ∈ E), Real.log P
        ≤ ∑ P ∈ (primes_in_interval_additive_combinatorics_sieve (T / 4) T).filter (fun P => P ∈ E), Real.log T :=
          Finset.sum_le_sum fun P hP => Real.log_le_log (by exact_mod_cast P.2.pos)
            (prime_interval_bounds.prime_in_interval_bounded valuation_subring_integral (Finset.mem_filter.mp hP).1)
      _ = (((primes_in_interval_additive_combinatorics_sieve (T / 4) T).filter (fun P => P ∈ E)).card : ℝ) * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          exact_mod_cast Finset.card_le_card fun P hP => (Finset.mem_filter.mp hP).2
  rw [Finset.sdiff_eq_filter]
  linarith

theorem main_existence_theorem_spectral_character_approximation (hH : uniform_nonempty_property) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : main_construction_data_additive_combinatorics_sieve), isometry_on_units w.A →
    ∀ (sc : sieve_parameter_context) (g : Parameters) (S z : ℝ), approx_condition_D c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.field_sieve_data sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      Ps ⊆ primes_in_interval_additive_combinatorics_sieve (sc.T / 4) sc.T → sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P →
    ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable (fun ω k => X k ω) →
      N * ∑ α ∈ A, sum_of_integrals sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
        w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X) := by
  obtain ⟨c₂, c₀, h_pos_zero_two⟩ := main_inequality_bound_spectral_character_approximation hH
  refine ⟨max c₀ (c₂ + 3), ?_⟩
  intro c' hc' w hI sc g S z hM σ hσ sigma_threshold N a q Ω hq hF J A Ps hPs top_val_eq
  have hc0 : c₀ ≤ c' := le_trans (le_max_left _ _) hc'
  have norm_inv_two_complex_le_one : c₂ + 3 ≤ c' := le_trans (le_max_right _ _) hc'
  have hz : (100 : ℝ) ≤ z := hM.h_z_lower_bound
  have hS : (100 : ℝ) ≤ S := hz.trans hM.kappa_z_bound
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hβ : 0 < g.β := g.beta_pos_x
  have h_power_bound_5 : S ^ c₂ * S ^ 3 ≤ sc.T := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hS1 norm_inv_two_complex_le_one).trans hM.s_bound_t
  have valuation_power_ratio_2 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h3 : S ^ 3 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    have lam_ge_hundred : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS 3
    have e : (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
    linarith [hM.s_bound_t]
  have h_t_pos_2 : 0 < sc.T := by linarith
  have l_pos : 0 < ∑ P ∈ Ps, Real.log P := by linarith
  by_cases hex : ∃ X₀ : ∀ k : σ × Fin N, product_finite_type → ZMod (q k.1), uniform_random_variable fun ω k => X₀ k ω
  swap
  · push_neg at hex
    obtain ⟨P, hP⟩ : Ps.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
      · rw [h0, Finset.sum_empty] at l_pos
        exact absurd l_pos (lt_irrefl 0)
      · exact h0
    exact ⟨P, hP, fun X hX => absurd hX (hex X)⟩
  obtain ⟨X₀, h_x_nonneg⟩ := hex
  have hrange : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T := by
    intro P hP
    have hmem := hPs hP
    have h1 : sc.T / 4 ≤ (P : ℝ) := (Finset.mem_filter.mp hmem).2
    have h2 := prime_interval_bounds.prime_in_interval_bounded h_t_pos_2.le hmem
    have h3 := hM.exp_neg_keta_le_three_pow
    constructor <;> linarith
  have hl := h_pos_zero_two c' hc0 w hI sc g S z hM σ N a q Ω hF J A Ps hrange X₀ h_x_nonneg
  obtain ⟨complex_matrix_analytic_diophantine_approximation, hMr⟩ : ∃ complex_matrix_analytic_diophantine_approximation : ℝ, complex_matrix_analytic_diophantine_approximation = ((Fintype.card σ * N : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMr] at hl ⊢
  obtain ⟨P, hP, p_eq_maximal_ideal⟩ := prime_interval_bounds.weighted_avg_pigeonhole (Ps := Ps)
    (fun P => w.apply_pl_b_to_v P (w.build_mf_from_j_x N J X₀) (w.build_mf_scaled_t N (scaling_factor_spectral_character_approximation sc g) Ω P A X₀) -
      N * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2))
    (2 * complex_matrix_analytic_diophantine_approximation * g.β * S ^ c₂) (complex_matrix_analytic_diophantine_approximation * g.β / S ^ 3) l_pos (by refine le_trans (le_of_eq ?_) hl; ring)
  refine ⟨P, hP, fun X hX => ?_⟩
  obtain ⟨gg, hgg⟩ := uniform_random_variable.conj h_x_nonneg hX
  have h_mul_div_assoc : X = fun k => loc_action gg (X₀ k) := by
    funext k ω
    exact (congrFun (congrFun hgg ω) k).symm
  subst h_mul_div_assoc
  rw [prime_interval_bounds.eval_invariance_under_g_transform w N J (scaling_factor_spectral_character_approximation sc g) Ω P A X₀ h_x_nonneg gg]
  have hu : 0 ≤ complex_matrix_analytic_diophantine_approximation * g.β := mul_nonneg (by rw [hMr]; positivity) hβ.le
  have hA : S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ ≤ 8 / S ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ l_pos (by positivity)]
    linarith
  have apply_bound_lemma : 17 / S ^ 3 ≤ 1 / z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h_witness_3 : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hM.kappa_z_bound 2
    have hS2 : 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
    have e : S * S ^ 2 = S ^ 3 := by ring
    nlinarith [sq_nonneg z]
  have e1 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
  have e2 := mul_le_mul_of_nonneg_left apply_bound_lemma hu
  have hneg : 2 * complex_matrix_analytic_diophantine_approximation * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ + complex_matrix_analytic_diophantine_approximation * g.β / S ^ 3 ≤ complex_matrix_analytic_diophantine_approximation * g.β / z ^ 2 := by
    have r1 : 2 * complex_matrix_analytic_diophantine_approximation * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ =
        2 * (complex_matrix_analytic_diophantine_approximation * g.β) * (S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹) := by ring
    have r2 : 2 * (complex_matrix_analytic_diophantine_approximation * g.β) * (8 / S ^ 3) + complex_matrix_analytic_diophantine_approximation * g.β / S ^ 3 = complex_matrix_analytic_diophantine_approximation * g.β * (17 / S ^ 3) := by ring
    have real_inequality_convexity : complex_matrix_analytic_diophantine_approximation * g.β / z ^ 2 = complex_matrix_analytic_diophantine_approximation * g.β * (1 / z ^ 2) := by ring
    rw [r1, real_inequality_convexity]
    linarith
  have hsum : (N : ℝ) * ∑ α ∈ A, (sum_of_integrals sc.n (a α) - g.β / z ^ 2) =
      N * ∑ α ∈ A, sum_of_integrals sc.n (a α) - N * ((A.card : ℝ) * (g.β / z ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ complex_matrix_analytic_diophantine_approximation * g.β / z ^ 2 := by
    have hc : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    have hqz : 0 ≤ g.β / z ^ 2 := div_nonneg hβ.le (sq_nonneg z)
    calc (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ N * ((Fintype.card σ : ℝ) * (g.β / z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hqz) (Nat.cast_nonneg N)
      _ = complex_matrix_analytic_diophantine_approximation * g.β / z ^ 2 := by
          rw [hMr]
          push_cast
          ring
  have eval_rename_sum_inr_eq_aeval_map : 2 * complex_matrix_analytic_diophantine_approximation * g.β / z ^ 2 = 2 * (complex_matrix_analytic_diophantine_approximation * g.β / z ^ 2) := by ring
  rw [eval_rename_sum_inr_eq_aeval_map]
  linarith

end spectral_character_approximation
