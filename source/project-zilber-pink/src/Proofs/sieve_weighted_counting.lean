module
public import Proofs.multivariate_product_bound
public import Proofs.crt_zmod_decomposition
public import Proofs.pairwise_independence_sum

namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open scoped NNReal BigOperators
namespace additive_combinatorics_sieve
namespace sieve_entropy_norm_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.normed_smul_metric_space

theorem sieve_weighted_counting_bound (w : main_construction_data_additive_combinatorics_sieve) {σ : Type} [Fintype σ] [DecidableEq σ] {N rho_image_in_ball : ℕ} [NeZero rho_image_in_ball]
    (Ω : σ → ℕ) (h_omega_dvd : ∀ α, Ω α ∣ rho_image_in_ball) (witt_map_in_graded_ideal : ∀ α, 1 ≤ Ω α) {T z : ℝ} (hT : 100 ≤ T)
    (h_power_le_omega : ∀ α, T ^ 41 ≤ (Ω α : ℝ)) (Ps : Finset Nat.Primes) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T)
    (h_hgq : Real.log rho_image_in_ball ≤ z) (hypothesis_z : z ≤ T)
    (good_point_structure_analytic_rigidity_jet_transfer : σ × Fin N → saturation_set → ZMod rho_image_in_ball) (h_proper_action_7 : proper_analytic_action_data fun ω k => good_point_structure_analytic_rigidity_jet_transfer k ω) (S : σ → (saturation_set → ZMod rho_image_in_ball) → w.A.M.F)
    (h_equiv_up : ∀ α, Eqv (S α)) (h_sieve_weight_2 : ∀ α X, proper_analytic_action_data X → (S α X).step_mean = 0)
    (hnorm : ∀ α X, proper_analytic_action_data X → p_adic_norm_formula (S α X) ≤ 2 * Real.sqrt (2 * T))
    (hshift : ∀ α X, proper_analytic_action_data X → ∀ (Δ : Type) [Fintype Δ] (Z : saturation_set → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ T) →
        dist (S α (coprimality_of_Z_up X (κ ∘ Z)) ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) (S α X ⊞₂ gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z) ≤ (T ^ 20)⁻¹)
    (hpos : ∀ α X, proper_analytic_action_data X → ∀ (Δ : Type) (Z : saturation_set → Δ), Loc Z → H Z ≤ T ^ 10 →
        -(T ^ 20)⁻¹ ≤ fin_sum_inclusion (S α X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant Z))
    (h_morphism_eval_4 : ∀ α X, proper_analytic_action_data X → fin_sum_inclusion (S α X) (gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / Ω α)) ≤ (T ^ 20)⁻¹)
    (s : σ → Nat.Primes → ℝ) (minkowski_construction : Nat.Primes → ℝ) (hs0 : ∀ α P, 0 ≤ s α P)
    (infl_s_le_iterate_2 : ∀ α P, s α P ≤ minkowski_construction P) (field_val_2 : ∀ P, 0 ≤ minkowski_construction P) :
    combine_integrals (mk_finite_support_element Ps (fun P => span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
                       (s k.1 P).toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
                         (fun ω => (((good_point_structure_analytic_rigidity_jet_transfer k ω).val : ZMod (P : ℕ)), (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1, (0 : Fin 1)))))
        (span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => S k.1 (good_point_structure_analytic_rigidity_jet_transfer k)) ⊞₂
          (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1)) -
      2 * combine_integrals (mk_finite_support_element Ps (fun P => span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
            (fun ω => (((good_point_structure_analytic_rigidity_jet_transfer k ω).val : ZMod (P : ℕ)), (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1, (0 : Fin 1)))))
        ((⌈T ^ 3⌉₊ : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1)) ≤
      ∑ P ∈ Ps, Real.log P *
        (∑ ceil_t_pow : σ × Fin N, s ceil_t_pow.1 P * Real.log P + minkowski_construction P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * mutual_info_fano_fintype (2 * (T ^ 40)⁻¹) (2 * T)))) +
          2 * p_adic_norm_formula (span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => S k.1 (good_point_structure_analytic_rigidity_jet_transfer k)) ⊞₂
            (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
              (fun ω (k : σ × Fin N) => (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1)).is_rat_of) ∧
    weighted_log_distance (mk_finite_support_element Ps (fun P => span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
            (fun ω => (((good_point_structure_analytic_rigidity_jet_transfer k ω).val : ZMod (P : ℕ)), (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1, (0 : Fin 1))))) ≤
      ∑ P ∈ Ps, Real.log P * (minkowski_construction P * Real.sqrt (Fintype.card (σ × Fin N) * z)) := by
  have h_t_pos_2 : (0 : ℝ) < T := by linarith
  have analytic_approx_3 : (1 : ℝ) ≤ T := by linarith
  have hqv : ∀ k : σ × Fin N, rho_image_in_ball = Ω k.1 * (rho_image_in_ball / Ω k.1) := fun k => (Nat.mul_div_cancel' (h_omega_dvd k.1)).symm
  have cons_le_sum_pairs : ∀ k : σ × Fin N, NeZero (rho_image_in_ball / Ω k.1) := fun k =>
    ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd (NeZero.pos rho_image_in_ball) (h_omega_dvd k.1)) (witt_map_in_graded_ideal k.1))⟩
  have h_val_nonzero : mk_finite_support_element Ps (fun P => span_of_finset_pairwise Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
        (fun ω => (((good_point_structure_analytic_rigidity_jet_transfer k ω).val : ZMod (P : ℕ)), (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1, (0 : Fin 1)))) =
      define_multivariate_product_function w (Ω := fun k : σ × Fin N => Ω k.1) (v := fun k => rho_image_in_ball / Ω k.1) Ps good_point_structure_analytic_rigidity_jet_transfer
        (fun P k => (s k.1 P).toNNReal) := by
    simp only [define_multivariate_product_function, convex_combination_probabilistic_independence_bounds_3]
    congr 1
    funext P
    congr 1
    funext k
    congr 1
    exact crt_trivial_fin_equiv _ _ (hqv k) (good_point_structure_analytic_rigidity_jet_transfer k)
  have hlt : ∀ (α : σ) (x : ZMod rho_image_in_ball), x.val / Ω α < rho_image_in_ball / Ω α := fun α x =>
    Nat.div_lt_div_of_lt_of_dvd (h_omega_dvd α) (ZMod.val_lt x)
  have h_kernel_quotient_eq : ∀ (X : saturation_set → ZMod rho_image_in_ball) (α : σ), gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω => (X ω).val / Ω α) =
      gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (mod_reduction_by_division (Ω α) (rho_image_in_ball / Ω α) X) := by
    intro X α
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      simp only [mod_reduction_by_division] at h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt α (X ω)), ZMod.val_cast_of_lt (hlt α (X ω'))] at this
    · intro ω ω' h
      simp only [mod_reduction_by_division, h]
  have h_kernel_quotient : gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1) =
      gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => mod_reduction_by_division (Ω k.1) (rho_image_in_ball / Ω k.1) (good_point_structure_analytic_rigidity_jet_transfer k) ω) := by
    apply W_eq_of_mutual_equiv
    · intro ω ω' h
      funext k
      have h' := congrFun h k
      simp only [mod_reduction_by_division] at h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (hlt k.1 (good_point_structure_analytic_rigidity_jet_transfer k ω)), ZMod.val_cast_of_lt (hlt k.1 (good_point_structure_analytic_rigidity_jet_transfer k ω'))] at this
    · intro ω ω' h
      funext k
      simp only [mod_reduction_by_division, congrFun h k]
  refine ⟨?_, ?_⟩
  · have hr1 : 1 ≤ ⌈T ^ 3⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have log_witness_bound : ∀ P ∈ Ps, Real.log (P : ℕ) ≤ T := fun P hP => by
      have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      linarith [Real.log_le_sub_one_of_pos hP0, hPs P hP]
    have h_ceil_t_cubed_bound : ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ) * T ≤ T ^ 10 := by
      push_cast
      have implies_chain_step : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ analytic_approx_3
      have r_le_bound : (⌈T ^ 3⌉₊ : ℝ) ≤ T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      calc 2 * (⌈T ^ 3⌉₊ : ℝ) * T ≤ 2 * (2 * T ^ 3) * T := by gcongr; linarith
        _ = 4 * T ^ 4 := by ring
        _ ≤ T * T ^ 4 := by gcongr; linarith
        _ = T ^ 5 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have iterated_tower_bounds_3 : 2 * T ≤ T ^ 10 := by
      calc 2 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) h_t_pos_2.le
        _ = T ^ 2 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ analytic_approx_3 (by norm_num)
    have key := complex_shifted_distance_inequality w (σ := σ × Fin N) (q := fun _ => rho_image_in_ball) (Ω := fun k => Ω k.1)
      (v := fun k => rho_image_in_ball / Ω k.1) hqv (fun k => S k.1) (fun k => h_equiv_up k.1)
      (fun k X hX => h_sieve_weight_2 k.1 X hX) h_proper_action_7 Ps (fun P k => (s k.1 P).toNNReal)
      (fun P => (minkowski_construction P).toNNReal) (fun P k => Real.toNNReal_le_toNNReal (infl_s_le_iterate_2 k.1 P)) ⌈T ^ 3⌉₊ hr1
      (T := 2 * T) (τ := (T ^ 40)⁻¹) (σ₀ := (T ^ 20)⁻¹) (κ₁ := (T ^ 20)⁻¹) (κ₂ := (T ^ 20)⁻¹)
      (fun P hP k => by
        have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
        have zero_character_bounded_denominator : (0 : ℝ) < (rho_image_in_ball : ℝ) := by exact_mod_cast NeZero.pos rho_image_in_ball
        rw [Real.log_mul hP0.ne' zero_character_bounded_denominator.ne']
        linarith [log_witness_bound P hP])
      (fun P hP k => by
        rw [div_le_iff₀ (by linarith [h_power_le_omega k.1, pow_pos h_t_pos_2 41]), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos h_t_pos_2 40)]
        calc (P : ℝ) * T ^ 40 ≤ T * T ^ 40 := by gcongr; exact hPs P hP
          _ = T ^ 41 := by ring
          _ ≤ _ := h_power_le_omega k.1)
      (by
        rw [inv_le_comm₀ (pow_pos h_t_pos_2 40) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ T := by linarith
          _ ≤ T ^ 40 := le_self_pow₀ analytic_approx_3 (by norm_num))
      (fun k => hnorm k.1 (good_point_structure_analytic_rigidity_jet_transfer k) (fiberwise_independent h_proper_action_7 k))
      (fun P hP k Δ _ Z κ h_ae_linear h_local_analytic_frac hH hκ => hshift k.1 (good_point_structure_analytic_rigidity_jet_transfer k) (fiberwise_independent h_proper_action_7 k) Δ Z κ h_ae_linear h_local_analytic_frac
        (le_trans hH (le_trans (mul_le_mul_of_nonneg_left (log_witness_bound P hP) (Nat.cast_nonneg _)) h_ceil_t_cubed_bound))
        (fun d => by
          obtain ⟨h0, h1⟩ := hκ d
          have : (κ d : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by exact_mod_cast h0)]
          linarith [hPs P hP]))
      (fun k Δ Z h_local_analytic_frac hH => hpos k.1 (good_point_structure_analytic_rigidity_jet_transfer k) (fiberwise_independent h_proper_action_7 k) Δ Z h_local_analytic_frac (le_trans hH iterated_tower_bounds_3))
      (fun k => by
        rw [← h_kernel_quotient_eq]
        exact h_morphism_eval_4 k.1 (good_point_structure_analytic_rigidity_jet_transfer k) (fiberwise_independent h_proper_action_7 k))
    have e1 : span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => S k.1 (good_point_structure_analytic_rigidity_jet_transfer k)) ⊞₂
        (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1) =
        span_of_finset_pairwise Finset.univ (fun k : σ × Fin N => S k.1 (good_point_structure_analytic_rigidity_jet_transfer k)) ⊞₂
        ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
          (fun ω (k : σ × Fin N) => mod_reduction_by_division (Ω k.1) (rho_image_in_ball / Ω k.1) (good_point_structure_analytic_rigidity_jet_transfer k) ω) := by
      rw [h_kernel_quotient]
      push_cast
      rfl
    have e2 : (⌈T ^ 3⌉₊ : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant (fun ω (k : σ × Fin N) => (good_point_structure_analytic_rigidity_jet_transfer k ω).val / Ω k.1) =
        ((⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • gamma_condition w.A.toadmissible_structure_entropy_decomposition_determinant
          (fun ω (k : σ × Fin N) => mod_reduction_by_division (Ω k.1) (rho_image_in_ball / Ω k.1) (good_point_structure_analytic_rigidity_jet_transfer k) ω) := by
      rw [h_kernel_quotient]
    rw [h_val_nonzero, e2, e1]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Real.coe_toNNReal _ (field_val_2 P)]
    simp only [Real.coe_toNNReal _ (hs0 _ _)]
    ring
  · rw [h_val_nonzero]
    exact log_bound_for_product_function w (σ := σ × Fin N) (q := fun _ => rho_image_in_ball) (Ω := fun k => Ω k.1)
      (v := fun k => rho_image_in_ball / Ω k.1) hqv h_proper_action_7 Ps (fun P k => (s k.1 P).toNNReal) minkowski_construction
      (fun P k => by rw [Real.coe_toNNReal _ (hs0 _ _)]; exact infl_s_le_iterate_2 k.1 P) (fun k => h_hgq)

end sieve_entropy_norm_bounds
end additive_combinatorics_sieve
