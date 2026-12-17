module

public import Proofs.sieve_equidistribution_estimate
public import Proofs.rational_approx_sum
public import Proofs.cone_divergence_independence
public import Proofs.rational_scalar_approximation

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.rational_approximation_sum

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.matrix_word_data spectral_character_approximation.sieve_equidistribution

variable {w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem exists_omega_ge_M (L : ℝ) : ∃ ω : prime_weight_structure, L ≤ ω.Λ := by
  set Λ : ℝ := max L 1 with hΛ
  have h_norm_nonzero : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈Real.exp Λ⌉₊ + 7)
  have h_nonneg_6 : 7 ≤ p := by omega
  have hpe : Real.exp Λ ≤ p := by
    have h1 : Real.exp Λ ≤ (⌈Real.exp Λ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈Real.exp Λ⌉₊ ≤ p)
    linarith
  have nonvanishing_log_representation : Λ ≤ Real.log p := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) hpe
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨prime_weight_structure.mk {P} (fun Q => if Q = P then 1 else 0) Λ h_norm_nonzero ?_ ?_ ?_ ?_ ?_, le_max_left _ _⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact h_nonneg_6
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    simp only [↓reduceIte]
    rw [le_div_iff₀ h_norm_nonzero, one_mul]
    exact nonvanishing_log_representation

private theorem rational_approximation_sum_rational_approximation_2 (ω : prime_weight_structure) {S R₀ B₀ : ℝ} {N : ℕ} (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ ω.Λ)
    (hR₀ : 0 ≤ R₀) (hB₀ : 0 ≤ B₀) (hRS : R₀ ≤ S) (hBS : B₀ ≤ S) (h_reduction_bound : (N : ℝ) * (R₀ + 1 / S) ≤ S)
    (nat_le_mul_height : (N : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤ S)
    {σ : Type} (u : σ → w.A.M.F) :
    ∀ l : List σ, l.length ≤ N → (∀ i ∈ l, IsRat w.d (u i) R₀ B₀) →
      ∃ z, IsRat w.d z (l.length * (R₀ + 1 / S))
          (l.length * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S)) ∧
        dist z ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (1 / S) := by
  have hS0 : 0 < S := by linarith
  have h_delta_nonneg_3 : 0 ≤ 1 / S := by positivity
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have nonvanishing_log_representation : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_rpow_pos : 0 ≤ R₀ + 1 / S := by linarith
  have h_alg_indep_apply : 0 ≤ B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, by simpa using IsRat.zero_2 w.f_prime_additive, by simp⟩
  | cons a l ih =>
    intro hlen hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons] at hlen ⊢
    have hl' : ∀ i ∈ l, IsRat w.d (u i) R₀ B₀ := fun i hi => hl i (List.mem_cons_of_mem a hi)
    obtain ⟨z, hz, hd⟩ := ih (by omega) hl'
    have h_eta_times_n1_bound : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    have factorization_eq : (l.length : ℝ) * (R₀ + 1 / S) ≤ N * (R₀ + 1 / S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_rpow_pos
    have l_le_l_plus_kq : (l.length : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤
        N * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_alg_indep_apply
    obtain ⟨z', hz', hd', -⟩ := rational_approximation_sum_existence w.f_prime_additive ω hS le_rfl hδ1 hRS (factorization_eq.trans h_reduction_bound) hBS
      (l_le_l_plus_kq.trans nat_le_mul_height) hΛ (hl a List.mem_cons_self) hz
    refine ⟨z', hz'.mono ?_ ?_, ?_⟩
    · push_cast; linarith
    · have key : 10 ^ 4 * (R₀ + l.length * (R₀ + 1 / S) + 1) * Real.log S ≤
          10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by
        apply mul_le_mul_of_nonneg_right _ nonvanishing_log_representation; linarith
      push_cast; linarith
    · calc dist z' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist z' (u a ⊞₂ z) + dist (u a ⊞₂ z) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ 1 / S + (dist (u a) (u a) + dist z ((l.map u).foldr (· ⊞₂ ·) 0)) :=
          add_le_add hd' (op_lipschitz _ _ _ _)
        _ ≤ ((l.length + 1 : ℕ) : ℝ) * (1 / S) := by push_cast; simp only [dist_self]; linarith

private theorem foldr_sum_distance_bound_rational_approximation_2 {σ : Type} (u v : σ → w.A.M.F) {e : ℝ} :
    ∀ l : List σ, (∀ i ∈ l, dist (u i) (v i) ≤ e) →
      dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * e := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    calc _ ≤ dist (u a) (v a) + dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) :=
          op_lipschitz _ _ _ _
      _ ≤ ((l.length + 1 : ℕ) : ℝ) * e := by push_cast; linarith

private theorem finset_sum_eq_foldr {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    span_of_finset_pairwise s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl

theorem approximation_with_small_error {sc : sieve_parameter_context} (eval2_homogeneous_scaling_compatible_embedding_lifting : zmod_equidistribution_main.sieve_condition sc) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.field_sieve_data sc (Q α) (g α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    matrix_word_data.shift_invariance_bounds (spectral_character_approximation.sieve_equidistribution.scaled_zmod_module ρ₀ J) (sc.T ^ (1 / 100 : ℝ) * sc.G) (sc.T ^ (1 / 100 : ℝ) * sc.G ^ 2) (2 / sc.T ^ 2) := by
  intro X hX
  obtain ⟨h_t_lower_bound, -, h_ramification_tower⟩ := eval2_homogeneous_scaling_compatible_embedding_lifting
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_zero_2
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with card_def_x
  have valuation_subring_integral : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.sc_T_lower_bound
  have transition_matrix_existence : 0 ≤ k := Real.rpow_nonneg valuation_subring_integral.le _
  have factorial_degree_bound : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have h_sc_lower_bound : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul valuation_subring_integral.le]; norm_num
  have hgk_component : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_t_lower_bound (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_t_lower_bound
  have from_membership : 1 ≤ k := le_trans (by norm_num) hgk_component
  have h_length_bound_2 : k ≤ sc.T := by rw [factorial_degree_bound]; exact le_self_pow₀ from_membership (by norm_num)
  have h_ideal_gen_prop : sc.T ≤ G := sc.t_upper_bound
  have h_alg_map_mem : k ≤ G := h_length_bound_2.trans h_ideal_gen_prop
  have wronskian_valuation_bounds_2 : 1 ≤ G := from_membership.trans h_alg_map_mem
  have h_min_spec : 0 < G := by linarith
  have valuation_bound_submodule_2 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have proper_analytic_action_4 : ∀ α, uniform_random_variable fun o => X o α := fun α => additive_combinatorics_sieve.independent_projection_additive_combinatorics_sieve (X := fun α o => X o α) hX α
  choose y hy h_directed using fun α => (J α).approx _ (proper_analytic_action_4 α)
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) with hc
  have h_pair_elim : ∀ α, (c α : ℝ) ≤ k := fun α => by
    have : (((r - (α.2 : ℕ) : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le _ _
    simp only [hc, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hu : ∀ α, IsRat w.d (c α • y α) (k * G) (k * G) := fun α =>
    (IsRat.isRat_smul (hy α) (c α)).mono (mul_le_mul_of_nonneg_right (h_pair_elim α) h_min_spec.le)
      (mul_le_mul_of_nonneg_right (h_pair_elim α) h_min_spec.le)
  have huv : ∀ α, dist (c α • y α) (c α • (J α).Y (fun o => X o α)) ≤ k * sc.e := fun α => by
    rw [entropy_decomposition_determinant.normed_smul_metric_space.dist_smul_eq_mul_dist_v2]
    exact mul_le_mul (h_pair_elim α) (h_directed α) dist_nonneg transition_matrix_existence
  set S : ℝ := k ^ 10 * G ^ 2 with hS
  have h_intro_27 : (10 : ℝ) ^ 50 ≤ k ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) hgk_component 10
    rw [← pow_mul] at this; exact this
  have term_pfijol : G ≤ G ^ 2 := le_self_pow₀ wronskian_valuation_bounds_2 two_ne_zero
  have hS1 : k ^ 10 ≤ S := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ wronskian_valuation_bounds_2 : (1 : ℝ) ≤ G ^ 2) (pow_nonneg transition_matrix_existence 10)
    rw [hS]; linarith
  have h_height_bound_6 : 100 ≤ S := le_trans (by norm_num) (h_intro_27.trans hS1)
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have h_delta_nonneg_3 : 0 ≤ 1 / S := by positivity
  have he0 := sc.chain_edge_lengths_positive
  have e_over_t_le_one : sc.e * sc.T ≤ 1 := (le_div_iff₀ valuation_subring_integral).1 sc.linear_log_cubic_bound
  have transfer_prop_a : k ^ 2 ≤ k ^ 10 := pow_le_pow_right₀ from_membership (by norm_num)
  have h_bound_86 : (10 : ℝ) ^ 40 ≤ k ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) hgk_component 8
    rw [← pow_mul] at this; exact this
  have truncated_lemma : 2 * k ^ 2 ≤ k ^ 10 := by
    have e1 : k ^ 10 = k ^ 8 * k ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right h_bound_86 (pow_nonneg transition_matrix_existence 2)
    rw [e1]; linarith [pow_nonneg transition_matrix_existence 2]
  have h_ratio_bound_3 : 5 * 10 ^ 5 * k ^ 3 ≤ k ^ 10 := by
    have h_iterate_product_bound_2 : (10 : ℝ) ^ 35 ≤ k ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num) hgk_component 7
      rw [← pow_mul] at this; exact this
    have e1 : k ^ 10 = k ^ 7 * k ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right h_iterate_product_bound_2 (pow_nonneg transition_matrix_existence 3)
    rw [e1]; linarith [pow_nonneg transition_matrix_existence 3]
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have k_pow5_le_sct : k ^ 5 ≤ sc.T := by rw [factorial_degree_bound]; exact pow_le_pow_right₀ from_membership (by norm_num)
    have val_transform_under_rational_map : k ^ 5 * sc.e ≤ 1 := by
      have := mul_le_mul_of_nonneg_right k_pow5_le_sct he0.le
      rw [mul_comm sc.T] at this; linarith
    have const_fn_bound : G * k ^ 5 ≤ G / sc.e := by
      rw [le_div_iff₀ he0]
      calc G * k ^ 5 * sc.e = G * (k ^ 5 * sc.e) := by ring
        _ ≤ G * 1 := mul_le_mul_of_nonneg_left val_transform_under_rational_map h_min_spec.le
        _ = G := mul_one G
    calc S ^ 10 = (G * k ^ 5) ^ 20 := by rw [hS]; ring
      _ ≤ (G / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) const_fn_bound 20
      _ ≤ sc.ω.Λ := sc.scale_bound
  have h_kg_nonneg : 0 ≤ k * G := by positivity
  have hRS : k * G ≤ S := by
    rw [hS]; exact mul_le_mul (le_self_pow₀ from_membership (by norm_num)) term_pfijol h_min_spec.le (pow_nonneg transition_matrix_existence 10)
  have hinner : (N : ℝ) * (k * G + 1 / S) ≤ 2 * k ^ 2 * G := by
    have h1 : k * G + 1 / S ≤ 2 * (k * G) := by
      have := one_le_mul_of_one_le_of_one_le from_membership wronskian_valuation_bounds_2
      linarith
    calc (N : ℝ) * (k * G + 1 / S) ≤ k * (2 * (k * G)) := mul_le_mul hnm h1 (by positivity) transition_matrix_existence
      _ = 2 * k ^ 2 * G := by ring
  have h_top_val_bound : (N : ℝ) * (k * G + 1 / S) ≤ k ^ 10 * G :=
    hinner.trans (mul_le_mul_of_nonneg_right truncated_lemma h_min_spec.le)
  have h_reduction_bound : (N : ℝ) * (k * G + 1 / S) ≤ S :=
    h_top_val_bound.trans (by rw [hS]; exact mul_le_mul_of_nonneg_left term_pfijol (pow_nonneg transition_matrix_existence 10))
  have h_log_le_7 : Real.log S ≤ 12 * G := by
    have h_s_upper_bound : S ≤ G ^ 12 := by
      have := pow_le_pow_left₀ transition_matrix_existence h_alg_map_mem 10
      calc S = k ^ 10 * G ^ 2 := hS
        _ ≤ G ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 12 := by ring
    calc Real.log S ≤ Real.log (G ^ 12) := Real.log_le_log hS0 h_s_upper_bound
      _ = 12 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * G := by linarith [Real.log_le_sub_one_of_pos h_min_spec]
  have h_log_nonneg_59 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_exp_inequality_2 : (N : ℝ) * (k * G + 1 / S) + k * G + 1 ≤ 4 * k ^ 2 * G := by
    have h1 : k * G ≤ k ^ 2 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ from_membership two_ne_zero) h_min_spec.le
    have h2 : 1 ≤ k ^ 2 * G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ from_membership) wronskian_valuation_bounds_2
    linarith
  have h_second_component_20 : k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
      5 * 10 ^ 5 * k ^ 2 * G ^ 2 := by
    have h1 : 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
        10 ^ 4 * (4 * k ^ 2 * G) * (12 * G) :=
      mul_le_mul (by linarith) h_log_le_7 h_log_nonneg_59 (by positivity)
    have h2 : k * G ≤ k ^ 2 * G ^ 2 :=
      mul_le_mul (le_self_pow₀ from_membership two_ne_zero) term_pfijol h_min_spec.le (pow_nonneg transition_matrix_existence 2)
    have e1 : (10 : ℝ) ^ 4 * (4 * k ^ 2 * G) * (12 * G) = 480000 * (k ^ 2 * G ^ 2) := by ring
    have e2 : (5 : ℝ) * 10 ^ 5 * k ^ 2 * G ^ 2 = 500000 * (k ^ 2 * G ^ 2) := by ring
    rw [e2]; linarith
  have nat_le_mul_height : (N : ℝ) * (k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S) ≤
      k ^ 10 * G ^ 2 := by
    calc _ ≤ k * (5 * 10 ^ 5 * k ^ 2 * G ^ 2) := mul_le_mul hnm h_second_component_20 (by positivity) transition_matrix_existence
      _ = 5 * 10 ^ 5 * k ^ 3 * G ^ 2 := by ring
      _ ≤ k ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right h_ratio_bound_3 (by positivity)
  have hlen : (Finset.univ : Finset (Φ × Fin (r + 1))).toList.length = N := by
    rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨z, hz, h_extra_34⟩ := rational_approximation_sum_rational_approximation_2 sc.ω h_height_bound_6 hΛ h_kg_nonneg h_kg_nonneg hRS hRS h_reduction_bound nat_le_mul_height (fun α => c α • y α)
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList hlen.le (fun i _ => hu i)
  have h_forall_k_j := foldr_sum_distance_bound_rational_approximation_2 (fun α => c α • y α) (fun α => c α • (J α).Y (fun o => X o α))
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList (fun i _ => huv i)
  rw [hlen] at hz h_extra_34 h_forall_k_j
  have hY : (spectral_character_approximation.sieve_equidistribution.scaled_zmod_module ρ₀ J).Y X =
      ((Finset.univ : Finset (Φ × Fin (r + 1))).toList.map
        (fun α => c α • (J α).Y (fun o => X o α))).foldr (· ⊞₂ ·) 0 := rfl
  refine ⟨z, hz.mono ?_ ?_, ?_⟩
  · rw [h_sc_lower_bound]; exact h_top_val_bound
  · rw [h_sc_lower_bound]; exact nat_le_mul_height
  · rw [hY]
    refine (dist_triangle _ _ _).trans ((add_le_add h_extra_34 h_forall_k_j).trans ?_)
    have e_t_pow_le : sc.e * sc.T ^ 20 ≤ 1 := by
      have h := h_ramification_tower
      rw [Real.rpow_neg valuation_subring_integral.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have h_t_le_sq : 0 < sc.T ^ 20 := by positivity
      calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h h_t_le_sq.le
        _ = 1 := inv_mul_cancel₀ h_t_le_sq.ne'
    have analytic_approx : 1 ≤ sc.T := le_trans (by norm_num) sc.sc_T_lower_bound
    have hA : (N : ℝ) * (1 / S) * sc.T ^ 2 ≤ 1 := by
      have sc_sq_le_g_sq : sc.T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ valuation_subring_integral.le h_ideal_gen_prop 2
      have h_meet_step : (N : ℝ) * sc.T ^ 2 ≤ k * G ^ 2 := mul_le_mul hnm sc_sq_le_g_sq (by positivity) transition_matrix_existence
      have h_local_property : k * G ^ 2 ≤ S := by
        rw [hS]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ from_membership (by norm_num)) (by positivity)
      calc (N : ℝ) * (1 / S) * sc.T ^ 2 = (N * sc.T ^ 2) / S := by ring
        _ ≤ S / S := div_le_div_of_nonneg_right (h_meet_step.trans h_local_property) hS0.le
        _ = 1 := div_self hS0.ne'
    have hB : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ 1 := by
      have h_bound_98 : k ^ 2 ≤ sc.T := by rw [factorial_degree_bound]; exact pow_le_pow_right₀ from_membership (by norm_num)
      have h1 : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ k ^ 2 * sc.e * sc.T ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ k * sc.e))
          (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        calc _ ≤ k * (k * sc.e) * sc.T ^ 2 := this
          _ = _ := by ring
      have h2 : k ^ 2 * sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by
        have := mul_le_mul_of_nonneg_right h_bound_98 (by positivity : (0 : ℝ) ≤ sc.e * sc.T ^ 2)
        calc k ^ 2 * sc.e * sc.T ^ 2 = k ^ 2 * (sc.e * sc.T ^ 2) := by ring
          _ ≤ sc.T * (sc.e * sc.T ^ 2) := this
          _ = _ := by ring
      have h3 : sc.e * sc.T ^ 3 ≤ sc.e * sc.T ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ analytic_approx (by norm_num)) he0.le
      linarith
    rw [le_div_iff₀ (by positivity), add_mul]
    linarith

end spectral_character_approximation.rational_approximation_sum

