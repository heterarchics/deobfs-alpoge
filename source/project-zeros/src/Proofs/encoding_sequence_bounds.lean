module
public import Proofs.height_weighted_morphism
public import Proofs.galois_field_decomposition
public import Proofs.replacement_inequality_bounds
public import Proofs.galois_decomposition_bounds
public import Proofs.field_main_existence_2
public import Proofs.prime_conductor_bound
public import Proofs.equidistribution_convolution

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.encoding_injectivity_and_sequence_bounds
open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem encoding_injective_in_second_component {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (extended_index_from_prime p j α : extended_index_type_main_existence_theorem κ Ps n) = extended_index_from_prime p j' α') : α = α' := by
  unfold extended_index_from_prime at h
  split_ifs at h <;> simp_all

theorem encoding_nonzero_index_form {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (extended_index_from_prime p j α : extended_index_type_main_existence_theorem κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem encoding_consecutive_indices_differ {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≤ 2 * n) (α : κ) :
    (extended_index_from_prime p j α : extended_index_type_main_existence_theorem κ Ps n) ≠ extended_index_from_prime p (j + 1) α := by
  intro h
  rw [encoding_nonzero_index_form p (Nat.succ_ne_zero j)] at h
  by_cases h0 : j = 0
  · subst h0
    simp [extended_index_from_prime] at h
  · rw [encoding_nonzero_index_form p h0] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem pointwise_update_bound {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

theorem telescoping_sequence_bound (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

theorem exponential_power_inequality_encoding_injectivity_and_sequence_bounds (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (pow_k_eq_16 : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  have hA : 0 ≤ P ^ (f - 1) * (β * Real.exp (a * η)) := by positivity
  have he : Real.exp (t * η) = Real.exp (a * η) * Real.exp ((t - a) * η) := by
    rw [← Real.exp_add]; ring_nf
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  rw [he, hPf]
  have h2 : Real.exp ((t - a) * η) ≤ P / 2 := by linarith [Real.exp_pos ((t - a) * η)]
  calc P ^ (f - 1) * (β * (Real.exp (a * η) * Real.exp ((t - a) * η)))
      = (P ^ (f - 1) * (β * Real.exp (a * η))) * Real.exp ((t - a) * η) := by ring
    _ ≤ (P ^ (f - 1) * (β * Real.exp (a * η))) * (P / 2) := mul_le_mul_of_nonneg_left h2 hA
    _ = P ^ (f - 1) * P * (β * Real.exp (a * η)) / 2 := by ring

theorem power_bound_from_ratio_encoding_injectivity_and_sequence_bounds (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem seq_monotone (g : Parameters) {i i' : ℕ} (h : i ≤ i') : exponential_weight_main_existence_theorem g i ≤ exponential_weight_main_existence_theorem g i' := by
  unfold exponential_weight_main_existence_theorem
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) g.h_eta_pos_4.le)) g.beta_pos_x.le

theorem seq_lower_bound_beta (g : Parameters) (i : ℕ) : g.β ≤ exponential_weight_main_existence_theorem g i := by
  have := seq_monotone g (Nat.zero_le i)
  simpa [exponential_weight_main_existence_theorem] using this

theorem seq_recurrence_exp (g : Parameters) (i : ℕ) : Real.exp (-g.η) * exponential_weight_main_existence_theorem g (i + 1) = exponential_weight_main_existence_theorem g i := by
  unfold exponential_weight_main_existence_theorem
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.encoding_injectivity_and_sequence_bounds

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_existence_large_threshold (hH : uniform_nonempty_property L) : ∃ threshold_nat_2 : ℕ, 10 ≤ threshold_nat_2 ∧ ∀ c₂ : ℕ, threshold_nat_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
      σ ≠ 1 →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, letI := U.lv.h_lv_instance; ∀ p (hp : p ∈ Ps),
      inner_product_form (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field))
                          (w.field_map p ((U.ctx p hp).U.combine_x _ ((U.ctx p hp).weak_norm_gives_coverage fun α => (U.bounded_family_cond p hp).2 _)
                            fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ sc.n α))) ≤
        inner_product_form (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field))
          (w.field_map p ((U.ctx p hp).U.combine_x _ ((U.ctx p hp).weak_norm_gives_coverage fun α => (U.bounded_family_cond p hp).2 _)
            fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨combined_param, hermitian_matrix_eq, hA⟩ := replacement_inequality_sigma_trivial hH
  obtain ⟨tower_height_base, h_nonvanishing_5, hB⟩ := replacement_inequality_sigma_nontrivial hH
  refine ⟨max combined_param tower_height_base, le_trans (by norm_num) (le_trans hermitian_matrix_eq (le_max_left _ _)), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := main_existence_for_large_c (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := monotonicity_in_index_main_existence_theorem (L := L) c₂ cF
  obtain ⟨matrix_divisibility_implies_subspace_preservation, h3⟩ := existence_of_threshold_constant_for_transition_bound (L := L) c₂ cF
  obtain ⟨four_element_fin_vector, h4⟩ := field_main_existence_2.field_main_existence_field_main_existence_3 hH c₂ cF
  refine ⟨max (max c1 c2) (max matrix_divisibility_implies_subspace_preservation four_element_fin_vector), ?_⟩
  intro c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.h_lv_instance
  have hc1 : c1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have norm_inv_two_complex_le_one : c2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : matrix_divisibility_implies_subspace_preservation ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_c_sq_bound : four_element_fin_vector ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have derivation_valuation_transfer_from_hypotheses := h4 c h_c_sq_bound w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U
  have h_open_cover := U.bounded_family_cond p hp
  have h_compat : (U.ctx p hp).iA = iA := U.ia_eq_ia p hp
  have h_identity_fixes_period := h3 c hc3 w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.n_at_least_one
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have k_eta_bound_2 : Real.exp (g.K * g.η) ≤ sc.T := hyp.beta_T_bounds.1.2.2.1
  have hf := field_prime_conductor_bound.prime_lower_bound_field_prime_conductor_bound p
  have hq_inv : (0 : ℝ) < prime_ideal_degree p := by exact_mod_cast p.1.P.2.pos
  have h_q_plus_one_bound : (1 : ℝ) ≤ prime_power_exponent p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : uniform_random_variable (fun o γ => U.lv.doubly_stoch_matrix_field γ o) := (entropy_decomposition_determinant.probabilistic_independence_bounds.modular_pair_constructions.pair_independence_from_joint U.lv.proper_action_data_4).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_domain : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).good_norm_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [encoding_injectivity_and_sequence_bounds.encoding_nonzero_index_form _ hk]
    exact h1 c hc1 w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U p hp α _
  have h_exp_weight_bound : ∀ i, i ≤ g.K → exponential_weight_main_existence_theorem g i ≤ g.β * sc.T ^ 2 := by
    intro i hi
    unfold exponential_weight_main_existence_theorem
    refine mul_le_mul_of_nonneg_left ?_ g.beta_pos_x.le
    calc Real.exp (i * g.η) ≤ Real.exp (g.K * g.η) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) g.h_eta_pos_4.le)
      _ ≤ sc.T := k_eta_bound_2
      _ ≤ sc.T ^ 2 := by nlinarith
  have pow_k_eq_16 : ∀ α : κ, (16 : ℝ) ≤ prime_ideal_degree p := by
    intro α
    have h := (hyp.prime_factors_finset_eisenstein_lattice_construction p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((exponential_map_definition α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.h_eta_pos_4.le)
    linarith
  let F : (κ → extended_index_type_main_existence_theorem κ Ps sc.n) → ℝ := fun pos =>
    inner_product_form (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field))
      (w.field_map p ((U.ctx p hp).U.combine_x (fun α => extended_index_modulus (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).weak_norm_gives_coverage fun α => h_open_cover.2 (pos α)) fun α => U.lv.doubly_stoch_matrix_field (pos α)))
  have h_pos_zero_two : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => extended_index_from_prime ⟨p, hp⟩ j α) ≤
        F (fun α => extended_index_from_prime ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply encoding_injectivity_and_sequence_bounds.pointwise_update_bound
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := encoding_injectivity_and_sequence_bounds.encoding_consecutive_indices_differ (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩
      (by omega : j ≤ 2 * sc.n) α₀
    have hinj : Function.Injective (fun α => if α ∈ M then extended_index_from_prime ⟨p, hp⟩ (j + 1) α
        else (extended_index_from_prime ⟨p, hp⟩ j α : extended_index_type_main_existence_theorem κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact encoding_injectivity_and_sequence_bounds.encoding_injective_in_second_component _ h
    have hy : (extended_index_from_prime ⟨p, hp⟩ (j + 1) α₀ : extended_index_type_main_existence_theorem κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        extended_index_from_prime ⟨p, hp⟩ (j + 1) α else (extended_index_from_prime ⟨p, hp⟩ j α : extended_index_type_main_existence_theorem κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact encoding_injectivity_and_sequence_bounds.encoding_injective_in_second_component _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hpos : (fun α => if α ∈ M then extended_index_from_prime ⟨p, hp⟩ (j + 1) α
        else (extended_index_from_prime ⟨p, hp⟩ j α : extended_index_type_main_existence_theorem κ Ps sc.n)) α₀ = extended_index_from_prime ⟨p, hp⟩ j α₀ := by
      simp [hα₀]
    have h_u_pos : ∀ α, (U.ctx p hp).good_norm_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        extended_index_from_prime ⟨p, hp⟩ (j + 1) α else (extended_index_from_prime ⟨p, hp⟩ j α : extended_index_type_main_existence_theorem κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact h_domain (j + 1) (by omega) (by omega) α
      · exact h_domain j hj0 (by omega) α
    have hΓ : (extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        extended_index_modulus (Ps := Ps) g sc.T sc.n q (extended_index_from_prime ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c norm_inv_two_complex_le_one w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have h_morphism_eval_4 : ∀ m μ, (auxiliary_nonneg_function (filter_params g sc.T) ((U.ctx p hp).iA α₀) (prime_power_exponent p) m μ : ℝ) ≠ 0 →
        exponential_weight_main_existence_theorem g (iA α₀ + 1) ≤ μ ∧ μ ≤ exponential_weight_main_existence_theorem g (iA α₀) * prime_power_exponent p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (sieve_step_bound (filter_params g sc.T) ((U.ctx p hp).iA α₀) h_q_plus_one_bound).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [h_compat] at hP
      exact ⟨hP.1.le, hP.2⟩
    have h_lo_nonneg_2 : 0 ≤ exponential_weight_main_existence_theorem g (iA α₀) := le_trans g.beta_pos_x.le (encoding_injectivity_and_sequence_bounds.seq_lower_bound_beta g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (le_trans (le_max_left _ _) hc₂) cF hcF w U.sc₂ (filter_params g sc.T) sc.T σ p κ (U.ctx p hp)
        (extended_index_type_main_existence_theorem κ Ps sc.n) (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA exponential_map_definition S) _ U.lv.Λ le_rfl
        h_open_cover derivation_valuation_transfer_from_hypotheses.1 U.lv.doubly_stoch_matrix_field hunif derivation_valuation_transfer_from_hypotheses.2
        (extended_index_from_prime ⟨p, hp⟩ sc.n α₀) (extended_index_from_prime ⟨p, hp⟩ (sc.n + 1) α₀) (exponential_weight_main_existence_theorem g (iA α₀)) (exponential_weight_main_existence_theorem g (exponential_map_definition α₀))
        hxy hσ (encoding_injectivity_and_sequence_bounds.seq_lower_bound_beta g _) (encoding_injectivity_and_sequence_bounds.seq_monotone g (hyp.tiles α₀).1)
        (h_exp_weight_bound _ (hyp.tiles α₀).2)
        (h_domain _ hj0 (by omega) α₀) (h_domain _ (by omega) (by omega) α₀) hΓ
        _ hinj h_u_pos α₀ hpos hy _ _ h_morphism_eval_4 (h_identity_fixes_period α₀).2.1
        (encoding_injectivity_and_sequence_bounds.seq_monotone g (Nat.le_succ _))
        (by
          have := encoding_injectivity_and_sequence_bounds.exponential_power_inequality_encoding_injectivity_and_sequence_bounds g.β g.η (iA α₀) (exponential_map_definition α₀) (prime_ideal_degree p) (prime_ideal_conductor p) g.beta_pos_x hf hq_inv
            ((hyp.prime_factors_finset_eisenstein_lattice_construction p hp).2.2.2 α₀)
          unfold exponential_weight_main_existence_theorem prime_power_exponent
          exact this)
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (h_identity_fixes_period α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have h_fourth_chosen : 4 ≤ prime_ideal_degree p := by
        have := pow_k_eq_16 α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ prime_ideal_degree p)
      have ik_le_jk_plus_lk := scaling_bound g (iA α₀) (prime_ideal_degree p) h_fourth_chosen
      have := hB c₂ (le_trans (le_max_right _ _) hc₂) cF hcF w U.sc₂ (filter_params g sc.T) sc.T σ p κ (U.ctx p hp)
        (extended_index_type_main_existence_theorem κ Ps sc.n) (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA exponential_map_definition S) _ U.lv.Λ le_rfl
        h_open_cover derivation_valuation_transfer_from_hypotheses.1 U.lv.doubly_stoch_matrix_field hunif derivation_valuation_transfer_from_hypotheses.2
        (extended_index_from_prime ⟨p, hp⟩ (sc.n + 1 + r) α₀) (extended_index_from_prime ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (exponential_weight_main_existence_theorem g (shifted_index_lower_bound g (iA α₀) (prime_ideal_degree p))) (exponential_weight_main_existence_theorem g (iA α₀))
        hxy hσ (encoding_injectivity_and_sequence_bounds.seq_lower_bound_beta g _) (encoding_injectivity_and_sequence_bounds.seq_monotone g (Nat.sub_le _ _))
        (h_exp_weight_bound _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2))
        (h_domain _ hj0 (by omega) α₀) (h_domain _ (by omega) (by omega) α₀) hΓ
        _ hinj h_u_pos α₀ hpos hy _ _ h_morphism_eval_4 hO
        (le_of_eq (encoding_injectivity_and_sequence_bounds.seq_recurrence_exp g (iA α₀)).symm)
        (mul_le_of_le_one_right (mul_nonneg h_lo_nonneg_2 (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.h_eta_pos_4, (filter_params g sc.T).h_eta_pos_4])))
        (by
          have := encoding_injectivity_and_sequence_bounds.power_bound_from_ratio_encoding_injectivity_and_sequence_bounds (exponential_weight_main_existence_theorem g (iA α₀)) (exponential_weight_main_existence_theorem g (shifted_index_lower_bound g (iA α₀) (prime_ideal_degree p))) (prime_ideal_degree p) (prime_ideal_conductor p)
            h_lo_nonneg_2 hf hq_inv ik_le_jk_plus_lk.1
          unfold prime_power_exponent
          rw [mul_comm (exponential_weight_main_existence_theorem g (iA α₀))]
          exact this)
      rw [hε] at this
      exact this
  have hch := encoding_injectivity_and_sequence_bounds.telescoping_sequence_bound (fun j => F (fun α => extended_index_from_prime ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ h_pos_zero_two
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
