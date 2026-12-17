module
public import Proofs.encoding_sequence_bounds
public import Proofs.main_existence_theorem
public import Proofs.asymptotic_bound_main
public import Proofs.field_sum_inequality
public import Proofs.exp_weighted_pair_construction
public import Proofs.galois_decomposition_bounds
public import Proofs.tiling_cardinality_bounds
public import Proofs.localization_bilinear_bound
public import Proofs.setup_instance_bindings
public import Proofs.field_norm_log_identity
public import Proofs.field_inequality_existence
public import Proofs.existence_bound_threshold

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.prime_index_embedding
open entropy_decomposition_determinant additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem embedding_injective_prime_index_embedding {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (p : Ps) (j : ℕ) :
    Function.Injective fun α : κ => (extended_index_from_prime p j α : extended_index_type_main_existence_theorem κ Ps n) := by
  intro a b h
  simp only [extended_index_from_prime] at h
  split_ifs at h with hj
  · exact Sum.inl_injective h
  · simpa using h

theorem embedding_degree_separation {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a b : κ) :
    (extended_index_from_prime p n a : extended_index_type_main_existence_theorem κ Ps n) ≠ extended_index_from_prime p (2 * n + 1) b := by
  simp only [extended_index_from_prime, if_neg (show n ≠ 0 by omega), if_neg (show 2 * n + 1 ≠ 0 by omega)]
  intro h
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at h
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

theorem embedding_odd_degree_repr {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (p : Ps) (a : κ) :
    (extended_index_from_prime p (2 * n + 1) a : extended_index_type_main_existence_theorem κ Ps n) = Sum.inr (p, a, Fin.last (2 * n)) := by
  simp only [extended_index_from_prime, if_neg (show 2 * n + 1 ≠ 0 by omega)]
  congr
  simp [Nat.mod_eq_of_lt (show 2 * n < 2 * n + 1 by omega)]

theorem embedding_even_degree_repr {κ : Type} {Ps : Finset (place_type_measure_minkowski_constructions L)} {n : ℕ} (hn : 1 ≤ n) (p : Ps) (a : κ) :
    (extended_index_from_prime p n a : extended_index_type_main_existence_theorem κ Ps n) = Sum.inr (p, a, ⟨(n - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := by
  simp only [extended_index_from_prime, if_neg (show n ≠ 0 by omega)]

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem.prime_index_embedding

namespace additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_theorem_existence (hH : uniform_nonempty_property L) : ∃ threshold_nat_2 : ℕ, 10 ≤ threshold_nat_2 ∧ ∀ c₂ : ℕ, threshold_nat_2 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : main_construction_data_additive_combinatorics_sieve L) (sc : sieve_parameter_context) (g : Parameters) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA exponential_map_definition : κ → ℕ) (S : κ → CoefficientData g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.valuation_lifting sc (q α) (fun τ' => (combine_valuations σ (g.interval_indicator_function (iA α) (exponential_map_definition α)) (S α) τ').iterative_join))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, product_finite_type → vec_mod_q w.D (q α)) (V : ∀ α, product_finite_type → Θ α) (Ps : Finset (place_type_measure_minkowski_constructions L)) (s : κ → place_type_measure_minkowski_constructions L → ℝ),
      tiling_data_structure w c sc g σ iA exponential_map_definition S q X V Ps s →
      σ ≠ 1 →
    ∀ U : field_construction_data_main_existence_theorem_2 w c c₂ cF sc g σ iA exponential_map_definition S q J X V Ps, letI := U.lv.h_lv_instance; ∀ p (hp : p ∈ Ps),
      (w.pair_equiv_fin_mul p).b (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)
          ((w.pair_equiv_fin_mul p).base_point (weighted_morphism_construction w p (fun α => U.lv.doubly_stoch_matrix_field (extended_index_from_prime ⟨p, hp⟩ sc.n α)) fun α => (s α p).toNNReal)) ≤
        ∑ α, s α p * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) + g.β / (4 * sc.T) := by
  classical
  obtain ⟨a₁, ha₁, h₁⟩ := main_existence_large_threshold hH
  obtain ⟨a₂, ha₂, h₂⟩ := main_inequality_estimate_main_existence_theorem hH
  obtain ⟨a₃, ha₃, h₃⟩ := fin_sum_concat hH
  obtain ⟨a₄, h₄⟩ := field_sum_inequality_bound hH
  refine ⟨a₁ + a₂ + a₃ + a₄, by omega, fun c₂ hc₂ cF hcF => ?_⟩
  have eval_sum_result : 10 ≤ c₂ := by omega
  obtain ⟨b₁, hb₁⟩ := h₁ c₂ (by omega) cF hcF
  obtain ⟨b₂, hb₂⟩ := existence_of_threshold_constant_for_approximation_bound (L := L) c₂ cF
  obtain ⟨b₃, hd3⟩ := main_inequality_from_hypothesis (L := L) c₂ cF eval_sum_result
  obtain ⟨b₄, h_5⟩ := card_bound_by_t_pow_four (L := L) c₂ cF eval_sum_result
  obtain ⟨h_b3_prop, tuple_elem⟩ := instance_construction_for_bound (L := L) c₂ cF eval_sum_result
  obtain ⟨b₆, coefficients_integral⟩ := main_existence_for_large_c (L := L) c₂ cF
  obtain ⟨h_b6, h_tuple_elem⟩ := field_inequality_existence.bound_N_times_T_inv (L := L) c₂ cF eval_sum_result
  obtain ⟨b₈, coeff_integrality⟩ := main_existence_threshold.cost_function_difference_bound (L := L) c₂ cF eval_sum_result
  refine ⟨b₁ + b₂ + b₃ + b₄ + h_b3_prop + b₆ + h_b6 + b₈ + 1, ?_⟩
  intro c hc w sc g σ κ _ _ iA exponential_map_definition S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.h_lv_instance
  have hn : 1 ≤ sc.n := sc.n_at_least_one
  set P : Ps := ⟨p, hp⟩ with hP
  set K := U.ctx p hp with hK
  set pos : κ → extended_index_type_main_existence_theorem κ Ps sc.n := fun α => extended_index_from_prime P sc.n α with hpos
  set amf_construction : κ → extended_index_type_main_existence_theorem κ Ps sc.n := fun α => extended_index_from_prime P (2 * sc.n + 1) α with hft
  have sup_norm_height_pos : Function.Injective pos := prime_index_embedding.embedding_injective_prime_index_embedding P sc.n
  have h_locally_finite_type : Function.Injective amf_construction := prime_index_embedding.embedding_injective_prime_index_embedding P (2 * sc.n + 1)
  have hdisj : ∀ a b, pos a ≠ amf_construction b := fun a b => prime_index_embedding.embedding_degree_separation hn P a b
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ a, U.lv.Λ.part (amf_construction a) = 0 := fun a => by
    rw [show amf_construction a = _ from prime_index_embedding.embedding_odd_degree_repr P a]
    exact U.lv.main_inequality_estimate_main_existence_theorem P a
  have hF := fun a => hb₂ c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U p hp a
  have hc1 : 1 ≤ c := by omega
  have h_sc_lower_bound : (100 : ℝ) ≤ sc.T := K.h_lower_bound_25
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have h_bound_122 : sc.T ≤ g.β := (le_self_pow₀ (by linarith) (by omega)).trans hyp.beta_T_bounds.1.2.2.2.1
  have beta_ne_zero : (0 : ℝ) ≤ g.β := by linarith
  have hx : 1 < cubic_parameter g sc.T := by
    unfold cubic_parameter
    have h1 : (1 : ℝ) < g.β * sc.T := by nlinarith
    calc (1 : ℝ) < g.β * sc.T := h1
      _ ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ h1.le (by norm_num)
  have hP2 : 2 ≤ prime_ideal_degree p := (p.1.P).2.two_le
  have h_power_bound_33 := power_bound_properties hP2 hx
  have h_conj_product : 0 < power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) := by
    have : (0 : ℝ) < power_bound_main_existence_theorem (prime_ideal_degree p) (cubic_parameter g sc.T) := by linarith [h_power_bound_33.1]
    exact_mod_cast this
  set s₀ := scaled_power_cubed (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n with hs₀
  set ω := scaled_power_times_base (prime_ideal_degree p) (cubic_parameter g sc.T) sc.n with hω
  have hPs : prime_ideal_degree p ∣ s₀ := by
    simp only [hs₀, scaled_power_cubed]
    exact dvd_pow h_power_bound_33.2.2 (by omega)
  have h_minor_smul : s₀ ∣ ω := by
    simp only [hs₀, hω, scaled_power_times_base]
    exact dvd_mul_right _ _
  have h_orthogonal_nilpotent : ω ≠ 0 := by
    simp only [hω, scaled_power_times_base, scaled_power_cubed]
    positivity
  haveI : NeZero ω := ⟨h_orthogonal_nilpotent⟩
  obtain ⟨W, hW⟩ := setup_instances_reindexing.exists_power_r_divisors U ω
  have h_x_le_u : uniform_random_variable (fun o γ => U.lv.doubly_stoch_matrix_field γ o) := setup_instances_reindexing.setup_instance_from_universe U
  have derivation_valuation_transfer_from_hypotheses := h_5 c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U
  have hnr := tuple_elem c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U
  have h_weak_norm_2 : ∀ α, K.weak_norm_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => (hF α).2.2.2.2.1
  have h_weak_norm : ∀ α, K.weak_norm_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q (amf_construction α)) := fun α => (hF α).2.2.2.2.2.1
  have h_domain : ∀ α, K.good_norm_condition (extended_index_modulus (Ps := Ps) g sc.T sc.n q (pos α)) := fun α => by
    have e : pos α = Sum.inr (P, α, ⟨(sc.n - 1) % (2 * sc.n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) :=
      prime_index_embedding.embedding_even_degree_repr hn P α
    rw [e]
    exact coefficients_integral c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U p hp α _
  have hom := fun α => (hd3 c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U p hp α).1
  have e1 := hb₁ c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp hσ U p hp
  have e2 := h₂ c₂ (by omega) cF hcF w U.sc₂ (filter_params g sc.T) sc.T σ p κ K (extended_index_type_main_existence_theorem κ Ps sc.n)
    (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA exponential_map_definition S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.bounded_family_cond p hp)
    derivation_valuation_transfer_from_hypotheses U.lv.doubly_stoch_matrix_field h_x_le_u hnr pos amf_construction sup_norm_height_pos h_locally_finite_type hdisj valuation_bound_estimate_discriminant_solution_decomposition s₀ hPs (fun α => ⟨(hF α).2.2.1, (hF α).2.2.2.1⟩)
    h_weak_norm_2 h_weak_norm (fun α => (hF α).2.2.2.2.2.2.1) (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.1)
    (fun α => by exact_mod_cast (hF α).2.2.2.2.2.2.2.2) ω W hW h_minor_smul hom
  set s' : κ → ℝ≥0 := fun α => (s α p).toNNReal with hs'
  set minkowski_construction : ℝ≥0 := Finset.univ.sup s' with infl_s_le_iterate_2
  set t : κ → ℝ≥0 := fun α => s' α / minkowski_construction with ht'
  have hle : ∀ α, s' α ≤ minkowski_construction := fun α => Finset.le_sup (f := s') (Finset.mem_univ α)
  have ht : ∀ α, t α ≤ 1 := fun α => div_le_one_of_le₀ (hle α) (by positivity)
  have hst : s' = minkowski_construction • t := by
    funext α
    simp only [Pi.smul_apply, smul_eq_mul, ht']
    by_cases h0 : minkowski_construction = 0
    · have h := hle α
      rw [h0] at h ⊢
      simpa using le_antisymm h (zero_le)
    · rw [mul_div_cancel₀ _ h0]
  have h_le_gt : (minkowski_construction : ℝ) ≤ g.β * sc.T := by
    have h : minkowski_construction ≤ (g.β * sc.T).toNNReal :=
      Finset.sup_le fun α _ => Real.toNNReal_le_toNNReal (hyp.weights α p).2
    have h' := NNReal.coe_le_coe.mpr h
    rwa [Real.coe_toNNReal _ (by positivity)] at h'
  set u := w.field_map p (K.U.combine_x (fun α => extended_index_modulus (Ps := Ps) g sc.T sc.n q (pos α)) (K.weak_norm_gives_coverage h_weak_norm_2)
    fun α => U.lv.doubly_stoch_matrix_field (pos α)) with hu
  set orthogonal_pair_l : ℝ := (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ +
    2 * Fintype.card κ * (4 * U.sc₂.T ^ (-9 : ℤ)) * norm_from_origin (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)) with h_basic_proj
  have h_nonneg_50 : 0 ≤ orthogonal_pair_l := by
    have : (0 : ℝ) ≤ U.sc₂.T := by rw [U.inner.1.2.2.2.2]; positivity
    have h_sub_ne_zero : (0 : ℝ) ≤ U.sc₂.T ^ (-9 : ℤ) := zpow_nonneg this _
    have : (0 : ℝ) ≤ norm_from_origin (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)) := dist_nonneg
    positivity
  have hchain : inner_product_form (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)) u ≤
      inner_product_form u (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 (extend_family_by_positions w U.lv.doubly_stoch_matrix_field pos W))) + orthogonal_pair_l := by
    have := e1; have := e2; simp only [h_basic_proj]; linarith
  set υ : ℝ := ∑ α, (t α : ℝ) * (single_weight_integral_sum 1 (auxiliary_nonneg_function (filter_params g sc.T) (K.iA α) (prime_power_exponent p)) -
    U.sc₂.T ^ (-4 : ℤ)) with ratio_eq_first_third
  have hermitian_diag_result : uniform_random_variable (fun o α => U.lv.doubly_stoch_matrix_field (pos α) o) := setup_instances_reindexing.setup_instance_with_injective_map U sup_norm_height_pos
  have hM := h₄ c₂ (by omega) cF w U.sc₂ (filter_params g sc.T) sc.T σ p κ K
    (fun α => extended_index_modulus (Ps := Ps) g sc.T sc.n q (pos α)) (K.weak_norm_gives_coverage h_weak_norm_2) h_domain
    (fun α => U.lv.doubly_stoch_matrix_field (pos α)) hermitian_diag_result t ht
  have eval_rename_sum_inr_eq_aeval_map := h₃ c₂ (by omega) cF hcF w U.sc₂ (filter_params g sc.T) sc.T σ p κ K (extended_index_type_main_existence_theorem κ Ps sc.n)
    (extended_index_modulus (Ps := Ps) g sc.T sc.n q) (valuation_weight_function g σ sc.n iA exponential_map_definition S) ((U.sc₂.T ^ 5)⁻¹) U.lv.Λ le_rfl (U.bounded_family_cond p hp)
    derivation_valuation_transfer_from_hypotheses U.lv.doubly_stoch_matrix_field h_x_le_u hnr pos sup_norm_height_pos (K.weak_norm_gives_coverage h_weak_norm_2) ω W hW (hPs.trans h_minor_smul) hom u (Or.inr rfl) t ht orthogonal_pair_l υ
    h_nonneg_50 hchain hM
  have hR := field_norm_log_identity.field_norm_log_identity_2 p
  have h_sum_bound_3 := h_tuple_elem c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U p hp
  rw [← h_basic_proj] at h_sum_bound_3
  have group_action_jet_smoothness := coeff_integrality c (by omega) w sc g σ κ iA exponential_map_definition S q J Θ X V Ps s hyp U (minkowski_construction : ℝ) (NNReal.coe_nonneg minkowski_construction) h_le_gt
  have top_val_eq : ∀ α, Real.log (prime_power_exponent p) - 3 * g.η ≤
      single_weight_integral_sum 1 (auxiliary_nonneg_function (filter_params g sc.T) (K.iA α) (prime_power_exponent p)) := fun α =>
    (sieve_step_bound (filter_params g sc.T) (K.iA α) hR.1).1
  have he0 : (0 : ℝ) ≤ U.sc₂.T ^ (-4 : ℤ) := zpow_nonneg (by rw [U.inner.1.2.2.2.2]; positivity) _
  have hIp : inner_product_form (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)) (res_weighted_sum w p U.lv.doubly_stoch_matrix_field pos t) ≤
      ∑ α, (t α : ℝ) * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ) := by
    have hsum : ∑ α, (t α : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) - υ ≤
        ∑ α, (t α : ℝ) * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) + Fintype.card κ * U.sc₂.T ^ (-4 : ℤ) := by
      rw [ratio_eq_first_third, ← Finset.sum_sub_distrib]
      calc _ ≤ ∑ α : κ, ((t α : ℝ) * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) + U.sc₂.T ^ (-4 : ℤ)) :=
            Finset.sum_le_sum fun α _ => by
              have h1 := mul_le_mul_of_nonneg_left (top_val_eq α) (NNReal.coe_nonneg (t α))
              have h2 : (t α : ℝ) * U.sc₂.T ^ (-4 : ℤ) ≤ U.sc₂.T ^ (-4 : ℤ) :=
                mul_le_of_le_one_left he0 (by exact_mod_cast ht α)
              rw [hR.2]
              nlinarith
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith
  have hB := main_construction_bounds.scaled_bilinear_bound_main_construction_bounds w p (fun α => U.lv.doubly_stoch_matrix_field (pos α)) hermitian_diag_result (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field) s' t minkowski_construction hst
  have h_sum_eq_3 : (minkowski_construction : ℝ) * ∑ α, (t α : ℝ) * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) =
      ∑ α, s α p * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have h := congrArg (fun f => ((f α : ℝ≥0) : ℝ)) hst
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hs', Real.coe_toNNReal _ (hyp.weights α p).1] at h
    rw [← mul_assoc, ← h]
  have hs0 : (0 : ℝ) ≤ minkowski_construction := NNReal.coe_nonneg minkowski_construction
  calc _ ≤ (minkowski_construction : ℝ) * inner_product_form (w.field_map p (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field)) (res_weighted_sum w p U.lv.doubly_stoch_matrix_field pos t) +
          2 * norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field).is_rat_of := hB
    _ ≤ (minkowski_construction : ℝ) * (∑ α, (t α : ℝ) * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) + sc.T ^ (-10 : ℤ)) +
          2 * norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field).is_rat_of := by gcongr
    _ = ∑ α, s α p * (Real.log (prime_ideal_degree p : ℝ) + 3 * g.η) +
          ((minkowski_construction : ℝ) * sc.T ^ (-10 : ℤ) + 2 * norm_from_origin (U.lv.Λ.def_height_bounds_and_constructions_3 U.lv.doubly_stoch_matrix_field).is_rat_of) := by
      rw [mul_add, h_sum_eq_3]; ring
    _ ≤ _ := by linarith

end additive_combinatorics_sieve.Field.field_galois_approximation.main_existence_theorem
