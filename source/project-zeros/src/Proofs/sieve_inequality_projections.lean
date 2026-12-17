module
public import Proofs.zmod_tuple_bijections
public import Proofs.l2_tower_comparison_bound
public import Proofs.free_lattice_independence
public import Proofs.surjection_measure_transfer
public import Proofs.independence_measure_action
public import Proofs.valuation_ordering_property
public import Proofs.equidistribution_height_bound
public import Proofs.exponential_floor_bounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter.sieve_inequality_projections

open additive_combinatorics_sieve entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds spectral_character_approximation.Filter spectral_character_approximation.Pair

theorem sieve_inequality_main_sieve_inequality_projections (hH : uniform_nonempty_property) : ∃ C c : ℕ, ∀ (w : additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve) (sc : sieve_parameter_context) (g : Parameters), filter_condition_structure c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl uniform_zero_bound : ℕ),
      lifting_structure_weighted_triple_approximation C c sc g ε Θ r κ m N ϖ i₀ kl uniform_zero_bound →
    ∀ 𝓔 : Finset (is_norm_on_R2 κ m → ℤ), Function.Injective (lifted_eval 𝓔 N) →
    ∀ pairwise_ord_bounded : ℝ, (∀ x α, |(lifted_eval 𝓔 N x α : ℝ)| ≤ pairwise_ord_bounded) → Real.log pairwise_ord_bounded ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, pairwise_ord_bounded * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : is_norm_on_R2 κ m, w.field_sieve_data sc (Q α.2) (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    (∀ (α : is_norm_on_R2 κ m) (Q₂ : ℕ) [NeZero Q₂], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.field_sieve_data sc Q₂ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α))) →
    ∀ ζ : ∀ α : is_norm_on_R2 κ m, structure_with_cell_distance_bound w sc N₁ (weighted_sum_sieve_constructions g i₀ kl uniform_zero_bound α), (∀ α, zmod_equidistribution_main.approximation_structure_zmod_equidistribution_main (ζ α)) →
      Le (fun (p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) (D : is_norm_on_R2 κ m → ZMod N₁) => (p.1, shift_modular p.2 D))
        (matrix_word_data.perturbed_element_construction 1 Prod.fst (matrix_word_data.preimage_2 (fun p : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N => shift_by_integer_modulus 1 p.1 p.2) shift_map_is_bijective
          (approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction)))
        (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) (zmod_equidistribution_main.sieve_decay_power sc 5) := by
  refine ⟨0, 4000, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl uniform_zero_bound hS 𝓔 hinj pairwise_ord_bounded h_in_field_range h_log_pow_eq Q _ hQ pair_second_component J N₁ _ hN₁ hN₁' hsup ζ hζ
  rcases 𝓔.eq_empty_or_nonempty with h_empty | h_empty
  · have h_e_eq_zero : IsEmpty (lifted_state 𝓔 N) := ⟨fun x => by have h := x.1.2; simp [h_empty] at h⟩
    refine ⟨fun D => ⟨fun a => isEmptyElim a, fun a => isEmptyElim a⟩, fun A X _ => ?_⟩
    exact isEmptyElim (A (Classical.arbitrary _))
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith [sc.sc_T_lower_bound]
  have hΘ : (100 : ℝ) ≤ Θ := hS.hundred_le_Theta
  have theta_pow_four_pos : Θ ^ 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hS.theta_power_le_threshold (show (0 : ℝ) ≤ 1 / 1000 by norm_num)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
    have bounded_rational_projection_from_linear_map : ((4000 : ℕ) : ℝ) * (1 / 1000) = ((4 : ℕ) : ℝ) := by norm_num
    rw [bounded_rational_projection_from_linear_map, Real.rpow_natCast] at h
    exact h
  have hcard : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ Θ ^ 4 := by
    have hc : Fintype.card (is_norm_on_R2 κ m) = κ * (m + 1) := by simp [is_norm_on_R2, Fintype.card_prod, Fintype.card_fin]
    rw [hc]; push_cast
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.m_le_r) hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.kappa_le_theta_3
    have transition_matrix_existence : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    have h1 := mul_le_mul hk (show (m : ℝ) + 1 ≤ Θ + 1 by linarith) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 4 := by
      have : Θ + 1 ≤ Θ ^ 3 := by nlinarith [sq_nonneg Θ]
      calc Θ * (Θ + 1) ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 4 := by ring
    linarith
  have h_t_upper_bound : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
  have n1_times_t10_le_q : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    obtain ⟨e, he⟩ := h_empty
    have h_kappa_ge_one : 0 < κ := by rw [hS.kappa_threshold]; exact Nat.ceil_pos.mpr (by have := hS.ε_pos; positivity)
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
    have poly_f := h_in_field_range (⟨e, he⟩, fun _ => 0) (⟨0, h_kappa_ge_one⟩, 0)
    have r1 := h_in_field_range (⟨e, he⟩, fun _ => ((N - 1 : ℕ) : ZMod N)) (⟨0, h_kappa_ge_one⟩, 0)
    simp only [lifted_eval, ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.sub_lt hN1 one_pos)] at poly_f r1
    push_cast [Nat.cast_sub hN1] at poly_f r1
    have hR : (N : ℝ) - 1 ≤ 2 * pairwise_ord_bounded := by
      rw [abs_le] at poly_f r1; linarith [poly_f.1, poly_f.2, r1.1, r1.2]
    have pairwise_ord_bounded_nonneg : 0 ≤ pairwise_ord_bounded := le_trans (abs_nonneg _) poly_f
    have h_one_le_n_3 : (1 : ℝ) ≤ N₁ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
    have t_plus_s1_ne : sc.T ≤ sc.T ^ 10 := le_self_pow₀ analytic_approx (by norm_num)
    have cumulative_implication : sc.T ≤ sc.T ^ 4000 := le_self_pow₀ analytic_approx (by norm_num)
    have h_meet_step : sc.T ^ 10 ≤ N₁ * sc.T ^ 10 := le_mul_of_one_le_left (by positivity) h_one_le_n_3
    have r_ge_four : pairwise_ord_bounded * 4 ≤ pairwise_ord_bounded * sc.T ^ 4000 := mul_le_mul_of_nonneg_left (by linarith [sc.sc_T_lower_bound]) pairwise_ord_bounded_nonneg
    linarith [hQ i, sc.sc_T_lower_bound]
  have log_q_bound_6 : ∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) := fun i =>
    (pair_second_component i).trans (by have := Real.rpow_nonneg (show (0 : ℝ) ≤ sc.T by linarith [sc.sc_T_lower_bound]) (1 / 1000 : ℝ); linarith)
  have log_lower_bound : (0 : ℝ) < sc.T := by linarith
  have h_succ_bound : (10 : ℝ) ^ 8 ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 4]) theta_pow_four_pos
  have t_plus_s1_ne : sc.T ^ 10 = (sc.T ^ (1 / 1000 : ℝ)) ^ 10000 := by
    rw [← Real.rpow_natCast (sc.T ^ (1 / 1000 : ℝ)), ← Real.rpow_mul log_lower_bound.le, ← Real.rpow_natCast]
    norm_num
  have iterated_tower_bounds_2 : sc.T ^ (1 / 2000 : ℝ) = √(sc.T ^ (1 / 1000 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul log_lower_bound.le]; norm_num
  have h1 : ∀ α : is_norm_on_R2 κ m, Le (zmod_equidistribution_main.zmod_add_from_other_mod (Q α.2) N₁) (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction (ζ α).toapproximation_data_field_sieve_construction (zmod_equidistribution_main.sieve_decay_power sc 1) := by
    intro α
    have hq : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    obtain ⟨hA, hB, hC, hD⟩ := exp_floor_log_bounds h_succ_bound hq (pair_second_component α.2)
    have : NeZero ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ := ⟨by omega⟩
    obtain ⟨J₂⟩ := hsup α ⌊Real.exp (sc.T ^ (1 / 1000 : ℝ))⌋₊ (by rw [iterated_tower_bounds_2]; exact hC) hB
    exact spectral_character_approximation.zmod_equidistribution_main.l2_comparison_with_zeta (fun _ _ => le_rfl) (J α) (J α) (by rw [t_plus_s1_ne]; exact hA) hB J₂ (hζ α)
      (n1_times_t10_le_q α.2) (log_q_bound_6 α.2) hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle
  have h2 := spectral_character_approximation.matrix_word_data.le_pi_root_sum_square h1
  have h_u_exists_4 := shift_map_is_bijective (κ := κ) (m := m) (N := N) (𝓔 := 𝓔) (Q := Q)
  set F : approximation_data_field_sieve_construction w (ultrametric_germ_davenport (κ := κ) Q) := approximation_data_field_sieve_construction.iInf_mem_x fun α => (J α).toapproximation_structure_field_sieve_construction.toapproximation_data_field_sieve_construction with hF
  set f : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N → ultrametric_germ_davenport (κ := κ) Q := fun p => shift_by_integer_modulus 1 p.1 p.2 with hf
  let wrap : lifted_state 𝓔 N → (is_norm_on_R2 κ m → ZMod N₁) → is_norm_on_R2 κ m → ℕ := fun x D α =>
    if N ≤ (x.2 α).val + (D α).val then N else 0
  let ultrametric_germ_map : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N → (is_norm_on_R2 κ m → ZMod N₁) → ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N := fun p D =>
    (fun α => p.1 α + ((wrap p.2 D α : ℕ) : ZMod (Q α.2)), shift_modular p.2 D)
  have h_divides : N₁ ≤ N := by
    have h_one_in_sup : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ analytic_approx
    have : (N₁ : ℝ) ≤ N := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) h_one_in_sup) hN₁
    exact_mod_cast this
  have h_bijective_2 : ∀ D, Function.Bijective fun p => ultrametric_germ_map p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e2 : shift_modular p.2 D = shift_modular q.2 D := congrArg Prod.snd h
      have e1 := congrArg Prod.fst h
      have hx : p.2 = q.2 := by
        simp only [shift_modular, Prod.mk.injEq] at e2
        refine Prod.ext e2.1 (funext fun α => ?_)
        have := congrFun e2.2 α
        simp only [zmod_shift_add] at this
        exact add_right_cancel this
      refine Prod.ext (funext fun α => ?_) hx
      have := congrFun e1 α
      simp only [ultrametric_germ_map, hx] at this
      exact add_right_cancel this
    · set x : lifted_state 𝓔 N := (q.2.1, fun α => q.2.2 α - ((D α).val : ZMod N)) with h_x_def
      have hsx : shift_modular x D = q.2 := by
        refine Prod.ext rfl (funext fun α => ?_)
        simp [x, shift_modular, zmod_shift_add]
      refine ⟨(fun α => q.1 α - ((wrap x D α : ℕ) : ZMod (Q α.2)), x), ?_⟩
      refine Prod.ext (funext fun α => ?_) hsx
      simp [ultrametric_germ_map]
  have v_le_bound_expr : ∀ (ξ : ZMod N) (d : ZMod N₁),
      (ξ + ((d.val : ℕ) : ZMod N)).val + (if N ≤ ξ.val + d.val then N else 0) = ξ.val + d.val := by
    intro ξ d
    have hξ : ξ.val < N := ZMod.val_lt ξ
    have hd : d.val < N := lt_of_lt_of_le (ZMod.val_lt d) h_divides
    rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    split_ifs with h
    · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      simp
  have hcomm : ∀ p D, f (ultrametric_germ_map p D) = (fun α => zmod_equidistribution_main.zmod_add_from_other_mod (Q α.2) N₁ (f p α) (D α)) := by
    intro p D
    funext α
    have hk := congrArg (fun n : ℕ => (n : ZMod (Q α.2))) (v_le_bound_expr (p.2.2 α) (D α))
    push_cast at hk
    simp only [f, ultrametric_germ_map, wrap, shift_by_integer_modulus, shift_modular, zmod_shift_add, lifted_eval, zmod_equidistribution_main.zmod_add_from_other_mod, one_mul]
    push_cast
    linear_combination hk
  have h3 := spectral_character_approximation.matrix_word_data.surjection_transfer.le_transfer_along_surjection h2 h_u_exists_4 h_bijective_2 hcomm
  let equivariance_special_eigenspace_transform : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N → (is_norm_on_R2 κ m → ZMod N₁) → ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N := fun p D =>
    (p.1, shift_modular p.2 D)
  have hshift : ∀ D : is_norm_on_R2 κ m → ZMod N₁, Function.Bijective fun x : lifted_state 𝓔 N => shift_modular x D := by
    intro D
    refine ⟨fun x y h => ?_, fun y => ⟨(y.1, fun α => y.2 α - ((D α).val : ZMod N)), ?_⟩⟩
    · simp only [shift_modular, Prod.mk.injEq] at h
      refine Prod.ext h.1 (funext fun α => ?_)
      have := congrFun h.2 α
      simp only [zmod_shift_add] at this
      exact add_right_cancel this
    · refine Prod.ext rfl (funext fun α => ?_)
      simp [shift_modular, zmod_shift_add]
  have h_eigenspace_bijective : ∀ D, Function.Bijective fun p => equivariance_special_eigenspace_transform p D := by
    intro D
    refine ⟨fun p q h => ?_, fun q => ?_⟩
    · have e1 := congrArg Prod.fst h
      have e2 := congrArg Prod.snd h
      exact Prod.ext e1 ((hshift D).1 e2)
    obtain ⟨x, hx⟩ := (hshift D).2 q.2
    exact ⟨(q.1, x), Prod.ext rfl hx⟩
  set τ : ℝ := (Fintype.card (is_norm_on_R2 κ m) : ℝ) * N₁ / N with tau_def_proof
  have g_nonzero_tau : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := by
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [tau_def_proof, div_le_one valuation_bound_submodule_2]
    calc (Fintype.card (is_norm_on_R2 κ m) : ℝ) * N₁ ≤ sc.T ^ 10 * N₁ :=
          mul_le_mul_of_nonneg_right (hcard.trans (theta_pow_four_pos.trans h_t_upper_bound)) (Nat.cast_nonneg _)
      _ ≤ N := by linarith [hN₁]
  have hτ : (((Finset.univ.filter fun p : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) =>
      equivariance_special_eigenspace_transform p.1 p.2 ≠ ultrametric_germ_map p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) * Fintype.card (is_norm_on_R2 κ m → ZMod N₁))) := by
    classical
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hα : ∀ α : is_norm_on_R2 κ m, ((Finset.univ.filter fun q : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) =>
        N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) ≤
        N₁ * (Fintype.card (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) * Fintype.card (is_norm_on_R2 κ m → ZMod N₁)) / N := by
      intro α
      have h := zmod_shift_counting_bound N N₁ (fun q : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) => q.1.2.2 α)
        (fun q => (q.2 α).val) (fun q => (ZMod.val_lt _).le)
        (fun t q => ((q.1.1, (q.1.2.1, q.1.2.2 + Pi.single α t)), q.2)) ?_ ?_ (fun _ _ => rfl)
      · rw [Fintype.card_prod] at h
        rw [le_div_iff₀ valuation_bound_submodule_2]
        have h' := (Nat.cast_le (α := ℝ)).mpr h
        push_cast at h'
        linarith
      · intro t
        refine ⟨fun a b h => ?_, fun b => ⟨((b.1.1, (b.1.2.1, b.1.2.2 - Pi.single α t)), b.2), ?_⟩⟩
        · simp only [Prod.mk.injEq, add_left_inj] at h
          exact Prod.ext (Prod.ext h.1.1 (Prod.ext h.1.2.1 h.1.2.2)) h.2
        · simp
      · intro t q; simp
    have hsub : (Finset.univ.filter fun p : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) =>
        equivariance_special_eigenspace_transform p.1 p.2 ≠ ultrametric_germ_map p.1 p.2) ⊆ Finset.univ.biUnion fun α : is_norm_on_R2 κ m =>
        Finset.univ.filter fun q : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
      refine Classical.byContradiction fun hc => hq (Prod.ext (funext fun α => ?_) rfl)
      simp [equivariance_special_eigenspace_transform, ultrametric_germ_map, wrap, show ¬ N ≤ (q.1.2.2 α).val + (q.2 α).val from fun h => hc ⟨α, h⟩]
    have h1 : ((Finset.univ.filter fun p : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) =>
        equivariance_special_eigenspace_transform p.1 p.2 ≠ ultrametric_germ_map p.1 p.2).card : ℝ) ≤ ∑ α : is_norm_on_R2 κ m,
        ((Finset.univ.filter fun q : (ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N) × (is_norm_on_R2 κ m → ZMod N₁) =>
          N ≤ (q.1.2.2 α).val + (q.2 α).val).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine (h1.trans (Finset.sum_le_sum fun α _ => hα α)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, tau_def_proof]
    ring
  have h_card_le_injective : (Fintype.card (is_norm_on_R2 κ m) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := hcard.trans theta_pow_four_pos
  have approx_eigen_valuation := spectral_character_approximation.zmod_equidistribution_main.product_equidistribution_bound hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_card_le_injective (fun α => log_q_bound_6 α.2) J le_rfl
  have hM := spectral_character_approximation.matrix_word_data.pullback_predicate_height_bounds h_u_exists_4 approx_eigen_valuation
  have h4 := spectral_character_approximation.matrix_word_data.le_approximate_action h3 h_eigenspace_bijective g_nonzero_tau hτ1 (by convert hτ) hM
  have h5 := spectral_character_approximation.matrix_word_data.surjection_transfer.le_invariant_measure_zero_error (w := w) (Δ := is_norm_on_R2 κ m → ZMod N₁) h_eigenspace_bijective 1
    (Prod.fst : ultrametric_germ_davenport (κ := κ) Q × lifted_state 𝓔 N → ultrametric_germ_davenport (κ := κ) Q) (fun _ _ => rfl)
  have reduction_coordinate_height_dichotomy := spectral_character_approximation.matrix_word_data.le_additivity h4 h5
  have hn1 : matrix_word_data.corner_distance_structure (matrix_word_data.add (matrix_word_data.preimage_2 f h_u_exists_4 F) (matrix_word_data.perturbed_element_construction 1 Prod.fst matrix_word_data.zero_2))
      (matrix_word_data.perturbed_element_construction 1 Prod.fst (matrix_word_data.preimage_2 f h_u_exists_4 F)) 0 := by
    intro X _
    simp [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, matrix_word_data.perturbed_element_construction, matrix_word_data.zero_2, midpoint_zero_left]
  have hn2 : matrix_word_data.corner_distance_structure (matrix_word_data.add (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) matrix_word_data.zero_2) (approximation_data_field_sieve_construction.iInf_mem_x fun α => (ζ α).toapproximation_data_field_sieve_construction) 0 := by
    intro X _
    simp [matrix_word_data.add, approximation_data_field_sieve_construction.cycle_add, matrix_word_data.zero_2, op_zero_right]
  have h7 := spectral_character_approximation.matrix_word_data.le_approximate_triangle_y (spectral_character_approximation.matrix_word_data.le_approximate_triangle reduction_coordinate_height_dichotomy hn1) hn2
  refine ⟨h7.1, fun A X h_mul_le_16 => (h7.2 A X h_mul_le_16).trans ?_⟩
  have he1 : 0 ≤ zmod_equidistribution_main.sieve_decay_power sc 1 := by unfold zmod_equidistribution_main.sieve_decay_power; positivity
  have hsum : √(∑ _α : is_norm_on_R2 κ m, zmod_equidistribution_main.sieve_decay_power sc 1 ^ 2) = zmod_equidistribution_main.sieve_decay_power sc 1 * √(Fintype.card (is_norm_on_R2 κ m) : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq he1, mul_comm]
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have hu : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have tau_upper_bound_2 : τ ≤ sc.T ^ (-9 : ℝ) := by
    have valuation_bound_submodule_2 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have h_cost_tower_bound : sc.T ^ (-9 : ℝ) * sc.T ^ 10 = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_add valuation_subring_integral]; norm_num
    rw [tau_def_proof, div_le_iff₀ valuation_bound_submodule_2]
    have h_n1_nonneg_2 : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    have hp : 0 ≤ sc.T ^ (-9 : ℝ) := Real.rpow_nonneg valuation_subring_integral.le _
    calc (Fintype.card (is_norm_on_R2 κ m) : ℝ) * N₁ ≤ sc.T * N₁ :=
          mul_le_mul_of_nonneg_right (h_card_le_injective.trans hu) h_n1_nonneg_2
      _ = sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) := by
          rw [show sc.T ^ (-9 : ℝ) * (N₁ * sc.T ^ 10) = (sc.T ^ (-9 : ℝ) * sc.T ^ 10) * N₁ by ring, h_cost_tower_bound]
      _ ≤ sc.T ^ (-9 : ℝ) * N := mul_le_mul_of_nonneg_left hN₁ hp
  have hS : ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ sc.T := by
    calc ∑ α : is_norm_on_R2 κ m, Real.log (Q α.2) ≤ ∑ _α : is_norm_on_R2 κ m, sc.T ^ (1 / 1000 : ℝ) :=
          Finset.sum_le_sum fun α _ => log_q_bound_6 α.2
      _ = (Fintype.card (is_norm_on_R2 κ m) : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_card_le_injective (Real.rpow_nonneg valuation_subring_integral.le _)
      _ = sc.T ^ (2 / 1000 : ℝ) := by rw [← Real.rpow_add valuation_subring_integral]; norm_num
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le analytic_approx (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hfin := complex_inequality_bound_additive_combinatorics_sieve_3 hE.main_hypothesis_implies_conclusion_main_hypothesis_bundle h_card_le_injective g_nonzero_tau tau_upper_bound_2 hS
  rw [hsum]
  linarith

end spectral_character_approximation.Filter.sieve_inequality_projections
