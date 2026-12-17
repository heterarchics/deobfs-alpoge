module

public import Proofs.exponential_weight_sum
public import Proofs.slice_function_measurable_bounds
public import Proofs.lattice_error_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve.orthogonal_idempotent_decomposition_submodule_filtration_floor_decomposition spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve.slice_function_measurable_bounds

theorem weight_nonneg_counting_estimate_sieve (P : grid_function_type) {η : ℝ} (hη : 0 ≤ η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ grid_function_type.wt P η m k₀ k₁ := by
  unfold grid_function_type.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))

theorem weight_bounded_by_m (g : ℤ → ℕ) {β₀ η : ℝ} (hβ₀ : 0 < β₀) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (hη : 0 < η)
    (eta_bound : η ≤ 1 / 100) (m : ℕ) : grid_function_type.wt (grid_function_type.exists_J_prime_halved g) η m 0 (ceil_beta_over_eta β₀ η) ≤ m := by
  set T := ceil_beta_over_eta β₀ η with ht_def
  have valuation_subring_integral : 0 ≤ T := by
    rw [ht_def, ceil_beta_over_eta]; exact Int.ceil_nonneg (div_nonneg hβ₀.le hη.le)
  have t_pow_eta_ge_one : (T : ℝ) * η ≤ 2 / 100 := by
    have h1 : (T : ℝ) < β₀ / η + 1 := by rw [ht_def, ceil_beta_over_eta]; exact Int.ceil_lt_add_one _
    have h2 : (T : ℝ) * η < (β₀ / η + 1) * η := mul_lt_mul_of_pos_right h1 hη
    rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h2
    linarith
  have hS : Real.exp (T * η) - 1 ≤ 1 := by
    have := Real.exp_le_exp.mpr (t_pow_eta_ge_one.trans (show (2 / 100 : ℝ) ≤ Real.log 2 by
      have := Real.log_two_gt_d9; linarith))
    rw [Real.exp_log (by norm_num)] at this
    linarith
  unfold grid_function_type.wt
  calc ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T,
        (grid_function_type.exists_J_prime_halved g j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))
      ≤ ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico 0 T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        have hl : 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        have hP : (grid_function_type.exists_J_prime_halved g j k : ℝ) ≤ 1 := by
          unfold grid_function_type.exists_J_prime_halved; split_ifs <;> simp
        nlinarith [NNReal.coe_nonneg (grid_function_type.exists_J_prime_halved g j k)]
    _ = m * (Real.exp (T * η) - 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, telescoping_exp_sum_exponential_weight_telescoping η T valuation_subring_integral]
    _ ≤ m := by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        nlinarith

theorem eta_times_sum_le_weight {g : ℤ → ℕ} {β₀ η : ℝ} {m : ℕ} (hη : 0 < η) (hg : ∀ k, g k ≤ m) :
    η * ∑ k ∈ Finset.Ico 0 (ceil_beta_over_eta β₀ η), (g k : ℝ) ≤ grid_function_type.wt (grid_function_type.exists_J_prime_halved g) η m 0 (ceil_beta_over_eta β₀ η) := by
  unfold grid_function_type.wt
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk => ?_
  have transition_matrix_existence : 0 ≤ k := (Finset.mem_Ico.mp hk).1
  have h_factorization_6 : ∑ j ∈ Finset.range m, (grid_function_type.exists_J_prime_halved g j k : ℝ) = g k := by
    unfold grid_function_type.exists_J_prime_halved
    simp only [apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_one, NNReal.coe_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have : (Finset.range m).filter (fun j => j < g k) = Finset.range (g k) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; have := hg k; omega
    rw [this, Finset.card_range]
  rw [← Finset.sum_mul, h_factorization_6, mul_comm]
  exact mul_le_mul_of_nonneg_left (exp_diff_lower_bound hη.le transition_matrix_existence) (Nat.cast_nonneg _)


variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem main_weight_inequality_counting_estimate_sieve {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ} (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t))
    (hβ₀ : 0 < β₀) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (hη : 0 < η) (generic_point_support : η ≤ 1 / (2 : ℝ) ^ g) (hn : 1 ≤ n)
    (hnx : (n : ℝ) ≤ x) (τ : L ≃ₐ[ℚ] L) :
    (2 : ℝ) ^ g / (64 * n) * d_times_triangular_expression (Fintype.card (L ≃ₐ[ℚ] L)) n *
        (∑ β : Fin N × Fin n × Fin M, grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f β.1 k - β.2.1) η n 0 (ceil_beta_over_eta β₀ η)) -
      Fintype.card (L ≃ₐ[ℚ] L) * ((N * n * M : ℕ) : ℝ) * (eval_S n + 1) * (4 * n) ≤
      ∑ ν : Fin (good_cardinality N n M g) ⊕ Fin (bad_cardinality N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        grid_function_type.wt (grid_function_type.exists_J_prime_halved (spectral_character_approximation.galois_indexed_function L (good_shifted_function (n := n) (M := M) f g) (bad_slice_function (n := n) (M := M) f g η x) τ ν τ')) η n 0 (ceil_beta_over_eta β₀ η) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : n ≤ ⌈x⌉₊ := by exact_mod_cast hnx.trans (Nat.le_ceil x)
  have hD : 0 < 2 ^ g := by positivity
  have eta_upper_bound_2 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact generic_point_support
  have hr : eval_S n = 50 * n := rfl
  have moller_column_decomposition : 1 ≤ Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
  have hfb : ∀ β : Fin N × Fin n × Fin M, ∀ k, f β.1 k - β.2.1 ≤ n := fun β k =>
    (Nat.sub_le _ _).trans ((h_ball_bound_2 β.1).1 k)
  obtain ⟨W, hW⟩ : ∃ W : Fin N × Fin n × Fin M → ℝ, ∀ β, W β =
      grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f β.1 k - β.2.1) η n 0 (ceil_beta_over_eta β₀ η) := ⟨_, fun _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Fin N × Fin n × Fin M → Fin (eval_S n + 1) → ℕ → ℝ, ∀ β i α, Q β i α =
      grid_function_type.wt (grid_function_type.exists_J_prime_halved (count_active_slices (slice (2 ^ g) (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α) 1 η ⌈x⌉₊))
        η n 0 (ceil_beta_over_eta β₀ η) := ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Fin N × Fin n × Fin M → Fin (eval_S n + 1) × Fin (2 ^ g) → ℝ, ∀ β p, G β p =
      Q β p.1 p.2 + ((Fintype.card (L ≃ₐ[ℚ] L) - 1 : ℕ) : ℝ) * Q β (Fin.rev p.1) p.2 := ⟨_, fun _ _ => rfl⟩
  have h_frame_cond : ∀ t : Fin (good_cardinality N n M g), ∑ τ' : L ≃ₐ[ℚ] L, grid_function_type.wt (grid_function_type.exists_J_prime_halved
      (spectral_character_approximation.galois_indexed_function L (good_shifted_function (n := n) (M := M) f g) (bad_slice_function (n := n) (M := M) f g η x) τ (Sum.inl t) τ'))
        η n 0 (ceil_beta_over_eta β₀ η) = W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × good_index_type n g)).symm t).1 := by
    intro t
    classical
    simp only [spectral_character_approximation.galois_indexed_function]
    rw [Fintype.sum_eq_single τ (fun τ' hτ' => by rw [if_neg hτ', wt_zero_function_is_zero]), if_pos rfl, hW]
    rfl
  have hQb : ∀ (t : Fin (bad_cardinality N n M g)) (b : Bool),
      grid_function_type.wt (grid_function_type.exists_J_prime_halved (bad_slice_function (n := n) (M := M) f g η x t b)) η n 0 (ceil_beta_over_eta β₀ η) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).1
          (if b then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.2 : ℕ) := by
    intro t b
    rw [hQ]
    rfl
  have hball : ∀ t : Fin (bad_cardinality N n M g), ∑ τ' : L ≃ₐ[ℚ] L, grid_function_type.wt (grid_function_type.exists_J_prime_halved
      (spectral_character_approximation.galois_indexed_function L (good_shifted_function (n := n) (M := M) f g) (bad_slice_function (n := n) (M := M) f g η x) τ (Sum.inr t) τ'))
        η n 0 (ceil_beta_over_eta β₀ η) = G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).1
          ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1 := by
    intro t
    classical
    simp only [spectral_character_approximation.galois_indexed_function, hQb]
    rw [Fintype.sum_eq_add_sum_compl τ, hG]
    have hc : ∀ τ' ∈ ({τ}ᶜ : Finset (L ≃ₐ[ℚ] L)),
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).1
          (if decide (τ' = τ) = true then ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.1
            else Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.2 : ℕ) =
        Q ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).1
          (Fin.rev ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.1)
          (((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1.2 : ℕ) := by
      intro τ' hτ'
      have kernel_nonzero_2 : τ' ≠ τ := by simpa using hτ'
      simp [kernel_nonzero_2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_compl, Finset.card_singleton, nsmul_eq_mul]
    simp
  have g_le_w : ∀ y : (Fin N × Fin n × Fin M) × good_index_type n g, G y.1 y.2.1 ≤ W y.1 := by
    intro y
    obtain ⟨β, ⟨⟨i, α⟩, hy⟩⟩ := y
    have hy' := (Finset.mem_filter.mp hy).2
    obtain ⟨hi, hα, hα'⟩ := hy'
    have hΘ : (0 : ℝ) < 64 * n := by linarith
    have hk := slice_of_equals f h_ball_bound_2 h_weakly_holomorphic one_pos hη hr β i hi hΘ hD (α : ℕ) hα hα'
    have h_ker_finrank_eq := slice_of_reversed_is_zero f h_ball_bound_2 h_weakly_holomorphic one_pos hη hr β i hi hΘ hD (α : ℕ) hα
    have h_q_plus_one_bound : Q β i α ≤ W β := by
      rw [hQ, hW, hk]
      exact wt_monotone_in_g (fun k => approximation_bounded_by_g _ hη _ k) hη.le _ _ _
    have card_lower_bound_5 : Q β (Fin.rev i) α = 0 := by
      rw [hQ, h_ker_finrank_eq, show count_active_slices (0 : ℕ → ℝ → ℝ≥0) 1 η ⌈x⌉₊ = fun _ => 0 from funext (approximation_zero_is_zero hη _),
        wt_zero_function_is_zero]
    show G β (i, α) ≤ W β
    rw [hG]
    simp only
    rw [card_lower_bound_5, mul_zero, add_zero]
    exact h_q_plus_one_bound
  have hA : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), G β p ≤
      ∑ ν : Fin (good_cardinality N n M g) ⊕ Fin (bad_cardinality N n M g), ∑ τ' : L ≃ₐ[ℚ] L,
        grid_function_type.wt (grid_function_type.exists_J_prime_halved (spectral_character_approximation.galois_indexed_function L (good_shifted_function (n := n) (M := M) f g) (bad_slice_function (n := n) (M := M) f g η x) τ ν τ'))
          η n 0 (ceil_beta_over_eta β₀ η) := by
    rw [Fintype.sum_sum_type, Finset.sum_congr rfl fun t _ => h_frame_cond t, Finset.sum_congr rfl fun t _ => hball t]
    have eK : ∑ t : Fin (good_cardinality N n M g), W ((Fintype.equivFin ((Fin N × Fin n × Fin M) × good_index_type n g)).symm t).1 =
        ∑ y : (Fin N × Fin n × Fin M) × good_index_type n g, W y.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × good_index_type n g)).symm.sum_comp (fun y => W y.1)
    have eB : ∑ t : Fin (bad_cardinality N n M g), G ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).1
        ((Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm t).2.1 =
        ∑ y : (Fin N × Fin n × Fin M) × bad_index_type n g, G y.1 y.2.1 :=
      (Fintype.equivFin ((Fin N × Fin n × Fin M) × bad_index_type n g)).symm.sum_comp (fun y => G y.1 y.2.1)
    rw [eK, eB]
    have eL : ∑ β : Fin N × Fin n × Fin M, ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), G β p =
        ∑ y : (Fin N × Fin n × Fin M) × good_index_type n g, G y.1 y.2.1 +
          ∑ y : (Fin N × Fin n × Fin M) × bad_index_type n g, G y.1 y.2.1 := by
      have eval_rename_sum_inr_eq_aeval_map : ∀ β, ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), G β p =
          ∑ p : good_index_type n g, G β p.1 + ∑ p : bad_index_type n g, G β p.1 := fun β => by
        rw [← Finset.sum_subtype (valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)) (fun _ => Iff.rfl) (G β),
          ← Finset.sum_subtype (valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n))ᶜ (fun _ => Finset.mem_compl) (G β),
          Finset.sum_add_sum_compl]
      rw [Finset.sum_congr rfl fun β _ => eval_rename_sum_inr_eq_aeval_map β, Finset.sum_add_distrib,
        ← Fintype.sum_prod_type' (f := fun β (p : good_index_type n g) => G β p.1),
        ← Fintype.sum_prod_type' (f := fun β (p : bad_index_type n g) => G β p.1)]
    rw [eL]
    exact add_le_add (Finset.sum_le_sum fun y _ => g_le_w y) le_rfl
  have hB : ∀ β, ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), G β p =
      Fintype.card (L ≃ₐ[ℚ] L) * ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β
    have h_degree_bound_28 : ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), Q β (Fin.rev p.1) p.2 =
        ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), Q β p.1 p.2 :=
      (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin (2 ^ g)))).sum_comp
        (fun p : Fin (eval_S n + 1) × Fin (2 ^ g) => Q β p.1 p.2)
    have hsplit : ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), Q β p.1 p.2 =
        ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
      rw [Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun α => Q β i α) _
    simp only [hG]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h_degree_bound_28, hsplit, Nat.cast_sub moller_column_decomposition]
    push_cast
    ring
  have hP : ∀ β i, ∑ α ∈ Finset.range (2 ^ g),
      integrated_slice_sum (slice (2 ^ g) (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α) 1 β₀ ⌈x⌉₊ - 4 * n ≤
        ∑ α ∈ Finset.range (2 ^ g), Q β i α := by
    intro β i
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have group_action_jet_smoothness := sum_bound_via_wt_function f h_ball_bound_2 h_weakly_holomorphic one_pos hη hr hn β i hD eta_upper_bound_2 ⌈x⌉₊ hm
    have intertwining_structured_decomposition_partition_3 : ∀ α ∈ Finset.range (2 ^ g), grid_function_type.wt (grid_function_type.exists_J_prime_halved (count_active_slices (slice (2 ^ g) (64 * n)
        (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α) 1 η ⌈x⌉₊)) η ⌈x⌉₊ 0 (ceil_beta_over_eta β₀ η) = Q β i α := by
      intro α _
      have hw := (cone_sum_bound_and_property f h_ball_bound_2 h_weakly_holomorphic one_pos hη hr hn β i hD eta_upper_bound_2 2 ⌈x⌉₊ hm).2 α
      rw [hQ, wt_as_exp_weighted_sum _ _ (fun k => (hw.1 k).trans hm), wt_as_exp_weighted_sum _ _ hw.1]
    rw [Finset.sum_congr rfl intertwining_structured_decomposition_partition_3] at group_action_jet_smoothness
    linarith
  have exists_j_prime_halved : ∀ β : Fin N × Fin n × Fin M, ∀ j k', grid_function_type.exists_J_prime_halved (fun k => f β.1 k - β.2.1) j k' ≠ 0 →
      0 ≤ k' ∧ (k' + 1) * η ≤ β₀ := by
    intro β j k' h0
    unfold grid_function_type.exists_J_prime_halved at h0
    by_cases hj : j < f β.1 k' - β.2.1
    · exact (h_ball_bound_2 β.1).2 k' (by omega)
    · rw [if_neg hj] at h0
      exact absurd rfl h0
  obtain ⟨I, hI⟩ : ∃ I : Fin N × Fin n × Fin M → ℕ → ℝ, ∀ β j, I β j =
      ∫ μ in Set.Ioc 1 (1 * Real.exp β₀), (weight_function_for_triple f 1 η β j μ : ℝ) / 1 := ⟨_, fun _ _ => rfl⟩
  have hS : ∀ β, ∑ j ∈ Finset.range ⌈x⌉₊, I β j = W β := by
    intro β
    simp only [hI]
    rw [hW, wt_as_exp_weighted_sum _ _ (hfb β), ← wt_as_exp_weighted_sum _ _ (fun k => (hfb β k).trans hm)]
    exact eval_reduction_to_weighted_exponential_sum _ one_pos hη hβ₀ ⌈x⌉₊ (exists_j_prime_halved β)
  have h_sa_bound : ∀ β, ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range (2 ^ g), integrated_slice_sum (slice (2 ^ g) (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (eval_S n + 1), ((eval_S n - i : ℕ) : ℝ)) * W β +
        (eval_S n + 1) * ∑ k' : Fin n, W (β.1, k', β.2.2)) := by
    intro β
    unfold integrated_slice_sum
    rw [finset_triple_sum_exchange, Finset.sum_congr rfl fun j _ => slice_integral_identity f h_ball_bound_2 hn h_weakly_holomorphic hη (2 ^ g) β j]
    simp only [← hI]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_comm (s := Finset.range ⌈x⌉₊) (t := Finset.univ), hS]
    simp only [hS]
  have hW' : ∑ β : Fin N × Fin n × Fin M, ∑ k' : Fin n, W (β.1, k', β.2.2) = n * ∑ β, W β := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_comm]
  have hC : ∑ β : Fin N × Fin n × Fin M, ∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range (2 ^ g), integrated_slice_sum (slice (2 ^ g) (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α) 1 β₀ ⌈x⌉₊ =
      ((2 ^ g : ℕ) : ℝ) / (64 * n) * ((∑ i : Fin (eval_S n + 1), ((eval_S n - i : ℕ) : ℝ)) + (eval_S n + 1) * n) *
        ∑ β, W β := by
    rw [Finset.sum_congr rfl fun β _ => h_sa_bound β, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, hW']
    ring
  have h_a_exists : (∑ i : Fin (eval_S n + 1), ((eval_S n - i : ℕ) : ℝ)) = ((eval_S n * (eval_S n + 1) / 2 : ℕ) : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => eval_S n - i) (eval_S n + 1)]
    have := Finset.sum_range_reflect (fun i => i) (eval_S n + 1)
    simp only [Nat.add_sub_cancel] at this
    rw [this, Finset.sum_range_id, Nat.add_sub_cancel, Nat.mul_comm]
  have h1 : ∀ β : Fin N × Fin n × Fin M, (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) *
      (∑ i : Fin (eval_S n + 1), ∑ α ∈ Finset.range (2 ^ g), integrated_slice_sum (slice (2 ^ g) (64 * n) (combined_weight_element_with_hbar (n := n) f 1 η (eval_S n) 1 β i) α) 1 β₀ ⌈x⌉₊) -
        Fintype.card (L ≃ₐ[ℚ] L) * ((eval_S n + 1) * (4 * n)) ≤ ∑ p : Fin (eval_S n + 1) × Fin (2 ^ g), G β p := by
    intro β
    rw [hB β]
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin (eval_S n + 1)))) => hP β i
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have moller_character_formula : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h3 := mul_le_mul_of_nonneg_left h2 moller_character_formula
    push_cast at h3 ⊢
    linarith
  have sum_mem_2 : (∑ β : Fin N × Fin n × Fin M, grid_function_type.wt (grid_function_type.exists_J_prime_halved fun k => f β.1 k - β.2.1) η n 0 (ceil_beta_over_eta β₀ η)) =
      ∑ β, W β := Finset.sum_congr rfl fun β _ => (hW β).symm
  rw [sum_mem_2]
  refine le_trans (le_of_eq ?_) (le_trans (Finset.sum_le_sum fun β _ => h1 β) hA)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hC, h_a_exists, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  unfold d_times_triangular_expression
  push_cast
  ring

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve
