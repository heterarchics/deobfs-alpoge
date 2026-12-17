module

public import Proofs.lattice_error_bounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve

open spectral_character_approximation spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

theorem card_eq_fintype_card_2 (n g : ℕ) :
    Fintype.card (good_index_type n g) = (valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)).card :=
  Fintype.card_coe _

theorem card_eq_complement_card (n g : ℕ) :
    Fintype.card (bad_index_type n g) = (Finset.univ \ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)).card := by
  rw [Fintype.card_subtype]
  congr 1
  ext x
  simp

theorem good_bad_index_cardinality_sum_formula (n g : ℕ) :
    Fintype.card (good_index_type n g) + Fintype.card (bad_index_type n g) = (eval_S n + 1) * 2 ^ g := by
  rw [card_eq_fintype_card_2, card_eq_complement_card, add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

theorem good_cardinality_product_formula (N n M g : ℕ) : good_cardinality N n M g = N * n * M * Fintype.card (good_index_type n g) := by
  simp only [good_cardinality, Fintype.card_prod, Fintype.card_fin]
  ring

theorem bad_cardinality_product_formula (N n M g : ℕ) : bad_cardinality N n M g = N * n * M * Fintype.card (bad_index_type n g) := by
  simp only [bad_cardinality, Fintype.card_prod, Fintype.card_fin]
  ring

theorem good_plus_bad_count_equals_total (N n M g : ℕ) :
    good_cardinality N n M g + bad_cardinality N n M g = N * n * M * ((eval_S n + 1) * 2 ^ g) := by
  rw [good_cardinality_product_formula, bad_cardinality_product_formula, ← good_bad_index_cardinality_sum_formula, mul_add]

theorem bad_count_bounded_by_sixty_times_good (N n M : ℕ) {g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : bad_cardinality N n M g ≤ 60 * good_cardinality N n M g := by
  have hD : 2 ^ 10 ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have h := complement_card_bound (k := n) (r := eval_S n) hn rfl hD
  rw [bad_cardinality_product_formula, good_cardinality_product_formula, card_eq_complement_card, card_eq_fintype_card_2]
  calc N * n * M * (Finset.univ \ valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)).card
      ≤ N * n * M * (60 * (valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)).card) := Nat.mul_le_mul_left _ h
    _ = 60 * (N * n * M * (valid_slice_index_set n (eval_S n) (2 ^ g) (64 * n)).card) := by ring

theorem good_index_type_nonempty {n g : ℕ} (hn : 1 ≤ n) (hg : 10 ≤ g) : 1 ≤ Fintype.card (good_index_type n g) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 10 := ⟨g - 10, by omega⟩
  have hlt : 352 * 2 ^ m < 2 ^ (m + 10) := by
    rw [pow_add, show (2 : ℕ) ^ 10 = 1024 by norm_num]
    have := Nat.one_le_two_pow (n := m)
    omega
  refine Fintype.card_pos_iff.mpr ⟨⟨((0 : Fin (eval_S n + 1)), ⟨352 * 2 ^ m, hlt⟩), ?_⟩⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have hP1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hnm : (n : ℝ) ≤ 2 ^ m * n := le_mul_of_one_le_left (by positivity) hP1
  have house_pow_le_pow_house : (((2 ^ (m + 10) : ℕ) : ℝ)) = 2 ^ m * 1024 := by push_cast; rw [pow_add]; norm_num
  simp only [valid_slice_index_set, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, mul_zero, zero_le,
    house_pow_le_pow_house]
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    push_cast
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith

theorem good_count_is_positive {N n M g : ℕ} (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hg : 10 ≤ g) :
    1 ≤ good_cardinality N n M g := by
  rw [good_cardinality_product_formula]
  have h := good_index_type_nonempty hn hg
  have h1 : 1 ≤ N * n * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  nlinarith

theorem construction_a_preserves_property {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η : ℝ}
    (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) (t : Fin (good_cardinality N n M g)) :
    bounded_frequency_condition_spectral_character_approximation β₀ η n (good_shifted_function (n := n) (M := M) f g t) := by
  obtain ⟨h1, h2⟩ := h_ball_bound_2 ((Fintype.equivFin _).symm t).1.1
  refine ⟨fun k => ?_, fun k hk => h2 k ?_⟩
  · exact le_trans (Nat.sub_le _ _) (h1 k)
  · intro h0
    apply hk
    simp only [good_shifted_function, h0, Nat.zero_sub]

theorem construction_b_preserves_property {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) {β₀ η x : ℝ}
    (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) (h_weakly_holomorphic : β₀ ≤ 1 / 100) (hη : 0 < η) (generic_point_support : η ≤ 1 / (2 : ℝ) ^ g)
    (hn : 1 ≤ n) (hnx : (n : ℝ) ≤ x) (t : Fin (bad_cardinality N n M g)) (b : Bool) :
    bounded_frequency_condition_spectral_character_approximation β₀ η n (bad_slice_function (n := n) (M := M) f g η x t b) := by
  have hD : 0 < 2 ^ g := by positivity
  have eta_upper_bound_2 : η ≤ 1 / ((2 ^ g : ℕ) : ℝ) := by push_cast; exact generic_point_support
  have main_result_q_submodule_and_formal_series : n ≤ ⌈x⌉₊ := by
    have := Nat.le_ceil x
    exact_mod_cast hnx.trans this
  exact (cone_sum_bound_and_property (k := n) (h := 1) f h_ball_bound_2 h_weakly_holomorphic one_pos hη (r := eval_S n) rfl hn
    ((Fintype.equivFin _).symm t).1 _ hD eta_upper_bound_2 2 ⌈x⌉₊ main_result_q_submodule_and_formal_series).2 _

theorem sum_reindex_fin_prod {N n M : ℕ} (f : Fin N → ℤ → ℕ) (k : ℤ) :
    ∑ β : Fin (N * n * M), ((f (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).1 k -
        (finProdFinEquiv.symm (finProdFinEquiv.symm β).1).2 : ℕ) : ℝ) =
      ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  exact Fintype.sum_equiv (finProdFinEquiv.symm.trans
      ((Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin M))).trans (Equiv.prodAssoc _ _ _))) _ _
    (fun _ => rfl)

theorem lower_bound_on_weighted_sum_counting_estimate_sieve {N n M : ℕ} (f : Fin N → ℤ → ℕ) {β₀ η c₁ : ℝ} (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t))
    (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M) (hc₁ : 0 ≤ c₁)
    (hf : c₁ * n ≤ weighted_sum_over_range β₀ η f) :
    ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤
      η * ∑ β : Fin N × Fin n × Fin M, ∑ k ∈ Finset.Ico 0 (ceil_beta_over_eta β₀ η), ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h := product_space_quadratic_lower_bound (k := n) f h_ball_bound_2 hβ₀ hη hN hM hn hc₁ hf
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  unfold weighted_sum_over_range at h
  simp only [sum_reindex_fin_prod] at h
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm] at h
  linarith

theorem sum_construction_a_factors {N n M : ℕ} (f : Fin N → ℤ → ℕ) (g : ℕ) (k : ℤ) :
    ∑ t : Fin (good_cardinality N n M g), ((good_shifted_function (n := n) (M := M) f g t k : ℕ) : ℝ) =
      Fintype.card (good_index_type n g) * ∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ) := by
  have h1 : ∑ t : Fin (good_cardinality N n M g), ((good_shifted_function (n := n) (M := M) f g t k : ℕ) : ℝ) =
      ∑ x : (Fin N × Fin n × Fin M) × good_index_type n g, ((f x.1.1 k - x.1.2.1 : ℕ) : ℝ) :=
    Fintype.sum_equiv (Fintype.equivFin ((Fin N × Fin n × Fin M) × good_index_type n g)).symm _ _ (fun _ => rfl)
  rw [h1, Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem construction_a_preserves_lower_bound {N n M : ℕ} (f : Fin N → ℤ → ℕ) {g : ℕ} {β₀ η c₁ : ℝ}
    (h_ball_bound_2 : ∀ t, bounded_frequency_condition_spectral_character_approximation β₀ η n (f t)) (hβ₀ : 0 < β₀) (hη : 0 < η) (hN : 1 ≤ N) (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hg : 10 ≤ g) (hc₁ : 0 ≤ c₁) (hf : c₁ * n ≤ weighted_sum_over_range β₀ η f) :
    c₁ ^ 2 * n / (4 * β₀) ≤ weighted_sum_over_range β₀ η (good_shifted_function (n := n) (M := M) f g) := by
  have h := lower_bound_on_weighted_sum_counting_estimate_sieve f h_ball_bound_2 hβ₀ hη hN hn hM hc₁ hf
  have hK : (0 : ℝ) < Fintype.card (good_index_type n g) := by exact_mod_cast good_index_type_nonempty hn hg
  have hpos : (0 : ℝ) < ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := by positivity
    exact_mod_cast this
  have hcol : ((good_cardinality N n M g : ℕ) : ℝ) = ((N * n * M : ℕ) : ℝ) * Fintype.card (good_index_type n g) := by
    rw [good_cardinality_product_formula]; push_cast; ring
  unfold weighted_sum_over_range
  simp only [sum_construction_a_factors, hcol]
  have e : ∀ k : ℤ, ((Fintype.card (good_index_type n g) : ℝ) * ∑ β : Fin N × Fin n × Fin M,
        ((f β.1 k - β.2.1 : ℕ) : ℝ)) / (((N * n * M : ℕ) : ℝ) * Fintype.card (good_index_type n g)) =
      (∑ β : Fin N × Fin n × Fin M, ((f β.1 k - β.2.1 : ℕ) : ℝ)) / ((N * n * M : ℕ) : ℝ) := by
    intro k; field_simp
  simp only [e]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hpos, Finset.sum_comm]
  linarith

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds.counting_estimate_sieve
