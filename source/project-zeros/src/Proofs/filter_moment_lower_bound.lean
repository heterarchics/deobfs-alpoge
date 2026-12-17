module
public import Proofs.three_point_sieve
public import Proofs.cone_evaluation_sieve
public import Proofs.shifted_displacement
public import Proofs.triangle_wave_floor_parity
public import Proofs.filter_set_measurable
public import Proofs.filter_integral_bound
public import Proofs.cone_weight_admissible_seminorm

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace spectral_character_approximation.Filter

open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds entropy_decomposition_determinant.module_map_teichmuller normed_smul_metric_space spectral_character_approximation.cone_evaluation_bounds

variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D) {r n : ℕ}

def filter_construction_sieve_constructions_3 {κ : ℕ} (tag_of : ℝ≥0) (𝒥 : Set ℝ) (Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  fibonacci_map_zmod_p p (three_point_set_sieve_constructions p) (fun x => span_of_finset_pairwise Finset.univ fun k : Fin κ =>
    cone_family_by_option_int S n ((tag_of * (complement_weight (three_point_index p x)).toNNReal) • decreasing_scalar_cone_sequence r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (Q_to_B (three_point_index p x))) (option_int_type.mk_word p (some 0))

theorem filter_lower_bound (hW : additive_combinatorics_sieve.prime_interval_and_condition_prop) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : product_finite_type → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (one_point_weighted_sum_probabilistic_independence_bounds : uniform_random_variable Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_p_large : 20 / ε < p) {tag_of : ℝ≥0} (h_pos_zero_two : 1 ≤ tag_of)
    {𝒥 : Set ℝ} (jacket_instance : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * tag_of) (tag_of : ℝ) ⊆ 𝒥) (complex_structure_sq : 𝒥 ⊆ open_interval_one_to_p p)
    {sg : mono_data r} (hsg : all_satisfy_predicate n sg) (height_zero_one_bound_2 : ∀ i j μ, sg i j μ = 0 ∨ sg i j μ = 1)
    (hhi : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc ((tag_of : ℝ) / 2) tag_of → (i : ℕ) + j < r →
      1 ≤ sg i j μ)
    (hlo : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (ε * tag_of) ((tag_of : ℝ) / 2) → j < r →
      1 ≤ sg i j μ)
    {x' : W.M.F} (hfix : stabilizer_of_coloring Z x')
    (hx' : ∀ t : mono_data r, all_satisfy_predicate n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : option_int_type,
      inner_product_form (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) (span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u) -
                          tag_of * r * κ * cone_self_pairing_sum p n t ≤
        inner_product_form x' (span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n t (fun ω => Z ω k) u)) :
    κ * (triangular_number_shifted r : ℝ) * tag_of * (combined_subspace - ε) ≤
      inner_product_form x' (span_of_finset_pairwise Finset.univ fun k : Fin κ => cone_family_by_option_int S n sg (fun ω => Z ω k) (some 0)) := by
  classical
  have hessian_log_eq_zero : (1 : ℝ) ≤ tag_of := by exact_mod_cast h_pos_zero_two
  have h_valuation_ring_prop : (0 : ℝ) < tag_of := by linarith
  obtain ⟨E, hmeas, hsum⟩ := admissible_data_probabilistic_independence_bounds.exists_zero_extension hε h_valuation_ring_prop
  let one : Fin 3 → ℤ := fun _ => 1
  let T : (Fin 3 → ℤ) → mono_data r := fun e =>
    if e = one then admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) else admissible_data_probabilistic_independence_bounds.constant_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)
  have hH : ∀ U : Set ℝ, MeasurableSet U → all_satisfy_predicate n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r U) := fun U hU i =>
    admissible_data_probabilistic_independence_bounds.cone_ball (by omega) hU
  have hL : ∀ U : Set ℝ, MeasurableSet U → all_satisfy_predicate n (admissible_data_probabilistic_independence_bounds.constant_weight_vector r U) := fun U hU _ =>
    admissible_data_probabilistic_independence_bounds.cone_ball hrn hU
  have all_satisfy_pred : ∀ e, all_satisfy_predicate n (T e) := by
    intro e
    by_cases he : e = one
    · have hT : T e = admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) := if_pos he
      rw [hT]; exact hH _ (hmeas e)
    · have hT : T e = admissible_data_probabilistic_independence_bounds.constant_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) := if_neg he
      rw [hT]; exact hL _ (hmeas e)
  have h_bdd_support : ∀ e, (κ : ℝ) * (triangular_number_shifted r : ℝ) * tag_of * (∫ μ in admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e, residual_half_max (μ / tag_of) / μ) ≤
      inner_product_form x' (admissible_data_probabilistic_independence_bounds.cone_product_def S n (T e) Z (some 0)) := by
    intro e
    have padic_val_bound : ∀ i j μ, admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) i j μ ≤ 1 := fun i j μ =>
      admissible_data_probabilistic_independence_bounds.le_one_additive_combinatorics_sieve _ _ j μ
    by_cases he : e = one
    · have hT : T e = admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) := if_pos he
      rw [hT]
      have union_subset_2 : admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e ⊆ Set.Ioc ((tag_of : ℝ) / 2) tag_of := by
        rw [he]; exact admissible_data_probabilistic_independence_bounds.unit_class_subset_interval h_valuation_ring_prop
      have h1 : (tag_of : ℝ) * r * κ * cone_self_pairing_sum p n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) +
          κ * (triangular_number_shifted r : ℝ) * tag_of * (∫ μ in admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e, residual_half_max (μ / tag_of) / μ) ≤
          inner_product_form (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z (some 0)) :=
        admissible_data_probabilistic_independence_bounds.filter_bound_half_interval S hW hp hrp hn hrn one_point_weighted_sum_probabilistic_independence_bounds hε hε' h_p_large h_pos_zero_two jacket_instance hsub complex_structure_sq (hmeas e) union_subset_2
          (fun μ hμ => hμ.2.2)
      have h2 : inner_product_form (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z (some 0)) -
          (tag_of : ℝ) * r * κ * cone_self_pairing_sum p n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) ≤
          inner_product_form x' (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z (some 0)) :=
        hx' _ (hH _ (hmeas e)) padic_val_bound (some 0)
      linarith
    · have hT : T e = admissible_data_probabilistic_independence_bounds.constant_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) := if_neg he
      rw [hT]
      have h_ball_re_lt : admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e ⊆ Set.Ioc (ε * tag_of) (2 / 5 * tag_of) := admissible_data_probabilistic_independence_bounds.nonunit_class_subset_interval h_valuation_ring_prop he
      obtain ⟨t, ht⟩ := admissible_data_probabilistic_independence_bounds.filter_bound_existential_t S hW hp hrp hn hrn one_point_weighted_sum_probabilistic_independence_bounds hε hε' h_p_large h_pos_zero_two jacket_instance hsub complex_structure_sq
        (hmeas e) h_ball_re_lt (fun μ hμ => hμ.2.1) (fun μ hμ => hμ.2.2)
      have h1 : (tag_of : ℝ) * r * κ * cone_self_pairing_sum p n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) +
          κ * (triangular_number_shifted r : ℝ) * tag_of * (∫ μ in admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e, residual_half_max (μ / tag_of) / μ) ≤
          inner_product_form (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z t) := ht
      have h2 : inner_product_form (filter_construction_sieve_constructions_3 S tag_of 𝒥 Z) (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z t) -
          (tag_of : ℝ) * r * κ * cone_self_pairing_sum p n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) ≤
          inner_product_form x' (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z t) :=
        hx' _ (hH _ (hmeas e)) padic_val_bound t
      have hle : ∀ i j μ, admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) i j μ ≤ additive_combinatorics_sieve.sigma_reindexed_sum r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e) j μ := by
        intro i j μ
        by_cases h1 : j < r - (i : ℕ)
        · have h2 : j < r := lt_of_lt_of_le h1 (Nat.sub_le _ _)
          simp [admissible_data_probabilistic_independence_bounds.decreasing_weight_vector, additive_combinatorics_sieve.sigma_reindexed_sum, ite_apply, h1, h2]
        · simp [admissible_data_probabilistic_independence_bounds.decreasing_weight_vector, additive_combinatorics_sieve.sigma_reindexed_sum, ite_apply, h1]
      have h3 : inner_product_form x' (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z t) ≤
          inner_product_form x' (admissible_data_probabilistic_independence_bounds.cone_product_def S n (admissible_data_probabilistic_independence_bounds.constant_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e)) Z (some 0)) :=
        admissible_data_probabilistic_independence_bounds.filter_upper_bound_by_eta S one_point_weighted_sum_probabilistic_independence_bounds (hH _ (hmeas e)) (admissible_data_probabilistic_independence_bounds.cone_ball hrn (hmeas e)) hle t one_point_weighted_sum_probabilistic_independence_bounds.1 hfix
      linarith
  have hab : ∀ i j, ∀ μ ∈ open_interval_one_to_p p, (∑ e ∈ E, T e) i j μ ≤ sg i j μ := by
    intro i j μ _
    simp only [Finset.sum_apply]
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ e, e ≠ ev (μ / tag_of) → T e i j μ = 0 := by
      intro e he
      have hm : μ ∉ admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e := fun h => he h.2.1.symm
      dsimp only [T]
      split_ifs <;> simp [admissible_data_probabilistic_independence_bounds.decreasing_weight_vector, admissible_data_probabilistic_independence_bounds.constant_weight_vector, additive_combinatorics_sieve.sigma_reindexed_sum, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    have h_compact_support_exists : T (ev (μ / tag_of)) i j μ ≤ sg i j μ := by
      by_cases hm : μ ∈ admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of (ev (μ / tag_of))
      · by_cases he : ev (μ / tag_of) = one
        · have hT : T (ev (μ / tag_of)) = admissible_data_probabilistic_independence_bounds.decreasing_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of (ev (μ / tag_of))) := if_pos he
          rw [hT]
          have hs : admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of (ev (μ / tag_of)) ⊆ Set.Ioc ((tag_of : ℝ) / 2) tag_of := by
            rw [he]; exact admissible_data_probabilistic_independence_bounds.unit_class_subset_interval h_valuation_ring_prop
          have hμ := hs hm
          simp only [admissible_data_probabilistic_independence_bounds.decreasing_weight_vector, additive_combinatorics_sieve.sigma_reindexed_sum, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hhi i j μ hμ (by omega)
          · exact zero_le
        · have hT : T (ev (μ / tag_of)) = admissible_data_probabilistic_independence_bounds.constant_weight_vector r (admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of (ev (μ / tag_of))) := if_neg he
          rw [hT]
          have hs := admissible_data_probabilistic_independence_bounds.nonunit_class_subset_interval (ε := ε) h_valuation_ring_prop he hm
          have hμ : μ ∈ Set.Ioc (ε * tag_of) ((tag_of : ℝ) / 2) := ⟨hs.1, by linarith [hs.2]⟩
          simp only [admissible_data_probabilistic_independence_bounds.constant_weight_vector, additive_combinatorics_sieve.sigma_reindexed_sum, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hlo i j μ hμ hj
          · exact zero_le
      · dsimp only [T]
        split_ifs <;> simp [admissible_data_probabilistic_independence_bounds.decreasing_weight_vector, admissible_data_probabilistic_independence_bounds.constant_weight_vector, additive_combinatorics_sieve.sigma_reindexed_sum, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    calc ∑ e ∈ E, T e i j μ ≤ ∑ e ∈ insert (ev (μ / tag_of)) E, T e i j μ :=
          Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = T (ev (μ / tag_of)) i j μ :=
          Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) (fun e _ he => house_zero_eq_zero_house_function_and_theta_polynomials e he)
      _ ≤ sg i j μ := h_compact_support_exists
  have hsup := admissible_data_probabilistic_independence_bounds.filter_sum_subadditivity S one_point_weighted_sum_probabilistic_independence_bounds E (t := T) (fun e _ => all_satisfy_pred e) (some 0) x'
  have hmono := admissible_data_probabilistic_independence_bounds.filter_monotonicity S one_point_weighted_sum_probabilistic_independence_bounds (admissible_data_probabilistic_independence_bounds.filter_sum_preserves_property_filter_sets_and_cones E (fun e _ => all_satisfy_pred e)) hsg hab one_point_weighted_sum_probabilistic_independence_bounds.1 hfix
  have hI := integral_over_x_lower_bound hε
  have hc : (0 : ℝ) ≤ κ * (triangular_number_shifted r : ℝ) * tag_of := by positivity
  have h_sum_eq_2 : ∑ e ∈ E, (κ : ℝ) * (triangular_number_shifted r : ℝ) * tag_of * (∫ μ in admissible_data_probabilistic_independence_bounds.filter_set_def ε tag_of e, residual_half_max (μ / tag_of) / μ) ≤
      ∑ e ∈ E, inner_product_form x' (admissible_data_probabilistic_independence_bounds.cone_product_def S n (T e) Z (some 0)) := Finset.sum_le_sum fun e _ => h_bdd_support e
  rw [← Finset.mul_sum, hsum] at h_sum_eq_2
  show _ ≤ inner_product_form x' (admissible_data_probabilistic_independence_bounds.cone_product_def S n sg Z (some 0))
  calc (κ : ℝ) * (triangular_number_shifted r : ℝ) * tag_of * (combined_subspace - ε) ≤ κ * (triangular_number_shifted r : ℝ) * tag_of * ∫ x in Set.Ioc ε 1, residual_half_max x / x :=
        mul_le_mul_of_nonneg_left hI hc
    _ ≤ _ := h_sum_eq_2
    _ ≤ _ := hsup
    _ ≤ _ := hmono

end spectral_character_approximation.Filter
