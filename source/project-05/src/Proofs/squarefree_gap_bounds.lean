module
public import Proofs.squarefree_gap_sums

@[expose] public section

namespace bounded_height_framework.squarefree_gap_density.equal_sums_powers_main

namespace squarefree_gap_bounds

theorem power_ratio_bound_squarefree_gap_bounds (a : ℕ) {g : ℝ} (hg : 2 ≤ g) :
    g ^ a / (g - 1) ^ (a + 2) ≤ 2 ^ (a + 2) / g ^ 2 := by
  rw [div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos (by linarith) _)]
  calc g ^ a * g ^ 2 = g ^ (a + 2) := by ring
    _ ≤ (2 * (g - 1)) ^ (a + 2) := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = 2 ^ (a + 2) * (g - 1) ^ (a + 2) := mul_pow _ _ _

theorem sum_of_power_bounded_by_x0_power (hb : radical_bounded_by_identity) {a x₀ : ℕ} {A : ℝ} (h_poly_coeff_nonneg : 0 < A) (hA : A ≤ a)
    (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m ∧ m < x₀) :
    ∑ m ∈ s, (first_squarefree_gap m : ℝ) ^ A ≤ (x₀ : ℝ) ^ (a + 1) := by
  have log_height_bound : ∀ m ∈ s, (first_squarefree_gap m : ℝ) ^ A ≤ (x₀ : ℝ) ^ a := by
    intro m hm
    obtain ⟨h1, hlt⟩ := hs m hm
    have hx : (1 : ℝ) ≤ x₀ := by exact_mod_cast (show 1 ≤ x₀ by omega)
    have hg : (first_squarefree_gap m : ℝ) ≤ x₀ := by exact_mod_cast (hb m h1).2.trans hlt.le
    calc (first_squarefree_gap m : ℝ) ^ A ≤ (x₀ : ℝ) ^ A := Real.rpow_le_rpow (Nat.cast_nonneg _) hg h_poly_coeff_nonneg.le
      _ ≤ (x₀ : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hA
      _ = (x₀ : ℝ) ^ a := Real.rpow_natCast _ _
  have hcard : s.card ≤ x₀ := by
    calc s.card ≤ (Finset.range x₀).card :=
          Finset.card_le_card fun m hm => Finset.mem_range.mpr (hs m hm).2
      _ = x₀ := Finset.card_range _
  calc ∑ m ∈ s, (first_squarefree_gap m : ℝ) ^ A ≤ s.card • (x₀ : ℝ) ^ a := Finset.sum_le_card_nsmul _ _ _ log_height_bound
    _ = (s.card : ℝ) * (x₀ : ℝ) ^ a := nsmul_eq_mul _ _
    _ ≤ (x₀ : ℝ) * (x₀ : ℝ) ^ a := by gcongr
    _ = (x₀ : ℝ) ^ (a + 1) := (pow_succ' _ _).symm

theorem cardinality_bound_squarefree_with_fixed_gap {c : ℕ → ℕ → ℕ} (h_squarefree_bound : squarefree_count_global_bound c)
    (hiff : first_squarefree_gap_spec) {a N g : ℕ} (hg : 2 ≤ g) (s : Finset ℕ)
    (hs : ∀ m ∈ s, cubic_form_sq_plus_one c (a + 2) ≤ m ∧ m ≤ N ∧ Squarefree m ∧ first_squarefree_gap m = g) :
    (s.card : ℝ) ≤ 2 * (exponential_bound_k_equal_sums_powers_main (a + 2) : ℝ) * N / ((g : ℝ) - 1) ^ (a + 2) := by
  have key := h_squarefree_bound (a + 2) (by omega) N (g - 1) (by omega)
  have hsub : (s : Set ℕ) ⊆ {m : ℕ | cubic_form_sq_plus_one c (a + 2) ≤ m ∧ m ≤ N ∧ Squarefree m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ g - 1 → ¬ Squarefree (m + i)} := by
    intro m hm
    obtain ⟨h1, h2, h3, h4⟩ := hs m hm
    exact ⟨h1, h2, h3, fun i hi1 norm_inv_two_i_complex_le_one => ((hiff m g (by omega)).mp h4).2 i hi1 (by omega)⟩
  have hfin : {m : ℕ | cubic_form_sq_plus_one c (a + 2) ≤ m ∧ m ≤ N ∧ Squarefree m ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ g - 1 → ¬ Squarefree (m + i)}.Finite :=
    (Set.finite_Iic N).subset fun m hm => hm.2.1
  have hle := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at hle
  have hcast : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ g), Nat.cast_one]
  rw [hcast] at key
  exact (Nat.cast_le.mpr hle).trans key

end squarefree_gap_bounds

open squarefree_gap_bounds in
theorem implies_tail_sum_bound_result : squarefree_gap_bounds := by
  intro c h_squarefree_bound hiff hb hinv a A h_poly_coeff_nonneg hA G N hG
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun m => m < cubic_form_sq_plus_one c (a + 2))]
  apply add_le_add
  · refine sum_of_power_bounded_by_x0_power hb h_poly_coeff_nonneg hA _ fun m hm => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    exact ⟨hm.1.1.1, hm.2⟩
  set L := ((Finset.Icc 1 N).filter fun m => Squarefree m ∧ G < first_squarefree_gap m).filter
    fun m => ¬ m < cubic_form_sq_plus_one c (a + 2) with hL
  have hmem : ∀ m ∈ L, 1 ≤ m ∧ m ≤ N ∧ Squarefree m ∧ G < first_squarefree_gap m ∧
      cubic_form_sq_plus_one c (a + 2) ≤ m := by
    intro m hm
    simp only [hL, Finset.mem_filter, Finset.mem_Icc, not_lt] at hm
    exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2.1, hm.1.2.2, hm.2⟩
  have hmaps : ∀ m ∈ L, first_squarefree_gap m ∈ Finset.Ioc G N := by
    intro m hm
    obtain ⟨h1, h2, -, h4, -⟩ := hmem m hm
    exact Finset.mem_Ioc.mpr ⟨h4, (hb m h1).2.trans h2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  set K : ℝ := 2 * (exponential_bound_k_equal_sums_powers_main (a + 2) : ℝ) * N with hK
  have hK0 : 0 ≤ K := by positivity
  have w_forall_c : ∀ g ∈ Finset.Ioc G N,
      ∑ m ∈ L with first_squarefree_gap m = g, (first_squarefree_gap m : ℝ) ^ A ≤ 2 ^ (a + 2) * K * (1 / (g : ℝ) ^ 2) := by
    intro g hg
    have hg2 : 2 ≤ g := by have := (Finset.mem_Ioc.mp hg).1; omega
    have h_g_le_n_2 : (2 : ℝ) ≤ g := by exact_mod_cast hg2
    rw [Finset.sum_congr rfl fun m hm => by rw [(Finset.mem_filter.mp hm).2], Finset.sum_const,
      nsmul_eq_mul]
    have hcard := cardinality_bound_squarefree_with_fixed_gap h_squarefree_bound hiff (a := a) (N := N) hg2
      (L.filter fun m => first_squarefree_gap m = g) fun m hm => by
        obtain ⟨h_support_finite_8, filter_eval_clear_denominator⟩ := Finset.mem_filter.mp hm
        obtain ⟨-, h2, h3, -, h5⟩ := hmem m h_support_finite_8
        exact ⟨h5, h2, h3, filter_eval_clear_denominator⟩
    have house_pow_le_pow_house : (g : ℝ) ^ A ≤ (g : ℝ) ^ a := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) hA
    calc ((L.filter fun m => first_squarefree_gap m = g).card : ℝ) * (g : ℝ) ^ A
        ≤ K / ((g : ℝ) - 1) ^ (a + 2) * (g : ℝ) ^ a :=
          mul_le_mul hcard house_pow_le_pow_house (by positivity) (div_nonneg hK0 (pow_nonneg (by linarith) _))
      _ = K * ((g : ℝ) ^ a / ((g : ℝ) - 1) ^ (a + 2)) := by ring
      _ ≤ K * (2 ^ (a + 2) / (g : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left (power_ratio_bound_squarefree_gap_bounds a h_g_le_n_2) hK0
      _ = 2 ^ (a + 2) * K * (1 / (g : ℝ) ^ 2) := by ring
  have all_evals_vanish_4 : (1 : ℝ) ≤ G := by exact_mod_cast hG
  have htail := hinv G all_evals_vanish_4 (Finset.Ioc G N) fun g hg => by
    exact_mod_cast (Finset.mem_Ioc.mp hg).1
  calc ∑ g ∈ Finset.Ioc G N, ∑ m ∈ L with first_squarefree_gap m = g, (first_squarefree_gap m : ℝ) ^ A
      ≤ ∑ g ∈ Finset.Ioc G N, 2 ^ (a + 2) * K * (1 / (g : ℝ) ^ 2) := Finset.sum_le_sum w_forall_c
    _ = 2 ^ (a + 2) * K * ∑ g ∈ Finset.Ioc G N, 1 / (g : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 ^ (a + 2) * K * (2 / G) := mul_le_mul_of_nonneg_left htail (by positivity)
    _ = 2 ^ (a + 3) * (2 * (exponential_bound_k_equal_sums_powers_main (a + 2) : ℝ)) * N / G := by rw [hK]; ring

end bounded_height_framework.squarefree_gap_density.equal_sums_powers_main
