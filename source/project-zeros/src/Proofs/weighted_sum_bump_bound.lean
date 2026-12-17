module

public import Proofs.weighted_grid_sum_defs
public import Proofs.kernel_function_integrability
public import Proofs.pi_finset_sum_identities

@[expose] public section

namespace spectral_character_approximation.bump_function_integral_bounds

open MeasureTheory spectral_character_approximation.bump_function_integral_bounds.kernel_function_bounds spectral_character_approximation.bump_function_integral_bounds.pi_finset_sum_identities

variable {G : Type*} [Group G] [Fintype G]

theorem weighted_sum_bound_bump_function_integral_bounds {κ : Type*} [Fintype κ] (sh : G → ℕ → ℝ) (K0 : ℕ)
    (T η : ℝ) (φ : G → ℕ → ℕ → ℕ → ℝ) (approximation_step_frobenius_approximation_convergence : κ → G) (num : κ → ℕ) (S : κ → Finset ℕ)
    (w : κ → ℕ → ℝ) (a : κ → ℝ) (err : κ → ℕ → ℝ) (R : ℝ)
    (hw0 : ∀ i s, 0 ≤ w i s) (hw1 : ∀ i, ∑ s ∈ S i, w i s ≤ 1)
    (phi_bound : ∀ τ b n k, 0 ≤ φ τ b n k)
    (hsupp : ∀ i, ∀ s ∈ S i, ∀ u, stepped_function_value η (φ (approximation_step_frobenius_approximation_convergence i) ⌊(s : ℝ) * η⌋₊ (num i)) s u ≠ 0 →
      a i ≤ u ∧ u < a i + 1 / 2)
    (hQ : ∀ (J : Finset κ) (st : κ → ℕ), (∀ i ∈ J, st i ∈ S i) →
      prime_expansion_integral sh K0 T (group_indexed_step_sum η φ (fun i : J => approximation_step_frobenius_approximation_convergence i) (fun i : J => num i)
          (fun i : J => st i)) ≤
        weighted_integral_sum_spectral_character_approximation T (group_indexed_step_sum η φ (fun i : J => approximation_step_frobenius_approximation_convergence i) (fun i : J => num i) (fun i : J => st i)) *
            top_val T (group_indexed_step_sum η φ (fun i : J => approximation_step_frobenius_approximation_convergence i) (fun i : J => num i)
              (fun i : J => st i)) / Fintype.card G +
          ∑ i ∈ J, err i (st i) +
          R * (1 + weighted_integral_sum_spectral_character_approximation T (group_indexed_step_sum η φ (fun i : J => approximation_step_frobenius_approximation_convergence i) (fun i : J => num i)
            (fun i : J => st i)))) :
    prime_expansion_integral sh K0 T (group_indexed_weighted_sum η φ approximation_step_frobenius_approximation_convergence num S w) ≤
      weighted_integral_sum_spectral_character_approximation T (group_indexed_weighted_sum η φ approximation_step_frobenius_approximation_convergence num S w) * top_val T (group_indexed_weighted_sum η φ approximation_step_frobenius_approximation_convergence num S w) /
          Fintype.card G +
        ∑ i, ∑ s ∈ S i, w i s * (err i s +
          weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s) *
            top_val T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s) / Fintype.card G) +
        R * (1 + weighted_integral_sum_spectral_character_approximation T (group_indexed_weighted_sum η φ approximation_step_frobenius_approximation_convergence num S w)) := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : κ → Finset (Option ℕ), ∀ i, t i = Finset.insertNone (S i) :=
    ⟨fun i => Finset.insertNone (S i), fun _ => rfl⟩
  obtain ⟨p, hpn, hps⟩ : ∃ p : κ → Option ℕ → ℝ, (∀ i, p i none = 1 - ∑ s ∈ S i, w i s) ∧
      ∀ i s, p i (some s) = w i s :=
    ⟨fun i o => Option.elim o (1 - ∑ s ∈ S i, w i s) (w i), fun _ => rfl, fun _ _ => rfl⟩
  have hp1 : ∀ i, ∑ o ∈ t i, p i o = 1 := fun i => by
    rw [ht i, Finset.sum_insertNone, hpn]
    simp only [hps]
    ring
  have hp0 : ∀ i, ∀ o ∈ t i, 0 ≤ p i o := by
    intro i o _
    cases o with
    | none => rw [hpn]; linarith [hw1 i]
    | some s => rw [hps]; exact hw0 i s
  have hP0 : ∀ c ∈ Fintype.piFinset t, 0 ≤ ∏ k, p k (c k) := fun c hc =>
    Finset.prod_nonneg fun k _ => hp0 k (c k) (Fintype.mem_piFinset.mp hc k)
  obtain ⟨X, h_n_plus_one_x_lt_one, hXs⟩ : ∃ X : κ → Option ℕ → G → ℝ → ℝ, (∀ i τ u, X i none τ u = 0) ∧
      ∀ i s τ u, X i (some s) τ u = single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s τ u :=
    ⟨fun i o => Option.elim o 0 (fun s => single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s),
      fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hXm : ∀ i o τ, Measurable (X i o τ) := by
    intro i o τ
    cases o with
    | none =>
      rw [show X i none τ = fun _ => 0 from funext (h_n_plus_one_x_lt_one i τ)]
      exact measurable_const
    | some s =>
      rw [show X i (some s) τ = single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s τ from funext (hXs i s τ)]
      exact group_kernel_function_measurable _ _ _ _ _ _
  have h_witness_59 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |X i o τ u| ≤ C := by
    intro i o τ
    cases o with
    | none => exact ⟨0, fun u _ => by rw [h_n_plus_one_x_lt_one, abs_zero]⟩
    | some s =>
      obtain ⟨C, hC⟩ := group_kernel_function_bounded η φ (approximation_step_frobenius_approximation_convergence i) (num i) s τ |T|
      exact ⟨C, fun u hu => by rw [hXs]; exact hC u hu⟩
  have h_log_height_nonneg_4 : ∀ i o τ u, 0 ≤ X i o τ u := by
    intro i o τ u
    cases o with
    | none => simp [h_n_plus_one_x_lt_one]
    | some s =>
      rw [hXs]
      unfold single_element_indicator_function_bump_function_integral_bounds
      split_ifs
      · exact kernel_function_nonneg (fun k => phi_bound _ _ _ k) _ _
      · exact le_rfl
  have h_poly_bound_11 : ∀ i o τ, ∃ C : ℝ, ∀ u ≤ |T|, |p i o * X i o τ u| ≤ C := fun i o τ => by
    obtain ⟨D, hD⟩ := h_witness_59 i o τ
    exact ⟨|p i o| * D, fun u hu => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hD u hu) (abs_nonneg _)⟩
  have h_kappa_prop : ∀ i τ, ∃ C : ℝ, ∀ u ≤ |T|, |∑ o ∈ t i, p i o * X i o τ u| ≤ C := fun i τ =>
    finite_sum_uniform_bound (t i) (fun o u => p i o * X i o τ u) |T| fun o _ => h_poly_bound_11 i o τ
  have eval_option_bound : ∀ i τ, Measurable (fun u => ∑ o ∈ t i, p i o * X i o τ u) := fun i τ =>
    Finset.measurable_sum _ fun o _ => (hXm i o τ).const_mul _
  have support_subset_insert : ∀ i s τ v, single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s τ v ≠ 0 →
      approximation_step_frobenius_approximation_convergence i = τ ∧ stepped_function_value η (φ (approximation_step_frobenius_approximation_convergence i) ⌊(s : ℝ) * η⌋₊ (num i)) s v ≠ 0 := by
    intro i s τ v h
    by_cases hτ : approximation_step_frobenius_approximation_convergence i = τ
    · subst hτ
      simpa [single_element_indicator_function_bump_function_integral_bounds] using h
    · simp [single_element_indicator_function_bump_function_integral_bounds, hτ] at h
  have h_homogeneous_in_set : ∀ i, ∀ o ∈ t i, ∀ o' ∈ t i, ∀ d : ℝ, 1 / 2 < d → ∀ τ σ u,
      X i o τ (u - d) * X i o' σ u = 0 := by
    intro i o ho o' ho' d hd τ σ u
    cases o with
    | none => rw [h_n_plus_one_x_lt_one, zero_mul]
    | some s =>
      cases o' with
      | none => rw [h_n_plus_one_x_lt_one, mul_zero]
      | some s' =>
        rw [ht i] at ho ho'
        have hs : s ∈ S i := Finset.some_mem_insertNone.mp ho
        have hs' : s' ∈ S i := Finset.some_mem_insertNone.mp ho'
        rw [hXs, hXs]
        by_contra kernel_nonzero_2
        have h1 := (support_subset_insert i s τ (u - d) (left_ne_zero_of_mul kernel_nonzero_2)).2
        have h2 := (support_subset_insert i s' σ u (right_ne_zero_of_mul kernel_nonzero_2)).2
        have imaginary_part_inequality := (hsupp i s hs (u - d) h1).1
        have hb2 := (hsupp i s' hs' u h2).2
        linarith
  have nonvanishing_log_representation : ∀ q : ℕ, q.Prime → ∀ j : ℕ, 1 ≤ j → 1 / 2 < (j : ℝ) * Real.log q := by
    intro q hq j hj
    have h2 : Real.log 2 ≤ Real.log q :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hq.two_le)
    have h3 := Real.log_two_gt_d9
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  obtain ⟨F, hF⟩ : ∃ F : (κ → Option ℕ) → G → ℝ → ℝ, ∀ c τ u, F c τ u = ∑ i, X i (c i) τ u :=
    ⟨fun c τ u => ∑ i, X i (c i) τ u, fun _ _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : G → ℝ → ℝ, ∀ τ u, M τ u = ∑ i, ∑ o ∈ t i, p i o * X i o τ u :=
    ⟨fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u, fun _ _ => rfl⟩
  have h_measurable_5 : ∀ c τ, Measurable (F c τ) := fun c τ => by
    rw [show F c τ = fun u => ∑ i, X i (c i) τ u from funext (hF c τ)]
    exact Finset.measurable_sum _ fun i _ => hXm i (c i) τ
  have h_norm_bound_9 : ∀ c τ, ∃ C : ℝ, ∀ u ≤ |T|, |F c τ u| ≤ C := fun c τ => by
    obtain ⟨C, hC⟩ := finite_sum_uniform_bound Finset.univ (fun i u => X i (c i) τ u) |T| fun i _ => h_witness_59 i (c i) τ
    exact ⟨C, fun u hu => by rw [hF]; exact hC u hu⟩
  have h_sieve_weight_2 : group_indexed_weighted_sum η φ approximation_step_frobenius_approximation_convergence num S w = M := by
    funext τ u
    rw [hM]
    unfold group_indexed_weighted_sum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp only [h_n_plus_one_x_lt_one, hXs, hps, mul_zero, zero_add]
    by_cases h : approximation_step_frobenius_approximation_convergence i = τ
    · subst h
      simp [single_element_indicator_function_bump_function_integral_bounds]
    · simp [single_element_indicator_function_bump_function_integral_bounds, h]
  have one_minus_eps_commutes_with_ad : ∀ c ∈ Fintype.piFinset t, prime_expansion_integral sh K0 T (F c) ≤
      weighted_integral_sum_spectral_character_approximation T (F c) * top_val T (F c) / Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) +
        R * (1 + weighted_integral_sum_spectral_character_approximation T (F c)) := by
    intro c hc
    have hmem : ∀ i, c i ∈ Finset.insertNone (S i) := fun i => by
      rw [← ht i]; exact Fintype.mem_piFinset.mp hc i
    have left_kernel_of_one_minus_eps : ∀ i ∈ Finset.univ.filter (fun i => (c i).isSome), (c i).getD 0 ∈ S i := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hi
      have h := hmem i
      rw [hs] at h ⊢
      exact Finset.some_mem_insertNone.mp h
    have h := hQ (Finset.univ.filter (fun i => (c i).isSome)) (fun i => (c i).getD 0) left_kernel_of_one_minus_eps
    have hcol : group_indexed_step_sum η φ (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => approximation_step_frobenius_approximation_convergence i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => num i)
        (fun i : (Finset.univ.filter (fun i => (c i).isSome)) => (c i).getD 0) = F c := by
      funext τ u
      rw [hF]
      unfold group_indexed_step_sum
      rw [Finset.sum_filter, Finset.sum_coe_sort (Finset.univ.filter (fun i => (c i).isSome))
        (fun i => if approximation_step_frobenius_approximation_convergence i = τ then
          stepped_function_value η (φ τ ⌊(((c i).getD 0 : ℕ) : ℝ) * η⌋₊ (num i)) ((c i).getD 0) u else 0),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hci : c i with _ | s
      · simp [h_n_plus_one_x_lt_one]
      · simp [hXs, single_element_indicator_function_bump_function_integral_bounds]
    have h_sum_bound_3 : ∑ i ∈ Finset.univ.filter (fun i => (c i).isSome), err i ((c i).getD 0) =
        ∑ i, Option.elim (c i) 0 (err i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases c i with _ | s <;> simp
    rw [hcol, h_sum_bound_3] at h
    exact h
  have h_intro_var_26 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * prime_expansion_integral sh K0 T (F c) =
      prime_expansion_integral sh K0 T M := by
    unfold prime_expansion_integral
    conv_lhs => rw [finset_sum_swap_multiplication]
    refine Finset.sum_congr rfl fun q hq => ?_
    conv_lhs => rw [finset_sum_swap_multiplication]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hd : 1 / 2 < (j : ℝ) * Real.log q :=
      nonvanishing_log_representation q (Finset.mem_filter.mp hq).2.1 j (Finset.mem_Icc.mp hj).1
    have moller_character_formula : 0 ≤ (j : ℝ) * Real.log q := by linarith
    conv_lhs => rw [finset_sum_factor_constant]
    congr 1
    conv_lhs => rw [finset_sum_swap_multiplication]
    refine Finset.sum_congr rfl fun g _ => ?_
    conv_lhs => rw [finset_sum_factor_constant]
    congr 1
    conv_lhs => rw [finset_sum_swap_multiplication]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.sum_congr rfl fun c _ => (intervalIntegral.integral_const_mul (∏ k, p k (c k)) _).symm,
      ← intervalIntegral.integral_finsetSum fun c _ => by
        obtain ⟨C, hC⟩ := h_norm_bound_9 c τ
        obtain ⟨D, hD⟩ := h_norm_bound_9 c (g ^ j * τ)
        exact (interval_integrable_shifted_product_exp_kernel_function_bounds (h_measurable_5 c τ) (h_measurable_5 c _) moller_character_formula hC hD).const_mul _]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have coordinate_satisfies_H : ∑ i, (∑ o ∈ t i, p i o * X i o τ (u - j * Real.log q)) *
        (∑ o ∈ t i, p i o * X i o (g ^ j * τ) u) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun o ho => Finset.sum_eq_zero fun o' ho' => ?_
      have h0 := h_homogeneous_in_set i o ho o' ho' _ hd τ (g ^ j * τ) u
      calc p i o * X i o τ (u - j * Real.log q) * (p i o' * X i o' (g ^ j * τ) u)
          = p i o * p i o' * (X i o τ (u - j * Real.log q) * X i o' (g ^ j * τ) u) := by ring
        _ = 0 := by rw [h0, mul_zero]
    have hz2 : ∑ i, ∑ o ∈ t i, p i o * (X i o τ (u - j * Real.log q) * X i o (g ^ j * τ) u) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun o ho => by
        rw [h_homogeneous_in_set i o ho o ho _ hd τ (g ^ j * τ) u, mul_zero]
    calc ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
          (F c τ (u - j * Real.log q) * F c (g ^ j * τ) u * Real.exp (-u))
        = (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) *
            ((∑ i, X i (c i) τ (u - j * Real.log q)) * ∑ l, X l (c l) (g ^ j * τ) u)) *
              Real.exp (-u) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [hF, hF]
          ring
      _ = M τ (u - j * Real.log q) * M (g ^ j * τ) u * Real.exp (-u) := by
          rw [pi_finset_product_of_sums_expansion t p hp1 (fun i o => X i o τ (u - j * Real.log q))
            (fun i o => X i o (g ^ j * τ) u), coordinate_satisfies_H, hz2, hM, hM]
          ring
  have h_e_le_m : ∀ c, weighted_integral_sum_spectral_character_approximation T (F c) = ∑ i, weighted_integral_sum_spectral_character_approximation T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact transform_additive_finset _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => h_witness_59 i (c i) τ)
  have h_in_z_a : ∀ c, top_val T (F c) = ∑ i, top_val T (X i (c i)) := fun c => by
    rw [show F c = fun τ u => ∑ i, X i (c i) τ u from funext fun τ => funext (hF c τ)]
    exact transform2_additive_finset _ T (fun i => X i (c i)) (fun i _ τ => hXm i (c i) τ) (fun i _ τ => h_witness_59 i (c i) τ)
  have h_meas_shifted_pair : M = fun τ u => ∑ i, ∑ o ∈ t i, p i o * X i o τ u := funext fun τ => funext (hM τ)
  have h_integral_decomp : weighted_integral_sum_spectral_character_approximation T M = ∑ i, ∑ o ∈ t i, p i o * weighted_integral_sum_spectral_character_approximation T (X i o) := by
    rw [h_meas_shifted_pair, transform_additive_finset Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => eval_option_bound i τ) (fun i _ τ => h_kappa_prop i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transform_additive_finset (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => h_poly_bound_11 i o τ)]
    exact Finset.sum_congr rfl fun o _ => scalar_mul_kernel_function_bounds_2 T (p i o) (X i o)
  have h_top_val_sum : top_val T M = ∑ i, ∑ o ∈ t i, p i o * top_val T (X i o) := by
    rw [h_meas_shifted_pair, transform2_additive_finset Finset.univ T (fun i τ u => ∑ o ∈ t i, p i o * X i o τ u)
      (fun i _ τ => eval_option_bound i τ) (fun i _ τ => h_kappa_prop i τ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [transform2_additive_finset (t i) T (fun o τ u => p i o * X i o τ u) (fun o _ τ => (hXm i o τ).const_mul _)
      (fun o _ τ => h_poly_bound_11 i o τ)]
    exact Finset.sum_congr rfl fun o _ => smul_bump_function_integral_bounds T (p i o) (X i o)
  have h_e_eq_zero : ∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k) = 1 := pi_finset_product_sums_to_one t p hp1
  have fourier_parity : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * weighted_integral_sum_spectral_character_approximation T (F c) = weighted_integral_sum_spectral_character_approximation T M := by
    simp_rw [h_e_le_m]
    rw [pi_finset_sum_linearity t p hp1 (fun i o => weighted_integral_sum_spectral_character_approximation T (X i o)), h_integral_decomp]
  have implies_euclidean_plane : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (weighted_integral_sum_spectral_character_approximation T (F c) * top_val T (F c)) =
      weighted_integral_sum_spectral_character_approximation T M * top_val T M -
        ∑ i, (∑ o ∈ t i, p i o * weighted_integral_sum_spectral_character_approximation T (X i o)) * (∑ o ∈ t i, p i o * top_val T (X i o)) +
        ∑ i, ∑ o ∈ t i, p i o * (weighted_integral_sum_spectral_character_approximation T (X i o) * top_val T (X i o)) := by
    simp_rw [h_e_le_m, h_in_z_a]
    rw [pi_finset_product_of_sums_expansion t p hp1 (fun i o => weighted_integral_sum_spectral_character_approximation T (X i o)) (fun i o => top_val T (X i o)),
      h_integral_decomp, h_top_val_sum]
  have lie_adj_intertwining : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i) =
      ∑ i, ∑ s ∈ S i, w i s * err i s := by
    rw [pi_finset_sum_linearity t p hp1 (fun i o => Option.elim o 0 (err i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht i, Finset.sum_insertNone]
    simp [hps]
  have hAB : ∀ i, 0 ≤ (∑ o ∈ t i, p i o * weighted_integral_sum_spectral_character_approximation T (X i o)) * (∑ o ∈ t i, p i o * top_val T (X i o)) := by
    intro i
    rcases le_total 0 T with hT | hT
    · exact mul_nonneg
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((sign_of_nonneg T (X i o) (h_log_height_nonneg_4 i o)).2.1 hT).1)
        (Finset.sum_nonneg fun o ho => mul_nonneg (hp0 i o ho)
          ((sign_of_nonneg T (X i o) (h_log_height_nonneg_4 i o)).2.1 hT).2)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((sign_of_nonneg T (X i o) (h_log_height_nonneg_4 i o)).2.2 hT).1)
        (Finset.sum_nonpos fun o ho => mul_nonpos_of_nonneg_of_nonpos (hp0 i o ho)
          ((sign_of_nonneg T (X i o) (h_log_height_nonneg_4 i o)).2.2 hT).2)
  have hW : ∑ i, ∑ o ∈ t i, p i o * (weighted_integral_sum_spectral_character_approximation T (X i o) * top_val T (X i o)) =
      ∑ i, ∑ s ∈ S i, w i s * (weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s) *
        top_val T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hn : X i none = fun _ _ => 0 := funext fun τ => funext (h_n_plus_one_x_lt_one i τ)
    have hs : ∀ s, X i (some s) = single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s := fun s =>
      funext fun τ => funext (hXs i s τ)
    rw [ht i, Finset.sum_insertNone, hn]
    simp [hs, hps, weighted_integral_sum_spectral_character_approximation]
  have hN : (0 : ℝ) ≤ Fintype.card G := Nat.cast_nonneg _
  have h_sum_bound_35 : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * prime_expansion_integral sh K0 T (F c) ≤
      ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (weighted_integral_sum_spectral_character_approximation T (F c) * top_val T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + weighted_integral_sum_spectral_character_approximation T (F c))) :=
    Finset.sum_le_sum fun c hc => mul_le_mul_of_nonneg_left (one_minus_eps_commutes_with_ad c hc) (hP0 c hc)
  have hsplit : ∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (weighted_integral_sum_spectral_character_approximation T (F c) * top_val T (F c) /
        Fintype.card G + ∑ i, Option.elim (c i) 0 (err i) + R * (1 + weighted_integral_sum_spectral_character_approximation T (F c))) =
      (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * (weighted_integral_sum_spectral_character_approximation T (F c) * top_val T (F c))) /
          Fintype.card G +
        (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * ∑ i, Option.elim (c i) 0 (err i)) +
        R * (∑ c ∈ Fintype.piFinset t, ∏ k, p k (c k)) +
        R * (∑ c ∈ Fintype.piFinset t, (∏ k, p k (c k)) * weighted_integral_sum_spectral_character_approximation T (F c)) := by
    rw [Finset.sum_div, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by ring
  have h_placeholder : ∑ i, ∑ s ∈ S i, w i s * (err i s +
        weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s) *
          top_val T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s) / Fintype.card G) =
      ∑ i, ∑ s ∈ S i, w i s * err i s +
        (∑ i, ∑ s ∈ S i, w i s * (weighted_integral_sum_spectral_character_approximation T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s) *
          top_val T (single_element_indicator_function_bump_function_integral_bounds η φ (approximation_step_frobenius_approximation_convergence i) (num i) s))) / Fintype.card G := by
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  have h_as_exists : 0 ≤ (∑ i, (∑ o ∈ t i, p i o * weighted_integral_sum_spectral_character_approximation T (X i o)) *
      (∑ o ∈ t i, p i o * top_val T (X i o))) / Fintype.card G :=
    div_nonneg (Finset.sum_nonneg fun i _ => hAB i) hN
  rw [h_sieve_weight_2, h_placeholder, ← h_intro_var_26]
  refine h_sum_bound_35.trans (le_of_eq_of_le hsplit ?_)
  have e : ∀ x y z n e r m : ℝ, (x - y + z) / n + e + r * 1 + r * m =
      x / n + (e + z / n) + r * (1 + m) - y / n := by
    intros; ring
  rw [h_e_eq_zero, fourier_parity, implies_euclidean_plane, lie_adj_intertwining, hW, e]
  linarith

end spectral_character_approximation.bump_function_integral_bounds
