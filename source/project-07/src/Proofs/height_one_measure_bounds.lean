module

public import Proofs.ultraproduct_height_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.height_bound_conjectures

open NumberField Height IsDedekindDomain Real Module bounded_height_framework.height_valuation_decomposition

namespace inner_product_norm

variable {L : Type} [Field L] [NumberField L]

theorem height_one_spectrum_nonneg_height_one_measure_bounds (S : Set (HeightOneSpectrum (𝓞 L))) : 0 ≤ sum_of_weights_over_set S :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

theorem height_one_measure_union_subadditive {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₁ : S₁.Finite) (h₂ : S₂.Finite) :
    sum_of_weights_over_set (S₁ ∪ S₂) ≤ sum_of_weights_over_set S₁ + sum_of_weights_over_set S₂ := by
  have h := finsum_mem_union_inter (f := local_height_weight) h₁ h₂
  have h0 := height_one_spectrum_nonneg_height_one_measure_bounds (S₁ ∩ S₂)
  unfold sum_of_weights_over_set at *
  linarith

theorem height_one_measure_subset_monotone {S₁ S₂ : Set (HeightOneSpectrum (𝓞 L))} (h₂ : S₂.Finite) (h : S₁ ⊆ S₂) :
    sum_of_weights_over_set S₁ ≤ sum_of_weights_over_set S₂ := by
  have hu := finsum_mem_union (f := local_height_weight) (Set.disjoint_sdiff_right : Disjoint S₁ (S₂ \ S₁))
    (h₂.subset h) (h₂.subset Set.sdiff_subset)
  rw [Set.union_sdiff_cancel h] at hu
  have h0 := height_one_spectrum_nonneg_height_one_measure_bounds (S₂ \ S₁)
  unfold sum_of_weights_over_set at *
  linarith

theorem height_one_measure_finset_union_subadditive {ι : Type} (s : Finset ι) (P : ι → Set (HeightOneSpectrum (𝓞 L)))
    (hP : ∀ i ∈ s, (P i).Finite) : sum_of_weights_over_set (⋃ i ∈ s, P i) ≤ ∑ i ∈ s, sum_of_weights_over_set (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sum_of_weights_over_set]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs : ∀ i ∈ s, (P i).Finite := fun i hi => hP i (Finset.mem_insert_of_mem hi)
    have hU : (⋃ i ∈ s, P i).Finite := s.finite_toSet.biUnion hs
    have h := height_one_measure_union_subadditive (hP a (Finset.mem_insert_self a s)) hU
    linarith [ih hs]

theorem nonvanishing_locus_finite (hF : finite_nonzero_valuations) {k : ℕ} (ρ : Fin (k + 1) → L) {x : L}
    (hx : prod_x_minus_elements ρ x ≠ 0) : (nonvanishing_set_of_rho ρ x).Finite := by
  have h : nonvanishing_set_of_rho ρ x = ⋃ a, {v | valuation_log_at v (x - cons_zero_extend ρ a) ≠ 0} := by
    ext v
    simp [nonvanishing_set_of_rho]
  rw [h]
  exact Set.finite_iUnion fun a => hF L _ (Finset.prod_ne_zero_iff.mp hx a (Finset.mem_univ a))

theorem vanishing_locus_finite (hF : finite_nonzero_valuations) {k : ℕ} (ρ : Fin (k + 1) → L) (hρ : good_tuple_condition_height_bound_conjectures_2 ρ) :
    (separating_valuations_height_bound_conjectures_2 ρ).Finite := by
  have h : separating_valuations_height_bound_conjectures_2 ρ ⊆ ⋃ a, ⋃ b, {v | a ≠ b ∧ valuation_log_at v (cons_zero_extend ρ a - cons_zero_extend ρ b) ≠ 0} := by
    rintro v ⟨a, b, hab, boolean_component_weight⟩
    exact Set.mem_iUnion₂.mpr ⟨a, b, hab, boolean_component_weight⟩
  refine Set.Finite.subset (Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_) h
  by_cases hab : a = b
  · simp [hab]
  · exact (hF L _ (sub_ne_zero.mpr (hρ.2.ne hab))).subset fun v boolean_component_weight => boolean_component_weight.2

theorem combined_locus_measure_bound (hF : finite_nonzero_valuations) {k n : ℕ} (ρ : Fin (k + 1) → L) (hρ : good_tuple_condition_height_bound_conjectures_2 ρ)
    {x₀ : L} (hx₀ : prod_x_minus_elements ρ x₀ ≠ 0) (x : Fin n → L) (hx : ∀ i, prod_x_minus_elements ρ (x i) ≠ 0) :
    sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ ⋃ i, nonvanishing_set_of_rho ρ (x i)) ≤ sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀) +
      ∑ i, sum_of_weights_over_set (nonvanishing_set_of_rho ρ (x i) \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀)) := by
  set S := separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀
  have hS : S.Finite := (vanishing_locus_finite hF ρ hρ).union (nonvanishing_locus_finite hF ρ hx₀)
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin n)), (nonvanishing_set_of_rho ρ (x i) \ S).Finite :=
    fun i _ => (nonvanishing_locus_finite hF ρ (hx i)).subset Set.sdiff_subset
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin n)), nonvanishing_set_of_rho ρ (x i) \ S).Finite :=
    Finset.univ.finite_toSet.biUnion hP
  have hsub : separating_valuations_height_bound_conjectures_2 ρ ∪ ⋃ i, nonvanishing_set_of_rho ρ (x i) ⊆
      S ∪ ⋃ i ∈ (Finset.univ : Finset (Fin n)), nonvanishing_set_of_rho ρ (x i) \ S := by
    rintro v (boolean_component_weight | boolean_component_weight)
    · exact Or.inl (Or.inl boolean_component_weight)
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp boolean_component_weight
      by_cases hs : v ∈ S
      · exact Or.inl hs
      · exact Or.inr (Set.mem_biUnion (x := i) (by simp) ⟨hi, hs⟩)
  have h1 := height_one_measure_subset_monotone (hS.union hU) hsub
  have h2 := height_one_measure_union_subadditive hS hU
  have h3 := height_one_measure_finset_union_subadditive Finset.univ _ hP
  linarith

theorem log_height_one_additivity {k n : ℕ} (ρ : Fin (k + 1) → L) (x : Fin n → L) :
    ∑ j, logHeight₁ (fin_sum_couple ρ x j) = ∑ j, logHeight₁ (ρ j) + ∑ i, logHeight₁ (x i) := by
  have h : k + 1 + n = k + n + 1 := by omega
  rw [← Fintype.sum_equiv (finCongr h) (fun j => logHeight₁ (fin_sum_couple ρ x (finCongr h j))) _ (fun _ => rfl),
    Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hj : (j : ℕ) ≤ k := Nat.le_of_lt_succ j.isLt
    simp [fin_sum_couple, hj]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : ¬ k + 1 + (i : ℕ) ≤ k := by omega
    simp [fin_sum_couple, hi]


theorem binomial_gcd_inequalities {N k : ℕ} (h : main_multivariable_approximation N (k + 2)) :
    ((k + 3).choose 2 : ℝ) < ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      ((k + 2).choose 2 : ℝ) ≤ ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ) ∧
      0 < ((k + 2).choose 2 : ℝ) := by
  obtain ⟨-, hμ⟩ := h
  have h1 : k + 2 - 1 = k + 1 := by omega
  rw [h1] at hμ
  have hE : (k + 3).choose 2 * 2 = (k + 3) * (k + 2) := by
    have := Nat.add_one_mul_choose_eq (k + 2) 1
    simp only [Nat.choose_one_right] at this
    linarith
  have hB : (k + 2).choose 2 * 2 = (k + 2) * (k + 1) := by
    have := Nat.add_one_mul_choose_eq (k + 1) 1
    simp only [Nat.choose_one_right] at this
    linarith
  set μ := N / Nat.gcd N (k + 2)
  have hμ1 : 1 ≤ μ := by
    rcases Nat.eq_zero_or_pos μ with h0 | h0
    · rw [h0] at hμ
      simp at hμ
    · exact h0
  have hlt : (k + 3).choose 2 < μ * (k + 2).choose 2 := by nlinarith
  have hle : (k + 2).choose 2 ≤ μ * (k + 2).choose 2 := Nat.le_mul_of_pos_left _ hμ1
  have hpos : 0 < (k + 2).choose 2 := Nat.choose_pos (by omega)
  exact ⟨by exact_mod_cast hlt, by exact_mod_cast hle, by exact_mod_cast hpos⟩

theorem average_lower_bound {n : ℕ} {s α β : ℝ} (f : Fin (n + 1) → ℝ) (h : ∀ i, s ≤ α * f i + β) :
    s ≤ α * ((∑ i, f i) / ((n : ℝ) + 1)) + β := by
  have hs : ∑ _i : Fin (n + 1), s ≤ ∑ i, (α * f i + β) := Finset.sum_le_sum fun i _ => h i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  push_cast at hs
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have he : α * ((∑ i, f i) / ((n : ℝ) + 1)) = α * (∑ i, f i) / ((n : ℝ) + 1) := by ring
  rw [he, ← sub_le_iff_le_add, le_div_iff₀ hpos]
  linarith

theorem relative_error_bound {A E B m H l δ : ℝ} (hA : 0 < A) (hBA : B ≤ A) (hl : 0 ≤ l)
    (hδ : δ = (A - E) / A) (h : A * m ≤ E * H + B * l) : m ≤ (1 - δ) * H + l := by
  have he : A * ((1 - δ) * H + l) = E * H + A * l := by
    rw [hδ]
    field_simp
    ring
  have h_degree_bound_9 := mul_le_mul_of_nonneg_right hBA hl
  exact le_of_mul_le_mul_left (by linarith) hA

theorem height_bound_cascading_inequalities {T U s cost_structure J M approx_condition_A D l e C c κ δ n₁ : ℝ} {k : ℕ} (hδ : 0 < δ)
    (hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ n₁ * δ) (hn₁ : 1 ≤ n₁) (hT : 0 ≤ T) (hl : 0 ≤ l)
    (h₁ : T ≤ U + δ / (3 * (3 * k + 4)) * J + D + e * C) (h₂ : U ≤ s + cost_structure)
    (h₃ : cost_structure ≤ (1 - δ) * T + n₁ * l) (h₄ : s ≤ |c| * (T / n₁) + |c| * e) (h₅ : J ≤ M + approx_condition_A)
    (h₆ : M ≤ 3 * (k + 1) * (T / n₁) + 3 * (k + 1) * l) (h₇ : approx_condition_A ≤ T + n₁ * l)
    (h₈ : D ≤ |κ| * (3 * k + 4) * (T / n₁) + |κ| * ((3 * k + 4) * l + e)) :
    T ≤ 3 / δ * (|c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C) := by
  have hn₀ : (0 : ℝ) < n₁ := by linarith
  have ha : n₁ * (T / n₁) = T := by field_simp
  have ha0 : 0 ≤ T / n₁ := div_nonneg hT hn₀.le
  have h_12 : T / n₁ ≤ T := div_le_self hT hn₁
  set a := T / n₁
  have hk : (0 : ℝ) < 3 * k + 4 := by positivity
  set ε := δ / (3 * (3 * k + 4)) with set_eps
  have hε : ε * (3 * k + 4) = δ / 3 := by
    rw [set_eps]
    field_simp
  have hε0 : 0 ≤ ε := by positivity
  have from_membership : (0 : ℝ) ≤ 3 * (k + 1) := by positivity
  have left_kernel_of_one_minus_eps : J ≤ (3 * k + 4) * (T + n₁ * l) := by
    have h1 : (3 * (k + 1) : ℝ) * l ≤ 3 * (k + 1) * (n₁ * l) :=
      mul_le_mul_of_nonneg_left (by nlinarith) from_membership
    have h2 : (3 * (k + 1) : ℝ) * a ≤ 3 * (k + 1) * T := mul_le_mul_of_nonneg_left h_12 from_membership
    linarith
  have t1_mul_eps_eq : ε * J ≤ δ / 3 * (T + n₁ * l) := by
    calc ε * J ≤ ε * ((3 * k + 4) * (T + n₁ * l)) := mul_le_mul_of_nonneg_left left_kernel_of_one_minus_eps hε0
      _ = ε * (3 * k + 4) * (T + n₁ * l) := by ring
      _ = δ / 3 * (T + n₁ * l) := by rw [hε]
  have hca : (|c| + |κ| * (3 * k + 4)) * a ≤ δ / 3 * T := by
    have := mul_le_mul_of_nonneg_right hn ha0
    rw [← ha]
    linarith
  have key : δ / 3 * T ≤
      |c| * e + n₁ * l + δ / 3 * (n₁ * l) + |κ| * ((3 * k + 4) * l + e) + e * C := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

end inner_product_norm


open inner_product_norm in
theorem namespace_instance_height_bound_conjectures_2 : inner_product_norm := by
  intro h_height_axiom h_one_le_mul e_le_c h_finrank_le_s hF N k e κ hN
  obtain ⟨c, hc⟩ := e_le_c k
  obtain ⟨subalgebra_le_e, hBA, hB0⟩ := binomial_gcd_inequalities hN
  set A : ℝ := ((N / Nat.gcd N (k + 2) * (k + 2).choose 2 : ℕ) : ℝ)
  have hA : 0 < A := hB0.trans_le hBA
  obtain ⟨δ, h_det_eq_7⟩ : ∃ δ : ℝ, δ = (A - ((k + 3).choose 2 : ℝ)) / A := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [h_det_eq_7]
    exact div_pos (by linarith) hA
  set n : ℕ := ⌈3 * (|c| + |κ| * (3 * k + 4)) / δ⌉₊ with h_degree_eq_5
  have hn : 3 * (|c| + |κ| * (3 * k + 4)) ≤ ((n : ℝ) + 1) * δ := by
    have h := Nat.le_ceil (3 * (|c| + |κ| * (3 * k + 4)) / δ)
    rw [← h_degree_eq_5, div_le_iff₀ hδ] at h
    nlinarith
  refine ⟨n, δ / (3 * (3 * k + 4)), by positivity, fun C => ⟨3 / δ * (|c| * e + ((n : ℝ) + 1) * (e * log 2) +
    δ / 3 * (((n : ℝ) + 1) * (e * log 2)) + |κ| * ((3 * k + 4) * (e * log 2) + e) + e * C) + e * log 2, ?_⟩⟩
  intro L _ _ hL ρ hρ x₀ x hx₀ hx log_bound
  have hfin : (finrank ℚ L : ℝ) = e := by rw [hL]
  have hl : (0 : ℝ) ≤ e * log 2 := by positivity
  set l : ℝ := e * log 2
  set T : ℝ := ∑ i, log_height_of_inverses ρ (x i) with ht_def
  have h_alg_indep_apply : ∀ i, 0 ≤ log_height_of_inverses ρ (x i) := fun i => logHeight_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ => h_alg_indep_apply i
  have omega1_relation : 0 ≤ sum_log_heights ρ := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ (ρ j)
  have h_remaining_11 : ∀ i, logHeight₁ (x i) ≤ log_height_of_inverses ρ (x i) + l ∧
      sum_log_heights ρ ≤ 3 * (k + 1) * (log_height_of_inverses ρ (x i) + l) := by
    intro i
    have h := h_height_axiom L k ρ (x i) hρ (hx i).1
    rw [hfin] at h
    exact h
  have third_component_3 : ∀ i, sum_of_weights_over_set (nonvanishing_set_of_rho ρ (x i) \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀)) ≤
      (1 - δ) * log_height_of_inverses ρ (x i) + l := by
    intro i
    obtain ⟨z, hz⟩ := (hx i).2.1
    have h := h_one_le_mul L N k ρ (x i) x₀ z hρ (hx i).1 hx₀ hz
    rw [hfin] at h
    exact relative_error_bound hA hBA hl h_det_eq_7 h
  have h₃ : ∑ i, sum_of_weights_over_set (nonvanishing_set_of_rho ρ (x i) \ (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀)) ≤ (1 - δ) * T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, ((1 - δ) * log_height_of_inverses ρ (x i) + l) := Finset.sum_le_sum fun i _ => third_component_3 i
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ht_def]
        simp
  have h₄ : sum_of_weights_over_set (separating_valuations_height_bound_conjectures_2 ρ ∪ nonvanishing_set_of_rho ρ x₀) ≤ |c| * (T / ((n : ℝ) + 1)) + |c| * e := by
    refine average_lower_bound (fun i => log_height_of_inverses ρ (x i)) fun i => ?_
    have h := hc L ρ (x i) x₀ hρ (hx i).1 hx₀ (hx i).2.2.1
    rw [hfin] at h
    have kernel_nonzero : 0 ≤ log_height_of_inverses ρ (x i) + e := add_nonneg (h_alg_indep_apply i) (Nat.cast_nonneg e)
    have := mul_le_mul_of_nonneg_right (le_abs_self c) kernel_nonzero
    linarith
  have h₈ : log |(discr L : ℝ)| ≤ |κ| * (3 * k + 4) * (T / ((n : ℝ) + 1)) + |κ| * ((3 * k + 4) * l + e) := by
    refine average_lower_bound (fun i => log_height_of_inverses ρ (x i)) fun i => ?_
    have h := (hx i).2.2.2
    obtain ⟨h1, h2⟩ := h_remaining_11 i
    have kernel_nonzero : 0 ≤ logHeight₁ (x i) + sum_log_heights ρ + e := by positivity
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self κ) kernel_nonzero
    have h4 : logHeight₁ (x i) + sum_log_heights ρ + e ≤ (3 * k + 4) * log_height_of_inverses ρ (x i) + ((3 * k + 4) * l + e) := by
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (abs_nonneg κ)
    linarith
  have h₆ : sum_log_heights ρ ≤ 3 * (k + 1) * (T / ((n : ℝ) + 1)) + 3 * (k + 1) * l := by
    refine average_lower_bound (fun i => log_height_of_inverses ρ (x i)) fun i => ?_
    linarith [(h_remaining_11 i).2]
  have h₇ : ∑ i, logHeight₁ (x i) ≤ T + ((n : ℝ) + 1) * l := by
    calc _ ≤ ∑ i, (log_height_of_inverses ρ (x i) + l) := Finset.sum_le_sum fun i _ => (h_remaining_11 i).1
      _ = _ := by
        rw [Finset.sum_add_distrib, ← ht_def]
        simp
  have h₅ : logHeight (fin_sum_couple ρ x) ≤ sum_log_heights ρ + ∑ i, logHeight₁ (x i) := by
    have h0 : fin_sum_couple ρ x 0 = 1 := by simpa [fin_sum_couple] using hρ.1
    have h := h_finrank_le_s L (fin_sum_couple ρ x) h0
    rw [log_height_one_additivity] at h
    exact h
  have h₂ := combined_locus_measure_bound hF ρ hρ hx₀ x fun i => (hx i).1
  have hbound := height_bound_cascading_inequalities hδ hn (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) hT hl log_bound h₂ h₃ h₄ h₅ h₆
    h₇ h₈
  have hx0 : log_height_of_inverses ρ (x 0) ≤ T := Finset.single_le_sum (fun i _ => h_alg_indep_apply i) (Finset.mem_univ 0)
  linarith [(h_remaining_11 0).1]

end bounded_height_framework.height_bound_conjectures
