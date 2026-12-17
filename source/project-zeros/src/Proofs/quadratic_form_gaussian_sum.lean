module
public import Proofs.taylor_expansion_coefficients

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace spectral_character_approximation.Filter.fiber_chart_growth

def saturation_connectedness_transfer (r κ : ℕ) (y : Fin κ → Fin (r + 1) → ℝ) : ℝ := ∑ k, quadratic_form_eval_sieve_constructions r (y k)

theorem quadratic_form_expansion_gaussian_sum_quadratic_forms (r κ : ℕ) (v : Fin 3) (y : Fin κ → Fin (r + 1) → ℝ) :
    saturation_connectedness_transfer r κ y = ∑ k, ∑ l, ((scaled_power_matrix r v)⁻¹ *ᵥ y k) l ^ 2 :=
  Finset.sum_congr rfl fun k _ => (inverse_transformed_norm_equals r v (y k)).symm

theorem quadratic_form_nonneg_gaussian_sum_quadratic_forms (r κ : ℕ) (y : Fin κ → Fin (r + 1) → ℝ) : 0 ≤ saturation_connectedness_transfer r κ y := by
  rw [quadratic_form_expansion_gaussian_sum_quadratic_forms r κ 0]
  exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _

theorem quadratic_form_cross_term_gaussian_sum_quadratic_forms (r κ : ℕ) (y u : Fin κ → Fin (r + 1) → ℝ) :
    ∃ X : ℝ, X ^ 2 ≤ saturation_connectedness_transfer r κ y * saturation_connectedness_transfer r κ u ∧ saturation_connectedness_transfer r κ (y + u) = saturation_connectedness_transfer r κ y + 2 * X + saturation_connectedness_transfer r κ u := by
  let g : Fin κ × Fin (r + 1) → ℝ := fun p => ((scaled_power_matrix r 0)⁻¹ *ᵥ y p.1) p.2
  let h : Fin κ × Fin (r + 1) → ℝ := fun p => ((scaled_power_matrix r 0)⁻¹ *ᵥ u p.1) p.2
  have hy : saturation_connectedness_transfer r κ y = ∑ p, g p ^ 2 := by rw [quadratic_form_expansion_gaussian_sum_quadratic_forms r κ 0, Fintype.sum_prod_type]
  have hu : saturation_connectedness_transfer r κ u = ∑ p, h p ^ 2 := by rw [quadratic_form_expansion_gaussian_sum_quadratic_forms r κ 0, Fintype.sum_prod_type]
  have h_y_le_u_sq : saturation_connectedness_transfer r κ (y + u) = ∑ p, (g p + h p) ^ 2 := by
    rw [quadratic_form_expansion_gaussian_sum_quadratic_forms r κ 0, Fintype.sum_prod_type]
    simp [g, h, Matrix.mulVec_add]
  refine ⟨∑ p, g p * h p, ?_, ?_⟩
  · rw [hy, hu]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · rw [h_y_le_u_sq, hy, hu, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring

theorem quadratic_form_scalar_mul_gaussian_sum_quadratic_forms (r κ : ℕ) (c : ℝ) (y : Fin κ → Fin (r + 1) → ℝ) :
    saturation_connectedness_transfer r κ (c • y) = c ^ 2 * saturation_connectedness_transfer r κ y := by
  rw [quadratic_form_expansion_gaussian_sum_quadratic_forms r κ 0, quadratic_form_expansion_gaussian_sum_quadratic_forms r κ 0, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul]
  ring

theorem exists_nonempty_subset_avg_bound {α : Type*} (U : Finset α) (q : α → ℝ) (M : ℕ) (hM : 0 < M)
    (zero_character_bounded_denominator : ∀ a ∈ U, 0 ≤ q a) (q_in_span : ∀ a ∈ U, q a < M) (hW : 0 < ∑ a ∈ U, Real.exp (-q a)) :
    ∃ E ⊆ U, E.Nonempty ∧ (∑ a ∈ E, q a) / E.card ≤
      Real.log E.card - Real.log (∑ a ∈ U, Real.exp (-q a)) + Real.log M + 1 := by
  classical
  set W := ∑ a ∈ U, Real.exp (-q a) with h_span
  have m_pos_2 : (0 : ℝ) < M := by exact_mod_cast hM
  have hmaps : ∀ a ∈ U, ⌊q a⌋₊ ∈ Finset.range M := by
    intro a ha
    rw [Finset.mem_range]
    exact (Nat.floor_lt (zero_character_bounded_denominator a ha)).2 (q_in_span a ha)
  have hsplit : ∑ j ∈ Finset.range M, ∑ a ∈ U with ⌊q a⌋₊ = j, Real.exp (-q a) = W :=
    Finset.sum_fiberwise_of_maps_to hmaps _
  obtain ⟨j, -, h_degree_bound_2⟩ : ∃ j ∈ Finset.range M,
      W / M ≤ ∑ a ∈ U with ⌊q a⌋₊ = j, Real.exp (-q a) := by
    apply Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 hM.ne')
    rw [hsplit, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have : (M : ℝ) * (W / M) = W := by field_simp
    exact this.le
  set E := U.filter (fun a => ⌊q a⌋₊ = j) with hE
  have hbound : ∑ a ∈ E, Real.exp (-q a) ≤ E.card * Real.exp (-(j : ℝ)) := by
    have hle : ∀ a ∈ E, Real.exp (-q a) ≤ Real.exp (-(j : ℝ)) := by
      intro a ha
      rw [hE, Finset.mem_filter] at ha
      apply Real.exp_le_exp.2
      have := Nat.floor_le (zero_character_bounded_denominator a ha.1)
      rw [ha.2] at this
      linarith
    calc ∑ a ∈ E, Real.exp (-q a) ≤ ∑ a ∈ E, Real.exp (-(j : ℝ)) := Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpos : 0 < W / M := div_pos hW m_pos_2
  have hcard : (0 : ℝ) < E.card := by
    by_contra hc
    push_neg at hc
    have h0 : (E.card : ℝ) * Real.exp (-(j : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hc (Real.exp_pos _).le
    linarith
  have kernel_nonzero_2 : E.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast hcard
  refine ⟨E, Finset.filter_subset _ _, kernel_nonzero_2, ?_⟩
  have nonvanishing_log_representation : Real.log W - Real.log M ≤ Real.log E.card - j := by
    have h1 : Real.log (W / M) ≤ Real.log (E.card * Real.exp (-(j : ℝ))) :=
      Real.log_le_log hpos (h_degree_bound_2.trans hbound)
    rw [Real.log_div hW.ne' m_pos_2.ne', Real.log_mul hcard.ne' (Real.exp_pos _).ne',
      Real.log_exp] at h1
    linarith
  have h_sieve_weight_2 : (∑ a ∈ E, q a) / E.card ≤ j + 1 := by
    rw [div_le_iff₀ hcard]
    have hle : ∀ a ∈ E, q a ≤ j + 1 := by
      intro a ha
      rw [hE, Finset.mem_filter] at ha
      have := Nat.lt_floor_add_one (q a)
      rw [ha.2] at this
      linarith
    calc ∑ a ∈ E, q a ≤ ∑ a ∈ E, ((j : ℝ) + 1) := Finset.sum_le_sum hle
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  linarith

theorem double_sum_reindexing_gaussian_sum_quadratic_forms (F : ℕ → ℝ) (r : ℕ) :
    ∑ i ∈ Finset.range r, ∑ n ∈ Finset.range (i + 1), F n =
      ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) * F n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ (fun i => ∑ n ∈ Finset.range (i + 1), F n) r, ih,
      Finset.sum_range_succ (fun n => (((r + 1 : ℕ) : ℝ) - n) * F n) (r + 1)]
    have h : ∑ n ∈ Finset.range (r + 1), (((r + 1 : ℕ) : ℝ) - n) * F n =
        ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) * F n + ∑ n ∈ Finset.range (r + 1), F n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by push_cast; ring
    rw [h]
    push_cast
    ring

theorem sum_split_none_some (r : ℕ) (f : Fin (r + 1) → ℝ) :
    ∑ i : Fin r, ∑ m : Fin ((i : ℕ) + 1), f (Fin.castLE (Nat.succ_le_succ i.2.le) m) =
      ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * f l := by
  let F : ℕ → ℝ := fun n => if h : n < r + 1 then f ⟨n, h⟩ else 0
  have h1 : ∀ i : Fin r, ∑ m : Fin ((i : ℕ) + 1), f (Fin.castLE (Nat.succ_le_succ i.2.le) m) =
      ∑ n ∈ Finset.range ((i : ℕ) + 1), F n := by
    intro i
    rw [← Fin.sum_univ_eq_sum_range F]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hm : (m : ℕ) < r + 1 := by have := m.2; have := i.2; omega
    show _ = (if h : (m : ℕ) < r + 1 then f ⟨m, h⟩ else 0)
    rw [dif_pos hm]
    rfl
  have h2 : ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) * f l =
      ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) * F n := by
    rw [← Fin.sum_univ_eq_sum_range (fun n => ((r : ℝ) - n) * F n)]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ * (if h : (l : ℕ) < r + 1 then f ⟨l, h⟩ else 0)
    rw [dif_pos l.2]
  rw [Finset.sum_congr rfl fun i _ => h1 i, h2, ← double_sum_reindexing_gaussian_sum_quadratic_forms F r]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ n ∈ Finset.range (i + 1), F n) r

theorem arithmetic_series_shifted (r : ℕ) : ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) = r * (r + 1) / 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have h : ∑ n ∈ Finset.range (r + 1), (((r + 1 : ℕ) : ℝ) - n) =
        ∑ n ∈ Finset.range (r + 1), ((r : ℝ) - n) + (r + 1) := by
      have e : ∀ n ∈ Finset.range (r + 1), (((r + 1 : ℕ) : ℝ) - n) = ((r : ℝ) - n) + 1 :=
        fun n _ => by push_cast; ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib]
      simp
    rw [h, ih]
    push_cast
    ring

theorem arithmetic_series_sum (r : ℕ) :
    ∑ l : Fin (r + 1), ((r : ℝ) - ((l : ℕ) : ℝ)) = r * (r + 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun n => (r : ℝ) - n) (r + 1)]
  exact arithmetic_series_shifted r

theorem sum_equals_two : ∑ v, complement_weight v = 2 := by
  norm_num [complement_weight, A, Fin.sum_univ_three]

theorem pos_determinant_log_sum (v : Fin 3) : 0 < complement_weight v := by
  fin_cases v <;> norm_num [complement_weight, A]

end spectral_character_approximation.Filter.fiber_chart_growth
