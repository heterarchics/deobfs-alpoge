module

public import Proofs.embedding_scheme_construction

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
open embedding_scheme_construction
variable {ρ κ ρ' κ' : Type} {F : Flat} {I : Finset Nat_index_type} {E : Finset ℝ}

theorem add_preserves_property_q [DecidableEq ρ] [DecidableEq ρ'] {Q : path_x Nat_index_type → Prop} {s : zeta_measure_structure Nat_index_type ρ κ}
    {s' : zeta_measure_structure Nat_index_type ρ' κ'} (hs : s.is_basis_x Q) (hs' : s'.is_basis_x Q) : (s.height_sum_le_bounded_arithmetic_instances_3 s').is_basis_x Q := by
  refine ⟨Sum.rec hs.1 hs'.1, ?_⟩
  rintro (j | j)
  · obtain ⟨i, hi⟩ := hs.2 j
    exact ⟨.inl i, by rintro (j' | j') <;> simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, hi]⟩
  · obtain ⟨i, hi⟩ := hs'.2 j
    exact ⟨.inr i, by rintro (j' | j') <;> simp [zeta_measure_structure.height_sum_le_bounded_arithmetic_instances_3, zeta_measure_structure.extract_fin_option, hi]⟩

theorem positive_exponents_under_Q [DecidableEq ρ] [Nonempty ρ] {s : zeta_measure_structure Nat_index_type ρ κ} (hs : s.is_basis_x (modular_action_structure I E)) :
    ∀ e ∈ E, 0 < e :=
  (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1

theorem tends_zero : Tendsto (fun p : ℕ × ℕ => log_ratio_expr p.2) seq_elem (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2))
  simpa [log_ratio_expr, Function.comp_def] using
    h.sqrt.comp (tendsto_atTop.2 fun j => (eventually_pos_and_large j).mono fun p hp => hp.2)

theorem fst_tendsto_atTop : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) seq_elem atTop :=
  tendsto_natCast_atTop_atTop.comp <| tendsto_atTop.2 fun b =>
    eventually_curry_iff.2 <|
      (eventually_ge_atTop b).mono fun _ h => Eventually.of_forall fun _ => h

theorem tendsto_ineq_with_error_terms {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilter_on_pairs (𝓝 a))
    (hg : Tendsto g ultrafilter_on_pairs (𝓝 b)) (K K' : ℝ)
    (h : ∀ᶠ p in seq_elem, f p ≤ g p + K * log_ratio_expr p.2 + K' / p.1) : a ≤ b := by
  have hle : (ultrafilter_on_pairs : Filter (ℕ × ℕ)) ≤ seq_elem := Ultrafilter.of_le seq_elem
  have h1 := (hg.add ((tends_zero.const_mul K).mono_left hle)).add
    ((tendsto_const_nhds (x := K')).div_atTop fst_tendsto_atTop |>.mono_left hle)
  simp only [mul_zero, add_zero] at h1
  exact le_of_tendsto_of_tendsto hf h1 (hle h)

theorem tendsto_eq_of_eventually_eq {f g : ℕ × ℕ → ℝ} {a b : ℝ} (hf : Tendsto f ultrafilter_on_pairs (𝓝 a))
    (hg : Tendsto g ultrafilter_on_pairs (𝓝 b)) (h : ∀ᶠ p in seq_elem, f p = g p) : a = b :=
  tendsto_nhds_unique_of_eventuallyEq hf hg (Ultrafilter.of_le seq_elem h)

variable (Φ : approximation_structure_indexed_norm_entropy_fiber F I E)

theorem g_equals_G_on_univ {p : ℕ × ℕ} (hp : 0 < p.1) : (Φ.Φ p).g univ = (Φ.Φ p).G := by
  have : Nonempty (univ : Finset (bool_or_finset_sum E)) := ⟨⟨.inl false, mem_univ _⟩⟩
  rw [Φ.E_g_eq_algebraMap, Flat.flat_mean_sup_projection_equals_g, Φ.G_quadratic_expansion p hp, eq_range, eq_range]
  congr 1
  ext
  simp

theorem G_bounded_by_first_coord_plus_linear (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, 0 < p.1 → p.1 ≤ (Φ.Φ p).G ∧ (Φ.Φ p).G ≤ p.1 + K * log_ratio_expr p.2 := by
  obtain ⟨K, hK⟩ := flat_approximation_bound_indexed_norm_entropy_fiber_3 hE
  exact ⟨K, fun p hp => by rw [Φ.G_quadratic_expansion p hp]; exact hK p.2 p.1 (Nat.cast_nonneg _)⟩

theorem g_on_edge_set_bounded_linearly (hE : ∀ e ∈ E, 0 < e) :
    ∃ K : ℝ, ∀ p : ℕ × ℕ, (Φ.Φ p).g (lift_to_extended_index E) ≤ K * log_ratio_expr p.2 := by
  obtain ⟨n, e, he⟩ := nonempty_lift_structure hE
  refine ⟨e (Fin.last n), fun p => ?_⟩
  have : Nonempty (lift_to_extended_index E) := ⟨⟨_, false_in_complement_finset⟩⟩
  rw [Φ.E_g_eq_algebraMap, Flat.flat_mean_sup_projection_equals_g]
  exact sup_of_full_set_bound hE p.2 (he.s_nonneg _) he.sorted_enumeration_le_last

private theorem exp_ratio_upper_bound {G L K b t c : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (ht : |t| ≤ K) :
    Real.exp ((t / b + L * (Real.log b + c)) / G) ≤
      Real.exp (L * c / G) * (b + t / G + K ^ 2 / (G * L)) := by
  have h_min_spec : 0 < G := hL.trans_le hG
  have corollary_Q : 0 < b := one_pos.trans_le hb
  set x := t / b / G with hx
  have h1 : |x| ≤ 1 := by
    rw [hx, abs_div, abs_div, abs_of_pos corollary_Q, abs_of_pos h_min_spec, div_div, div_le_one (by positivity)]
    nlinarith
  have nonvanishing_log_representation : Real.exp (L * Real.log b / G) ≤ b := by
    rw [← Real.exp_log corollary_Q, Real.exp_le_exp, Real.exp_log corollary_Q, div_le_iff₀ h_min_spec]
    nlinarith [Real.log_nonneg hb]
  have hx2 : b * x ^ 2 ≤ K ^ 2 / (G * L) := by
    rw [hx, div_div, div_pow, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2)
      (mul_le_mul_of_nonneg_left (hG.trans (le_mul_of_one_le_left h_min_spec.le hb)) (mul_pos corollary_Q h_min_spec).le)
      (by positivity) (sq_nonneg K)]
  rw [show (t / b + L * (Real.log b + c)) / G = L * c / G + (L * Real.log b / G + x) by
    rw [hx]; ring, Real.exp_add, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  calc _ ≤ b * (1 + x + x ^ 2) := mul_le_mul nonvanishing_log_representation
        (by linarith [(abs_le.1 (Real.abs_exp_sub_one_sub_id_le h1)).2])
        (Real.exp_pos _).le corollary_Q.le
    _ = b + t / G + b * x ^ 2 := by rw [hx]; field_simp
    _ ≤ _ := by linarith

theorem exp_sum_lower_bound {G L K b b' t t' c a : ℝ} (hL : 0 < L) (hG : L ≤ G) (hK : K ≤ L) (hb : 1 ≤ b)
    (hb' : 1 ≤ b') (ht : |t| ≤ K) (ht' : |t'| ≤ K)
    (h : Real.exp (a / G) ≤ Real.exp ((t / b + L * (Real.log b + c)) / G) +
      Real.exp ((t' / b' + L * (Real.log b' + c)) / G)) :
    (b + b') * (a - L * (Real.log (b + b') + c)) ≤
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L := by
  have h_min_spec : 0 < G := hL.trans_le hG
  have hB : 0 < b + b' := by linarith
  set y := a / G - L * c / G - Real.log (b + b') with hy
  have h3 : Real.exp (a / G) = Real.exp (L * c / G) * ((b + b') * Real.exp y) := by
    rw [hy, Real.exp_sub, Real.exp_sub, Real.exp_log hB]
    field_simp
  have h5 : (b + b') * (y + 1) ≤ (b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) := by
    refine le_of_mul_le_mul_left ?_ (Real.exp_pos (L * c / G))
    calc _ ≤ Real.exp (a / G) := h3 ▸ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.add_one_le_exp y) hB.le) (Real.exp_pos _).le
      _ ≤ _ := h.trans (add_le_add (exp_ratio_upper_bound hL hG hK hb ht) (exp_ratio_upper_bound hL hG hK hb' ht'))
      _ = _ := by ring
  have reduction_coordinate_height_dichotomy := mul_nonneg h_min_spec.le (sub_nonneg.2 h5)
  have h7 : G * ((b + b') + (t + t') / G + 2 * K ^ 2 / (G * L) - (b + b') * (y + 1)) =
      t + t' + (b + b') * Real.log (b + b') * (G - L) + 2 * K ^ 2 / L -
        (b + b') * (a - L * (Real.log (b + b') + c)) := by
    rw [hy]; field_simp; ring
  linarith

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.height_pairing_valuation_bounds
