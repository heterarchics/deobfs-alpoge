module

public import Proofs.nonarchimedean_height_roots

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial bounded_height_framework_2.One

namespace group_three_implication

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem preserves_monic_degree [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic) (hd : g.natDegree = n + 1) :
    (normalized_derivative_hensel_lift_main_2 n g).Monic ∧ (normalized_derivative_hensel_lift_main_2 n g).natDegree = n := by
  have hc : ∀ m, (normalized_derivative_hensel_lift_main_2 n g).coeff m = ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
    intro m
    rw [normalized_derivative_hensel_lift_main_2, coeff_smul, coeff_derivative]
  have hlead : g.coeff (n + 1) = 1 := hd ▸ hg.coeff_natDegree
  have hn : (normalized_derivative_hensel_lift_main_2 n g).coeff n = 1 := by
    rw [hc, hlead, one_mul, Algebra.smul_def]
    have h : ((n : R) + 1) = algebraMap ℚ R (n + 1) := by simp
    rw [h, ← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  have hle : (normalized_derivative_hensel_lift_main_2 n g).natDegree ≤ n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [hc, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, smul_zero]
  have total_coeff_degree : (normalized_derivative_hensel_lift_main_2 n g).natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hn]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, total_coeff_degree, hn], total_coeff_degree⟩

theorem scaled_poly_monic_degree [Nontrivial R] (n k : ℕ) (g : R[X]) :
    (hasse_charpoly n k g).Monic ∧ (hasse_charpoly n k g).natDegree = n := by
  refine ⟨Matrix.charpoly_monic _, ?_⟩
  rw [hasse_charpoly, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

theorem coeff_in_roots_set {m k : ℕ} (g : R[X]) (hk : k < m) : g.coeff k ∈ hasse_derivative_list m g := by
  cases m with
  | zero => omega
  | succ m =>
    simp only [hasse_derivative_list, List.mem_append, List.mem_map, List.mem_range]
    exact Or.inl (Or.inl ⟨k, hk, rfl⟩)

theorem roots_set_subset_succ {n : ℕ} {g : R[X]} {s : R} (hs : s ∈ hasse_derivative_list n (normalized_derivative_hensel_lift_main_2 n g)) :
    s ∈ hasse_derivative_list (n + 1) g := by
  simp only [hasse_derivative_list, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem scaled_roots_set_subset_succ {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ hasse_derivative_list n (hasse_charpoly n k g)) : s ∈ hasse_derivative_list (n + 1) g := by
  simp only [hasse_derivative_list, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem coeff_zero_implies_zero_char_zero [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic) (hd : P.natDegree = m)
    (h : ∀ s ∈ hasse_derivative_list m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_in_roots_set P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_one_eq_coeff_zero_times {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * logarithmic_derivative_coeff s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [logarithmic_derivative_coeff]
    field_simp

theorem eval_commutes_with_constant_coeff_monic_derivative_roots_set (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) = PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, eval_map,
    eval₂_at_apply]

theorem derivative_eval_one_sum_hasse_deriv_coeff_bounds (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem abs_val_sum_bound_matrix_determinant_height_bounds (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ) (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem factorial_abs_value_one_nonarch (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ} (h_half_dim : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_half_dim
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k => IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end group_three_implication

theorem main_result_176 : group_three_implication := by
  intro hCB h_subset_closure_2 h_bilinear_action h_n_ne_zero_2 h_intro_15 L _ _ _ w d n hnd hna bilinear_form_action_on_basis hB g hg total_coeff_degree hS x hx hx0
  have h_half_dim := group_three_implication.preserves_monic_degree hg total_coeff_degree
  have h_poly_condition : good_polynomial_condition_nonarchimedean_height_main w n (normalized_derivative_hensel_lift_main_2 n g) :=
    fun s hs => hS s (group_three_implication.roots_set_subset_succ hs)
  have hunit : ∀ s ∈ hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := total_coeff_degree ▸ hg.coeff_natDegree
  have coeff_ne_zero_2 : PowerSeries.coeff 0 x ≠ 0 :=
    h_subset_closure_2 L g x hg (group_three_implication.coeff_zero_implies_zero_char_zero hg total_coeff_degree hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, box_extension_bound, hc, h_s_c_ne_zero⟩ := h_intro_15 L w n g x hg total_coeff_degree hunit hx
  have h_val_lt_one_2 : w (logarithmic_derivative_coeff a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, logarithmic_derivative_coeff]
    · exact hB _ h_half_dim.1 h_half_dim.2 h_poly_condition a (ha.resolve_left ha0) ha0
  have imaginary_part_inequality : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * logarithmic_derivative_coeff a := by
    refine group_three_implication.coeff_one_eq_coeff_zero_times fun h0 => ?_
    by_contra ha0
    exact h_subset_closure_2 L _ a h_half_dim.1 (group_three_implication.coeff_zero_implies_zero_char_zero h_half_dim.1 h_half_dim.2 fun s hs => (h_poly_condition s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy box_extension_bound
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact h_val_lt_one_2
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (logarithmic_derivative_coeff ((hasseDeriv k g).eval a)) ≤ 1 := by
    intro k hk
    rw [Finset.mem_range] at hk
    by_cases main_result_q_submodule_and_formal_series : k = n + 1
    · subst main_result_q_submodule_and_formal_series
      have h1 : hasseDeriv (n + 1) g = 1 := by
        ext m
        rw [hasseDeriv_coeff, coeff_one]
        rcases Nat.eq_zero_or_pos m with rfl | hm
        · simp [hlead]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          simp [hm.ne']
      rw [h1, eval_one]
      simp [logarithmic_derivative_coeff]
    have hk' : k ≤ n := by omega
    by_cases h_pair_elim : (hasseDeriv k g).eval a = 0
    · rw [h_pair_elim]
      simp [logarithmic_derivative_coeff]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (group_three_implication.coeff_in_roots_set g (by omega))).2
    · have homogeneous_component_mul_of_homogeneous := group_three_implication.scaled_poly_monic_degree n k g
      exact hB _ homogeneous_component_mul_of_homogeneous.1 homogeneous_component_mul_of_homogeneous.2 (fun s hs => hS s (group_three_implication.scaled_roots_set_subset_succ hk' hs)) _
        (h_s_c_ne_zero ha0 k hk') h_pair_elim
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have aeval_homogeneous_scaling_independence_valuation : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [group_three_implication.eval_commutes_with_constant_coeff_monic_derivative_roots_set, hx, map_zero]
  have kernel_nonzero : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨wronskian_valuation_bounds, h_log_height_bound_17, h_form_cond, h_integrable_10, h_continuous_on_5⟩ := h_n_ne_zero_2 L w (g.map PowerSeries.constantCoeff) _ _ aeval_homogeneous_scaling_independence_valuation kernel_nonzero
    fun b hb => by rw [hsub]; exact box_extension_bound b hb
  rw [hsub] at wronskian_valuation_bounds h_log_height_bound_17 h_integrable_10 h_continuous_on_5
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k = G.coeff k := by
    intro k
    rw [h_continuous_on_5, hasseDeriv_map, group_three_implication.eval_commutes_with_constant_coeff_monic_derivative_roots_set]
  have find_spec_prop : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [h_log_height_bound_17]
    exact mul_ne_zero hy0 h_form_cond
  have hfac : w ((n + 1).factorial : L) = 1 := group_three_implication.factorial_abs_value_one_nonarch w hna hnd bilinear_form_action_on_basis
  have h_fixed_point_2 : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k find_spec_prop wronskian_valuation_bounds h_integrable_10).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := h_bilinear_action L g a y hx hy0 hc
  rw [total_coeff_degree] at hT
  simp only [hz] at hT
  rw [← group_three_implication.derivative_eval_one_sum_hasse_deriv_coeff_bounds G (n + 1) find_spec_prop] at hT
  have h_im_le_flatness : w (logarithmic_derivative_coeff y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * logarithmic_derivative_coeff y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine group_three_implication.abs_val_sum_bound_matrix_determinant_height_bounds w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (logarithmic_derivative_coeff ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (h_fixed_point_2 k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * logarithmic_derivative_coeff y := group_three_implication.coeff_one_eq_coeff_zero_times fun h => absurd h hy0
  have rank_subset_le : logarithmic_derivative_coeff (a + y) =
      (PowerSeries.coeff 0 a * logarithmic_derivative_coeff a + PowerSeries.coeff 0 y * logarithmic_derivative_coeff y) / PowerSeries.coeff 0 (a + y) := by
    rw [logarithmic_derivative_coeff, map_add, imaginary_part_inequality, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos coeff_ne_zero_2
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [rank_subset_le, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa h_val_lt_one_2 (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy h_im_le_flatness (w.nonneg _) hxpos.le).trans (mul_one _).le

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
