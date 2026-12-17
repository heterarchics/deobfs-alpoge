import Proofs.poly_derivative_roots

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial bounded_height_framework.One

namespace monic_derivative_roots_set

section Ring
variable {R : Type} [CommRing R] [Algebra ℚ R]

theorem aux_poly_monic_degree [Nontrivial R] {n : ℕ} {g : R[X]} (hg : g.Monic)
    (hd : g.natDegree = n + 1) :
    (normalized_derivative_hensel_lift_main_2 n g).Monic ∧ (normalized_derivative_hensel_lift_main_2 n g).natDegree = n := by
  have hc : ∀ m, (normalized_derivative_hensel_lift_main_2 n g).coeff m =
      ((n + 1 : ℚ)⁻¹) • (g.coeff (m + 1) * ((m : R) + 1)) := by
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

theorem root_set_monotone {n : ℕ} {g : R[X]} {s : R}
    (hs : s ∈ hasse_derivative_list n (normalized_derivative_hensel_lift_main_2 n g)) :
    s ∈ hasse_derivative_list (n + 1) g := by
  simp only [hasse_derivative_list, List.mem_append]
  exact Or.inl (Or.inr hs)

theorem scaled_roots_set_subset_succ {n k : ℕ} {g : R[X]} {s : R} (hk : k ≤ n)
    (hs : s ∈ hasse_derivative_list n (hasse_charpoly n k g)) : s ∈ hasse_derivative_list (n + 1) g := by
  simp only [hasse_derivative_list, List.mem_append, List.mem_flatMap, List.mem_range]
  exact Or.inr ⟨k, by omega, hs⟩

end Ring

variable {L : Type} [Field L]

theorem monic_coeff_zero_imp_zero [CharZero L] {m : ℕ} {P : (PowerSeries L)[X]} (hP : P.Monic)
    (hd : P.natDegree = m)
    (h : ∀ s ∈ hasse_derivative_list m P, PowerSeries.coeff 0 s = 0 → s = 0) (k : ℕ) :
    PowerSeries.coeff 0 (P.coeff k) = 0 → P.coeff k = 0 := by
  intro h0
  rcases lt_trichotomy k m with hk | rfl | hk
  · exact h _ (coeff_in_roots_set P hk) h0
  · rw [← hd, hP.coeff_natDegree] at h0
    simp at h0
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem coeff_one_eq_coeff_zero_times {s : PowerSeries L} (h : PowerSeries.coeff 0 s = 0 → s = 0) :
    PowerSeries.coeff 1 s = PowerSeries.coeff 0 s * power_series_log_derivative_at_zero s := by
  by_cases h0 : PowerSeries.coeff 0 s = 0
  · simp [h h0]
  · rw [power_series_log_derivative_at_zero]
    field_simp

theorem constant_coeff_eval_commutes_monic_derivative_roots_set (p : (PowerSeries L)[X]) (s : PowerSeries L) :
    (p.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 s) =
        PowerSeries.coeff 0 (p.eval s) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval_map,
    eval₂_at_apply]

theorem derivative_eval_one_formula (G : L[X]) (N : ℕ) (hG : G.natDegree ≤ N) :
    (derivative G).eval 1 = ∑ k ∈ Finset.range (N + 1), (k : L) * G.coeff k := by
  rw [derivative_eval, sum_over_range' G (fun m => by simp) (N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]

theorem nonarchimedean_abs_value_finite_sum_bound (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) (s : Finset ℕ)
    (f : ℕ → L) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∈ s, w (f i) ≤ B) : w (∑ i ∈ s, f i) ≤ B := by
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hna _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem nonarchimedean_factorial_norm_one (w : AbsoluteValue L ℝ) (hna : IsNonarchimedean w) {m d : ℕ}
    (h_half_dim : m ≤ d)
    (hd : w (d.factorial : L) = 1) : w (m.factorial : L) = 1 := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h_half_dim
  have h1 : ∀ k : ℕ, w (k : L) ≤ 1 := fun k =>
      IsNonarchimedean.apply_natCast_le_one (by simp) (by simp) hna
  have h2 : w (d.factorial : L) = w (m.factorial : L) * w (c : L) := by
    rw [hc, Nat.cast_mul, map_mul]
  refine le_antisymm (h1 _) ?_
  nlinarith [h1 c, w.nonneg (m.factorial : L), w.nonneg (c : L)]

end monic_derivative_roots_set

theorem root_set_package : monic_derivative_roots_set := by
  intro hCB h_subset_closure h_bilinear_action h_n_ne_zero_2 h_intro_2 L _ _ _ w d n hnd hna bilinear_form_action_on_basis hB g hg total_coeff_degree hS x hx hx0
  have h_half_dim := monic_derivative_roots_set.aux_poly_monic_degree hg total_coeff_degree
  have h_poly_condition : good_polynomial_condition_nonarchimedean_height_main w n (normalized_derivative_hensel_lift_main_2 n g) :=
    fun s hs => hS s (monic_derivative_roots_set.root_set_monotone hs)
  have hunit : ∀ s ∈ hasse_derivative_list (n + 1) g, PowerSeries.coeff 0 s = 0 → s = 0 := fun s hs => (hS s hs).1
  have hlead : g.coeff (n + 1) = 1 := total_coeff_degree ▸ hg.coeff_natDegree
  have coeff_ne_zero_x : PowerSeries.coeff 0 x ≠ 0 :=
    h_subset_closure L g x hg (monic_derivative_roots_set.monic_coeff_zero_imp_zero hg total_coeff_degree hunit) hx hx0
  obtain ⟨a, ha, hy, hwy, box_extension_bound, hc, h_s_c_ne_zero⟩ := h_intro_2 L w n g x hg total_coeff_degree hunit hx
  have h_val_lt_one : w (power_series_log_derivative_at_zero a) ≤ 1 := by
    by_cases ha0 : a = 0
    · simp [ha0, power_series_log_derivative_at_zero]
    · exact hB _ h_half_dim.1 h_half_dim.2 h_poly_condition a (ha.resolve_left ha0) ha0
  have imaginary_part_inequality : PowerSeries.coeff 1 a = PowerSeries.coeff 0 a * power_series_log_derivative_at_zero a := by
    refine monic_derivative_roots_set.coeff_one_eq_coeff_zero_times fun h0 => ?_
    by_contra ha0
    exact h_subset_closure L _ a h_half_dim.1 (monic_derivative_roots_set.monic_coeff_zero_imp_zero h_half_dim.1 h_half_dim.2 fun s hs => (h_poly_condition s hs).1)
      (ha.resolve_left ha0) ha0 h0
  obtain ⟨y, rfl⟩ : ∃ y, x = a + y := ⟨x - a, by ring⟩
  simp only [add_sub_cancel_left] at hy hwy box_extension_bound
  rcases hy with hy0 | hy0
  · rw [hy0, add_zero]
    exact h_val_lt_one
  have hjc : ∀ k ∈ Finset.range (n + 1 + 1), w (power_series_log_derivative_at_zero ((hasseDeriv k g).eval a)) ≤ 1 := by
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
      simp [power_series_log_derivative_at_zero]
    have hk' : k ≤ n := by omega
    by_cases h_pair_elim : (hasseDeriv k g).eval a = 0
    · rw [h_pair_elim]
      simp [power_series_log_derivative_at_zero]
    by_cases ha0 : a = 0
    · have h0 : (hasseDeriv k g).eval a = g.coeff k := by
        rw [ha0, ← coeff_zero_eq_eval_zero, hasseDeriv_coeff]
        simp
      rw [h0]
      exact (hS _ (monic_derivative_roots_set.coeff_in_roots_set g (by omega))).2
    · have preservation := monic_derivative_roots_set.scaled_poly_monic_degree n k g
      exact hB _ preservation.1 preservation.2 (fun s hs => hS s (monic_derivative_roots_set.scaled_roots_set_subset_succ hk' hs)) _
        (h_s_c_ne_zero ha0 k hk') h_pair_elim
  have hsub : PowerSeries.coeff 0 (a + y) - PowerSeries.coeff 0 a = PowerSeries.coeff 0 y := by
    rw [map_add]
    ring
  have homogeneous_form_eval_diophantine_approximation_main_2 : (g.map PowerSeries.constantCoeff).eval (PowerSeries.coeff 0 (a + y)) = 0 := by
    rw [monic_derivative_roots_set.constant_coeff_eval_commutes_monic_derivative_roots_set, hx, map_zero]
  have kernel_nonzero : PowerSeries.coeff 0 a ≠ PowerSeries.coeff 0 (a + y) := by
    intro h
    apply hy0
    rw [map_add] at h
    linear_combination -h
  obtain ⟨wronskian_valuation_bounds_2, h_log_height_bound_6, h_form_cond, h_integrable_3, h_continuous_on_2⟩ := h_n_ne_zero_2 L w (g.map PowerSeries.constantCoeff) _ _ homogeneous_form_eval_diophantine_approximation_main_2 kernel_nonzero
    fun b hb => by rw [hsub]; exact box_extension_bound b hb
  rw [hsub] at wronskian_valuation_bounds_2 h_log_height_bound_6 h_integrable_3 h_continuous_on_2
  set G := (g.map PowerSeries.constantCoeff).comp
    (C (PowerSeries.coeff 0 a) + C (PowerSeries.coeff 0 y) * X)
  have hz : ∀ k, PowerSeries.coeff 0 ((hasseDeriv k g).eval a) * PowerSeries.coeff 0 y ^ k =
      G.coeff k := by
    intro k
    rw [h_continuous_on_2, hasseDeriv_map, monic_derivative_roots_set.constant_coeff_eval_commutes_monic_derivative_roots_set]
  have find_spec_prop : G.natDegree ≤ n + 1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_
    rw [← hz, hasseDeriv_eq_zero_of_lt_natDegree g m (by omega), eval_zero, map_zero, zero_mul]
  have hD0 : (derivative G).eval 1 ≠ 0 := by
    rw [h_log_height_bound_6]
    exact mul_ne_zero hy0 h_form_cond
  have hfac : w ((n + 1).factorial : L) = 1 := monic_derivative_roots_set.nonarchimedean_factorial_norm_one w hna hnd bilinear_form_action_on_basis
  have h_fixed_point : ∀ k, w (G.coeff k) ≤ w ((derivative G).eval 1) := by
    intro k
    have := (hCB L w G (n + 1) k find_spec_prop wronskian_valuation_bounds_2 h_integrable_3).2 hna
    rwa [hfac, inv_one, one_mul] at this
  obtain ⟨-, hT⟩ := h_bilinear_action L g a y hx hy0 hc
  rw [total_coeff_degree] at hT
  simp only [hz] at hT
  rw [← monic_derivative_roots_set.derivative_eval_one_formula G (n + 1) find_spec_prop] at hT
  have h_im_le_flatness : w (power_series_log_derivative_at_zero y) ≤ 1 := by
    have hpos : 0 < w ((derivative G).eval 1) := w.pos hD0
    have hsum : w ((derivative G).eval 1 * power_series_log_derivative_at_zero y) ≤ w ((derivative G).eval 1) * 1 := by
      rw [eq_neg_of_add_eq_zero_left hT, w.map_neg, mul_one]
      refine monic_derivative_roots_set.nonarchimedean_abs_value_finite_sum_bound w hna _ _ hpos.le fun k hk => ?_
      rw [map_mul]
      calc w (G.coeff k) * w (power_series_log_derivative_at_zero ((hasseDeriv k g).eval a))
          ≤ w ((derivative G).eval 1) * 1 := mul_le_mul (h_fixed_point k) (hjc k hk) (w.nonneg _) hpos.le
        _ = w ((derivative G).eval 1) := mul_one _
    rw [map_mul] at hsum
    exact le_of_mul_le_mul_left hsum hpos
  have hy1 : PowerSeries.coeff 1 y = PowerSeries.coeff 0 y * power_series_log_derivative_at_zero y :=
      monic_derivative_roots_set.coeff_one_eq_coeff_zero_times fun h => absurd h hy0
  have rank_subset_le : power_series_log_derivative_at_zero (a + y) =
      (PowerSeries.coeff 0 a * power_series_log_derivative_at_zero a + PowerSeries.coeff 0 y * power_series_log_derivative_at_zero y) / PowerSeries.coeff 0
          (a + y) := by
    rw [power_series_log_derivative_at_zero, map_add, imaginary_part_inequality, hy1]
  have hxpos : 0 < w (PowerSeries.coeff 0 (a + y)) := w.pos coeff_ne_zero_x
  have hwa : w (PowerSeries.coeff 0 a) ≤ w (PowerSeries.coeff 0 (a + y)) := by
    have h := hna (PowerSeries.coeff 0 (a + y)) (-PowerSeries.coeff 0 y)
    have e : PowerSeries.coeff 0 (a + y) + -PowerSeries.coeff 0 y = PowerSeries.coeff 0 a := by
      rw [map_add]
      ring
    rw [e, w.map_neg] at h
    exact h.trans (max_le le_rfl hwy)
  rw [rank_subset_le, map_div₀, div_le_one hxpos]
  refine (hna _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact (mul_le_mul hwa h_val_lt_one (w.nonneg _) hxpos.le).trans (mul_one _).le
  · exact (mul_le_mul hwy h_im_le_flatness (w.nonneg _) hxpos.le).trans (mul_one _).le

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial bounded_height_framework.One

private lemma taylor_expansion_via_hasse_derivatives_nonarchimedean_height_main {R : Type} [CommRing R] (g : R[X]) (a y : R) :
    g.eval (a + y) = ∑ k ∈ Finset.range (g.natDegree + 1), (hasseDeriv k g).eval a * y ^ k := by
  rw [add_comm, ← taylor_eval, eval_eq_sum_range, natDegree_taylor]
  simp only [taylor_coeff]

private lemma coeff_one_of_power_series_product {L : Type} [Field L] (c y : PowerSeries L) (k : ℕ)
    (hy : PowerSeries.coeff 0 y ≠ 0) (hc : PowerSeries.coeff 0 c = 0 → c = 0) :
    PowerSeries.coeff 1 (c * y ^ k) =
      (k : L) * (PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k) * power_series_log_derivative_at_zero y +
        PowerSeries.coeff 0 c * PowerSeries.coeff 0 y ^ k * power_series_log_derivative_at_zero c := by
  by_cases h0 : PowerSeries.coeff 0 c = 0
  · simp [hc h0]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hy h0
    simp only [power_series_log_derivative_at_zero, PowerSeries.coeff_one_mul, PowerSeries.coeff_one_pow, map_pow,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rcases k with _ | k
    · field_simp
      simp
    · field_simp
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring

theorem hasse_deriv_sum_identity_nonarchimedean_height_main_3 : hasse_deriv_taylor_vanishing := by
  intro L _ g a y hg hy hc
  have hsum := taylor_expansion_via_hasse_derivatives_nonarchimedean_height_main g a y
  rw [hg] at hsum
  constructor
  · have h := congrArg (PowerSeries.coeff 0) hsum
    simpa [map_sum, PowerSeries.coeff_zero_eq_constantCoeff_apply] using h.symm
  · have h := congrArg (PowerSeries.coeff 1) hsum
    rw [map_zero, map_sum] at h
    simp_rw [coeff_one_of_power_series_product _ _ _ hy (hc _)] at h
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact h.symm

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

open Finset

private theorem nonarchimedean_sum_bound_field_jacobian_criterion_main_3 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hna : IsNonarchimedean w)
    (s : Finset ℕ) (t : ℕ → L) {M : ℝ} (hM : 0 < M) (h : ∀ k ∈ s, w (t k) < M) :
    w (∑ k ∈ s, t k) < M := by
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (hna _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk)))

private theorem nonarchimedean_zero_sum_equal_val {L : Type} [Field L] {w : AbsoluteValue L ℝ}
    (hna : IsNonarchimedean w) (N : ℕ)
    (t : ℕ → L) (hN : t N ≠ 0) (hsum : ∑ k ∈ range (N + 1), t k = 0) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ t a ≠ 0 ∧ t b ≠ 0 ∧ w (t a) = w (t b) := by
  obtain ⟨m, hm, hmax⟩ := (range (N + 1)).exists_max_image (fun k => w (t k)) ⟨N, by simp⟩
  have mem_adjoin_inverse_eval : w (t N) ≤ w (t m) := hmax N (by simp)
  have m_pos_x : 0 < w (t m) := lt_of_lt_of_le (w.pos hN) mem_adjoin_inverse_eval
  have hm0 : t m ≠ 0 := fun h => by simp [h] at m_pos_x
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hm)
  have key : ∃ k ∈ (range (N + 1)).erase m, w (t k) = w (t m) := by
    by_contra H
    push Not at H
    have hlt : w (∑ k ∈ (range (N + 1)).erase m, t k) < w (t m) :=
      nonarchimedean_sum_bound_field_jacobian_criterion_main_3 hna _ t m_pos_x fun k hk => lt_of_le_of_ne (hmax k (mem_of_mem_erase hk)) (H k hk)
    have h_prod_bound : ∑ k ∈ (range (N + 1)).erase m, t k = -t m := by
      rw [← Finset.add_sum_erase _ _ hm] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
    rw [h_prod_bound, map_neg_eq_map] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, hk, final_assembly_result⟩ := key
  have k_ne_m : k ≠ m := ne_of_mem_erase hk
  have transition_bound : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp (mem_of_mem_erase hk))
  have transition_matrix_existence : t k ≠ 0 := fun h => by simp [h] at final_assembly_result; linarith
  rcases lt_or_gt_of_ne k_ne_m with h | h
  · exact ⟨k, m, h, hmN, transition_matrix_existence, hm0, final_assembly_result⟩
  · exact ⟨m, k, h, transition_bound, hm0, transition_matrix_existence, final_assembly_result.symm⟩

private theorem denominator_not_divisible_by_prime {q : ℕ} (hq : q.Prime) (u v : ℚ) (n : ℕ) (hu : ¬ q ∣ u.den)
    (boolean_component_weight : ¬ q ∣ v.den)
    (hn : ¬ q ∣ n + 1) : ¬ q ∣ ((u - v) / ((n + 1 : ℕ) : ℚ)).den := by
  have hf : (u - v) / ((n + 1 : ℕ) : ℚ) =
      Rat.divInt (u - v).num (((u - v).den * (n + 1) : ℕ) : ℤ) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [← div_div, Rat.num_div_den]
  have h1 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ (u - v).den * (n + 1) := by
    rw [hf]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  have h2 : ((u - v) / ((n + 1 : ℕ) : ℚ)).den ∣ u.den * v.den * (n + 1) :=
    h1.trans (Nat.mul_dvd_mul_right (Rat.sub_den_dvd u v) _)
  intro hd
  rcases (Nat.Prime.dvd_mul hq).mp (hd.trans h2) with h | h
  · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact hu h
    · exact boolean_component_weight h
  · exact hn h

theorem nonarchimedean_valuation_root_property : nonarchimedean_root_valuation_rational_exponent := by
  intro L _ w q N c e y hq h_log_le_transfer hna hy pow_le_house_pow hsum complex_sign_to_zmod2
  have hQ : (0 : ℝ) < q := by exact_mod_cast hq.pos
  obtain ⟨a, b, hab, h_b_le_n, ha0, corollary_Q, heq⟩ :=
    nonarchimedean_zero_sum_equal_val hna N (fun k => c k * y ^ k) (mul_ne_zero pow_le_house_pow (pow_ne_zero _ hy)) hsum
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hca : c a ≠ 0 := left_ne_zero_of_mul ha0
  have hcb : c (a + n + 1) ≠ 0 := left_ne_zero_of_mul corollary_Q
  obtain ⟨hda, hwa⟩ := complex_sign_to_zmod2 a (by omega) hca
  obtain ⟨hdb, hwb⟩ := complex_sign_to_zmod2 (a + n + 1) h_b_le_n hcb
  have hn : ¬ q ∣ n + 1 := fun h => by
    have := Nat.le_of_dvd (Nat.succ_pos n) h
    omega
  refine ⟨(e a - e (a + n + 1)) / ((n + 1 : ℕ) : ℚ), denominator_not_divisible_by_prime hq _ _ n hda hdb hn, ?_⟩
  have hwy : 0 < w y := w.pos hy
  simp only [map_mul, map_pow, hwa, hwb] at heq
  have house_pow_le_pow_house : w y ^ (n + 1) = (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) := by
    have hya : 0 < w y ^ a := pow_pos hwy a
    have h1 : (q : ℝ) ^ (-(e a : ℝ)) = (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1) := by
      have : (q : ℝ) ^ (-(e a : ℝ)) * w y ^ a =
          ((q : ℝ) ^ (-(e (a + n + 1) : ℝ)) * w y ^ (n + 1)) * w y ^ a := by
        rw [heq]; ring
      exact mul_right_cancel₀ hya.ne' this
    have h2 : (q : ℝ) ^ ((e (a + n + 1) : ℝ) - e a) =
        (q : ℝ) ^ (-(e a : ℝ)) / (q : ℝ) ^ (-(e (a + n + 1) : ℝ)) := by
      rw [← Real.rpow_sub hQ]; ring_nf
    rw [h2, h1, mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hQ _).ne']
  rw [← pow_left_inj₀ hwy.le (Real.rpow_pos_of_pos hQ _).le (Nat.succ_ne_zero n), house_pow_le_pow_house,
    ← Real.rpow_natCast, ← Real.rpow_mul hQ.le]
  congr 1
  push_cast
  field_simp
  ring

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end

section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly
open Polynomial

namespace power_series_order

variable {L : Type} [Field L]

theorem power_series_order_mul_pow_power_series_order {c y : PowerSeries L} {m : ℕ} (hc : PowerSeries.coeff 0 c ≠ 0)
    (hy : y.order = m)
    (e : ℕ) : (c * y ^ e).order = ((e * m : ℕ) : ℕ∞) := by
  have hc0 : c.order = 0 := by
    simpa using (PowerSeries.order_eq_nat (φ := c) (n := 0)).2
        ⟨hc, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  rw [PowerSeries.order_mul, PowerSeries.order_pow, hc0, hy, zero_add, nsmul_eq_mul]
  push_cast
  rfl

end power_series_order

open power_series_order in
theorem monic_root_nonzero_constant_nonarchimedean_height_main_2 : power_series_order := by
  intro L _ P y hP hunit bounded_integral_power_and_root hy
  by_contra h0
  set m := y.order.toNat
  have integrality_result : y.order = m := (ENat.natCast_toNat (by rwa [Ne, PowerSeries.order_eq_top])).symm
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exfalso
      have : y.order = ((0 : ℕ) : ℕ∞) := by rw [integrality_result, h]
      exact ((PowerSeries.order_eq_nat.1 this).1) h0
    · exact h
  have hP0 : P ≠ 0 := hP.ne_zero
  set k₀ := P.natTrailingDegree
  have coeff_zero_nonzero : ∀ k ∈ P.support, PowerSeries.coeff 0 (P.coeff k) ≠ 0 := fun k hk h =>
    (mem_support_iff.1 hk) (hunit k h)
  have key : PowerSeries.coeff (k₀ * m) (P.eval y) ≠ 0 := by
    rw [eval_eq_sum, Polynomial.sum_def, map_sum,
      Finset.sum_eq_single_of_mem k₀ (natTrailingDegree_mem_support_of_nonzero hP0)]
    · have := power_series_order_mul_pow_power_series_order (coeff_zero_nonzero k₀ (natTrailingDegree_mem_support_of_nonzero hP0)) integrality_result k₀
      exact (PowerSeries.order_eq_nat.1 this).1
    · intro k hk kernel_nonzero
      have hlt : k₀ < k := lt_of_le_of_ne (natTrailingDegree_le_of_mem_supp k hk) (Ne.symm kernel_nonzero)
      apply PowerSeries.coeff_of_lt_order
      rw [power_series_order_mul_pow_power_series_order (coeff_zero_nonzero k hk) integrality_result k]
      exact_mod_cast Nat.mul_lt_mul_of_pos_right hlt hm1
  rw [bounded_integral_power_and_root, map_zero] at key
  exact key rfl

end bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly

end

end
