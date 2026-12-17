module
public import Proofs.complexity_tower_bounds
public import Proofs.height_bound_recursion
public import Proofs.height_bound_valuation_2
public import Proofs.auxiliary_bound_functions
public import Proofs.rational_root_height_bound
public import Proofs.height_bound_lattice_2

@[expose] public section

noncomputable section

namespace valuation_height_bounds_4

open NumberField IsDedekindDomain Real Module Polynomial diophantine_approximation_height_bounds

def triple_step (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (square_of_odd s.1, aux_bound_d s.1 s.2.1, s.1 * (s.2.2 + 1))

def iterate_max : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => variable_count_bound_valuation_height_bounds_5 s.1 s.2.1 s.2.2
  | k + 1, s => max (variable_count_bound_valuation_height_bounds_5 s.1 s.2.1 s.2.2) (iterate_max k (triple_step s))

def iterate_max_with_increment : ℕ → ℕ × ℕ × ℕ → ℕ
  | 0, s => total_complexity_bound s.1 s.2.1 s.2.2
  | k + 1, s => max (total_complexity_bound s.1 s.2.1 s.2.2)
      (iterate_max_with_increment k (triple_step s) + height_bound_formula_def (square_of_odd s.1) (aux_bound_d s.1 s.2.1) +
        height_bound_composite (square_of_odd s.1) (aux_bound_d s.1 s.2.1 + s.2.1))

private theorem separable_bound_step {f : ℚ[X]} (hf : f.Separable) (h0 : nonrational_root_count f = 0)
    {s : ℕ × ℕ × ℕ} (hs : poly_cleared_bounded f s.1 s.2.1) (D : ℕ) (hD : variable_count_bound_valuation_height_bounds_5 s.1 s.2.1 s.2.2 ≤ D)
    (F : Type) [Field F] [NumberField F] (B : ℝ) (hB : height_bound_property_valuation_height_bounds_5_3 F (1 / ((D : ℝ) + 1)) B) :
    vojta_inequality_for_field F f (1 / ((s.2.2 : ℝ) + 1)) (B + total_complexity_bound s.1 s.2.1 s.2.2) := by
  obtain ⟨c, l, hc, rfl, hle, hl⟩ := separable_factor_linear_height hf h0 hs
  refine height_split_poly_bound hc hle hl hs s.2.2 F B (number_field_bound_mono_delta (by positivity) ?_ hB)
  have : (variable_count_bound_valuation_height_bounds_5 s.1 s.2.1 s.2.2 : ℝ) ≤ D := by exact_mod_cast hD
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem separable_iterated_bound (k : ℕ) (s : ℕ × ℕ × ℕ) (f : ℚ[X]) (hf : f.Separable)
    (hk : nonrational_root_count f ≤ k) (hs : poly_cleared_bounded f s.1 s.2.1) (F : Type) [Field F] [NumberField F] (B : ℝ)
    (hB : height_bound_property_valuation_height_bounds_5_3 F (1 / ((iterate_max k s : ℝ) + 1)) B) :
    vojta_inequality_for_field F f (1 / ((s.2.2 : ℝ) + 1)) (B + iterate_max_with_increment k s) := by
  induction k generalizing s f with
  | zero => exact separable_bound_step hf (Nat.le_zero.mp hk) hs _ le_rfl F B hB
  | succ k ih =>
    obtain ⟨e, H, n⟩ := s
    simp only at hs hB ⊢
    have h_complexity_le_iter : total_complexity_bound e H n ≤ iterate_max_with_increment (k + 1) (e, H, n) := le_max_left _ _
    have h_iterate_bound_22 : iterate_max_with_increment k (triple_step (e, H, n)) + height_bound_formula_def (square_of_odd e) (aux_bound_d e H) +
        height_bound_composite (square_of_odd e) (aux_bound_d e H + H) ≤ iterate_max_with_increment (k + 1) (e, H, n) := le_max_right _ _
    have count_bound_iter : variable_count_bound_valuation_height_bounds_5 e H n ≤ iterate_max (k + 1) (e, H, n) := le_max_left _ _
    have iterate_max_le_succ : iterate_max k (triple_step (e, H, n)) ≤ iterate_max (k + 1) (e, H, n) := le_max_right _ _
    rcases Nat.eq_zero_or_pos (nonrational_root_count f) with h0 | hpos
    · refine poly_approx_bound_mono_C ?_ (separable_bound_step (s := (e, H, n)) hf h0 hs _ count_bound_iter F B hB)
      have : (total_complexity_bound e H n : ℝ) ≤ iterate_max_with_increment (k + 1) (e, H, n) := by exact_mod_cast h_complexity_le_iter
      simp only at this ⊢
      linarith
    obtain ⟨p, g, G, hp1, hpf, hg, hlt, hcomp, h_min_spec, hN, hfG, hps, hgs, h_q_2⟩ := separable_factorization_decomposition hf hpos hs
    have hH : 1 ≤ H := by obtain ⟨m, hm0, h_log_height_bound_10, -⟩ := hs; omega
    have one_le_h : 1 ≤ aux_bound_d e H := hH.trans (H_le_aux_bound e H)
    have hfe : f.natDegree ≤ e := by
      obtain ⟨m, hm0, -, h_convolution_2, -⟩ := hs
      rwa [natDegree_C_mul (by exact_mod_cast hm0.ne')] at h_convolution_2
    have hd : p.natDegree ≤ e := (natDegree_le_of_dvd hpf hf.ne_zero).trans hfe
    have hBg : height_bound_property_valuation_height_bounds_5_3 F (1 / ((iterate_max k (triple_step (e, H, n)) : ℝ) + 1)) B := by
      refine number_field_bound_mono_delta (by positivity) (one_div_le_one_div_of_le (by positivity) ?_) hB
      have : (iterate_max k (triple_step (e, H, n)) : ℝ) ≤ iterate_max (k + 1) (e, H, n) := by
        exact_mod_cast iterate_max_le_succ
      linarith
    have hlg := ih (triple_step (e, H, n)) g hg (by omega) (hgs.poly_bounded_implies_cleared one_le_h) hBg
    have hε : 1 / (((triple_step (e, H, n)).2.2 : ℝ) + 1) ≤ (1 / ((n : ℝ) + 1)) / p.natDegree := by
      have hd' : (p.natDegree : ℝ) ≤ e := by exact_mod_cast hd
      have moller_column_decomposition : (1 : ℝ) ≤ p.natDegree := by exact_mod_cast hp1
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      simp only [triple_step]
      push_cast
      nlinarith
    have epsilon_minus_one_mem : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h_b_lower_bound : -log 2 ≤ B := bounded_height_implies_bound_on_B F _ B (by positivity) hB
    have rat_smul_apply := height_transfer_composition hp1 hcomp h_min_spec hN hps hgs h_q_2 (by positivity) (Nat.cast_nonneg _) F B h_b_lower_bound
      (poly_approx_bound_mono_epsilon hε hlg)
    have h_g_bound : poly_cleared_bounded G (square_of_odd e) (aux_bound_d e H + H) := (h_q_2.poly_bounded_implies_cleared one_le_h).mono le_rfl (by omega)
    have hfq : poly_cleared_bounded f (square_of_odd e) (aux_bound_d e H + H) := hs.mono (e_le_square_of_odd e) (by omega)
    have diophantine_approximation_height_bound_3 := height_bound_divisor h_min_spec hfG h_g_bound hfq (by positivity) epsilon_minus_one_mem F _
      (by have : (0 : ℝ) ≤ (iterate_max_with_increment k (triple_step (e, H, n)) : ℝ) + height_bound_formula_def (square_of_odd e) (aux_bound_d e H) :=
            by positivity
          linarith) rat_smul_apply
    refine poly_approx_bound_mono_C ?_ diophantine_approximation_height_bound_3
    have : ((iterate_max_with_increment k (triple_step (e, H, n)) + height_bound_formula_def (square_of_odd e) (aux_bound_d e H) +
        height_bound_composite (square_of_odd e) (aux_bound_d e H + H) : ℕ) : ℝ) ≤ iterate_max_with_increment (k + 1) (e, H, n) := by
      exact_mod_cast h_iterate_bound_22
    push_cast at this
    linarith

end valuation_height_bounds_4
