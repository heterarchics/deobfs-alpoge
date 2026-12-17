module
public import Proofs.transcendence_setup
public import Proofs.fast_growing_iterate_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.schur_vanishing_and_height_bounds
open bounded_height_framework.V.algebraic_independence_bounding

namespace real_chain_inequality

theorem chain_inequality_real_bound {c D Y U V L k y e n a d R : ℝ} (hc : 0 ≤ c) (hD : 1 ≤ D) (hk : 0 ≤ k) (he : 0 ≤ e) (hn : 0 ≤ n)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hR : 0 ≤ R) (hy : 0 ≤ y) (hY : d * Y ≤ k * (c + d * R) + y * D)
    (hU : U ≤ a * k * (1 + Y)) (hV : V ≤ n * k * (1 + U)) (hL : L ≤ e * d * V) :
    L ≤ e * n * k * a * k * k * c +
      (e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R + e * n * k * a * k * y) * D := by
  have hak : 0 ≤ a * k := mul_nonneg ha hk
  have hnk : 0 ≤ n * k := mul_nonneg hn hk
  have h2 : d * U ≤ a * k * (d + (k * (c + d * R) + y * D)) := calc
    d * U ≤ d * (a * k * (1 + Y)) := mul_le_mul_of_nonneg_left hU hd
    _ = a * k * (d + d * Y) := by ring
    _ ≤ a * k * (d + (k * (c + d * R) + y * D)) := by gcongr
  have h3 : d * V ≤ n * k * (d + a * k * (d + (k * (c + d * R) + y * D))) := calc
    d * V ≤ d * (n * k * (1 + U)) := mul_le_mul_of_nonneg_left hV hd
    _ = n * k * (d + d * U) := by ring
    _ ≤ n * k * (d + a * k * (d + (k * (c + d * R) + y * D))) := by gcongr
  have hP : 0 ≤ e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R := by positivity
  calc L ≤ e * (d * V) := by rw [← mul_assoc]; exact hL
    _ ≤ e * (n * k * (d + a * k * (d + (k * (c + d * R) + y * D)))) := mul_le_mul_of_nonneg_left h3 he
    _ = e * n * k * a * k * k * c + ((e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R) +
        e * n * k * a * k * y * D) := by ring
    _ ≤ e * n * k * a * k * k * c + ((e * n * k * d + e * n * k * a * k * d + e * n * k * a * k * k * d * R) * D +
        e * n * k * a * k * y * D) := by gcongr; exact le_mul_of_one_le_right hP hD
    _ = _ := by ring

end real_chain_inequality

theorem iterated_growth_bound_schur_vanishing_and_height_bounds {G G' G'' : ℕ → ℕ} (left_kernel_of_one_minus_eps : level_relation 1 G G') (hJ' : level_relation 1 G' G'') {g m : ℕ}
    (hm : G^[50] m ≤ G' g) {d : ℕ} {c D Y U V L : ℝ} (hc : 0 ≤ c) (hD : 1 ≤ D) {e a n R : ℕ}
    (he : e ≤ G^[10] m) (ha : a ≤ G^[10] m) (hn : n ≤ G^[10] m) (hR : 0 < R) (hR' : R ≤ G^[10] m)
    (hY : (d : ℝ) * Y ≤ (G^[10] m : ℝ) * (c + d * Real.log R) + (G (G^[10] m + d) : ℝ) * D)
    (hU : U ≤ (a : ℝ) * (G^[10] m : ℝ) * (1 + Y)) (hV : V ≤ (n : ℝ) * (G^[10] m : ℝ) * (1 + U))
    (hL : L ≤ (e : ℝ) * d * V) : L ≤ (G'' g : ℝ) * c + (G'' (g + d) : ℝ) * D := by
  have hG := left_kernel_of_one_minus_eps.1
  have hG' := hJ'.1
  have hGG' : ∀ x, G x ≤ G' x := fun x => (hG.G_le_f_omega x).trans (left_kernel_of_one_minus_eps.2 x)
  have h_g_le_g_2 : ∀ x, G' x ≤ G'' x := fun x => (hG'.G_le_f_omega x).trans (hJ'.2 x)
  have nonvanishing_log_representation : Real.log (R : ℝ) ≤ R := (Real.log_le_sub_one_of_pos (by exact_mod_cast hR)).trans (by linarith)
  have hY' : (d : ℝ) * Y ≤ (G^[10] m : ℝ) * (c + d * R) + (G (G^[10] m + d) : ℝ) * D :=
    hY.trans (by gcongr)
  have key := real_chain_inequality.chain_inequality_real_bound hc hD (Nat.cast_nonneg _) (Nat.cast_nonneg e) (Nat.cast_nonneg n)
    (Nat.cast_nonneg a) (Nat.cast_nonneg d) (Nat.cast_nonneg R) (Nat.cast_nonneg _) hY' hU hV hL
  obtain ⟨K, contrapositive_vanishing_witt_vector⟩ : ∃ K, K = G^[10] m := ⟨_, rfl⟩
  rw [← contrapositive_vanishing_witt_vector] at key he ha hn hR'
  have hK : 1000 ≤ K := contrapositive_vanishing_witt_vector ▸ (hG.thousand_le_double_iterate m).trans (hG.lift_iterate_monotone (by norm_num) le_rfl)
  have hA : e * n * K * a * K * K ≤ G'' g := calc
    e * n * K * a * K * K ≤ K * K * K * K * K * K := by gcongr
    _ = K ^ 6 := by ring
    _ ≤ K ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[10 + 1] m := hG.two_pow_q_le_C (contrapositive_vanishing_witt_vector ▸ le_rfl) (contrapositive_vanishing_witt_vector ▸ le_rfl)
    _ ≤ G^[50] m := hG.lift_iterate_monotone (by norm_num) le_rfl
    _ ≤ G' g := hm
    _ ≤ G'' g := h_g_le_g_2 g
  set b := g + d
  have hK1 : K ≤ G'^[1] b := calc
    K ≤ G^[50] m := contrapositive_vanishing_witt_vector ▸ hG.lift_iterate_monotone (by norm_num) le_rfl
    _ ≤ G' g := hm
    _ ≤ G'^[1] b := hG'.1 (by omega)
  have moller_column_decomposition : d ≤ G'^[1] b := (by omega : d ≤ b).trans (hG'.le_iterate_self 1 b)
  have h_r_bound_le_qy : G (K + d) ≤ G'^[2 + 1] b := (hGG' _).trans (hG'.iterate_bound_apply_g (hG'.c_plus_8_le_C hK1 moller_column_decomposition))
  set M := G'^[3] b
  have hM1 : 1000 ≤ M := (hG'.thousand_le_double_iterate b).trans (hG'.lift_iterate_monotone (by norm_num) le_rfl)
  have hKM : K ≤ M := hG'.up hK1 (by norm_num)
  have level_dvd_m : d ≤ M := hG'.up moller_column_decomposition (by norm_num)
  have h_orth_nilp : e ≤ M := he.trans hKM
  have hm_root : n ≤ M := hn.trans hKM
  have haM : a ≤ M := ha.trans hKM
  have h_intro_23 : R ≤ M := hR'.trans hKM
  have is_step_fn : G (K + d) ≤ M := h_r_bound_le_qy
  have hB : e * n * K * d + e * n * K * a * K * d + e * n * K * a * K * K * d * R + e * n * K * a * K * G (K + d) ≤
      G'' b := calc
    _ ≤ M * M * M * M + M * M * M * M * M * M + M * M * M * M * M * M * M * M + M * M * M * M * M * M := by
      gcongr
    _ = M ^ 4 + M ^ 6 + M ^ 8 + M ^ 6 := by ring
    _ ≤ M ^ 8 + M ^ 8 + M ^ 8 + M ^ 8 := by
      have h4 : M ^ 4 ≤ M ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      have reduction_coordinate_height_dichotomy : M ^ 6 ≤ M ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    _ = 4 * M ^ 8 := by ring
    _ ≤ M * M ^ 8 := Nat.mul_le_mul_right _ (by omega)
    _ = M ^ 9 := by ring
    _ ≤ M ^ M := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G'^[3 + 1] b := hG'.two_pow_q_le_C le_rfl le_rfl
    _ ≤ iterated_99_composition G' b := hG'.iterate_le_bounded_iterate ((by omega : 4 ≤ b + 99).trans (hG'.iterate_growth_bound_growing_function_iteration_bounds 99 b))
    _ ≤ G'' b := hJ'.2 b
  refine key.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) hc
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (by linarith)

end valuation_height_bounds_4.derivation_height_main.schur_vanishing_and_height_bounds
