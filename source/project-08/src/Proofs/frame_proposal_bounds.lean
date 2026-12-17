module

public import Proofs.inductive_step_bound
public import Proofs.complexity_bound_instance
import Proofs.hilbert_irreducibility_steps
import Proofs.smooth_number_divisibility

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def bound_tuple_constructor (C K L v u : ℕ) : box_parameter :=
  ⟨3 * L, C * K * L * v * log_cubed_bound u, C * K * L * v * log_cubed_bound u, 0, C * L * v⟩

def section_data (x C C' : ℕ) : Prop := ∀ (V : Val) (dual_pair_separation : Frame) (T h i₀ i₁ v₀ K n : ℕ), flatness_bound_condition V dual_pair_separation x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → box_bound_with_bool dual_pair_separation T h i (bound_tuple_constructor C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem perturbed_point {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : inductive_step_propagation x c c₂ C) :
    ∃ C', section_data x C C' := by
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  refine ⟨(8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : (8 * C + 28) ^ 5 + C * (2 * C + 12) + 2 * A + 3 * C + 48 = C'
  intro V dual_pair_separation T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW boolean_component_weight hv₀ hT
  obtain ⟨hF, -, valuation_subring_integral, -, -, K0, -⟩ := id E
  have hx : 64 * c ≤ x :=
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h1 7))
      _ ≤ x := by rwa [← pow_succ]
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  rw [← hS] at hw
  have lemma_nat_inequality : ∀ a ≤ C', a * S ≤ w := fun a ha => (Nat.mul_le_mul ha (Nat.le_self_pow (by norm_num) S)).trans hw
  have log_sum_cauchy_schwarz_bound_rational_projection_lattice_bounds : C ≤ C * S := Nat.le_mul_of_pos_right _ (by omega)
  have tags : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w :=
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left (by rw [add_mul, mul_assoc]; omega) 5
      _ ≤ C' * S ^ 5 := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw
  have addr : C * (k + 2 * C + 5 + 6) ≤ w :=
    calc _ ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by rw [add_mul, mul_assoc]; omega)
      _ ≤ w := by rw [← mul_assoc]; exact lemma_nat_inequality _ (by omega)
  have many : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) boolean_component_weight
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  obtain ⟨y, hy⟩ : ∃ y, y = K * v * log_cubed_bound (x ^ L * w) := ⟨_, rfl⟩
  have valuation_span_power_height_bound : v ≤ y := hy ▸ (Nat.le_mul_of_pos_left _ K0).trans (Nat.le_mul_of_pos_right _ (smooth_number_induction.function_positive_smooth_number_induction _))
  have all := smooth_number_induction.inf_step_bound (M := A * y) H E hx (by omega) (by omega) ((Nat.le_self_pow two_ne_zero c₂).trans h3)
    ((Nat.mul_le_mul_right _ (by omega)).trans hv₀) ((Nat.mul_le_mul_right _ (by omega)).trans hT)
    (B := k + 2 * C + 5) (by omega) (Nat.le_add_left _ τ) tags addr hn
    ((Nat.mul_le_mul_left _ (by omega)).trans (lemma_nat_inequality 48 (by omega))) many
    (hy ▸ Nat.mul_le_mul_right _ (by omega)) (Nat.mul_le_mul (by omega) valuation_span_power_height_bound) L i W N k τ hi hi' hN
    (by have := Nat.lt_pow_succ_log_self one_lt_two k; rw [hL]; omega) (by omega) (by omega) le_rfl hW
  have total_cost_group_permutation_cost_bounds : (L + 1) * (A * y) ≤ C' * K * L * v * log_cubed_bound (x ^ L * w) :=
    calc (L + 1) * (A * y) ≤ 2 * L * (A * y) := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * A * (L * y) := by ring
      _ ≤ C' * (L * y) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [hy]; ring
  exact smooth_number_induction.step_le_smooth_number_induction_2 all ⟨le_rfl, total_cost_group_permutation_cost_bounds, total_cost_group_permutation_cost_bounds, le_rfl, Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))⟩
    (hF.sub_2 hi (by omega) hi')

def frame_dual_condition (x C C' : ℕ) : Prop := ∀ (V : Val) (dual_pair_separation : Frame) (T h i₀ i₁ v₀ K n : ℕ), flatness_bound_condition V dual_pair_separation x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    box_bound_no_Q dual_pair_separation T h i (bound_tuple_constructor C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem exists_frame_dual {x C C' : ℕ} (h1 : 2 ≤ x) (H : section_data x C C') : ∃ C'', frame_dual_condition x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hC'' : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = C''
  intro V dual_pair_separation T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu hN boolean_component_weight hv₀ hT
  obtain ⟨hF, -, valuation_subring_integral, n0, z_j_not_in_T, K0, -⟩ := id E
  have power_2 : ∀ e ≤ C'', (τ + T) ^ e ≤ u := fun e he => (Nat.pow_le_pow_right (by omega) he).trans hu
  have u0 : 0 < u := power_2 0 (by omega)
  have structure_admissible_data : v / u * u ≤ v := Nat.div_mul_le_self v u
  have denominator_clearing_condition_def : v / u ≤ v := Nat.div_le_self v u
  have small : ∀ a ≤ C'', a * v ≤ 2 ^ T := fun a ha => (Nat.mul_le_mul_right _ ha).trans hT
  have sigma_tendsto_at_top : ∀ e ≤ 3 * T / 4 + C'', 2 ^ e * u ≤ v := fun e he =>
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he)).trans boolean_component_weight
  obtain ⟨W, k, hk, hW, red⟩ := smooth_number_induction.smooth_number_large_range_existence (V := V) (dual_pair_separation := dual_pair_separation) (h := h) (i := i) valuation_subring_integral
    ((Nat.le_div_iff_mul_le u0).2 hN) ((Nat.le_div_iff_mul_le u0).2 (sigma_tendsto_at_top _ (by omega)))
    (by have := small 16 (by omega); omega) (power_2 12 (by omega)) structure_admissible_data (by have := small 1 (by omega); omega)
  have hL' : Nat.log 2 k + 1 ≤ L := hL ▸ Nat.succ_le_succ (Nat.log_mono_right (by omega))
  obtain ⟨w, period_matrix_col0, between_points_inequality, weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ := smooth_number_induction.divisible_multiple_within_factor (x := x) (C := C') (u := u) (by omega) (by omega) n0 z_j_not_in_T (hL ▸ hL')
    ((Nat.pow_le_pow_left (Nat.le_add_left T τ) _).trans (power_2 _ (by omega)))
  generalize hl : Nat.log 2 k + 1 = l at hL' between_points_inequality weight_vector_root_height_bounds_3_3
  have inner := H V dual_pair_separation T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl.symm le_rfl
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)).trans torsion_setup_w_four_eq_zero) period_matrix_col0
    (calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul hW weight_vector_root_height_bounds_3_3
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := by omega)
    (calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ k * (2 * u) := Nat.mul_le_mul_left _ weight_vector_root_height_bounds_3_3
      _ = 2 ^ (T / 2 + C' + k + 1) * u := by ring
      _ ≤ v := sigma_tendsto_at_top _ (by omega)
      _ ≤ 49152 * v := by omega)
    (((Nat.mul_le_mul_right _ (by omega)).trans hv₀).trans (by omega))
    (by rw [← mul_assoc]; exact small _ (by omega))
  have out := red _ (hF.sub_2 hi (by omega) (show i + 3 * l ≤ i₁ by omega)) (smooth_number_induction.weakens_params inner le_rfl le_rfl le_rfl between_points_inequality)
  have valuation_span_power_height_bound : v ≤ K * L * v * log_cubed_bound u :=
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos K0 (by omega))).trans (Nat.le_mul_of_pos_right _ (smooth_number_induction.function_positive_smooth_number_induction u))
  have total_cost_group_permutation_cost_bounds : C' * K * l * (49152 * v) * log_cubed_bound (x ^ l * w) + 10 ^ 19 * v ≤ C'' * K * L * v * log_cubed_bound u + 0 :=
    calc C' * K * l * (49152 * v) * log_cubed_bound (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * log_cubed_bound u) + 10 ^ 19 * (K * L * v * log_cubed_bound u) := by
          gcongr; exact (smooth_number_induction.rank_mono_2 weight_vector_root_height_bounds_3_3).trans (smooth_number_induction.function_double_bound u)
      _ = (393216 * C' + 10 ^ 19) * (K * L * v * log_cubed_bound u) := by ring
      _ ≤ C'' * (K * L * v * log_cubed_bound u) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  refine smooth_number_induction.step_le_smooth_number_induction_3 out ⟨?_, total_cost_group_permutation_cost_bounds, total_cost_group_permutation_cost_bounds, le_rfl, ?_⟩ (hF.sub_2 hi (by omega) hi')
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  · calc C' * l * (49152 * v) + 0 = 49152 * C' * l * v := by ring
      _ ≤ C'' * L * v := by gcongr; omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding
