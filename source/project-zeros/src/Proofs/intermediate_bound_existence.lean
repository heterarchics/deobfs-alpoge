module
public import Proofs.circuit_complexity_witness
public import Proofs.circuit_complexity_bound
import Proofs.smooth_number_induction
import Proofs.flat_sum_divisor_approx

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def bound_tuple_constructor (C K L v u : ℕ) : box_parameter :=
  ⟨3 * L, C * K * L * v * is_pow_of_succ u, C * K * L * v * is_pow_of_succ u, 0, C * L * v⟩

def section_data (x C C' : ℕ) : Prop := ∀ (V : Val) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (T h i₀ i₁ v₀ K n : ℕ), flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n →
  ∀ (i W N k τ w L v : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 k + 1 → N ≤ 2 ^ k → C' * (τ + k + T) ^ 5 ≤ w →
    n ∣ w → W * 2 ^ k * (x ^ L * w) ≤ v → 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) ≤ v → C' * v₀ ≤ v →
    C' * v ≤ 2 ^ T → box_unified_bound dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (bound_tuple_constructor C' K L v (x ^ L * w)) W N τ (x ^ L * w)

theorem perturbed_point {x c c₂ C : ℕ} (h1 : 2 ≤ c) (h2 : c ^ 8 ≤ x) (h3 : c₂ ^ 2 ≤ 2 ^ C) (h4 : x ≤ C) (h5 : 2 ≤ c₂)
    (H : inductive_step_propagation x c c₂ C) :
    ∃ C', section_data x C C' := by
  have hc0 : 0 < c := by omega
  have hx : 64 * c ≤ x := by
    have h_size_bound : 64 ≤ c ^ 7 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 7)
    calc 64 * c ≤ c ^ 7 * c := Nat.mul_le_mul_right _ h_size_bound
      _ = c ^ 8 := by ring
      _ ≤ x := h2
  have hC : c₂ ≤ 2 ^ C := le_trans (Nat.le_self_pow (by norm_num) _) h3
  obtain ⟨A, hA⟩ : ∃ A, A = C + 5 * 10 ^ 15 + 2004 * (2 * C + 7) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (8 * C + 28) ^ 5 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = C * (2 * C + 12) := ⟨_, rfl⟩
  refine ⟨P + Q + 2 * A + 3 * C + 48, ?_⟩
  generalize hC' : P + Q + 2 * A + 3 * C + 48 = C'
  intro V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ v₀ K n E i W N k τ w L v hi hi' hL hN hw hn hW boolean_component_weight hv₀ hT
  have cast_expansion_eq : 10 ^ 8 ≤ T := E.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have complexification_tensor_lift : 1 ≤ L := by omega
  obtain ⟨S, hS⟩ : ∃ S, S = τ + k + T := ⟨_, rfl⟩
  have hS1 : 1 ≤ S := by omega
  have hw' : C' * S ^ 5 ≤ w := by rw [hS]; exact hw
  have w_omega_bound : C' * S ≤ w := le_trans (Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) S)) hw'
  have hxC : x ≤ C' := by omega
  have mul_le_bound : x * v₀ ≤ v := le_trans (Nat.mul_le_mul_right _ hxC) hv₀
  have hT' : C * v ≤ 2 ^ T := le_trans (Nat.mul_le_mul_right _ (by omega)) hT
  have h_choose_r : (τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4) ^ 5 ≤ w := by
    have e1 : τ + 2 * (k + 2 * C + 5) + 2 * (k + 2 * C + 5) + 4 ≤ (8 * C + 28) * S := by
      have a1 : 8 * C ≤ 8 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (8 * C + 28) * S = 8 * C * S + 28 * S := by ring
      omega
    calc _ ≤ ((8 * C + 28) * S) ^ 5 := Nat.pow_le_pow_left e1 5
      _ = P * S ^ 5 := by rw [hP, mul_pow]
      _ ≤ C' * S ^ 5 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := hw'
  have bdd_above_witness : C * (k + 2 * C + 5 + 6) ≤ w := by
    have e1 : k + 2 * C + 11 ≤ (2 * C + 12) * S := by
      have a1 : 2 * C ≤ 2 * C * S := Nat.le_mul_of_pos_right _ hS1
      have a2 : (2 * C + 12) * S = 2 * C * S + 12 * S := by ring
      omega
    calc C * (k + 2 * C + 5 + 6) ≤ C * ((2 * C + 12) * S) := Nat.mul_le_mul_left _ (by omega)
      _ = Q * S := by rw [hQ, mul_assoc]
      _ ≤ C' * S := Nat.mul_le_mul_right _ (by omega)
      _ ≤ w := w_omega_bound
  have h_48t_le_w : 48 * T ≤ w :=
    le_trans (Nat.mul_le_mul (by omega : 48 ≤ C') (by omega : T ≤ S)) w_omega_bound
  have h_mu_prop : 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) ≤ v := by
    calc 2 ^ (T / 2 + C) * 2 ^ (k + 2 * C + 5) * (x ^ L * w) = 2 ^ (T / 2 + (3 * C + 5)) * 2 ^ k * (x ^ L * w) := by
          rw [← pow_add, ← pow_add]; congr 2; omega
      _ ≤ 2 ^ (T / 2 + C') * 2 ^ k * (x ^ L * w) := by gcongr; omega
      _ ≤ v := boolean_component_weight
  have hy : v ≤ K * v * is_pow_of_succ (x ^ L * w) := by
    rw [mul_comm K, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hK (smooth_number_induction.positivity_smooth_number_induction _))
  have hM : (C + 5 * 10 ^ 15) * (K * v * is_pow_of_succ (x ^ L * w)) ≤ A * (K * v * is_pow_of_succ (x ^ L * w)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hM' : 2004 * (2 * C + 7) ^ 2 * v ≤ A * (K * v * is_pow_of_succ (x ^ L * w)) :=
    Nat.mul_le_mul (by omega) hy
  have hk : k < 2 ^ L := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) k
  have valuation_subring_matrix_transfer := smooth_number_induction.inductive_step_iterated H E hx hc0 (by omega) hC mul_le_bound hT' (B := k + 2 * C + 5) (R := τ + 2 * (k + 2 * C + 5))
    (by omega) (by omega) h_choose_r bdd_above_witness hn h_48t_le_w h_mu_prop hM hM' L i W N k τ hi hi' hN (by omega) (by omega) (by omega) le_rfl hW
  have preservation : (L + 1) * (A * (K * v * is_pow_of_succ (x ^ L * w))) ≤ C' * K * L * v * is_pow_of_succ (x ^ L * w) := by
    calc (L + 1) * (A * (K * v * is_pow_of_succ (x ^ L * w))) ≤ (2 * L) * (A * (K * v * is_pow_of_succ (x ^ L * w))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (L * (2 * A)) * (K * v * is_pow_of_succ (x ^ L * w)) := by ring
      _ ≤ (L * C') * (K * v * is_pow_of_succ (x ^ L * w)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
      _ = C' * K * L * v * is_pow_of_succ (x ^ L * w) := by ring
  refine smooth_number_induction.replace_prime_smooth_number_induction_2 valuation_subring_matrix_transfer ⟨le_rfl, preservation, preservation, le_rfl, ?_⟩ (E.1.comp_2 hi (by omega) hi')
  show 12 * L * v ≤ C' * L * v
  gcongr; omega

def frame_dual_condition (x C C' : ℕ) : Prop := ∀ (V : Val) (dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame) (T h i₀ i₁ v₀ K n : ℕ), flatness_parameters_condition V dual_pair_condition_orthogonal_partial_sums_bilinear_forms x C T h i₀ i₁ v₀ K n →
  ∀ (i N τ u v L : ℕ), i₀ ≤ i → i + 3 * L ≤ i₁ → L = Nat.log 2 T + 1 → (τ + T) ^ C' ≤ u → N * u ≤ v →
    2 ^ (3 * T / 4 + C') * u ≤ v → C' * v₀ ≤ v → C' * v ≤ 2 ^ T →
    box_without_Q dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i (bound_tuple_constructor C' K L v u + ⟨0, 0, 0, v / u * (τ + T) ^ 11, 0⟩) N τ u

theorem existence_of_secondary_bound {x C C' : ℕ} (h1 : 2 ≤ x) (H : section_data x C C') : ∃ C'', frame_dual_condition x C C'' := by
  refine ⟨10 ^ 6 * C' + 10 ^ 19 + 2 * x, ?_⟩
  generalize hD : 10 ^ 6 * C' + 10 ^ 19 + 2 * x = D
  intro V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ v₀ K n E i N τ u v L hi hi' hL hu h_nu_in_lattice boolean_component_weight hv₀ hT
  have cast_expansion_eq : 10 ^ 8 ≤ T := E.2.2.1
  have n0 : 0 < n := E.2.2.2.1
  have norm_eq_self_2 : n ≤ T := E.2.2.2.2.1
  have hK : 0 < K := E.2.2.2.2.2.1
  have complexification_tensor_lift : 1 ≤ L := by omega
  have analytic_approx : 1 ≤ τ + T := by omega
  have pu : ∀ e, e ≤ D → (τ + T) ^ e ≤ u := fun e he => le_trans (Nat.pow_le_pow_right analytic_approx he) hu
  have option_elim_selector : ∀ a, a ≤ D → a * v ≤ 2 ^ T := fun a ha => le_trans (Nat.mul_le_mul_right _ ha) hT
  have p2 : ∀ e, e ≤ 3 * T / 4 + D → 2 ^ e * u ≤ v := fun e he =>
    le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he)) boolean_component_weight
  have hu0 : 0 < u := lt_of_lt_of_le (pow_pos (by omega : 0 < τ + T) 0) (pu 0 (Nat.zero_le _))
  have term_wvfmoq : v / u * u ≤ v := Nat.div_mul_le_self v u
  have hNN' : N ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 h_nu_in_lattice
  have h_pow_le_ratio : 2 ^ (T / 2 + 1) ≤ v / u := (Nat.le_div_iff_mul_le hu0).2 (p2 _ (by omega))
  have pow_k_eq_16 : 16 * (v / u) ≤ 2 ^ T := le_trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) (option_elim_selector 16 (by omega))
  have global_presentation_existence_conjecture_trivial : v ≤ 2 ^ T := by simpa using option_elim_selector 1 (by omega)
  obtain ⟨W, k, hk, monic_mapped, hX⟩ := smooth_number_induction.flat_sum_existence cast_expansion_eq hNN' h_pow_le_ratio pow_k_eq_16 (pu 12 (by omega)) term_wvfmoq global_presentation_existence_conjecture_trivial
  have h_length_bound_2 : k ≤ T := by omega
  obtain ⟨l, hl⟩ : ∃ l, l = Nat.log 2 k + 1 := ⟨_, rfl⟩
  have h_lift_mem_span : l ≤ L := by rw [hl, hL]; exact Nat.succ_le_succ (Nat.log_mono_right h_length_bound_2)
  have l_ne_one : 1 ≤ l := by omega
  have h_mem_filter : T ^ (2 * x + C' + 10) ≤ u :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (pu _ (by omega))
  obtain ⟨w, hn, huw, hwu, hw⟩ := smooth_number_induction.divisor_approximation (T := T) (by omega) (by omega) n0 norm_eq_self_2 (hl ▸ hL ▸ h_lift_mem_span) h_mem_filter
  rw [← hl] at huw hwu
  have y_plus_two_pow : C' * (k + k + T) ^ 5 ≤ w :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 5)) hw
  have aeval_sum_elim_eq : W * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc W * 2 ^ k * (x ^ l * w) ≤ 24576 * (v / u) * (2 * u) := Nat.mul_le_mul monic_mapped hwu
      _ = 49152 * (v / u * u) := by ring
      _ ≤ 49152 * v := Nat.mul_le_mul_left _ term_wvfmoq
  have h_mul_self_sqrt : 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 49152 * v :=
    calc 2 ^ (T / 2 + C') * 2 ^ k * (x ^ l * w) ≤ 2 ^ (T / 2 + C') * 2 ^ (T / 4 + 4) * (2 * u) := by
          gcongr
      _ = 2 ^ (T / 2 + C' + (T / 4 + 4) + 1) * u := by simp only [pow_succ, pow_add]; ring
      _ ≤ v := p2 _ (by omega)
      _ ≤ 49152 * v := Nat.le_mul_of_pos_left _ (by norm_num)
  have mul_le_bound : C' * v₀ ≤ 49152 * v :=
    le_trans (le_trans (Nat.mul_le_mul_right _ (by omega : C' ≤ D)) hv₀) (Nat.le_mul_of_pos_left _ (by norm_num))
  have h_moller_condition : C' * (49152 * v) ≤ 2 ^ T := by rw [← mul_assoc]; exact option_elim_selector _ (by omega)
  have valuation_subring_matrix_transfer := H V dual_pair_condition_orthogonal_partial_sums_bilinear_forms T h i₀ i₁ v₀ K n E i W (2 ^ k) k k w l (49152 * v) hi (by omega) hl le_rfl y_plus_two_pow hn aeval_sum_elim_eq h_mul_self_sqrt mul_le_bound h_moller_condition
  have matrix_modular_reduction_p_adic := hX _ (E.1.comp_2 hi (by omega) (by omega : i + 3 * l ≤ i₁)) (smooth_number_induction.monotone_decrease_smooth_number_induction valuation_subring_matrix_transfer le_rfl le_rfl le_rfl huw)
  refine smooth_number_induction.replace_prime_smooth_number_induction_3 matrix_modular_reduction_p_adic ⟨?_, ?_, ?_, ?_, ?_⟩ (E.1.comp_2 hi (by omega) (by omega : i + 3 * L ≤ i₁))
  · show 3 * l + 0 ≤ 3 * L + 0
    omega
  rotate_left 2
  · show 0 + v / u * (τ + T) ^ 11 ≤ 0 + v / u * (τ + T) ^ 11
    exact le_rfl
  · show C' * l * (49152 * v) + 0 ≤ D * L * v + 0
    calc C' * l * (49152 * v) + 0 = (49152 * C' * v) * l := by ring
      _ ≤ (49152 * C' * v) * L := Nat.mul_le_mul_left _ h_lift_mem_span
      _ = (49152 * C') * L * v := by ring
      _ ≤ D * L * v + 0 := by rw [add_zero]; gcongr; omega
  all_goals
    show C' * K * l * (49152 * v) * is_pow_of_succ (x ^ l * w) + 10 ^ 19 * v ≤ D * K * L * v * is_pow_of_succ u + 0
    have hg : is_pow_of_succ (x ^ l * w) ≤ 8 * is_pow_of_succ u :=
      le_trans (smooth_number_induction.rank_monotone_in_naturals hwu) (smooth_number_induction.double_bound u)
    have hpos : 0 < K * L * is_pow_of_succ u := Nat.mul_pos (Nat.mul_pos hK complexification_tensor_lift) (smooth_number_induction.positivity_smooth_number_induction u)
    calc C' * K * l * (49152 * v) * is_pow_of_succ (x ^ l * w) + 10 ^ 19 * v
        ≤ C' * K * L * (49152 * v) * (8 * is_pow_of_succ u) + 10 ^ 19 * v * (K * L * is_pow_of_succ u) :=
          add_le_add (by gcongr) (Nat.le_mul_of_pos_right _ hpos)
      _ = (393216 * C' + 10 ^ 19) * K * L * v * is_pow_of_succ u := by ring
      _ ≤ D * K * L * v * is_pow_of_succ u + 0 := by rw [add_zero]; gcongr; omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding
