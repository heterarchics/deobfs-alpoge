module

public import Proofs.star_iteration_step
public import Proofs.fiber_card_iteration_bound
import Proofs.permutation_arithmetic_bound
import Proofs.cardinality_approximation_bounds
import Proofs.bounded_approximation_arrays_2
import Proofs.rational_point_constants

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D D' D'' : Type} [Fintype D] [Fintype D'] [Fintype D''] {hyp : filter_family_structure → parameter_tuple_circuit_complexity_encoding → ℕ → Prop}

lemma inductive_step_bounded_approximation_arrays.Le_refl : inductive_step_bounded_approximation_arrays hyp D D 0 1 1 := step_iff_forall_exists.2 fun c => ⟨c + 1, 0, inductive_step_condition_bounded_approximation_arrays.Le_refl c⟩

lemma inductive_step_bounded_approximation_arrays.trans {e e' l l' w w'} (h : inductive_step_bounded_approximation_arrays hyp D D' e l w) (h' : inductive_step_bounded_approximation_arrays hyp D' D'' e' l' w') (h_last_bound : 0 ≤ l) (hl : 0 ≤ l')
    (hw0 : 0 < w) (hw : w ≤ 1) : inductive_step_bounded_approximation_arrays hyp D D'' (e + e') (l' * l) (w' * w) := by
  refine step_iff_forall_exists.2 fun c => ?_
  obtain ⟨a, f, first⟩ := step_iff_forall_exists.1 h c
  obtain ⟨b, g, second⟩ := step_iff_forall_exists.1 h' a
  obtain ⟨m, t, hc⟩ := packing_constraint_exists h_last_bound hl hw0 a b
  exact ⟨t, g + f, first.trans second hc h_last_bound hw0.le hw⟩

theorem witt_vector_sigma_fin_construction (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) : inductive_step_bounded_approximation_arrays hyp D (Σ _ : D, Fin r) 0 2 1 :=
  step_iff_forall_exists.2 fun c => (exists_parameter_for_hypothesis D hr c).imp fun t h => ⟨0, h⟩

theorem witt_vector_main_existence (hh : ∀ 𝓕 p j, hyp 𝓕 p j → local_satisfiability 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ∧
    inductive_step_bounded_approximation_arrays hyp D D' 1 (1 - (40960 : ℝ)⁻¹) (1 / 2) := by
  obtain ⟨σ, pos, size, move⟩ := sigma_existence_with_bounds hh D hD
  exact ⟨nonvanishing_product_condition_index_type D (Fin σ), inferInstance, pos, size, step_iff_forall_exists.2 move⟩

theorem witt_vector_group_action_bound (D : Type) {G₁ G : Type} [Fintype D] [Fintype G₁] [Fintype G] [Nonempty G₁] [Nonempty G]
    {k lam β ld : ℕ} (hk : 2 ^ k ≤ 4 * card D) (port : D × Bool ↪ bool_vec k) {f₁ : G₁ → Equiv.Perm (bool_vec k)}
    {fl : G → Equiv.Perm (bool_vec k)} (hh : ∀ 𝓕 p j, hyp 𝓕 p j → group_local_satisfiability 𝓕 p j fl β ld)
    (hR : approximable_set_matroid_filtration_valuation f₁ (card G) β (ld + 1) lam) : inductive_step_bounded_approximation_arrays hyp D (structure_compatibility_and_submodule_decomposition G₁ G) 1 (192 * lam + 24) 1 :=
  step_iff_forall_exists.2 (existence_of_t_and_f_bounded_approximation_arrays_2 D hk port hh hR)

lemma complement_implies_zeta_complement {e l w} (h : inductive_step_bounded_approximation_arrays hyp D D e l w) (hl : l ≤ 1 / 8) (hw : w ≤ 1 / 2) : ∃ c f, specialization_data_local_embedding_approximation hyp D c f e := by
  obtain ⟨c, f, move⟩ := step_iff_forall_exists.1 h 0
  obtain ⟨C, hC⟩ := move.complement_implies_zeta_complement hl hw
  exact ⟨C, f, hC⟩

private lemma witt_vector_iterated_existence (hh : ∀ 𝓕 p j, hyp 𝓕 p j → local_satisfiability 𝓕 p j) (D : Type) [Fintype D] (hD : 0 < card D) (j : ℕ) :
    ∃ (D' : Type) (_ : Fintype D'), 0 < card D' ∧ 40960 * card D' ≤ (40960 * card D) ^ 5 ^ j ∧
      inductive_step_bounded_approximation_arrays hyp D D' j ((1 - (40960 : ℝ)⁻¹) ^ j) ((1 / 2) ^ j) := by
  induction j with
  | zero => exact ⟨D, inferInstance, hD, (pow_one _).ge, by simpa only [pow_zero] using inductive_step_bounded_approximation_arrays.Le_refl⟩
  | succ j ih =>
    obtain ⟨D', _, pos, size, move⟩ := ih
    obtain ⟨D'', _, pos', y_plus_log_u_size, perm_invariant_step_sum⟩ := witt_vector_main_existence hh D' pos
    refine ⟨D'', inferInstance, pos', y_plus_log_u_size.trans ?_, ?_⟩
    · rw [pow_succ 5 j, pow_mul]
      exact Nat.pow_le_pow_left size 5
    · rw [pow_succ' (1 - _), pow_succ' (1 / 2)]
      exact move.trans perm_invariant_step_sum (by positivity) (by norm_num) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))

private lemma witt_vector_arithmetic_bound {e p k g d : ℕ} (he : 2 ≤ e) (hk : (2 + 2 * (6 * e + 2) * p + 4 * p) ^ 2 ≤ k)
    (hg : g ^ (2 * p) ≤ 2 ^ k) (hd : e * d ≤ (e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) : 2 * d ≤ 2 ^ k := by
  have root := Nat.le_sqrt'.2 hk
  have exponent : (e * 6 + 2 * (k.sqrt + 1)) * (2 * p) ≤ k := by
    refine le_trans ?_ (Nat.sqrt_le k)
    nlinarith [Nat.mul_le_mul_right k.sqrt root, Nat.mul_le_mul_left (2 * (6 * e + 2) * p) (by omega : 1 ≤ k.sqrt)]
  have base : e * 6 * 4 ^ (k.sqrt + 1) ≤ 2 ^ (e * 6 + 2 * (k.sqrt + 1)) := by
    rw [pow_add 2, pow_mul 2 2]
    exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  have main_uniform_bounded_frequency : (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) ≤ 2 ^ k :=
    (Nat.pow_le_pow_left base _).trans (by rw [← pow_mul]; exact pow_two_mono_sorting_network_permutation_bounds exponent)
  refine (Nat.mul_le_mul_right _ he).trans (hd.trans ((Nat.pow_le_pow_iff_left two_ne_zero).1 ?_))
  calc ((e * (6 * (4 ^ (k.sqrt + 1) * g))) ^ p) ^ 2 = (e * 6 * 4 ^ (k.sqrt + 1)) ^ (2 * p) * g ^ (2 * p) := by
        rw [← pow_mul, mul_comm p, ← mul_pow, mul_assoc, mul_assoc]
    _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul main_uniform_bounded_frequency hg
    _ = (2 ^ k) ^ 2 := (sq _).symm

private lemma witt_vector_sigma_embedding_existence {k : ℕ} (hD : 0 < card D) (hk : 2 * card D ≤ 2 ^ k) :
    ∃ r, 0 < r ∧ 2 ^ k ≤ 4 * card (Σ _ : D, Fin r) ∧ Nonempty ((Σ _ : D, Fin r) × Bool ↪ bool_vec k) := by
  have pos := Nat.div_pos hk (by omega)
  have low := Nat.mul_div_le (2 ^ k) (2 * card D)
  have high := Nat.lt_mul_div_succ (2 ^ k) (by omega : 0 < 2 * card D)
  generalize 2 ^ k / (2 * card D) = r at pos low high
  have card_sigma_fin : card (Σ _ : D, Fin r) = card D * r := by simp
  have bool_vec_card : card (bool_vec k) = 2 ^ k := by simp
  refine ⟨r, pos, ?_, Function.Embedding.nonempty_of_card_le ?_⟩
  · rw [card_sigma_fin]
    nlinarith
  · rw [Fintype.card_prod, card_sigma_fin, bool_vec_card, Fintype.card_bool]
    linarith

theorem iterate_preserves (hC : uniform_bounded_frequency) : main_existence_bounded_approximation_arrays := by
  intro C
  obtain ⟨lam, hC⟩ := hC C
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (16 * (192 * lam + 24)))
    (by norm_num : 1 - (40960 : ℝ)⁻¹ < 1)
  rw [lt_div_iff₀ (by positivity)] at hj
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hj
    linarith [lam.cast_nonneg (α := ℝ)]
  have pair_of_fin2 : (1 / 2 : ℝ) ^ j ≤ 1 / 2 := pow_le_of_le_one (by norm_num) (by norm_num) hj0
  refine ⟨2 * 5 ^ j, (2 + 2 * (6 * 40960 + 2) * 5 ^ j + 4 * 5 ^ j) ^ 2, fun k hk G _ fl β ld hG h_g_le_k hβ h_log_nonneg_19 => ?_⟩
  obtain ⟨f₁, main_uniform_bounded_frequency⟩ := hC k (k.sqrt + 1) (card G) β (ld + 1) (Nat.lt_succ_sqrt k).le hβ h_log_nonneg_19
  have : Nonempty (Fin (2 * 4 ^ (k.sqrt + 1))) := ⟨⟨0, by positivity⟩⟩
  have : Nonempty G := Fintype.card_pos_iff.1 hG
  have frobenius_convergence : card (structure_compatibility_and_submodule_decomposition (Fin (2 * 4 ^ (k.sqrt + 1))) G) = 6 * (4 ^ (k.sqrt + 1) * card G) := by
    rw [card_eq_triple_product, Fintype.card_fin]
    ring
  have h_pos_bound_2 : 0 < 4 ^ (k.sqrt + 1) * card G := by positivity
  obtain ⟨D, _, pos, size, stars⟩ := witt_vector_iterated_existence (hyp := fun 𝓕 p j => local_satisfiability 𝓕 p j ∧ group_local_satisfiability 𝓕 p j fl β ld)
    (fun _ _ _ => And.left) (structure_compatibility_and_submodule_decomposition (Fin (2 * 4 ^ (k.sqrt + 1))) G) (by omega) j
  obtain ⟨r, hr, fill, ⟨port⟩⟩ := witt_vector_sigma_embedding_existence pos (witt_vector_arithmetic_bound (by norm_num) hk h_g_le_k (frobenius_convergence ▸ size))
  have round := (stars.trans (witt_vector_sigma_fin_construction D hr) (by positivity) two_pos.le (by positivity) (by linarith)).trans
    (witt_vector_group_action_bound _ fill port (fun _ _ _ => And.right) main_uniform_bounded_frequency) (by positivity) (by positivity) (by positivity) (by linarith)
  obtain ⟨c, f, h⟩ := complement_implies_zeta_complement round (by linarith) (by linarith)
  exact ⟨_, inferInstance, c, f, _, by omega, h⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
