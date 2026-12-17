module

public import Proofs.recursive_construction_bound
public import Proofs.weight_sum_box_counting

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_relation
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma nat_div_mul_bound_box_counting_inequalities_2 {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 := Nat.mul_le_mul_left b (Nat.div_pos h hb)
  rw [mul_assoc]; rw [mul_add] at h1; omega

lemma bounded_set_condition_under_arithmetic_hypotheses {K x C C₀ C₀' β w h prime_ideal_with_homogeneous_conditions : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ prime_ideal_with_homogeneous_conditions)
    (h1 : 256 * C * h ≤ C₀ * (prime_ideal_with_homogeneous_conditions * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (parameter_tuple_construction K (x + 1) C₀ C₀' β w).tendsto_cubic_bound h (C * prime_ideal_with_homogeneous_conditions) (prime_ideal_with_homogeneous_conditions / (8 * (x + 2))) := by
  have c1 : 1 ≤ C ^ 2 := Nat.one_le_pow _ _ (by omega)
  have c2 : 32 ≤ C₀' := le_trans (show C₀ ≥ 32 by omega) (((Nat.le_add_right _ β).trans
    (Nat.le_mul_of_pos_left _ (by positivity))).trans h3)
  have hσ := nat_div_mul_bound_box_counting_inequalities_2 (by omega) (hC.trans hN)
  have he := nat_div_mul_bound_box_counting_inequalities_2 (a := C₀ * w) (b := 32) (by omega) (by nlinarith)
  have hζ := nat_div_mul_bound_box_counting_inequalities_2 (a := C₀' * w) (b := 32) (by omega) (by nlinarith)
  simp only [parameter_tuple_circuit_complexity_encoding.tendsto_cubic_bound, parameter_tuple_construction]
  generalize prime_ideal_with_homogeneous_conditions / (8 * (x + 2)) = σ, C₀ * w / 32 = e, C₀' * w / 32 = ζ at *
  constructor
  · refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 2048 * (x + 2) by omega)
    have a1 := Nat.mul_le_mul he hσ
    have a2 := Nat.mul_le_mul_right h hC
    have a3 := Nat.mul_le_mul_right (C * prime_ideal_with_homogeneous_conditions) hC
    have a_le_t_minus_invR_times_J_with_Q := Nat.mul_le_mul (Nat.mul_le_mul_right prime_ideal_with_homogeneous_conditions h2) hw
    linarith
  · have a1 : C ^ 2 * ((C₀ + β) * (prime_ideal_with_homogeneous_conditions * w)) ≤ 4 * (ζ * σ) := by
      refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 256 * (x + 2) by omega)
      have box_power := Nat.mul_le_mul hζ hσ
      have box_scalar_multiple := Nat.mul_le_mul_right (w * prime_ideal_with_homogeneous_conditions) h3
      linarith
    have a2 : 4 * h ≤ (C₀ + β) * (prime_ideal_with_homogeneous_conditions * w) :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) (h1.trans (Nat.mul_le_mul_right _ (by omega)))
    have a3 := Nat.mul_le_mul_right ((C₀ + β) * (prime_ideal_with_homogeneous_conditions * w)) (show 1 + 4 * (x + 1) * C ≤ C ^ 2 by nlinarith)
    linarith

lemma predicate_monotone_in_s [Val] {D i x w s s' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (h : multilinear_computation_existence D i p x w s) (e : s ≤ s') : multilinear_computation_existence D i p x w s' :=
  let ⟨A, a, b, c⟩ := h
  ⟨A, fun t => degree_monotone_circuit_complexity_encoding (a t) e,
    fun t y => ⟨(b t y).1, (b t y).2.trans (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ e))⟩, c⟩

lemma box_card_substitution_box_counting_inequalities_2 [Val] {T : ℕ} {Q J coproduct_type Kv kv_type : Type} [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv] [Fintype kv_type]
    {dual_basis_structure_galois_valuation_descent : Frame} {h i : ℕ} {p : box_parameter} (ratio_le_sum_cross : card Kv ≤ card kv_type)
    (H : Box dual_basis_structure_galois_valuation_descent h i p (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := kv_type))) :
    Box dual_basis_structure_galois_valuation_descent h i p (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ratio_le_sum_cross
  refine (Box.use (factorization_property_circuit_complexity_encoding.comp (fun y r => r.2.2.elim (fun c => y (r.1, r.2.1, .inl c)) fun l =>
    (Function.partialInv e l).elim 0 fun k => y (r.1, r.2.1, .inr k)) ?_) H).congr fun y => ?_
  · rintro ⟨q, j, c | l⟩
    · exact .G_base_variable _
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [(depends_on_single_coord.G_base_variable (q, j, .inl (.inl true))).map fun _ => 0, .G_base_variable _]
  · refine prod_congr rfl fun g _ => prod_congr rfl fun q _ => prop_to_field_indicator_iff (and_congr_right' ?_)
    refine forall₃_congr fun a b _ => ⟨fun H l => ?_, fun H k => ?_⟩
    · simp only [Sum.elim_inr]
      cases Function.partialInv e l
      exacts [rfl, H _]
    · simpa only [Sum.elim_inr, Function.partialInv_left e.injective, Option.elim_some] using H (e k)

lemma exists_power_bound_for_exponent_pair (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨t₀, H⟩ := @polynomial_le_exponential_eventually Val.nil_list (8 * (64 * l ^ 2 + 1)) (5 * e)
  have h := H (t₀ + 1) (by omega)
  generalize ht : t₀ + 1 = t at h
  refine ⟨2 ^ t, 2 * t + 5, ?_, le_trans ?_ h⟩
  · have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    rw [pow_add, pow_mul']
    nlinarith
  · rw [pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    generalize 64 * l ^ 2 = B
    calc B * (2 * t + 5 + 1) ^ 5 ≤ (B + 1) ^ 5 * (8 * t) ^ 5 :=
          Nat.mul_le_mul ((Nat.le_succ _).trans (Nat.le_self_pow (by omega) _)) (Nat.pow_le_pow_left (by omega) _)
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left (by linarith) _

lemma sq_le_two_pow_approximation_growth_bounds {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have h1 : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  rw [pow_succ] at h2
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul (by omega) (by omega)
    _ = _ := by ring

lemma box_extend_same_offset {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  have u1 : W * N * w ≤ W * N * s := Nat.mul_le_mul_left _ hs
  have primrec_snd_unpair : W * N ≤ W * N * s := Nat.le_mul_of_pos_right _ (by omega)
  have witt_vector_generator_root_height_bounds_3_2 := (Nat.mul_le_mul_right (W * N * s) hC).trans_eq hU
  have u4 := Nat.mul_le_mul_left E u1
  have h_snd_bound := Nat.mul_le_mul_left E primrec_snd_unpair
  have h_inv_pow6_lower := Nat.mul_le_mul_left B u1
  have h_u_pow_7_le_one := Nat.mul_le_mul_left (E * R) primrec_snd_unpair
  constructor <;> linarith [(W * N * s).zero_le, (E * (W * N * s)).zero_le, (B * (W * N * s)).zero_le]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.matrix_reduction_relation
