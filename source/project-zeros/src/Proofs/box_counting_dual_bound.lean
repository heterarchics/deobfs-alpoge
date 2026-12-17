module
public import Proofs.recursive_decomposition_step
public import Proofs.box_weight_sum

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma nat_div_mul_bound_box_counting_inequalities_3 {a b : ℕ} (hb : 0 < b) (h : b ≤ a) : a ≤ 2 * b * (a / b) := by
  have h1 := Nat.lt_mul_div_succ a hb
  have h2 : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b (Nat.div_pos h hb)
  nlinarith

lemma bound_under_conditions {K x C C₀ C₀' β w h analytic_polynomial_approximation : ℕ} (hC : 8 * (x + 2) ≤ C) (hw : 1 ≤ w) (hN : C ≤ analytic_polynomial_approximation)
    (h1 : 256 * C * h ≤ C₀ * (analytic_polynomial_approximation * w)) (h2 : 512 * C ^ 2 ≤ C₀) (h3 : 256 * C ^ 2 * (x + 2) * (C₀ + β) ≤ C₀') :
    (parameter_tuple_construction K (x + 1) C₀ C₀' β w).parameter_constraints_modular_lift_approximations h (C * analytic_polynomial_approximation) (analytic_polynomial_approximation / (8 * (x + 2))) := by
  have hx : 8 * (x + 2) ≤ analytic_polynomial_approximation := hC.trans hN
  have hσ := nat_div_mul_bound_box_counting_inequalities_3 (a := analytic_polynomial_approximation) (b := 8 * (x + 2)) (by omega) hx
  have intro_hypothesis_4 : 1 + 4 * (x + 1) * C ≤ C ^ 2 := by
    have := Nat.mul_le_mul_right C hC
    nlinarith
  have spectrum_map_comp : 16 ≤ C := by omega
  have valuation_compat_3 : 32 ≤ C₀ * w := by
    have : 512 ≤ 512 * C ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)
    exact (show 32 ≤ C₀ by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have map_alg_ne_zero : 32 ≤ C₀' * w := by
    have hp : 0 < C ^ 2 * (x + 2) * (C₀ + β) := Nat.mul_pos (Nat.mul_pos (pow_pos (by omega) 2) (by omega)) (by omega)
    have he : 256 * C ^ 2 * (x + 2) * (C₀ + β) = 256 * (C ^ 2 * (x + 2) * (C₀ + β)) := by ring
    exact (show 32 ≤ C₀' by omega).trans (Nat.le_mul_of_pos_right _ hw)
  have hE := nat_div_mul_bound_box_counting_inequalities_3 (a := C₀ * w) (b := 32) (by norm_num) valuation_compat_3
  have one_point_weighted_sum_probabilistic_independence_bounds := nat_div_mul_bound_box_counting_inequalities_3 (a := C₀' * w) (b := 32) (by norm_num) map_alg_ne_zero
  simp only [parameter_tuple_circuit_complexity_encoding.parameter_constraints_modular_lift_approximations, parameter_tuple_construction]
  generalize analytic_polynomial_approximation / (8 * (x + 2)) = σ at hσ ⊢
  generalize C₀ * w / 32 = E at hE ⊢
  generalize C₀' * w / 32 = Z at one_point_weighted_sum_probabilistic_independence_bounds ⊢
  constructor
  · have key : 2048 * (x + 2) * (h + 2 * (C * analytic_polynomial_approximation)) ≤ 2048 * (x + 2) * (E * σ) :=
      calc 2048 * (x + 2) * (h + 2 * (C * analytic_polynomial_approximation)) = 2048 * (x + 2) * h + 4096 * (x + 2) * (C * analytic_polynomial_approximation) := by ring
        _ ≤ 256 * C * h + 512 * C * (C * analytic_polynomial_approximation) :=
          Nat.add_le_add (Nat.mul_le_mul_right h (by omega)) (Nat.mul_le_mul_right _ (by omega))
        _ ≤ C₀ * (analytic_polynomial_approximation * w) + C₀ * analytic_polynomial_approximation * w := by
          refine Nat.add_le_add h1 ?_
          calc 512 * C * (C * analytic_polynomial_approximation) = 512 * C ^ 2 * analytic_polynomial_approximation := by ring
            _ ≤ C₀ * analytic_polynomial_approximation := Nat.mul_le_mul_right analytic_polynomial_approximation h2
            _ ≤ C₀ * analytic_polynomial_approximation * w := Nat.le_mul_of_pos_right _ hw
        _ = C₀ * w * analytic_polynomial_approximation * 2 := by ring
        _ ≤ 2 * 32 * E * (2 * (8 * (x + 2)) * σ) * 2 := Nat.mul_le_mul_right 2 (Nat.mul_le_mul hE hσ)
        _ = 2048 * (x + 2) * (E * σ) := by ring
    exact Nat.le_of_mul_le_mul_left key (by omega)
  · have galois_division_valuation : C ^ 2 * ((C₀ + β) * w * analytic_polynomial_approximation) ≤ 4 * (Z * σ) := by
      have key : 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * analytic_polynomial_approximation)) ≤ 256 * (x + 2) * (4 * (Z * σ)) :=
        calc 256 * (x + 2) * (C ^ 2 * ((C₀ + β) * w * analytic_polynomial_approximation)) = 256 * C ^ 2 * (x + 2) * (C₀ + β) * (w * analytic_polynomial_approximation) := by ring
          _ ≤ C₀' * (w * analytic_polynomial_approximation) := Nat.mul_le_mul_right _ h3
          _ = C₀' * w * analytic_polynomial_approximation := by ring
          _ ≤ 2 * 32 * Z * (2 * (8 * (x + 2)) * σ) := Nat.mul_le_mul one_point_weighted_sum_probabilistic_independence_bounds hσ
          _ = 256 * (x + 2) * (4 * (Z * σ)) := by ring
      exact Nat.le_of_mul_le_mul_left key (by omega)
    have key : 4 * (h + (C₀ + β) * (x + 1) * w * (C * analytic_polynomial_approximation)) ≤ 4 * (Z * σ) :=
      calc 4 * (h + (C₀ + β) * (x + 1) * w * (C * analytic_polynomial_approximation))
          = 4 * h + 4 * (x + 1) * C * ((C₀ + β) * w * analytic_polynomial_approximation) := by ring
        _ ≤ (C₀ + β) * w * analytic_polynomial_approximation + 4 * (x + 1) * C * ((C₀ + β) * w * analytic_polynomial_approximation) := by
          refine Nat.add_le_add_right ?_ _
          calc 4 * h ≤ 256 * C * h := Nat.mul_le_mul_right h (by omega)
            _ ≤ C₀ * (analytic_polynomial_approximation * w) := h1
            _ ≤ (C₀ + β) * (analytic_polynomial_approximation * w) := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
            _ = (C₀ + β) * w * analytic_polynomial_approximation := by ring
        _ = (1 + 4 * (x + 1) * C) * ((C₀ + β) * w * analytic_polynomial_approximation) := by ring
        _ ≤ C ^ 2 * ((C₀ + β) * w * analytic_polynomial_approximation) := Nat.mul_le_mul_right _ intro_hypothesis_4
        _ ≤ 4 * (Z * σ) := galois_division_valuation
    exact Nat.le_of_mul_le_mul_left key (by omega)

lemma monotone_in_s_box_counting_inequalities [Val] {D i x w s s' : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (h : multilinear_computation_existence D i p x w s) (e : s ≤ s') : multilinear_computation_existence D i p x w s' := by
  obtain ⟨A, h1, h2, h3⟩ := h
  refine ⟨A, fun b => degree_monotone_circuit_complexity_encoding (h1 b) e, fun b y => ⟨(h2 b y).1, (h2 b y).2.trans ?_⟩, h3⟩
  exact pow_le_pow_right₀ (by norm_num) (by omega)

lemma box_card_substitution_box_counting_inequalities_3 [Val] {T : ℕ} {Q J coproduct_type Kv kv_type : Type} [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv] [Fintype kv_type]
    {dual_pair_condition_orthogonal_partial_sums_bilinear_forms : Frame} {h i : ℕ} {p : box_parameter} (boolean_component_weight : card Kv ≤ card kv_type)
    (H : Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := kv_type))) :
    Box dual_pair_condition_orthogonal_partial_sums_bilinear_forms h i p (product_with_bool_split (T := T) (Q := Q) (J := J) (coproduct_type := coproduct_type) (Kv := Kv)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le boolean_component_weight
  let r : (Q × J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F) → Q × J × ((Bool ⊕ coproduct_type) ⊕ kv_type) → F := fun y c =>
    Sum.elim (fun t => y (c.1, c.2.1, .inl t))
      (fun k' => (Function.partialInv e k').elim 0 fun k => y (c.1, c.2.1, .inr k)) c.2.2
  have hr : ∀ c, depends_on_single_coord (r · c) := by
    rintro ⟨q, j, t | k'⟩
    · exact ⟨(q, j, .inl t), id, fun _ => rfl⟩
    · cases hk : Function.partialInv e k' with
      | none => exact ⟨(q, j, .inl (.inl true)), fun _ => 0, fun y => by simp [r, hk]⟩
      | some k => exact ⟨(q, j, .inr k), id, fun y => by simp [r, hk]⟩
  have H' := Box.use (decomposition_property_circuit_complexity_encoding_4.comp r hr) H
  have hp : p + (⟨0, 0, 0 + 0, 0, 0⟩ : box_parameter) = p := by cases p; rfl
  rw [hp] at H'
  refine Box.congr H' fun x => ?_
  simp only [product_with_bool_split]
  refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => ?_
  simp only [well_typed_assignment]
  congr 1
  apply propext
  refine and_congr Iff.rfl (forall₂_congr fun a b => imp_congr_right fun _ => ?_)
  constructor
  · intro H k'
    cases hk : Function.partialInv e k' with
    | none => simp [r, hk]
    | some k => simp [r, hk, H]
  · intro H k
    simpa [r, Function.partialInv_left e.injective] using H (e k)

lemma exists_power_of_two_bound (e l : ℕ) : ∃ x j : ℕ, 100 * (x + 2) ^ 2 ≤ 2 ^ j * 64 ∧ (64 * l ^ 2 * (j + 1) ^ 5) ^ e ≤ x := by
  obtain ⟨b₀, hb⟩ := @polynomial_dominated_by_exponential Val.sub_base_case (64 * l ^ 2 + 6) (6 * e)
  have ht : b₀ ≤ max b₀ 1 := le_max_left _ _
  have height_eq_one_when_in_ring : 1 ≤ max b₀ 1 := le_max_right _ _
  generalize max b₀ 1 = t at ht height_eq_one_when_in_ring
  refine ⟨2 ^ t, 2 * t + 5, ?_, ?_⟩
  · have h1 : 1 ≤ 2 ^ t := Nat.one_le_two_pow
    have h2 : 2 ^ (2 * t + 5) = (2 ^ t) ^ 2 * 32 := by rw [pow_add, pow_mul']; norm_num
    rw [h2]
    nlinarith
  · have hk : 6 * t ≤ (64 * l ^ 2 + 6) * t := Nat.mul_le_mul_right t (by omega)
    have hk' : 64 * l ^ 2 ≤ (64 * l ^ 2 + 6) * t := by nlinarith
    calc (64 * l ^ 2 * (2 * t + 5 + 1) ^ 5) ^ e
        ≤ (((64 * l ^ 2 + 6) * t + 2) ^ 6) ^ e := by
          refine Nat.pow_le_pow_left ?_ e
          rw [pow_succ' _ 5]
          exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 5)
      _ = ((64 * l ^ 2 + 6) * t + 2) ^ (6 * e) := by rw [← pow_mul]
      _ ≤ 2 ^ t := hb t ht

lemma square_bound_via_exponential {T C W u : ℕ} (hC : 1 ≤ C) (hW : 2 ^ (T / 2 + C) ≤ W) (h0 : 1 ≤ T) (hT : T ≤ u) :
    (T + 1) ^ 2 ≤ 2 * (W * u) := by
  have hk : T / 2 < 2 ^ (T / 2) := Nat.lt_two_pow_self
  have h2 : 2 ^ (T / 2 + 1) ≤ W := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hW
  rw [pow_succ] at h2
  have h3 : T + 1 ≤ W := by
    generalize 2 ^ (T / 2) = P at hk h2
    omega
  have h4 : T + 1 ≤ 2 * u := by omega
  calc (T + 1) ^ 2 = (T + 1) * (T + 1) := sq _
    _ ≤ W * (2 * u) := Nat.mul_le_mul h3 h4
    _ = 2 * (W * u) := by ring

lemma dual_resource_bound {E R B C W N w s t U : ℕ} (hC : 400000 * (E + 2) + E * (2 * R + 6) + 5 * B ≤ C) (hw : 1 ≤ w) (hs : w ≤ s)
    (ht : t ≤ 2 * (W * (N * w))) (hU : C * (W * N * s) = U) :
    W * (E * N * w + E * N * (R * (s + 1) + w) + E * N * (s + 2)) + W * (E * N * w) + B * (W * N) * (2 * w) ≤ U ∧
    4 * (10 ^ 5 * (W * (E * N) + t)) + W * (E * N * (R * (s + 1) + w)) + W * (E * N * w) +
      (B * (W * N) * (3 * w) + B * (W * N) * (2 * w)) ≤ U := by
  subst hU
  have hs1 : 1 ≤ s := hw.trans hs
  have f1 := Nat.mul_le_mul_left (W * N * E) hs
  have f2 := Nat.mul_le_mul_left (W * N * (E * R)) hs1
  have swap_first_second_components := Nat.mul_le_mul_left (W * N * E) hs1
  have pair_four_eq_and := Nat.mul_le_mul_left (W * N * B) hs
  have pair_five_eq_ex := Nat.mul_le_mul_left (W * N) hs
  have G_property_6 := Nat.mul_le_mul_right (W * N * s) hC
  constructor <;> nlinarith

end
end entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
