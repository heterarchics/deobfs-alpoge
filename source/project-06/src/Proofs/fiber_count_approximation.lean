module

public import Proofs.coefficient_abs_sum_bounds
import Proofs.divisibility_lemmas
import Proofs.matrix_rank_factorization

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical divisibility_determinant_bounds
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def bounded_fiber_count_circuit_complexity_encoding {U : Type} [Fintype U] (σ : ℕ) (st : U → optional_bool) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem approximation_main_rational {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : parameter_tuple_circuit_complexity_encoding) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → optional_bool → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (degree_bound_eq_2 : ∀ y, dyadic_rational (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = is_unit_of_is_unit_submodule (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      dyadic_rational (-p.b) (g y u (some false)) ∧ dyadic_rational p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.tendsto_cubic_bound h (card U) σ) :
    approx_mod_integer (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, is_unit_of_is_unit_submodule (I y u))
      (∑ y, ℓ y * ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u)) := by
  set y_to_rat_def : Y → ℚ := fun y => ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set y_weight_sum : Y → ℚ := fun y => ∑ st : U → optional_bool,
    is_unit_of_is_unit_submodule (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, is_unit_of_is_unit_submodule (I y u) : ℚ) =
      ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u) + y_to_rat_def y + y_weight_sum y := fun y => by
    simp only [y_to_rat_def, y_weight_sum, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_prod_distrib_finite]
    refine sum_congr rfl fun st _ => ?_
    rw [bounded_fiber_count_circuit_complexity_encoding, ← bool_case_partition fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |y_to_rat_def y| ≤ 1 / 2 ^ h := fun y => by
    refine (indicator_sum_bound_divisibility_determinant_bounds (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have morphism_evaluation_at_points : ∀ y, dyadic_rational h (y_weight_sum y) := fun y => divisibility_finset_sum_divisibility_determinant_bounds fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [indicator_of_true hst, one_mul]
      refine divisibility_downward_closed (divisibility_product_lower_bound (g y) (fun u => (hg y u).1 ▸ divisibility_zero_indicator _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [indicator_of_false hst, zero_mul]
      exact zero_divisibility
  obtain ⟨z, hz⟩ : dyadic_rational 0 (∑ y, ℓ y * y_weight_sum y) :=
    divisibility_finset_sum_divisibility_determinant_bounds fun y _ => divisibility_downward_closed (divisibility_mul_divisibility_determinant_bounds (degree_bound_eq_2 y) (morphism_evaluation_at_points y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * y_to_rat_def y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma fiber_sum_bound_circuit_complexity_encoding {U : Type} [Fintype U] {m u σ : ℕ} (g : U → optional_bool → nnreal_weighted_index) (hg : ∀ v t, poly_resultant D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : poly_resultant D (∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → optional_bool, ∏ v, poly_resultant D (g v (st v)) :=
        (weight_finset_sum_le_public _ _).trans (sum_le_sum fun st _ => weight_mul_le_circuit_complexity_encoding.trans
          ((mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_2 _ _) (weight_valuation_le_one _)).trans (weight_finset_prod_le_circuit_complexity_encoding _ _)))
    _ = ∏ v, ∑ t, poly_resultant D (g v t) := sum_prod_distrib_finite fun v t => poly_resultant D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => norm_nonneg_normed_cone_structure_2 _ _) fun v _ => ?_
        rw [option_sum_decomposition_divisibility_determinant_bounds, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem approximation_main_general {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : parameter_tuple_circuit_complexity_encoding} (L : Y → nnreal_weighted_index) (I : Y → U → Prop)
    (g : Y → U → optional_bool → nnreal_weighted_index) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, support_in_range 0 i (L y))
    (hn : ∑ y, poly_resultant D (L y) ≤ 2 ^ c) (hg : ∀ y u, derivation_on_polynomial_ring D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.tendsto_cubic_bound h u σ) :
    approx_mod_integer (2 / 2 ^ s) (eval_with_bound H i (∑ y, L y * ∏ u, is_unit_of_is_unit_submodule (I y u)))
      (eval_with_bound H (i + 1) (∑ y, L y * ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u))) := by
  have h_frame_cond : ∀ b : Y → nnreal_weighted_index, (∀ y, support_in_range i (i + 1) (b y)) →
      eval_with_bound H i (∑ y, L y * b y) = ∑ y, eval_with_bound H i (L y) * ev (b y) := fun b hb =>
    (eval_finset_sum_circuit_complexity_encoding _ _).trans (sum_congr rfl fun y _ => eval_mul_shift_invariant (cond_add_single_ge le_rfl) (hb y))
  have hep : ∀ y, support_in_range i (i + 1) (∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u)) := fun y =>
    support_in_range.eval_finset_sum_valuation_height_bounds_5 fun st _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.finset_prod_x fun v _ => (hg y v).poly_range_in_domain _)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ y, ev (∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (eval_finset_sum_circuit_complexity_encoding _ _).trans (sum_congr rfl fun st _ => by rw [← ev, ev_mul_valuation_derivation_degree, ev_indicator_eq, ev_finset_prod])
  have hℓ : ∑ y, |eval_with_bound H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|eval_with_bound H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => abs_trunc_le_bound hi (hL y)).trans hn
    exact_mod_cast this
  have hA := approximation_main_rational (s := s) p (fun y => eval_with_bound H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => divisibility_downward_closed (neg_trunc_is_sign_type hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : approx_mod_integer (1 / 2 ^ s) (eval_with_bound H i (∑ y, L y * ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u)))
      (eval_with_bound H (i + 1) (∑ y, L y * ∑ st : U → optional_bool, is_unit_of_is_unit_submodule (bounded_fiber_count_circuit_complexity_encoding σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (support_in_range.eval_finset_sum_valuation_height_bounds_5 fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, poly_resultant D (L y) * 2 ^ (u * (p.m + 2)) :=
          (weight_finset_sum_le_public _ _).trans (sum_le_sum fun y _ => weight_mul_le_circuit_complexity_encoding.trans (mul_le_mul_of_nonneg_left
            (fiber_sum_bound_circuit_complexity_encoding (g y) (fun v => (hg y v).norm) hU) (norm_nonneg_normed_cone_structure_2 _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [h_frame_cond _ hep] at hT
  rw [h_frame_cond _ fun y => (is_sign_type_value.finset_prod_x fun v => is_sign_type_value.is_unit_of_is_unit_submodule (I y v)).poly_range_in_domain]
  simp only [homogeneous_form_eval_diophantine_approximation_main_2] at hT
  simp only [ev_finset_prod, ev_indicator_eq]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma derivation_on_polynomial_ring.entropy_weight (p : parameter_tuple_circuit_complexity_encoding) : derivation_on_polynomial_ring D i p True fun s => is_unit_of_is_unit_submodule (s = none) where
  poly_range_in_domain _ := (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain
  sum := by simp [ev_indicator_eq]
  small := by rw [ev_indicator_eq]; simp
  pole := ⟨0, by rw [ev_indicator_eq]; simp⟩
  div := ⟨0, by rw [ev_indicator_eq]; simp⟩
  norm _ := (weight_valuation_le_one _).trans (one_le_pow₀ one_le_two)

lemma derivation_on_polynomial_ring.mono {p p' : parameter_tuple_circuit_complexity_encoding} {I : Prop} {g : optional_bool → nnreal_weighted_index} (h : derivation_on_polynomial_ring D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : derivation_on_polynomial_ring D i p' I g where
  poly_range_in_domain := h.poly_range_in_domain
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := divisibility_downward_closed h.pole (by omega)
  div := divisibility_downward_closed h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem matrix_rank_bound_circuit_complexity_encoding_2 {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : search_witness → Prop) (T : X → Y → nnreal_weighted_index)
    (hT : tensor_rank n T) (he : ∀ x y, support_in_range 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, edge_length e ≤ d) :
    ((Matrix.of fun x y => eval_predicate P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := matrix_rank_bound_via_factorization_divisibility_determinant_bounds_2 (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem rank_bound_rational_matrix {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, approx_mod_integer (1 / (16 * card X)) (is_unit_of_is_unit_submodule (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := rank_lower_bound_from_dominance A hA hc

namespace tensor_rank
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → nnreal_weighted_index}
lemma mono (h : tensor_rank n T) (e : n ≤ n') : tensor_rank n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : tensor_rank n T) (e : ∀ x y, T' x y = T x y) : tensor_rank n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : tensor_rank n T) (f : X' → X) (g : Y' → Y) : tensor_rank n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : tensor_rank n T) : tensor_rank n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → nnreal_weighted_index) : tensor_rank 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → nnreal_weighted_index) : tensor_rank 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → nnreal_weighted_index) : tensor_rank (card X) T :=
  ⟨X, inferInstance, fun m x => is_unit_of_is_unit_submodule (m = x), T, le_rfl, fun x y => (sum_ite_eq_right x fun m => T m y).symm⟩
lemma mul (h : tensor_rank n T) (h' : tensor_rank n' T') : tensor_rank (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma eval_sum_or_single [Fintype J] {T : J → X → Y → nnreal_weighted_index} (h : ∀ j, tensor_rank n (T j)) :
    tensor_rank (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma eval_finset_sum_valuation_height_bounds_5 [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → nnreal_weighted_index} (h : tensor_rank n T) :
    tensor_rank n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end tensor_rank

open W (F)
def main_sieve_estimate {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → nnreal_weighted_index) : Prop :=
  tensor_rank (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace main_sieve_estimate
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → nnreal_weighted_index}
lemma mono (h : main_sieve_estimate sd b T) (e : b ≤ b') : main_sieve_estimate sd b' T :=
  tensor_rank.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : main_sieve_estimate sd b T) (e : ∀ x, T' x = T x) : main_sieve_estimate sd b T' := by rwa [funext e]
lemma zero_2 : main_sieve_estimate sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma sub_2 {h_mem : Λ' → Bool} (h : main_sieve_estimate sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, h_mem j = sd i → x j = y j) → g x i = g y i) : main_sieve_estimate h_mem b fun x => T (g x) := by
  refine (tensor_rank.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma multi_poly_index_map {h_mem : Λ' → Bool} (h : main_sieve_estimate sd b T) (r : Λ → Λ') (e : ∀ i, h_mem (r i) = sd i) :
    main_sieve_estimate h_mem b fun x => T fun i => x (r i) := h.sub_2 _ fun i _ _ H => H _ (e i)
lemma implies_loc (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : main_sieve_estimate sd 0 T := by
  rw [main_sieve_estimate, Real.rpow_zero]
  cases p
  · exact (tensor_rank.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (tensor_rank.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : main_sieve_estimate sd b T) (h' : main_sieve_estimate sd b' T') : main_sieve_estimate sd (b + b') fun x => T x * T' x := by
  rw [main_sieve_estimate, Real.rpow_add two_pos]
  exact tensor_rank.mul h h'
lemma finset_prod_x [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → nnreal_weighted_index} (h : ∀ j, main_sieve_estimate sd (b j) (T j)) :
    main_sieve_estimate sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact implies_loc true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma eval_finset_sum_valuation_height_bounds_5 [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → nnreal_weighted_index} (p : Λ' → Bool) (h : main_sieve_estimate (Sum.elim sd p) b T) :
    main_sieve_estimate sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := tensor_rank.eval_finset_sum_valuation_height_bounds_5 (tensor_rank.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma delta_object (i j : Λ) : main_sieve_estimate sd (if sd i = sd j then 0 else 1) fun x => is_unit_of_is_unit_submodule (x i = x j) := by
  split_ifs with hij
  · exact implies_loc (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : tensor_rank (2 ^ (1 : ℝ)) fun a c : F => (is_unit_of_is_unit_submodule (a = c) : nnreal_weighted_index) := (tensor_rank.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma eval_sum_or_single [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → nnreal_weighted_index} (h : ∀ j, main_sieve_estimate sd b (T j)) :
    main_sieve_estimate sd (b + n) fun x => ∑ j, T j x := by
  refine (tensor_rank.eval_sum_or_single h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end main_sieve_estimate

end
end entropy_decomposition_determinant.circuit_complexity_encoding
