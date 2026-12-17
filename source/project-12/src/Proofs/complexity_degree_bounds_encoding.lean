module

public import Proofs.tensor_decomposition_eval

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {H G closed_ball_in_X solution_structure_valuation_derivation_core L Y P ι : Type} [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype solution_structure_valuation_derivation_core] [Fintype L] [Fintype Y]
  [Fintype P] [Nonempty ι] {κ σ R : ℕ}

structure parameter_size_constraints_complexity_degree_bounds (H G closed_ball_in_X solution_structure_valuation_derivation_core L Y : Type) [Fintype H] [Fintype G] [Fintype closed_ball_in_X] [Fintype solution_structure_valuation_derivation_core] [Fintype L] [Fintype Y]
    (κ σ R : ℕ) : Prop where
  pos : 0 < card closed_ball_in_X
  slots : 2 * κ ≤ card closed_ball_in_X
  log : 2 * card closed_ball_in_X ≤ 2 ^ σ
  bits : card (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) + card (H × L) + card L + card ((H × G) × Y) + card H + 1 ≤ R

def stdBasis_x (m R σ : ℕ) : ℕ := m * (R + σ + 1) * (σ + 1) ^ 2

omit [Val] in
lemma complexity_bound_lower (m R σ : ℕ) : m * R + m * (σ + 1) ≤ stdBasis_x m R σ := by
  rw [stdBasis_x, ← mul_add, add_assoc]
  exact Nat.le_mul_of_pos_right _ (by positivity)

variable {T : tensor_decomposition_data H G solution_structure_valuation_derivation_core L Y} (hd : expressible_by_small_circuit 1 T.subsequence_convergence) (boolean_component_weight : ∀ v, expressible_by_small_circuit 1 (T.lift_modular v)) (hF : parameter_size_constraints_complexity_degree_bounds H G closed_ball_in_X solution_structure_valuation_derivation_core L Y κ σ R)
include hF

lemma bounded_degree_composition {c : (ι → F) → closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F} (hc : ∀ j k, depends_on_single_coord (c · j k)) (s : optional_bool) :
    expressible_by_small_circuit (400 * stdBasis_x (card closed_ball_in_X) R σ) fun x => ite_one_zero (count_in_range κ s (c x)) := by
  refine degree_monotone_circuit_complexity_encoding (exists_count_in_range (w := σ) hc (by have := hF.log; have := hF.pos; omega) s) ?_
  have := complexity_bound_lower (card closed_ball_in_X) R σ
  have := Nat.mul_le_mul_right (σ + 1) (show card closed_ball_in_X + 1 ≤ 2 * card closed_ball_in_X by have := hF.pos; omega)
  nlinarith [Nat.zero_le (card closed_ball_in_X * R)]

lemma bounded_degree_valuation_output {K : Type} [Fintype K] (hK : card K ≤ R) {act : (ι → F) → closed_ball_in_X → F} {val : (ι → F) → closed_ball_in_X → K → F}
    {out : (ι → F) → Fin (2 * κ) → K → F} (ha : ∀ j, depends_on_single_coord (act · j)) (h1 : ∀ j k, depends_on_single_coord (val · j k))
    (h2 : ∀ j k, depends_on_single_coord (out · j k)) : expressible_by_small_circuit (200000 * stdBasis_x (card closed_ball_in_X) R σ) fun x =>
      ite_one_zero (∀ i : Fin (2 * κ), out x i = nth_element (act x · = 1) (val x) i) := by
  have := hF.slots
  refine degree_monotone_circuit_complexity_encoding (action_value_output_checker_exists_circuit_complexity_encoding_3 ι closed_ball_in_X K σ (2 * κ) act val out (by have := hF.log; omega) ha h1 h2) ?_
  calc _ ≤ 10 ^ 5 * (2 * card closed_ball_in_X) * (R + σ + 1) * (σ + 1) ^ 2 := by gcongr; omega
    _ = _ := by rw [stdBasis_x]; ring

include hd in
lemma bounded_degree_c_sl {c : (ι → F) → closed_ball_in_X → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F} {sl : (ι → F) → Fin (2 * κ) → H × L → F} (hc : ∀ j k, depends_on_single_coord (c · j k))
    (hs : ∀ j k, depends_on_single_coord (sl · j k)) : expressible_by_small_circuit (200003 * stdBasis_x (card closed_ball_in_X) R σ) fun x => T.zmod_digit_extraction (c x) (sl x) := by
  have hb := hF.bits
  have w : ∀ t, depends_on_single_coord fun x : ι ⊕ closed_ball_in_X × H × L → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  refine degree_monotone_circuit_complexity_encoding (measurable_sum_elim (B := closed_ball_in_X × H × L) ((measurable_and
    (measurable_forall fun q : closed_ball_in_X × H × L => measurable_ternary_op ((hc q.1 fail).multi_poly_index_map Sum.inl) (w q) (w q) fun a b _ => a ≠ 1 → b = 0)
    (bounded_degree_valuation_output hF (K := H × L) (by omega) (fun j => (hc j fail).multi_poly_index_map Sum.inl) (fun j k => w (j, k))
      fun j k => (hs j k).multi_poly_index_map Sum.inl)).mul (measurable_finprod fun b : closed_ball_in_X => hd.comp
        (g := fun x => Sum.elim (c (fun i => x (.inl i)) b) fun p => x (.inr (b, p))) ?_))) ?_
  · rintro (k | k); exacts [(hc b k).multi_poly_index_map Sum.inl, w _]
  · have := complexity_bound_lower (card closed_ball_in_X) R σ
    have := Nat.mul_le_mul_left (card closed_ball_in_X) (show card (H × L) ≤ R by omega)
    have := Nat.mul_le_mul_left (card closed_ball_in_X) (show 1 ≤ R by omega)
    rw [Fintype.card_prod closed_ball_in_X]
    omega

include hd in
lemma bounded_degree_encoding (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X solution_structure_valuation_derivation_core L P) {Θ : (ι → F) → P → F} (hΘ : ∀ p, depends_on_single_coord (Θ · p)) :
    expressible_by_small_circuit (card P + 200403 * stdBasis_x (card closed_ball_in_X) R σ) fun x => T.H_sq_root e (Θ x) :=
  degree_monotone_circuit_complexity_encoding ((measurable_forall fun p : P => measurable_ternary_op (hΘ p) (hΘ p) (hΘ p) fun a _ _ => (¬ ∃ a, e a = p) → a = 0).mul
    ((bounded_degree_composition hF (fun _ _ => hΘ _) none).mul (bounded_degree_c_sl hd hF (fun _ _ => hΘ _) fun _ _ => hΘ _))) (by omega)

include boolean_component_weight in
lemma bounded_degree_triple_composition (e : complex_structure_circuit_complexity_encoding κ H closed_ball_in_X solution_structure_valuation_derivation_core L P) (v : H) {Θ : (ι → F) → P → F} {x : (ι → F) → closed_ball_in_X → L → F}
    {w : (ι → F) → closed_ball_in_X → (Bool × G) × Y → F} (hΘ : ∀ p, depends_on_single_coord (Θ · p)) (hx : ∀ b l, depends_on_single_coord (x · b l))
    (hw : ∀ b l, depends_on_single_coord (w · b l)) : expressible_by_small_circuit (200001 * stdBasis_x (card closed_ball_in_X) R σ) fun a => T.twisted_filtration e v (Θ a) (x a) (w a) := by
  have hb := hF.bits
  refine degree_monotone_circuit_complexity_encoding ((bounded_degree_valuation_output hF (K := L) (by omega) (fun j => hΘ _) hx fun j k => hΘ _).mul
    (measurable_finprod fun b : closed_ball_in_X => (boolean_component_weight v).comp
      (g := fun a => Sum.elim (fun k => Θ a (e (.inl (b, k)))) (Sum.elim (x a b) (w a b))) ?_)) ?_
  · rintro (k | k | k); exacts [hΘ _, hx _ _, hw _ _]
  · have := complexity_bound_lower (card closed_ball_in_X) R σ
    have := Nat.mul_le_mul_left (card closed_ball_in_X) (show 1 ≤ R by omega)
    omega

omit hF in
include hd boolean_component_weight in
lemma bounded_degree_summation (fl : G → Equiv.Perm H) {c : (ι → F) → weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core → F} {x : (ι → F) → H × L → F} (hc : ∀ k, depends_on_single_coord (c · k))
    (hx : ∀ k, depends_on_single_coord (x · k)) : expressible_by_small_circuit (card ((H × G) × Y) + (1 + card H * 1)) fun a => ∑ u, T.component_eval_map fl (c a) (x a) u := by
  refine measurable_sum_elim (B := (H × G) × Y) ((hd.comp
    (g := fun a => Sum.elim (c fun i => a (.inl i)) (x fun i => a (.inl i))) ?_).mul (measurable_finprod fun v : H => (boolean_component_weight v).comp
      (g := fun a => Sum.elim (c fun i => a (.inl i)) (Sum.elim (fun l => x (fun i => a (.inl i)) (v, l))
        fun p => a (.inr (map_2 fl v p.1, p.2)))) ?_))
  · rintro (k | k); exacts [(hc k).multi_poly_index_map Sum.inl, (hx k).multi_poly_index_map Sum.inl]
  · rintro (k | k | k); exacts [(hc k).multi_poly_index_map Sum.inl, (hx _).multi_poly_index_map Sum.inl, depends_on_single_coord.block_to_move _]

include hd boolean_component_weight in
lemma nonvanishing_under_val (fl : G → Equiv.Perm H) (s : optional_bool) {X : (ι → F) → closed_ball_in_X → H × L → F} (hX : ∀ b k, depends_on_single_coord (X · b k)) :
    expressible_by_small_circuit (402 * stdBasis_x (card closed_ball_in_X) R σ) fun a => T.multivariate_eval fl κ s (X a) := by
  have hb := hF.bits
  have w : ∀ t, depends_on_single_coord fun x : ι ⊕ closed_ball_in_X × (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) → F => x (.inr t) := fun t => depends_on_single_coord.block_to_move _
  refine (measurable_sum_elim (B := closed_ball_in_X × (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core)) ((bounded_degree_composition hF (fun j k => w (j, k)) s).mul
    (measurable_finprod fun b : closed_ball_in_X => bounded_degree_summation hd boolean_component_weight fl (fun k => w (b, k)) fun k => (hX b k).multi_poly_index_map Sum.inl))).mono ?_ fun a => ?_
  · have := complexity_bound_lower (card closed_ball_in_X) R σ
    have := Nat.mul_le_mul_left (card closed_ball_in_X) (show card (weight_support_and_adic_conditions ⊕ solution_structure_valuation_derivation_core) ≤ R by omega)
    have := Nat.mul_le_mul_left (card closed_ball_in_X) (show card ((H × G) × Y) + (1 + card H * 1) ≤ R by omega)
    rw [Fintype.card_prod closed_ball_in_X]
    omega
  · rw [tensor_decomposition_data.multivariate_eval, ← sum_curry_pair_type]; rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding.complexity_degree_bounds
