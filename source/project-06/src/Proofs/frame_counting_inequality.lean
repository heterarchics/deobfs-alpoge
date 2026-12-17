module

public import Proofs.box_factorization_property
public import Proofs.bounded_rank_circuit_complexity

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section

lemma counting_bound_with_symmetry {pair_of_type Λ A almost_commutes_with_matrix : Type} [Fintype pair_of_type] [Fintype A] [Fintype almost_commutes_with_matrix] {sd : Λ → Bool} (G : (Λ → F) → A → nnreal_weighted_index)
    (nm : (Λ → F) → A → almost_commutes_with_matrix → F) (b : (almost_commutes_with_matrix → F) → ℝ)
    (hb : ∀ ν, main_sieve_estimate sd (b ν) fun z => ∑ a, is_unit_of_is_unit_submodule (nm z a = ν) * G z a) (P : (pair_of_type → Λ → F) → (pair_of_type → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → P z a → P z' a') {B : ℝ}
    (hB : ∀ z a, P z a → (∀ t, G (z t) (a t) ≠ 0) → ∑ t, b (nm (z t) (a t)) ≤ B) :
    main_sieve_estimate (fun p : pair_of_type × Λ => sd p.2) (B + (card pair_of_type * card almost_commutes_with_matrix : ℕ)) fun z =>
      ∑ a : pair_of_type → A, is_unit_of_is_unit_submodule (P (fun t l => z (t, l)) a) * ∏ t, G (fun l => z (t, l)) (a t) := by
  let vanishing_support_condition : (pair_of_type → almost_commutes_with_matrix → F) → Prop := fun ν =>
    ∃ z a, (∀ t, nm (z t) (a t) = ν t) ∧ P z a ∧ ∀ t, G (z t) (a t) ≠ 0
  have one : ∀ ν, main_sieve_estimate (fun p : pair_of_type × Λ => sd p.2) B fun z => is_unit_of_is_unit_submodule (vanishing_support_condition ν) *
      ∏ t, ∑ a, is_unit_of_is_unit_submodule (nm (fun l => z (t, l)) a = ν t) * G (fun l => z (t, l)) a := fun ν => by
    by_cases hν : vanishing_support_condition ν
    · obtain ⟨z, a, e, p, g⟩ := id hν
      refine ((main_sieve_estimate.finset_prod_x fun t => (hb (ν t)).multi_poly_index_map (t, ·) fun _ => rfl).mono ?_).congr fun _ => by
        rw [indicator_of_true hν, one_mul]
      simpa only [e] using hB z a p g
    · exact main_sieve_estimate.zero_2.congr fun _ => by rw [indicator_of_false hν, zero_mul]
  refine (main_sieve_estimate.eval_sum_or_single (by simp [← pow_mul, mul_comm]) one).congr fun z => ?_
  simp only [← sum_prod_distrib_finite, mul_sum, prod_mul_distrib, prod_ite_eq_ite_all, ← funext_iff]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  simp only [mul_left_comm (is_unit_of_is_unit_submodule (vanishing_support_condition _)), sum_ite_eq_left]
  by_cases g : ∀ t, G (fun l => z (t, l)) (a t) ≠ 0
  · exact congrArg (· * _)
      (prop_to_field_indicator_iff ⟨fun p => ⟨_, _, fun _ => rfl, p, g⟩, fun ⟨z', a', e, p, _⟩ => hP _ _ _ _ e p⟩)
  · obtain ⟨t, ht⟩ := not_forall.1 g
    rw [prod_eq_zero (mem_univ t) (not_not.1 ht), mul_zero, mul_zero]

variable {T : ℕ} {Q Λ S : Type}

def pair_shift (q : Q) : Λ ⊕ Bool × S → Q × Λ ⊕ Bool × Q × S := Sum.map (q, ·) fun p => (p.1, q, p.2)
def conditional_split (x : bool_vec T → Q × Λ ⊕ Bool × Q × S → F) (t : bool_vec T × Q) : Λ ⊕ Bool × S → F := fun v => x t.1 (pair_shift t.2 v)

lemma parity_split_bound [Fintype Q] [Fintype S] {Δ : ℕ} {B : ℝ} {Φ : ((bool_vec T × Q) × (Λ ⊕ Bool × S) → F) → nnreal_weighted_index} (c : Bool)
    (H : main_sieve_estimate (fun p => Sum.elim (fun _ => false) (fun q : Bool × S => q.1 == c) p.2) B Φ)
    (hB : B ≤ (card (Q × S) * 2 ^ T : ℕ) - Δ) :
    tensor_rank (card (bool_vec T → Q × S → F) / 2 ^ Δ) (fun (q : (bool_vec T → Q × Λ → F) × (bool_vec T → Q × S → F)) b =>
      Φ fun p => conditional_split (merge_two_families q.1 (cond c q.2 b) (cond c b q.2)) p.1 p.2) := by
  refine ((tensor_rank.comp H (fun q p => conditional_split (merge_two_families q.1 q.2 q.2) p.1 p.2) fun b p => conditional_split (merge_two_families 0 b b) p.1 p.2).mono
    ?_).congr fun q b => congrArg Φ (funext fun p => ?_)
  · refine (Real.rpow_le_rpow_of_exponent_le one_le_two hB).trans_eq ?_
    rw [Real.rpow_sub two_pos, Real.rpow_natCast, Real.rpow_natCast, card_function_type_box_counting_inequalities_2, card_function_type_box_counting_inequalities_2]
    simp [pow_mul]
  · rcases p with ⟨t, l | ⟨_ | _, s⟩⟩ <;> cases c <;> rfl

lemma frame_counting_inequality [Fintype Q] [Fintype Λ] [Fintype S] {A almost_commutes_with_matrix : Type} [Fintype A] [Fintype almost_commutes_with_matrix] {dual_pair_separation : Frame}
    {h i c m m' : ℕ} (hF : dual_pair_separation.Flat i (i + 1) h) (G : (Λ ⊕ Bool × S → F) → A → nnreal_weighted_index)
    (nm : (Λ ⊕ Bool × S → F) → A → almost_commutes_with_matrix → F) (b : (almost_commutes_with_matrix → F) → Bool → ℝ)
    (hG : ∀ z a, support_in_range 0 i (G z a) ∧ poly_resultant dual_pair_separation.D (G z a) ≤ 2 ^ m) (hA : card A ≤ 2 ^ m')
    (hc : c + card (bool_vec T × Q) * (m' + m) ≤ h)
    (hb : ∀ ν c, main_sieve_estimate (Sum.elim (fun _ => false) fun q : Bool × S => q.1 == c) (b ν c)
      fun z => ∑ a, is_unit_of_is_unit_submodule (nm z a = ν) * G z a)
    (bounded_by_m nonzero_c4_c6 : (bool_vec T × Q → Λ ⊕ Bool × S → F) → (bool_vec T × Q → A) → Prop)
    (hP : ∀ z a z' a', (∀ t, nm (z t) (a t) = nm (z' t) (a' t)) → (bounded_by_m z a → bounded_by_m z' a') ∧ (nonzero_c4_c6 z' a' → nonzero_c4_c6 z a))
    (hB : ∀ z a, bounded_by_m z a → ¬ nonzero_c4_c6 z a → (∀ t, G (z t) (a t) ≠ 0) →
      ∑ t, (b (nm (z t) (a t)) false + b (nm (z t) (a t)) true) ≤
        2 * ((card (Q × S) * 2 ^ T : ℕ) - dual_pair_separation.Δ - (card (bool_vec T × Q) * card almost_commutes_with_matrix : ℕ))) :
    rank_approximation_property dual_pair_separation h i 1 c
      (fun z a a' => ∑ y, is_unit_of_is_unit_submodule (bounded_by_m (conditional_split (merge_two_families z a a')) y) * ∏ t, G (conditional_split (merge_two_families z a a') t) (y t))
      fun z a a' => ∑ y, is_unit_of_is_unit_submodule (bounded_by_m (conditional_split (merge_two_families z a a')) y ∧ nonzero_c4_c6 (conditional_split (merge_two_families z a a')) y) *
        ∏ t, G (conditional_split (merge_two_families z a a') t) (y t) := by
  let sd : (bool_vec T × Q → Λ ⊕ Bool × S → F) → (bool_vec T × Q → A) → Bool := fun z a =>
    decide (∑ t, b (nm (z t) (a t)) true ≤ ∑ t, b (nm (z t) (a t)) false)
  let P := fun c z a => bounded_by_m z a ∧ ¬ nonzero_c4_c6 z a ∧ sd z a = c
  have cut := fun c => parity_split_bound (Δ := dual_pair_separation.Δ) c (counting_bound_with_symmetry G nm (b · c) (hb · c) (P c)
    (B := (card (Q × S) * 2 ^ T : ℕ) - dual_pair_separation.Δ - (card (bool_vec T × Q) * card almost_commutes_with_matrix : ℕ))
    (fun z a z' a' e p => ⟨(hP _ _ _ _ e).1 p.1, mt (hP _ _ _ _ e).2 p.2.1, by simpa only [sd, e] using p.2.2⟩)
    fun z a p g => by
      have := hB z a p.1 p.2.1 g
      have e := p.2.2
      rw [sum_add_distrib] at this
      cases c <;> simp only [sd, decide_eq_true_eq, decide_eq_false_iff_not, not_le] at e <;> linarith)
    (by linarith)
  have poly_range_in_domain : ∀ (R : (bool_vec T × Q → A) → Prop) (z : bool_vec T × Q → _), support_in_range 0 i (∑ y, is_unit_of_is_unit_submodule (R y) * ∏ t, G (z t) (y t)) :=
    fun R z => support_in_range.eval_finset_sum_valuation_height_bounds_5 fun _ _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.finset_prod_x fun _ _ => (hG _ _).1)
  have galois_topology_filter : ∀ (R : (bool_vec T × Q → A) → Prop) (z : bool_vec T × Q → _),
      poly_resultant dual_pair_separation.D (∑ y, is_unit_of_is_unit_submodule (R y) * ∏ t, G (z t) (y t)) ≤ 2 ^ (card (bool_vec T × Q) * (m' + m)) := fun R z => by
    refine (weight_finset_sum_le_public _ _).trans ((sum_le_card_nsmul _ _ ((2 ^ m) ^ card (bool_vec T × Q)) fun y _ => ?_).trans ?_)
    · refine weight_mul_le_circuit_complexity_encoding.trans ((mul_le_of_le_one_left (norm_nonneg_normed_cone_structure_2 _ _) (weight_valuation_le_one _)).trans ?_)
      refine (weight_finset_prod_le_circuit_complexity_encoding _ _).trans ((prod_le_prod₀ (fun _ _ => norm_nonneg_normed_cone_structure_2 _ _) fun _ _ => (hG _ _).2).trans_eq ?_)
      rw [prod_const, card_univ]
    · rw [card_univ, card_function_type_box_counting_inequalities_2, nsmul_eq_mul, mul_comm _ (m' + m), pow_mul, pow_add, mul_pow]
      gcongr
      exact_mod_cast Nat.pow_le_pow_left hA _
  refine rank_approximation_property.drop (schmidt_subspace_conditions := fun z a a' => ∑ y, is_unit_of_is_unit_submodule (P false (conditional_split (merge_two_families z a a')) y) * ∏ t, G (conditional_split (merge_two_families z a a') t) (y t))
    (polynomial_approximation_and_separation := fun z a a' => ∑ y, is_unit_of_is_unit_submodule (P true (conditional_split (merge_two_families z a a')) y) * ∏ t, G (conditional_split (merge_two_families z a a') t) (y t)) hF
    (fun z a a' => ?_) (fun _ _ _ => ⟨poly_range_in_domain _ _, poly_range_in_domain _ _, poly_range_in_domain _ _⟩) (fun _ _ _ => ⟨galois_topology_filter _ _, galois_topology_filter _ _⟩) hc (cut false).swap
    (cut true)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← add_mul, ← add_mul]
  generalize conditional_split (merge_two_families z a a') = x
  by_cases h1 : bounded_by_m x y <;> by_cases h2 : nonzero_c4_c6 x y <;> cases h3 : sd x y <;> simp [P, h1, h2, h3]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.field_lifting_and_implicit_function
