module
public import Proofs.field_encoding_weights
public import Proofs.polynomial_degree_bound_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false
variable [Val] {D i x x' w s : ℕ} {p : parameter_tuple_circuit_complexity_encoding} {ι : Type}

def reorder_bool_triple_to_fin4_array (y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F) : Fin 4 → index_pair_type_circuit_complexity_encoding x' w → F :=
  ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => y (true, true, q), fun q => y (false, true, q)]

def pair_polynomial_product_sum_over_branches (S : degree_bound_structure D i p x' w s) (c : Fin (x' + 1)) (b : Bool) (z : Option (Bool × Fin c) × Fin w → F)
    (y : Bool × index_pair_type_circuit_complexity_encoding x' w → F) : valuation_and_derivative_properties :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def conditional_gate_evaluation (S : degree_bound_structure D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × index_pair_type_circuit_complexity_encoding x' w → F) : valuation_and_derivative_properties :=
  cond b (of_submodule (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : degree_bound_structure D i p x' w s)

lemma combining_z_y_bound [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x' w → F} (hz : ∀ k, depends_on_single_coord (z · k))
    (hy : ∀ k, depends_on_single_coord (y · k)) : sigma_decomposition_and_lattice D i ((2 * x' + 3) * s) fun u => pair_polynomial_product_sum_over_branches S c b (z u) (y u) := by
  have hΦ : sigma_decomposition_and_lattice D i (s + s) fun x : ι ⊕ index_pair_type_circuit_complexity_encoding (x' + 1 - c) w → F =>
      S.P c (cond b 1 0) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (false, q))
        (fun q => z (fun j => x (.inl j)) (some (false, q.1), q.2)) (fun q => x (.inr q)) *
      S.P c (cond b 2 3) (fun k => z (fun j => x (.inl j)) (none, k)) (fun q => y (fun j => x (.inl j)) (true, q))
        (fun q => z (fun j => x (.inl j)) (some (true, q.1), q.2)) (fun q => x (.inr q)) :=
    (S.degree_bound_field c _ (fun k => (hz (none, k)).reindex_2 Sum.inl) (fun k => (hy (false, k)).reindex_2 Sum.inl)
      (fun k => (hz (some (false, k.1), k.2)).reindex_2 Sum.inl) fun k => depends_on_single_coord.block_to_move (Sum.inr k)).mul
      (S.degree_bound_field c _ (fun k => (hz (none, k)).reindex_2 Sum.inl) (fun k => (hy (true, k)).reindex_2 Sum.inl)
        (fun k => (hz (some (true, k.1), k.2)).reindex_2 Sum.inl) fun k => depends_on_single_coord.block_to_move (Sum.inr k))
  refine hΦ.marginalize.mono ?_ fun u => rfl
  simp only [index_pair_type_circuit_complexity_encoding, Fintype.card_prod, Fintype.card_fin]
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le _ _) hs
  nlinarith

lemma combining_z_y_bound_alt (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x' w → F} (hz : ∀ k, depends_on_single_coord (z · k)) (hy : ∀ k, depends_on_single_coord (y · k)) :
    sigma_decomposition_and_lattice D i ((2 * x' + 3) * s) fun u => conditional_gate_evaluation S h b (z u) (y u) := by
  cases b
  · refine (S.from_conditional_gate_encoding h (X := fun u => ![fun q => y u (false, q), fun q => z u ((false, q.1), q.2),
        fun q => z u ((true, q.1), q.2), fun q => y u (true, q)]) fun v k => ?_).mono (by nlinarith) fun u => rfl
    fin_cases v
    · exact hy (false, k)
    · exact hz ((false, k.1), k.2)
    · exact hz ((true, k.1), k.2)
    · exact hy (true, k)
  · refine (sigma_decomposition_and_lattice.build_mf_scaled_t (equality_indicator_bound hz fun k => hy (k.1.1, k.1.2, k.2))).mono ?_ fun u => rfl
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have := Nat.mul_le_mul_left (2 * x') hs
    nlinarith

lemma sum_reindex_option_bool {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → valuation_and_derivative_properties) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  let e : (Option (Bool × A) × B → F) ≃ (B → F) × (A × B → F) × (A × B → F) :=
    { toFun := fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2), fun q => z (some (true, q.1), q.2))
      invFun := fun t q => match q with
        | (none, k) => t.1 k
        | (some (false, a), k) => t.2.1 (a, k)
        | (some (true, a), k) => t.2.2 (a, k)
      left_inv := fun z => by funext q; rcases q with ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl
      right_inv := fun t => rfl }
  refine (Fintype.sum_equiv e _ (fun t => H t.1 t.2.1 t.2.2) fun z => rfl).trans ?_
  simp only [Fintype.sum_prod_type]

lemma product_sum_equals_hat (c : Fin (x' + 1)) (y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F) :
    ∑ z, ∏ b, pair_polynomial_product_sum_over_branches S c b z (fun q => y (b, q)) = hat S.P c (reorder_bool_triple_to_fin4_array y) := by
  refine (sum_reindex_option_bool (fun θ f₀ f₁ => ∏ b, ∑ t, S.P c (cond b 1 0) θ (fun q => y (b, false, q)) f₀ t *
    S.P c (cond b 2 3) θ (fun q => y (b, true, q)) f₁ t)).trans ?_
  simp only [hat, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  refine Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun f₀ _ => Finset.sum_congr rfl fun f₁ _ => ?_
  rw [Finset.sum_mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
  dsimp [reorder_bool_triple_to_fin4_array]
  ring

lemma product_sum_equals_G (h : Bool) (y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F) :
    ∑ z, ∏ b, conditional_gate_evaluation S h b z (fun q => y (b, q)) = S.G h (reorder_bool_triple_to_fin4_array y) := by
  simp only [conditional_gate_evaluation, Fintype.prod_bool, Bool.cond_true, Bool.cond_false]
  rw [entropy_decomposition_determinant.circuit_complexity_encoding.indicator_delta_right]
  rfl

lemma sum_commute_four_fold {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → valuation_and_derivative_properties) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  have := Finset.sum_comm (s := (univ : Finset (A × A))) (t := (univ : Finset (B × B)))
    (f := fun p q => H p.1 p.2 q.1 q.2)
  simpa only [Fintype.sum_prod_type] using this

lemma hat_indexed_sum_bound (P : tensor_decomposition_data x' w) (c : Fin (x' + 1)) : main_sieve_estimate (fun q : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (reorder_bool_triple_to_fin4_array y) := by
  have key : ∀ θ t₀ t₁, main_sieve_estimate (fun q : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w => q.2.1) (0 + 0) fun y =>
      (∑ f₀, P c 0 θ (fun q => y (false, false, q)) f₀ t₀ * P c 1 θ (fun q => y (true, false, q)) f₀ t₁) *
        ∑ f₁, P c 2 θ (fun q => y (true, true, q)) f₁ t₁ * P c 3 θ (fun q => y (false, true, q)) f₁ t₀ :=
    fun θ t₀ t₁ => (sd_zero_two_restriction (fun q : index_pair_type_circuit_complexity_encoding x' w => ((false, false, q) : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₀, P c 0 θ a f₀ t₀ * P c 1 θ b f₀ t₁).mul
      (sd_zero_two_restriction (fun q : index_pair_type_circuit_complexity_encoding x' w => ((true, true, q) : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w)) (fun q => (false, true, q))
      true (fun _ => rfl) (fun _ => rfl) fun a b => ∑ f₁, P c 2 θ a f₁ t₁ * P c 3 θ b f₁ t₀)
  refine ((sd_add_card_bound fun θ => sd_add_card_bound fun t₀ => sd_add_card_bound fun t₁ => key θ t₀ t₁).congr fun y => ?_).mono
    (le_of_eq ?_)
  · simp only [hat]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [sum_commute_four_fold]
    refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun t₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [reorder_bool_triple_to_fin4_array, mul_assoc]
    rfl
  · simp [Fintype.card_prod, index_pair_type_circuit_complexity_encoding]
    ring

lemma G_indexed_sum_bound (G : (Fin 4 → index_pair_type_circuit_complexity_encoding x' w → F) → valuation_and_derivative_properties) : main_sieve_estimate (fun q : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w => q.2.1) (2 * (x' * w))
    fun y => G (reorder_bool_triple_to_fin4_array y) := by
  have h := sd_card_restriction (sd := fun q : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w => q.2.1)
    (fun a : Bool × index_pair_type_circuit_complexity_encoding x' w => ((a.1, true, a.2) : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w)) true (fun _ => rfl)
    (T := fun u y => G ![fun q => y (false, false, q), fun q => y (true, false, q), fun q => u (true, q),
      fun q => u (false, q)])
    fun u => sd_zero_two_restriction (fun q : index_pair_type_circuit_complexity_encoding x' w => ((false, false, q) : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w)) (fun q => (true, false, q))
      false (fun _ => rfl) (fun _ => rfl) fun a b => G ![a, b, fun q => u (true, q), fun q => u (false, q)]
  refine (h.congr fun y => rfl).mono (le_of_eq ?_)
  simp [Fintype.card_prod, index_pair_type_circuit_complexity_encoding]

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def combined_encoding_map : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => encode_pair_to_field none (e c)) fun h => encode_pair_to_field (some h) e'
lemma weight_of_inl_constructor (c) : wt (combined_encoding_map e e' (.inl c)) = 2 * c + 1 := by
  simp only [combined_encoding_map, Sum.elim_inl]
  rw [pair_type_weight_formula _ (e c).injective, pair_none_weight_zero]
  simp [Fintype.card_option, Fintype.card_prod]
lemma encoding_injective_conditional_gate_encoding_3 : (combined_encoding_map e e').Injective := by
  rintro (c | h) (c' | h') H
  · have := congrArg wt H
    rw [weight_of_inl_constructor, weight_of_inl_constructor] at this
    exact congrArg _ (Fin.ext (by omega))
  · simp only [combined_encoding_map, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (pair_first_component_injective H) (by simp)
  · simp only [combined_encoding_map, Sum.elim_inl, Sum.elim_inr] at H
    exact absurd (pair_first_component_injective H) (by simp)
  · simp only [combined_encoding_map, Sum.elim_inr] at H
    simpa using pair_first_component_injective H

def local_transfer_weight_conditional_gate_encoding (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × index_pair_type_circuit_complexity_encoding x' w → F) : valuation_and_derivative_properties :=
  of_submodule (vanishing_condition_conditional_gate_encoding a θ) * matrix_selector (combined_encoding_map e e') a
    (Sum.elim (fun c => pair_polynomial_product_sum_over_branches S c b (restrict_theta_to_j (e c) θ) y) fun h => conditional_gate_evaluation S h b (restrict_theta_to_j e' θ) y)

lemma sum_product_elim_identity (m) (y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F) :
    ∑ θ, ∏ b, local_transfer_weight_conditional_gate_encoding S e e' b (combined_encoding_map e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (reorder_bool_triple_to_fin4_array y)) (S.G · (reorder_bool_triple_to_fin4_array y)) := by
  rcases m with c | h
  · have key : ∀ θ, ∏ b, local_transfer_weight_conditional_gate_encoding S e e' b (combined_encoding_map e e' (.inl c)) θ (fun q => y (b, q)) =
        of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field none (e c)) θ) * ∏ b, pair_polynomial_product_sum_over_branches S c b (restrict_theta_to_j (e c) θ) (fun q => y (b, q)) := by
      intro θ
      simp only [local_transfer_weight_conditional_gate_encoding, indicator_sum_at_image (encoding_injective_conditional_gate_encoding_3 e e'), Sum.elim_inl, Fintype.prod_bool]
      simp only [combined_encoding_map, Sum.elim_inl]
      by_cases hj : vanishing_condition_conditional_gate_encoding (encode_pair_to_field none (e c)) θ
      · simp only [positive_eq_one hj, one_mul]
      · simp only [negative_eq_zero hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, pair_sum_identity none (e c).injective (fun z => ∏ b, pair_polynomial_product_sum_over_branches S c b z (fun q => y (b, q))), product_sum_equals_hat]
    rfl
  · have key : ∀ θ, ∏ b, local_transfer_weight_conditional_gate_encoding S e e' b (combined_encoding_map e e' (.inr h)) θ (fun q => y (b, q)) =
        of_submodule (vanishing_condition_conditional_gate_encoding (encode_pair_to_field (some h) e') θ) * ∏ b, conditional_gate_evaluation S h b (restrict_theta_to_j e' θ) (fun q => y (b, q)) := by
      intro θ
      simp only [local_transfer_weight_conditional_gate_encoding, indicator_sum_at_image (encoding_injective_conditional_gate_encoding_3 e e'), Sum.elim_inr, Fintype.prod_bool]
      simp only [combined_encoding_map, Sum.elim_inr]
      by_cases hj : vanishing_condition_conditional_gate_encoding (encode_pair_to_field (some h) e') θ
      · simp only [positive_eq_one hj, one_mul]
      · simp only [negative_eq_zero hj, zero_mul]
    rw [Finset.sum_congr rfl fun θ _ => key θ, pair_sum_identity (some h) e'.injective (fun z => ∏ b, conditional_gate_evaluation S h b z (fun q => y (b, q))), product_sum_equals_G]
    rfl

lemma nonzero_implies_encoded_form {b a θ y} (h : local_transfer_weight_conditional_gate_encoding S e e' b a θ y ≠ 0) : vanishing_condition_conditional_gate_encoding a θ ∧ ∃ m, a = combined_encoding_map e e' m := by
  have h1 := left_ne_zero_of_mul h
  refine ⟨by_contra fun hj => h1 (negative_eq_zero hj), nonzero_implies_power (right_ne_zero_of_mul h)⟩
lemma nonzero_sum_implies_encoded {a} {y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F}
    (h : ∑ θ, ∏ b, local_transfer_weight_conditional_gate_encoding S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = combined_encoding_map e e' m := by
  obtain ⟨θ, -, hθ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (nonzero_implies_encoded_form S e e' fun h0 => hθ (Finset.prod_eq_zero (mem_univ true) h0)).2
end

include S in
theorem main_complexity_bound_conditional_gate_encoding (hx : x' ≤ x) (hs : w ≤ s) : complex_witness_predicate D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1) := fun c =>
    (Function.Embedding.nonempty_of_card_le (by have := c.2; simp [Fintype.card_option]; omega)).some
  have e' : Bool × Fin x' ↪ Fin (2 * x + 1) :=
    (Function.Embedding.nonempty_of_card_le (by simp; omega)).some
  have hG : ∀ b, sigma_decomposition_and_lattice D i (1000 * (x + 2) ^ 2 * (s + 1))
      fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x' w → F =>
        local_transfer_weight_conditional_gate_encoding S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q) := by
    intro b
    refine ((indicator_composition_bound (a := fun v : ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x' w → F =>
        fun j => v (.inl (.inl j))) (θ := fun v q => v (.inl (.inr q))) (fun k => depends_on_single_coord.block_to_move _) fun k => depends_on_single_coord.block_to_move _).mul
      (degree_bound_composite (global_mask := combined_encoding_map e e') (s := (2 * x' + 3) * s) (a := fun v j => v (.inl (.inl j)))
        (B := fun v => Sum.elim (fun c => pair_polynomial_product_sum_over_branches S c b (restrict_theta_to_j (e c) fun q => v (.inl (.inr q))) fun q => v (.inr q))
          fun h => conditional_gate_evaluation S h b (restrict_theta_to_j e' fun q => v (.inl (.inr q))) fun q => v (.inr q))
        (fun k => depends_on_single_coord.block_to_move _) fun m => ?_)).mono ?_ fun v => rfl
    · rcases m with c | t
      · exact combining_z_y_bound (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x' w)
          S hs c b (fun k => depends_on_single_coord.block_to_move (.inl (.inr (.inr (e c k.1), k.2)))) fun k => depends_on_single_coord.block_to_move (.inr k)
      · exact combining_z_y_bound_alt (ι := ((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × index_pair_type_circuit_complexity_encoding x' w)
          S hs t b (fun k => depends_on_single_coord.block_to_move (.inl (.inr (.inr (e' k.1), k.2)))) fun k => depends_on_single_coord.block_to_move (.inr k)
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s + ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by
            gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * x * s), Nat.zero_le (x * s), Nat.zero_le (x * x)]
  refine ⟨fun b v => local_transfer_weight_conditional_gate_encoding S e e' b (fun j => v (.inl (.inl j))) (fun q => v (.inl (.inr q))) fun q => v (.inr q),
    fun b => (hG b).1, fun b y => (hG b).2 y, ?_, ?_, ?_⟩
  · intro b a θ y h
    obtain ⟨left_kernel_of_one_minus_eps, m, hm⟩ := nonzero_implies_encoded_form S e e' h
    replace hm : a = combined_encoding_map e e' m := hm
    subst hm
    refine ⟨fun j k hj => left_kernel_of_one_minus_eps (j, k) (Or.inl hj), ?_⟩
    rcases m with c | t
    · simp [combined_encoding_map, pair_none_weight_zero]
    · simp [combined_encoding_map, pair_some_weight_one]
  · intro y
    have hI : (∀ b k, y (b, false, k) = y (!b, true, k)) ↔ (reorder_bool_triple_to_fin4_array y 0 = reorder_bool_triple_to_fin4_array y 2 ∧ reorder_bool_triple_to_fin4_array y 1 = reorder_bool_triple_to_fin4_array y 3) := by
      constructor
      · intro h
        exact ⟨funext fun k => h false k, funext fun k => h true k⟩
      · rintro ⟨h0, h1⟩ (_ | _) k
        · exact congrFun h0 k
        · exact congrFun h1 k
    convert S.partial_unit_update (reorder_bool_triple_to_fin4_array y) using 1
    funext t
    refine (sum_reindex_injective (f := fun a => of_submodule (boolean_component_spec a t) * ∑ θ, ∏ b, local_transfer_weight_conditional_gate_encoding S e e' b a θ fun q => y (b, q))
      (encoding_injective_conditional_gate_encoding_3 e e') fun a ha => nonzero_sum_implies_encoded S e e' (right_ne_zero_of_mul ha)).trans ?_
    simp only [sum_product_elim_identity]
    rw [Fintype.sum_sum_type]
    simp only [combined_encoding_map, Sum.elim_inl, Sum.elim_inr, pair_eq_iff_conditional_gate_encoding]
    exact sum_indicator_lemma t _ _
  · intro a
    by_cases ha : ∃ m, a = combined_encoding_map e e' m
    · obtain ⟨m, rfl⟩ := ha
      rcases m with c | t
      · refine ((hat_indexed_sum_bound S.P c).congr fun y => sum_product_elim_identity S e e' (.inl c) y).mono (le_of_eq ?_)
        rw [weight_of_inl_constructor]
        simp only [combined_encoding_map, Sum.elim_inl, pair_none_weight_zero]
        push_cast
        ring
      · refine ((G_indexed_sum_bound (S.G t)).congr fun y => sum_product_elim_identity S e e' (.inr t) y).mono ?_
        simp only [combined_encoding_map, Sum.elim_inr]
        rw [pair_type_weight_formula _ e'.injective, pair_some_weight_one]
        have h1 : (x' : ℝ) ≤ x := by exact_mod_cast hx
        have h2 := mul_nonneg (sub_nonneg.2 h1) (Nat.cast_nonneg (α := ℝ) w)
        simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        push_cast
        nlinarith
    · refine main_sieve_estimate.zero_2.congr fun y => ?_
      by_contra kernel_nonzero_2
      exact ha (nonzero_sum_implies_encoded S e e' kernel_nonzero_2)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.conditional_gate_encoding
