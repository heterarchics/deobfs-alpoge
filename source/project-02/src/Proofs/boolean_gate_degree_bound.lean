module

public import Proofs.field_encoding_injectivity
public import Proofs.degree_bound_embedding

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding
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
    (y : Bool × index_pair_type_circuit_complexity_encoding x' w → F) : nnreal_weighted_index :=
  ∑ t, S.P c (cond b 1 0) (fun k => z (none, k)) (fun q => y (false, q)) (fun q => z (some (false, q.1), q.2)) t *
    S.P c (cond b 2 3) (fun k => z (none, k)) (fun q => y (true, q)) (fun q => z (some (true, q.1), q.2)) t

def conditional_gate_evaluation (S : degree_bound_structure D i p x' w s) (h b : Bool) (z : (Bool × Fin x') × Fin w → F) (y : Bool × index_pair_type_circuit_complexity_encoding x' w → F) : nnreal_weighted_index :=
  cond b (is_unit_of_is_unit_submodule (z = fun q => y (q.1.1, q.1.2, q.2))) (S.G h ![fun q => y (false, q), fun q => z ((false, q.1), q.2),
    fun q => z ((true, q.1), q.2), fun q => y (true, q)])

variable (S : degree_bound_structure D i p x' w s)

lemma pair_poly_product_degree_bound_with_gate [Nonempty ι] (hs : w ≤ s) (c : Fin (x' + 1)) (b : Bool)
    {z : (ι → F) → Option (Bool × Fin c) × Fin w → F} {y : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x' w → F} (hz : ∀ k, depends_on_single_coord (z · k))
    (hy : ∀ k, depends_on_single_coord (y · k)) : sigma_decomposition_and_lattice D i ((2 * x' + 3) * s) fun u => pair_polynomial_product_sum_over_branches S c b (z u) (y u) := by
  have k : ∀ (v : Fin 4) (e : Bool), sigma_decomposition_and_lattice D i s fun u : ι ⊕ index_pair_type_circuit_complexity_encoding (x' + 1 - c) w → F =>
      S.P c v (fun k => z (fun j => u (.inl j)) (none, k)) (fun q => y (fun j => u (.inl j)) (e, q))
        (fun q => z (fun j => u (.inl j)) (some (e, q.1), q.2)) fun q => u (.inr q) := fun v e =>
    S.degree_bound_field c v (fun _ => (hz _).reindex_chain _) (fun _ => (hy _).reindex_chain _) (fun _ => (hz _).reindex_chain _) fun _ => .block_to_move _
  refine ((k (cond b 1 0) false).mul (k (cond b 2 3) true)).growth_bound_finset_sum.mono ?_ fun _ => rfl
  have : (x' + 1 - c) * w ≤ (x' + 1) * s := Nat.mul_le_mul (Nat.sub_le ..) hs
  simp only [Fintype.card_prod, Fintype.card_fin]
  nlinarith

lemma conditional_gate_degree_bound (hs : w ≤ s) (h b : Bool) {z : (ι → F) → (Bool × Fin x') × Fin w → F}
    {y : (ι → F) → Bool × index_pair_type_circuit_complexity_encoding x' w → F} (hz : ∀ k, depends_on_single_coord (z · k)) (hy : ∀ k, depends_on_single_coord (y · k)) :
    sigma_decomposition_and_lattice D i ((2 * x' + 3) * s) fun u => conditional_gate_evaluation S h b (z u) (y u) := by
  cases b
  · refine (S.degree_bound_G h fun v k => ?_).mono (by nlinarith) fun _ => rfl
    fin_cases v
    exacts [hy _, hz _, hz _, hy _]
  · refine (sigma_decomposition_and_lattice.indicator_is_good (agreement_indicator_degree_bound hz fun _ => hy _)).mono ?_ fun _ => rfl
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    nlinarith [Nat.mul_le_mul_left (2 * x') hs]

lemma option_sum_decomposition_conditional_gate_encoding {A B : Type} [Fintype A] [Fintype B] (H : (B → F) → (A × B → F) → (A × B → F) → nnreal_weighted_index) :
    ∑ z : Option (Bool × A) × B → F, H (fun k => z (none, k)) (fun q => z (some (false, q.1), q.2))
      (fun q => z (some (true, q.1), q.2)) = ∑ θ, ∑ f₀, ∑ f₁, H θ f₀ f₁ := by
  simp only [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ⟨fun z => (fun k => z (none, k), fun q => z (some (false, q.1), q.2),
    fun q => z (some (true, q.1), q.2)), fun u q => q.1.elim (u.1 q.2) fun a => cond a.1 u.2.2 u.2.1 (a.2, q.2),
    fun z => funext ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  rintro ⟨_ | ⟨_ | _, a⟩, k⟩ <;> rfl

lemma pair_poly_hat_identity (c : Fin (x' + 1)) (y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F) :
    ∑ z, ∏ b, pair_polynomial_product_sum_over_branches S c b z (fun q => y (b, q)) = hat S.P c (reorder_bool_triple_to_fin4_array y) := by
  rw [hat, ← option_sum_decomposition_conditional_gate_encoding]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.prod_bool, mul_comm, pair_polynomial_product_sum_over_branches, pair_polynomial_product_sum_over_branches, Fintype.sum_mul_sum]
  refine sum_congr rfl fun t₀ _ => sum_congr rfl fun t₁ _ => ?_
  simp only [reorder_bool_triple_to_fin4_array, cond, Matrix.cons_val]
  ring

lemma gate_hat_identity (h : Bool) (y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F) :
    ∑ z, ∏ b, conditional_gate_evaluation S h b z (fun q => y (b, q)) = S.G h (reorder_bool_triple_to_fin4_array y) := by
  simp only [Fintype.prod_bool, conditional_gate_evaluation, cond, sum_ite_eq_right]
  rfl

lemma quadruple_sum_commute {A B : Type} [Fintype A] [Fintype B] (H : A → A → B → B → nnreal_weighted_index) :
    ∑ a, ∑ a', ∑ b, ∑ b', H a a' b b' = ∑ b, ∑ b', ∑ a, ∑ a', H a a' b b' := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv ⟨fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1), fun u => (u.2.2.1, u.2.2.2, u.1, u.2.1),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

lemma pair_poly_hat_degree_bound_via_reorder (P : tensor_decomposition_data x' w) (c : Fin (x' + 1)) : is_data_bundle (fun q : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w => q.2.1)
    (w + 2 * ((x' + 1 - c) * w)) fun y => hat P c (reorder_bool_triple_to_fin4_array y) := by
  refine ((sum_degree_additivity fun θ => sum_degree_additivity fun t₀ => sum_degree_additivity fun t₁ =>
    (double_restriction_degree_zero (fun q => (false, false, q)) (fun q => (true, false, q)) false (fun _ => rfl) (fun _ => rfl)
      fun X₀ X₁ => ∑ f, P c 0 θ X₀ f t₀ * P c 1 θ X₁ f t₁).mul
    (double_restriction_degree_zero (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => ∑ f, P c 2 θ X₂ f t₁ * P c 3 θ X₃ f t₀)).mono (le_of_eq ?_)).congr fun y => ?_
  · simp [Nat.cast_sub c.2.le]; ring
  · refine sum_congr rfl fun θ _ => (quadruple_sum_commute _).trans ?_
    simp only [Fintype.sum_mul_sum, mul_assoc]
    rfl

lemma gate_hat_degree_bound_via_reorder (G : (Fin 4 → index_pair_type_circuit_complexity_encoding x' w → F) → nnreal_weighted_index) : is_data_bundle (fun q : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w => q.2.1) (2 * (x' * w))
    fun y => G (reorder_bool_triple_to_fin4_array y) :=
  (uniform_sd_cardinality_lift (fun q : Bool × index_pair_type_circuit_complexity_encoding x' w => (q.1, false, q.2)) false (fun _ => rfl) fun u =>
    double_restriction_degree_zero (fun q => (true, true, q)) (fun q => (false, true, q)) true (fun _ => rfl) (fun _ => rfl)
      fun X₂ X₃ => G ![fun q => u (false, q), fun q => u (true, q), X₂, X₃]).mono (by simp)

section
variable (e : ∀ c : Fin (x' + 1), Option (Bool × Fin c) ↪ Fin (2 * x + 1)) (e' : Bool × Fin x' ↪ Fin (2 * x + 1))

def combined_encoding_map : Fin (x' + 1) ⊕ Bool → Bool ⊕ Fin (2 * x + 1) → F :=
  Sum.elim (fun c => encode_pair_to_field none (e c)) fun h => encode_pair_to_field (some h) e'
lemma encoding_weight_inl (c) : wt (combined_encoding_map e e' (.inl c)) = 2 * c + 1 := by
  simp [combined_encoding_map, weight_degree_formula none (e c).injective, encode_none_is_zero]
lemma encoding_injective_conditional_gate_encoding_2 : (combined_encoding_map e e').Injective := by
  rintro (c | h) (c' | h') k
  · have := (encoding_weight_inl e e' c).symm.trans ((congrArg wt k).trans (encoding_weight_inl e e' c'))
    exact congrArg _ (Fin.ext (by omega))
  · cases encode_determines_t k
  · cases encode_determines_t k
  · cases encode_determines_t k; rfl

def local_transfer_weight_conditional_gate_encoding (b : Bool) (a : Bool ⊕ Fin (2 * x + 1) → F) (θ : (Bool ⊕ Fin (2 * x + 1)) × Fin w → F)
    (y : Bool × index_pair_type_circuit_complexity_encoding x' w → F) : nnreal_weighted_index :=
  is_unit_of_is_unit_submodule (product_weighted_pair a θ) * indicator_one (combined_encoding_map e e') a
    (Sum.elim (fun c => pair_polynomial_product_sum_over_branches S c b (restrict_theta_to_j (e c) θ) y) fun h => conditional_gate_evaluation S h b (restrict_theta_to_j e' θ) y)

lemma transfer_sum_product_identity (m) (y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F) :
    ∑ θ, ∏ b, local_transfer_weight_conditional_gate_encoding S e e' b (combined_encoding_map e e' m) θ (fun q => y (b, q)) =
      m.elim (hat S.P · (reorder_bool_triple_to_fin4_array y)) (S.G · (reorder_bool_triple_to_fin4_array y)) := by
  simp only [local_transfer_weight_conditional_gate_encoding, indicator_sum_at_image (encoding_injective_conditional_gate_encoding_2 e e'), prod_mul_distrib, prod_ite_eq_ite_all, forall_const]
  rcases m with c | h
  · exact (sum_over_theta_identity none (e c).injective fun z => ∏ b, pair_polynomial_product_sum_over_branches S c b z fun q => y (b, q)).trans (pair_poly_hat_identity ..)
  · exact (sum_over_theta_identity (some h) e'.injective fun z => ∏ b, conditional_gate_evaluation S h b z fun q => y (b, q)).trans (gate_hat_identity ..)

lemma nonzero_weight_factorization {b a θ y} (h : local_transfer_weight_conditional_gate_encoding S e e' b a θ y ≠ 0) : product_weighted_pair a θ ∧ ∃ m, a = combined_encoding_map e e' m :=
  ⟨prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul h), nonzero_indicator_implies_in_image (right_ne_zero_of_mul h)⟩
lemma nonzero_sum_implies_factorization {a} {y : Bool × Bool × index_pair_type_circuit_complexity_encoding x' w → F}
    (h : ∑ θ, ∏ b, local_transfer_weight_conditional_gate_encoding S e e' b a θ (fun q => y (b, q)) ≠ 0) : ∃ m, a = combined_encoding_map e e' m :=
  let ⟨_, _, k⟩ := exists_ne_zero_of_sum_ne_zero h
  (nonzero_weight_factorization S e e' (fun q => k (prod_eq_zero (mem_univ false) q))).2
end

include S in
theorem main_bound_theorem_conditional_gate_encoding (hx : x' ≤ x) (hs : w ≤ s) : complex_witness_predicate D i p x x' w (1000 * (x + 2) ^ 2 * (s + 1)) := by
  have e := fun c : Fin (x' + 1) => (Function.Embedding.nonempty_of_card_le (α := Option (Bool × Fin c))
    (β := Fin (2 * x + 1)) (by simp; omega)).some
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Bool × Fin x') (β := Fin (2 * x + 1)) (by simp; omega)
  have multivariate_eval : ∀ b, sigma_decomposition_and_lattice D i (1000 * (x + 2) ^ 2 * (s + 1)) fun u : (_ ⊕ _) ⊕ _ → F => local_transfer_weight_conditional_gate_encoding S e e' b
      (fun j => u (.inl (.inl j))) (fun q => u (.inl (.inr q))) fun q => u (.inr q) := fun b => by
    refine ((vanishing_degree_bound (fun _ => .block_to_move _) fun _ => .block_to_move _).mul (indicator_degree_bound (s := (2 * x' + 3) * s) (fun _ => .block_to_move _)
      ?_)).mono ?_ fun _ => rfl
    · rintro (c | h) <;> simp only [Sum.elim_inl, Sum.elim_inr]
      exacts [pair_poly_product_degree_bound_with_gate S hs c b (fun _ => .block_to_move _) fun _ => .block_to_move _,
        conditional_gate_degree_bound S hs h b (fun _ => .block_to_move _) fun _ => .block_to_move _]
    · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
      calc _ ≤ (2 + (2 * x + 1)) * s +
            ((x + 1 + 2) * (x + 1 + 2 + 11 + 10 * (2 + (2 * x + 1) + (2 * x + 3) * s)) + 11) := by gcongr
        _ ≤ _ := by nlinarith [Nat.zero_le (x * s), Nat.zero_le (x * x * s), Nat.zero_le (x * x)]
  refine ⟨_, fun b => (multivariate_eval b).1, fun b => (multivariate_eval b).2, fun b a θ y h => ?_, fun y => ?_, fun a => ?_⟩
  · obtain ⟨h1, m, rfl⟩ := nonzero_weight_factorization S e e' (a := a) (θ := θ) h
    refine ⟨fun j k q => h1 (j, k) (.inl q), ?_⟩
    rcases m with c | h
    exacts [(encode_none_is_zero _).trans_le zero_le_one, (eval_some_eq_one ..).le]
  · have := S.triangular_map (reorder_bool_triple_to_fin4_array y)
    convert this using 1
    · simp [reorder_bool_triple_to_fin4_array, funext_iff]
    · funext t
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [sum_reindex_by_injection (encoding_injective_conditional_gate_encoding_2 e e') fun a h => nonzero_sum_implies_factorization S e e' (right_ne_zero_of_mul h)]
      simp only [transfer_sum_product_identity, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      simp only [combined_encoding_map, Sum.elim_inl, Sum.elim_inr, encode_injective_on_t, optional_elimination_sum]
  · simp only [Sum.elim_inl, Sum.elim_inr]
    by_cases q : ∃ m, a = combined_encoding_map e e' m
    swap
    · exact is_data_bundle.zero_2.congr fun y => by_contra fun k => q (nonzero_sum_implies_factorization S e e' k)
    obtain ⟨c | h, rfl⟩ := q
    · refine ((pair_poly_hat_degree_bound_via_reorder S.P c).mono (le_of_eq ?_)).congr fun y => transfer_sum_product_identity ..
      rw [encoding_weight_inl, show frame_derivative_formula (combined_encoding_map e e' (.inl c)) = 0 from encode_none_is_zero _]
      push_cast; ring
    · refine ((gate_hat_degree_bound_via_reorder (S.G h)).mono ?_).congr fun y => transfer_sum_product_identity ..
      have h1 : frame_derivative_formula (combined_encoding_map e e' (.inr h)) = 1 := eval_some_eq_one ..
      have h2 : wt (combined_encoding_map e e' (.inr h)) = _ := weight_degree_formula _ e'.injective
      have h3 : (x' : ℝ) * w ≤ x * w := by gcongr
      rw [h2, eval_some_eq_one, h1]
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      push_cast
      nlinarith [w.cast_nonneg (α := ℝ)]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.conditional_gate_encoding
