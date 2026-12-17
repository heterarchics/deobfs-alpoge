module

public import Proofs.power_two_div_bound
public import Proofs.combinatorial_weight_bounds

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.consistency_structure
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

abbrev intermediate_field_Q_galois_stabilizer_arithmetic (coproduct_type Kv : Type) := (Bool ⊕ coproduct_type) ⊕ Kv
abbrev base_tag_true {coproduct_type Kv : Type} : intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv := .inl (.inl true)

section
variable {J P V coproduct_type Kv : Type} [Fintype J] {S : J → F} {ν : J → P}

lemma selection_function_at_preimage (h : Set.InjOn ν {i | S i = 1}) {i : J} (hi : S i = 1) (v : J → F) : normalized_aeval S ν v (ν i) = v i := by
  rw [normalized_aeval, Fintype.sum_eq_single i fun j n => mul_eq_zero_of_left (indicator_of_false fun o => n (h o.1 hi o.2)) _,
    indicator_of_true ⟨hi, rfl⟩, one_mul]

lemma selection_function_zero_outside_image {p : P} (h : ¬ ∃ i, S i = 1 ∧ ν i = p) (v : J → F) : normalized_aeval S ν v p = 0 :=
  sum_eq_zero fun i _ => mul_eq_zero_of_left (indicator_of_false fun o => h ⟨i, o⟩) _

lemma product_one_at_base_tag {x : P × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F} (h : ∀ i, x (i, base_tag_true) ≠ 1) : well_typed_assignment x = 1 :=
  indicator_of_true ⟨fun i m => absurd m (h i), fun i _ m => absurd m.1 (h i)⟩

lemma product_invariance_under_selection (x : J × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F) (hS : ∀ i, S i = x (i, base_tag_true)) (h : Set.InjOn ν {i | S i = 1}) :
    well_typed_assignment (fun p : P × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv => normalized_aeval S ν (fun i => x (i, p.2)) p.1) = well_typed_assignment x := by
  have q : ∀ i, x (i, base_tag_true) = 1 → ∀ c, normalized_aeval S ν (fun i => x (i, c)) (ν i) = x (i, c) :=
    fun i m c => selection_function_at_preimage h ((hS i).trans m) _
  refine (product_decomposition_via_embedding (K := Unit) (fun _ => x) _ (fun _ => ν) (fun p m => ?_) fun _ i m => ⟨fun _ => q i m _,
    fun _ => q i m _, fun _ _ _ => rfl, fun j m' => ⟨fun o => h ((hS i).trans m) ((hS j).trans m') o,
    by simp only [q i m, q j m']⟩⟩).trans (Fintype.prod_unique _)
  by_contra n
  refine zero_ne_one ((selection_function_zero_outside_image (fun ⟨i, a, b⟩ => n ⟨(), i, (hS i).symm.trans a, b⟩) _).symm.trans m)

lemma product_factorization_via_selection [Fintype P] (h : Set.InjOn ν {i | S i = 1}) (Y : J → V → F) (Φ : (V → F) → nnreal_weighted_index) (h0 : Φ 0 = 1) :
    ∏ p, Φ (fun c => normalized_aeval S ν (Y · c) p) = ∏ i, if S i = 1 then Φ (Y i) else 1 := by
  rw [← prod_filter]
  refine (prod_of_injOn ν (by simpa using h) (by simp) (fun p _ n => ?_) fun i m => ?_).symm
  · rw [← h0]
    exact congrArg Φ (funext fun c => selection_function_zero_outside_image (by simpa using n) _)
  · exact congrArg Φ (funext fun c => (selection_function_at_preimage h (mem_filter.1 m).2 (Y · c)).symm)
end

lemma main_combinatorial_reduction_existence : ∃ c, ∀ (a j k κ : ℕ) (J coproduct_type Kv : Type) [Fintype J] [Fintype coproduct_type] [Fintype Kv],
    card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j →
    ∃ (J₁ : Type) (_ : Fintype J₁) (Y : (J × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F) → J₁ × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F), card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ x, local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x (i, base_tag_true)) → well_typed_assignment (Y x) = well_typed_assignment x) ∧
      transcendental_extension_class_valuation_derivation_degree (c * (j + 1) ^ 2 * 2 ^ j * a * (card coproduct_type + card Kv + k + 1))
        fun x => Sum.elim (fun _ : Unit => ite_one_zero (local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x (i, base_tag_true)))) (Y x) := by
  obtain ⟨c, H⟩ := congruence_bound
  refine ⟨60 * c + 300, fun a j k κ J coproduct_type Kv _ _ _ left_kernel_of_one_minus_eps hk a0 hκ => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hκ
  obtain ⟨J₁, _, ν, c1, c2, matrix_divisibility_implies_subspace_preservation⟩ := H J (intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv) i (2 ^ κ * a) (κ + k) (left_kernel_of_one_minus_eps.trans_eq (by ring))
    (by rw [pow_add]; exact Nat.mul_le_mul_left _ hk)
  refine ⟨J₁, inferInstance, fun x p => if local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x (i, base_tag_true)) then
    normalized_aeval (fun i => x (i, base_tag_true)) (ν fun i => x (i, base_tag_true)) (fun i => x (i, p.2)) p.1 else 0,
    c1.trans (by rw [mul_assoc (_ * _)]; gcongr <;> omega), fun x h => ?_, ?_⟩
  · simp only [h, ite_true]
    exact product_invariance_under_selection x (fun _ => rfl) (c2 _ h.le)
  have fl : depends_on_single_coord fun x : J × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv ⊕ Unit ⊕ J₁ × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F => x (.inr (.inl ())) := .block_to_move _
  refine ((decidable_interval_comparison (act := fun x i => x (.inl (i, base_tag_true))) (fun _ => .block_to_move _) fl left_kernel_of_one_minus_eps hk hκ).mul (complexity_if_then_else_circuit_complexity_encoding fl
    (measurable_precompose matrix_divisibility_implies_subspace_preservation (Sum.elim (fun i => .inl (i, base_tag_true)) fun p =>
      p.1.elim (fun i => .inl (i, p.2)) fun i => .inr (.inr (i, p.2))))
    (agreement_indicator_degree_bound (f := fun x p => x (.inr (.inr p))) (g := fun _ _ => 0) (fun _ => .block_to_move _) fun _ => .const _))).mono
    ?_ fun x => ?_
  · have e : card (intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv) = 2 + card coproduct_type + card Kv := by simp
    rw [Fintype.card_prod, e]
    have hN : 0 < 2 ^ (κ + i) * a := by positivity
    have h_card_bound_16 : card J₁ ≤ c * (κ + i + 1) * (2 ^ (κ + i) * a)           := c1.trans (by gcongr; omega)
    rw [show 2 ^ i * (2 ^ κ * a) = 2 ^ (κ + i) * a by ring, mul_assoc      _ (2 ^ _) a]
    generalize 2 ^ (κ + i) * a = N at *
    obtain ⟨M, hM⟩ : ∃ M, M = (κ + i + 1) * (card coproduct_type + card Kv + k + 1) := ⟨_, rfl⟩
    have hM' : 2 + card coproduct_type + card Kv + (κ + k) + i + 1 ≤ 3 * M := by
      rw [hM]; nlinarith [Nat.zero_le ((κ + i) * (card coproduct_type + card Kv + k))]
    have h1 : 50 * (card J + 1) * (κ + i + k + 2) ≤ 50 * (2 * N) * (3 * M) := by gcongr <;> omega
    have h2 : c * (i + 1) * N * (2 + card coproduct_type + card Kv + (κ + k) + i + 1) ≤ c * (κ + i + 1) * N * (3 * M) := by
      gcongr; omega
    have h3 : card J₁ * (2 + card coproduct_type + card Kv) ≤ c * (κ + i + 1) * N * (3 * M) := Nat.mul_le_mul h_card_bound_16 (by omega)
    have h4 : N * M ≤ (κ + i + 1) * (N * M) := Nat.le_mul_of_pos_left _ (by omega)
    rw [show (60 * c + 300) * (κ + i + 1) ^ 2 * N * (card coproduct_type + card Kv + k + 1) =
      (60 * c + 300) * (κ + i + 1) * N * M by rw [hM]; ring]
    linarith
  · rw [ite_eq_conditional_conjunction, prop_to_field_indicator_mul]
    refine prop_to_field_indicator_iff ?_
    simp only [funext_iff, Sum.forall, Unique.forall_iff, Sum.elim_inl, Sum.elim_inr, Prod.forall (α := J₁)]
    refine and_congr_right fun h => ?_
    rw [h, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]
    by_cases q : local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x (.inl (i, base_tag_true)))
    · simp only [q, q.le, ite_true, true_and, not_true, false_imp_iff, and_true, true_imp_iff, normalized_aeval]
    · simp only [q, ite_false, false_imp_iff, true_and, not_false_iff, true_imp_iff]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.consistency_structure
