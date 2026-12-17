module

public import Proofs.box_factorization_property
public import Proofs.selection_product_factorization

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

lemma cardinality_extension_lemma {T s : ℕ} {ι B : Type} [Fintype B] {p : (bool_vec T → ι ⊕ B → F) → Prop} {q : (bool_vec T → ι → F) → Prop}
    (h : expressible_by_small_shifted_circuit s fun x => ite_one_zero (p x)) (f : (bool_vec T → ι → F) → bool_vec T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : expressible_by_small_shifted_circuit (card B + s) fun x => ite_one_zero (q x) :=
  complexity_monotone_extension (sum_over_auxiliary_low_complexity h) le_rfl fun x => (decomposition_data_ball_containment_transcendence.h_sum_indicator_eq.sum_ite_eq_left _ (e x)).symm

lemma product_factorization_lemma {T s a : ℕ} {ι κ A : Type} [Fintype A] {f : (bool_vec T → ι → F) → nnreal_weighted_index} {g : (bool_vec T → κ → F) → nnreal_weighted_index}
    {P : (bool_vec T → ι → F) → Prop} (U : (bool_vec T → ι → F) → bool_vec T → A → F) (hA : card A ≤ a)
    (hL : expressible_by_small_shifted_circuit_single s 0 fun x : bool_vec T → ι ⊕ A → F =>
      ite_one_zero (P (fun h i => x h (.inl i)) ∧ (fun h i => x h (.inr i)) = U fun h i => x h (.inl i)))
    (r : (ι ⊕ A → F) → κ → F) (hr : ∀ k, depends_on_single_coord (r · k)) (e : ∀ x, P x → f x = g fun h => r (Sum.elim (x h) (U x h))) :
    factorization_property_circuit_complexity_encoding s 0 a (fun x => ite_one_zero (P x) * f x) g := by
  refine ⟨A, inferInstance, _, r, hA, hL, fun _ => is_sign_type_value.ite_one_zero _, hr, fun x => ?_⟩
  simp only [Sum.elim_inl, Sum.elim_inr, card_conj, mul_assoc, ← mul_sum]
  rw [sum_ite_eq_right (U x) fun u => g fun h => r (Sum.elim (x h) (u h))]
  by_cases h : P x
  · rw [e x h]
  · rw [indicator_of_false h, zero_mul, zero_mul]

lemma arithmetic_inequality_bound_combinatorial_factorization {c d j W a t k T P q n : ℕ} (hq : q ≤ W) (hn : n ≤ c * (j + 1) * P * a) (hT : T ≤ a * (t + 1))
    (a0 : 0 < a) (P0 : 0 < P) :
    q * (1 + n * (2 + t)) + (q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) +
      d * (j + 1) ^ 4 * W * (n * (2 + t) + T + 1)) ≤
      (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, u = P * a * (t + k + 1) := ⟨_, rfl⟩
  have u1 : a * (t + 1) ≤ u := by
    rw [hu, mul_assoc]; exact le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left _ P0)
  have u0 : 0 < a * (t + 1) := by positivity
  have h1 : n * (2 + t) ≤ 2 * c * (j + 1) * u :=
    (Nat.mul_le_mul hn (show 2 + t ≤ 2 * (t + k + 1) by omega)).trans_eq (by rw [hu]; ring)
  have h2 : u ≤ (j + 1) * u := Nat.le_mul_of_pos_left _ (by omega)
  have h3 : n * (2 + t) + T + 1 ≤ (2 * c + 2) * ((j + 1) * u) := by linarith
  have pow_four_le_two_pow : ∀ e ≤ 4, (j + 1) ^ e ≤ (j + 1) ^ 4 := fun e h => Nat.pow_le_pow_right (by omega) h
  have h4 : q * (1 + n * (2 + t)) ≤ W * ((j + 1) ^ 4 * ((2 * c + 2) * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (by omega) (h3.trans (Nat.le_mul_of_pos_left _ (by positivity))))
  have h5 : q * (c * (j + 1) ^ 2 * P * a * (t + k + 1)) ≤ W * (c * ((j + 1) ^ 4 * ((j + 1) * u))) :=
    Nat.mul_le_mul hq (le_trans (le_of_eq (by rw [hu]; ring))
      (Nat.mul_le_mul_left c (Nat.mul_le_mul_right ((j + 1) * u) (pow_four_le_two_pow 1 (by omega)))))
  have reduction_coordinate_height_dichotomy := Nat.mul_le_mul_left (d * (j + 1) ^ 4 * W) h3
  rw [show (d + 1) * (3 * c + 2) * (j + 1) ^ 5 * P * W * a * (t + k + 1) =
    (d + 1) * (3 * c + 2) * (W * ((j + 1) ^ 4 * ((j + 1) * u))) by rw [hu]; ring]
  have : 0 ≤ d * c * (W * ((j + 1) ^ 4 * ((j + 1) * u))) := Nat.zero_le _
  linarith

lemma finite_product_over_index : ∃ c, ∀ (T W a j k κ : ℕ) (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 0 < a → κ ≤ j → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T →
    T ≤ a * (card coproduct_type + card Kv + 1) →
    ∃ (Q₁ J₁ : Type) (_ : Fintype Q₁) (_ : Fintype J₁) (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J → F) → Prop)
      (Z : (bool_vec T → Q × J × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F) → bool_vec T → Q₁ × J₁ × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F),
      2 ^ κ * card Q₁ ≤ c * (j + 1) ^ 3 * W ∧ card J₁ ≤ c * (j + 1) * 2 ^ κ * a ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
      (∀ x, good_function_structure_probabilistic_independence_bounds (fun p => x p.1 (p.2.1, p.2.2, base_tag_true)) → product_with_bool_split (Z x) =
        ∏ g, ∏ q, if local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x g (q, i, base_tag_true)) then well_typed_assignment fun p => x g (q, p) else 1) ∧
      expressible_by_small_shifted_circuit (c * (j + 1) ^ 5 * 2 ^ j * W * a * (card coproduct_type + card Kv + k + 1))
        fun x : bool_vec T → Q × J × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv ⊕ Q₁ × J₁ × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F =>
          ite_one_zero (good_function_structure_probabilistic_independence_bounds (fun p => x p.1 (.inl (p.2.1, p.2.2, base_tag_true))) ∧
            (fun g p => x g (.inr p)) = Z fun g p => x g (.inl p)) := by
  obtain ⟨c, H⟩ := main_combinatorial_reduction_existence
  obtain ⟨d, D⟩ := global_assignment_equiv_product
  refine ⟨(d + 1) * (3 * c + 2), fun T W a j k κ Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hk a0 hκ hW hW' hT => ?_⟩
  obtain ⟨J₁, _, Y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := H a j k κ J coproduct_type Kv left_kernel_of_one_minus_eps hk a0 hκ
  obtain ⟨Q₁, _, is_valid_config, ν, d1, d2, d3, two_le_W3_two_pow_2⟩ := D T W j κ Q (J₁ × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv) hQ hκ hW hW'
  let fl : (bool_vec T × Q × J → F) → bool_vec T × Q → F := fun S p => ite_one_zero (local_data_structure_local_embedding_approximation_2 a κ (wt fun i => S (p.1, p.2, i)))
  let fx : (bool_vec T → Q × J × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F) → bool_vec T × Q → F := fun x => fl fun p => x p.1 (p.2.1, p.2.2, base_tag_true)
  refine ⟨Q₁, J₁, inferInstance, inferInstance, fun S => is_valid_config (fl S),
    fun x g p => normalized_aeval (fx x) (ν (fx x)) (fun r => Y (fun s => x r.1 (r.2, s)) p.2) (g, p.1),
    d1.trans (by gcongr; nlinarith), parameter_y_at_least_one.trans (by gcongr; nlinarith), fun S h => d2 _ ?_, fun x h => ?_, ?_⟩
  · rw [mul_assoc] at h ⊢
    exact weighted_slice_bound a0 (by simpa [mul_comm] using hQ) S h
  · rw [product_with_bool_split, ← Fintype.prod_prod_type', ← Fintype.prod_prod_type']
    refine (product_factorization_via_selection (d3 _ h) (fun r => Y fun s => x r.1 (r.2, s)) well_typed_assignment (product_one_at_base_tag fun _ => zero_ne_one)).trans
      (prod_congr rfl fun r _ => ?_)
    by_cases q : local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x r.1 (r.2, i, base_tag_true))
    · rw [ite_eq_left q, ite_eq_left (indicator_of_true q), y2 _ q]
    · rw [ite_eq_right q, ite_eq_right fun o => q (bool_to_field_eq_one_iff_circuit_complexity_encoding_3.1 o)]
  refine frobenius_power_apply.mono (cardinality_extension_lemma (B := Q × (Unit ⊕ J₁ × intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv)) (complexity_monotone_extension (product_complexity_additive (frobenius_power_apply.loc (measurable_forall fun q : Q =>
    measurable_precompose h_zero_set_cover (Sum.elim (fun s => .inl (.inl (q, s))) fun s => .inr (q, s))))
    (compose_lift_function (f := fun x => Sum.elim (fun q => x (.inr (q, .inl ()))) fun p =>
      p.1.elim (fun q => x (.inr (q, .inr p.2))) fun q => x (.inl (.inr (q, p.2)))) two_le_W3_two_pow_2 ?_)) le_rfl
      fun x => by rw [prod_ite_eq_ite_all, prop_to_field_indicator_mul])
    (fun x g p => Sum.elim (fun _ => fx (fun g s => x g (.inl s)) (g, p.1)) (Y fun s => x g (.inl (p.1, s))) p.2)
    fun x b => ?_) ?_
  · rintro (q | ⟨q | q, p⟩) <;> exact .block_to_move _
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun h => funext₂ fun g p => congrFun (h g p.1) p.2, fun h g q => h ▸ rfl⟩).trans
      (and_congr_right ?_)
    rintro rfl
    exact and_congr_right' ⟨fun h => funext₂ fun g p => h g p.1 p.2, fun h g q p => congrFun₂ h g (q, p)⟩
  · have e : card (intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv) = 2 + (card coproduct_type + card Kv) := by simp [add_assoc]
    simp only [Fintype.card_prod, e, Fintype.card_sum (α := Unit),           Fintype.card_unit]
    exact arithmetic_inequality_bound_combinatorial_factorization hQ (parameter_y_at_least_one.trans (by gcongr)) hT a0 (Nat.two_pow_pos      j)

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.consistency_structure
