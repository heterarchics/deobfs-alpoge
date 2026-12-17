module

public import Proofs.box_factorization_property
public import Proofs.power_two_div_bound
import Proofs.sum_reindex_factorization
import Proofs.combinatorial_factorization_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.valuation_trivial

private lemma poly_pow_le_exp_bound (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  calc (j + 1) ^ 6 * 2 ^ j = (j + 1) ^ 3 * (j + 1) ^ 3 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) * (8 * 2 ^ j) * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show 8 ^ j = 2 ^ j * 2 ^ j * 2 ^ j by rw [← mul_pow, ← mul_pow]; rfl]; ring

private lemma product_indicator_collapse {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J coproduct_type Kv : Type} (y : J × consistency_structure.intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv → F) :
    (∏ κ : Fin (j + 1), if consistency_structure.local_data_structure_local_embedding_approximation_2 a κ n then well_typed_assignment y else 1) = well_typed_assignment y := by
  obtain ⟨κ, hκ⟩ := consistency_structure.exists_interval_index h
  unfold well_typed_assignment
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [indicator_of_false q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

theorem existence_of_bounded_code : ∃ c, ∀ (T W a j k : ℕ) (Q J coproduct_type Kv : Type) [Fintype Q] [Fintype J] [Fintype coproduct_type] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card coproduct_type + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
      factorization_property_circuit_complexity_encoding (c * 8 ^ j * W * a * (card coproduct_type + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card coproduct_type + card Kv + 1))
        (fun x : bool_vec T → Q × J × ((Bool ⊕ coproduct_type) ⊕ Kv) → F =>
          ite_one_zero (good_function_structure_probabilistic_independence_bounds fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * product_with_bool_split x)
        (product_with_bool_split (Q := Q') (J := J') (coproduct_type := Fin j ⊕ coproduct_type) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := consistency_structure.finite_product_over_index
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J coproduct_type Kv _ _ _ _ hQ left_kernel_of_one_minus_eps hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × consistency_structure.intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (factorization_property_circuit_complexity_encoding.comp (g := product_with_bool_split (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [product_with_bool_split, prop_to_field_indicator_true, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => consistency_structure.product_one_at_base_tag fun i => hE.elim (q, i, consistency_structure.base_tag_true)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have pow_j_le_w : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ good_function_structure_probabilistic_independence_bounds Z exponential_size_bound product_le_exponential card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J coproduct_type Kv hQ left_kernel_of_one_minus_eps hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => consistency_structure.existence_of_factorization_with_product_identity (Q := Q₁ κ) (J := J₁ κ) (coproduct_type := coproduct_type) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (product_le_exponential κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, good_function_structure_probabilistic_independence_bounds κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => card_le_two_pow_threshold κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := exponential_size_bound κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine consistency_structure.product_factorization_lemma (A := Σ κ, Q₁ κ × J₁ κ × consistency_structure.intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((uniformly_expressible_family.finset_prod_x fun κ => (uniformly_expressible_family.of_fintype_sum (bound_le_two_pow_threshold κ)).multi_poly_index_map (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × consistency_structure.intermediate_field_Q_galois_stabilizer_arithmetic coproduct_type Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card coproduct_type + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (exponential_size_bound κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((product_le_exponential κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card coproduct_type + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card coproduct_type + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, poly_pow_le_exp_bound j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card coproduct_type + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card coproduct_type + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, poly_pow_le_exp_bound j]
      _ = _ := by ring
  · rw [prod_ite_eq_ite_all]
    exact prop_to_field_indicator_iff ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .block_to_move _]
  · have e : ∀ κ, product_with_bool_split (Z κ x) = _ := fun κ => complex_expression_le_bound κ x (h κ)
    simp only [product_with_bool_split, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (product_indicator_collapse ((card_le_univ _).trans left_kernel_of_one_minus_eps) _).symm

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
