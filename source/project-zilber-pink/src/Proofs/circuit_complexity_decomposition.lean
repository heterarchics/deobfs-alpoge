module
public import Proofs.box_parameter_encoding
public import Proofs.compressed_representation_bound
import Proofs.product_reindexing
import Proofs.compressed_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

private lemma poly_times_pow_two_le_pow_eight (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1 + 1) ^ 3 ≤ 2 * (n + 1) ^ 3 := by nlinarith [Nat.mul_le_mul hn hn]
        have e := pow_succ 2 n
        omega
  calc (j + 1) ^ 6 * 2 ^ j = ((j + 1) ^ 3) ^ 2 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) ^ 2 * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by
      rw [show (8 : ℕ) ^ j = (2 ^ j) ^ 3 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring

private lemma product_eq_single_factor {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J hensel_lift_structure Kv : Type} (y : J × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv → F) :
    (∏ κ : Fin (j + 1), if structure_valid_config.local_data_structure_local_embedding_approximation_2 a κ n then e7_structure y else 1) = e7_structure y := by
  obtain ⟨κ, hκ⟩ := structure_valid_config.predicate_exists_fin h
  rcases (show e7_structure y = 1 ∨ e7_structure y = 0 by unfold e7_structure lift_equiv; split_ifs <;> simp) with h1 | h0
  · simp [h1]
  · rw [h0]
    exact Finset.prod_eq_zero (Finset.mem_univ κ) (by simp [hκ])

theorem main_decomposition_existence_circuit_complexity_encoding : ∃ c, ∀ (T W a j k : ℕ) (Q J hensel_lift_structure Kv : Type) [Fintype Q] [Fintype J] [Fintype hensel_lift_structure] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card hensel_lift_structure + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (good_function_structure_probabilistic_independence_bounds : (bool_vec T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → good_function_structure_probabilistic_independence_bounds S) ∧
      decomposition_property_circuit_complexity_encoding_4 (c * 8 ^ j * W * a * (card hensel_lift_structure + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card hensel_lift_structure + card Kv + 1))
        (fun x : bool_vec T → Q × J × ((Bool ⊕ hensel_lift_structure) ⊕ Kv) → F =>
          lift_equiv (good_function_structure_probabilistic_independence_bounds fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * product_with_bool_split x)
        (product_with_bool_split (Q := Q') (J := J') (hensel_lift_structure := Fin j ⊕ hensel_lift_structure) (Kv := Kv)) := by
  obtain ⟨tuple_x, hb⟩ := structure_valid_config.finite_product_over_index
  refine ⟨128 * (tuple_x + 1) ^ 2, ?_⟩
  intro T W a j k Q J hensel_lift_structure Kv _ _ _ _ hQ left_kernel_of_one_minus_eps ha hW h_witness_103 h_j_not_mem_t last_component_6
  rcases isEmpty_or_nonempty (Q × J) with kernel_nonzero | kernel_nonzero
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    refine decomposition_property_circuit_complexity_encoding_4.mono (s := 0) (α := 0) (a := 0) ?_ (Nat.zero_le _) le_rfl (Nat.zero_le _)
    convert decomposition_property_circuit_complexity_encoding_4.comp (T := T) (g := product_with_bool_split (Q := Empty) (J := Empty) (hensel_lift_structure := Fin j ⊕ hensel_lift_structure) (Kv := Kv))
      (fun (_ : Q × J × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv → F) (k : Empty × Empty × structure_valid_config.vector_field_and_frame_conditions (Fin j ⊕ hensel_lift_structure) Kv) => k.1.elim)
      (fun k => k.1.elim) using 1
    funext x
    simp only [product_with_bool_split, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, prop_to_field_indicator_true, one_mul]
    refine Finset.prod_eq_one fun g _ => Finset.prod_eq_one fun q _ => structure_valid_config.product_ne_one_everywhere fun i => ?_
    exact (kernel_nonzero.false (q, i)).elim
  have hj : ∀ κ : Fin (j + 1), (κ : ℕ) ≤ j := fun κ => Nat.lt_succ_iff.mp κ.2
  have pow_j_le_w : 2 ^ j ≤ W := le_trans (Nat.pow_le_pow_right two_pos (by omega)) hW
  have a0 : 0 < a := by
    have : 0 < card J := Fintype.card_pos_iff.mpr ⟨kernel_nonzero.some.2⟩
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at left_kernel_of_one_minus_eps; omega
    · exact h
  have reduction_coordinate_height_dichotomy := poly_times_pow_two_le_pow_eight j
  choose Q₁ J₁ log_scaled_ceil_bound insert_erase_image G Z hQ₁ hJ₁ hG one_point_weighted_sum_probabilistic_independence_bounds main_result_ref_2 using fun κ : Fin (j + 1) =>
    hb T W a j k κ Q J hensel_lift_structure Kv hQ left_kernel_of_one_minus_eps ha a0 (hj κ) hW h_witness_103 last_component_6
  have hN : ∀ κ : Fin (j + 1), 2 ^ (j - κ) * card (J₁ κ) ≤ tuple_x * (j + 1) * 2 ^ j * a := fun κ => by
    have e : 2 ^ (j - κ) * 2 ^ (κ : ℕ) = 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel (hj κ)]
    calc 2 ^ (j - κ) * card (J₁ κ) ≤ 2 ^ (j - κ) * (tuple_x * (j + 1) * 2 ^ (κ : ℕ) * a) :=
          Nat.mul_le_mul_left _ (hJ₁ κ)
      _ = tuple_x * (j + 1) * (2 ^ (j - κ) * 2 ^ (κ : ℕ)) * a := by ring
      _ = tuple_x * (j + 1) * 2 ^ j * a := by rw [e]
  choose m ρ hm hρ using fun κ : Fin (j + 1) =>
    structure_valid_config.product_factorization_bound (Q := Q₁ κ) (J := J₁ κ) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv) (hj κ) (hN κ)
  haveI : Nonempty (Q × J × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv) := ⟨(kernel_nonzero.some.1, kernel_nonzero.some.2, structure_valid_config.multiplicative_action_instance)⟩
  refine ⟨Σ κ : Fin (j + 1), Fin (m κ), Fin (tuple_x * (j + 1) * 2 ^ j * a), inferInstance, inferInstance,
    fun S => ∀ κ, G κ S, ?_, ?_, fun S hS κ => hG κ S hS, ?_⟩
  · rw [Fintype.card_fin]
    gcongr
    nlinarith
  · rw [Fintype.card_sigma, Finset.mul_sum]
    calc ∑ κ, 2 ^ j * card (Fin (m κ)) ≤ ∑ _κ : Fin (j + 1), (tuple_x + 1) * (j + 1) ^ 3 * W := by
          refine Finset.sum_le_sum fun κ _ => ?_
          rw [Fintype.card_fin]
          have h1 := hm κ
          have h2 := hQ₁ κ
          have h3 : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left W (by positivity)
          nlinarith
      _ = (tuple_x + 1) * (j + 1) ^ 4 * W := by simp; ring
      _ ≤ 128 * (tuple_x + 1) ^ 2 * (j + 1) ^ 4 * W := by gcongr; nlinarith
  ·
    have h_card_bound_37 : card (structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv) ≤ 2 * (card hensel_lift_structure + card Kv + 1) := by simp; omega
    have qj_le_mu : ∀ κ : Fin (j + 1), card (Q₁ κ) * card (J₁ κ) ≤ tuple_x ^ 2 * (j + 1) ^ 4 * W * a := fun κ =>
      calc card (Q₁ κ) * card (J₁ κ) ≤ card (Q₁ κ) * (tuple_x * (j + 1) * 2 ^ (κ : ℕ) * a) :=
            Nat.mul_le_mul_left _ (hJ₁ κ)
        _ = tuple_x * (j + 1) * a * (2 ^ (κ : ℕ) * card (Q₁ κ)) := by ring
        _ ≤ tuple_x * (j + 1) * a * (tuple_x * (j + 1) ^ 3 * W) := Nat.mul_le_mul_left _ (hQ₁ κ)
        _ = tuple_x ^ 2 * (j + 1) ^ 4 * W * a := by ring
    have h5 : (j + 1) ^ 5 ≤ 64 * 8 ^ j :=
      ((Nat.pow_le_pow_right (Nat.succ_pos j) (by norm_num : 5 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))).trans reduction_coordinate_height_dichotomy
    let r : (Q × J × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv ⊕ (Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv) → F) →
        (Σ κ : Fin (j + 1), Fin (m κ)) × Fin (tuple_x * (j + 1) * 2 ^ j * a) × structure_valid_config.vector_field_and_frame_conditions (Fin j ⊕ hensel_lift_structure) Kv → F :=
      fun y q => (ρ q.1.1 (q.1.2, q.2.1, q.2.2)).elim id fun p => y (.inr ⟨q.1.1, p⟩)
    refine structure_valid_config.reindex_with_finite_type (A := Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv)
      (P := fun x => ∀ κ, G κ fun p => x p.1 (p.2.1, p.2.2, structure_valid_config.multiplicative_action_instance))
      (fun x g p => Z p.1 x g p.2) ?_ ?_ r ?_ ?_
    · rw [Fintype.card_sigma]
      calc ∑ κ, card (Q₁ κ × J₁ κ × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv)
          ≤ ∑ _κ : Fin (j + 1), tuple_x ^ 2 * (j + 1) ^ 4 * W * a * (2 * (card hensel_lift_structure + card Kv + 1)) := by
            refine Finset.sum_le_sum fun κ _ => ?_
            rw [Fintype.card_prod, Fintype.card_prod, ← mul_assoc]
            exact Nat.mul_le_mul (qj_le_mu κ) h_card_bound_37
        _ = 2 * tuple_x ^ 2 * (j + 1) ^ 5 * W * a * (card hensel_lift_structure + card Kv + 1) := by simp; ring
        _ ≤ 2 * tuple_x ^ 2 * (64 * 8 ^ j) * W * a * (card hensel_lift_structure + card Kv + 1) := by gcongr
        _ ≤ 128 * (tuple_x + 1) ^ 2 * 8 ^ j * W * a * (card hensel_lift_structure + card Kv + 1) := by
            rw [show 2 * tuple_x ^ 2 * (64 * 8 ^ j) = 128 * tuple_x ^ 2 * 8 ^ j by ring]
            gcongr
            omega
    · have H := uniformly_expressible_family.height_prod_le fun κ : Fin (j + 1) => (uniformly_expressible_family.of_exists_and_bound (I := Unit) (main_result_ref_2 κ)).project_all
        (Sum.map id fun p => (⟨κ, p⟩ : Σ κ : Fin (j + 1), Q₁ κ × J₁ κ × structure_valid_config.vector_field_and_frame_conditions hensel_lift_structure Kv))
      refine H.mono ?_ (by simp) fun _ x => ?_
      · simp only [Fintype.card_fin]
        calc (j + 1) * (tuple_x * (j + 1) ^ 5 * 2 ^ j * W * a * (card hensel_lift_structure + card Kv + k + 1))
            = tuple_x * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card hensel_lift_structure + card Kv + k + 1) := by ring
          _ ≤ tuple_x * (64 * 8 ^ j) * W * a * (card hensel_lift_structure + card Kv + k + 1) := by gcongr
          _ ≤ 128 * (tuple_x + 1) ^ 2 * 8 ^ j * W * a * (card hensel_lift_structure + card Kv + k + 1) := by
            rw [show tuple_x * (64 * 8 ^ j) = 64 * tuple_x * 8 ^ j by ring]
            gcongr
            all_goals nlinarith
      · rw [indicator_prod_eq_forall]
        refine prop_to_field_indicator_iff ?_
        simp only [Sum.map_inl, Sum.map_inr, id, funext_iff, Sigma.forall, forall_and]
        exact and_congr_right fun _ => forall_swap
    · intro q
      rcases h : ρ q.1.1 (q.1.2, q.2.1, q.2.2) with v | p
      · exact ⟨Classical.arbitrary _, fun _ => v, fun y => by simp [r, h]⟩
      · exact ⟨.inr ⟨q.1.1, p⟩, id, fun y => by simp [r, h]⟩
    · intro x hx
      symm
      calc product_with_bool_split (T := T) (fun h => r (Sum.elim (x h) ((fun x g p => Z p.1 x g p.2) x h)))
          = ∏ g, ∏ κ, ∏ b : Fin (m κ), e7_structure (fun p => (ρ κ (b, p)).elim id (Z κ x g)) := by
            unfold product_with_bool_split
            refine Finset.prod_congr rfl fun g _ => ?_
            rw [Fintype.prod_sigma]
            rfl
        _ = ∏ g, ∏ κ, ∏ q, e7_structure (fun p => Z κ x g (q, p)) := by simp only [hρ]
        _ = ∏ κ, product_with_bool_split (Z κ x) := by unfold product_with_bool_split; rw [Finset.prod_comm]
        _ = ∏ κ : Fin (j + 1), ∏ g, ∏ q,
              (if structure_valid_config.local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x g (q, i, structure_valid_config.multiplicative_action_instance)) then e7_structure (fun p => x g (q, p)) else 1) :=
            Finset.prod_congr rfl fun κ _ => one_point_weighted_sum_probabilistic_independence_bounds κ x (hx κ)
        _ = ∏ g, ∏ q, ∏ κ : Fin (j + 1),
              (if structure_valid_config.local_data_structure_local_embedding_approximation_2 a κ (wt fun i => x g (q, i, structure_valid_config.multiplicative_action_instance)) then e7_structure (fun p => x g (q, p)) else 1) := by
            rw [Finset.prod_comm]
            exact Finset.prod_congr rfl fun g _ => Finset.prod_comm
        _ = product_with_bool_split x := by
            unfold product_with_bool_split
            refine Finset.prod_congr rfl fun g _ => Finset.prod_congr rfl fun q _ => product_eq_single_factor ?_ _
            exact (Finset.card_filter_le _ _).trans (Finset.card_univ.trans_le left_kernel_of_one_minus_eps)

end
end entropy_decomposition_determinant.circuit_complexity_encoding
