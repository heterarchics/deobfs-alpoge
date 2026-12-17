module

public import Proofs.power_bound_arithmetic_lemmas

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valid_partition_condition_cone_pairing_decomposition
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
noncomputable section
attribute [local instance] Val.nil_list

variable {R X bounded_valuation_growth V : Type} [Fintype X] [Fintype bounded_valuation_growth] [Fintype V] {J γ : ℕ}

lemma enumeration_surjectivity {S : bounded_valuation_growth → Prop} {n : ℕ} (h : count_ones S ≤ n) (j : bounded_valuation_growth) : S j ↔ ∃ s : Fin n, iterate_unpair_fst S s = some j :=
  ⟨fun a => ⟨⟨_, (rank_lt_card a).trans_le h⟩, pred_index_eq_some_iff.2 ⟨a, rfl⟩⟩, fun ⟨_, a⟩ => (pred_index_eq_some_iff.1 a).1⟩

lemma enumeration_injectivity {S : bounded_valuation_growth → Prop} {i i' : ℕ} {j : bounded_valuation_growth} (h : iterate_unpair_fst S i = some j) (h' : iterate_unpair_fst S i' = some j) : i = i' :=
  (pred_index_eq_some_iff.1 h).2.symm.trans (pred_index_eq_some_iff.1 h').2

def parameter_size_constraints_complexity_degree_bounds (γ : ℕ) (ac : Bool → bounded_valuation_growth → Prop) (j : ℕ) : Prop := ∀ b, count_ones (ac b) ≤ 2 ^ j * cond b 1 γ
def local_data_structure_local_embedding_approximation_2 (γ : ℕ) (ac : X → Bool → bounded_valuation_growth → Prop) (j : ℕ) (v : X) : Prop :=
  parameter_size_constraints_complexity_degree_bounds γ (ac v) j ∧ (j = 0 ∨ ¬ parameter_size_constraints_complexity_degree_bounds γ (ac v) (j - 1))
def decode_dyadic_level (γ : ℕ) (ac : X → Bool → bounded_valuation_growth → Prop) (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (p : Σ j, Pl j) :
    Option X := iterate_unpair_fst (local_data_structure_local_embedding_approximation_2 γ ac p.1) (Fintype.equivFin _ p.2)

lemma parameter_size_constraints_complexity_degree_bounds.mono {ac : Bool → bounded_valuation_growth → Prop} {i j : ℕ} (H : parameter_size_constraints_complexity_degree_bounds γ ac i) (h : i ≤ j) : parameter_size_constraints_complexity_degree_bounds γ ac j := fun b =>
  (H b).trans (Nat.mul_le_mul_right _ (primrec2_double_plus_one h))

variable {ac : X → Bool → bounded_valuation_growth → Prop} {Pl : Fin (J + 1) → Type} [∀ j, Fintype (Pl j)]

lemma local_data_structure_local_embedding_approximation_2.unique_2 {i j : ℕ} {v : X} (hi : local_data_structure_local_embedding_approximation_2 γ ac i v) (hj : local_data_structure_local_embedding_approximation_2 γ ac j v) : i = j := by
  have k : ∀ i j, local_data_structure_local_embedding_approximation_2 γ ac i v → local_data_structure_local_embedding_approximation_2 γ ac j v → j ≤ i := fun i j a b => not_lt.1 fun l =>
    b.2.resolve_left (by omega) (a.1.mono (by omega))
  exact (k _ _ hj hi).antisymm (k _ _ hi hj)

lemma exact_dyadic_level_exists (hγ : 1 ≤ γ) (h1 : card bounded_valuation_growth ≤ 2 ^ J) (v : X) : ∃ j : Fin (J + 1), local_data_structure_local_embedding_approximation_2 γ ac j v := by
  have e : parameter_size_constraints_complexity_degree_bounds γ (ac v) J := fun b => ((card_le_univ _).trans h1).trans
    (Nat.le_mul_of_pos_right _ (by cases b <;> simp; omega))
  exact ⟨⟨Nat.find ⟨J, e⟩, Nat.lt_succ_of_le (Nat.find_min' _ e)⟩, Nat.find_spec ⟨J, e⟩,
    (Nat.eq_zero_or_pos _).imp id fun h => Nat.find_min ⟨J, e⟩ (Nat.sub_lt h one_pos)⟩

lemma local_data_structure_local_embedding_approximation_2.lemma_nat_inequality {j : ℕ} {v : X} (h : local_data_structure_local_embedding_approximation_2 γ ac j v) :
    2 ^ j * γ ≤ 2 * (γ * (1 + count_ones (ac v true)) + count_ones (ac v false)) := by
  rcases j with _ | j
  · rw [mul_add γ]; omega
  obtain ⟨b, hb⟩ := not_forall.1 (h.2.resolve_left (by omega))
  cases b <;> simp [pow_succ] at hb ⊢ <;> nlinarith [Nat.zero_le (γ * count_ones (ac v true))]

lemma dyadic_level_counting_inequality (j : ℕ) :
    count_ones (local_data_structure_local_embedding_approximation_2 γ ac j) * (2 ^ j * γ) ≤ 2 * ∑ v, (γ * (1 + count_ones (ac v true)) + count_ones (ac v false)) := by
  rw [count_ones, card_filter, sum_mul, mul_sum]
  refine sum_le_sum fun u _ => ?_
  split_ifs with hu
  · simpa using hu.lemma_nat_inequality
  · simp

lemma decoded_element_satisfies_bound {p : Σ j, Pl j} {v : X} (h : decode_dyadic_level γ ac Pl p = some v) (b : Bool) :
    count_ones (ac v b) ≤ 2 ^ p.1.1 * cond b 1 γ := (pred_index_eq_some_iff.1 h).1.1 b

lemma unique_decoding_existence (hγ : 1 ≤ γ) (h1 : card bounded_valuation_growth ≤ 2 ^ J)
    (h3 : ∀ j, 2 * ∑ v, (γ * (1 + count_ones (ac v true)) + count_ones (ac v false)) ≤ card (Pl j) * (2 ^ j.1 * γ)) (v : X) :
    ∃! p, decode_dyadic_level γ ac Pl p = some v := by
  obtain ⟨j, hj⟩ := exact_dyadic_level_exists (ac := ac) hγ h1 v
  have hcap : count_ones (local_data_structure_local_embedding_approximation_2 γ ac j) ≤ card (Pl j) :=
    Nat.le_of_mul_le_mul_right ((dyadic_level_counting_inequality j).trans (h3 j)) (by positivity)
  refine ⟨⟨j, (Fintype.equivFin _).symm ⟨_, (rank_lt_card hj).trans_le hcap⟩⟩, pred_index_eq_some_iff.2 ⟨hj, by simp⟩, ?_⟩
  rintro ⟨i, p⟩ h
  obtain ⟨hi, hp⟩ := pred_index_eq_some_iff.1 h
  obtain rfl : i = j := Fin.ext (hi.unique_2 hj)
  exact congrArg _ ((Equiv.eq_symm_apply _).2 (Fin.ext hp.symm))

lemma hash_family_separation_lemma {N q σ : ℕ} [Fact (2 ≤ q)] (ac : (R → F) → X → Bool → bounded_valuation_growth → Prop) (family_restrict_to_inl : (R → F) → X → bounded_valuation_growth → V → F)
    (ha : ∀ v b j, expressible_with_equality_constraint q fun κ (_ : Unit) => is_unit_of_is_unit_submodule (ac κ v b j)) (ratio_le_sum_cross : ∀ v j k, expressible_with_equality_constraint q fun κ (_ : Unit) => family_restrict_to_inl κ v j k)
    (Pl : Fin (J + 1) → Type) [∀ j, Fintype (Pl j)] (hγ : 1 ≤ γ) (h1 : card bounded_valuation_growth ≤ 2 ^ J) (h2 : ∀ j, card (Pl j) ≤ N)
    (h4 : card X ≤ N) (h5 : 2 ^ J * γ + 1 ≤ q) (reduction_coordinate_height_dichotomy : card V ≤ q) (h7 : σ ≤ q) (z_sub_x_ne_zero : 10 ^ 5 ≤ q)
    (h_sub_ne_zero : 2 * N ≤ 2 ^ σ) (eval_sum_result : 2 * (2 ^ J * γ + 1) ≤ 2 ^ σ) :
    expressible_with_equality_constraint (N * q ^ 100) fun κ (y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V) =>
      (decode_dyadic_level γ (ac κ) Pl y.1).elim 0 fun v => (iterate_unpair_fst (ac κ v y.2.1) y.2.2.1).elim 0 (family_restrict_to_inl κ v) y.2.2.2 := by
  have hc : ∀ j ≤ J, ∀ b, 2 ^ j * cond b 1 γ < 2 ^ J * γ + 1 := fun j hj b =>
    Nat.lt_succ_of_le (Nat.mul_le_mul (primrec2_double_plus_one hj) (by cases b <;> simp [hγ]))
  have left_kernel_of_one_minus_eps := Nat.le_mul_of_pos_right (2 ^ J) hγ
  have g1 := expressible_with_equality_constraint.function_from_p (s := q) (g := fun κ (y : X × bounded_valuation_growth × (Bool ⊕ Option V)) => y.2.2.elim
    (fun b => is_unit_of_is_unit_submodule (ac κ y.1 b y.2.1)) fun o => o.elim 1 (family_restrict_to_inl κ y.1 y.2.1)) (by
      rintro ⟨v, j, b | _ | k⟩
      exacts [ha .., (expressible_with_equality_constraint.bounded_select_finite Empty.elim fun _ => 1).le (by simp; omega) fun _ => rfl, ratio_le_sum_cross ..])
  have g2 := g1.comp (expressible_with_equality_constraint.Sub_prod fun y : X × Bool => expressible_with_equality_constraint.nth_element (σ := σ) (n := 2 ^ J * γ + 1) (by omega)
    (fun j => (y.1, j, .inl y.2)) fun j k => (y.1, j, .inr k))
  have eta2_over_eta3_cubed := g2.comp (expressible_with_equality_constraint.function_from_p (s := 256) (g := fun x (y : X × (Fin (J + 1) ⊕ Bool × Fin (2 ^ J * γ + 1) × V)) =>
    y.2.elim (fun j : Fin (J + 1) => is_unit_of_is_unit_submodule ((∀ b, x ((y.1, b), (Fin.mk _ (hc j (by omega) b)), none) = 0) ∧
      (j.1 = 0 ∨ ¬ ∀ b, x ((y.1, b), (Fin.mk _ (hc (j - 1) (by omega) b)), none) = 0)))
      fun z => x ((y.1, z.1), z.2.1, some z.2.2)) (by
    rintro ⟨v, j | z⟩
    · exact expressible_with_equality_constraint.bounded_select_finite (fun z : Bool × Bool => ((v, z.2), cond z.1 (Fin.mk _ (hc j (by omega) z.2))
        (Fin.mk _ (hc (j - 1) (by omega) z.2)), none)) fun x => is_unit_of_is_unit_submodule ((∀ b, x (true, b) = 0) ∧
        (j.1 = 0 ∨ ¬ ∀ b, x (false, b) = 0))
    · exact (expressible_with_equality_constraint.bounded_select_finite (fun _ : Unit => _) fun x => x ()).le (by simp) fun _ => rfl))
  have analytic_zeta_polynomial_dependence_result := eta2_over_eta3_cubed.comp (expressible_with_equality_constraint.Sub_prod fun j : Fin (J + 1) => expressible_with_equality_constraint.nth_element (σ := σ) (n := N) (by omega)
    (fun v => (v, .inl j)) fun v k => (v, .inr k))
  have integer_null_vector_existence_result := analytic_zeta_polynomial_dependence_result.comp (expressible_with_equality_constraint.function_from_p fun y : (Σ j, Pl j) × Bool × Fin (2 ^ J * γ + 1) × V => expressible_with_equality_constraint.bounded_select_finite
    (fun _ : Unit => (y.1.1, (Fintype.equivFin _ y.1.2).castLE (h2 _), y.2)) fun x => x ())
  refine integer_null_vector_existence_result.le ?_ fun κ => funext fun y => ?_
  · have a1 : J + 1 ≤ q := by have := Nat.lt_two_pow_self (n := J); omega
    have a2 : card (Σ j, Pl j) ≤ N * q ^ 1 := by
      rw [Fintype.card_sigma]
      exact (sum_le_card_nsmul _ _ _ fun j _ => h2 j).trans (by simp; rw [mul_comm]; gcongr)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_unit]
    have a3 : card bounded_valuation_growth ≤ q := by omega
    clear g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result
    generalize 2 ^ J * γ + 1 = K, card (Σ j, Pl j) = P at *
    nb
  have e : ∀ v b i, ((iterate_unpair_fst (ac κ v b) i).elim (0 : Option V → F) (fun j o => o.elim 1 (family_restrict_to_inl κ v j)) none = 0) =
      (count_ones (ac κ v b) ≤ i) := fun v b i => by rw [← pred_index_eq_none_iff]; cases iterate_unpair_fst (ac κ v b) i <;> simp
  simp only [constraint_eval_eq_find_first, Sum.elim_inl, Sum.elim_inr, ite_bool_eq_one_iff, e, Fin.val_castLE]
  change (iterate_unpair_fst (local_data_structure_local_embedding_approximation_2 γ (ac κ) _) _).elim _ _ = Option.elim (β := _ → F) (iterate_unpair_fst (local_data_structure_local_embedding_approximation_2 γ (ac κ) _) _) _ _ _
  cases iterate_unpair_fst (local_data_structure_local_embedding_approximation_2 γ (ac κ) _) _
  · rfl
  · simp only [Option.elim_some]; cases iterate_unpair_fst (ac κ _ _) _ <;> rfl

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.valid_partition_condition_cone_pairing_decomposition
