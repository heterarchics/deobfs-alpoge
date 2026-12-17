module

public import Proofs.local_consistency_domain

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace extended_structure_prop_extended_scheme_height_properties
variable {D X Λ C option_bool_fin_pair_type W : Type} {z : ℕ} (π : D → Equiv.Perm X) (cl : D → Bool → Fin z → Λ) (m : D → X → ℕ)
  (st : X → Λ → Option (Option option_bool_fin_pair_type)) (op : X → C → (Λ → W) → nnreal_weighted_index)

def involution_perm (k : D) (b : Bool) : Equiv.Perm X := cond b (π k)⁻¹ 1
lemma involution_left_inverse (k : D) (b : Bool) (o : X) : involution_perm π k b (perm_cond_apply π k b o) = o := by cases b <;> simp [involution_perm, perm_cond_apply]
lemma involution_right_inverse (k : D) (b : Bool) (v : X) : perm_cond_apply π k b (involution_perm π k b v) = v := by cases b <;> simp [involution_perm, perm_cond_apply]

def bounded_step_output (option_bool_fin_pair_type : Type) (v : X) (i : D × Bool × Fin z) (t : ℕ) : Option (Option (option_bool_fin_pair_type ⊕ (D × X × Fin z) × Bool)) :=
  if i.2.2 < t then some (some (.inr ((i.1, involution_perm π i.1 i.2.1 v, i.2.2), i.2.1))) else none
def bounded_indicator_function (W : Type) (i : D × Bool × Fin z) (t : ℕ) : (Λ ⊕ D × Bool × Fin z → W) → nnreal_weighted_index :=
  if i.2.2 < t then fun w => is_unit_of_is_unit_submodule (w (.inl (cl i.1 i.2.1 i.2.2)) = w (.inr i)) else 1
def transition_step (v : X) : Λ ⊕ D × Bool × Fin z → Option (Option (option_bool_fin_pair_type ⊕ (D × X × Fin z) × Bool)) :=
  Sum.elim (fun i => (st v i).map (·.map .inl)) fun i => bounded_step_output π option_bool_fin_pair_type v i (m i.1 (involution_perm π i.1 i.2.1 v))
def commutation_relation_construction (v : X) : C ⊕ D × Bool × Fin z → (Λ ⊕ D × Bool × Fin z → W) → nnreal_weighted_index :=
  Sum.elim (fun j w => op v j fun i => w (.inl i)) fun i => bounded_indicator_function cl W i (m i.1 (involution_perm π i.1 i.2.1 v))

lemma transition_right_iff (v i) (t : D × X × Fin z) (b : Bool) : transition_step π m st v i = some (some (.inr (t, b))) ↔
    t.2.2 < m t.1 t.2.1 ∧ (v, i) = (perm_cond_apply π t.1 b t.2.1, .inr (t.1, b, t.2.2)) := by
  refine ⟨fun h => ?_, fun ⟨h, e⟩ => by cases e; simp [transition_step, bounded_step_output, involution_left_inverse, h]⟩
  rcases i with i | i
  · simp [transition_step] at h
  · simp only [transition_step, bounded_step_output, Sum.elim_inr] at h
    split_ifs at h with e
    cases h
    exact ⟨e, by simp [involution_right_inverse]⟩

lemma transition_right_never_iff (t : D × X × Fin z) :
    (∀ b v i, transition_step π m st v i ≠ some (some (.inr (t, b)))) ↔ ¬ t.2.2 < m t.1 t.2.1 :=
  ⟨fun h e => h false _ _ ((transition_right_iff ..).2 ⟨e, rfl⟩), fun h _ _ _ e => h ((transition_right_iff ..).1 e).1⟩

lemma transition_right_unique_or_empty (t : D × X × Fin z) :
    (∀ b, ∃! p : X × (Λ ⊕ D × Bool × Fin z), transition_step π m st p.1 p.2 = some (some (.inr (t, b)))) ∨
      ∀ b v i, transition_step π m st v i ≠ some (some (.inr (t, b))) := by
  rw [transition_right_never_iff]
  exact (Classical.em _).imp_left fun h b => ⟨(_, _), (transition_right_iff ..).2 ⟨h, rfl⟩, fun p hp => ((transition_right_iff ..).1 hp).2⟩

lemma transition_left_unique_lift {o : option_bool_fin_pair_type} (h : ∃! p : X × Λ, st p.1 p.2 = some (some o)) :
    ∃! p : X × (Λ ⊕ D × Bool × Fin z), transition_step π m st p.1 p.2 = some (some (.inl o)) := by
  obtain ⟨p, a, b⟩ := h
  refine ⟨(p.1, .inl p.2), by simpa [transition_step] using a, ?_⟩
  rintro ⟨v, i | i⟩ hq
  · cases b (v, i) (by simpa [transition_step] using hq)
    rfl
  · simp [transition_step, bounded_step_output] at hq

variable [Fintype D] [Fintype X] [Fintype Λ] [Fintype C]
lemma bound_count_of_valid_indices : ∑ v, count_in_set (fun i : D × Bool × Fin z => i.2.2 < m i.1 (involution_perm π i.1 i.2.1 v)) ≤ 2 * ∑ k, ∑ o, m k o := by
  simp only [prod_decompose]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun k _ => sum_comm.trans_le (sum_le_card_nsmul _ _ _ fun b _ => ?_)
  rw [← Equiv.sum_comp (involution_perm π k b) fun o => m k o]
  exact sum_le_sum fun v _ => by rw [eq_card, Fin.card_filter_val_lt]; exact min_le_right ..

lemma count_scaled : count_in_set (fun p : X × _ => transition_step (z := z) π m st p.1 p.2 ≠ none) +
    count_in_set (fun p : X × _ => commutation_relation_construction π cl m op p.1 p.2 ≠ 1) ≤
      ∑ v, (count_in_set (st v · ≠ none) + count_in_set (op v · ≠ 1)) + 4 * ∑ k, ∑ o, m k o := by
  have := bound_count_of_valid_indices (z := z) π m
  refine le_trans ?_ ((Nat.add_le_add_left (add_le_add this this)
    (∑ v, (count_in_set (st v · ≠ none) + count_in_set (op v · ≠ 1)))).trans (by omega))
  simp only [prod_decompose (α := X), sum_decompose, ← sum_add_distrib]
  refine sum_le_sum fun v _ => (add_add_add_comm ..).trans_le (add_le_add (add_le_add (mono_2 (by simp [transition_step]))
    (mono_2 fun j => mt fun e => ?_)) (add_le_add (mono_2 (by simp [transition_step, bounded_step_output])) (mono_2 fun i h =>
      by_contra fun e => h (ite_eq_right e))))
  simp only [commutation_relation_construction, Sum.elim_inl, e]
  rfl

lemma right_branch_count_bound : count_in_set (fun p : X × _ => ∃ t, transition_step (z := z) π m st p.1 p.2 = some (some (.inr t))) ≤
    2 * ∑ k, ∑ o, m k o := by
  refine le_trans ?_ (bound_count_of_valid_indices (z := z) π m)
  simp only [prod_decompose (α := X), sum_decompose]
  exact sum_le_sum fun v _ => (add_le_add ((mono_2 (by simp [transition_step])).trans_eq counting_of_false_eq_zero) le_rfl).trans
    ((zero_add _).trans_le (mono_2 (by simp +contextual [transition_step, bounded_step_output])))

variable [Fintype W] [Zero W]
lemma chart_scheme (x : option_bool_fin_pair_type → W) (y : D × X × Fin z → W) (v : X) :
    ∑ w, is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation (Sum.elim x fun t => y t.1) (transition_step π m st v i) (w i)) * ∏ c, commutation_relation_construction π cl m op v c w =
      ∑ w, is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation x (st v i) (w i)) * (∏ c, op v c w) *
        is_unit_of_is_unit_submodule (∀ k b (j : Fin z), j < m k (involution_perm π k b v) → w (cl k b j) = y (k, involution_perm π k b v, j)) := by
  have e1 : ∀ s w, truncation_cone_approximation (Sum.elim x fun t : _ × Bool => y t.1) (Option.map (·.map .inl) s) w ↔ truncation_cone_approximation x s w := by
    rintro (_ | _ | t) w <;> rfl
  have e2 : ∀ i t w, truncation_cone_approximation (Sum.elim x fun t : _ × Bool => y t.1) (bounded_step_output π option_bool_fin_pair_type v i t) w ↔
      w = if i.2.2 < t then y (i.1, involution_perm π i.1 i.2.1 v, i.2.2) else 0 := by
    intro i t w
    unfold bounded_step_output
    split_ifs <;> rfl
  rw [sum_split_sum_type_circuit_complexity_encoding_2]
  refine sum_congr rfl fun w _ => ?_
  have eval_one_neg_three_sum_twelve : ∀ (g : D × Bool × Fin z → W) (f : _ → nnreal_weighted_index), ∑ u : _ → W, is_unit_of_is_unit_submodule (∀ i, u i = g i) * f u = f g :=
    fun g f => by simp only [← funext_iff, sum_ite_eq_right]
  simp only [Sum.forall, transition_step, commutation_relation_construction, Sum.elim_inl, Sum.elim_inr, e1, e2, ← prop_to_field_indicator_mul, Fintype.prod_sum_type,
    mul_assoc, ← mul_sum, eval_one_neg_three_sum_twelve]
  refine congrArg _ (congrArg _ ?_)
  rw [prop_to_field_indicator_iff (q := ∀ i : D × Bool × Fin z, i.2.2 < m i.1 (involution_perm π i.1 i.2.1 v) →
    w (cl i.1 i.2.1 i.2.2) = y (i.1, involution_perm π i.1 i.2.1 v, i.2.2)) (by simp), ← prod_ite_eq_ite_all]
  refine prod_congr rfl fun i _ => ?_
  unfold bounded_indicator_function
  split_ifs with e <;> simp [e]

lemma consistency_sum_identity (a : X → Λ → W) :
    ∑ y : D × X × Fin z → W, (is_unit_of_is_unit_submodule ((∀ t : D × X × Fin z, ¬ t.2.2 < m t.1 t.2.1 → y t = 0) ∧
      ∀ v k b (j : Fin z), j < m k (involution_perm π k b v) → a v (cl k b j) = y (k, involution_perm π k b v, j)) : nnreal_weighted_index) =
      is_unit_of_is_unit_submodule (∀ k o (j : Fin z), j < m k o → a (perm_cond_apply π k false o) (cl k false j) = a (perm_cond_apply π k true o) (cl k true j)) := by
  refine sum_indicator_unique_exists (fun y h k o j hj => ?_) fun h =>
    ⟨fun t => if t.2.2 < m t.1 t.2.1 then a t.2.1 (cl t.1 false t.2.2) else 0, ⟨fun t ht => ite_eq_right ht, ?_⟩,
      fun y hy => funext fun t => ?_⟩
  · have k := fun b => h.2 (perm_cond_apply π k b o) k b j (by rwa [involution_left_inverse])
    rw [k, k, involution_left_inverse, involution_left_inverse]
  · rintro v k (_ | _) j hj
    · exact (ite_eq_left hj).symm
    · have := h k _ j hj
      rw [involution_right_inverse] at this
      exact ((ite_eq_left hj).trans this).symm
  · split_ifs with e
    exacts [(hy.2 t.2.1 t.1 false t.2.2 e).symm, hy.1 t e]

lemma gen_element_of_index_schanuel_main_existence (x : option_bool_fin_pair_type → W) :
    ∑ a : X → Λ → W, (∏ v, is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation x (st v i) (a v i)) * ∏ j, op v j (a v)) *
      is_unit_of_is_unit_submodule (∀ k o (j : Fin z), j < m k o → a (perm_cond_apply π k false o) (cl k false j) = a (perm_cond_apply π k true o) (cl k true j)) =
    ∑ y : D × X × Fin z → W, is_unit_of_is_unit_submodule (∀ t, (∀ b v i, transition_step π m st v i ≠ some (some (.inr (t, b)))) → y t = 0) *
      ∏ v, ∑ w, is_unit_of_is_unit_submodule (∀ i, truncation_cone_approximation (Sum.elim x fun t => y t.1) (transition_step π m st v i) (w i)) *
        ∏ c, commutation_relation_construction π cl m op v c w := by
  simp only [chart_scheme, transition_right_never_iff, ← sum_prod_distrib_finite, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← consistency_sum_identity, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [prod_mul_distrib (g := fun v => is_unit_of_is_unit_submodule _), prod_ite_eq_ite_all, mul_left_comm, prop_to_field_indicator_mul]

end extended_structure_prop_extended_scheme_height_properties

lemma cauchy_schwarz_bound_bounded_approximation_arrays {D X : Type} [Fintype D] [Fintype X] {m : D → X → ℕ} {Ψ : ℝ} {B I : ℕ}
    (h : ∑ k, ∑ o, (m k o : ℝ) ^ 2 ≤ Ψ) (h' : card X * card D * Ψ ≤ (B / 2 ^ I) ^ 2) :
    2 ^ I * ∑ k, ∑ o, m k o ≤ B := by
  have ceiling_quotient_formula : ((∑ p : D × X, m p.1 p.2 : ℕ) : ℝ) ≤ B / 2 ^ I := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Nat.cast_sum]
    refine sq_sum_le_card_mul_sum_sq.trans (le_trans ?_ h')
    rw [Fintype.sum_prod_type, card_univ, Fintype.card_prod, Nat.cast_mul, mul_comm (card D : ℝ)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  rw [le_div_iff₀' (by positivity), Fintype.sum_prod_type] at ceiling_quotient_formula
  exact_mod_cast ceiling_quotient_formula

lemma computable_with_exp_bound.witness_extension {R N : Type} {ν : (R → F) → N} {m S e : ℕ} (h : computable_with_exp_bound m S ν) (h1 : m ≤ 2 ^ e) (h2 : S ≤ 2 ^ e) :
    computable_with_card_bound e (2 ^ e) ν := by
  obtain ⟨I, _, μ, d, a, b, c⟩ := h
  exact ⟨I, _, μ, d, (Nat.pow_le_pow_iff_right one_lt_two).1 (a.trans h1), b, @degree_monotone_circuit_complexity_encoding Val.valuation_trivial _ _ _ _ c h2⟩

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.bounded_approximation_arrays
