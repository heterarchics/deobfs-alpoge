module

public import Proofs.masking_complexity

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord normed_field_to_absolute_value_eq_norm inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J : Type} [Fintype J] {π : Equiv.Perm J} {R L : Type} [Fintype R] [Fintype L] {k τ w D i : ℕ} {p : parameter_tuple_circuit_complexity_encoding}
  {γ : ℝ} (e₁ : Bool × Fin k ↪ Fin τ) (e₂ : Fin 3 × Fin k ↪ Fin w) (e₃ : Bool ⊕ R ↪ Fin w)
  {A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → nnreal_weighted_index} {c : J → Option (Bool × Fin τ) → F}

def permutation_coding_structure.consistency_condition_masking_complexity_framework (C : permutation_coding_structure π) (α : J × subexponential_growth (Bool ⊕ R) → F) (r : J × Bool) (μ : indexed_product_type (Bool ⊕ R) w → F) : Prop :=
  ∀ o : Option (Bool ⊕ R), ite_one_zero (C.σ r.2 r.1 ≠ r.1) * o.elim 1 (fun j => μ (.inl j)) = α (r.1, .inr (r.2, o))
def permutation_coding_structure.local_transfer_weight_masking_complexity_framework (C : permutation_coding_structure π) (A : Bool → (indexed_product_type (Bool ⊕ R) w ⊕ Bool × L → F) → nnreal_weighted_index) (α : J × subexponential_growth (Bool ⊕ R) → F)
    (X : J × Bool → Bool × L → F) (r : J × Bool) : nnreal_weighted_index :=
  ∑ μ, (ite_one_zero (C.consistency_condition_masking_complexity_framework α r μ) * if C.swap_pair r = r then 1 else ite_one_zero (C.consistency_condition_masking_complexity_framework α (C.swap_pair r) μ)) * C.scaled_base_point A X r μ
def total_cost_group_permutation_cost_bounds (c : J → Option (Bool × Fin τ) → F) (l w : ℕ) (γ : ℝ) (α : J × subexponential_growth (Bool ⊕ R) → F) (r : J × Bool) : ℝ :=
  (if c r.1 none = 1 then 1 else 0 : ℝ) * (l + 5 / 2 * w) - wt (fun o => α (r.1, .inr (r.2, o))) * w / 2 +
    γ * wt fun b => α (r.1, .inr (r.2, some (.inl b)))

lemma sum_equals_product_transfer (hk : card J ≤ 2 ^ k) (h2 : support_condition_masking_complexity_framework A) (h : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π) (α : J × subexponential_growth (Bool ⊕ R) → F) (x) :
    ∑ y, ite_one_zero (∀ j, y (j, .inl (.inl true)) = α j) * (multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y) =
      ite_one_zero (∀ j b, c j none = α (j, .inl b)) * ∑ v, ∏ r : C.homogeneous_eval_membership_relation, C.local_transfer_weight_masking_complexity_framework A α (additivity_defect x v) r := by
  rw [weighted_sum_reindexing e₁ e₂ e₃ hk h2 h C, mul_sum]
  refine sum_congr rfl fun v _ => ?_
  simp only [permutation_coding_structure.local_transfer_weight_masking_complexity_framework, ← sum_prod_distrib_finite, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [prod_mul_distrib, ← mul_assoc]
  congr 1
  have split : (∀ j, C.lift_to_pair_construction e₁ e₂ e₃ c (fun p => μ (C.rep p)) (j, .inl (.inl true)) = α j) ↔
      (∀ j b, c j none = α (j, .inl b)) ∧ ∀ p, C.consistency_condition_masking_complexity_framework α p (μ (C.rep p)) := by
    simp only [Prod.forall, Sum.forall, forall_and, permutation_coding_structure.lift_to_pair_construction, eval_bool_inl_true_gives_c, eval_inl_true_case e₁ e₂ e₃ hk, permutation_coding_structure.consistency_condition_masking_complexity_framework]
  rw [prop_to_field_indicator_iff split, card_conj, ← prod_ite_eq_ite_all fun p => C.consistency_condition_masking_complexity_framework α p (μ (C.rep p)), prod_pair C.swap_properties]
  exact congrArg _ (prod_congr (by ext; simp) fun r _ => by rw [C.rep_swap_invariant, C.rep_section]; congr)

lemma nonfixed_point_indicator (h : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π) {r : J × Bool} (n : C.swap_pair r ≠ r) (b : Bool) :
    c (cond b (C.swap_pair r) r).1 none = 1 := by
  refine by_contra fun t => n ((C.swap_eq_iff_sigma_eq r).2 ?_)
  cases b
  exacts [C.fix _ _ (h.idle _ t), (C.fix r.2 _ (h.idle _ t)).symm.trans (C.inv ..)]

section
variable {Λ : Type} {sd : Λ → Bool} {vr : J × Bool → Bool × L → Λ} {α : J × subexponential_growth (Bool ⊕ R) → F} {r : J × Bool}

lemma uniform_sign_vanishing (C : permutation_coding_structure π) {t : Bool} (h0 : ∀ q, sd (vr r q) = t) (h1 : ∀ q, sd (vr (C.swap_pair r) q) = t) :
    main_sieve_estimate sd 0 fun z => C.local_transfer_weight_masking_complexity_framework A α (fun p q => z (vr p q)) r := by
  refine .implies_loc t fun z z' e => ?_
  have : ∀ b q, z (vr (cond b (C.swap_pair r) r) q) = z' (vr (cond b (C.swap_pair r) r) q) := by
    rintro (_ | _) q; exacts [e _ (h0 q), e _ (h1 q)]
  simp only [permutation_coding_structure.local_transfer_weight_masking_complexity_framework, permutation_coding_structure.scaled_base_point, this, fun q => e _ (h0 q)]

lemma fixed_point_energy_bound (h_gamma_nonneg : 0 ≤ γ) (C : permutation_coding_structure π) (n : C.swap_pair r = r)
    (h0 : ∀ q, sd (vr r q) = (decide (c r.1 none = 1) && q.1)) :
    main_sieve_estimate sd (total_cost_group_permutation_cost_bounds c (card L) w γ α r) fun z => C.local_transfer_weight_masking_complexity_framework A α (fun p q => z (vr p q)) r := by
  have n' := (C.swap_eq_iff_sigma_eq r).1 n
  by_cases t : ∀ o, 0 = α (r.1, .inr (r.2, o))
  swap
  · exact main_sieve_estimate.zero_2.congr fun z => by simp [permutation_coding_structure.local_transfer_weight_masking_complexity_framework, permutation_coding_structure.consistency_condition_masking_complexity_framework, n', t]
  refine ((main_sieve_estimate.finset_prod_x fun i => main_sieve_estimate.delta_object (vr r (false, i)) (vr r (true, i))).mono ?_).congr fun z => ?_
  · by_cases u : c r.1 none = 1 <;> simp [total_cost_group_permutation_cost_bounds, h0, ← t, wt, u]
  · simp [permutation_coding_structure.local_transfer_weight_masking_complexity_framework, permutation_coding_structure.consistency_condition_masking_complexity_framework, permutation_coding_structure.scaled_base_point, n, n', ← t, card_conj, prod_ite_eq_ite_all]

lemma nonfixed_point_energy_bound (h : masking_structure D i p γ A) (hc : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π) (n : C.swap_pair r ≠ r)
    (h0 : ∀ b q, sd (vr (cond b (C.swap_pair r) r) q) = q.1) :
    main_sieve_estimate sd (total_cost_group_permutation_cost_bounds c (card L) w γ α r + total_cost_group_permutation_cost_bounds c (card L) w γ α (C.swap_pair r))
      fun z => C.local_transfer_weight_masking_complexity_framework A α (fun p q => z (vr p q)) r := by
  have n0 : C.σ r.2 r.1 ≠ r.1 := mt (C.swap_eq_iff_sigma_eq r).2 n
  have n1 : C.σ (C.swap_pair r).2 (C.swap_pair r).1 ≠ (C.swap_pair r).1 := mt (C.swap_eq_iff_sigma_eq _).2 (by rw [C.swap_involutive_involution_swap_representatives]; exact n.symm)
  let a : Bool ⊕ R → F := fun j => α (r.1, .inr (r.2, some j))
  by_cases t : (∀ o : Option _, α (r.1, .inr (r.2, o)) = o.elim 1 a) ∧
    ∀ o : Option _, α ((C.swap_pair r).1, .inr ((C.swap_pair r).2, o)) = o.elim 1 a
  swap
  · refine main_sieve_estimate.zero_2.congr fun z => sum_eq_zero fun μ _ => mul_eq_zero_of_left (by_contra fun e => t ?_) _
    rw [if_neg n, prop_to_field_indicator_mul] at e
    obtain ⟨a0, a1⟩ := prop_to_field_indicator_nonzero_implies_true e
    simp only [permutation_coding_structure.consistency_condition_masking_complexity_framework, indicator_of_true n0, indicator_of_true n1, one_mul] at a0 a1
    simp only [a, ← a0, ← a1, Option.elim_some, implies_true, and_self]
  have am : ∀ μ : indexed_product_type (Bool ⊕ R) w → F, C.consistency_condition_masking_complexity_framework α r μ ∧ C.consistency_condition_masking_complexity_framework α (C.swap_pair r) μ ↔ (fun j => μ (.inl j)) = a := fun μ => by
    simp only [permutation_coding_structure.consistency_condition_masking_complexity_framework, indicator_of_true n0, indicator_of_true n1, one_mul, t.1, t.2, and_self, Option.forall, Option.elim, true_and,
      funext_iff]
  refine (((h.cut a).multi_poly_index_map (fun q => vr (cond q.1 (C.swap_pair r) r) q.2) fun q => h0 _ _).mono (le_of_eq ?_)).congr
    fun z => ?_
  · have u0 := nonfixed_point_indicator hc C n false
    have u1 := nonfixed_point_indicator hc C n true
    have wo : wt (fun o : Option _ => o.elim 1 a) = 1 + wt a := by
      rw [wt, wt, card_filter, card_filter, Fintype.sum_option]; rfl
    simp only [Bool.cond_true, Bool.cond_false] at u0 u1
    simp only [total_cost_group_permutation_cost_bounds, u0, u1, t.1, t.2, wo, ite_true, Option.elim_some, boolean_component_weight]
    push_cast; ring
  · simp only [permutation_coding_structure.local_transfer_weight_masking_complexity_framework, permutation_coding_structure.scaled_base_point, if_neg n, prop_to_field_indicator_mul, am, sum_split_sum_type_circuit_complexity_encoding_2 (U := Bool ⊕ R), Sum.elim_inl, ← mul_sum, sum_ite_eq_right]
end

lemma global_energy_bound (hk : card J ≤ 2 ^ k) (h_gamma_nonneg : 0 ≤ γ) (h : masking_structure D i p γ A) (hc : valid_encoding_structure_masking_complexity_framework c π) (C : permutation_coding_structure π)
    (α : J × subexponential_growth (Bool ⊕ R) → F) (s : Bool) :
    main_sieve_estimate (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1) (∑ j, total_cost_group_permutation_cost_bounds c (card L) w γ α (j, s))
      fun x => ∑ v, ∏ r : C.homogeneous_eval_membership_relation, C.local_transfer_weight_masking_complexity_framework A α (additivity_defect x v) r := by
  let sd := Sum.elim (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
    fun q : J × L => decide (c q.1 none = 1) && !s
  let vr := fun (p : J × Bool) (q : Bool × L) =>
    (if q.1 = p.2 then .inl (p.1, q) else .inr (p.1, q.2) : J × Bool × L ⊕ J × L)
  let cs := fun p : J × Bool => if p.2 = s then total_cost_group_permutation_cost_bounds c (card L) w γ α p else 0
  have side : ∀ p q, sd (vr p q) = (decide (c p.1 none = 1) && if p.2 = s then q.1 else p.2) := by
    rintro ⟨j, _ | _⟩ ⟨_ | _, i⟩ <;> cases s <;> simp [sd, vr]
  have reindex_valuation : ∀ r : C.homogeneous_eval_membership_relation, main_sieve_estimate sd (cs r + if C.swap_pair r = r then 0 else cs (C.swap_pair r))
      fun z => C.local_transfer_weight_masking_complexity_framework A α (fun p q => z (vr p q)) r := fun ⟨r, _⟩ => by
    have max_val_second_pair : (C.swap_pair r).2 = r.2 := rfl
    by_cases e : r.2 = s <;> by_cases n : C.swap_pair r = r <;> simp only [cs, max_val_second_pair, e, n, ite_true, ite_false, add_zero]
    · exact fixed_point_energy_bound h_gamma_nonneg C n fun q => by simp [side, e]
    · refine nonfixed_point_energy_bound h hc C n fun b q => ?_
      rw [side, nonfixed_point_indicator hc C n b]; cases b <;> simp [max_val_second_pair, e]
    · exact uniform_sign_vanishing C (t := decide (c r.1 none = 1) && r.2) (fun q => by simp [side, e]) fun q => by simp [side, e, n]
    · have u0 := nonfixed_point_indicator hc C n false
      have u1 := nonfixed_point_indicator hc C n true
      simp only [Bool.cond_true, Bool.cond_false] at u0 u1
      exact uniform_sign_vanishing C (t := r.2) (fun q => by simp [side, e, u0]) fun q => by simp [side, e, u1, max_val_second_pair]
  refine ((main_sieve_estimate.derivation_finite_sum_bound _ (main_sieve_estimate.finset_prod_x reindex_valuation)).mono (le_of_eq ?_)).congr fun x => ?_
  · have : ∑ p, cs p = ∑ j, total_cost_group_permutation_cost_bounds c (card L) w γ α (j, s) := by simp [cs, Fintype.sum_prod_type]
    rw [← this, sum_pair C.swap_properties cs]
    exact sum_congr (by ext; simp) fun _ _ => by congr
  · simp only [vr, apply_ite (Sum.elim x _), Sum.elim_inl, Sum.elim_inr]
    rfl

theorem main_representation_bound (hk : card J ≤ 2 ^ k) (h_gamma_nonneg : 0 ≤ γ) (h : masking_structure D i p γ A) (hc : valid_encoding_structure_masking_complexity_framework c π)
    (α : J × subexponential_growth (Bool ⊕ R) → F) :
    main_sieve_estimate (fun q : J × Bool × L => decide (c q.1 none = 1) && q.2.1)
      (wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))))
      fun x => ∑ y, ite_one_zero (∀ j, y (j, .inl (.inl true)) = α j) * (multivariate_eval e₁ e₂ e₃ A c x y * well_typed_assignment y) := by
  obtain ⟨C⟩ := nonempty_construction_exists π
  by_cases q : ∀ j b, c j none = α (j, .inl b)
  swap
  · exact main_sieve_estimate.zero_2.congr fun x => by rw [sum_equals_product_transfer e₁ e₂ e₃ hk h.mask hc C, indicator_of_false q, zero_mul]
  have total : ∑ j, total_cost_group_permutation_cost_bounds c (card L) w γ α (j, false) + ∑ j, total_cost_group_permutation_cost_bounds c (card L) w γ α (j, true) =
      2 * (wt (c · none) * (card L + 3 * w) - wt α * w / 4) +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    simp only [total_cost_group_permutation_cost_bounds, wt, card_filter, Fintype.sum_prod_type, Fintype.sum_sum_type, ← q, Nat.cast_sum,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Fintype.sum_bool, sum_add_distrib, sum_sub_distrib,
      ← sum_mul, ← mul_sum, ← sum_div]
    ring
  have pos : 0 ≤ γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, ∑ j, total_cost_group_permutation_cost_bounds c (card L) w γ α (j, s) ≤ wt (c · none) * (card L + 3 * w) - wt α * w / 4 +
      γ * wt fun r : J × Bool × Bool => α (r.1, .inr (r.2.1, some (.inl r.2.2))) := by
    by_contra! H
    linarith [H false, H true]
  exact ((global_energy_bound hk h_gamma_nonneg h hc C α s).mono hs).congr fun x => by
    rw [sum_equals_product_transfer e₁ e₂ e₃ hk h.mask hc C, indicator_of_true q, one_mul]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
