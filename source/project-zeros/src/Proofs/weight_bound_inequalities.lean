module

public import Proofs.nonvanishing_config_decomposition

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {J coproduct_type T T' : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} (good_point_analytic_differentiability : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w)
  (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

def weight_nonvanishing_condition_weighted_index_constructions : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F), mf_truncation (fun j k => c (j, k)) →
  ∀ z y, good_point_analytic_differentiability κ (Sum.elim (Sum.elim c z) y) * well_typed_assignment y ≠ 0 →
    ∀ b, wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * count_matching_bool_pairs y b

lemma weight_bound_via_false_branch {c : J → Bool ⊕ coproduct_type → F} {π : J → J} (h : bounded_error_existence c π) {b : J → F}
    (z : ∀ j, c j (.inl true) ≠ 1 → b j = 0) (e : ∀ j, b j = b (π j)) :
    wt b ≤ 2 * wt fun j => b j * c j (.inl false) := by
  have k : ∀ a a' : F, a ≠ 1 → a ≠ a' → a' = 1 := by decide
  have k' : ∀ a a' : F, a * a' = 1 ↔ a = 1 ∧ a' = 1 := by decide
  simp only [wt, k']
  rw [← card_filter_add_card_filter_not (fun j => c j (.inl false) = 1), filter_filter,
    filter_filter, two_mul, add_le_add_iff_left]
  refine card_le_card_of_injOn π (fun j hj => ?_) fun i _ j _ hij => by
    rw [← (h i).1, hij, (h j).1]
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hj ⊢
  have a : c j (.inl true) = 1 := not_not.1 fun n => absurd (hj.1.symm.trans (z j n)) (by decide)
  exact ⟨(e j) ▸ hj.1, k _ _ hj.2 ((h j).2.2 a).1⟩

variable {good_point_analytic_differentiability} {c : J → Bool ⊕ coproduct_type → F} {m : J → nested_sum_type_x x → F} {Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F}
  {f₁ f₂ : Bool × weight_support_and_adic_conditions J x → F}
lemma structure_valid_config.sum_weight_bound_m (h : structure_valid_config good_point_analytic_differentiability c m Y f₁ f₂) :
    ∑ r, wt (fun j => m j (.inl r)) ≤ card J + (x + 1) * (2 * ∑ b, wt fun j => f₁ (b, j)) := by
  rw [wt_sum_swap]
  refine (sum_le_sum fun j _ => (h.ok j).2.2.2).trans ?_
  simp only [sum_add_distrib, ← mul_sum, boolean_component_weight, wt_sum_swap (I := J), h.one, wt_split_bool_sum]
  gcongr
  · simp
  rw [mul_sum]
  exact sum_le_sum fun b _ => weight_bound_via_false_branch (involution_from_condition c h.prime_divisor_valuation_one) (fun j n => congrFun ((h.ok j).1 n) _)
    fun j => congrFun (h.eq j) _

lemma structure_valid_config.sum_weight_bound_Y (h5 : weight_nonvanishing_condition_weighted_index_constructions good_point_analytic_differentiability) (h : structure_valid_config good_point_analytic_differentiability c m Y f₁ f₂) :
    ∑ κ, wt (fun r : J × Bool × Bool => Y κ ((r.1, .inl r.2), .inl (.inl true))) ≤
      2 * ∑ b, wt fun j => f₂ (b, j) := by
  obtain ⟨σ, hσ⟩ := h.tr
  simp only [h.two, bool_weight_sum_decomposition]; rw [sum_comm, mul_sum]
  refine sum_le_sum fun κ _ => ?_
  have v := (invariant_family_equivalence (L := Unit) (involution_from_condition c h.prime_divisor_valuation_one) fun j =>
    ⟨fun n => congrFun ((h.ok j).1 n) (.inr κ), congrFun (h.eq j) (.inr κ)⟩).1
  rw [mul_sum]
  refine Eq.trans_le ?_ (sum_le_sum fun b _ => h5 κ.2 _ v _ _ (hσ κ) b)
  simp only [wt_prod_fubini]; exact (sum_congr rfl fun j _ => wt_sum_swap _).trans sum_comm

lemma weight_decomposition_z (z : three_way_index_sum_type J coproduct_type T x w → F) : wt (fun j => eval_S cylinder_indicator em e z (j, .inl (.inl true))) =
    wt (fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))) +
      ∑ r, wt (fun j => z (.inl (.inr (.inl (j, .inl (.inl (.inl r))))))) +
      ∑ κ, wt fun j => z (.inr (.inl (κ, j, .inl (.inl true)))) := by
  rw [wt_sum_additivity, wt_prod_fubini, wt_prod_fubini, Fintype.sum_option]; rfl

lemma main_weight_inequality_weighted_index_constructions_3 (h1 : nonzero_eval_subtype A) (h5 : weight_nonvanishing_condition_weighted_index_constructions good_point_analytic_differentiability) {N : ℕ} (hN : card J ≤ N) {z : three_way_index_sum_type J coproduct_type T x w → F}
    (h : full_commutation_relation_product A good_point_analytic_differentiability z * well_typed_assignment (eval_S cylinder_indicator em e z) ≠ 0) :
    ∑ h, (card J * (x * w) + 3 * card J * w + (x + 2) * (N * w / (2 * (x + 2))) +
      ∑ κ, defect_term x w fun j => z (.inr (.inl ((h, κ), j, .inl (.inl true))))) ≤
    2 * (card J * (x * w)) + 9 * N * w - wt (fun j => eval_S cylinder_indicator em e z (j, .inl (.inl true))) * w / 4 +
      2 * (x + 2) * w * ∑ c, (wt (fun j => z (.inl (.inr (.inr (c, j))))) +
        wt fun j => z (.inr (.inr (c, j))) : ℕ) := by
  have L := nonvanishing_implies_valid_config _ cylinder_indicator em e h1 h
  have aeval_ring_hom_transcendence_composite_result := L.sum_weight_bound_m
  have j_cusp_form_discriminant_decay := L.sum_weight_bound_Y h5
  have ha := wt_le_card_weight_encoding_bounds fun j => z (.inl (.inl (.inl (j, .inl (.inl true)))))
  have hq : ((x : ℝ) + 2) * (N * w / (2 * (x + 2))) = N * w / 2 := by field_simp
  have kronecker_delta_index : (0 : ℝ) ≤ w := by positivity
  have p : 0 ≤ ∑ b, (wt fun j => z (.inl (.inr (.inr (b, j)))) : ℝ) := by positivity
  rify at aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay ha hN
  rw [weight_decomposition_z]; push_cast
  simp only [defect_term, hq, Fintype.sum_prod_type, sum_sub_distrib, sum_add_distrib, ← mul_sum,
    ← sum_div, ← sum_mul, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay p ⊢
  nlinarith [mul_le_mul_of_nonneg_right aeval_ring_hom_transcendence_composite_result kronecker_delta_index,
    mul_le_mul_of_nonneg_right j_cusp_form_discriminant_decay (by positivity : (0 : ℝ) ≤ (x + 2) * w),
    mul_le_mul_of_nonneg_right ha kronecker_delta_index, mul_le_mul_of_nonneg_right hN kronecker_delta_index,
    mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) kronecker_delta_index,
    mul_nonneg kronecker_delta_index p, mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0 : ℝ) ≤ x) kronecker_delta_index) p]
end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
