module

public import Proofs.tree_index_constructions

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J coproduct_type T T' : Type} [Fintype J] [Fintype coproduct_type] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} (full_reduction_construction : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w) (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

def exists_restriction_property : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F), mf_truncation (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, full_reduction_construction κ (Sum.elim (Sum.elim c z) y) * valuation_adic_condition y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def combine_components_weighted_index_constructions_2 (m : J → nested_sum_type_x x → F) (θ : J → total_rank_sum x × Fin w → F) (σ : J × approx_condition_A x w → F) (f : Bool × bounded_height_hom_structure J x → F) : tree_edge J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def combine_components_weighted_index_constructions_3 (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) (f : Bool × bounded_height_hom_structure J x → F) : differential_order J T x w → F := Sum.elim (fun q => Y q.1 q.2) f

lemma sum_decompose_weighted_index_constructions_2 (G : (tree_edge J x w → F) → main_structure_valuation_derivation_bounds_2) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (combine_components_weighted_index_constructions_2 m θ σ f) := by
  rw [sum_decompose_sum_type_circuit_complexity_encoding_2]
  refine (sum_curry_pair_type fun v : J → lie_ideal_dimension_bounds x w ⊕ approx_condition_A x w → F => ∑ f, G (Sum.elim (fun q => v q.1 q.2) f)).trans ?_
  rw [sum_elim_decomposition_circuit_complexity_encoding, sum_elim_decomposition_circuit_complexity_encoding]
  refine sum_congr rfl fun m _ => sum_comm.trans ?_
  exact (sum_curry_pair_type fun σ : J → approx_condition_A x w → F => ∑ θ, ∑ f, G (combine_components_weighted_index_constructions_2 m θ (fun q => σ q.1 q.2) f)).symm
lemma sum_decompose_weighted_index_constructions_3 (G : (differential_order J T x w → F) → main_structure_valuation_derivation_bounds_2) : ∑ a, G a = ∑ Y, ∑ f, G (combine_components_weighted_index_constructions_3 Y f) := by
  rw [sum_decompose_sum_type_circuit_complexity_encoding_2]
  exact sum_curry_pair_type fun Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F => ∑ f, G (combine_components_weighted_index_constructions_3 Y f)

lemma algebraic_identity_powers (h1 : nonzero_eval_subtype A) (z : three_way_index_sum_type J coproduct_type T x w → F) : full_commutation_relation_product A full_reduction_construction z * valuation_adic_condition (threshold_count cylinder_indicator em e z) =
    ite_one_zero ((fun q => z (.inr (.inr q))) = bool_pair_y_evaluation fun κ k => z (.inr (.inl (κ, k)))) *
    (commutation_relation_equality_condition (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (ite_one_zero (mf_truncation (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧ ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (swap_pair (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j, .inl k))))) *
      product_over_j A (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2))))) (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, trace_and_rank_formula full_reduction_construction (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        valuation_adic_condition fun k => z (.inr (.inl (κ, k))))) := by
  rw [full_commutation_relation_product, weight_of_lifted_case_split_decomposes, mul_assoc, mul_assoc, factorization_of_product_weighted_index_constructions full_reduction_construction cylinder_indicator em h1]

structure consistency_structure (c : J → Bool ⊕ coproduct_type → F) (m : J → nested_sum_type_x x → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) (f₁ f₂ : Bool × bounded_height_hom_structure J x → F) :
    Prop where
  prime_divisor_valuation_one : mf_truncation c
  ok : ∀ j, m_weight_conditions (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (swap_pair c j)
  one : f₁ = bool_pair_coefficient_map c m
  two : f₂ = bool_pair_y_evaluation Y
  tr : ∃ σ, ∀ κ, trace_and_rank_formula full_reduction_construction c m σ κ (Y κ) * valuation_adic_condition (Y κ) ≠ 0

lemma nonvanishing_implies_consistency (h1 : nonzero_eval_subtype A) {z : three_way_index_sum_type J coproduct_type T x w → F} (h : full_commutation_relation_product A full_reduction_construction z * valuation_adic_condition (threshold_count cylinder_indicator em e z) ≠ 0) :
    consistency_structure full_reduction_construction (fun j k => z (.inl (.inl (.inl (j, .inl k))))) (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q)))) fun q => z (.inr (.inr q)) := by
  simp only [algebraic_identity_powers full_reduction_construction cylinder_indicator em e h1, mul_ne_zero_iff] at h
  obtain ⟨a, b, ⟨c, d⟩, f⟩ := h
  exact ⟨(prop_to_field_indicator_nonzero_implies_true c).1, fun j => (vanishing_conditions_from_nonzero h1 d j).1, fun j => funext fun k => congrFun ((prop_to_field_indicator_nonzero_implies_true c).2 j) (.inl k),
    prop_to_field_indicator_nonzero_implies_true b, prop_to_field_indicator_nonzero_implies_true a, _, fun κ => prod_ne_zero_iff.1 f κ (mem_univ _)⟩

lemma consistency_structure.f2_determined_by_Y (h4 : exists_restriction_property full_reduction_construction) {c : J → Bool ⊕ coproduct_type → F} {m : J → nested_sum_type_x x → F} {Y Y' : bool_prod_fin_succ2 x → indexed_product_type J T x w → F}
    {f₁ f₂} (h : consistency_structure full_reduction_construction c m Y f₁ f₂) {σ} (h' : ∀ κ, weighted_index_constructions.trace_and_rank_formula full_reduction_construction c m σ κ (Y' κ) * valuation_adic_condition (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = bool_pair_y_evaluation Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]
  ext ⟨b, j | ⟨κ, j, s⟩⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (equivalence_via_pi_map_for_m (L := Unit) (involution_exists c h.prime_divisor_valuation_one) h.ok h.eq κ).1
  exact congrArg₂ (· * ·) (a ..).symm ((hρ _ _ (h₀ κ) (j, s, b)).trans (hρ _ _ (h' κ) (j, s, b)).symm)

lemma sum_restriction_equals_core (h1 : nonzero_eval_subtype A) (h4 : exists_restriction_property full_reduction_construction) {z₀ : three_way_index_sum_type J coproduct_type T x w → F} (h : full_commutation_relation_product A full_reduction_construction z₀ * valuation_adic_condition (threshold_count cylinder_indicator em e z₀) ≠ 0)
    (z : core_index_type J coproduct_type x w → F) :
    ∑ a₁, ∑ a₂, ite_one_zero ((fun q => Sum.elim (Sum.elim z a₁) a₂ (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) *
      (full_commutation_relation_product A full_reduction_construction (Sum.elim (Sum.elim z a₁) a₂) * valuation_adic_condition (threshold_count cylinder_indicator em e (Sum.elim (Sum.elim z a₁) a₂))) =
    ite_one_zero ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A full_reduction_construction (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := nonvanishing_implies_consistency full_reduction_construction cylinder_indicator em e h1 h
  have nm : ∀ m θ σ f₁ (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (combine_components_weighted_index_constructions_2 m θ σ f₁)) (combine_components_weighted_index_constructions_3 Y f₂) (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) ↔
      (f₂ = fun q => z₀ (.inr (.inr q))) ∧ (f₁ = fun q => z₀ (.inl (.inr (.inr q)))) ∧
      (m = fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true)))) := fun m θ σ f₁ Y f₂ => by
    simp only [funext_iff, Sum.forall (α := _ ⊕ J × nested_sum_type_x x), Sum.forall (α := J × _), Sum.forall (α := bool_prod_fin_succ2 x × _),
      Sum.forall (α := Bool × bounded_height_hom_structure J x), Prod.forall (α := J), Prod.forall (α := bool_prod_fin_succ2 x), inject_uniform_coefficient_into_indexed_sum, combine_components_weighted_index_constructions_2, combine_components_weighted_index_constructions_3, Sum.elim_inl,
      Sum.elim_inr]
    tauto
  simp only [sum_decompose_weighted_index_constructions_2, sum_decompose_weighted_index_constructions_3, nm]
  simp only [algebraic_identity_powers full_reduction_construction cylinder_indicator em e h1, Sum.elim_inl, Sum.elim_inr, combine_components_weighted_index_constructions_2, combine_components_weighted_index_constructions_3, commutation_relation_equality_condition]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  swap
  · simp only [hc, false_and, and_false, prop_to_field_indicator_false, zero_mul, sum_const_zero]
  simp only [hc, ← prop_to_field_indicator_mul, mul_assoc, ← mul_sum, sum_ite_eq_right, prop_to_field_indicator_true, one_mul, Core]
  refine sum_congr rfl fun σ _ => ?_
  rw [← sum_prod_distrib_finite, sum_mul_sum]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
  have e1 : (∀ j, Sum.elim (m j) (θ j) = Sum.elim (m (swap_pair c j)) (θ (swap_pair c j))) ↔ ∀ j, θ j = θ (swap_pair c j) :=
    forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j))
  rw [prod_mul_distrib (f := fun _ => ite_one_zero _), prod_ite_eq_ite_all, indicator_of_true L.one, indicator_of_true L.prime_divisor_valuation_one, prop_to_field_indicator_iff e1]
  by_cases a : ∀ κ j, Y κ (j, .inl (.inl true)) = z₀ (.inr (.inl (κ, j, .inl (.inl true))))
  swap
  · simp only [indicator_of_false a, zero_mul, mul_zero]
  by_cases n : ∏ κ, trace_and_rank_formula full_reduction_construction c m (fun j k => σ (j, k)) κ (Y κ) * valuation_adic_condition (Y κ) = 0
  · simp only [n, mul_zero]
  rw [indicator_of_true (L.f2_determined_by_Y full_reduction_construction h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]
  ring

lemma bounded_count_of_extensions (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : core_hypothesis_statement A) (h3 : core_bound_hypothesis_weighted_index_constructions_2 full_reduction_construction γ) (h4 : exists_restriction_property full_reduction_construction) (ν : dimension_parameters J coproduct_type x → F)
    (h : Bool) : main_sieve_estimate (Sum.elim (fun _ => false) fun q : Bool × J × exists_witness_with_approximation x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, modified_energy_functional x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : core_index_type J coproduct_type x w → F => ∑ a₁, ∑ a₂, ite_one_zero ((fun q => Sum.elim (Sum.elim z a₁) a₂ (inject_uniform_coefficient_into_indexed_sum q)) = ν) *
        (full_commutation_relation_product A full_reduction_construction (Sum.elim (Sum.elim z a₁) a₂) * valuation_adic_condition (threshold_count cylinder_indicator em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases n : ∃ z₀ : three_way_index_sum_type J coproduct_type T x w → F, (fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) = ν ∧ full_commutation_relation_product A full_reduction_construction z₀ * valuation_adic_condition (threshold_count cylinder_indicator em e z₀) ≠ 0
  swap
  · refine main_sieve_estimate.zero_2.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => by_contra fun o => ?_
    exact n ⟨_, prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul o), right_ne_zero_of_mul o⟩
  obtain ⟨z₀, rfl, n⟩ := n
  have L := nonvanishing_implies_consistency full_reduction_construction cylinder_indicator em e h1 n
  have loc : main_sieve_estimate (Sum.elim (fun _ => false) fun q : Bool × J × exists_witness_with_approximation x w => q.1 == h) 0 fun z : core_index_type J coproduct_type x w → F =>
      ite_one_zero ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) :=
    main_sieve_estimate.implies_loc false fun y y' o => by simp only [fun i => o (.inl i) rfl]
  exact ((loc.mul (lower_bound_cardinality_inequality h0 h2 h3 L.prime_divisor_valuation_one L.ok L.eq (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
    (zero_add _).le).congr (sum_restriction_equals_core full_reduction_construction cylinder_indicator em e h1 h4 n)

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
