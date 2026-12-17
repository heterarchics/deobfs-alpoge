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
  {A : conditional_gate_encoding x w} (good_point_analytic_differentiability : dependent_function_type J coproduct_type T x w) (cylinder_indicator : coproduct_type ↪ T) (em : nested_sum_type_x x ↪ Fin w)
  (e : (Option (total_rank_sum x) ⊕ bool_prod_fin_succ2 x) ⊕ T ↪ T')

def exists_restriction_property : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ coproduct_type) → F), mf_truncation (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, good_point_analytic_differentiability κ (Sum.elim (Sum.elim c z) y) * well_typed_assignment y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def sum_elim_triple_construction (m : J → nested_sum_type_x x → F) (θ : J → total_rank_sum x × Fin w → F) (σ : J × approx_condition_A x w → F)
    (f : Bool × weight_support_and_adic_conditions J x → F) : tree_edge J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def sum_elim_pair_construction (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) (f : Bool × weight_support_and_adic_conditions J x → F) : differential_order J T x w → F :=
  Sum.elim (fun q => Y q.1 q.2) f

lemma sum_decomposition (G : (tree_edge J x w → F) → valuation_and_derivative_properties) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (sum_elim_triple_construction m θ σ f) := by
  exact (Fintype.sum_equiv ⟨fun p : (J → nested_sum_type_x x → F) × (J × approx_condition_A x w → F) × (J → total_rank_sum x × Fin w → F) ×
      (Bool × weight_support_and_adic_conditions J x → F) => sum_elim_triple_construction p.1 p.2.2.1 p.2.1 p.2.2.2,
      fun a => (fun j k => a (.inl (j, .inl (.inl k))), fun q => a (.inl (q.1, .inr q.2)),
        fun j k => a (.inl (j, .inl (.inr k))), fun q => a (.inr q)),
      fun _ => rfl, fun a => funext fun q => by rcases q with ⟨j, (k | k) | k⟩ | q <;> rfl⟩ _ G
      fun _ => rfl).symm.trans (by simp only [Fintype.sum_prod_type]; rfl)
lemma sum_decomposition_yf (G : (differential_order J T x w → F) → valuation_and_derivative_properties) : ∑ a, G a = ∑ Y, ∑ f, G (sum_elim_pair_construction Y f) :=
  (sum_sum_elim_split G).trans (sum_curry_pair_type fun Y => ∑ f, G (sum_elim_pair_construction Y f))

lemma nonvanishing_product_decomposition (h1 : nonzero_eval_subtype A) (z : three_way_index_sum_type J coproduct_type T x w → F) : full_commutation_relation_product A good_point_analytic_differentiability z * well_typed_assignment (eval_S cylinder_indicator em e z) =
    of_submodule ((fun q => z (.inr (.inr q))) = bool_pair_y_evaluation fun κ k => z (.inr (.inl (κ, k)))) *
    (commutation_relation_equality_condition (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (of_submodule (mf_truncation (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (swap_pair (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j,
          .inl k))))) *
      product_over_j A (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, application good_point_analytic_differentiability (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        well_typed_assignment fun k => z (.inr (.inl (κ, k))))) := by
  rw [full_commutation_relation_product, coproduct_map_decomposition_weighted_index_constructions, mul_assoc, mul_assoc, factorization_identity_with_extra_factor good_point_analytic_differentiability cylinder_indicator em h1]

structure structure_valid_config (c : J → Bool ⊕ coproduct_type → F) (m : J → nested_sum_type_x x → F) (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F)
    (f₁ f₂ : Bool × weight_support_and_adic_conditions J x → F) : Prop where
  prime_divisor_valuation_one : mf_truncation c
  ok : ∀ j, activation_weight_constraint (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (swap_pair c j)
  one : f₁ = bool_pair_coefficient_map c m
  two : f₂ = bool_pair_y_evaluation Y
  tr : ∃ σ, ∀ κ, application good_point_analytic_differentiability c m σ κ (Y κ) * well_typed_assignment (Y κ) ≠ 0

lemma nonvanishing_implies_valid_config (h1 : nonzero_eval_subtype A) {z : three_way_index_sum_type J coproduct_type T x w → F} (h : full_commutation_relation_product A good_point_analytic_differentiability z * well_typed_assignment (eval_S cylinder_indicator em e z) ≠ 0) :
    structure_valid_config good_point_analytic_differentiability (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
      (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q))))
      fun q => z (.inr (.inr q)) := by
  rw [nonvanishing_product_decomposition good_point_analytic_differentiability cylinder_indicator em e h1] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨h₂, h₁, ⟨boolean_component_weight, hΦ⟩, hP⟩ := h
  have boolean_component_weight := prop_to_field_indicator_nonzero_implies_true boolean_component_weight
  exact ⟨boolean_component_weight.1, fun j => (nonvanishing_implies_support_constraints h1 hΦ j).1, fun j => funext fun k => congrFun (boolean_component_weight.2 j) (.inl k),
    prop_to_field_indicator_nonzero_implies_true h₁,
    prop_to_field_indicator_nonzero_implies_true h₂, _, fun κ => prod_ne_zero_iff.1 hP κ (mem_univ _)⟩

lemma structure_valid_config.structure_field_f2_unique (h4 : exists_restriction_property good_point_analytic_differentiability) {c : J → Bool ⊕ coproduct_type → F} {m : J → nested_sum_type_x x → F}
    {Y Y' : bool_prod_fin_succ2 x → indexed_product_type J T x w → F} {f₁ f₂} (h : structure_valid_config good_point_analytic_differentiability c m Y f₁ f₂) {σ}
    (h' : ∀ κ, weighted_index_constructions.application good_point_analytic_differentiability c m σ κ (Y' κ) * well_typed_assignment (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = bool_pair_y_evaluation Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]; funext ⟨b, q⟩
  rcases q with j | ⟨κ, j, r⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (invariance_with_parameterized_family (L := Unit) (involution_from_condition c h.prime_divisor_valuation_one) h.ok h.eq κ).1
  show Y κ _ * Y κ _ = Y' κ _ * Y' κ _
  rw [a, hρ _ _ (h₀ κ) (j, r, b), hρ _ _ (h' κ) (j, r, b)]

lemma sum_reindex_core (h1 : nonzero_eval_subtype A) (h4 : exists_restriction_property good_point_analytic_differentiability) {z₀ : three_way_index_sum_type J coproduct_type T x w → F}
    (h : full_commutation_relation_product A good_point_analytic_differentiability z₀ * well_typed_assignment (eval_S cylinder_indicator em e z₀) ≠ 0)
    (z : core_index_type J coproduct_type x w → F) :
    ∑ a₁, ∑ a₂, of_submodule ((fun q => Sum.elim (Sum.elim z a₁) a₂ (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) *
      (full_commutation_relation_product A good_point_analytic_differentiability (Sum.elim (Sum.elim z a₁) a₂) * well_typed_assignment (eval_S cylinder_indicator em e (Sum.elim (Sum.elim z a₁) a₂))) =
    of_submodule ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A good_point_analytic_differentiability (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := nonvanishing_implies_valid_config good_point_analytic_differentiability cylinder_indicator em e h1 h
  have key : ∀ m θ σ f₁ (Y : bool_prod_fin_succ2 x → indexed_product_type J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (sum_elim_triple_construction m θ σ f₁)) (sum_elim_pair_construction Y f₂) (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) ↔
      f₂ = (fun q => z₀ (.inr (.inr q))) ∧
      f₁ = (fun q => z₀ (.inl (.inr (.inr q)))) ∧
      m = (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      (fun j k => z (.inl (j, .inl k))) = (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true)))) := by
    intros
    simp only [funext_iff, Sum.forall, Prod.forall, inject_uniform_coefficient_into_indexed_sum, sum_elim_triple_construction, sum_elim_pair_construction, Sum.elim_inl, Sum.elim_inr]
    tauto
  simp only [sum_decomposition, sum_decomposition_yf, key]
  simp only [nonvanishing_product_decomposition good_point_analytic_differentiability cylinder_indicator em e h1, Sum.elim_inl, Sum.elim_inr, sum_elim_triple_construction, sum_elim_pair_construction, commutation_relation_equality_condition]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  · simp only [hc, ← prop_to_field_indicator_mul, mul_assoc, ← mul_sum, indicator_delta_right, prop_to_field_indicator_true, one_mul, Core]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_prod_distrib_finite, sum_mul_sum]
    refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
    rw [prod_mul_distrib (f := fun _ => of_submodule _), indicator_prod_eq_forall, positive_eq_one L.one, positive_eq_one L.prime_divisor_valuation_one,
      prop_to_field_indicator_iff (forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j)))]
    by_cases a : ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true))))
    · rcases eq_or_ne (∏ κ, application good_point_analytic_differentiability c m (fun j k => σ (j, k)) κ (Y κ) * well_typed_assignment (Y κ)) 0 with n | n
      · simp only [n, mul_zero]
      rw [positive_eq_one (L.structure_field_f2_unique good_point_analytic_differentiability h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]; ring
    · simp only [negative_eq_zero a, zero_mul, mul_zero]
  · simp only [hc, false_and, and_false, prop_to_field_indicator_false, zero_mul, sum_const_zero]

lemma complexity_bound_sum_weighted_index_constructions (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : core_hypothesis A) (h3 : core_bound_hypothesis_weighted_index_constructions_3 good_point_analytic_differentiability γ) (h4 : exists_restriction_property good_point_analytic_differentiability)
    (ν : is_norm_on_R2 J coproduct_type x → F)
    (h : Bool) : main_sieve_estimate (Sum.elim (fun _ => false) fun q : Bool × J × index_pair_type_circuit_complexity_encoding x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ +
        ∑ κ, defect_term x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : core_index_type J coproduct_type x w → F => ∑ a₁, ∑ a₂,
        of_submodule ((fun q => Sum.elim (Sum.elim z a₁) a₂ (inject_uniform_coefficient_into_indexed_sum q)) = ν) *
        (full_commutation_relation_product A good_point_analytic_differentiability (Sum.elim (Sum.elim z a₁) a₂) *
          well_typed_assignment (eval_S cylinder_indicator em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases hν : ∃ z₀ : three_way_index_sum_type J coproduct_type T x w → F, (fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) = ν ∧
    full_commutation_relation_product A good_point_analytic_differentiability z₀ * well_typed_assignment (eval_S cylinder_indicator em e z₀) ≠ 0
  · obtain ⟨z₀, rfl, hz⟩ := hν
    have L := nonvanishing_implies_valid_config good_point_analytic_differentiability cylinder_indicator em e h1 hz
    refine (((main_sieve_estimate.depends_on (T := fun z : core_index_type J coproduct_type x w → F => of_submodule ((fun j k => z (.inl (j, .inl k))) =
      fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))) false fun z z' H => ?_).mul
      (core_bound_with_cardinality h0 h2 h3 L.prime_divisor_valuation_one L.ok L.eq
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
      (zero_add _).le).congr fun z => sum_reindex_core good_point_analytic_differentiability cylinder_indicator em e h1 h4 hz z
    exact congrArg (fun c => of_submodule (c = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))))
      (funext₂ fun j k => H _ rfl)
  · refine main_sieve_estimate.zero_2.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => ?_
    by_contra H
    exact hν ⟨Sum.elim (Sum.elim z a₁) a₂, prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul H), right_ne_zero_of_mul H⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
