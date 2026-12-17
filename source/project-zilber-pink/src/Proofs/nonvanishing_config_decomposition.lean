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

variable {x w : ℕ} {γ : ℝ} {J hensel_lift_structure T T' : Type} [Fintype J] [Fintype hensel_lift_structure] [Fintype T] [Fintype T']
  {A : conditional_gate_encoding x w} (good_point_structure_analytic_rigidity_jet_transfer : dependent_function_type J hensel_lift_structure T x w) (etale_and_subring : hensel_lift_structure ↪ T) (em : structure_special_element_closure_congruence x ↪ Fin w)
  (e : (Option (is_real_vector x) ⊕ decomposition_data_weight_decomposition_proximity x) ⊕ T ↪ T')

def exists_restriction_property : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ hensel_lift_structure) → F), mf_truncation (fun j k => c (j, k)) →
  ∃ ρ : J × Bool × Bool → F, ∀ z y, good_point_structure_analytic_rigidity_jet_transfer κ (Sum.elim (Sum.elim c z) y) * e7_structure y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r

def refl_conjugation_membership (m : J → structure_special_element_closure_congruence x → F) (θ : J → is_real_vector x × Fin w → F) (σ : J × approx_condition_A x w → F)
    (f : Bool × filtration_structure_filtration_weight_decomposition J x → F) : tree_edge J x w → F :=
  Sum.elim (fun q => Sum.elim (Sum.elim (m q.1) (θ q.1)) (fun k => σ (q.1, k)) q.2) f
def eval_bivariate_to_mv (Y : decomposition_data_weight_decomposition_proximity x → indexed_product_type J T x w → F) (f : Bool × filtration_structure_filtration_weight_decomposition J x → F) : differential_order J T x w → F :=
  Sum.elim (fun q => Y q.1 q.2) f

lemma sum_decomposition (G : (tree_edge J x w → F) → p_adic_condition) : ∑ a, G a = ∑ m, ∑ σ, ∑ θ, ∑ f, G (refl_conjugation_membership m θ σ f) := by
  exact (Fintype.sum_equiv ⟨fun p : (J → structure_special_element_closure_congruence x → F) × (J × approx_condition_A x w → F) × (J → is_real_vector x × Fin w → F) ×
      (Bool × filtration_structure_filtration_weight_decomposition J x → F) => refl_conjugation_membership p.1 p.2.2.1 p.2.1 p.2.2.2,
      fun a => (fun j k => a (.inl (j, .inl (.inl k))), fun q => a (.inl (q.1, .inr q.2)),
        fun j k => a (.inl (j, .inl (.inr k))), fun q => a (.inr q)),
      fun _ => rfl, fun a => funext fun q => by rcases q with ⟨j, (k | k) | k⟩ | q <;> rfl⟩ _ G
      fun _ => rfl).symm.trans (by simp only [Fintype.sum_prod_type]; rfl)
lemma sum_decomposition_yf (G : (differential_order J T x w → F) → p_adic_condition) : ∑ a, G a = ∑ Y, ∑ f, G (eval_bivariate_to_mv Y f) :=
  (sum_sum_elim_split G).trans (sum_curry_pair_type fun Y => ∑ f, G (eval_bivariate_to_mv Y f))

lemma symmetric_term_decomposition (h1 : nonzero_eval_subtype A) (z : three_way_index_sum_type J hensel_lift_structure T x w → F) : bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer z * e7_structure (threshold_count etale_and_subring em e z) =
    lift_equiv ((fun q => z (.inr (.inr q))) = bool_pair_y_evaluation fun κ k => z (.inr (.inl (κ, k)))) *
    (commutation_relation_equality_condition (fun k => z (.inl (.inl k))) (fun k => z (.inl (.inr k))) *
    (lift_equiv (mf_truncation (fun j k => z (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ j, (fun k => z (.inl (.inr (.inl (j, .inl k))))) =
        fun k => z (.inl (.inr (.inl (swap_pair (fun j k => z (.inl (.inl (.inl (j, .inl k))))) j,
          .inl k))))) *
      epsilon_lift A (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inl (.inl (j, .inr k)))))
        (fun j q => z (.inl (.inl (.inr (q.1, j, q.2)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) *
      ∏ κ, transpose_2 good_point_structure_analytic_rigidity_jet_transfer (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun j k => z (.inl (.inr (.inl (j, .inr k))))) κ (fun k => z (.inr (.inl (κ, k)))) *
        e7_structure fun k => z (.inr (.inl (κ, k))))) := by
  rw [bracket_scaled, coproduct_map_decomposition_weighted_index_constructions, mul_assoc, mul_assoc, factorization_identity_with_extra_factor good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em h1]

structure structure_valid_config (c : J → Bool ⊕ hensel_lift_structure → F) (m : J → structure_special_element_closure_congruence x → F) (Y : decomposition_data_weight_decomposition_proximity x → indexed_product_type J T x w → F)
    (f₁ f₂ : Bool × filtration_structure_filtration_weight_decomposition J x → F) : Prop where
  prime_divisor_valuation_one : mf_truncation c
  ok : ∀ j, activation_weight_constraint (c j (.inl true)) (m j)
  eq : ∀ j, m j = m (swap_pair c j)
  one : f₁ = compose_inl_eq_pi c m
  two : f₂ = bool_pair_y_evaluation Y
  tr : ∃ σ, ∀ κ, transpose_2 good_point_structure_analytic_rigidity_jet_transfer c m σ κ (Y κ) * e7_structure (Y κ) ≠ 0

lemma nonvanishing_implies_valid_config (h1 : nonzero_eval_subtype A) {z : three_way_index_sum_type J hensel_lift_structure T x w → F} (h : bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer z * e7_structure (threshold_count etale_and_subring em e z) ≠ 0) :
    structure_valid_config good_point_structure_analytic_rigidity_jet_transfer (fun j k => z (.inl (.inl (.inl (j, .inl k)))))
      (fun j k => z (.inl (.inr (.inl (j, .inl (.inl k))))))
      (fun κ k => z (.inr (.inl (κ, k)))) (fun q => z (.inl (.inr (.inr q))))
      fun q => z (.inr (.inr q)) := by
  rw [symmetric_term_decomposition good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em e h1] at h
  simp only [mul_ne_zero_iff] at h
  obtain ⟨h₂, h₁, ⟨boolean_component_weight, hΦ⟩, hP⟩ := h
  have boolean_component_weight := prop_to_field_indicator_nonzero_implies_true boolean_component_weight
  exact ⟨boolean_component_weight.1, fun j => (nonvanishing_implies_support_constraints h1 hΦ j).1, fun j => funext fun k => congrFun (boolean_component_weight.2 j) (.inl k),
    prop_to_field_indicator_nonzero_implies_true h₁,
    prop_to_field_indicator_nonzero_implies_true h₂, _, fun κ => prod_ne_zero_iff.1 hP κ (mem_univ _)⟩

lemma structure_valid_config.structure_field_f2_unique (h4 : exists_restriction_property good_point_structure_analytic_rigidity_jet_transfer) {c : J → Bool ⊕ hensel_lift_structure → F} {m : J → structure_special_element_closure_congruence x → F}
    {Y Y' : decomposition_data_weight_decomposition_proximity x → indexed_product_type J T x w → F} {f₁ f₂} (h : structure_valid_config good_point_structure_analytic_rigidity_jet_transfer c m Y f₁ f₂) {σ}
    (h' : ∀ κ, weighted_index_constructions.transpose_2 good_point_structure_analytic_rigidity_jet_transfer c m σ κ (Y' κ) * e7_structure (Y' κ) ≠ 0)
    (a : ∀ κ j, Y' κ (j, .inl (.inl true)) = Y κ (j, .inl (.inl true))) : f₂ = bool_pair_y_evaluation Y' := by
  obtain ⟨σ₀, h₀⟩ := h.tr
  rw [h.two]; funext ⟨b, q⟩
  rcases q with j | ⟨κ, j, r⟩
  · rfl
  obtain ⟨ρ, hρ⟩ := h4 κ.2 _ (invariance_with_parameterized_family (L := Unit) (involution_from_condition c h.prime_divisor_valuation_one) h.ok h.eq κ).1
  show Y κ _ * Y κ _ = Y' κ _ * Y' κ _
  rw [a, hρ _ _ (h₀ κ) (j, r, b), hρ _ _ (h' κ) (j, r, b)]

lemma sum_reindex_core (h1 : nonzero_eval_subtype A) (h4 : exists_restriction_property good_point_structure_analytic_rigidity_jet_transfer) {z₀ : three_way_index_sum_type J hensel_lift_structure T x w → F}
    (h : bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer z₀ * e7_structure (threshold_count etale_and_subring em e z₀) ≠ 0)
    (z : core_index_type J hensel_lift_structure x w → F) :
    ∑ a₁, ∑ a₂, lift_equiv ((fun q => Sum.elim (Sum.elim z a₁) a₂ (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) *
      (bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim z a₁) a₂) * e7_structure (threshold_count etale_and_subring em e (Sum.elim (Sum.elim z a₁) a₂))) =
    lift_equiv ((fun j k => z (.inl (j, .inl k))) = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) *
      Core A good_point_structure_analytic_rigidity_jet_transfer (fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))
        (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k))))))
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) z := by
  have L := nonvanishing_implies_valid_config good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em e h1 h
  have key : ∀ m θ σ f₁ (Y : decomposition_data_weight_decomposition_proximity x → indexed_product_type J T x w → F) f₂,
      ((fun q => Sum.elim (Sum.elim z (refl_conjugation_membership m θ σ f₁)) (eval_bivariate_to_mv Y f₂) (inject_uniform_coefficient_into_indexed_sum q)) = fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) ↔
      f₂ = (fun q => z₀ (.inr (.inr q))) ∧
      f₁ = (fun q => z₀ (.inl (.inr (.inr q)))) ∧
      m = (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) ∧
      (fun j k => z (.inl (j, .inl k))) = (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) ∧
      ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true)))) := by
    intros
    simp only [funext_iff, Sum.forall, Prod.forall, inject_uniform_coefficient_into_indexed_sum, refl_conjugation_membership, eval_bivariate_to_mv, Sum.elim_inl, Sum.elim_inr]
    tauto
  simp only [sum_decomposition, sum_decomposition_yf, key]
  simp only [symmetric_term_decomposition good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em e h1, Sum.elim_inl, Sum.elim_inr, refl_conjugation_membership, eval_bivariate_to_mv, commutation_relation_equality_condition]
  generalize (fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))) = c at L ⊢
  generalize (fun j k => z₀ (.inl (.inr (.inl (j, .inl (.inl k)))))) = m at L ⊢
  generalize (fun q => z₀ (.inl (.inr (.inr q)))) = f₁ at L ⊢
  generalize (fun q => z₀ (.inr (.inr q))) = f₂ at L ⊢
  by_cases hc : (fun j k => z (.inl (j, .inl k))) = c
  · simp only [hc, ← prop_to_field_indicator_mul, mul_assoc, ← mul_sum, indicator_delta_right, prop_to_field_indicator_true, one_mul, Core]
    refine sum_congr rfl fun σ _ => ?_
    rw [← sum_prod_distrib_finite, sum_mul_sum]
    refine sum_congr rfl fun θ _ => sum_congr rfl fun Y _ => ?_
    rw [prod_mul_distrib (f := fun _ => lift_equiv _), indicator_prod_eq_forall, positive_eq_one L.one, positive_eq_one L.prime_divisor_valuation_one,
      prop_to_field_indicator_iff (forall_congr' fun j => Sum.elim_eq_iff.trans (and_iff_right (L.eq j)))]
    by_cases a : ∀ κ p, Y κ (p, .inl (.inl true)) = z₀ (.inr (.inl (κ, p, .inl (.inl true))))
    · rcases eq_or_ne (∏ κ, transpose_2 good_point_structure_analytic_rigidity_jet_transfer c m (fun j k => σ (j, k)) κ (Y κ) * e7_structure (Y κ)) 0 with n | n
      · simp only [n, mul_zero]
      rw [positive_eq_one (L.structure_field_f2_unique good_point_structure_analytic_rigidity_jet_transfer h4 (fun κ => prod_ne_zero_iff.1 n κ (mem_univ _)) a)]; ring
    · simp only [negative_eq_zero a, zero_mul, mul_zero]
  · simp only [hc, false_and, and_false, prop_to_field_indicator_false, zero_mul, sum_const_zero]

lemma complexity_bound_sum_weighted_index_constructions (h0 : stable_under_renaming A) (h1 : nonzero_eval_subtype A) (h2 : core_hypothesis A) (h3 : core_bound_hypothesis_weighted_index_constructions_3 good_point_structure_analytic_rigidity_jet_transfer γ) (h4 : exists_restriction_property good_point_structure_analytic_rigidity_jet_transfer)
    (ν : seminorm_structure J hensel_lift_structure x → F)
    (h : Bool) : involutive_structure (Sum.elim (fun _ => false) fun q : Bool × J × structure_factorization_bound x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ +
        ∑ κ, power_param x w fun j => ν (.inr (.inl ((h, κ), j))))
      fun z : core_index_type J hensel_lift_structure x w → F => ∑ a₁, ∑ a₂,
        lift_equiv ((fun q => Sum.elim (Sum.elim z a₁) a₂ (inject_uniform_coefficient_into_indexed_sum q)) = ν) *
        (bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer (Sum.elim (Sum.elim z a₁) a₂) *
          e7_structure (threshold_count etale_and_subring em e (Sum.elim (Sum.elim z a₁) a₂))) := by
  by_cases hν : ∃ z₀ : three_way_index_sum_type J hensel_lift_structure T x w → F, (fun q => z₀ (inject_uniform_coefficient_into_indexed_sum q)) = ν ∧
    bracket_scaled A good_point_structure_analytic_rigidity_jet_transfer z₀ * e7_structure (threshold_count etale_and_subring em e z₀) ≠ 0
  · obtain ⟨z₀, rfl, hz⟩ := hν
    have L := nonvanishing_implies_valid_config good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em e h1 hz
    refine (((involutive_structure.unit_avoidance_subset (T := fun z : core_index_type J hensel_lift_structure x w → F => lift_equiv ((fun j k => z (.inl (j, .inl k))) =
      fun j k => z₀ (.inl (.inl (.inl (j, .inl k)))))) false fun z z' H => ?_).mul
      (core_bound_with_cardinality h0 h2 h3 L.prime_divisor_valuation_one L.ok L.eq
        (fun κ j => z₀ (.inr (.inl (κ, j, .inl (.inl true))))) h)).mono
      (zero_add _).le).congr fun z => sum_reindex_core good_point_structure_analytic_rigidity_jet_transfer etale_and_subring em e h1 h4 hz z
    exact congrArg (fun c => lift_equiv (c = fun j k => z₀ (.inl (.inl (.inl (j, .inl k))))))
      (funext₂ fun j k => H _ rfl)
  · refine involutive_structure.integrable_zero_2.congr fun z => sum_eq_zero fun a₁ _ => sum_eq_zero fun a₂ _ => ?_
    by_contra H
    exact hν ⟨Sum.elim (Sum.elim z a₁) a₂, prop_to_field_indicator_nonzero_implies_true (left_ne_zero_of_mul H), right_ne_zero_of_mul H⟩

end
end entropy_decomposition_determinant.circuit_complexity_encoding.weighted_index_constructions
