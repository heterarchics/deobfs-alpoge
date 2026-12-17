module

public import Proofs.ite_congr_tree_equiv

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable {P₀ J : Type} [Fintype J]

def project_from_sum (p₀ : P₀) (y : V → P₀ ⊕ J) (v : V) : P₀ := (y v).elim id fun _ => p₀

theorem project_from_sum_inl (p₀ : P₀) {y : V → P₀ ⊕ J} {v : V} {p : P₀} (h : y v = .inl p) : project_from_sum p₀ y v = p := by
  rw [project_from_sum, h]; rfl

open Classical in
theorem marginal_expansion_via_indicator_product (y : V → P₀ ⊕ J) (φ : J → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_sum_partial_trace y φ S = kernel_apply_x (fun x x' => (∏ v, if (y v).isLeft → x' v = x v then 1 else 0) * ∏ j, φ j x') S := by
  funext x
  refine sum_congr rfl fun x' _ => ?_
  simp only [prod_ite_zero, prod_const_one, mem_univ, forall_const, ite_mul, one_mul, zero_mul]

theorem loc_preservation_under_marginal (p₀ : P₀) {y : V → P₀ ⊕ J} {φ : J → (∀ v, X v) → ℚ} (hφ : weighted_sum_independence_2 y φ)
    (S : (∀ v, X v) → ℚ) :
    structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B (weighted_sum_partial_trace y φ S)) (Sum.inl ∘ project_from_sum p₀ y) (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B S) y := by
  classical
  rw [marginal_expansion_via_indicator_product]
  refine structure_dominance_transitive_closure.equivalence_partition_function (T := good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B S) (Loc.mul (Loc.finset_prod_x _ fun v _ => kernel_well_defined_on_fiber.implies_loc (p := y v) ?_)
    (Loc.finset_prod_x _ fun j _ => kernel_well_defined_on_fiber.implies_loc (p := .inr j) fun _ _ b b' _ hb => hφ j b b' hb))
  intro a a' b b' ha hb
  refine ite_congr_of_iff_setoid_quotient_action (imp_congr_right fun boolean_component_weight => ?_)
  obtain ⟨p, hp⟩ := Sum.isLeft_iff.1 boolean_component_weight
  rw [hb v rfl, ha v (by rw [Function.comp, project_from_sum_inl p₀ hp, hp])]

theorem factorization_of_loc_through_marginal (p₀ : P₀) {y' : V' → P₀} {y : V → P₀ ⊕ J} {K : (∀ v, X' v) → (∀ v, X v) → ℚ}
    (hK : Loc (Sum.inl ∘ y') y K) (a₀ : ∀ v, X' v) (x₀ : ∀ v, X v) :
    ∃ φ K', weighted_sum_independence_2 y φ ∧ Loc y' (project_from_sum p₀ y) K' ∧ ∀ S, kernel_apply_x K S = kernel_apply_x K' (weighted_sum_partial_trace y φ S) := by
  classical
  obtain ⟨s, k, hs, hk, hK⟩ := hK.loc_factorization_weight_system_pairing_2 (univ.image Sum.inr)
  have hr : s.toRight = univ := eq_univ_of_forall fun j => mem_toRight.2 (hs (mem_image_of_mem _ (mem_univ j)))
  refine ⟨fun j => k (.inr j) a₀, fun a b => (∏ p ∈ s.toLeft, k (.inl p) a b) *
    ∏ v, if ¬(y v).isLeft → b v = x₀ v then 1 else 0, fun j x x' h => hk _ _ _ _ _ (fun _ _ => rfl) h,
    Loc.mul (Loc.finset_prod_x _ fun p _ => kernel_well_defined_on_fiber.implies_loc (p := p) fun a a' b b' ha hb => ?_)
      (Loc.finset_prod_x _ fun v _ => kernel_well_defined_on_fiber.implies_loc (p := project_from_sum p₀ y v) fun _ _ b b' _ hb => by simp only [hb v rfl]),
    fun S => funext fun a => ?_⟩
  · exact hk _ _ _ _ _ (fun v boolean_component_weight => ha v (Sum.inl_injective boolean_component_weight)) fun v boolean_component_weight => hb v (project_from_sum_inl p₀ boolean_component_weight)
  simp only [kernel_apply_x, weighted_sum_partial_trace, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (fun v => if (y v).isLeft then x v else x₀ v) (fun b _ hb => ?_) (by simp)]
  · rw [ite_eq_left fun v boolean_component_weight => (ite_eq_left boolean_component_weight).symm, prod_eq_one (s := univ) fun v _ =>
      ite_eq_left fun boolean_component_weight => ite_eq_right boolean_component_weight, mul_one, hK s subset_rfl,
      prod_sum_eq_prod_toLeft_mul_prod_toRight, hr, mul_assoc]
    congr 1
    · exact prod_congr rfl fun p _ => hk _ _ _ _ _ (fun _ _ => rfl) fun v boolean_component_weight => by simp [boolean_component_weight]
    · congr 1
      exact prod_congr rfl fun j _ => hk _ _ _ _ _ (fun v boolean_component_weight => absurd boolean_component_weight Sum.inl_ne_inr) fun _ _ => rfl
  · obtain ⟨v, boolean_component_weight⟩ := Function.ne_iff.1 hb
    by_cases h : (y v).isLeft
    · rw [ite_eq_right fun H => boolean_component_weight (by rw [ite_eq_left h, H v h]), mul_zero]
    · rw [prod_eq_zero (mem_univ v) (ite_eq_right fun H => boolean_component_weight (by rw [ite_eq_right h, H h])), mul_zero, zero_mul]

theorem valuation_bound_under_marginal_decomposition (F : valuation_class_entropy_decomposition_determinant_2 P₀) (p₀ : P₀) {R : (∀ v, X' v) → ℚ} {y' : V' → P₀} {T : good_tuple_structure_truncated_gauge_approximation B Z W V X}
    {y : V → P₀ ⊕ J} (h : structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B R) (Sum.inl ∘ y') T y) (h0 : R ≠ 0) :
    ∃ u θ φ, weighted_sum_independence_2 y φ ∧ weighted_sum_partial_trace y φ (T.weighted_sum_eval_weighted_sum_operations u θ) ≠ 0 ∧
      F.val (mk_valuation_data_entropy_decomposition_determinant R y') ≤ F.val (mk_valuation_data_entropy_decomposition_determinant (weighted_sum_partial_trace y φ (T.weighted_sum_eval_weighted_sum_operations u θ)) (project_from_sum p₀ y)) := by
  obtain ⟨-, -, x₀, -⟩ := tensor_nonzero_iff_exists_nonzero.1 (h.ne_zero_of_equiv (tensor_map_nonzero_iff.2 h0))
  obtain ⟨a₀, -⟩ := Function.ne_iff.1 h0
  obtain ⟨f, κ, c, K, hK, h⟩ := h.resolve_left (tensor_map_nonzero_iff.2 h0)
  obtain ⟨φ, K', hφ, hK', H⟩ := factorization_of_loc_through_marginal p₀ hK a₀ x₀
  rw [tensor_reindex_unit] at h
  have hR : R = _ := (congrFun (congrFun h default) default).trans (H _)
  refine ⟨_, _, φ, hφ, fun hz => h0 ?_, (congrArg (fun R => F.val (mk_valuation_data_entropy_decomposition_determinant R y')) hR).trans_le (loc_val_bound F hK' _)⟩
  rw [hR]
  exact (congrArg (kernel_apply_x K') hz).trans (kernel_apply_zero _)

theorem marginal_commutes_with_product {unit_is_type_valued : V' → P₀} {y : V → P₀ ⊕ J} {φ : J → (∀ p, sum_type_family X' X p) → ℚ}
    (hφ : weighted_sum_independence_2 (Sum.elim (Sum.inl ∘ unit_is_type_valued) y) φ) (a₀ : ∀ v, X' v) (U : (∀ v, X' v) → ℚ) (S : (∀ v, X v) → ℚ) :
    weighted_sum_partial_trace (Sum.elim (Sum.inl ∘ unit_is_type_valued) y) φ (rel_prod_x U S) = rel_prod_x U (weighted_sum_partial_trace y (fun j x => φ j (piSum_of_families a₀ x)) S) := by
  classical
  funext x
  simp only [weighted_sum_partial_trace, rel_prod_x, sum_over_piSigma_decomposition, mul_sum]
  rw [sum_eq_single (fun v => x (.inl v)) (fun a _ ha => sum_eq_zero fun b _ => ?_) (by simp)]
  · refine sum_congr rfl fun b _ => ?_
    have e : ∀ j, φ j (piSum_of_families (fun v => x (.inl v)) b) = φ j (piSum_of_families a₀ b) := fun j => hφ j _ _ fun v boolean_component_weight => by
      rcases v with v | v
      exacts [absurd boolean_component_weight Sum.inl_ne_inr, rfl]
    simp only [e, inl_2, inr_2, Sum.forall, implies_true, true_and, Sum.elim_inr, mul_ite, mul_zero]
    rw [mul_left_comm]
  · exact ite_eq_right fun h => ha (funext fun v => h (.inl v) rfl)

theorem valuation_additive_on_product_weight_system_pairing_2 (F : valuation_class_entropy_decomposition_determinant_2 P) {S : (∀ v, X v) → ℚ} {T : (∀ v, X' v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) (y : V → P)
    (y' : V' → P) : F.val (mk_valuation_data_entropy_decomposition_determinant (rel_prod_x S T) (Sum.elim y y')) = F.val (mk_valuation_data_entropy_decomposition_determinant S y) + F.val (mk_valuation_data_entropy_decomposition_determinant T y') :=
  F.entropy_sum_type (W := sum_type_family X X') S T hS hT (fun _ => .refl _) (fun _ => .refl _) (Sum.elim y y')

theorem valuation_bound_nested_marginal (F : valuation_class_entropy_decomposition_determinant_2 P₀) (p₀ : P₀) {E : Type} {Y : E → Type} [Fintype E] [DecidableEq E]
    [∀ v, Fintype (Y v)] {R : (∀ v, Y v) → ℚ} {yR : E → P₀} {U : (∀ v, X' v) → ℚ} {unit_is_type_valued : V' → P₀}
    {T : good_tuple_structure_truncated_gauge_approximation B Z W V X} {y : V → P₀ ⊕ J}
    (h : structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B R) (Sum.inl ∘ yR) (wittPair_on_direct_sum (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B U) T) (Sum.elim (Sum.inl ∘ unit_is_type_valued) y)) (h0 : R ≠ 0) :
    ∃ R' : (∀ v, X v) → ℚ, R' ≠ 0 ∧ structure_dominance_transitive_closure (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B R') (Sum.inl ∘ project_from_sum p₀ y) T y ∧
      F.val (mk_valuation_data_entropy_decomposition_determinant R yR) ≤ F.val (mk_valuation_data_entropy_decomposition_determinant U unit_is_type_valued) + F.val (mk_valuation_data_entropy_decomposition_determinant R' (project_from_sum p₀ y)) := by
  have h' : structure_dominance_transitive_closure (wittPair_on_direct_sum (good_tuple_structure_truncated_gauge_approximation.weighted_sum_const B U) T) (Sum.elim (Sum.inl ∘ unit_is_type_valued) y)
      (fun z w => rel_prod_x U (T z w) : good_tuple_structure_truncated_gauge_approximation B Z W _ _) (Sum.elim (Sum.inl ∘ unit_is_type_valued) y) :=
    structure_dominance_transitive_closure.pullback_finite (Equiv.punitProd Z) Prod.snd (g := id) (fun v _ _ h => h v rfl) fun _ _ _ => rfl
  obtain ⟨u, θ, φ, hφ, kernel_nonzero, hle⟩ := valuation_bound_under_marginal_decomposition F p₀ (h.trans h') h0
  have hc : good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations (fun z w => rel_prod_x U (T z w) : good_tuple_structure_truncated_gauge_approximation B Z W _ _) u θ = rel_prod_x U (T.weighted_sum_eval_weighted_sum_operations u θ) := by
    funext x
    simp only [good_tuple_structure_truncated_gauge_approximation.weighted_sum_eval_weighted_sum_operations, rel_prod_x, mul_sum, mul_left_comm]
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 kernel_nonzero
  rw [hc, marginal_commutes_with_product hφ fun v => x₀ (.inl v)] at kernel_nonzero hle
  have hU : U ≠ 0 := fun hz => kernel_nonzero (by funext x; simp [rel_prod_x, hz])
  have hR' : weighted_sum_partial_trace y (fun j x => φ j (piSum_of_families (fun v => x₀ (.inl v)) x)) (T.weighted_sum_eval_weighted_sum_operations u θ) ≠ 0 :=
    fun hz => kernel_nonzero (by funext x; simp [rel_prod_x, hz])
  refine ⟨_, hR', (loc_preservation_under_marginal p₀ (fun j x x' H => hφ j _ _ fun v boolean_component_weight => ?_) _).trans (structure_dominance_transitive_closure.weighted_sum_eval_weighted_sum_operations u θ), ?_⟩
  · rcases v with v | v
    exacts [rfl, H v boolean_component_weight]
  · rw [← valuation_additive_on_product_weight_system_pairing_2 F hU hR']
    refine hle.trans_eq (congrArg (fun y => F.val (mk_valuation_data_entropy_decomposition_determinant _ y)) (funext fun v => ?_))
    rcases v with v | v <;> rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.weight_system_pairing
