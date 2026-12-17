module
public import Proofs.index_elim_evaluation
public import Proofs.step_function_paths

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma retraction_sum_identity {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → valuation_and_derivative_properties) :
    ∑ b, of_submodule (b = s (r b)) * f (r b) = ∑ y, f y := by
  symm
  refine Fintype.sum_of_injective s (fun a b e => by simpa [h] using congrArg r e) _ _ (fun b hb => ?_) (fun y => ?_)
  · rw [negative_eq_zero (fun e => hb ⟨_, e.symm⟩), zero_mul]
  · rw [h, positive_eq_one rfl, one_mul]

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} {p : pairing_data_structure 𝓛} {w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.rescale_modulus) → polynomial_function (𝓛.l + 1)}

lemma local_factor_indicator_decomposition (s : F) (γ : 𝓛.type_g) (sg : 𝓛.type_e) :
    p.consistency_condition_evaluation_encoding s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = of_submodule (sg = p.modify_omega w s) *
      of_submodule (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.eval_at_index_j w (Fin.cons s j) (g, .inr r)) := by
  rw [prop_to_field_indicator_mul]; apply prop_to_field_indicator_iff
  simp only [funext_iff, modify_omega, eval_at_index_j, Prod.forall]
  exact ⟨fun h => ⟨fun g a b j => (h g j).1 a b, fun g j r => (h g j).2 r⟩,
    fun h g j => ⟨fun a b => h.1 g a b j, fun r => h.2 g j r⟩⟩

def tags (β : bool_vec 𝓛.T → 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F) (t : bool_vec 𝓛.T × Fin 𝓛.option_eval_logheight) : polynomial_function (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma beta_extension_indicator_identity (κ : bool_vec 𝓛.T → Fin 𝓛.k₀ → F) (β : bool_vec 𝓛.T → 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F) :
    p.gamma_constraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (of_submodule (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.eval_at_index_j w (Fin.cons 0 j) (g, .inr r)) *
        of_submodule (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.eval_at_index_j w (Fin.cons 1 j) (g, .inr r))) =
    of_submodule (β = p.eval_right_branch w (tags β)) * of_submodule (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  simp only [gamma_constraint, prop_to_field_indicator_mul]
  apply prop_to_field_indicator_iff
  constructor
  · rintro ⟨hb, h0, h1⟩
    refine ⟨funext fun g => funext fun ⟨k, j⟩ => ?_, fun t ht => funext fun j => (hb t.1 j).1 t.2 ht⟩
    rcases k with r | r | a
    · show β g (.inl r, j) = p.eval_at_index_j w j (g, .inr r)
      rw [← Fin.cons_self_tail j]
      rcases @binary_field_element_circuit_complexity_encoding_3 Val.sub_base_case (j 0) with h | h <;> rw [h]
      exacts [h0 _ _ _, h1 _ _ _]
    · rfl
    · exact (hb g j).2 a
  · rintro ⟨hβ, ht⟩
    refine ⟨fun g j => ⟨fun r hr => congrFun (ht (g, r) hr) j, fun a => ?_⟩, fun g j r => ?_, fun g j r => ?_⟩ <;>
      exact (congrFun (congrFun hβ g) _).trans rfl

lemma product_reindexing_via_section (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties) {y : bool_vec 𝓛.T × Fin 𝓛.option_eval_logheight → polynomial_function (𝓛.l + 1)}
    {γ : 𝓛.type_g} (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k) :
    ∏ c, 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) (p.color_branch_selection c (γ, (𝓛.succ_above_equiv c (p.modify_omega w 0)).1, (𝓛.succ_above_equiv c (p.modify_omega w 1)).1)) =
      ∏ j, E (p.shift_join w y j) := by
  simp only [abstractor_evaluation_simplification hp hψ hγ, product_of_evaluations_circuit_complexity_encoding]
  rw [Fintype.prod_prod_type]; simp only [Fintype.prod_prod_type]
  exact Finset.prod_comm

lemma sum_product_equals_val_evaluation_encoding_3 (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (E : (𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties) (κ : bool_vec 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : bool_vec 𝓛.T → 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.type_e,
      p.gamma_constraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.consistency_condition_evaluation_encoding 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.consistency_condition_evaluation_encoding 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) (p.color_branch_selection c (fun g => Sum.elim (κ g) (β g),
            (𝓛.succ_above_equiv c (sg c.castSucc)).1, (𝓛.succ_above_equiv c (sg c.succ)).1)) *
          of_submodule ((𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2) = p.val E w := by
  change _ = ∑ y, of_submodule (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.shift_join w y j)
  rw [← retraction_sum_identity (p.eval_right_branch w) tags (fun y => rfl)
    (fun y => of_submodule (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.shift_join w y j))]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [← mul_assoc, ← beta_extension_indicator_identity κ β]
  trans ∑ sg : Fin (𝓛.H + 2) → 𝓛.type_e, (p.gamma_constraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (of_submodule (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.eval_at_index_j w (Fin.cons 0 j) (g, .inr r)) *
        of_submodule (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.eval_at_index_j w (Fin.cons 1 j) (g, .inr r)))) *
      (of_submodule (sg 0 = p.modify_omega w 0) * of_submodule (sg (.last _) = p.modify_omega w 1) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) (p.color_branch_selection c (fun g => Sum.elim (κ g) (β g),
            (𝓛.succ_above_equiv c (sg c.castSucc)).1, (𝓛.succ_above_equiv c (sg c.succ)).1)) *
          of_submodule ((𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2))
  · refine Finset.sum_congr rfl fun sg _ => ?_
    rw [local_factor_indicator_decomposition, local_factor_indicator_decomposition]; simp only [Sum.elim_inr]; ring
  rw [← Finset.mul_sum, 𝓛.path_sum_product_factorization (p.modify_omega w 0) (p.modify_omega w 1)
    (fun c o o' => 𝓛.div_nat_map (product_of_evaluations_circuit_complexity_encoding E) (p.color_branch_selection c (fun g => Sum.elim (κ g) (β g), o, o'))), beta_extension_indicator_identity κ β]
  by_cases h : β = p.eval_right_branch w (tags β)
  · rw [product_reindexing_via_section hp hψ E (fun g k => congrFun (congrFun h g) k)]
  · rw [negative_eq_zero h]; ring
end pairing_data_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding
