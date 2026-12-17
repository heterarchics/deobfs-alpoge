module

public import Proofs.witt_vector_index_eval
public import Proofs.piecewise_merge_path

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma sum_reindex_via_retraction {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → weight_data) :
    ∑ b, is_unit_of_is_unit_submodule (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [indicator_of_false fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, indicator_of_true rfl, one_mul]

namespace elimination_data_witt_vector_valuation_filtration_3
variable {𝓛 : complex_structure_circuit_complexity_encoding} {p : elimination_data_witt_vector_valuation_filtration_3 𝓛} {w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.hermitian_bilinear_form_pure) → galois_setting (𝓛.l + 1)}

lemma p_cons_eq_indicator (s : F) (γ : 𝓛.type_g) (sg : 𝓛.symmetric_positive_definite_imaginary) :
    p.consistency_condition_evaluation_encoding s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = is_unit_of_is_unit_submodule (sg = p.set_at_index w s) *
      is_unit_of_is_unit_submodule (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.eval_at_index_j w (Fin.cons s j) (g, .inr r)) := by
  rw [consistency_condition_evaluation_encoding, prop_to_field_indicator_mul]
  refine prop_to_field_indicator_iff ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : bool_vec 𝓛.T → 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F) (t : bool_vec 𝓛.T × Fin 𝓛.poly_roots_set) : galois_setting (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma represents_log_sum (κ : bool_vec 𝓛.T → Fin 𝓛.k₀ → F) (β : bool_vec 𝓛.T → 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F) :
    p.gamma_constraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (is_unit_of_is_unit_submodule (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.eval_at_index_j w (Fin.cons 0 j) (g, .inr r)) *
        is_unit_of_is_unit_submodule (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.eval_at_index_j w (Fin.cons 1 j) (g, .inr r))) =
    is_unit_of_is_unit_submodule (β = p.eval_right_branch w (tags β)) * is_unit_of_is_unit_submodule (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [gamma_constraint, prop_to_field_indicator_mul, prop_to_field_indicator_mul, prop_to_field_indicator_mul]
  refine prop_to_field_indicator_iff ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma product_rewrite_via_y (hp : p.density_condition_good_points_density) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (E : (𝓛.sequence_growth_condition → F) → weight_data) {y : bool_vec 𝓛.T × Fin 𝓛.poly_roots_set → galois_setting (𝓛.l + 1)}
    {γ : 𝓛.type_g} (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k) :
    ∏ c, 𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) (p.embed_real_vector c (γ, (𝓛.succ_above_equiv c (p.set_at_index w 0)).1, (𝓛.succ_above_equiv c (p.set_at_index w 1)).1)) =
      ∏ j, E (p.shift_join w y j) := by
  simp only [eval_fixed_point_under_phi hp hψ hγ, product_of_evaluations_circuit_complexity_encoding, Fintype.prod_prod_type]
  exact prod_comm

lemma sum_product_equals_val_evaluation_encoding_2 (hp : p.density_condition_good_points_density) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (E : (𝓛.sequence_growth_condition → F) → weight_data) (κ : bool_vec 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : bool_vec 𝓛.T → 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.symmetric_positive_definite_imaginary,
      p.gamma_constraint (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.consistency_condition_evaluation_encoding 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.consistency_condition_evaluation_encoding 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) (p.embed_real_vector c (fun g => Sum.elim (κ g) (β g),
            (𝓛.succ_above_equiv c (sg c.castSucc)).1, (𝓛.succ_above_equiv c (sg c.succ)).1)) *
          is_unit_of_is_unit_submodule ((𝓛.succ_above_equiv c (sg c.castSucc)).2 = (𝓛.succ_above_equiv c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_reindex_via_retraction (p.eval_right_branch w) tags (fun _ => rfl) fun y =>
    is_unit_of_is_unit_submodule (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.shift_join w y j))
  have has_deriv_at_smul_single := 𝓛.path_sum_collapse (p.set_at_index w 0) (p.set_at_index w 1) fun c a b =>
    𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) (p.embed_real_vector c (fun g => Sum.elim (κ g) (β g), a, b))
  have h_unit_submodule_prod : is_unit_of_is_unit_submodule (β = p.eval_right_branch w (tags β)) * ∏ j, E (p.shift_join w (tags β) j) = is_unit_of_is_unit_submodule (β = p.eval_right_branch w (tags β)) *
      ∏ c, 𝓛.stab_sup_pi (product_of_evaluations_circuit_complexity_encoding E) (p.embed_real_vector c (fun g => Sum.elim (κ g) (β g),
        (𝓛.succ_above_equiv c (p.set_at_index w 0)).1, (𝓛.succ_above_equiv c (p.set_at_index w 1)).1)) := by
    by_cases h : β = p.eval_right_branch w (tags β)
    · rw [product_rewrite_via_y hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [indicator_of_false h, zero_mul, zero_mul]
  rw [mul_left_comm, h_unit_submodule_prod, ← mul_assoc, mul_comm (is_unit_of_is_unit_submodule _) (is_unit_of_is_unit_submodule _), ← represents_log_sum κ β, ← has_deriv_at_smul_single, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [p_cons_eq_indicator, Sum.elim_inr]
  ring
end elimination_data_witt_vector_valuation_filtration_3

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
