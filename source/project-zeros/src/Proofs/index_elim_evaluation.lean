module
public import Proofs.injective_circuit_encoding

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

def complex_structure_circuit_complexity_encoding.product_eval (𝓛 : complex_structure_circuit_complexity_encoding) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.rescale_modulus) → polynomial_function (𝓛.l + 1))
    (y : bool_vec 𝓛.T × Fin 𝓛.option_eval_logheight → polynomial_function (𝓛.l + 1)) (n : 𝓛.is_norm_on_R2) : polynomial_function (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : pairing_data_structure 𝓛) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.rescale_modulus) → polynomial_function (𝓛.l + 1))
  (y : bool_vec 𝓛.T × Fin 𝓛.option_eval_logheight → polynomial_function (𝓛.l + 1))

def eval_at_index_j (j : bool_vec (𝓛.l + 1)) : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) → F :=
  quotient_shifted_product (fun _ => 1) (𝓛.ψ p.def_reindex_slice) fun o => w (o.1, .inl o.2) j
def modify_omega (s : F) : 𝓛.type_e := fun g k => p.eval_at_index_j w (Fin.cons s k.2) (g, .inl k.1)
def eval_right_branch (g : bool_vec 𝓛.T) (k : 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.eval_at_index_j w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def shift_join (j : 𝓛.source_index_type) : 𝓛.index_type_third_coproduct → F := Sum.elim (p.val_le_sup j) fun s => (p.src j s.1).elim 0 (𝓛.product_eval w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.type_g}

lemma psi_index_shift_identity (hψ : p.valuation_data_entropy_decomposition_determinant_3) (j : bool_vec (𝓛.l + 1)) (o : bool_vec 𝓛.T × 𝓛.height_pi_product) :
    p.eval_at_index_j w j (𝓛.ψ p.def_reindex_slice o) = w (o.1, .inl o.2) j :=
  eval_at_index_of_support hψ.inj _ o

lemma lookup_evaluation_right_injection (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (sl : (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F) {g : bool_vec 𝓛.T} {i : 𝓛.pair_of_type} {n : 𝓛.is_norm_on_R2}
    (hi : p.encode_node c g i = some n) (li : ¬ i.isLeft) :
    𝓛.case_split_fn (p.color_branch_selection c (γ, (𝓛.succ_above_equiv c (p.modify_omega w 0)).1, (𝓛.succ_above_equiv c (p.modify_omega w 1)).1) g) sl i = 𝓛.product_eval w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (psi_lookup_inl_characterization hψ).1 hi
    funext j
    have e : ∀ s, p.eval_at_index_j w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, psi_index_shift_identity hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @binary_field_element_circuit_complexity_encoding_3 Val.sub_base_case (j 0) with h | h <;> simp [complex_structure_circuit_complexity_encoding.case_split_fn, pairing_data_structure.color_branch_selection, complex_structure_circuit_complexity_encoding.succ_above_equiv, modify_omega, complex_structure_circuit_complexity_encoding.product_eval, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (psi_lookup_inr_inl_characterization hψ).1 hi
    funext j
    simp [complex_structure_circuit_complexity_encoding.case_split_fn, pairing_data_structure.color_branch_selection, hγ, eval_right_branch, complex_structure_circuit_complexity_encoding.product_eval, ← ho, psi_index_shift_identity hψ]
  · obtain ⟨-, rfl⟩ := right_inr_inr_inr_lookup_characterization.1 hi
    funext j
    rcases u with u | a <;> simp [complex_structure_circuit_complexity_encoding.case_split_fn, pairing_data_structure.color_branch_selection, hγ, eval_right_branch, complex_structure_circuit_complexity_encoding.product_eval]

lemma case_split_function_extensionality (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F) {x : bool_vec 𝓛.T → 𝓛.type_c → F}
    (hx : x = p.color_branch_selection c (γ, (𝓛.succ_above_equiv c (p.modify_omega w 0)).1, (𝓛.succ_above_equiv c (p.modify_omega w 1)).1)) :
    product_no_Q_index (fun g (k : 𝓛.pair_of_type × ((Bool ⊕ 𝓛.coproduct_type) ⊕ bool_vec (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.case_split_fn (x g) (sl g) k.1)) =
    of_submodule (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.product_eval w y n) := by
  subst hx
  rw [product_no_Q_index, @prob_eq_filter_card_div_total Val.sub_base_case]
  apply prop_to_field_indicator_iff
  refine (bipartite_coloring_equivalence (fun i : bool_vec 𝓛.T × 𝓛.pair_of_type => p.encode_node c i.1 i.2) (fun i => i.2.isLeft) 𝓛.sign_to_pair
    𝓛.lattice_map_injective_circuit_complexity_encoding_3 (𝓛.product_eval w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.encode_node c i.1 i.2 = none <;> simp [pairing_data_structure.color_branch_selection, pairing_data_structure.color_weight_function, h]
  · intro i n hn; simp [pairing_data_structure.color_branch_selection, pairing_data_structure.color_weight_function, hn]
  · intro i n hn; funext k; simp [pairing_data_structure.color_branch_selection, pairing_data_structure.color_weight_function, hn]
  · exact fun i k n hi hk e => psi_lookup_uniqueness hp hψ i k hi hk e
  · exact fun i n hi => psi_lookup_complement_exists hp hψ i hi
  · exact fun i n hi li => lookup_evaluation_right_injection hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

lemma abstractor_evaluation_simplification (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.index_type_third_coproduct → F) → valuation_and_derivative_properties) :
    𝓛.div_nat_map Φ (p.color_branch_selection c (γ, (𝓛.succ_above_equiv c (p.modify_omega w 0)).1, (𝓛.succ_above_equiv c (p.modify_omega w 1)).1)) =
      Φ fun g k => p.shift_join w y (g, c, k.1) k.2 := by
  set eval_map_2 : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.product_eval w y) s.2 with h_product_eval
  unfold complex_structure_circuit_complexity_encoding.div_nat_map
  calc _ = ∑ sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F, of_submodule (sl = eval_map_2) *
        Φ (fun g q => q.2.elim (fun k => p.val_le_sup (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [case_split_function_extensionality hp hψ hγ sl rfl, ← mul_assoc, prop_to_field_indicator_mul]
        congr 1
        apply prop_to_field_indicator_iff
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [h_product_eval, hs] using h0 g s j (by simp [pairing_data_structure.color_branch_selection, pairing_data_structure.color_weight_function, left_case_lookup_equals_source, hs])
          | some n => simpa [h_product_eval, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [h_product_eval, hs]
            | some n => simp [pairing_data_structure.color_branch_selection, pairing_data_structure.color_weight_function, left_case_lookup_equals_source, hs] at h
          · funext j; simp [h_product_eval, hs]
    _ = _ := by rw [indicator_delta_right]; rfl
end pairing_data_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding
