module
public import Proofs.injective_circuit_encoding

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def complex_structure_circuit_complexity_encoding.product_eval (𝓛 : complex_structure_circuit_complexity_encoding) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) → boolean_formula (𝓛.l + 1))
    (y : bool_vec 𝓛.T × Fin 𝓛.triangular_group_structure → boolean_formula (𝓛.l + 1)) (n : 𝓛.seminorm_structure) : boolean_formula (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : pairing_data_structure 𝓛) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) → boolean_formula (𝓛.l + 1))
  (y : bool_vec 𝓛.T × Fin 𝓛.triangular_group_structure → boolean_formula (𝓛.l + 1))

def eval_at_index_j (j : bool_vec (𝓛.l + 1)) : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.cubic_rational_function_identity) → F :=
  exists_structure_with_range_property (fun _ => 1) (𝓛.ψ p.mem_open_map_mul) fun o => w (o.1, .inl o.2) j
def modify_omega (s : F) : 𝓛.pure_shimura_bounds_composite_structure := fun g k => p.eval_at_index_j w (Fin.cons s k.2) (g, .inl k.1)
def eval_right_branch (g : bool_vec 𝓛.T) (k : 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.eval_at_index_j w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def holds_for_small_eta (j : 𝓛.index_data_spec) : 𝓛.index_type_third_coproduct → F := Sum.elim (p.monomial_inverse_map j) fun s => (p.src j s.1).elim 0 (𝓛.product_eval w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.isomorphism_data_affine_map_intertwining}

lemma psi_index_shift_identity (hψ : p.valuation_data_entropy_decomposition_determinant_3) (j : bool_vec (𝓛.l + 1)) (o : bool_vec 𝓛.T × 𝓛.height_pi_product) :
    p.eval_at_index_j w j (𝓛.ψ p.mem_open_map_mul o) = w (o.1, .inl o.2) j :=
  eval_at_index_of_support hψ.inj _ o

lemma lookup_evaluation_right_injection (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (sl : (𝓛.W_x_T_l × 𝓛.bounded_by_s_class) × bool_vec (𝓛.l + 1) → F) {g : bool_vec 𝓛.T} {i : 𝓛.integral_matrix} {n : 𝓛.seminorm_structure}
    (hi : p.encode_node c g i = some n) (li : ¬ i.isLeft) :
    𝓛.case_split_fn (p.matrix_map_subtype c (γ, (𝓛.succ_above_equiv c (p.modify_omega w 0)).1, (𝓛.succ_above_equiv c (p.modify_omega w 1)).1) g) sl i = 𝓛.product_eval w y n := by
  rcases i with s | q | r | u
  · exact absurd rfl li
  · obtain ⟨o, ho, rfl⟩ := (psi_lookup_inl_characterization hψ).1 hi
    funext j
    have e : ∀ s, p.eval_at_index_j w (Fin.cons s (Fin.tail j)) (g, .inl (c, q)) =
        w (o.1, .inl o.2) (Fin.cons s (Fin.tail j)) := fun s => by rw [← ho, psi_index_shift_identity hψ]
    conv_rhs => rw [← Fin.cons_self_tail j]
    rcases @binary_field_element_circuit_complexity_encoding_3 Val.multiplicative_map_preserves_nilpotent (j 0) with h | h <;> simp [complex_structure_circuit_complexity_encoding.case_split_fn, pairing_data_structure.matrix_map_subtype, complex_structure_circuit_complexity_encoding.succ_above_equiv, modify_omega, complex_structure_circuit_complexity_encoding.product_eval, h, e]
  · obtain ⟨o, ho, -, rfl⟩ := (psi_lookup_inr_inl_characterization hψ).1 hi
    funext j
    simp [complex_structure_circuit_complexity_encoding.case_split_fn, pairing_data_structure.matrix_map_subtype, hγ, eval_right_branch, complex_structure_circuit_complexity_encoding.product_eval, ← ho, psi_index_shift_identity hψ]
  · obtain ⟨-, rfl⟩ := right_inr_inr_inr_lookup_characterization.1 hi
    funext j
    rcases u with u | a <;> simp [complex_structure_circuit_complexity_encoding.case_split_fn, pairing_data_structure.matrix_map_subtype, hγ, eval_right_branch, complex_structure_circuit_complexity_encoding.product_eval]

lemma case_split_function_extensionality (hp : p.base_change_data) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.bounded_by_s_class) × bool_vec (𝓛.l + 1) → F) {x : bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality → F}
    (hx : x = p.matrix_map_subtype c (γ, (𝓛.succ_above_equiv c (p.modify_omega w 0)).1, (𝓛.succ_above_equiv c (p.modify_omega w 1)).1)) :
    product_no_Q_index (fun g (k : 𝓛.integral_matrix × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ bool_vec (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.case_split_fn (x g) (sl g) k.1)) =
    lift_equiv (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.product_eval w y n) := by
  subst hx
  rw [product_no_Q_index, @indicator_eq_sum Val.multiplicative_map_preserves_nilpotent]
  apply prop_to_field_indicator_iff
  refine (bipartite_coloring_equivalence (fun i : bool_vec 𝓛.T × 𝓛.integral_matrix => p.encode_node c i.1 i.2) (fun i => i.2.isLeft) 𝓛.sign_to_pair
    𝓛.lattice_map_injective_circuit_complexity_encoding_3 (𝓛.product_eval w y) ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
  · intro i; by_cases h : p.encode_node c i.1 i.2 = none <;> simp [pairing_data_structure.matrix_map_subtype, pairing_data_structure.color_weight_function, h]
  · intro i n hn; simp [pairing_data_structure.matrix_map_subtype, pairing_data_structure.color_weight_function, hn]
  · intro i n hn; funext k; simp [pairing_data_structure.matrix_map_subtype, pairing_data_structure.color_weight_function, hn]
  · exact fun i k n hi hk e => psi_lookup_uniqueness hp hψ i k hi hk e
  · exact fun i n hi => psi_lookup_complement_exists hp hψ i hi
  · exact fun i n hi li => lookup_evaluation_right_injection hψ hγ (sl i.1) hi li
  · constructor
    · intro h g s n hs; exact h (g, .inl s) n hs rfl
    · rintro h ⟨g, s | s⟩ n hn hl
      · exact h g s n hn
      · simp at hl

lemma abstractor_evaluation_simplification (hp : p.base_change_data) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.index_type_third_coproduct → F) → p_adic_condition) :
    𝓛.div_nat_map Φ (p.matrix_map_subtype c (γ, (𝓛.succ_above_equiv c (p.modify_omega w 0)).1, (𝓛.succ_above_equiv c (p.modify_omega w 1)).1)) =
      Φ fun g k => p.holds_for_small_eta w y (g, c, k.1) k.2 := by
  set eval_map_3 : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.bounded_by_s_class) × bool_vec (𝓛.l + 1) → F :=
    fun g s => (p.src (g, c, s.1.1) s.1.2).elim 0 (𝓛.product_eval w y) s.2 with h_product_eval
  unfold complex_structure_circuit_complexity_encoding.div_nat_map
  calc _ = ∑ sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.bounded_by_s_class) × bool_vec (𝓛.l + 1) → F, lift_equiv (sl = eval_map_3) *
        Φ (fun g q => q.2.elim (fun k => p.monomial_inverse_map (g, c, q.1) k) fun s => sl g ((q.1, s.1), s.2)) := by
        refine Finset.sum_congr rfl fun sl _ => ?_
        rw [case_split_function_extensionality hp hψ hγ sl rfl, ← mul_assoc, prop_to_field_indicator_mul]
        congr 1
        apply prop_to_field_indicator_iff
        constructor
        · rintro ⟨h0, h1⟩
          funext g ⟨s, j⟩
          cases hs : p.src (g, c, s.1) s.2 with
          | none => simpa [h_product_eval, hs] using h0 g s j (by simp [pairing_data_structure.matrix_map_subtype, pairing_data_structure.color_weight_function, left_case_lookup_equals_source, hs])
          | some n => simpa [h_product_eval, hs] using congrFun (h1 g s n hs) j
        · rintro rfl
          refine ⟨fun g s j h => ?_, fun g s n hs => ?_⟩
          · cases hs : p.src (g, c, s.1) s.2 with
            | none => simp [h_product_eval, hs]
            | some n => simp [pairing_data_structure.matrix_map_subtype, pairing_data_structure.color_weight_function, left_case_lookup_equals_source, hs] at h
          · funext j; simp [h_product_eval, hs]
    _ = _ := by rw [indicator_delta_right]; rfl
end pairing_data_structure

end
end entropy_decomposition_determinant.circuit_complexity_encoding
