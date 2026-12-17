module

public import Proofs.injective_cell_lookup

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def complex_structure_circuit_complexity_encoding.product_eval (𝓛 : complex_structure_circuit_complexity_encoding) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) → boolean_formula (𝓛.l + 1))
    (y : bool_vec 𝓛.T × Fin 𝓛.option_eval_logheight → boolean_formula (𝓛.l + 1)) (n : 𝓛.is_norm_on_R2) : boolean_formula (𝓛.l + 1) :=
  n.2.elim (fun q => w (n.1, .inl q)) (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))

lemma cond_decide_eq_one (s : F) {α : Type} (f : F → α) : cond (decide (s = 1)) (f 1) (f 0) = f s := by
  rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) s with rfl | rfl <;> simp

namespace elimination_data_witt_vector_valuation_filtration_3
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : elimination_data_witt_vector_valuation_filtration_3 𝓛) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) → boolean_formula (𝓛.l + 1))
  (y : bool_vec 𝓛.T × Fin 𝓛.option_eval_logheight → boolean_formula (𝓛.l + 1))

def eval_at_index_j (j : bool_vec (𝓛.l + 1)) : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) → F :=
  indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ p.def_reindex_slice) fun o => w (o.1, .inl o.2) j
def update_at_indices (s : F) : 𝓛.type_e := fun g k => p.eval_at_index_j w (Fin.cons s k.2) (g, .inl k.1)
def eval_right_branch (g : bool_vec 𝓛.T) (k : 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1)) : F :=
  k.1.elim (fun r => p.eval_at_index_j w k.2 (g, .inr r)) (Sum.elim (fun r => y (g, r) k.2) fun a => w (g, .inr a) k.2)
def shift_join (j : 𝓛.source_index_type) : 𝓛.index_type_third_coproduct → F := Sum.elim (p.val_le_sup j) fun s => (p.src j s.1).elim 0 (𝓛.product_eval w y) s.2

variable {p w y} {c : Fin (𝓛.H + 1)} {γ : 𝓛.type_g}

lemma eval_at_psi_o_eq_w (hψ : p.valuation_data_entropy_decomposition_determinant_3) (j : bool_vec (𝓛.l + 1)) (o : bool_vec 𝓛.T × 𝓛.height_pi_product) :
    p.eval_at_index_j w j (𝓛.ψ p.def_reindex_slice o) = w (o.1, .inl o.2) j := apply_at_support hψ.inj _ o

lemma right_branch_eval_eq_elim (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (sl : (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F) {g : bool_vec 𝓛.T} {i : 𝓛.pair_of_type} {n : 𝓛.is_norm_on_R2}
    (hi : p.encode_node c g i = some n) (li : ¬ i.isLeft) :
    𝓛.case_split_fn (p.color_branch_selection c (γ, (𝓛.succ_above_equiv c (p.update_at_indices w 0)).1, (𝓛.succ_above_equiv c (p.update_at_indices w 1)).1) g) sl i = 𝓛.product_eval w y n := by
  funext j
  obtain s | q | r | u := i
  · simp at li
  · obtain ⟨o, ho, rfl⟩ := (right_inl_lookup_characterization hψ).1 hi
    have h := cond_decide_eq_one (j 0) fun s => p.eval_at_index_j w (Fin.cons s (Fin.tail j)) (g, .inl (c, q))
    rw [Fin.cons_self_tail] at h
    refine Eq.trans ?_ (h.trans (ho ▸ eval_at_psi_o_eq_w hψ j o))
    simp only [complex_structure_circuit_complexity_encoding.case_split_fn, color_branch_selection, Sum.elim_inr, Sum.elim_inl]
    cases decide (j 0 = 1) <;> rfl
  · obtain ⟨o, ho, -, rfl⟩ := (right_inr_inl_lookup_characterization hψ).1 hi
    refine (hγ g (.inl r, j)).trans ?_
    simp only [eval_right_branch, Sum.elim_inl, ← ho]
    exact eval_at_psi_o_eq_w hψ j o
  · obtain ⟨-, rfl⟩ := right_inr_inr_inr_lookup_characterization.1 hi
    obtain r | a := u
    · exact hγ g (.inr (.inl r.1), j)
    · exact hγ g (.inr (.inr a), j)

lemma eval_equivalence_under_hypotheses (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F) {x : bool_vec 𝓛.T → 𝓛.type_c → F}
    (hx : x = p.color_branch_selection c (γ, (𝓛.succ_above_equiv c (p.update_at_indices w 0)).1, (𝓛.succ_above_equiv c (p.update_at_indices w 1)).1)) :
    product_no_Q_index (fun g (k : 𝓛.pair_of_type × ((Bool ⊕ 𝓛.coproduct_type) ⊕ bool_vec (𝓛.l + 1))) =>
      k.2.elim (fun t => x g (.inl (.inr (k.1, t)))) (𝓛.case_split_fn (x g) (sl g) k.1)) =
    ite_one_zero (∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.product_eval w y n) := by
  subst hx
  rw [product_no_Q_index, @indicator_eq_sum Val.valuation_trivial]
  refine prop_to_field_indicator_iff ((bipolar_value_characterization (fun i : bool_vec 𝓛.T × 𝓛.pair_of_type => p.encode_node c i.1 i.2) (fun i => i.2.isLeft) 𝓛.sign_to_pair
    𝓛.lattice_map_injective_circuit_complexity_encoding_2 (𝓛.product_eval w y) (fun i => ?_) (fun i n hi => ?_) (fun i n hi => ?_)
    (fun i k n => right_branch_lookup_uniqueness hp hψ i k) (fun i n => exists_complementary_side_lookup hp hψ i)
    fun i n hi li => right_branch_eval_eq_elim hψ hγ (sl i.1) hi li).trans ⟨fun h g s n hs => h (g, .inl s) n hs rfl, ?_⟩)
  · by_cases h : p.encode_node c i.1 i.2 = none <;> simp [color_branch_selection, color_weight_function, h]
  · simp [color_branch_selection, color_weight_function, hi]
  · funext k; simp [color_branch_selection, color_weight_function, hi]
  · rintro h ⟨g, s | u⟩ n hi li
    · exact h g s n hi
    · simp at li

lemma eval_fixed_point_under_phi (hp : p.valid_encoding_structure_conditional_midpoint_protocol) (hψ : p.valuation_data_entropy_decomposition_determinant_3) (hγ : ∀ g k, γ g (.inr k) = p.eval_right_branch w y g k)
    (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.index_type_third_coproduct → F) → nnreal_weighted_index) :
    𝓛.stab_sup_pi Φ (p.color_branch_selection c (γ, (𝓛.succ_above_equiv c (p.update_at_indices w 0)).1, (𝓛.succ_above_equiv c (p.update_at_indices w 1)).1)) =
      Φ fun g k => p.shift_join w y (g, c, k.1) k.2 := by
  let eval_map_2 : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F :=
    fun g k => (p.src (g, c, k.1.1) k.1.2).elim 0 (𝓛.product_eval w y) k.2
  have group_action_jet_smoothness : ∀ sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F,
      ((∀ g s j, p.color_weight_function c g (.inr (.inl s, .inl true)) = 0 → sl g (s, j) = 0) ∧
        ∀ g s n, p.src (g, c, s.1) s.2 = some n → (fun j => sl g (s, j)) = 𝓛.product_eval w y n) ↔ sl = eval_map_2 := fun sl => by
    constructor
    · rintro ⟨h0, h1⟩
      funext g ⟨s, j⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n <;> simp only [eval_map_2, hs]
      · exact h0 g s j (by simp [color_weight_function, left_case_lookup_equals_source, hs])
      · exact congrFun (h1 g s n hs) j
    · rintro rfl
      refine ⟨fun g s j h => ?_, fun g s n hs => by simp only [eval_map_2, hs]; rfl⟩
      rcases hs : p.src (g, c, s.1) s.2 with _ | n
      · simp only [eval_map_2, hs]; rfl
      · simp [color_weight_function, left_case_lookup_equals_source, hs] at h
  unfold complex_structure_circuit_complexity_encoding.stab_sup_pi
  refine (sum_congr rfl fun sl _ => ?_).trans (sum_ite_eq_right eval_map_2 fun sl => Φ fun g k =>
    k.2.elim (p.val_le_sup (g, c, k.1)) fun s => sl g ((k.1, s.1), s.2))
  rw [eval_equivalence_under_hypotheses hp hψ hγ sl rfl, ← mul_assoc, prop_to_field_indicator_mul, ← prop_to_field_indicator_iff (group_action_jet_smoothness sl)]
  rfl
end elimination_data_witt_vector_valuation_filtration_3

end
end entropy_decomposition_determinant.circuit_complexity_encoding
