module

public import Proofs.uniform_pair_good_element

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J coproduct_type L : Type} [Fintype J] [Fintype coproduct_type] [Fintype L] {t n : ℕ}
  (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : coproduct_type ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def complexity_bound_masking_complexity_framework (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev state_type_masking_complexity_framework (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma bounded_function_composition_masking_complexity_framework {κ : Type} (ρ : J × (Bool ⊕ coproduct_type) → κ) (o : κ) (y : J) {v : (κ → F) → J → F}
    {u : (κ → F) → F} (boolean_component_weight : ∀ j, depends_on_single_coord (v · j)) (hu : depends_on_single_coord u) (ψ : state_type_masking_complexity_framework D → F) :
    expressible_by_small_circuit (8 * 2 ^ complexity_bound_masking_complexity_framework D) fun z => of_submodule (z o = ψ ((good_element_def_masking_complexity_framework g (base_type_assignment fun p => z (ρ p)) D y,
      fun s => v z ((cyclic_permutation g D s)⁻¹ y)), base_type_assignment (fun p => z (ρ p)) y, v z y, u z)) := by
  have lit : ∀ f : (κ → F) → F, depends_on_single_coord f → depends_on_finitely_many_coords 1 f := by
    rintro f ⟨i, φ, h⟩
    rw [funext h]
    exact depends_on_finitely_many_coords.stab_one i φ
  have h_bound_104 (j : J) : depends_on_finitely_many_coords 2 fun z : κ → F => base_type_assignment (fun p => z (ρ p)) j :=
    (depends_on_finitely_many_coords.block_to_move (ρ (j, .inl true))).iterate_reduction (depends_on_finitely_many_coords.block_to_move (ρ (j, .inl false)))
      fun a b c => a = 1 ∧ (b = 1 ↔ c = true)
  have hfr (r : Fin (D + 1)) (j : J) := (uniform_pair_ty g h_bound_104 r j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) r.is_le))
  have h_weighted_sum_eq := uniform_A_to_cardK_A fun r => (hfr r ((cyclic_permutation g D r)⁻¹ y)).iterate_reduction (hfr r y)
    fun a b => a.1 false ∧ a.2 ∧ b.2 ∧ (r.1 ≠ D → b.1 true)
  have hvs := uniform_A_to_cardK_A fun s : Fin (D + 1) => lit _ (boolean_component_weight ((cyclic_permutation g D s)⁻¹ y))
  refine bounded_functional_complexity (((depends_on_finitely_many_coords.block_to_move o).iterate_reduction ((h_weighted_sum_eq.iterate_reduction hvs Prod.mk).iterate_reduction ((h_bound_104 y).iterate_reduction
    ((lit _ (boolean_component_weight y)).iterate_reduction (lit _ hu) Prod.mk) Prod.mk) Prod.mk) fun a w => of_submodule (a = ψ w)).mono ?_)
  exact le_of_eq (by simp [complexity_bound_masking_complexity_framework]; ring)

def state_type_masking_complexity_framework.finsupp_char_to_coeff {D : ℕ} (b : Bool) (p : state_type_masking_complexity_framework D) : Prop :=
  cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def state_type_masking_complexity_framework.component_map {D : ℕ} (b : Bool) (p : state_type_masking_complexity_framework D) : F :=
  cond b (of_submodule (p.2.1 true) * p.2.2.1) (ite_choice p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ coproduct_type) → ι) (ρ' : J × L → ι)

lemma bounded_family_via_masking_complexity_framework_2 : expressible_with_equality_constraint (card (Bool × J) * (8 * 2 ^ complexity_bound_masking_complexity_framework D))
    fun (z : ι → F) (p : Bool × J) => of_submodule (finsupp_char_to_coeff g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.sub_base_case
  exact measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound fun p : Bool × J => bounded_function_composition_masking_complexity_framework g D (fun q => .inl (ρ q)) (.inr p) p.2
    (fun _ => .const 0) (.const 0) fun w => of_submodule (state_type_masking_complexity_framework.finsupp_char_to_coeff p.1 w))
    fun x => prop_to_field_indicator_iff funext_iff

lemma bounded_family_with_card_bound (hk : card J < 2 ^ n) (r : Bool × J → ι) :
    expressible_with_equality_constraint (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) =>
      inv_fun_decode n (product_bound_theta_110 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.sub_base_case
  refine measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound fun b => field_element_count_encoding (act := fun x j => x (.inl (r (b, j))))
    (r := fun x t k => x (.inr (b, t, k))) (fun _ => depends_on_single_coord.block_to_move _) fun _ _ => depends_on_single_coord.block_to_move _)
    fun x => prop_to_field_indicator_iff ?_
  simp only [funext_iff, Prod.forall]
  exact ⟨fun h b t => (congrArg fin_function_fin_equiv_combinatorics (funext (h b t))).trans
      (binary_inverse_left ((card_le_univ _).trans_lt hk)),
    fun h b t k => congrFun (encode_injective_circuit_complexity_encoding_4 (h b t)) k⟩

def sum_type_family (c : J × (Bool ⊕ coproduct_type) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) :
    option_bool_fin_pair_type (t + 1) L → F :=
  Sum.elim (indexed_function_builder g D e₄ e₅ c ν j) fun p => component_map g D c (fun y => z (y, p.2)) p.1 j

lemma bounded_family_via_masking_complexity_framework_3 (r : Bool → J → Fin n → ι) : expressible_with_equality_constraint (card (J × option_bool_fin_pair_type (t + 1) L) * (8 * 2 ^ complexity_bound_masking_complexity_framework D))
    fun (z : ι → F) (p : J × option_bool_fin_pair_type (t + 1) L) =>
      sum_type_family g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.sub_base_case
  refine measurable_congr_circuit_complexity_encoding (universal_quantifier_measure_bound fun p => ?_) fun x => prop_to_field_indicator_iff funext_iff
  have option_elim_selector := bounded_function_composition_masking_complexity_framework g D (κ := ι ⊕ J × option_bool_fin_pair_type (t + 1) L) fun q => .inl (ρ q)
  obtain ⟨j, (_ | ⟨b, i⟩) | ⟨b, l⟩⟩ := p
  · exact option_elim_selector _ j (fun _ => .const 0) (.const 0)
      fun w => of_submodule (w.2.1 true ∨ state_type_masking_complexity_framework.finsupp_char_to_coeff true w)
  · cases i using Fin.cases with
    | zero =>
      exact option_elim_selector _ j (fun _ => .const 0) (.const 0)
        fun w => of_submodule (state_type_masking_complexity_framework.finsupp_char_to_coeff b w)
    | succ i =>
      exact option_elim_selector _ j (fun y => extend_compose_factorization e₄ (fun k => .inl (ρ (y, .inr k))) i)
        (extend_compose_factorization e₅ (fun k => .inl (r b j k)) i)
        fun w => if state_type_masking_complexity_framework.finsupp_char_to_coeff b w then w.2.2.2 else state_type_masking_complexity_framework.component_map b w
  · exact option_elim_selector _ j (fun y => depends_on_single_coord.block_to_move (.inl (ρ' (y, l)))) (depends_on_single_coord.block_to_move (.inr (j, .inr (b, l))))
      (state_type_masking_complexity_framework.component_map b)

lemma combined_encoding_bound [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × option_bool_fin_pair_type (t + 1) L → F) → valuation_and_derivative_properties}
    (h : expressible_by_small_circuit s Φ) : expressible_by_small_circuit (card J * (50 * 2 ^ complexity_bound_masking_complexity_framework D * (n + card (option_bool_fin_pair_type (t + 1) L) + 1)) + s)
      fun z : ι → F => Φ (Sum.elim z fun p => sum_type_family g D e₄ e₅ (fun p => z (ρ p))
        (fin_n_vector g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  refine ((bounded_family_via_masking_complexity_framework_2 g D ρ).use <| (bounded_family_with_card_bound hk fun q => .inr q).use <|
    (bounded_family_via_masking_complexity_framework_3 g D e₄ e₅ (fun q => .inl (.inl (ρ q))) (fun q => .inl (.inl (ρ' q)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use <|
    reindex_preserves_measure h (Sum.elim (fun i => .inl (.inl (.inl i))) .inr)).mono ?_
    fun z => congrArg Φ <| funext fun i => by
      cases i <;> simp [fin_n_vector, product_bound_theta_110, rank_in_subset, indicator_prop_eq_one_iff]
      congr 1
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := J))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := complexity_bound_masking_complexity_framework D))
    rw [hc, hm]
    ring_nf
    omega

end
end entropy_decomposition_determinant.circuit_complexity_encoding.transcendence_height_bounds
