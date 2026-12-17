module

public import Proofs.cyclic_witness_uniqueness

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.transcendence_height_bounds
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J coproduct_type L : Type} [Fintype J] [Fintype coproduct_type] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : coproduct_type ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def complexity_bound_masking_complexity_framework (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev state_type_masking_complexity_framework (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma sum_check_inequality {κ : Type} (ρ : J × (Bool ⊕ coproduct_type) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (boolean_component_weight : ∀ j, depends_on_single_coord (v · j)) (hu : depends_on_single_coord u) (ψ : state_type_masking_complexity_framework D → F) : expressible_by_small_circuit (8 * 2 ^ complexity_bound_masking_complexity_framework D) fun z => ite_one_zero (z o =
      ψ ((automorphism_preserves_structure g (base_type_assignment fun p => z (ρ p)) D y, fun s => v z ((map_scalar_mult g D s)⁻¹ y)), base_type_assignment (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, depends_on_single_coord f → depends_on_finitely_many_coords 1 f := fun ⟨i, φ, h⟩ => funext h ▸ depends_on_finitely_many_coords.one_2 i φ
  have t : ∀ j, depends_on_finitely_many_coords 2 fun z : κ → F => base_type_assignment (fun p => z (ρ p)) j := fun j => (depends_on_finitely_many_coords.block_to_move _).computable_binary_composition_computable_function_closure_5 (.block_to_move _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (bounded_pair_type_and_orbit g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have germ_weighted_count := bounded_sum_over_fintype fun s => (f s ((map_scalar_mult g D s)⁻¹ y)).computable_binary_composition_computable_function_closure_5 (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (germ_weighted_count.computable_binary_composition_computable_function_closure_5 (bounded_sum_over_fintype fun s => l (boolean_component_weight ((map_scalar_mult g D s)⁻¹ y))) Prod.mk).computable_binary_composition_computable_function_closure_5
    ((t y).computable_binary_composition_computable_function_closure_5 ((l (boolean_component_weight y)).computable_binary_composition_computable_function_closure_5 (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact complexity_from_bounded_degree (((depends_on_finitely_many_coords.block_to_move o).computable_binary_composition_computable_function_closure_5 view fun a b => ite_one_zero (a = b)).mono (by simp [complexity_bound_masking_complexity_framework]; omega))

def state_type_masking_complexity_framework.state_predicate {D : ℕ} (b : Bool) (p : state_type_masking_complexity_framework D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def state_type_masking_complexity_framework.safe_pair_index {D : ℕ} (b : Bool) (p : state_type_masking_complexity_framework D) : F := cond b (ite_one_zero (p.2.1 true) * p.2.2.1) (if_then_pick p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ coproduct_type) → ι) (ρ' : J × L → ι)

lemma bool_product_card_bound : transcendental_extension_class_valuation_derivation_degree (card (Bool × J) * (8 * 2 ^ complexity_bound_masking_complexity_framework D))
    fun (z : ι → F) (p : Bool × J) => ite_one_zero (state_predicate g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.valuation_trivial
  exact measurable_congr_circuit_complexity_encoding (measurable_forall fun p : Bool × J => sum_check_inequality g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => ite_one_zero (u.state_predicate p.1)) fun z => prop_to_field_indicator_iff funext_iff

lemma bool_fin_card_bound (hk : card J < 2 ^ n) (r : Bool × J → ι) : transcendental_extension_class_valuation_derivation_degree (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => inv_fun_decode n (norm_ratio_bound_special (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.valuation_trivial
  refine measurable_congr_circuit_complexity_encoding (measurable_forall fun b => indexed_counting_witness (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .block_to_move _) fun _ _ => .block_to_move _) fun z => prop_to_field_indicator_iff ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt hk),
    fun h => congrFun (encode_injective_circuit_complexity_encoding_2 h)⟩

def sum_type_family (c : J × (Bool ⊕ coproduct_type) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : option_bool_fin_pair_type (t + 1) L → F :=
  Sum.elim (var_four g D e₄ e₅ c ν j) fun p => safe_pair_index g D c (fun y => z (y, p.2)) p.1 j

lemma product_card_bound_with_elim (r : Bool → J → Fin n → ι) : transcendental_extension_class_valuation_derivation_degree (card (J × option_bool_fin_pair_type (t + 1) L) * (8 * 2 ^ complexity_bound_masking_complexity_framework D))
    fun (z : ι → F) (p : J × option_bool_fin_pair_type (t + 1) L) =>
      sum_type_family g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.valuation_trivial
  let κ := ι ⊕ J × option_bool_fin_pair_type (t + 1) L
  refine measurable_congr_circuit_complexity_encoding (measurable_forall ?_) fun z => prop_to_field_indicator_iff funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => ite_one_zero (u.2.1 true ∨ u.state_predicate true)
  · refine i.cases (sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => ite_one_zero (u.state_predicate b)) fun j => ?_
    exact sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => extend_preserves_finite_rank e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (extend_preserves_finite_rank e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.state_predicate b then u.2.2.2 else u.safe_pair_index b
  · exact sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .block_to_move (.inl (ρ' (y, i.2)))) (.const 0)
      (state_type_masking_complexity_framework.safe_pair_index i.1)

lemma encoding_pair_comparison [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × option_bool_fin_pair_type (t + 1) L → F) → nnreal_weighted_index} (h : expressible_by_small_circuit s Φ) :
    expressible_by_small_circuit (card J * (50 * 2 ^ complexity_bound_masking_complexity_framework D * (n + card (option_bool_fin_pair_type (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      sum_type_family g D e₄ e₅ (fun p => z (ρ p)) (fin_n_vector g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (bool_product_card_bound g D ρ).use ((bool_fin_card_bound hk Sum.inr).use
    ((product_card_bound_with_elim g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (measurable_precompose h (Sum.map (fun i => .inl (.inl i)) id))))
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have q_times_H1_times_exp_le_H1_pi : 1 ≤ 2 ^ complexity_bound_masking_complexity_framework D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ complexity_bound_masking_complexity_framework D = a, card (option_bool_fin_pair_type (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le q_times_H1_times_exp_le_H1_pi
    ring_nf
    omega

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.transcendence_height_bounds
