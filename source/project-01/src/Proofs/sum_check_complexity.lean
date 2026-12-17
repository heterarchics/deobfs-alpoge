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
    (ratio_le_sum_cross : ∀ j, depends_on_single_coord (v · j)) (hu : depends_on_single_coord u) (ψ : state_type_masking_complexity_framework D → F) : is_pi_partial_homeomorph (8 * 2 ^ complexity_bound_masking_complexity_framework D) fun z => is_unit_of_is_unit_submodule (z o =
      ψ ((height_bound_from_valuations g (index_family_pullback_morphism fun p => z (ρ p)) D y, fun s => v z ((sigma_fst_is_type_fn g D s)⁻¹ y)), index_family_pullback_morphism (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, depends_on_single_coord f → depends_on_finitely_many_coords 1 f := fun ⟨i, φ, h⟩ => funext h ▸ depends_on_finitely_many_coords.one_2 i φ
  have t : ∀ j, depends_on_finitely_many_coords 2 fun z : κ → F => index_family_pullback_morphism (fun p => z (ρ p)) j := fun j => (depends_on_finitely_many_coords.G_base_variable _).computable_binary_composition_computable_function_closure_5 (.G_base_variable _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (bounded_pair_type_and_orbit g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have germ_weighted_count := bounded_sum_over_fintype fun s => (f s ((sigma_fst_is_type_fn g D s)⁻¹ y)).computable_binary_composition_computable_function_closure_5 (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (germ_weighted_count.computable_binary_composition_computable_function_closure_5 (bounded_sum_over_fintype fun s => l (ratio_le_sum_cross ((sigma_fst_is_type_fn g D s)⁻¹ y))) Prod.mk).computable_binary_composition_computable_function_closure_5
    ((t y).computable_binary_composition_computable_function_closure_5 ((l (ratio_le_sum_cross y)).computable_binary_composition_computable_function_closure_5 (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact complexity_from_bounded_degree (((depends_on_finitely_many_coords.G_base_variable o).computable_binary_composition_computable_function_closure_5 view fun a b => is_unit_of_is_unit_submodule (a = b)).mono (by simp [complexity_bound_masking_complexity_framework]; omega))

def state_type_masking_complexity_framework.to_finsupp_monomial_lemmas {D : ℕ} (b : Bool) (p : state_type_masking_complexity_framework D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def state_type_masking_complexity_framework.safe_pair_index {D : ℕ} (b : Bool) (p : state_type_masking_complexity_framework D) : F := cond b (is_unit_of_is_unit_submodule (p.2.1 true) * p.2.2.1) (if_then_pick p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ coproduct_type) → ι) (ρ' : J × L → ι)

lemma bool_product_card_bound : expressible_with_equality_constraint (card (Bool × J) * (8 * 2 ^ complexity_bound_masking_complexity_framework D))
    fun (z : ι → F) (p : Bool × J) => is_unit_of_is_unit_submodule (to_finsupp_monomial_lemmas g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.nil_list
  exact measurable_congr_circuit_complexity_encoding (measurable_forall fun p : Bool × J => sum_check_inequality g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => is_unit_of_is_unit_submodule (u.to_finsupp_monomial_lemmas p.1)) fun z => prop_to_field_indicator_iff funext_iff

lemma bool_fin_card_bound (hk : card J < 2 ^ n) (r : Bool × J → ι) : expressible_with_equality_constraint (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => inv_fun_decode n (bound_card_product_function_space (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.nil_list
  refine measurable_congr_circuit_complexity_encoding (measurable_forall fun b => indexed_counting_witness (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .G_base_variable _) fun _ _ => .G_base_variable _) fun z => prop_to_field_indicator_iff ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact encode_decode_roundtrip_combinatorics ((card_le_univ _).trans_lt hk),
    fun h => congrFun (encode_injective_circuit_complexity_encoding_2 h)⟩

def sum_type_family (c : J × (Bool ⊕ coproduct_type) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : delta_integrality_condition (t + 1) L → F :=
  Sum.elim (aeval_comp_C_eq_algebraMap g D e₄ e₅ c ν j) fun p => safe_pair_index g D c (fun y => z (y, p.2)) p.1 j

lemma product_card_bound_with_elim (r : Bool → J → Fin n → ι) : expressible_with_equality_constraint (card (J × delta_integrality_condition (t + 1) L) * (8 * 2 ^ complexity_bound_masking_complexity_framework D))
    fun (z : ι → F) (p : J × delta_integrality_condition (t + 1) L) =>
      sum_type_family g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.nil_list
  let κ := ι ⊕ J × delta_integrality_condition (t + 1) L
  refine measurable_congr_circuit_complexity_encoding (measurable_forall ?_) fun z => prop_to_field_indicator_iff funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => is_unit_of_is_unit_submodule (u.2.1 true ∨ u.to_finsupp_monomial_lemmas true)
  · refine i.cases (sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => is_unit_of_is_unit_submodule (u.to_finsupp_monomial_lemmas b)) fun j => ?_
    exact sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => extend_preserves_finite_rank e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (extend_preserves_finite_rank e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.to_finsupp_monomial_lemmas b then u.2.2.2 else u.safe_pair_index b
  · exact sum_check_inequality g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .G_base_variable (.inl (ρ' (y, i.2)))) (.const 0)
      (state_type_masking_complexity_framework.safe_pair_index i.1)

lemma encoding_pair_comparison [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × delta_integrality_condition (t + 1) L → F) → weight_data} (h : is_pi_partial_homeomorph s Φ) :
    is_pi_partial_homeomorph (card J * (50 * 2 ^ complexity_bound_masking_complexity_framework D * (n + card (delta_integrality_condition (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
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
    have sum_type_cardinality_bound : 1 ≤ 2 ^ complexity_bound_masking_complexity_framework D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ complexity_bound_masking_complexity_framework D = a, card (delta_integrality_condition (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le sum_type_cardinality_bound
    ring_nf
    omega

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.transcendence_height_bounds
