module

public import Proofs.circuit_complexity_encoding_8
public import Proofs.box_factorization_property
public import Proofs.compression_encoding_bound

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

structure complex_structure_circuit_complexity_encoding where
  (T' l T H π b cubic_rational_function_identity option_eval_logheight semiconj_map k₀ : ℕ)
  ε : bool_vec T' × bool_vec (l + 1) ≃+ bool_vec T
  (W_x_T_l AuxiliaryDataStructure subexponential_growth : Type)
  [choice_I2_lower_bound : Fintype W_x_T_l] [choice_alpha_exponential_bound : Fintype AuxiliaryDataStructure] [choice_lower_bound : Fintype subexponential_growth]
  ψ : (bool_vec T × Fin (H + 1) × Fin π → Fin b → F) → bool_vec T × Fin (H + 1) × Fin π →
    bool_vec T × (Fin (H + 1) × Fin π ⊕ Fin cubic_rational_function_identity)
  cn : Fin (H + 1) × Fin π ⊕ Fin option_eval_logheight × Bool ⊕ Fin semiconj_map ↪ bool_vec T
attribute [instance] complex_structure_circuit_complexity_encoding.choice_I2_lower_bound complex_structure_circuit_complexity_encoding.choice_alpha_exponential_bound complex_structure_circuit_complexity_encoding.choice_lower_bound

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)
abbrev height_pi_product := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev dimension_parameters := bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.semiconj_map)
abbrev source_index_type := bool_vec 𝓛.T × Fin (𝓛.H + 1) × 𝓛.W_x_T_l
abbrev coproduct_type := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev triple_coproduct_type := Fin 𝓛.cubic_rational_function_identity ⊕ Fin 𝓛.option_eval_logheight ⊕ Fin 𝓛.semiconj_map
abbrev pair_of_type := 𝓛.W_x_T_l × 𝓛.subexponential_growth ⊕ Fin 𝓛.π ⊕ Fin 𝓛.cubic_rational_function_identity ⊕ Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.semiconj_map
abbrev integral_valuation_lift := 𝓛.W_x_T_l × 𝓛.AuxiliaryDataStructure ⊕ 𝓛.pair_of_type × (Bool ⊕ 𝓛.coproduct_type)
abbrev type_c := 𝓛.integral_valuation_lift ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × bool_vec 𝓛.l
abbrev type_d := Fin 𝓛.H × Fin 𝓛.π × bool_vec 𝓛.l
abbrev type_e := bool_vec 𝓛.T → 𝓛.height_pi_product × bool_vec 𝓛.l → F
abbrev type_f := bool_vec 𝓛.T → Fin 𝓛.π × bool_vec 𝓛.l → F
abbrev type_g := bool_vec 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F
abbrev place_type_measure_minkowski_constructions := bool_vec (𝓛.l + 1) × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map)
abbrev index_type_third_coproduct := 𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × bool_vec (𝓛.l + 1)

def succ_above_equiv (c : Fin (𝓛.H + 1)) : 𝓛.type_e ≃ 𝓛.type_f × (bool_vec 𝓛.T → 𝓛.type_d → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def sign_to_pair (n : 𝓛.dimension_parameters) : 𝓛.coproduct_type → F := Sum.elim n.1 (𝓛.cn n.2)
def reindex_fn (x : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) (o : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map)) : boolean_formula (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def sup_icIci_family (s : F) (x : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) : 𝓛.type_e := fun g p => 𝓛.reindex_fn x (g, .inl p.1) (Fin.cons s p.2)
def good_key_property : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, fin_function_fin_equiv_combinatorics (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → fin_function_fin_equiv_combinatorics (k o) = p.1
def bounded_collision_scheme (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (bool_vec 𝓛.T → 𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.cubic_rational_function_identity) × Kv → F) → main_structure_valuation_derivation_bounds_2,
    @expressible_by_small_shifted_circuit Val.valuation_trivial _ _ (c * card 𝓛.height_pi_product * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : bool_vec 𝓛.T × 𝓛.height_pi_product, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = ite_one_zero (∀ g p v, x g (.inr (.inr p, v)) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def case_split_fn (x : 𝓛.type_c → F) (sl : (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F) (i : 𝓛.pair_of_type) (j : bool_vec (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def stab_sup_pi (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2) (x : bool_vec 𝓛.T → 𝓛.type_c → F) : main_structure_valuation_derivation_bounds_2 :=
  ∑ sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.subexponential_growth) × bool_vec (𝓛.l + 1) → F,
    ite_one_zero (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (product_no_Q_index (fun g (p : 𝓛.pair_of_type × ((Bool ⊕ 𝓛.coproduct_type) ⊕ bool_vec (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.case_split_fn (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end complex_structure_circuit_complexity_encoding

def product_of_evaluations_circuit_complexity_encoding {T : ℕ} {J index_type_third_coproduct : Type} [Fintype J] (E : (index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2) (x : bool_vec T → J × index_type_third_coproduct → F) : main_structure_valuation_derivation_bounds_2 :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure pairing_data_structure (𝓛 : complex_structure_circuit_complexity_encoding) where
  val_le_sup : 𝓛.source_index_type → 𝓛.AuxiliaryDataStructure → F
  src : 𝓛.source_index_type → 𝓛.subexponential_growth → Option 𝓛.dimension_parameters

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : pairing_data_structure 𝓛)
def source_lookup (n : 𝓛.dimension_parameters) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.source_index_type × 𝓛.subexponential_growth, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def def_reindex_slice (o : bool_vec 𝓛.T × 𝓛.height_pi_product) : Fin 𝓛.b → F := inv_fun_decode 𝓛.b ((p.source_lookup (o.1, .inl o.2)).elim 0 Fin.val)
def valid_encoding_structure_conditional_midpoint_protocol : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.source_lookup (g, .inl q) ≠ none) ∧ (∀ g a, p.source_lookup (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.source_lookup (g, .inr (.inl (r, false))) = none ↔ p.source_lookup (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | p.source_lookup (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.index_type_third_coproduct → F) → main_structure_valuation_derivation_bounds_2) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) → boolean_formula (𝓛.l + 1)) : main_structure_valuation_derivation_bounds_2 :=
  ∑ y : bool_vec 𝓛.T × Fin 𝓛.option_eval_logheight → boolean_formula (𝓛.l + 1),
    ite_one_zero (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.val_le_sup j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def encode_node (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) : 𝓛.pair_of_type → Option 𝓛.dimension_parameters :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.def_reindex_slice o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.def_reindex_slice o = (g, .inr r) ∧ p.source_lookup (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.source_lookup (g, .inr u) = some c then some (g, .inr u) else none))
def color_weight_function (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) : 𝓛.integral_valuation_lift → F :=
  Sum.elim (fun k => p.val_le_sup (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => ite_one_zero (p.encode_node c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.encode_node c g k.1).elim 0 𝓛.sign_to_pair)
def consistency_condition_evaluation_encoding (s : F) (γ : 𝓛.type_g) (x sg : 𝓛.type_e) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero (∀ g j, (∀ q, sg g (q, j) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ p.def_reindex_slice) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ p.def_reindex_slice) (fun o => x o.1 (o.2, j)) (g, .inr r))
def gamma_constraint (γ : 𝓛.type_g) (w : bool_vec 𝓛.T × Fin 𝓛.semiconj_map → boolean_formula (𝓛.l + 1)) : main_structure_valuation_derivation_bounds_2 :=
  ite_one_zero (∀ g j, (∀ r, p.source_lookup (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def color_branch_selection (c : Fin (𝓛.H + 1)) (z : 𝓛.type_g × 𝓛.type_f × 𝓛.type_f) (g : bool_vec 𝓛.T) : 𝓛.type_c → F :=
  Sum.elim (p.color_weight_function c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def combined_evaluation_function (g : bool_vec 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.subexponential_growth × Option 𝓛.coproduct_type) ⊕
    (𝓛.height_pi_product ⊕ Fin 𝓛.option_eval_logheight × Bool ⊕ Fin 𝓛.semiconj_map) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.val_le_sup (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.sign_to_pair n))
    fun k => (p.source_lookup (g, k.1)).elim 0 fun c => k.2.elim 1 (inv_fun_decode 𝓛.b c)
end pairing_data_structure

structure good_pairing_structure (𝓛 : complex_structure_circuit_complexity_encoding) (x : ℕ) where
  good : (bool_vec 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  existence_of_encoding_with_bounds : (bool_vec 𝓛.T → Fin 𝓛.k₀ → F) → pairing_data_structure 𝓛
  ok : ∀ κ, good κ → (existence_of_encoding_with_bounds κ).valid_encoding_structure_conditional_midpoint_protocol
  fn : transcendence_cone_data (x * 2 ^ 𝓛.T) fun (κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F) (y : bool_vec 𝓛.T × Option _) =>
    ite_one_zero (good fun g k => κ (g, k)) * y.2.elim 1 ((existence_of_encoding_with_bounds fun g k => κ (g, k)).combined_evaluation_function y.1)

def good_pairing_structure.submodule_x {𝓛 : complex_structure_circuit_complexity_encoding} {x : ℕ} (P : good_pairing_structure 𝓛 x) (w : bool_vec 𝓛.T × Fin 𝓛.semiconj_map → boolean_formula (𝓛.l + 1))
    (number_field_discriminant_height_bounds : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.type_c → F) → (bool_vec 𝓛.T → 𝓛.type_d → F) → (bool_vec 𝓛.T → 𝓛.type_d → F) → main_structure_valuation_derivation_bounds_2)
    (xl neg_twice_imag_part : 𝓛.type_e) : main_structure_valuation_derivation_bounds_2 :=
  line_chart 𝓛.succ_above_equiv (fun (γ : 𝓛.type_g) x s => ite_one_zero (P.good fun g k => γ g (.inl k)) *
      ((P.existence_of_encoding_with_bounds fun g k => γ g (.inl k)).gamma_constraint γ w * (P.existence_of_encoding_with_bounds fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 0 γ x s))
    (fun γ x s => (P.existence_of_encoding_with_bounds fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 1 γ x s)
    (fun c z => number_field_discriminant_height_bounds c ((P.existence_of_encoding_with_bounds fun g k => z.1 g (.inl k)).color_branch_selection c z)) xl neg_twice_imag_part

end
end entropy_decomposition_determinant.circuit_complexity_encoding
