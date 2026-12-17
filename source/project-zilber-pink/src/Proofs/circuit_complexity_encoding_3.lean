module

public import Proofs.tensor_decomposition_circuit
public import Proofs.box_parameter_encoding
public import Proofs.circuit_complexity_encoding_2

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

structure complex_structure_circuit_complexity_encoding where
  (T' l T H π b cubic_rational_function_identity triangular_group_structure semiconj_map k₀ : ℕ)
  ε : bool_vec T' × bool_vec (l + 1) ≃+ bool_vec T
  (W_x_T_l AuxiliaryDataStructure bounded_by_s_class : Type)
  [i_two_ge_one : Fintype W_x_T_l] [inv_gamma_mul_eq_one : Fintype AuxiliaryDataStructure] [iterate_three_eq_compose : Fintype bounded_by_s_class]
  ψ : (bool_vec T × Fin (H + 1) × Fin π → Fin b → F) → bool_vec T × Fin (H + 1) × Fin π →
    bool_vec T × (Fin (H + 1) × Fin π ⊕ Fin cubic_rational_function_identity)
  cn : Fin (H + 1) × Fin π ⊕ Fin triangular_group_structure × Bool ⊕ Fin semiconj_map ↪ bool_vec T
attribute [instance] complex_structure_circuit_complexity_encoding.i_two_ge_one complex_structure_circuit_complexity_encoding.inv_gamma_mul_eq_one complex_structure_circuit_complexity_encoding.iterate_three_eq_compose

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)
abbrev height_pi_product := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev seminorm_structure := bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.triangular_group_structure × Bool ⊕ Fin 𝓛.semiconj_map)
abbrev index_data_spec := bool_vec 𝓛.T × Fin (𝓛.H + 1) × 𝓛.W_x_T_l
abbrev hensel_lift_structure := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev triple_coproduct_type := Fin 𝓛.cubic_rational_function_identity ⊕ Fin 𝓛.triangular_group_structure ⊕ Fin 𝓛.semiconj_map
abbrev integral_matrix := 𝓛.W_x_T_l × 𝓛.bounded_by_s_class ⊕ Fin 𝓛.π ⊕ Fin 𝓛.cubic_rational_function_identity ⊕ Fin 𝓛.triangular_group_structure × Bool ⊕ Fin 𝓛.semiconj_map
abbrev centralizing_element := 𝓛.W_x_T_l × 𝓛.AuxiliaryDataStructure ⊕ 𝓛.integral_matrix × (Bool ⊕ 𝓛.hensel_lift_structure)
abbrev transfer_structure_embedding_tower_proportionality := 𝓛.centralizing_element ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × bool_vec 𝓛.l
abbrev idempotent_projection_properties := Fin 𝓛.H × Fin 𝓛.π × bool_vec 𝓛.l
abbrev pure_shimura_bounds_composite_structure := bool_vec 𝓛.T → 𝓛.height_pi_product × bool_vec 𝓛.l → F
abbrev type_f := bool_vec 𝓛.T → Fin 𝓛.π × bool_vec 𝓛.l → F
abbrev isomorphism_data_affine_map_intertwining := bool_vec 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F
abbrev transcendental_witness := bool_vec (𝓛.l + 1) × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map)
abbrev index_type_third_coproduct := 𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × bool_vec (𝓛.l + 1)

def succ_above_equiv (c : Fin (𝓛.H + 1)) : 𝓛.pure_shimura_bounds_composite_structure ≃ 𝓛.type_f × (bool_vec 𝓛.T → 𝓛.idempotent_projection_properties → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def sign_to_pair (n : 𝓛.seminorm_structure) : 𝓛.hensel_lift_structure → F := Sum.elim n.1 (𝓛.cn n.2)
def reindex_fn (x : bool_vec 𝓛.T → 𝓛.transcendental_witness → F) (o : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map)) : boolean_formula (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def unit_factor_two (s : F) (x : bool_vec 𝓛.T → 𝓛.transcendental_witness → F) : 𝓛.pure_shimura_bounds_composite_structure := fun g p => 𝓛.reindex_fn x (g, .inl p.1) (Fin.cons s p.2)
def main_inductive_structure_p_adic_valuation_galois_2 : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | approx_norm (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, approx_norm (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → approx_norm (k o) = p.1
def bounded_collision_scheme (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (bool_vec 𝓛.T → 𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.cubic_rational_function_identity) × Kv → F) → p_adic_condition,
    @expressible_by_small_shifted_circuit Val.multiplicative_map_preserves_nilpotent _ _ (c * card 𝓛.height_pi_product * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | approx_norm (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : bool_vec 𝓛.T × 𝓛.height_pi_product, approx_norm (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = lift_equiv (∀ g p v, x g (.inr (.inr p, v)) = exists_structure_with_range_property (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def case_split_fn (x : 𝓛.transfer_structure_embedding_tower_proportionality → F) (sl : (𝓛.W_x_T_l × 𝓛.bounded_by_s_class) × bool_vec (𝓛.l + 1) → F) (i : 𝓛.integral_matrix) (j : bool_vec (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def div_nat_map (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.index_type_third_coproduct → F) → p_adic_condition) (x : bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality → F) : p_adic_condition :=
  ∑ sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.bounded_by_s_class) × bool_vec (𝓛.l + 1) → F,
    lift_equiv (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (product_no_Q_index (fun g (p : 𝓛.integral_matrix × ((Bool ⊕ 𝓛.hensel_lift_structure) ⊕ bool_vec (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.case_split_fn (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end complex_structure_circuit_complexity_encoding

def product_of_evaluations_circuit_complexity_encoding {T : ℕ} {J index_type_third_coproduct : Type} [Fintype J] (E : (index_type_third_coproduct → F) → p_adic_condition) (x : bool_vec T → J × index_type_third_coproduct → F) : p_adic_condition :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure pairing_data_structure (𝓛 : complex_structure_circuit_complexity_encoding) where
  monomial_inverse_map : 𝓛.index_data_spec → 𝓛.AuxiliaryDataStructure → F
  src : 𝓛.index_data_spec → 𝓛.bounded_by_s_class → Option 𝓛.seminorm_structure

namespace pairing_data_structure
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : pairing_data_structure 𝓛)
def source_lookup (n : 𝓛.seminorm_structure) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.index_data_spec × 𝓛.bounded_by_s_class, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def mem_open_map_mul (o : bool_vec 𝓛.T × 𝓛.height_pi_product) : Fin 𝓛.b → F := inv_fun_decode 𝓛.b ((p.source_lookup (o.1, .inl o.2)).elim 0 Fin.val)
def base_change_data : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.source_lookup (g, .inl q) ≠ none) ∧ (∀ g a, p.source_lookup (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.source_lookup (g, .inr (.inl (r, false))) = none ↔ p.source_lookup (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | p.source_lookup (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.index_type_third_coproduct → F) → p_adic_condition) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.semiconj_map) → boolean_formula (𝓛.l + 1)) : p_adic_condition :=
  ∑ y : bool_vec 𝓛.T × Fin 𝓛.triangular_group_structure → boolean_formula (𝓛.l + 1),
    lift_equiv (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.monomial_inverse_map j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def encode_node (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) : 𝓛.integral_matrix → Option 𝓛.seminorm_structure :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.mem_open_map_mul o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.mem_open_map_mul o = (g, .inr r) ∧ p.source_lookup (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.source_lookup (g, .inr u) = some c then some (g, .inr u) else none))
def color_weight_function (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) : 𝓛.centralizing_element → F :=
  Sum.elim (fun k => p.monomial_inverse_map (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => lift_equiv (p.encode_node c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.encode_node c g k.1).elim 0 𝓛.sign_to_pair)
def consistency_condition_evaluation_encoding (s : F) (γ : 𝓛.isomorphism_data_affine_map_intertwining) (x sg : 𝓛.pure_shimura_bounds_composite_structure) : p_adic_condition :=
  lift_equiv (∀ g j, (∀ q, sg g (q, j) = exists_structure_with_range_property (fun _ => 1) (𝓛.ψ p.mem_open_map_mul) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = exists_structure_with_range_property (fun _ => 1) (𝓛.ψ p.mem_open_map_mul) (fun o => x o.1 (o.2, j)) (g, .inr r))
def gamma_constraint (γ : 𝓛.isomorphism_data_affine_map_intertwining) (w : bool_vec 𝓛.T × Fin 𝓛.semiconj_map → boolean_formula (𝓛.l + 1)) : p_adic_condition :=
  lift_equiv (∀ g j, (∀ r, p.source_lookup (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def matrix_map_subtype (c : Fin (𝓛.H + 1)) (z : 𝓛.isomorphism_data_affine_map_intertwining × 𝓛.type_f × 𝓛.type_f) (g : bool_vec 𝓛.T) : 𝓛.transfer_structure_embedding_tower_proportionality → F :=
  Sum.elim (p.color_weight_function c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def property_analytic_covering (g : bool_vec 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.AuxiliaryDataStructure ⊕ 𝓛.bounded_by_s_class × Option 𝓛.hensel_lift_structure) ⊕
    (𝓛.height_pi_product ⊕ Fin 𝓛.triangular_group_structure × Bool ⊕ Fin 𝓛.semiconj_map) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.monomial_inverse_map (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.sign_to_pair n))
    fun k => (p.source_lookup (g, k.1)).elim 0 fun c => k.2.elim 1 (inv_fun_decode 𝓛.b c)
end pairing_data_structure

structure good_pairing_structure (𝓛 : complex_structure_circuit_complexity_encoding) (x : ℕ) where
  good : (bool_vec 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  existence_of_bound_constants : (bool_vec 𝓛.T → Fin 𝓛.k₀ → F) → pairing_data_structure 𝓛
  ok : ∀ κ, good κ → (existence_of_bound_constants κ).base_change_data
  fn : bracket_structure (x * 2 ^ 𝓛.T) fun (κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F) (y : bool_vec 𝓛.T × Option _) =>
    lift_equiv (good fun g k => κ (g, k)) * y.2.elim 1 ((existence_of_bound_constants fun g k => κ (g, k)).property_analytic_covering y.1)

def good_pairing_structure.four_point_cayley_matrix {𝓛 : complex_structure_circuit_complexity_encoding} {x : ℕ} (P : good_pairing_structure 𝓛 x) (w : bool_vec 𝓛.T × Fin 𝓛.semiconj_map → boolean_formula (𝓛.l + 1))
    (is_idempotent_adjoint_compatible : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.transfer_structure_embedding_tower_proportionality → F) → (bool_vec 𝓛.T → 𝓛.idempotent_projection_properties → F) → (bool_vec 𝓛.T → 𝓛.idempotent_projection_properties → F) → p_adic_condition)
    (xl neg_twice_imag_part : 𝓛.pure_shimura_bounds_composite_structure) : p_adic_condition :=
  row_update_single 𝓛.succ_above_equiv (fun (γ : 𝓛.isomorphism_data_affine_map_intertwining) x s => lift_equiv (P.good fun g k => γ g (.inl k)) *
      ((P.existence_of_bound_constants fun g k => γ g (.inl k)).gamma_constraint γ w * (P.existence_of_bound_constants fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 0 γ x s))
    (fun γ x s => (P.existence_of_bound_constants fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 1 γ x s)
    (fun c z => is_idempotent_adjoint_compatible c ((P.existence_of_bound_constants fun g k => z.1 g (.inl k)).matrix_map_subtype c z)) xl neg_twice_imag_part

end
end entropy_decomposition_determinant.circuit_complexity_encoding
