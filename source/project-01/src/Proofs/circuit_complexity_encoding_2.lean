module

public import Proofs.circuit_complexity_encoding_8
public import Proofs.box_factorization_property
public import Proofs.compression_encoding_bound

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

structure complex_structure_circuit_complexity_encoding where
  (T' l T H π b quadratic_fourier_condition poly_roots_set hermitian_bilinear_form_pure k₀ : ℕ)
  ε : bool_vec T' × bool_vec (l + 1) ≃+ bool_vec T
  (W_x_T_l primrec_family_exists quasi_norm_structure : Type)
  [choice_I2_lower_bound : Fintype W_x_T_l] [choice_alpha_exponential_bound : Fintype primrec_family_exists] [choice_lower_bound : Fintype quasi_norm_structure]
  ψ : (bool_vec T × Fin (H + 1) × Fin π → Fin b → F) → bool_vec T × Fin (H + 1) × Fin π →
    bool_vec T × (Fin (H + 1) × Fin π ⊕ Fin quadratic_fourier_condition)
  cn : Fin (H + 1) × Fin π ⊕ Fin poly_roots_set × Bool ⊕ Fin hermitian_bilinear_form_pure ↪ bool_vec T
attribute [instance] complex_structure_circuit_complexity_encoding.choice_I2_lower_bound complex_structure_circuit_complexity_encoding.choice_alpha_exponential_bound complex_structure_circuit_complexity_encoding.choice_lower_bound

namespace complex_structure_circuit_complexity_encoding
variable (𝓛 : complex_structure_circuit_complexity_encoding)
abbrev height_pi_product := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev dimension_parameters := bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.poly_roots_set × Bool ⊕ Fin 𝓛.hermitian_bilinear_form_pure)
abbrev source_index_type := bool_vec 𝓛.T × Fin (𝓛.H + 1) × 𝓛.W_x_T_l
abbrev coproduct_type := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev triple_coproduct_type := Fin 𝓛.quadratic_fourier_condition ⊕ Fin 𝓛.poly_roots_set ⊕ Fin 𝓛.hermitian_bilinear_form_pure
abbrev bounded_valuation_growth := 𝓛.W_x_T_l × 𝓛.quasi_norm_structure ⊕ Fin 𝓛.π ⊕ Fin 𝓛.quadratic_fourier_condition ⊕ Fin 𝓛.poly_roots_set × Bool ⊕ Fin 𝓛.hermitian_bilinear_form_pure
abbrev integral_valuation_lift := 𝓛.W_x_T_l × 𝓛.primrec_family_exists ⊕ 𝓛.bounded_valuation_growth × (Bool ⊕ 𝓛.coproduct_type)
abbrev iteration_data := 𝓛.integral_valuation_lift ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × bool_vec 𝓛.l
abbrev simultaneous_diagonalization_data := Fin 𝓛.H × Fin 𝓛.π × bool_vec 𝓛.l
abbrev symmetric_positive_definite_imaginary := bool_vec 𝓛.T → 𝓛.height_pi_product × bool_vec 𝓛.l → F
abbrev type_f := bool_vec 𝓛.T → Fin 𝓛.π × bool_vec 𝓛.l → F
abbrev type_g := bool_vec 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.triple_coproduct_type × bool_vec (𝓛.l + 1) → F
abbrev place_type_measure_minkowski_constructions := bool_vec (𝓛.l + 1) × (𝓛.height_pi_product ⊕ Fin 𝓛.hermitian_bilinear_form_pure)
abbrev sequence_growth_condition := 𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × bool_vec (𝓛.l + 1)

def succ_above_equiv (c : Fin (𝓛.H + 1)) : 𝓛.symmetric_positive_definite_imaginary ≃ 𝓛.type_f × (bool_vec 𝓛.T → 𝓛.simultaneous_diagonalization_data → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def arith_term_encode (n : 𝓛.dimension_parameters) : 𝓛.coproduct_type → F := Sum.elim n.1 (𝓛.cn n.2)
def reindex_fn (x : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) (o : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.hermitian_bilinear_form_pure)) : galois_setting (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def pair_of_fin2 (s : F) (x : bool_vec 𝓛.T → 𝓛.place_type_measure_minkowski_constructions → F) : 𝓛.symmetric_positive_definite_imaginary := fun g p => 𝓛.reindex_fn x (g, .inl p.1) (Fin.cons s p.2)
def good_key_property : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | fin_function_fin_equiv_combinatorics (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, fin_function_fin_equiv_combinatorics (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → fin_function_fin_equiv_combinatorics (k o) = p.1
def bounded_collision_scheme (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (bool_vec 𝓛.T → 𝓛.height_pi_product × Fin 𝓛.b ⊕ (𝓛.height_pi_product ⊕ 𝓛.height_pi_product ⊕ Fin 𝓛.quadratic_fourier_condition) × Kv → F) → weight_data,
    @expressible_by_small_shifted_circuit Val.nil_list _ _ (c * card 𝓛.height_pi_product * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : bool_vec 𝓛.T × 𝓛.height_pi_product, fin_function_fin_equiv_combinatorics (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = is_unit_of_is_unit_submodule (∀ g p v, x g (.inr (.inr p, v)) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def case_split_fn (x : 𝓛.iteration_data → F) (sl : (𝓛.W_x_T_l × 𝓛.quasi_norm_structure) × bool_vec (𝓛.l + 1) → F) (i : 𝓛.bounded_valuation_growth) (j : bool_vec (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def stab_sup_pi (Φ : (bool_vec 𝓛.T → 𝓛.W_x_T_l × 𝓛.sequence_growth_condition → F) → weight_data) (x : bool_vec 𝓛.T → 𝓛.iteration_data → F) : weight_data :=
  ∑ sl : bool_vec 𝓛.T → (𝓛.W_x_T_l × 𝓛.quasi_norm_structure) × bool_vec (𝓛.l + 1) → F,
    is_unit_of_is_unit_submodule (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (product_no_Q_index (fun g (p : 𝓛.bounded_valuation_growth × ((Bool ⊕ 𝓛.coproduct_type) ⊕ bool_vec (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.case_split_fn (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end complex_structure_circuit_complexity_encoding

def product_of_evaluations_circuit_complexity_encoding {T : ℕ} {J sequence_growth_condition : Type} [Fintype J] (E : (sequence_growth_condition → F) → weight_data) (x : bool_vec T → J × sequence_growth_condition → F) : weight_data :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure elimination_data_witt_vector_valuation_filtration_3 (𝓛 : complex_structure_circuit_complexity_encoding) where
  val_le_sup : 𝓛.source_index_type → 𝓛.primrec_family_exists → F
  src : 𝓛.source_index_type → 𝓛.quasi_norm_structure → Option 𝓛.dimension_parameters

namespace elimination_data_witt_vector_valuation_filtration_3
variable {𝓛 : complex_structure_circuit_complexity_encoding} (p : elimination_data_witt_vector_valuation_filtration_3 𝓛)
def source_lookup (n : 𝓛.dimension_parameters) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.source_index_type × 𝓛.quasi_norm_structure, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def F_b_relation (o : bool_vec 𝓛.T × 𝓛.height_pi_product) : Fin 𝓛.b → F := inv_fun_decode 𝓛.b ((p.source_lookup (o.1, .inl o.2)).elim 0 Fin.val)
def density_condition_good_points_density : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.source_lookup (g, .inl q) ≠ none) ∧ (∀ g a, p.source_lookup (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.source_lookup (g, .inr (.inl (r, false))) = none ↔ p.source_lookup (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : bool_vec 𝓛.T × 𝓛.height_pi_product | p.source_lookup (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.sequence_growth_condition → F) → weight_data) (w : bool_vec 𝓛.T × (𝓛.height_pi_product ⊕ Fin 𝓛.hermitian_bilinear_form_pure) → galois_setting (𝓛.l + 1)) : weight_data :=
  ∑ y : bool_vec 𝓛.T × Fin 𝓛.poly_roots_set → galois_setting (𝓛.l + 1),
    is_unit_of_is_unit_submodule (∀ t, p.source_lookup (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.val_le_sup j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def encode_node (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) : 𝓛.bounded_valuation_growth → Option 𝓛.dimension_parameters :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.F_b_relation o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.F_b_relation o = (g, .inr r) ∧ p.source_lookup (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.source_lookup (g, .inr u) = some c then some (g, .inr u) else none))
def color_weight_function (c : Fin (𝓛.H + 1)) (g : bool_vec 𝓛.T) : 𝓛.integral_valuation_lift → F :=
  Sum.elim (fun k => p.val_le_sup (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => is_unit_of_is_unit_submodule (p.encode_node c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.encode_node c g k.1).elim 0 𝓛.arith_term_encode)
def consistency_condition_evaluation_encoding (s : F) (γ : 𝓛.type_g) (x sg : 𝓛.symmetric_positive_definite_imaginary) : weight_data :=
  is_unit_of_is_unit_submodule (∀ g j, (∀ q, sg g (q, j) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ p.F_b_relation) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = indicator_weighted_sum_circuit_complexity_encoding (fun _ => 1) (𝓛.ψ p.F_b_relation) (fun o => x o.1 (o.2, j)) (g, .inr r))
def gamma_constraint (γ : 𝓛.type_g) (w : bool_vec 𝓛.T × Fin 𝓛.hermitian_bilinear_form_pure → galois_setting (𝓛.l + 1)) : weight_data :=
  is_unit_of_is_unit_submodule (∀ g j, (∀ r, p.source_lookup (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def embed_real_vector (c : Fin (𝓛.H + 1)) (z : 𝓛.type_g × 𝓛.type_f × 𝓛.type_f) (g : bool_vec 𝓛.T) : 𝓛.iteration_data → F :=
  Sum.elim (p.color_weight_function c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def combined_evaluation_function (g : bool_vec 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.W_x_T_l) × (𝓛.primrec_family_exists ⊕ 𝓛.quasi_norm_structure × Option 𝓛.coproduct_type) ⊕
    (𝓛.height_pi_product ⊕ Fin 𝓛.poly_roots_set × Bool ⊕ Fin 𝓛.hermitian_bilinear_form_pure) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.val_le_sup (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.arith_term_encode n))
    fun k => (p.source_lookup (g, k.1)).elim 0 fun c => k.2.elim 1 (inv_fun_decode 𝓛.b c)
end elimination_data_witt_vector_valuation_filtration_3

structure good_pairing_structure (𝓛 : complex_structure_circuit_complexity_encoding) (x : ℕ) where
  good : (bool_vec 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  build_chain_data : (bool_vec 𝓛.T → Fin 𝓛.k₀ → F) → elimination_data_witt_vector_valuation_filtration_3 𝓛
  ok : ∀ κ, good κ → (build_chain_data κ).density_condition_good_points_density
  fn : expressible_with_equality_constraint (x * 2 ^ 𝓛.T) fun (κ : bool_vec 𝓛.T × Fin 𝓛.k₀ → F) (y : bool_vec 𝓛.T × Option _) =>
    is_unit_of_is_unit_submodule (good fun g k => κ (g, k)) * y.2.elim 1 ((build_chain_data fun g k => κ (g, k)).combined_evaluation_function y.1)

def good_pairing_structure.eval_2 {𝓛 : complex_structure_circuit_complexity_encoding} {x : ℕ} (P : good_pairing_structure 𝓛 x) (w : bool_vec 𝓛.T × Fin 𝓛.hermitian_bilinear_form_pure → galois_setting (𝓛.l + 1))
    (number_field_discriminant_height_bounds : Fin (𝓛.H + 1) → (bool_vec 𝓛.T → 𝓛.iteration_data → F) → (bool_vec 𝓛.T → 𝓛.simultaneous_diagonalization_data → F) → (bool_vec 𝓛.T → 𝓛.simultaneous_diagonalization_data → F) → weight_data)
    (xl neg_twice_imag_part : 𝓛.symmetric_positive_definite_imaginary) : weight_data :=
  span_single 𝓛.succ_above_equiv (fun (γ : 𝓛.type_g) x s => is_unit_of_is_unit_submodule (P.good fun g k => γ g (.inl k)) *
      ((P.build_chain_data fun g k => γ g (.inl k)).gamma_constraint γ w * (P.build_chain_data fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 0 γ x s))
    (fun γ x s => (P.build_chain_data fun g k => γ g (.inl k)).consistency_condition_evaluation_encoding 1 γ x s)
    (fun c z => number_field_discriminant_height_bounds c ((P.build_chain_data fun g k => z.1 g (.inl k)).embed_real_vector c z)) xl neg_twice_imag_part

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
