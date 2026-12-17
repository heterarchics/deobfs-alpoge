module
public import Proofs.basis_repr_zmod_quotient
public import Proofs.independent_family_props
public import Proofs.modular_decomposition_lemmas

@[expose] public section

noncomputable section
open scoped BigOperators
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant probabilistic_independence_bounds

section Digits
variable {D : Type} [Fintype D]

def reduce_mod_n (bounding_function_computation_height_and_lattice_definitions : ℕ) {q : ℕ} (x : vec_mod_q D q) : vec_mod_q D bounding_function_computation_height_and_lattice_definitions := fun j => (((x j).val : ℕ) : ZMod bounding_function_computation_height_and_lattice_definitions)

def quotient_mod_v (bounding_function_computation_height_and_lattice_definitions v' : ℕ) {q : ℕ} (x : vec_mod_q D q) : D → ZMod v' := fun j => (((x j).val / bounding_function_computation_height_and_lattice_definitions : ℕ) : ZMod v')

def middle_component_mod_M (m0 M : ℕ) {q : ℕ} (x : vec_mod_q D q) : vec_mod_q D M :=
  fun j => ((((x j).val % (m0 * M)) / m0 : ℕ) : ZMod M)

def split_high_low (m0 M v : ℕ) {q : ℕ} (x : vec_mod_q D q) : (D → ZMod v) × vec_mod_q D m0 :=
  (fun j => (((x j).val / (m0 * M) : ℕ) : ZMod v), fun j => (((x j).val : ℕ) : ZMod m0))

def split_with_pre_reduce (m0 M v₁ bounding_function_computation_height_and_lattice_definitions : ℕ) {q : ℕ} (x : vec_mod_q D q) : (D → ZMod v₁) × vec_mod_q D m0 :=
  (fun j => ((((reduce_mod_n bounding_function_computation_height_and_lattice_definitions x) j).val / (m0 * M) : ℕ) : ZMod v₁), fun j => (((x j).val : ℕ) : ZMod m0))

end Digits

section Shift
variable {O : Type} [CommRing O] {D : Type} [Fintype D]

def reconstruct_from_split (b : Module.Basis D ℤ O) (m0 M : ℕ) {v : ℕ} (r : (D → ZMod v) × vec_mod_q D m0) : O :=
  ∑ j, ((((r.1 j).val * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

def reconstruct_from_split_mod (b : Module.Basis D ℤ O) (m0 M v₁ : ℕ) {v : ℕ} (r : (D → ZMod v) × vec_mod_q D m0) : O :=
  ∑ j, (((((r.1 j).val % v₁) * (m0 * M) + (r.2 j).val : ℕ) : ℤ) • b j)

end Shift

namespace modular_arithmetic_decomposition

theorem bijective_two_way_split (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (bounding_function_computation_height_and_lattice_definitions v' : ℕ) [NeZero q] [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero v']
    (hq : q = bounding_function_computation_height_and_lattice_definitions * v') : Function.Bijective (fun x : vec_mod_q D q => (reduce_mod_n bounding_function_computation_height_and_lattice_definitions x, quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have h_coeff_bounded : 0 < bounding_function_computation_height_and_lattice_definitions := Nat.pos_of_ne_zero (NeZero.ne bounding_function_computation_height_and_lattice_definitions)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val : ℕ) : ZMod bounding_function_computation_height_and_lattice_definitions) = (((y j).val : ℕ) : ZMod bounding_function_computation_height_and_lattice_definitions) := congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / bounding_function_computation_height_and_lattice_definitions : ℕ) : ZMod v') = (((y j).val / bounding_function_computation_height_and_lattice_definitions : ℕ) : ZMod v') :=
      congrFun (congrArg Prod.snd h) j
    have e1 := zmod_eq_implies_mod_eq h1
    have e2 := zmod_eq_implies_mod_eq h2
    have hl : ∀ z : ZMod q, z.val < bounding_function_computation_height_and_lattice_definitions * v' := fun z => hq ▸ ZMod.val_lt z
    rw [Nat.mod_eq_of_lt (div_lt_of_lt_mul_modular_arithmetic_decomposition h_coeff_bounded (hl (x j))),
      Nat.mod_eq_of_lt (div_lt_of_lt_mul_modular_arithmetic_decomposition h_coeff_bounded (hl (y j)))] at e2
    exact eq_of_mod_div_eq e1 e2
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]

theorem bijective_three_way_split (D : Type) [Fintype D] [DecidableEq D] {q : ℕ} (m0 M v : ℕ) [NeZero q] [NeZero m0] [NeZero M]
    [NeZero v] (hq : q = m0 * M * v) :
    Function.Bijective (fun x : vec_mod_q D q => (middle_component_mod_M m0 M x, split_high_low m0 M v x)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have sym_implies : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => div_lt_of_lt_mul_modular_arithmetic_decomposition hm0 (Nat.mod_lt a sym_implies)
  have hc : ∀ z : ZMod q, z.val / (m0 * M) < v := fun z => div_lt_of_lt_mul_modular_arithmetic_decomposition sym_implies (hq ▸ ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((x j).val / (m0 * M) : ℕ) : ZMod v) = (((y j).val / (m0 * M) : ℕ) : ZMod v) :=
      congrFun (congrArg (fun p => p.2.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := zmod_eq_implies_mod_eq h1
    have e2 := zmod_eq_implies_mod_eq h2
    have eval_rename_sum_inr_eq_aeval_map := zmod_eq_implies_mod_eq h3
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    refine eq_of_mod_div_eq (k := m0 * M) (eq_of_mod_div_eq (k := m0) ?_ e1) e2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M), Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right m0 M)]
    exact eval_rename_sum_inr_eq_aeval_map
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow, hq]
    ring

theorem bijective_composed_three_way_split (D : Type) [Fintype D] [DecidableEq D] {q bounding_function_computation_height_and_lattice_definitions : ℕ} (m0 M v₁ v' : ℕ) [NeZero q] [NeZero bounding_function_computation_height_and_lattice_definitions]
    [NeZero m0] [NeZero M] [NeZero v₁] [NeZero v'] (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') :
    Function.Bijective (fun x : vec_mod_q D q => (middle_component_mod_M m0 M x, split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions x, quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' x)) := by
  subst hA hq
  rw [Fintype.bijective_iff_injective_and_card]
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have sym_implies : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_coeff_bounded : 0 < m0 * M * v₁ := Nat.mul_pos sym_implies (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have hb : ∀ a : ℕ, a % (m0 * M) / m0 < M := fun a => div_lt_of_lt_mul_modular_arithmetic_decomposition hm0 (Nat.mod_lt a sym_implies)
  have hc : ∀ a : ℕ, a % (m0 * M * v₁) / (m0 * M) < v₁ := fun a => div_lt_of_lt_mul_modular_arithmetic_decomposition sym_implies (Nat.mod_lt a h_coeff_bounded)
  have ht : ∀ z : ZMod (m0 * M * v₁ * v'), z.val / (m0 * M * v₁) < v' := fun z =>
    div_lt_of_lt_mul_modular_arithmetic_decomposition h_coeff_bounded (ZMod.val_lt z)
  refine ⟨fun x y h => ?_, ?_⟩
  · funext j
    apply ZMod.val_injective
    have h1 : (((x j).val % (m0 * M) / m0 : ℕ) : ZMod M) = (((y j).val % (m0 * M) / m0 : ℕ) : ZMod M) :=
      congrFun (congrArg Prod.fst h) j
    have h2 : (((((x j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
        (((((y j).val : ℕ) : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) :=
      congrFun (congrArg (fun p => p.2.1.1) h) j
    have h3 : (((x j).val : ℕ) : ZMod m0) = (((y j).val : ℕ) : ZMod m0) :=
      congrFun (congrArg (fun p => p.2.1.2) h) j
    have h4 : (((x j).val / (m0 * M * v₁) : ℕ) : ZMod v') = (((y j).val / (m0 * M * v₁) : ℕ) : ZMod v') :=
      congrFun (congrArg (fun p => p.2.2) h) j
    have e1 := zmod_eq_implies_mod_eq h1
    have e2 := zmod_eq_implies_mod_eq h2
    have eval_rename_sum_inr_eq_aeval_map := zmod_eq_implies_mod_eq h3
    have bounded_rational_projection_from_linear_map := zmod_eq_implies_mod_eq h4
    rw [Nat.mod_eq_of_lt (hb _), Nat.mod_eq_of_lt (hb _)] at e1
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (hc _), Nat.mod_eq_of_lt (hc _)] at e2
    rw [Nat.mod_eq_of_lt (ht _), Nat.mod_eq_of_lt (ht _)] at bounded_rational_projection_from_linear_map
    have moller_column_decomposition : m0 ∣ m0 * M := Nat.dvd_mul_right m0 M
    have modular_difference_expression_derivative : m0 * M ∣ m0 * M * v₁ := Nat.dvd_mul_right (m0 * M) v₁
    have bounded_height_and_index_main_implication : (x j).val % (m0 * M) = (y j).val % (m0 * M) := by
      refine eq_of_mod_div_eq (k := m0) ?_ e1
      rw [Nat.mod_mod_of_dvd _ moller_column_decomposition, Nat.mod_mod_of_dvd _ moller_column_decomposition]
      exact eval_rename_sum_inr_eq_aeval_map
    have nonzero_weight_existence_main_implication_chains_2 : (x j).val % (m0 * M * v₁) = (y j).val % (m0 * M * v₁) := by
      refine eq_of_mod_div_eq (k := m0 * M) ?_ e2
      rw [Nat.mod_mod_of_dvd _ modular_difference_expression_derivative, Nat.mod_mod_of_dvd _ modular_difference_expression_derivative]
      exact bounded_height_and_index_main_implication
    exact eq_of_mod_div_eq nonzero_weight_existence_main_implication_chains_2 bounded_rational_projection_from_linear_map
  · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
    ring

end modular_arithmetic_decomposition

section Laws
variable {D : Type} [Fintype D] [DecidableEq D] {m0 M v₁ v' bounding_function_computation_height_and_lattice_definitions q : ℕ} [NeZero m0] [NeZero M] [NeZero v₁]
  [NeZero v'] [NeZero bounding_function_computation_height_and_lattice_definitions] [NeZero q]

theorem kernel_equality_of_splits (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') :
    Setoid.ker (split_high_low m0 M (v₁ * v') : vec_mod_q D q → _) =
      Setoid.ker (fun x : vec_mod_q D q => (split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions x, quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' x)) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have sym_implies : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_coeff_bounded : 0 < m0 * M * v₁ := Nat.mul_pos sym_implies (Nat.pos_of_ne_zero (NeZero.ne v₁))
  have key : ∀ a b : ℕ, a < m0 * M * v₁ * v' → b < m0 * M * v₁ * v' →
      ((((a / (m0 * M) : ℕ) : ZMod (v₁ * v')) = ((b / (m0 * M) : ℕ) : ZMod (v₁ * v'))) ↔
      (((((a : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁) =
          (((b : ZMod (m0 * M * v₁)).val / (m0 * M) : ℕ) : ZMod v₁)) ∧
        (((a / (m0 * M * v₁) : ℕ) : ZMod v') = ((b / (m0 * M * v₁) : ℕ) : ZMod v')))) := by
    intro a b ha hb
    have hu : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) < v₁ * v' := fun c hc =>
      modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition sym_implies (lt_of_lt_of_eq hc (by ring))
    have ht : ∀ c, c < m0 * M * v₁ * v' → c / (m0 * M) / v₁ < v' := fun c hc => by
      rw [Nat.div_div_eq_div_mul]
      exact modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition h_coeff_bounded hc
    simp only [ZMod.natCast_eq_natCast_iff', ZMod.val_natCast]
    rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self, Nat.mod_mod, Nat.mod_mod,
      ← Nat.div_div_eq_div_mul a (m0 * M) v₁, ← Nat.div_div_eq_div_mul b (m0 * M) v₁,
      Nat.mod_eq_of_lt (hu a ha), Nat.mod_eq_of_lt (hu b hb), Nat.mod_eq_of_lt (ht a ha),
      Nat.mod_eq_of_lt (ht b hb)]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => modular_arithmetic_decomposition.eq_of_mod_div_eq h.1 h.2⟩
  have embed_fin_d_to_V : ∀ z : ZMod (m0 * M * v₁ * v'), z.val < m0 * M * v₁ * v' := fun z => ZMod.val_lt z
  refine Setoid.ext fun x y => ?_
  rw [Setoid.ker_def, Setoid.ker_def]
  constructor
  · intro h
    exact Prod.ext
      (Prod.ext (funext fun j => ((key _ _ (embed_fin_d_to_V (x j)) (embed_fin_d_to_V (y j))).1 (congrFun (congrArg Prod.fst h) j)).1)
        (funext fun j => congrFun (congrArg Prod.snd h) j))
      (funext fun j => ((key _ _ (embed_fin_d_to_V (x j)) (embed_fin_d_to_V (y j))).1 (congrFun (congrArg Prod.fst h) j)).2)
  · intro h
    exact Prod.ext (funext fun j => (key _ _ (embed_fin_d_to_V (x j)) (embed_fin_d_to_V (y j))).2
        ⟨congrFun (congrArg (fun p => p.1.1) h) j, congrFun (congrArg Prod.snd h) j⟩)
      (funext fun j => congrFun (congrArg (fun p => p.1.2) h) j)

theorem preserves_property_under_reduce_split (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X) :
    uniform_random_variable (shifted_pair (fun ω => reduce_mod_n bounding_function_computation_height_and_lattice_definitions (X ω)) (fun ω => quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' (X ω))) := by
  exact modular_arithmetic_decomposition.bijection_preserves_independence hX (modular_arithmetic_decomposition.bijective_two_way_split D bounding_function_computation_height_and_lattice_definitions v' hq)

theorem preserves_property_under_three_way_split (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X) :
    uniform_random_variable (shifted_pair (fun ω => middle_component_mod_M m0 M (X ω)) (fun ω => split_high_low m0 M (v₁ * v') (X ω))) := by
  exact modular_arithmetic_decomposition.bijection_preserves_independence hX (modular_arithmetic_decomposition.bijective_three_way_split D m0 M (v₁ * v') (by rw [hq, hA]; ring))

theorem decomposition_preserves_measurable_set (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X) :
    uniform_random_variable (shifted_pair (fun ω => middle_component_mod_M m0 M (X ω)) (fun ω => split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions (X ω))) := by
  have h3 := modular_arithmetic_decomposition.bijection_preserves_independence hX (modular_arithmetic_decomposition.bijective_composed_three_way_split D m0 M v₁ v' hA hq)
  exact independent_family_measure.indep_fst (modular_arithmetic_decomposition.bijection_preserves_independence h3 (Equiv.prodAssoc _ _ _).symm.bijective)

theorem triple_decomposition_preserves_measurable_set (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') {X : product_finite_type → vec_mod_q D q} (hX : uniform_random_variable X) :
    uniform_random_variable (fun ω => (middle_component_mod_M m0 M (X ω), split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions (X ω), quotient_mod_v bounding_function_computation_height_and_lattice_definitions v' (X ω))) := by
  exact modular_arithmetic_decomposition.bijection_preserves_independence hX (modular_arithmetic_decomposition.bijective_composed_three_way_split D m0 M v₁ v' hA hq)

variable {O : Type} [CommRing O]

theorem coordinate_decomposition_formula_field_valuation_galois (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b : Module.Basis D ℤ O) (x : vec_mod_q D q) :
    lift_vec_to_O b x = (m0 : O) * lift_vec_to_O b (middle_component_mod_M m0 M x) + reconstruct_from_split b m0 M (split_high_low m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have sym_implies : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold lift_vec_to_O reconstruct_from_split
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (x j).val = m0 * (middle_component_mod_M m0 M x j).val +
      (((split_high_low m0 M (v₁ * v') x).1 j).val * (m0 * M) + ((split_high_low m0 M (v₁ * v') x).2 j).val) := by
    simp only [middle_component_mod_M, split_high_low, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition hm0 (Nat.mod_lt _ sym_implies)),
      Nat.mod_eq_of_lt (modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition sym_implies (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact modular_arithmetic_decomposition.decomposition_mod_mul m0 M _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem coordinate_of_scaled_element_formula (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b : Module.Basis D ℤ O) (x : vec_mod_q D q) :
    lift_vec_to_O b (reduce_mod_n bounding_function_computation_height_and_lattice_definitions x) = (m0 : O) * lift_vec_to_O b (middle_component_mod_M m0 M x) + reconstruct_from_split_mod b m0 M v₁ (split_high_low m0 M (v₁ * v') x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have sym_implies : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  unfold lift_vec_to_O reconstruct_from_split_mod
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (reduce_mod_n (m0 * M * v₁) x j).val = m0 * (middle_component_mod_M m0 M x j).val +
      (((split_high_low m0 M (v₁ * v') x).1 j).val % v₁ * (m0 * M) + ((split_high_low m0 M (v₁ * v') x).2 j).val) := by
    simp only [reduce_mod_n, middle_component_mod_M, split_high_low, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition hm0 (Nat.mod_lt _ sym_implies)),
      Nat.mod_eq_of_lt (modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition sym_implies (lt_of_lt_of_eq (ZMod.val_lt (x j)) (by ring)))]
    exact modular_arithmetic_decomposition.triple_mod_decomposition m0 M v₁ _
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

theorem coordinate_of_scaled_element_formula_alt (hA : bounding_function_computation_height_and_lattice_definitions = m0 * M * v₁) (hq : q = bounding_function_computation_height_and_lattice_definitions * v') (b : Module.Basis D ℤ O) (x : vec_mod_q D q) :
    lift_vec_to_O b (reduce_mod_n bounding_function_computation_height_and_lattice_definitions x) = (m0 : O) * lift_vec_to_O b (middle_component_mod_M m0 M x) + reconstruct_from_split b m0 M (split_with_pre_reduce m0 M v₁ bounding_function_computation_height_and_lattice_definitions x) := by
  subst hA hq
  have hm0 : 0 < m0 := Nat.pos_of_ne_zero (NeZero.ne m0)
  have sym_implies : 0 < m0 * M := Nat.mul_pos hm0 (Nat.pos_of_ne_zero (NeZero.ne M))
  have h_coeff_bounded : 0 < m0 * M * v₁ := Nat.mul_pos sym_implies (Nat.pos_of_ne_zero (NeZero.ne v₁))
  unfold lift_vec_to_O reconstruct_from_split
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (reduce_mod_n (m0 * M * v₁) x j).val = m0 * (middle_component_mod_M m0 M x j).val +
      (((split_with_pre_reduce m0 M v₁ (m0 * M * v₁) x).1 j).val * (m0 * M) + ((split_with_pre_reduce m0 M v₁ (m0 * M * v₁) x).2 j).val) := by
    simp only [reduce_mod_n, middle_component_mod_M, split_with_pre_reduce, ZMod.val_natCast]
    rw [Nat.mod_eq_of_lt (modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition hm0 (Nat.mod_lt _ sym_implies)),
      Nat.mod_eq_of_lt (modular_arithmetic_decomposition.div_lt_of_lt_mul_modular_arithmetic_decomposition sym_implies (Nat.mod_lt _ h_coeff_bounded))]
    have h := modular_arithmetic_decomposition.decomposition_mod_mul m0 M ((x j).val % (m0 * M * v₁))
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right (m0 * M) v₁),
      Nat.mod_mod_of_dvd _ ((Nat.dvd_mul_right m0 M).mul_right v₁)] at h
    exact h
  rw [e]
  simp only [zsmul_eq_mul]
  push_cast
  ring

end Laws

section function_space_type
variable {D : Type} [Fintype D] [DecidableEq D] {ι : Type} [Fintype ι] [DecidableEq ι] {m0 v₁ q : ℕ}
  {M v' bounding_function_computation_height_and_lattice_definitions : ι → ℕ} [NeZero m0] [∀ k, NeZero (M k)] [NeZero v₁] [∀ k, NeZero (v' k)] [∀ k, NeZero (bounding_function_computation_height_and_lattice_definitions k)]
  [NeZero q]

theorem indexed_pair_decomposition_measurable (hA : ∀ k, bounding_function_computation_height_and_lattice_definitions k = m0 * M k * v₁) (hq : ∀ k, q = bounding_function_computation_height_and_lattice_definitions k * v' k) {X : ι → product_finite_type → vec_mod_q D q}
    (hX : uniform_random_variable (fun ω k => X k ω)) :
    uniform_random_variable (fun ω (k : ι) => ((reduce_mod_n (bounding_function_computation_height_and_lattice_definitions k) (X k ω), quotient_mod_v (bounding_function_computation_height_and_lattice_definitions k) (v' k) (X k ω)) :
      vec_mod_q D (bounding_function_computation_height_and_lattice_definitions k) × (D → ZMod (v' k)))) := by
  exact modular_arithmetic_decomposition.bijection_preserves_independence hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (modular_arithmetic_decomposition.bijective_two_way_split D (bounding_function_computation_height_and_lattice_definitions k) (v' k) (hq k))).bijective

theorem indexed_triple_decomposition_measurable (hA : ∀ k, bounding_function_computation_height_and_lattice_definitions k = m0 * M k * v₁) (hq : ∀ k, q = bounding_function_computation_height_and_lattice_definitions k * v' k) {X : ι → product_finite_type → vec_mod_q D q}
    (hX : uniform_random_variable (fun ω k => X k ω)) :
    uniform_random_variable (fun ω (k : ι) => ((middle_component_mod_M m0 (M k) (X k ω), split_high_low m0 (M k) (v₁ * v' k) (X k ω)) :
      vec_mod_q D (M k) × ((D → ZMod (v₁ * v' k)) × vec_mod_q D m0))) := by
  exact modular_arithmetic_decomposition.bijection_preserves_independence hX
    (Equiv.piCongrRight fun k => Equiv.ofBijective _ (modular_arithmetic_decomposition.bijective_three_way_split D m0 (M k) (v₁ * v' k) (by rw [hq k, hA k]; ring))).bijective

end function_space_type

end additive_combinatorics_sieve.Field
