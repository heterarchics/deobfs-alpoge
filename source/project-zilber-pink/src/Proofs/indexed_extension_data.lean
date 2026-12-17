module

public import Proofs.euclidean_realization_pairing
public import Proofs.mass_distribution_step_fn

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

def supported_smul (x : path_x Nat_index_type) (y : ℝ) : path_x Nat_index_type := if y ≤ 0 then path_x.integrable_zero_2 else x.scaling y

def is_valid_indexed_element (I : Finset Nat_index_type) (x : path_x Nat_index_type) : Prop := x.chain_of_boxes ∧ x.is_valid_path I

def indexed_norm (I : Finset Nat_index_type) (x : path_x Nat_index_type) : ℝ := √(path_x.pairing_formula_via_coefficients I x x)

structure compatible_relation (r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)) : Prop where
  integral_scaling_preserves_relation : r.good_shift_structure
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (coordinate_function_space Nat_index_type)), (∀ k, (b k).c.chain_of_boxes) → (∀ i, (a i).c.chain_of_boxes) → is_renaming_perm g →
    r.N (Tag.map (path_x.move g) ∘ b) (Tag.map (path_x.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset Nat_index_type) (x : Bool → path_x Nat_index_type), (∀ j, (x j).chain_of_boxes) → path_x.comparable_admissible_path_inner_product I (x false) (x true) →
    gaussian_embedding_chernoff r (fun j => supported_smul (x j)) (fun j => supported_smul (x j)) fun j j' => path_x.pairing_formula_via_coefficients I (x j) (x j')
  add : ∀ (I I' : Finset Nat_index_type) (x x' : path_x Nat_index_type), is_valid_indexed_element I x → is_valid_indexed_element I' x' → Disjoint I I' →
    gaussian_embedding_chernoff r (fun j => supported_smul (![x, x', x.add x'] j)) (fun j => supported_smul (![x, x', x.add x'] j))
      !![path_x.pairing_formula_via_coefficients I x x, 0, path_x.pairing_formula_via_coefficients I x x;
        0, path_x.pairing_formula_via_coefficients I' x' x', path_x.pairing_formula_via_coefficients I' x' x';
        path_x.pairing_formula_via_coefficients I x x, path_x.pairing_formula_via_coefficients I' x' x', path_x.pairing_formula_via_coefficients I x x + path_x.pairing_formula_via_coefficients I' x' x']

structure indexed_extension_data (r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)) (I : Finset Nat_index_type) : Type 1 where
  C : Type
  R : Type
  r : finite_generation_bound C R
  pc : path_x Nat_index_type → C
  pr : path_x Nat_index_type → R
  trace_zero_sl2_subalgebra : path_x Nat_index_type → ℝ → C
  sτ : path_x Nat_index_type → ℝ → R
  integral_scaling_preserves_relation : r.good_shift_structure
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_x Nat_index_type)) (a : ι → Tag (path_x Nat_index_type))
    (m : Matrix κ ι ℚ), (∀ k, is_valid_indexed_element I (b k).c) → (∀ i, is_valid_indexed_element I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, is_valid_indexed_element I x → 0 < indexed_norm I x →
    dual_pairing_condition_indexed_norm_entropy_fiber r (pc path_x.integrable_zero_2) (fun y => pr (supported_smul x y)) (indexed_norm I x) b (trace_zero_sl2_subalgebra x b)
  target : ∀ x b, is_valid_indexed_element I x → 0 < indexed_norm I x →
    primal_pairing_condition r (pr path_x.integrable_zero_2) (fun y => pc (supported_smul x y)) (indexed_norm I x) b (sτ x b)
  column_norm_nonneg : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c : ℝ), 0 ≤ c →
    (∀ i, a i = pc path_x.integrable_zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ a i = trace_zero_sl2_subalgebra x b) →
    (r.N (fun _ : ρ => ⟨pr path_x.integrable_zero_2, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc path_x.integrable_zero_2, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr path_x.integrable_zero_2, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ
  row_norm_nonneg : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c : ℝ), 0 ≤ c →
    (∀ k, b k = pr path_x.integrable_zero_2 ∨ ∃ x β, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr path_x.integrable_zero_2, 0⟩) (fun _ : ρ => ⟨pc path_x.integrable_zero_2, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc path_x.integrable_zero_2, 0⟩) v + Fintype.card ρ

structure product_extension_data (r₀ : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)) (I I' : Finset Nat_index_type) : Type 1 where
  A : indexed_extension_data r₀ I
  B : indexed_extension_data r₀ I'
  r : finite_generation_bound (A.C × B.C) (A.R × B.R)
  integral_scaling_preserves_relation : r.good_shift_structure
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_x Nat_index_type × path_x Nat_index_type))
    (a : ι → Tag (path_x Nat_index_type × path_x Nat_index_type)) (m : Matrix κ ι ℚ), (∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2) →
    (∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  pair_membership_transfer_submodule_rank_relation : ∀ x b u', is_valid_indexed_element I x → 0 < indexed_norm I x → r.column_monotone_in_tag (A.trace_zero_sl2_subalgebra x b, u') (A.pc path_x.integrable_zero_2, u')
  pair_with_fixed_second_component_in_relation : ∀ x b u, is_valid_indexed_element I' x → 0 < indexed_norm I' x → r.column_monotone_in_tag (u, B.trace_zero_sl2_subalgebra x b) (u, B.pc path_x.integrable_zero_2)
  relation_eval_first_component : ∀ x b τ', is_valid_indexed_element I x → 0 < indexed_norm I x → r.row_monotone_in_tag (A.sτ x b, τ') (A.pr path_x.integrable_zero_2, τ')
  relation_eval_second_component : ∀ x b τ, is_valid_indexed_element I' x → 0 < indexed_norm I' x → r.row_monotone_in_tag (τ, B.sτ x b) (τ, B.pr path_x.integrable_zero_2)

abbrev sub_shifted_pair {r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (ρ : relation_data_indexed_norm_entropy_fiber r) (x : path_x Nat_index_type) (c b : ℝ) : ρ.Sub Unit :=
  ρ.predicate_monotone_in_radius_v2 ⟨path_x.integrable_zero_2, 0⟩ (supported_smul x) c b

structure step_readability_data {r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)} (ρ : relation_data_indexed_norm_entropy_fiber r) where
  W : algebraic_cocycle_data ρ.M (ρ.U ⟨path_x.integrable_zero_2, 0⟩ ⊔ ρ.K ⟨path_x.integrable_zero_2, 0⟩) (ρ.K ⟨path_x.integrable_zero_2, 0⟩)
  F : path_x Nat_index_type → W.N.F
  step : ∀ x, x.chain_of_boxes → ∀ b, (F x).step b = W.read Unit (sub_shifted_pair ρ x 0 b)

def norm_eval_with_scaling (r : finite_generation_bound (path_x Nat_index_type) (path_x Nat_index_type)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : zeta_measure_structure Nat_index_type ρ κ) (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨path_x.integrable_zero_2, 0⟩) (fun i => ⟨supported_smul (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
