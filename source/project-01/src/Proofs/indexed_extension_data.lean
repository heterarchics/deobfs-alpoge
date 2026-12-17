module

public import Proofs.gaussian_embedding_measures
public import Proofs.mass_distribution_step_fn

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

def truncated_shift (x : path_2 Nat_index_type) (y : ℝ) : path_2 Nat_index_type := if y ≤ 0 then path_2.zero_2 else x.loc_scale y

def is_valid_indexed_element (I : Finset Nat_index_type) (x : path_2 Nat_index_type) : Prop := x.chain_of_boxes ∧ x.is_valid_path I

def indexed_norm (I : Finset Nat_index_type) (x : path_2 Nat_index_type) : ℝ := √(path_2.step_repr_inner_product_formula I x x)

structure compatible_relation (r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)) : Prop where
  commutation_preserves_relation : r.good_shift_structure
  move : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (coordinate_function_space Nat_index_type)), (∀ k, (b k).c.chain_of_boxes) → (∀ i, (a i).c.chain_of_boxes) → is_renaming_perm g →
    r.N (Tag.map (path_2.move g) ∘ b) (Tag.map (path_2.move g) ∘ a) m = r.N b a m
  chain : ∀ (I : Finset Nat_index_type) (x : Bool → path_2 Nat_index_type), (∀ j, (x j).chain_of_boxes) → path_2.comparable_admissible_path_inner_product I (x false) (x true) →
    gaussian_embedding_chernoff r (fun j => truncated_shift (x j)) (fun j => truncated_shift (x j)) fun j j' => path_2.step_repr_inner_product_formula I (x j) (x j')
  add : ∀ (I I' : Finset Nat_index_type) (x x' : path_2 Nat_index_type), is_valid_indexed_element I x → is_valid_indexed_element I' x' → Disjoint I I' →
    gaussian_embedding_chernoff r (fun j => truncated_shift (![x, x', x.add x'] j)) (fun j => truncated_shift (![x, x', x.add x'] j))
      !![path_2.step_repr_inner_product_formula I x x, 0, path_2.step_repr_inner_product_formula I x x;
        0, path_2.step_repr_inner_product_formula I' x' x', path_2.step_repr_inner_product_formula I' x' x';
        path_2.step_repr_inner_product_formula I x x, path_2.step_repr_inner_product_formula I' x' x', path_2.step_repr_inner_product_formula I x x + path_2.step_repr_inner_product_formula I' x' x']

structure indexed_extension_data (r₀ : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)) (I : Finset Nat_index_type) : Type 1 where
  C : Type
  R : Type
  r : finite_gen_and_algebraic_trivial C R
  pc : path_2 Nat_index_type → C
  pr : path_2 Nat_index_type → R
  coeff_map_sum : path_2 Nat_index_type → ℝ → C
  sτ : path_2 Nat_index_type → ℝ → R
  commutation_preserves_relation : r.good_shift_structure
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type))
    (m : Matrix κ ι ℚ), (∀ k, is_valid_indexed_element I (b k).c) → (∀ i, is_valid_indexed_element I (a i).c) →
    r.N (Tag.map pr ∘ b) (Tag.map pc ∘ a) m = r₀.N b a m
  source : ∀ x b, is_valid_indexed_element I x → 0 < indexed_norm I x →
    dual_pairing_condition_indexed_norm_entropy_fiber r (pc path_2.zero_2) (fun y => pr (truncated_shift x y)) (indexed_norm I x) b (coeff_map_sum x b)
  target : ∀ x b, is_valid_indexed_element I x → 0 < indexed_norm I x →
    primal_pairing_condition r (pr path_2.zero_2) (fun y => pc (truncated_shift x y)) (indexed_norm I x) b (sτ x b)
  valid_c_implies_N_property : ∀ {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ] (a : ι → C) (v : Matrix ρ ι ℚ) (c : ℝ), 0 ≤ c →
    (∀ i, a i = pc path_2.zero_2 ∨ ∃ x b, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ a i = coeff_map_sum x b) →
    (r.N (fun _ : ρ => ⟨pr path_2.zero_2, 0⟩) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : ρ => ⟨pc path_2.zero_2, 0⟩)
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun _ : ρ => ⟨pr path_2.zero_2, 0⟩) (fun i => ⟨a i, 0⟩) v + Fintype.card ρ
  valid_r_implies_N_property : ∀ {κ ρ : Type} [Fintype κ] [Fintype ρ] [DecidableEq ρ] (b : κ → R) (v : Matrix κ ρ ℚ) (c : ℝ), 0 ≤ c →
    (∀ k, b k = pr path_2.zero_2 ∨ ∃ x β, is_valid_indexed_element I x ∧ 0 < indexed_norm I x ∧ b k = sτ x β) →
    (r.N (Sum.elim (fun k => ⟨b k, -c⟩) fun _ : ρ => ⟨pr path_2.zero_2, 0⟩) (fun _ : ρ => ⟨pc path_2.zero_2, 0⟩)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (fun k => ⟨b k, 0⟩) (fun _ : ρ => ⟨pc path_2.zero_2, 0⟩) v + Fintype.card ρ

structure product_extension_data (r₀ : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)) (I I' : Finset Nat_index_type) : Type 1 where
  A : indexed_extension_data r₀ I
  B : indexed_extension_data r₀ I'
  r : finite_gen_and_algebraic_trivial (A.C × B.C) (A.R × B.R)
  commutation_preserves_relation : r.good_shift_structure
  mul : ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag A.R) (a : ι → Tag A.C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag B.R) (a' : ι' → Tag B.C) (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = A.r.N b a m * B.r.N b' a' m'
  agree : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type × path_2 Nat_index_type))
    (a : ι → Tag (path_2 Nat_index_type × path_2 Nat_index_type)) (m : Matrix κ ι ℚ), (∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2) →
    (∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2) →
    r.N (Tag.map (Prod.map A.pr B.pr) ∘ b) (Tag.map (Prod.map A.pc B.pc) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m
  pair_with_basepoint_left : ∀ x b u', is_valid_indexed_element I x → 0 < indexed_norm I x → r.rmk_monotone_in_element (A.coeff_map_sum x b, u') (A.pc path_2.zero_2, u')
  pair_with_basepoint_right : ∀ x b u, is_valid_indexed_element I' x → 0 < indexed_norm I' x → r.rmk_monotone_in_element (u, B.coeff_map_sum x b) (u, B.pc path_2.zero_2)
  pair_with_basepoint_left_R : ∀ x b τ', is_valid_indexed_element I x → 0 < indexed_norm I x → r.monotone_in_tau (A.sτ x b, τ') (A.pr path_2.zero_2, τ')
  pair_with_basepoint_right_R : ∀ x b τ, is_valid_indexed_element I' x → 0 < indexed_norm I' x → r.monotone_in_tau (τ, B.sτ x b) (τ, B.pr path_2.zero_2)

abbrev sub_shifted_pair {r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} (ρ : relation_data_indexed_norm_entropy_fiber r) (x : path_2 Nat_index_type) (c b : ℝ) : ρ.Sub Unit :=
  ρ.step_indicator_diff_orthogonal_pair_lattice_steps ⟨path_2.zero_2, 0⟩ (truncated_shift x) c b

structure step_readability_data {r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)} (ρ : relation_data_indexed_norm_entropy_fiber r) where
  W : algebraic_cocycle_data ρ.M (ρ.U ⟨path_2.zero_2, 0⟩ ⊔ ρ.K ⟨path_2.zero_2, 0⟩) (ρ.K ⟨path_2.zero_2, 0⟩)
  F : path_2 Nat_index_type → W.N.F
  step : ∀ x, x.chain_of_boxes → ∀ b, (F x).step b = W.read Unit (sub_shifted_pair ρ x 0 b)

def norm_eval_with_scaling (r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)) {ρ κ : Type} [Fintype ρ] [Fintype κ] (s : graded_system Nat_index_type ρ κ) (a : ℝ) : ℝ :=
  r.N (fun _ : ρ => ⟨path_2.zero_2, 0⟩) (fun i => ⟨truncated_shift (s.x i) a, a * s.β i⟩) (s.v.map (↑))

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
