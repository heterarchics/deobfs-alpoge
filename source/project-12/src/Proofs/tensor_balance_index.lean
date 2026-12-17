module

public import Proofs.flat_metric_approximation

@[expose] public section

open Finset Filter Topology

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

abbrev augmented_label := Fin 2 × Bool
abbrev dense_embedding_data (g : ℕ) := Fin 2 → Fin g
abbrev joint_entropy_with_auxiliary (g : ℕ) := Fin 2 × Fin (g + 1) × Fin g
abbrev weighted_family (g : ℕ) := Fin 2 × Bool × Fin g

variable {g k : ℕ} {Q : Type}

def expand_pair_to_triple (s : dense_embedding_data g) (l : augmented_label) : joint_entropy_with_auxiliary g := (l.1, if l.2 then (s l.1).succ else (s l.1).castSucc, s l.1.rev)

def contract_triple_to_pair (e : weighted_family g) : joint_entropy_with_auxiliary g := (e.1, if e.2.1 then Fin.last g else 0, e.2.2)

def tensor_balance_indicator (Q : Type) [DecidableEq Q] (z : augmented_label → Q) : ℚ := if ∀ i, z (i, true) = z (i, false) then 1 else 0

def proportional_locus_family (g : ℕ) (Q : Type) [DecidableEq Q] (x : weighted_family g → Q) : ℚ :=
  if ∀ i j, x (i, true, j) = x (i, false, j) then 1 else 0

def tensor_product_sum [Fintype Q] [DecidableEq Q] (B : dense_embedding_data g → (augmented_label → Q) → ℚ) (x : weighted_family g → Q) : ℚ :=
  ∑ e : joint_entropy_with_auxiliary g → Q, if ∀ p, e (contract_triple_to_pair p) = x p then ∏ s, B s fun l => e (expand_pair_to_triple s l) else 0

def conv_finset_prod_bound (L : Fin 3 → (augmented_label → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (z : augmented_label → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if ∀ c, #{i | ω i = c} = τ c then ∏ i, L (ω i) fun l => z l i else 0

def lower_step_map (L : Fin 3 → (augmented_label → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : augmented_label → Fin k → Q) : ℚ :=
  ∑ ω : Fin k → Fin 3, if (∀ c, #{i | ω i = c} = τ c) ∧ (∀ i ∈ M, ω i = 0) ∧ ∀ i ∉ M, ω i = 0 → ∀ i' ∈ M, i' < i
    then ∏ i ∈ Mᶜ, L (ω i) fun l => z l i else 0

abbrev graph_size_index_function (g k : ℕ) := dense_embedding_data g → Fin 3 → Fin (k + 1)

def transport_object [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ) (τ : graph_size_index_function g k) : (weighted_family g → Fin k → Q) → ℚ :=
  tensor_product_sum fun s => conv_finset_prod_bound L k fun c => τ s c

def eval_with_bound (g k j A A' : ℕ) : Finset (Fin j → graph_size_index_function g k) :=
  {τ | (∀ i s, ∑ c, (τ i s c : ℕ) = k) ∧ ∑ i, ∑ s, (τ i s 2 : ℕ) < A ∧ ∑ i, ∑ s, (τ i s 1 : ℕ) < A'}

structure matrix_split_data [Fintype Q] [DecidableEq Q] (L : Fin 3 → (augmented_label → Q) → ℚ) (e b : ℝ) : Prop where
  sum : L 0 + L 1 + L 2 = tensor_balance_indicator Q
  even : ∀ z, ∃ n : ℤ, L 2 z = 2 * n
  small : ∑ z, |(L 1 z : ℝ)| ≤ e
  le_one : e ≤ 1
  one_le : 1 ≤ b
  first : ∑ z, |(L 0 z : ℝ)| ≤ b
  last : ∑ z, |(L 2 z : ℝ)| ≤ b

noncomputable def map_fin2_to_l2_point (s : dense_embedding_data g) : euclidean_plane := WithLp.toLp 2 fun i => -1 + (2 * (s i : ℝ) + 1) / g

noncomputable def map_edge_to_l2_point (e : joint_entropy_with_auxiliary g) : euclidean_plane :=
  WithLp.toLp 2 fun i => if i = e.1 then -1 + 2 * (e.2.1 : ℝ) / g else -1 + (2 * (e.2.2 : ℝ) + 1) / g

abbrev data_structure_valuation_approximation_graph (m : ℕ) := Fin 2 → Fin (4 * m + 1)

noncomputable def pair_to_l2_point {m : ℕ} (p : data_structure_valuation_approximation_graph m) : euclidean_plane := WithLp.toLp 2 fun i => (p i : ℝ) / m - 2

def corner_pair (m : ℕ) (a b : Bool) : data_structure_valuation_approximation_graph m := fun i => if ![a, b] i then Fin.last _ else 0

def target {m : ℕ} (α : dense_embedding_data (2 * m)) (l : augmented_label) : data_structure_valuation_approximation_graph m := fun i =>
  ⟨if i = l.1 then (if l.2 then α i + 2 * m else α i) else α i + m, by have := (α i).2; split_ifs <;> omega⟩

def inverse_index_map {m : ℕ} (e : weighted_family (2 * m)) : data_structure_valuation_approximation_graph m := fun i =>
  ⟨if i = e.1 then (if e.2.1 then 3 * m else m) else e.2.2 + m, by have := e.2.2.2; split_ifs <;> omega⟩

def stab_sup_pi {a h : ℕ} (s : dense_embedding_data (a * h)) : dense_embedding_data a := fun i => (s i).divNat

def edge_div_nat_map {a h : ℕ} (e : weighted_family (a * h)) : weighted_family a := (e.1, e.2.1, e.2.2.divNat)

def metric_lower_bound_property {m : ℕ} (d : data_structure_valuation_approximation_graph m → data_structure_valuation_approximation_graph m → ℝ) : Prop :=
  ∀ p q, (∀ a b, (p, q) ≠ (corner_pair m a b, corner_pair m (!a) (!b))) → d p q ≤ dist (pair_to_l2_point p) (pair_to_l2_point q)

def corner_pair_distance_sum {m : ℕ} (d : data_structure_valuation_approximation_graph m → data_structure_valuation_approximation_graph m → ℝ) : ℝ :=
  d (corner_pair m true true) (corner_pair m false false) + d (corner_pair m true false) (corner_pair m false true)

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
