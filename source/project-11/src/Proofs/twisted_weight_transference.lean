import Proofs.height_data_and_rules
import Proofs.bounded_vector_construction
import Proofs.opaque_shift_composition

open Filter Topology
open scoped NNReal
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula search_witness scale_params)

section section_name_12
variable {ι : Type} (dep : ι → ℕ)

abbrev partition_block : Type := module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep

def partition_block.fst_2 {dep : ι → ℕ} (β : partition_block dep) : ι := β.1.1

def partition_block.snd_2 {dep : ι → ℕ} (β : partition_block dep) : ℕ := β.1.2

abbrev is_norm_on_R2 : Type := partition_block dep × Bool

def step_update {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : is_norm_on_R2 dep → M) : is_norm_on_R2 dep → M
  | (β, false) => E (β, false) + y (partition_block.fst_2 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : partition_block dep → ℝ≥0) : is_norm_on_R2 dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = partition_block.snd_2 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def count_in_set [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : partition_block dep => partition_block.fst_2 β ∈ T).card

structure step_data_module_map_teichmuller (V : Type) where
  y : V
  s : partition_block dep → ℝ≥0
  t : partition_block dep → ℝ≥0
  β : ℝ

variable {dep}

def step_data_module_map_teichmuller.map {V V' : Type} (f : V → V') (x : step_data_module_map_teichmuller dep V) : step_data_module_map_teichmuller dep V' := ⟨f x.y, x.s, x.t, x.β⟩

def eval_step_bound [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p}
    {n : ℕ} (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (E : is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) (σ : ℝ)
    (x : step_data_module_map_teichmuller dep (ι → ZMod (p ^ n))) : W.M.Sub Unit :=
  (ζ (step_update dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def map_3 {V V' : Type} (f : V → V') : move_type ι V → move_type ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace scale_params
variable (dep) (s : scale_params) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]

def atom_2 (β : partition_block dep) (α : ℝ) : step_data_module_map_teichmuller dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩

def step_indicator_diff_orthogonal_pair_lattice_steps (ω : ι → ℝ≥0) (γ : ℝ) : step_data_module_map_teichmuller dep V := ⟨0, 0, fun β => ω (partition_block.fst_2 β), γ * s.N⟩

def of_target (z : V) (T : Finset ι) (θ : ℝ) : step_data_module_map_teichmuller dep V :=
  ⟨z, fun β => if partition_block.fst_2 β ∈ T then 1 else 0, 0, count_in_set dep T * s.A - θ * s.N⟩

def atom_meet (β : partition_block dep) : boolean_formula (step_data_module_map_teichmuller dep V) := .atom (atom_2 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩

def M : boolean_formula (step_data_module_map_teichmuller dep V) :=
  match (Finset.univ : Finset (partition_block dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .infList (atom_meet dep s β) (l.map (atom_meet dep s))

def computable_with_exp_bound : boolean_formula (step_data_module_map_teichmuller dep V) :=
  M dep s ⊓ .supList (.atom (step_indicator_diff_orthogonal_pair_lattice_steps dep s 1 1)) ((Finset.univ : Finset (partition_block dep)).toList.map fun β =>
    .atom (atom_2 dep β (s.A + s.ε * s.N)))

def S : move_type ι V → boolean_formula (step_data_module_map_teichmuller dep V)
  | .t z T θ => (M dep s ⊓ .atom (of_target dep s z T θ)) ⊔ computable_with_exp_bound dep s
  | .c ω γ => (M dep s ⊓ .atom (step_indicator_diff_orthogonal_pair_lattice_steps dep s ω γ)) ⊔ computable_with_exp_bound dep s

end scale_params

end section_name_12

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}

def eval_measure_bound (s : scale_params) (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (E : is_norm_on_R2 dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) (σ : ℝ)
    {V : Type} (y : V → ι → ℤ) (x : boolean_formula (move_type ι V)) : W.M.Sub Unit :=
  (x.bind_2 fun a => scale_params.S dep s (map_3 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval
    (eval_step_bound ζ E σ)

end Mod

end bounded_height_framework.G
