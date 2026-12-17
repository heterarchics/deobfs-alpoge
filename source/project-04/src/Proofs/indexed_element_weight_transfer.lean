import Proofs.height_data_rules
import Proofs.bounded_vector_construction
import Proofs.opaque_shift_composition

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace bounded_height_framework.G
open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula search_witness ultrafilter_limit_structure_reduction_valuation_roth)

section section_name_17
variable {ι : Type} (dep : ι → ℕ)

abbrev partition_block : Type := module_map_teichmuller.graded_ideal_witt_constructions.tree_node_tree_pullback_submodule dep
def partition_block.fst_2 {dep : ι → ℕ} (β : partition_block dep) : ι := β.1.1
def partition_block.snd_2 {dep : ι → ℕ} (β : partition_block dep) : ℕ := β.1.2
abbrev dimension_parameters : Type := partition_block dep × Bool

def derivation_wronskian_property_transfer {A M : Type} [SMul A M] [Add M] (y : ι → A) (E : dimension_parameters dep → M) : dimension_parameters dep → M
  | (β, false) => E (β, false) + y (partition_block.fst_2 β) • E (β, true)
  | (β, true) => E (β, true)

def wt {n : ℕ} (s t : partition_block dep → ℝ≥0) : dimension_parameters dep × Fin n → ℝ≥0 := fun q =>
  if (q.2 : ℕ) = partition_block.snd_2 q.1.1 then (if q.1.2 then t q.1.1 else s q.1.1) else 0

open Classical in
def count_in_set [Fintype ι] (T : Finset ι) : ℕ := (Finset.univ.filter fun β : partition_block dep => partition_block.fst_2 β ∈ T).card

structure step_data_transference_main (V : Type) where
  y : V
  s : partition_block dep → ℝ≥0
  t : partition_block dep → ℝ≥0
  β : ℝ

variable {dep}
def step_data_transference_main.map {V V' : Type} (f : V → V') (x : step_data_transference_main dep V) : step_data_transference_main dep V' := ⟨f x.y, x.s, x.t, x.β⟩
def step_data_transference_main.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 {V : Type} (x : step_data_transference_main dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0

def step_construction [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
    (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) (σ : ℝ) (x : step_data_transference_main dep (ι → ZMod (p ^ n))) :
    W.M.Sub Unit :=
  (ζ (derivation_wronskian_property_transfer dep x.y E) (wt dep x.s x.t)).step (x.β * σ)

def map_3 {V V' : Type} (f : V → V') : move_type ι V → move_type ι V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ

namespace ultrafilter_limit_structure_reduction_valuation_roth
variable (dep) (s : ultrafilter_limit_structure_reduction_valuation_roth) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
def atom_2 (β : partition_block dep) (α : ℝ) : step_data_transference_main dep V := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def step_indicator_diff_orthogonal_pair_lattice_steps (ω : ι → ℝ≥0) (γ : ℝ) : step_data_transference_main dep V := ⟨0, 0, fun β => ω (partition_block.fst_2 β), γ * s.N⟩
def of_target (z : V) (T : Finset ι) (θ : ℝ) : step_data_transference_main dep V :=
  ⟨z, fun β => if partition_block.fst_2 β ∈ T then 1 else 0, 0, count_in_set dep T * s.A - θ * s.N⟩
def atom_beta_pair (β : partition_block dep) : boolean_formula (step_data_transference_main dep V) := .atom (atom_2 dep β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩
def M : boolean_formula (step_data_transference_main dep V) :=
  match (Finset.univ : Finset (partition_block dep)).toList with
  | [] => .atom ⟨0, 0, 0, s.A⟩
  | β :: l => .infList (atom_beta_pair dep s β) (l.map (atom_beta_pair dep s))
def computable_with_exp_bound : boolean_formula (step_data_transference_main dep V) :=
  M dep s ⊓ .supList (.atom (step_indicator_diff_orthogonal_pair_lattice_steps dep s 1 1)) ((Finset.univ : Finset (partition_block dep)).toList.map fun β =>
    .atom (atom_2 dep β (s.A + s.ε * s.N)))
def S : move_type ι V → boolean_formula (step_data_transference_main dep V)
  | .t z T θ => (M dep s ⊓ .atom (of_target dep s z T θ)) ⊔ computable_with_exp_bound dep s
  | .c ω γ => (M dep s ⊓ .atom (step_indicator_diff_orthogonal_pair_lattice_steps dep s ω γ)) ⊔ computable_with_exp_bound dep s
end ultrafilter_limit_structure_reduction_valuation_roth
end section_name_17

section sieve_data_bundle
variable {ι : Type}

def valid_params_structure (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) (x : ι → integer_sequences) : Prop :=
  ∀ l, R.subexponential_growth_ultrafilter_limit_independence (x l) ∧ R.S_bound (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def vanishing_condition_transference_main (R : ultrafilter_growth_data) (x : ι → integer_sequences) : Prop :=
  ∀ l, R.subexponential_growth_ultrafilter_limit_independence (x l) ∧ R.S_bound (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def reduce_mod_3_and_8 (i m : ℕ) (x : ι → integer_sequences) : ι → ZMod m := fun l => (x l i : ZMod m)

variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure main_structure_transference_main (X : search_witness) (R : ultrafilter_growth_data) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : valued_complete_lattice 𝔏]
  val : step_data_transference_main dep (ι → integer_sequences) → 𝔏
  Tight : (ι → integer_sequences) → Set 𝔏
  scaled_chain_ratio_function : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, valid_params_structure R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : partition_block dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  val_in : ∀ x : step_data_transference_main dep (ι → integer_sequences), valid_params_structure R τ x.y → x.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 → val x ∈ Tight x.y
  val_in_tight_set_zero : ∀ x : step_data_transference_main dep (ι → integer_sequences), vanishing_condition_transference_main R x.y → x.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 → val x ∈ Tight 0
  tight_sup_closed : ∀ z, valid_params_structure R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  inf_closed_tight : ∀ z, valid_params_structure R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  upper_bound_sieve_tower_construction : ∀ u g S S', (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R → 0 ≤ g → scaled_chain_ratio_function u g S S' ≤ (place_type_measure_minkowski_constructions.fin u).depth R * g * valued_lattice.rel S S'
  triangle_inequality_sieve_tower_construction_2 : ∀ u g S S' S'', (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R → 0 ≤ g → scaled_chain_ratio_function u g S S'' ≤ scaled_chain_ratio_function u g S S' + scaled_chain_ratio_function u g S' S''
  sup_subadditivity_sieve_tower_construction : ∀ u g z S', (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R → 0 ≤ g → valid_params_structure R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    scaled_chain_ratio_function u g (S₁ ⊔ S₂) S' ≤ scaled_chain_ratio_function u g S₁ S' + scaled_chain_ratio_function u g S₂ S'
  inf_subadditivity : ∀ u g z S, (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R → 0 ≤ g → valid_params_structure R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    scaled_chain_ratio_function u g S (S₁ ⊓ S₂) ≤ scaled_chain_ratio_function u g S S₁ + scaled_chain_ratio_function u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R → 0 < (place_type_measure_minkowski_constructions.fin u).depth R → 2 * (place_type_measure_minkowski_constructions.fin u).depth R < τ l →
    0 ≤ g → valid_params_structure R τ z → z l = card_le_pow_self u → (∀ b, s b = if partition_block.fst_2 b = l then 1 else 0) →
    scaled_chain_ratio_function u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  valuation_pairing_sum_bound : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (place_type_measure_minkowski_constructions.fin (u f)).valid_encoding_structure_conditional_midpoint_protocol R ∧ 0 ≤ g f) → Pairwise (fun f f' => (place_type_measure_minkowski_constructions.fin (u f)).places_are_coprime R (.fin (u f'))) →
    valid_params_structure R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (partition_block.fst_2 β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (partition_block.fst_2 β), γ⟩ ≤ K →
    (∑ f, (place_type_measure_minkowski_constructions.fin (u f)).depth R * g f - γ) * valued_lattice.rel S K ≤ ∑ f, scaled_chain_ratio_function (u f) (g f) S K
  W : ∀ P : Nat.Primes, probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds P
  ζ : ∀ p : ℕ × Nat.Primes, greedy_basis_inductive (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.density_zero_filter_primes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ probabilistic_independence_bounds.uniform_random_variable fun ω α => E p α ω
  sigma_tendsto_at_top : Tendsto σ R.density_zero_filter_primes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.density_zero_filter_primes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : boolean_formula (step_data_transference_main dep (ι → integer_sequences)), x.holds_free_lattice_evaluation (fun a => valid_params_structure R τ a.y ∧ a.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) →
    x'.holds_free_lattice_evaluation (fun a => valid_params_structure R τ a.y ∧ a.nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2) →
    Tendsto (fun p : ℕ × Nat.Primes => valued_lattice.rel ((x.map (step_data_transference_main.map (reduce_mod_3_and_8 p.1 _))).eval (step_construction (ζ p) (E p) (σ p)))
      ((x'.map (step_data_transference_main.map (reduce_mod_3_and_8 p.1 _))).eval (step_construction (ζ p) (E p) (σ p)))) R.density_zero_filter_primes
      (𝓝 (valued_lattice.rel (x.eval val) (x'.eval val)))

attribute [instance] main_structure_transference_main.rk

variable {dep}
def main_structure_transference_main.eval {X : search_witness} {R : ultrafilter_growth_data} {τ : ι → ℝ≥0} (W : main_structure_transference_main dep X R τ) (s : ultrafilter_limit_structure_reduction_valuation_roth) {V : Type} (Y : V → ι → integer_sequences)
    (x : boolean_formula (move_type ι V)) : W.𝔏 :=
  (x.bind_2 fun a => ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 Y a)).eval W.val
end sieve_data_bundle

section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ}
def eval_mod_p (s : ultrafilter_limit_structure_reduction_valuation_roth) (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) (σ : ℝ) {V : Type}
    (y : V → ι → ℤ) (x : boolean_formula (move_type ι V)) : W.M.Sub Unit :=
  (x.bind_2 fun a => ultrafilter_limit_structure_reduction_valuation_roth.S dep s (map_3 (fun v l => ((y v l : ℤ) : ZMod (p ^ n))) a)).eval (step_construction ζ E σ)
def rel_distance_mod_p_transference_main_2 (s : ultrafilter_limit_structure_reduction_valuation_roth) (ζ : measure_minkowski_constructions.greedy_basis_inductive W n) (E : dimension_parameters dep → probabilistic_independence_bounds.product_finite_type → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  valued_lattice.rel ((ultrafilter_limit_structure_reduction_valuation_roth.M dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ)) ((ultrafilter_limit_structure_reduction_valuation_roth.computable_with_exp_bound dep s (V := ι → ZMod (p ^ n))).eval (step_construction ζ E σ))
end Mod

end bounded_height_framework.G
