module

public import Proofs.flat_instance_energy_weight
public import Proofs.balanced_partition_entropy
public import Proofs.indexed_extension_data

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber

open Classical in
def commutator_span (x : path_2 Nat_index_type) : Finset ℝ :=
  if h : ∃ E, eventually_constant_on_set x E then h.choose.filter fun e => ∀ E, eventually_constant_on_set x E → e ∈ E else ∅

open Classical in
def extended_state_with_energy_construction (I : Finset Nat_index_type) (j : ℕ) (x : path_2 Nat_index_type) (E : Finset ℝ) : weighted_family (evaluation_continuity_factorization I j) where
  L := Option E
  X := Option.rec (evaluation_continuity_factorization I j) fun _ => admissible_sequence_structure I j
  mul_fintype := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ e : E, z (some e) = ω.approximation_step_frobenius_approximation_convergence (x e) then 1 else 0
  d o := o.elim 0 fun e => !₂[e * eval_option_pl_u j, 0]
  wt _ _ := 0
  kronecker_delta_index := -scaled_entropy_integral x I j

def canonical_energy_state (I : Finset Nat_index_type) (j : ℕ) (x : path_2 Nat_index_type) : weighted_family (evaluation_continuity_factorization I j) := extended_state_with_energy_construction I j x (commutator_span x)

abbrev preserved_under_map_commutation_under_algebra_map : Ultrafilter ℕ := hyperfilter ℕ

def flat_limit_convergence_indexed_norm_entropy_fiber_2 (F : Flat) (r : finite_gen_and_algebraic_trivial (path_2 Nat_index_type) (path_2 Nat_index_type)) : Prop :=
  ∀ (I : Finset Nat_index_type) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type))
    (m : Matrix κ ι ℚ), (∀ k, is_valid_indexed_element I (b k).c) → (∀ i, is_valid_indexed_element I (a i).c) →
    Tendsto (fun j => (onepoint_action 1 (fun k => (canonical_energy_state I j (b k).c).up (-(b k).h))
      (fun i => (canonical_energy_state I j (a i).c).up (a i).h) m).ex F 1) preserved_under_map_commutation_under_algebra_map (𝓝 (r.N b a m))

open Classical in
def multi_index_state_construction {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) : weighted_family (∀ i, Fin (n i)) where
  L := Option (Fin q)
  X := Option.rec (∀ i, Fin (n i)) fun i => Fin (n i)
  mul_fintype := Option.rec inferInstance fun _ => inferInstance
  T ω z := if z none = ω ∧ ∀ i, z (some i) = ω i then 1 else 0
  d o := o.elim 0 fun i => !₂[ξ i * eval_option_pl_u j, 0]
  wt _ _ := 0
  kronecker_delta_index := -(eval_option_pl_u j / 2 * ∑ i, ξ i * Real.log (n i))

open Classical in
def tree_product_construction {A : Type} [Fintype A] (c : weighted_family A) (n : ℕ) (δ h : ℝ) : weighted_family A where
  L := Bool ⊕ Fin n × c.L
  X := Sum.rec (fun b => Bool.rec (Fin (n + 1)) (Fin (n + 1) → A) b) fun p => c.X p.2
  mul_fintype := Sum.rec (fun b => Bool.rec inferInstance inferInstance b) fun _ => inferInstance
  T ω z :=
    let i : Fin (n + 1) := z (.inl false)
    let top : Fin (n + 1) → A := z (.inl true)
    if top i = ω then ∏ p : Fin n, c.T (top (i.succAbove p)) fun l => z (.inr (p, l)) else 0
  d := Sum.elim (fun b => if b then !₂[0, h] else 0) fun p => c.d p.2 - !₂[0, δ]
  wt := Sum.rec (fun _ _ => 0) fun p => c.wt p.2
  kronecker_delta_index := n * c.kronecker_delta_index

def T_inequality_via_sum_indices (F : Flat) (I : Finset Nat_index_type) (x : path_2 Nat_index_type) (b ε : ℝ) (Ξ j : ℕ) : weighted_family (evaluation_continuity_factorization I j) :=
  let τ := tree_product_construction ((canonical_energy_state I j x).loc_scale (Ξ * (1 + ε))) ⌊Real.exp (Ξ ^ 2 * indexed_norm I x ^ 2 / 2 - Ξ * b) / Ξ⌋₊ 1 ε
  τ.up (-τ.modified_energy_functional F)

structure asymptotic_moment_conditions (F : Flat) (I : Finset Nat_index_type) (x : path_2 Nat_index_type) : Prop where
  one : ∀ y ≥ (0 : ℝ), Tendsto (fun j => (computable_pair_computable_function_closure_5_2 1 (weighted_family.delta_family _) (canonical_energy_state I j (truncated_shift x y))).ex F 1) preserved_under_map_commutation_under_algebra_map
    (𝓝 (Real.exp (y ^ 2 * indexed_norm I x ^ 2 / 2)))
  two : ∀ y ≥ (0 : ℝ), ∀ β, Tendsto (fun j => (onepoint_action 1 (fun _ : Unit => weighted_family.delta_family _)
      (fun o : Bool => if o then (canonical_energy_state I j (truncated_shift x y)).up β else weighted_family.delta_family _) fun _ _ => 1).ex F 1) preserved_under_map_commutation_under_algebra_map
    (𝓝 (softplus_gaussian_expectation (y * indexed_norm I x) β 0))

def subexponential_growth_iterate {D S : Type} (𝒟 : Ultrafilter D) (𝒱 : Ultrafilter S) : Ultrafilter (D × S) :=
  𝒟.bind fun m => 𝒱.map (Prod.mk m)

theorem ultrafilter_prod_eventually_iff {D S : Type} {𝒟 : Ultrafilter D} {𝒱 : Ultrafilter S} {p : D × S → Prop} :
    (∀ᶠ z in (subexponential_growth_iterate 𝒟 𝒱 : Filter (D × S)), p z) ↔ ∀ᶠ m in (𝒟 : Filter D), ∀ᶠ σ in (𝒱 : Filter S), p (m, σ) :=
  Iff.rfl

end entropy_decomposition_determinant.indexed_norm_entropy_fiber
