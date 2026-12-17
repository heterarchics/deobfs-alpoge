module

public import Proofs.submodule_index_structure

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → product_finite_type → ZMod (p ^ n)}

def indicator_pair_gaussian_flat_zeta_2 (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q => if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem indicator_pair_zero_index (α : τ) : indicator_pair_gaussian_flat_zeta_2 n α 0 = 0 := funext fun q => by simp [indicator_pair_gaussian_flat_zeta_2]

omit [Fintype τ] in
theorem indicator_pair_succ_eq_pi_single (α : τ) (i : Fin n) : indicator_pair_gaussian_flat_zeta_2 n α (i + 1) = Pi.single (α, i) 1 := funext fun q => by
  simp [indicator_pair_gaussian_flat_zeta_2, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : measure_minkowski_constructions.minkowski_functional_axioms ζ κ κ₁ l) (hE : uniform_random_variable fun ω α => E α ω)
include h hE

theorem zeta_E_zero : ζ E 0 = 0 := by simpa using h.smul E 0 0 hE

theorem zeta_E_finite_additive {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = box_finset_sum s fun k => ζ E (a k) := by
  rw [box_finset_sum, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => exact zeta_E_zero h hE
  | cons k l ih => rw [List.map_cons, List.sum_cons, h.add E _ _ hE, ih, List.map_cons, List.foldr_cons]

theorem zeta_E_indicator_reduction (α : τ) (i : Fin n) : ζ E (indicator_pair_gaussian_flat_zeta_2 n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  refine (h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ (indicator_pair_gaussian_flat_zeta_2 n α (i + 1)) hE
    fun q hq => ite_eq_right fun e => hq ⟨(), e.1.symm⟩).trans (congrArg _ (funext fun q => ?_))
  change indicator_pair_gaussian_flat_zeta_2 n α (i + 1) (α, q.2) = _
  simp [indicator_pair_gaussian_flat_zeta_2, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

theorem zeta_E_additive_right (a b c : τ × Fin n → ℝ≥0) : inner_product_form (ζ E a) (ζ E (b + c)) = inner_product_form (ζ E a) (ζ E b) + inner_product_form (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem zeta_E_indicator_pair (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    inner_product_form (ζ E (indicator_pair_gaussian_flat_zeta_2 n α i)) (ζ E (indicator_pair_gaussian_flat_zeta_2 n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  rcases i with _ | i
  · simp [indicator_pair_zero_index, zeta_E_zero h hE]
  rcases k with _ | k
  · simp [indicator_pair_zero_index, zeta_E_zero h hE]
  rw [indicator_pair_succ_eq_pi_single α ⟨i, hi⟩, indicator_pair_succ_eq_pi_single γ ⟨k, hk⟩, h.gram E _ _ hE,
    Finset.sum_eq_single_of_mem (α, ⟨i, hi⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx],
    Finset.sum_eq_single_of_mem (γ, ⟨k, hk⟩) (Finset.mem_univ _) fun x _ hx => by simp [hx]]
  simp [measure_minkowski_constructions.inner_product_of_up_maps_formula, min_add_add_right]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta
