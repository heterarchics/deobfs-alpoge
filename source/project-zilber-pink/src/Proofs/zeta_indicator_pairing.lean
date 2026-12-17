module

public import Proofs.submodule_index_structure

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta
open normed_smul_metric_space entropy_decomposition_determinant.probabilistic_independence_bounds
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : measure_minkowski_constructions.greedy_basis_inductive W n} {κ κ₁ : ℝ}
  {l : ℝ≥0} {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → saturation_set → ZMod (p ^ n)}

def z_in_valuation_subring (n : ℕ) (α : τ) (i : ℕ) : τ × Fin n → ℝ≥0 := fun q =>
  if q.1 = α ∧ (q.2 : ℕ) + 1 = i then 1 else 0

omit [Fintype τ] in
theorem indicator_at_zero_is_zero_gaussian_flat_zeta (α : τ) : z_in_valuation_subring n α 0 = 0 := by
  funext q
  simp [z_in_valuation_subring]

omit [Fintype τ] in
theorem indicator_succ_is_single (α : τ) (i : Fin n) : z_in_valuation_subring n α (i + 1) = Pi.single (α, i) 1 := by
  funext q
  simp [z_in_valuation_subring, Pi.single_apply, Prod.ext_iff, Fin.ext_iff]

variable (h : measure_minkowski_constructions.minkowski_functional_axioms ζ κ κ₁ l) (hE : proper_analytic_action_data fun ω α => E α ω)
include h hE

theorem zeta_at_zero : ζ E 0 = 0 := by
  simpa using h.smul E 0 0 hE

theorem zeta_additive_over_finset {J : Type} (s : Finset J) (a : J → τ × Fin n → ℝ≥0) :
    ζ E (∑ k ∈ s, a k) = span_of_finset_pairwise s fun k => ζ E (a k) := by
  rw [span_of_finset_pairwise, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simpa using zeta_at_zero h hE
  | cons k l ih => simp [h.add E _ _ hE, ih]

theorem zeta_indicator_reduction (α : τ) (i : Fin n) :
    ζ E (z_in_valuation_subring n α (i + 1)) = ζ (fun _ : Unit => E α) (Pi.single ((), i) 1) := by
  rw [indicator_succ_is_single, h.sub E (⟨fun _ => α, fun _ _ _ => rfl⟩ : Unit ↪ τ) _ hE fun q hq => ?_]
  · congr 1
    funext q
    simp [Pi.single_apply, Prod.ext_iff]
    exact if_congr (and_iff_right rfl) rfl rfl
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hq ⟨(), rfl⟩

theorem pairing_additive_in_second_arg_gaussian_flat_zeta (a b c : τ × Fin n → ℝ≥0) :
    fin_sum_inclusion (ζ E a) (ζ E (b + c)) = fin_sum_inclusion (ζ E a) (ζ E b) + fin_sum_inclusion (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem pairing_of_indicators_formula (α γ : τ) {i k : ℕ} (hi : i ≤ n) (hk : k ≤ n) :
    fin_sum_inclusion (ζ E (z_in_valuation_subring n α i)) (ζ E (z_in_valuation_subring n γ k)) = if α = γ then (min i k : ℕ) * κ else 0 := by
  obtain _ | i := i
  · simp [indicator_at_zero_is_zero_gaussian_flat_zeta, zeta_at_zero h hE]
  obtain _ | k := k
  · simp [indicator_at_zero_is_zero_gaussian_flat_zeta, zeta_at_zero h hE]
  rw [show z_in_valuation_subring n α (i + 1) = _ from indicator_succ_is_single α ⟨i, hi⟩,
    show z_in_valuation_subring n γ (k + 1) = _ from indicator_succ_is_single γ ⟨k, hk⟩, h.gram E _ _ hE,
    Fintype.sum_eq_single (α, ⟨i, hi⟩) fun x hx => by simp [hx],
    Fintype.sum_eq_single (γ, ⟨k, hk⟩) fun y hy => by simp [hy]]
  simp [measure_minkowski_constructions.inner_product_of_Z_up, min_add_add_right]

end entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.gaussian_flat_zeta
