module

public import Proofs.minkowski_frobenius_defs

@[expose] public section

open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
open normed_smul_metric_space

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem unit_embedding_const_apply {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem scaling_zeta_function_truncation (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    inner_product_of_up_maps_formula σ n κ x y = inner_product_of_up_maps_formula σ n 1 x y * κ := by
  simp only [inner_product_of_up_maps_formula]
  split_ifs <;> simp

theorem indep_fun_unit {Γ : Type} [Fintype Γ] {E : Unit → product_finite_type → Γ} (h : uniform_random_variable fun ω α => E α ω) : uniform_random_variable (E ()) :=
  (probabilistic_independence_bounds.indep_pi_family_iff.1 h).1 ()

theorem dist_truncation_bound_zeta_function_truncation {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) :
    dist x (x.is_unit_dilation A) ≤ 2 * dist x y + dist y (y.is_unit_dilation A) := by
  have short := (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz A).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, dist_comm y x] at short
  linarith [dist_triangle4 x y (y.is_unit_dilation A) (x.is_unit_dilation A)]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : minkowski_functional_axioms ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)}
  (hE : uniform_random_variable fun ω α => E α ω)
include h hE

theorem zeta_E_zero : ζ E 0 = 0 := by
  rw [← zero_smul ℝ≥0 (0 : σ × Fin n → ℝ≥0), h.smul E 0 0 hE, normed_smul_metric_space.zero_smul']

theorem zeta_single_decompose (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have off : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 :=
    fun r hr => by rw [Pi.single_eq_of_ne fun e => hr ⟨(), congrArg Prod.fst e.symm⟩]
  rw [h.sub E (only q.1) _ hE off]
  congr 1
  funext r
  simp [Pi.single_apply, Prod.ext_iff]

theorem zeta_truncation_bound (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : normed_smul_metric_space.norm_from_origin (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).is_unit_dilation (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have tail := h.tail E a (A * t) hE
  have pow_le_pow_x := pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_2 _) hc 4
  have root : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).is_unit_dilation (A * t)) ≤ 2 * (c * t) ^ 2 :=
    le_of_sq_le_sq (by nlinarith [sq_nonneg ((c * t) ^ 2)]) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hA)]
  refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < t by exact_mod_cast ht)
  push_cast at root
  linarith

end entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
