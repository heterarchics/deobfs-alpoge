module

public import Proofs.minkowski_frobenius_defs

@[expose] public section

open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
open normed_smul_metric_space

def only {σ : Type} (α : σ) : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
@[simp] theorem unit_embedding_const_apply {σ : Type} (α : σ) (u : Unit) : only α u = α := rfl

theorem iterated_sum_expansion (σ : Type) [DecidableEq σ] (n : ℕ) (κ : ℝ) (x y : σ × Fin n) :
    inner_product_of_Z_up σ n κ x y = inner_product_of_Z_up σ n 1 x y * κ := by
  unfold inner_product_of_Z_up
  by_cases hxy : x = y <;> simp [hxy]

theorem equidistributed_constant_extension {Γ : Type} [Fintype Γ] {E : Unit → saturation_set → Γ} (h : proper_analytic_action_data fun ω α => E α ω) : proper_analytic_action_data (E ()) := by
  have h' := probabilistic_independence_bounds.indep_pi_iff.1 h
  exact h'.1 ()

theorem projection_triangle_inequality_zeta_function_truncation {L : Type*} [valued_complete_lattice L] (x y : step_function_structure_entropy_decomposition_determinant L) (A : ℝ≥0) :
    dist x (x.is_rat_trunc A) ≤ 2 * dist x y + dist y (y.is_rat_trunc A) := by
  have hlip : dist (x.is_rat_trunc A) (y.is_rat_trunc A) ≤ dist x y := by
    simpa using (step_function_structure_entropy_decomposition_determinant.clamp_operator_lipschitz A).dist_le_mul x y
  have t1 := dist_triangle x y (x.is_rat_trunc A)
  have t2 := dist_triangle y (y.is_rat_trunc A) (x.is_rat_trunc A)
  rw [dist_comm (y.is_rat_trunc A) (x.is_rat_trunc A)] at t2
  linarith

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}
  (h : minkowski_functional_axioms ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → ZMod (p ^ n)}
  (hE : proper_analytic_action_data fun ω α => E α ω)
include h hE

theorem zeta_at_zero : ζ E 0 = 0 := by
  have hs := h.smul E 0 0 hE
  rw [zero_smul] at hs
  rw [hs, normed_smul_metric_space.zero_smul']

theorem xi_zeta_conversion (q : σ × Fin n) (t : ℝ≥0) :
    ζ E (Pi.single q t) = ζ (E ∘ only q.1) (Pi.single ((), q.2) t) := by
  have hoff : ∀ r : σ × Fin n, r.1 ∉ Set.range (only q.1) → (Pi.single q t : σ × Fin n → ℝ≥0) r = 0 := by
    intro r hr
    apply Pi.single_eq_of_ne
    rintro rfl
    exact hr ⟨(), rfl⟩
  rw [h.sub E (only q.1) _ hE hoff]
  congr 1
  ext ⟨u, j⟩
  simp [Pi.single_apply, Prod.ext_iff]

theorem dist_bound_via_scaled_average (a : σ × Fin n → ℝ≥0) {c : ℝ} {A t : ℝ≥0} (hA : 0 < A) (ht : 0 < t)
    (hc : normed_smul_metric_space.p_adic_norm_formula (ζ E a) ≤ c * t) : dist (ζ E a) ((ζ E a).is_rat_trunc (A * t)) ≤ 2 * c ^ 2 / A * t := by
  have htail := h.tail E a (A * t) hE
  have h4 : normed_smul_metric_space.p_adic_norm_formula (ζ E a) ^ 4 ≤ (c * t) ^ 4 := pow_le_pow_left₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) hc 4
  have hsq : (A * t : ℝ≥0) * dist (ζ E a) ((ζ E a).is_rat_trunc (A * t)) ≤ 2 * (c * t) ^ 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg ((c * t) ^ 2)]
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  push_cast at hsq
  rw [div_mul_eq_mul_div, le_div_iff₀ hA']
  nlinarith

end entropy_decomposition_determinant.measure_minkowski_constructions.zeta_function_truncation
