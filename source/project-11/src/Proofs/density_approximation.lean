import Proofs.translation_data_existence
import Proofs.entropy_modular_bounds

open scoped NNReal BigOperators

noncomputable section

namespace multivariate_polynomial_homogeneous.density_approximation_sieve

open entropy_decomposition_determinant entropy_decomposition_determinant.measure_minkowski_constructions normed_smul_metric_space multivariate_polynomial_homogeneous.lattice_approximation

private theorem update_preserves_linear_independence_density_approximation_sieve {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ} {σ : Type} [Fintype σ]
    [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) {α γ : σ}
    (kernel_nonzero : α ≠ γ) {b : ZMod (p ^ n)} (hb : IsUnit b) (c : ZMod (p ^ n)) :
    uniform_random_variable fun ω δ => Function.update E α (fun ω => b * E α ω + c * E γ ω) δ ω := by
  convert hE.comp (probabilistic_independence_bounds.surj_hom_preserves_independence (entropy_asymptotic_bounds.update_add_monoid_hom α γ b c)
    (entropy_asymptotic_bounds.update_hom_surjective kernel_nonzero hb c)) using 1
  funext ω δ
  by_cases hδ : δ = α
  · subst hδ
    simp [entropy_asymptotic_bounds.update_add_monoid_hom]
  · simp [entropy_asymptotic_bounds.update_add_monoid_hom, hδ]

def main_approximation_statement_density_approximation_sieve : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : probabilistic_independence_bounds.alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (ζ : greedy_basis_inductive W n) (κ κ₁ : ℝ)
      (l : ℝ≥0)
    {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) (k : ℕ) (e e₀ b : ℝ)
    (E : σ → product_finite_type → ZMod (p ^ n)) (N : Fin k → ℤ) (s₁ s₂ : ℤ) (u : Fin k → W.M.F) (x : W.M.F),
    minkowski_functional_axioms ζ κ κ₁ l → explicit_root_height_bound ζ κ α γ a k e → 0 < n → α ≠ γ → 0 < k → uniform_random_variable (fun ω α => E α ω) →
    Function.Injective (fun v => (N v : ZMod p)) → ¬ (p : ℤ) ∣ s₂ →
    (∀ v, dist (u v)
        (ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a) ≤ e₀) →
    dist x (mackey_prime_characteristic (K := AlgebraicClosure (ZMod p)) p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u
        (embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / s₂))) ≤ b →
    let true_side_finset := Function.update E α fun ω => (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω
    let r := norm_from_origin (ζ E a)
    let δ := k * e₀ + b
    let μ := top_val n κ (fun j => a (α, j)) - top_val n κ (fun j => a (γ, j)) + e
    k * r ^ 2 - μ - δ * r ≤ inner_product_form x (ζ true_side_finset a) ∧ dist ((k : ℝ≥0)⁻¹ • x) (ζ true_side_finset a) ≤ δ / k + √(2 * μ / k) ∧
      norm_from_origin x ≤ k * r + δ

theorem main_approximation_theorem_density_approximation_sieve : main_approximation_statement_density_approximation_sieve := by
  intro p _ _ W n ζ κ κ₁ l σ _ _ α γ a k e e₀ b E N s₁ s₂ u x hζ hcb hn kernel_nonzero hk hE hN hs₂ hu hx
  dsimp only
  have h_s2_ne_zero : ((s₂ : ℤ) : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hunit : IsUnit ((s₂ : ℤ) : ZMod (p ^ n)) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Nat.cast_pow]
    exact ((Nat.prime_iff_prime_int.1 Fact.out).coprime_iff_not_dvd.2 hs₂).pow_left
  have bound := hcb E (fun v => (N v : ZMod (p ^ n))) (s₂ : ZMod (p ^ n)) (s₁ : ZMod (p ^ n))
    ((s₁ : ZMod p) / s₂) hE (by simpa only [shear_update_and_product_bounds.zmod_reduction_compatible hn] using hN) hunit
    (by rw [shear_update_and_product_bounds.zmod_reduction_compatible hn, shear_update_and_product_bounds.zmod_reduction_compatible hn, div_mul_cancel₀ _ h_s2_ne_zero])
  simp only [shear_update_and_product_bounds.zmod_reduction_compatible hn] at bound
  have hu_prop : ∀ v, uniform_random_variable fun ω δ =>
      Function.update E α (fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) δ ω := fun v => by
    simpa only [one_mul] using update_preserves_linear_independence_density_approximation_sieve hE kernel_nonzero isUnit_one (N v : ZMod (p ^ n))
  have h_red := shear_update_and_product_bounds.eval_eq_of_equiv hζ (update_preserves_linear_independence_density_approximation_sieve hE kernel_nonzero hunit (s₁ : ZMod (p ^ n))) hE a
  set z : Fin k → W.M.F := fun v =>
    ζ (Function.update E α fun ω => E α ω + (N v : ZMod (p ^ n)) * E γ ω) a
  set s := embed_zmod_to_algebraic_closure ((s₁ : ZMod p) / (s₂ : ZMod p))
  set h := mackey_prime_characteristic (K := AlgebraicClosure (ZMod p)) p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) z s
  have hinj : Function.Injective fun v => embed_zmod_to_algebraic_closure (N v : ZMod p) :=
    shear_update_and_product_bounds.zmod_to_algebraic_closure_injective.comp hN
  have h_norm_bound_11 : norm_from_origin h ≤ k * norm_from_origin (ζ E a) := (dist_and_weight_bound W.mass p hinj z z s).2.trans_eq <| by
    simp [z, shear_update_and_product_bounds.eval_eq_of_equiv hζ (hu_prop _) hE a]
  have hsum : ∑ v, dist (u v) (z v) ≤ k * e₀ :=
    (Finset.sum_le_sum fun v _ => hu v).trans_eq (by simp)
  have box_extension_bound : dist x h ≤ k * e₀ + b := by
    linarith [(dist_and_weight_bound W.mass p hinj u z s).1,
      dist_triangle x (mackey_prime_characteristic (K := AlgebraicClosure (ZMod p)) p (fun v => embed_zmod_to_algebraic_closure (N v : ZMod p)) u s) h]
  have hip : k * norm_from_origin (ζ E a) ^ 2 - (top_val n κ (fun j => a (α, j)) - top_val n κ (fun j => a (γ, j)) + e)
      ≤ inner_product_form h (ζ (Function.update E α fun ω =>
        (s₂ : ZMod (p ^ n)) * E α ω + (s₁ : ZMod (p ^ n)) * E γ ω) a) := by
    linarith
  have h_separation_2 := shear_update_and_product_bounds.metric_energy_inequality hk h_norm_bound_11 h_red hip box_extension_bound
  refine ⟨h_separation_2.1, h_separation_2.2, ?_⟩
  have hx₀ : norm_from_origin x = dist x 0 := rfl
  have hh₀ : norm_from_origin h = dist h 0 := rfl
  linarith [dist_triangle x h 0]

end multivariate_polynomial_homogeneous.density_approximation_sieve
