module
public import Proofs.valuation_height_bound_2
public import Proofs.dual_basis_log_derivative

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
open Module MvPolynomial height_and_valuation_bounds

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : gluing_data_structure_derivation_height_main ρ}
  {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def indicator_one {n g : ℕ} (s : Fin n → Fin g) (j : Fin n) (a : Fin g) : k := if a = s j then 1 else 0

theorem indicator_dual_orthogonality {n g : ℕ} (s : Fin n → Fin g) (e : Fin n → Fin g → k)
    (he : ∀ i j, e i (s j) = if i = j then 1 else 0) (j m : Fin n) :
    ∑ a, indicator_one s j a * e m a = if j = m then 1 else 0 := by
  simp only [indicator_one, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, he m j]
  exact if_congr eq_comm rfl rfl

def jacobian_determinant_height_and_valuation_bounds (Φ : ω.good_basis_structure_derivation_height_main o ξ) (y : Fin Φ.n → K) : K :=
  (Matrix.of fun m t => Φ.D t (y m) / y m).det

def main_identity_prop (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k) (q : K)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)) : Prop :=
  ∀ b β, ξ b ≠ 0 → (∀ l ∈ ω.Λ b, β l = false) →
    q = ∑ τ : Fin Φ.n → Fin (r + 2), (∏ m, matrix_entry_family ω lam ξ b β (J m) (τ m)) *
      jacobian_determinant_height_and_valuation_bounds Φ (fun m => ratio_map ξ b β (u₀ b β) (τ m))

theorem recursive_sequence_base_case [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (is_homogeneous_2 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0)
    (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) : main_identity_prop Φ lam 1 u₀ Fin.succ :=
  fun b β hb hβ => determinant_expansion_one hρ Φ lam is_homogeneous_2 hb β hβ (u₀ b β)

theorem recursive_sequence_inductive_step [CharZero k] (hρ : aeval_scaling_coefficients ρ) (Φ : ω.good_basis_structure_derivation_height_main o ξ) (lam : Fin Φ.n → Fin ω.g → k)
    (is_homogeneous_2 : ∀ j m, ∑ a, lam j a * Φ.e m a = if j = m then 1 else 0) (u : K) (i : Fin Φ.n) :
    main_identity_prop Φ lam (Φ.D i u / u) (fun _ _ => u) fun m => if m = i then 0 else m.succ :=
  fun b β hb hβ => derivation_determinant_formula_height_and_valuation_bounds hρ Φ lam is_homogeneous_2 hb β hβ u i

end valuation_height_bounds_4.derivation_height_main.iterated_approximation_valuations
