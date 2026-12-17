import Mathlib

set_option autoImplicit false
noncomputable section
namespace special_subvariety_dynamical_conjectures
open MvPolynomial Filter Topology

section feasible_set_def
variable {k : Type} [Field k] {ι : Type}

def ring_like_structure_on_relation (U Z : Set (ι → k)) : Prop := ∃ T : Set (MvPolynomial ι k), Z = {x ∈ U | ∀ A ∈ T, eval x A = 0}
def is_prime_variety (U Z : Set (ι → k)) : Prop :=
  ring_like_structure_on_relation U Z ∧ Z.Nonempty ∧ ∀ A B : MvPolynomial ι k, (∀ x ∈ Z, eval x (A * B) = 0) →
    (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def is_dense_in (P Z : Set (ι → k)) : Prop :=
  ∀ A : MvPolynomial ι k, (∀ x ∈ P ∩ Z, eval x A = 0) → ∀ x ∈ Z, eval x A = 0
def dim (Z : Set (ι → k)) : ℕ :=
  sSup {n | ∃ c : Fin n → ι, ∀ A : MvPolynomial (Fin n) k, (∀ x ∈ Z, eval (x ∘ c) A = 0) → A = 0}
end feasible_set_def

structure rigid_polynomial_system (k : Type) [Field k] (N d : ℕ) where
  F : Fin (N + 1) → MvPolynomial (Fin (N + 1)) k
  homogeneous : ∀ i, (F i).IsHomogeneous d
  factorial_from_nonvanishing : ∀ y : Fin (N + 1) → k, (∀ i, eval y (F i) = 0) → y = 0

section dyn
variable {k : Type} [Field k] {N M d e : ℕ}

def rigid_polynomial_system.canonical_choice (f : rigid_polynomial_system k N d) (x : Fin (N + 1) → k) : Fin (N + 1) → k := fun i => eval x (f.F i)
def proper_integral_group_object_etale_derivations_galois_spectrum (Y : Set (Fin (N + 1) → k)) : Prop := is_prime_variety {x | x ≠ 0} Y ∧ ∀ x ∈ Y, ∀ c : k, c ≠ 0 → c • x ∈ Y
def rigid_polynomial_system.periodic_orbit_set_special_subvariety_dynamical_conjectures (f : rigid_polynomial_system k N d) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ ∃ c : k, f.canonical_choice^[b] x = c • f.canonical_choice^[a] x}
def grid_pairs (k : Type) [Field k] (N M : ℕ) : Set (Fin (N + 1) ⊕ Fin (M + 1) → k) :=
  {p | p ∘ Sum.inl ≠ 0 ∧ p ∘ Sum.inr ≠ 0}
def admissible_scaling_closure (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)) : Prop :=
  is_prime_variety (grid_pairs k N M) Γ ∧ ∀ p ∈ Γ, ∀ a b : k, a ≠ 0 → b ≠ 0 → Sum.elim (a • (p ∘ Sum.inl)) (b • (p ∘ Sum.inr)) ∈ Γ
end dyn

structure abelian_function_data {M D : ℕ} (θ : rigid_polynomial_system ℂ M D) (B : Set (Fin (M + 1) → ℂ)) where
  g : ℕ
  t : ℕ
  basis : Module.Basis (Fin (2 * g)) ℝ (Fin g → ℂ)
  ϑ : Fin (M + 1) → (Fin g → ℂ) → ℂ
  χ : Fin (M + 1) → Fin t → ℤ
  φ : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ)
  Φ : (Fin g → ℂ) × (Fin t → ℂ) → Fin (M + 1) → ℂ
  entire_function_subalgebra : ∀ i, Differentiable ℂ (ϑ i)
  shape : ∀ z u i, Φ (z, u) i = ϑ i z * Complex.exp (∑ j, (χ i j : ℂ) * u j)
  period : ∀ l, ∃ (a : (Fin g → ℂ) →ᵃ[ℂ] (Fin t → ℂ)) (b : (Fin g → ℂ) →ᵃ[ℂ] ℂ),
    ∀ z u, Φ (z + basis l, u + a z) = Complex.exp (b z) • Φ (z, u)
  basis_in_integer_span : ∀ l, φ (basis l) ∈ Submodule.span ℤ (Set.range basis)
  lift : ∀ z u, ∃ c : ℂ, θ.canonical_choice (Φ (z, u)) = c • Φ (φ z, (D : ℂ) • u)
  prime_homogeneous_ideal_from_evaluation : proper_integral_group_object_etale_derivations_galois_spectrum B
  mem : ∀ p, Φ p ∈ B
  dense : is_dense_in {x | ∃ p, ∃ c : ℂ, x = c • Φ p} B
  dim_eq : dim B = g + t + 1

def abelian_function_data.special_subvariety {M D : ℕ} {θ : rigid_polynomial_system ℂ M D} {B : Set (Fin (M + 1) → ℂ)} (H : abelian_function_data θ B)
    (S : Set (Fin (M + 1) → ℂ)) : Prop :=
  ∃ (p₀ : (Fin H.g → ℂ) × (Fin H.t → ℂ)) (L : Submodule ℂ ((Fin H.g → ℂ) × (Fin H.t → ℂ))),
    H.Φ p₀ ∈ θ.periodic_orbit_set_special_subvariety_dynamical_conjectures ∧ proper_integral_group_object_etale_derivations_galois_spectrum S ∧ (∀ v ∈ L, H.Φ (p₀ + v) ∈ S) ∧
    is_dense_in {x | ∃ v ∈ L, ∃ c : ℂ, x = c • H.Φ (p₀ + v)} S ∧ dim S = Module.finrank ℂ L + 1

def fiber_product_witness {N d : ℕ} (f : rigid_polynomial_system ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : rigid_polynomial_system ℂ M (d ^ j)) (B S : Set (Fin (M + 1) → ℂ)) (H : abelian_function_data θ B)
    (Γ Z : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ H.special_subvariety S ∧ admissible_scaling_closure Γ ∧
    (∀ p ∈ Γ, Sum.elim (f.canonical_choice^[j] (p ∘ Sum.inl)) (θ.canonical_choice (p ∘ Sum.inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Γ = B ∧ dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧
    Maximal (fun Z' => admissible_scaling_closure Z' ∧ Z' ⊆ Γ ∧ ∀ p ∈ Z', p ∘ Sum.inr ∈ S) Z ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.canonical_choice^[n] '' Y ∧ dim Z = dim Y + 1

def special_subvariety_criterion (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : rigid_polynomial_system ℂ N d), 2 ≤ d → ∀ Y, proper_integral_group_object_etale_derivations_galois_spectrum Y → C N (dim Y) → (is_dense_in f.periodic_orbit_set_special_subvariety_dynamical_conjectures Y ↔ fiber_product_witness f Y)

abbrev dual_algebraic_closure_Q : Type := AlgebraicClosure ℚ

def adjoin_algebraic_closure_elements {ι : Type} (x : ι → dual_algebraic_closure_Q) : IntermediateField ℚ dual_algebraic_closure_Q := IntermediateField.adjoin ℚ (Set.range x)
instance {ι : Type} [Finite ι] (x : ι → dual_algebraic_closure_Q) : FiniteDimensional ℚ (adjoin_algebraic_closure_elements x) :=
  IntermediateField.finiteDimensional_adjoin fun y _ => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic y).isIntegral
instance {ι : Type} [Finite ι] (x : ι → dual_algebraic_closure_Q) : NumberField (adjoin_algebraic_closure_elements x) := ⟨⟩
def log_height_with_one {ι : Type} [Finite ι] (x : ι → dual_algebraic_closure_Q) : ℝ :=
  Height.logHeight (fun i => (⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩ : adjoin_algebraic_closure_elements x)) /
    (Module.finrank ℚ (adjoin_algebraic_closure_elements x) : ℝ)
def rigid_polynomial_system.small {N d : ℕ} (f : rigid_polynomial_system dual_algebraic_closure_Q N d) (ε : ℝ) : Set (Fin (N + 1) → dual_algebraic_closure_Q) :=
  {x | ∃ h < ε, Tendsto (fun n : ℕ => log_height_with_one (f.canonical_choice^[n] x) / (d : ℝ) ^ n) atTop (𝓝 h)}

def special_subvariety_height_criterion (C : ℕ → ℕ → Prop) : Prop :=
  ∀ (N d : ℕ) (f : rigid_polynomial_system dual_algebraic_closure_Q N d), 2 ≤ d → ∀ Y, proper_integral_group_object_etale_derivations_galois_spectrum Y → C N (dim Y) →
    ((∀ ε > 0, is_dense_in (f.small ε) Y) ↔ is_dense_in f.periodic_orbit_set_special_subvariety_dynamical_conjectures Y)

def unconditional_special_subvariety_conjecture_diophantine_geometry_main : Prop := special_subvariety_criterion fun _ _ => True
def schanuel_main : Prop := special_subvariety_height_criterion fun _ _ => True
def diagonal_special_and_height_conjecture : Prop := special_subvariety_criterion (fun N m => m = N) ∧ special_subvariety_height_criterion fun N m => m = N

end special_subvariety_dynamical_conjectures
