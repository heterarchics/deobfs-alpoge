import Proofs.affine_cover_height_bounds
import Proofs.computable_lattice_bounds
import Proofs.symplectic_integer_pairing

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix galois_stabilizer_spec Height

def is_meet_generated (B : ℝ) (z : ℂ) : Prop := ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (x : L),
  i x = z ∧ logHeight₁ x ≤ B * Module.finrank ℚ L

structure abelian_variety_data (g k : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  map : V (Fin g) →+ C
  action : Γ →* Module.End ℤ C
  symm_implies : symmetric_positive_definite_imaginary Ω
  ne_zero : k ≠ 0
  surjective : Function.Surjective map
  integral : ∀ a, map a = 0 → ∃ l, a = energy_vector l
  exponent : ∀ l, map (k • energy_vector l) = 0
  conjugate : ∀ σ : Γ, ∃ F, structure_differentiable_at_zero Ω 1 F ∧ (∀ l, map l = 0 → alg_ev_map 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
    ∃ (U : V (Fin g) →ₗ[ℝ] V (Fin g)) (d : ℂ), ∀ a, map (n • a) = 0 → action σ (map a) = map (U a) ∧
      σ.1 (gaussian_lattice_product Ω (4 • a)) = d * F (4 • U a) ∧
        ∀ b, map (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b))

namespace abelian_variety_data
variable {g k : ℕ} {C : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)} (X : abelian_variety_data g k C Γ)

def is_theta_compatible (F : V (Fin g) → ℂ) : Prop := structure_differentiable_at_zero X.Ω 1 F ∧ ∀ l, X.map l = 0 → alg_ev_map 1 (16 • l) F = F

def galois_theta_compatibility (σ : Γ) (F F' : V (Fin g) → ℂ) : Prop := ∀ (n : ℕ) a a', n ≠ 0 → X.map (n ^ 2 • a) = 0 →
  X.action σ (X.map a) = X.map a' → σ.1 (F ((16 * n) • a)) = F' ((16 * n) • a')

open Classical in
noncomputable def eigenvalue_translation_invariance (b : connected_decomposition_group_action (Fin g) (16 * k)) : V (Fin g) → ℂ :=
  if integer_symplectic_pairing X.map.ker ((16 : ℝ) • scaled_base_point b) then alg_ev_map 1 (scaled_base_point b) (gaussian_lattice_product X.Ω) else 0

structure bounded_orbit_point (M B : ℕ) (ω : ℂ) : Prop where
  low : is_meet_generated B ω
  orbit : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B
  fixed : ∀ σ : Γ, σ.1 ω = ω → ∀ y, (16 * M) ^ 2 • y = 0 → X.action σ y = y

structure algebraic_theta_values (M B : ℕ) (F : V (Fin g) → ℂ) : Prop where
  instance_construction_discriminant_height_main : ∀ (n : ℕ) x, n ≠ 0 → X.map (n • x) = 0 → IsAlgebraic ℚ (F x)
  low : ∀ x, X.map (M • x) = 0 → is_meet_generated B (F x)

structure invariant_ideal_zeros_condition {ι : Type} (ψ : ι → V (Fin g) → ℂ) : Prop where
  isTheta : ∀ i, X.is_theta_compatible (ψ i)
  symmetry_of_relation_under_sigma : ∀ σ i, X.galois_theta_compatibility σ (ψ i) (ψ i)
  y_bound_implies_integral : ∀ b, X.eigenvalue_translation_invariance b ∈ Submodule.span ℂ (Set.range ψ)

structure entropy_axioms_full {ι : Type} [Fintype ι] (ψ : ι → V (Fin g) → ℂ) (f : (Fin g → ℂ) → ι → ℂ)
    (Λ : AddSubgroup (Fin g → ℂ)) : Prop where
  embeds : theta_structure_matrix_quadratic_forms f Λ
  mem_iff : ∀ a, affine_transform X.Ω a ∈ Λ ↔ X.map a = 0
  value : ∀ a, ∃ c : ℂ, c ≠ 0 ∧ f (affine_transform X.Ω a) = c • fun i => ψ i (16 • a)

end abelian_variety_data

def height_bound_formula_matrix_quadratic_forms_4 (B B' : ℕ) : ℕ := B * (B * B + B' + 1)

def abelian_variety_multiplicative_structure.is_realizable {K : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {g k : ℕ} (F : abelian_variety_multiplicative_structure A e g)
    (X : abelian_variety_data g k (tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) (stabilizer_of_fixed_point (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a, X.map a = F.exp (N *ᵥ affine_transform X.Ω a)) ∧
    ∀ σ P, (X.action σ P).additive_spec_hom_left_component = CategoryTheory.CategoryStruct.comp (spec_map_of_ring_hom_galois_stabilizer_spec (σ.1 : ℂ →+* ℂ)) P.additive_spec_hom_left_component

variable (β : ℕ → ℕ)

def locally_factorable : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, bounded_finrank_property_transfer (β n) n fun {_ _ _ g} F =>
  ∃ X : abelian_variety_data g (H n).factorial _ _, F.is_realizable X

def computable_bounded_realization : Prop := ∃ H : ℕ → ℕ → ℕ, Computable₂ H ∧ ∀ n t, bounded_finrank_property_transfer (β n) n fun {_ _ _ g} F =>
  ∀ k M (X : abelian_variety_data g k _ _), M ≠ 0 → M ≤ t → 16 * k ∣ M → F.is_realizable X → ∃ c ω : ℂ, c ≠ 0 ∧
    X.bounded_orbit_point M (H n t) ω ∧ ∀ b, X.algebraic_theta_values M (H n t) (c • X.eigenvalue_translation_invariance b) ∧
      ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, X.map (M • x) = 0 → σ (c * X.eigenvalue_translation_invariance b x) = c * X.eigenvalue_translation_invariance b x

end matrix_quadratic_forms
