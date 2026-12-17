import Proofs.p_adic_galois_framework

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun
open Matrix
variable (p : ℕ) [Fact p.Prime]
structure full_setup_structure where
  Λ : Type
  [r : NormedCommRing Λ]
  [al : NormedAlgebra ℚ_[p] Λ]
  [units_map_matrix : IsUltrametricDist Λ]
  [on : NormOneClass Λ]
  G : Type
  [to_onnf_abbrev : Group G]
  a : G →* Λ ≃ₐ[ℚ_[p]] Λ
  χ : G →* ℤ_[p]ˣ
  𝒪 : Set (Subgroup G)
attribute [instance] full_setup_structure.r full_setup_structure.al full_setup_structure.units_map_matrix full_setup_structure.on full_setup_structure.to_onnf_abbrev
variable {p} (S : full_setup_structure p) {κ κ' : Type} [Fintype κ] [DecidableEq κ]
def seminorm_structure {R : Type} [Norm R] (r : ℝ) (A : Matrix κ' κ R) : Prop := ∀ i j, ‖A i j‖ ≤ r
namespace full_setup_structure
def up (A : Matrix κ' κ ℚ_[p]) : Matrix κ' κ S.Λ := A.map (algebraMap ℚ_[p] S.Λ)
def z (g : S.G) : ℚ_[p] := ((S.χ g : ℤ_[p]) : ℚ_[p]) - 1
def symplectic_structure (N : Subgroup S.G) (x : S.Λ) : Prop := ∀ g ∈ N, S.a g x = x
def partition_data (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, seminorm_structure ε (ρ g - 1)
def is_homomorphism_on (N : Subgroup S.G) (ρ : S.G → Matrix κ κ ℚ_[p]) : Prop := ρ 1 = 1 ∧ ∀ g ∈ N, ∀ h ∈ N, ρ (g * h) = ρ g * ρ h
def is_axiomatic_p_adic_lfun (ρ : S.G → Matrix κ κ ℚ_[p]) (Θ : Matrix κ κ S.Λ) : Prop := ∃ (B B' : Matrix κ κ S.Λ) (C : ℝ), ∃ N ∈ S.𝒪, B * B' = 1 ∧
  ∀ g ∈ N, (∀ i j, S.symplectic_structure N ((B' * S.up (ρ g) * B.map (S.a g)) i j)) ∧
    seminorm_structure (C * ‖S.z g‖ ^ 2) (S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • Θ)
open Classical in
structure hypotheses_structure_linearization_hypotheses (ζ : ℕ → S.Λ) (A : Subalgebra ℚ_[p] S.Λ) : Prop where
  odd : 2 < p
  iso : ∀ g x, ‖S.a g x‖ = ‖x‖
  top_divides_y0 : ∀ N ∈ S.𝒪, N.Normal ∧ N.FiniteIndex ∧ (∀ N' ∈ S.𝒪, ∃ N'' ∈ S.𝒪, N'' ≤ N ⊓ N') ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : ℤ_[p]ˣ, ‖u.1 - 1‖ ≤ ε → ∃ g ∈ N, S.χ g = u
  Z_F_family : ∀ ε : ℝ, 0 < ε → ∃ N ∈ S.𝒪, ∀ g ∈ N, ‖S.z g‖ ≤ ε
  submatrix_2 : Dense (A : Set S.Λ) ∧ ∀ y ∈ A, (∀ g, S.a g y ∈ A) ∧ ∃ N ∈ S.𝒪, S.symplectic_structure N y
  bas : ∀ N ∈ S.𝒪, ∃ (n : ℕ) (x y : Fin n → S.Λ) (α : S.Λ),
    (∀ w, w = α ∨ (∃ i, w = x i ∨ w = y i) → w ∈ A ∧ S.symplectic_structure (N ⊓ S.χ.ker) w ∧ ‖w‖ ≤ p) ∧
    (∀ h ∈ S.χ.ker, ∑ i, x i * S.a h (y i) = if h ∈ N then 1 else 0) ∧
    ∑ᶠ c : S.χ.ker ⧸ N.subgroupOf S.χ.ker, S.a c.out.1 α = 1
  scaling_factor_existence : ζ 0 = 1 ∧ ∑ i ∈ Finset.range p, ζ 1 ^ i = 0 ∧ ∀ j, ζ (j + 1) ^ p = ζ j ∧ ‖ζ j‖ ≤ 1 ∧
    ∀ g, S.a g (ζ j) = ζ j ^ (S.χ g).1.appr j
  cyc : ∀ x ∈ A, S.symplectic_structure S.χ.ker x → ‖x‖ ≤ 1 →
    x ∈ AddSubgroup.closure {w | ∃ c ∈ A, ∃ j i, S.symplectic_structure ⊤ c ∧ ‖c‖ ≤ p ∧ w = c * ζ j ^ i}
end full_setup_structure
def universal_frame_implication (Q : ∀ {p : ℕ} [Fact p.Prime], full_setup_structure p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : full_setup_structure p) ζ A,
  CompleteSpace S.Λ → S.hypotheses_structure_linearization_hypotheses ζ A → Q S
def uniform_property_across_locals (Q : ∀ {p : ℕ} [Fact p.Prime] (S : full_setup_structure p) {κ : Type} [Fintype κ] [DecidableEq κ], (S.G → Matrix κ κ ℚ_[p]) → Prop) :
    Prop := universal_frame_implication fun S => ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ _), Q S ρ

def cohomological_decomposition_property : Prop := universal_frame_implication fun {p _} S => ∀ N ∈ S.𝒪, ∃ N' ∈ S.𝒪, N' ≤ N ∧ ∀ γ ∈ N', S.χ γ ≠ 1 → ∀ x, S.symplectic_structure (N ⊓ S.χ.ker) x →
  (∃ x₀ y, S.symplectic_structure (N ⊓ S.χ.ker) y ∧ S.a γ x₀ = x₀ ∧ x = x₀ + (S.a γ y - y) ∧ ‖x₀‖ ≤ p ^ 5 * ‖x‖ ∧ ‖y‖ ≤ p ^ 5 * ‖x‖) ∧
  (S.a γ (S.a γ x - x) = S.a γ x - x → S.a γ x = x) ∧
  (S.a γ x = x → ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → S.a g x = x)
def fixed_points_dense : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : full_setup_structure p) ζ A, S.hypotheses_structure_linearization_hypotheses ζ A → ∀ x, S.symplectic_structure ⊤ x → x ∈ closure {y | y ∈ A ∧ S.symplectic_structure ⊤ y}
def main_conjugation_result : Prop := uniform_property_across_locals fun {p _} S κ _ _ ρ => S.partition_data ρ → ∀ N ∈ S.𝒪, ∀ r : ℝ, S.is_homomorphism_on N ρ → 0 ≤ r → r * p < 1 → (∀ g ∈ N, seminorm_structure r (ρ g - 1)) →
  ∃ B : Matrix κ κ S.Λ, seminorm_structure (r * p) (B - 1) ∧ ∀ h ∈ N ⊓ S.χ.ker, S.up (ρ h) * B.map (S.a h) = B
def step_5_property : Prop := ∀ (A : Type) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] (γ : A →+* A) (c r : ℝ),
  1 ≤ c → 0 ≤ r → r * c ^ 3 < 1 → (∀ x, ‖γ x‖ = ‖x‖) →
  (∀ x, ∃ x₀ y, γ x₀ = x₀ ∧ x = x₀ + (γ y - y) ∧ ‖x₀‖ ≤ c * ‖x‖ ∧ ‖y‖ ≤ c * ‖x‖) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ]
    (U : Matrix κ κ A), seminorm_structure r (U - 1) → ∃ B U' : Matrix κ κ A, seminorm_structure (r * c) (B - 1) ∧ seminorm_structure (r * c) (U' - 1) ∧ U'.map γ = U' ∧ U * B.map γ = B * U'
def p_adic_convergence_property : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : full_setup_structure p) (κ : Type) [Fintype κ] [DecidableEq κ] (U : Matrix κ κ S.Λ) (z : ℚ_[p]),
  CompleteSpace S.Λ → 2 < p → seminorm_structure (p : ℝ)⁻¹ (U - 1) → ‖z - 1‖ < 1 → z ≠ 1 → (∃ Θ, seminorm_structure ‖z - 1‖⁻¹ Θ ∧ ∀ k : ℕ,
    seminorm_structure (‖z ^ k - 1‖ ^ 2 / ‖z - 1‖ ^ 2) (U ^ k - 1 - (z ^ k - 1) • Θ)) ∧
  ∀ (w : ℚ_[p]) (ε : ℝ), ‖w - 1‖ ≤ ‖z - 1‖ → 0 < ε → ∃ k : ℕ, ‖z ^ k - w‖ ≤ ε
def main_existence_property_pade_approximation_main_3 : Prop := universal_frame_implication fun {p _} S => ∀ N ∈ S.𝒪, ∃ C : ℝ, ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ρ : S.G → Matrix κ κ ℚ_[p]),
  S.partition_data ρ → S.is_homomorphism_on N ρ → (∀ g ∈ N, seminorm_structure ((p : ℝ)⁻¹ ^ 20) (ρ g - 1)) → ∃ Θ, S.is_axiomatic_p_adic_lfun ρ Θ ∧ seminorm_structure C Θ
def intertwiner_compatibility : Prop := uniform_property_across_locals fun {p _} S κ _ _ ρ => ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (ρ' : S.G → Matrix κ' κ' ℚ_[p])
  (T : Matrix κ' κ ℚ_[p]) Θ tiling_type,
  S.is_axiomatic_p_adic_lfun ρ Θ → S.is_axiomatic_p_adic_lfun ρ' tiling_type → (∃ N ∈ S.𝒪, ∀ g ∈ N, T * ρ g = ρ' g * T) → S.up T * Θ = tiling_type * S.up T
def theta_group_action_compatibility : Prop := uniform_property_across_locals fun S _ _ _ ρ => ∀ Θ g, S.is_homomorphism_on ⊤ ρ → S.is_axiomatic_p_adic_lfun ρ Θ → S.up (ρ g) * Θ.map (S.a g) = Θ * S.up (ρ g)
def stability_implies_membership : Prop := uniform_property_across_locals fun S _ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (ε : ℝ), S.partition_data ρ → S.is_homomorphism_on N ρ → S.is_axiomatic_p_adic_lfun ρ Θ → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
  ∀ ρ' tiling_type, S.partition_data ρ' → S.is_homomorphism_on N ρ' → S.is_axiomatic_p_adic_lfun ρ' tiling_type → (∀ g ∈ N, seminorm_structure δ (ρ' g - ρ g)) → seminorm_structure ε (tiling_type - Θ)
def theta_functoriality : Prop := ∀ (p : ℕ) [Fact p.Prime] (S S' : full_setup_structure p) (f : S.Λ →ₐ[ℚ_[p]] S'.Λ) (κ : Type) [Fintype κ] [DecidableEq κ] ρ ρ'
  (Θ : Matrix κ κ S.Λ), (∀ x, ‖f x‖ ≤ ‖x‖) → (∀ N ∈ S.𝒪, ∃ N' ∈ S'.𝒪, ∀ σ ∈ N', ∃ g ∈ N, ρ' σ = ρ g ∧ S'.χ σ = S.χ g ∧
    ∀ x, f (S.a g x) = S'.a σ (f x)) → S.is_axiomatic_p_adic_lfun ρ Θ → S'.is_axiomatic_p_adic_lfun ρ' (Θ.map f)
def diagonal_representation_theta : Prop := uniform_property_across_locals fun S κ _ _ ρ => ∀ w : κ → ℤ, (∃ N ∈ S.𝒪, ∀ g ∈ N, ρ g = diagonal fun i => (S.z g + 1) ^ w i) →
  S.is_axiomatic_p_adic_lfun ρ (diagonal fun i => (w i : S.Λ))
def jet_extension_local : Prop := uniform_property_across_locals fun {p _} S κ _ _ ρ => ∀ N ∈ S.𝒪, ∀ Θ (Q : MvPolynomial (κ × κ) ℚ_[p]), S.partition_data ρ → S.is_homomorphism_on N ρ → S.is_axiomatic_p_adic_lfun ρ Θ →
  (∀ g ∈ N, MvPolynomial.eval (fun i => ρ g i.1 i.2) Q = 0) → ∀ M, Polynomial.X ^ M ∣ MvPolynomial.aeval (fun i =>
    (∑ k ∈ Finset.range M, (Polynomial.X : Polynomial S.Λ) ^ k • (((k.factorial : ℚ_[p])⁻¹ • Θ ^ k).map Polynomial.C)) i.1 i.2) Q
def p_adic_completion_uniqueness : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : full_setup_structure p) ζ, S.hypotheses_structure_linearization_hypotheses ζ ⊤ → ∃ (S' : full_setup_structure p) (ι : S.Λ →ₐ[ℚ_[p]] S'.Λ) (e : S'.G ≃* S.G),
  CompleteSpace S'.Λ ∧ S'.hypotheses_structure_linearization_hypotheses (ι ∘ ζ) ι.range ∧ (∀ x, ‖ι x‖ = ‖x‖) ∧ (∀ g, S'.χ g = S.χ (e g) ∧ ∀ x, S'.a g (ι x) = ι (S.a (e g) x)) ∧
    (∀ N, N ∈ S'.𝒪 ↔ N.map e.toMonoidHom ∈ S.𝒪) ∧ ∀ (S₀ : full_setup_structure p) (f : S.Λ →ₐ[ℚ_[p]] S₀.Λ), CompleteSpace S₀.Λ →
      (∀ x, ‖f x‖ ≤ ‖x‖) → ∃ f' : S'.Λ →ₐ[ℚ_[p]] S₀.Λ, f'.comp ι = f ∧ ∀ x, ‖f' x‖ ≤ ‖x‖

open p_adic_galois_framework (fixed_weight_structure p_adic_field_data acts_as_p_power_frobenius rep_compatible_with_ring_map fixing_group is_p_adic_valuation_cond lie_algebra_data pos_sqrt_matrix)
def nonarchimedean_approximation : Prop := ∀ (p : ℕ) (ν : AbsoluteValue ℂ ℝ) (K : Subfield ℂ) (b : Finset ℂ) (r : ℝ), p.Prime → IsNonarchimedean ν →
  ν p < 1 → (∀ a ∈ K, (ν a < 1 → ν a ≤ ν p) ∧ (ν a ≤ 1 → ∃ c ∈ K, ν (a - c ^ p) < 1)) →
  (∀ σ : fixed_weight_structure, (∀ a ∈ K, σ a = a) → ∀ a, IsAlgebraic K a → ν (σ a) = ν a) → (∀ a ∈ b, IsAlgebraic K a) → r < 1 →
  ∃ y ∈ Subfield.closure (K ∪ b ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), ν y ≤ 1 ∧ ∀ σ : fixed_weight_structure, (∀ a ∈ K, σ a = a) →
    (∀ ζ j, ζ ^ p ^ j = 1 → σ ζ = ζ) → (∃ a ∈ b, σ a ≠ a) → r < ν (σ y - y)
structure main_structure_graded_algebra_evaluation_complex (u : p_adic_field_data p) (S : full_setup_structure p) (ι : ℂ ≃+* S.Λ) (k : S.G →* fixed_weight_structure) : Prop where
  cp : CompleteSpace S.Λ ∧ (∀ x, ‖ι x‖ = u.v.ν x) ∧ ∀ c, algebraMap ℚ_[p] S.Λ c = ι (u.j c)
  p_adic_main_theorem : Function.Injective k ∧ Set.range k = u.G ∅ ∧ ∀ g, acts_as_p_power_frobenius (k g) (S.χ g) ∧ ∀ x, S.a g (ι x) = ι (k g x)
  cocycle_ray_open : (∀ N ∈ S.𝒪, ∃ b, u.vanishing_ideal_cone_geometry b ∧ ∀ g, g ∈ N ↔ k g ∈ u.G b) ∧ ∀ b, u.vanishing_ideal_cone_geometry b → ∃ N ∈ S.𝒪, ∀ g ∈ N, k g ∈ u.G b
def torus_fourier_theta_series : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p), (∀ σ : fixed_weight_structure, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a) ∧
  (∀ z : ℤ_[p]ˣ, ∃ σ ∈ u.G ∅, acts_as_p_power_frobenius σ z) ∧ ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 →
    (∀ x ∈ Subfield.closure (insert ζ u.K), u.v.ν x ≤ 1 → x ∈ Subring.closure (insert ζ u.W)) ∧
    IsDiscreteValuationRing (Subring.closure (insert ζ u.W : Set ℂ))
def bounded_set_finiteness : Prop := ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p), 2 < p → ∃ S ι k ζ A, main_structure_graded_algebra_evaluation_complex u S ι k ∧ S.hypotheses_structure_linearization_hypotheses ζ A ∧ ∀ x, ι x ∈ A → IsAlgebraic u.K x

def h_injectivity_bound : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (e : PowerSeries O →+* ℂ) (b : Finset ℂ),
  Function.Injective e → (∀ x ∈ b, IsAlgebraic e.range x) → IsIntegrallyClosed (PowerSeries O) ∧
    ∃ (n : ℕ) (x : Fin (n + 1) → ℂ), x 0 = 1 ∧ LinearIndependent e.range x ∧ ∀ y, y ∈ Submodule.span e.range (Set.range x) ↔
      y ∈ Subfield.closure (e.range ∪ b : Set ℂ) ∧ IsIntegral e.range y
variable (u : p_adic_field_data p) (e : PowerSeries u.W →+* ℂ) (t : ℕ → ℂ)
def triangular_group_structure : Prop := t 0 = e .X ∧ ∀ j, t (j + 1) ^ p = t j
def tower_fixed_subgroup : Set fixed_weight_structure := {σ | σ ∈ fixing_group e ∧ ∀ j, σ (t j) = t j}
def uniform_over_coprime (Q : ∀ {p : ℕ} [Fact p.Prime] (u : p_adic_field_data p), (PowerSeries u.W →+* ℂ) → (ℕ → ℂ) → Subring ℂ → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (u : p_adic_field_data p) e t O, 2 < p → p_adic_galois_framework.is_good_embedding_p_adic_galois_framework u e O → triangular_group_structure u e t → Q u e t O
def p_henselian_polynomial_root_lifting : Prop := uniform_over_coprime fun u e t _ => ∃ u' s, is_p_adic_valuation_cond u e u' s ∧ ∀ j, s (t j) ∈ u'.K
def existence_of_dvr_extension : Prop := uniform_over_coprime fun {p _} u e t _ => ∀ (j : ℕ) (ζ : ℂ), ζ ^ p ^ j = 1 → ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O')
  (_ : IsDiscreteValuationRing O') (e' : PowerSeries O' →+* ℂ), Function.Injective e' ∧
    e'.range = Subring.closure (e.range ∪ {t j, ζ} : Set ℂ)
def m_def_14 : Prop := uniform_over_coprime fun {p _} u e t O => ∀ u' s x (m : ℕ), is_p_adic_valuation_cond u e u' s → (∀ j, s (t j) ∈ u'.K) → (p : ℂ) ^ m * x ∈ O →
  (∀ σ ∈ tower_fixed_subgroup u e t, u'.v.ν (s (σ x)) ≤ 1) → x ∈ O
def strong_lift_property : Prop := uniform_over_coprime fun u e t O => ∀ s s' : O →+* ℂ, (∀ a : O, (∀ σ ∈ tower_fixed_subgroup u e t, σ a = a) → s a = s' a) →
  ∃ σ ∈ tower_fixed_subgroup u e t, ∀ a a' : O, σ a = a' → s a' = s' a
def uniqueness_via_bilinear_form : Prop := uniform_over_coprime fun {p _} u e t O => ∀ u' s (b : Finset ℂ) (r : ℝ), is_p_adic_valuation_cond u e u' s → (∀ j, s (t j) ∈ u'.K) → r < 1 →
  (∀ σ ∈ tower_fixed_subgroup u e t, ∀ a ∈ b, σ a ∈ b) → ∀ h ∈ tower_fixed_subgroup u e t, acts_as_p_power_frobenius (p := p) h 1 → (∃ a ∈ b, h a ≠ a) → ∃ y ∈ O,
    (∀ σ ∈ tower_fixed_subgroup u e t, acts_as_p_power_frobenius (p := p) σ 1 → (∀ a ∈ b, σ a = a) → σ y = y) ∧ r < u'.v.ν (s (h y - y))
def ramification_controlled_set {n : ℕ} (ρ : fixed_weight_structure → sq_matrix n ℤ_[p]) : Prop := lie_algebra_data (fixing_group e) (fun _ => True) ρ ∧ ∀ V : ValuationSubring ℂ, (∀ f, e f ∈ V) →
  (p : ℂ)⁻¹ ∈ V → ∀ σ ∈ fixing_group e, (∀ a ∈ V, V.valuation (σ a - a) < 1) → ρ σ = 1
def power_of_p_decomposition : Prop := uniform_over_coprime fun {p _} u e _ O => ∀ n (ρ : fixed_weight_structure → sq_matrix n ℤ_[p]) (ε : ℝ), ramification_controlled_set u e ρ → 0 < ε → ∀ h ∈ fixing_group e, ¬ seminorm_structure ε (ρ h - 1) →
  ∃ (m k : ℕ) (x y : Fin k → O), (∀ σ ∈ fixing_group e, seminorm_structure ε (ρ σ - 1) → ∀ i, σ (x i) = x i ∧ σ (y i) = y i) ∧
    ∑ i, x i * (h (y i) - y i) = (p : ℂ) ^ m
def galois_module_structure_p_adic_l_function_existence : Prop := uniform_over_coprime fun {p _} u e t O => ∀ n (ρ : fixed_weight_structure → sq_matrix n ℤ_[p]) u' s, ramification_controlled_set u e ρ → is_p_adic_valuation_cond u e u' s → (∀ j, s (t j) ∈ u'.K) →
  ∃ (S : full_setup_structure p) (k : S.G →* fixed_weight_structure), (∃ ζ A, S.hypotheses_structure_linearization_hypotheses ζ A) ∧ CompleteSpace S.Λ ∧ Set.range k = tower_fixed_subgroup u e t ∧ (S.partition_data fun g => pos_sqrt_matrix (ρ (k g))) ∧
    ∀ (u₀ : p_adic_field_data p) S₀ ι₀ k₀ (s₀ : O →+* ℂ), main_structure_graded_algebra_evaluation_complex u₀ S₀ ι₀ k₀ → (∀ a : O, a.1 ∈ e.range ∨ a.1 ∈ Set.range t → s₀ a ∈ u₀.W) →
      ∃ f : S.Λ →ₐ[ℚ_[p]] S₀.Λ, (∀ x, ‖f x‖ ≤ ‖x‖) ∧ (∀ N ∈ S.𝒪, ∃ N' ∈ S₀.𝒪, ∀ σ ∈ N', ∃ g ∈ N, S₀.χ σ = S.χ g ∧
        (∀ a a' : O, k g a = a' → k₀ σ (s₀ a) = s₀ a') ∧ ∀ x, f (S.a g x) = S₀.a σ (f x)) ∧
        (u₀ = u' → (∀ a, s₀ a = s a) → ∀ x, (∀ g, f (S.a g x) = 0) → x = 0)
def p_adic_convergence_implies_cohomological_decomposition : Prop := p_adic_convergence_property → cohomological_decomposition_property
def chain_of_implications_p_adic_l_function_existence : Prop := cohomological_decomposition_property → main_conjugation_result → step_5_property → p_adic_convergence_property → main_existence_property_pade_approximation_main_3
def cohomological_decomposition_implies_functoriality : Prop := cohomological_decomposition_property → intertwiner_compatibility
def functoriality_implies_theta_group_action_compatibility : Prop := intertwiner_compatibility → theta_group_action_compatibility
def to_p_adic_l_function_existence_2 : Prop := main_existence_property_pade_approximation_main_3 → intertwiner_compatibility → stability_implies_membership
def to_p_adic_l_function_existence_3 : Prop := main_existence_property_pade_approximation_main_3 → intertwiner_compatibility → jet_extension_local
def radius_bound_implication : Prop := nonarchimedean_approximation → torus_fourier_theta_series → bounded_set_finiteness
def implication_galois_to_main : Prop := torus_fourier_theta_series → existence_of_dvr_extension
def condition_implies_main : Prop := existence_of_dvr_extension → h_injectivity_bound → m_def_14
def main_implication_chain_monotonicity_growth_bounds : Prop := nonarchimedean_approximation → torus_fourier_theta_series → existence_of_dvr_extension → uniqueness_via_bilinear_form
def long_implication_chain_eight_hypotheses : Prop := p_adic_completion_uniqueness → torus_fourier_theta_series → h_injectivity_bound → existence_of_dvr_extension → m_def_14 → strong_lift_property → uniqueness_via_bilinear_form → power_of_p_decomposition → galois_module_structure_p_adic_l_function_existence
def implication_long_chain : Prop := main_existence_property_pade_approximation_main_3 → intertwiner_compatibility → theta_group_action_compatibility → stability_implies_membership → theta_functoriality → diagonal_representation_theta → jet_extension_local → torus_fourier_theta_series → bounded_set_finiteness → p_henselian_polynomial_root_lifting → galois_module_structure_p_adic_l_function_existence → p_adic_galois_framework.exists_axiomatic_p_adic_lfun
def implication_four_to_field_access : Prop := fixed_points_dense → torus_fourier_theta_series → bounded_set_finiteness → p_adic_galois_framework.is_p_adic_int_cond
end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun
