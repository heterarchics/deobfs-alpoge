import Proofs.semisimple_lie_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
open Matrix
open Lie (commutator_x Sub)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def lie_algebra_killing_property : Prop := uniform_predicate_for_all_primes fun F _ 𝔤 _ _ => IsAlgClosed F → ∀ m (ρ : 𝔤 →ₗ⁅F⁆ sq_matrix m F),
  (∀ x ∈ Submodule.span F {z | ∃ a r : 𝔤, (∀ b, (ρ r * ρ b).trace = 0) ∧ z = ⁅a, r⁆}, IsNilpotent (ρ x)) ∧
  ((∀ r, (∀ b, (ρ r * ρ b).trace = 0) → r = 0) → LieAlgebra.IsKilling F (LieAlgebra.derivedSeries F 𝔤 1) ∧
    IsCompl (LieAlgebra.derivedSeries F 𝔤 1) (LieAlgebra.center F 𝔤))
structure Loc {n : ℕ} (L : structure_alt_jac n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ) {K : Type} [Field K]
    (O : ValuationSubring K) (β : K) (U : theta_function_properties_trace_identities_and_valuation_bounds n K) where
  Z : theta_function_properties_trace_identities_and_valuation_bounds n K
  𝔢 : theta_function_properties_trace_identities_and_valuation_bounds n K
  𝔰 : theta_function_properties_trace_identities_and_valuation_bounds n K
  e : Fin n → sq_matrix n K
  ρ : vec_2 n K →ₗ[K] Matrix ι ι K
  Γ : Subgroup (GL (Fin n) K × GL ι K)
  det_derivative_projected_exponential : decomposition_structure L c₀ Z 𝔢 U 𝔰
  tor : toroidal_decomposition_data L O β Z 𝔰 e
  teichm_ller_lift : β ∈ O ∧ good_action_structure L O β 𝔢
  rep : Set.InjOn ρ U ∧ ∀ x ∈ U, (∀ x' ∈ U, ρ (commutator_x L K x x') = ρ x * ρ x' - ρ x' * ρ x) ∧ (monotone_predicate_le O x → entries_in_ring O (β • ρ x)) ∧
    ((∀ a ∈ U, entries_in_ring O (ρ a) → (ρ x * ρ a).trace ∈ O) → entries_in_ring O (β • ρ x))
  grp : ∀ γ ∈ Γ, entries_in_ring O γ.1.1 ∧ entries_in_ring O γ.2.1 ∧ ∀ x ∈ U, γ.1.1 *ᵥ x ∈ U ∧ (x ∈ 𝔰 ⊔ 𝔢 → γ.1.1 *ᵥ x ∈ 𝔰 ⊔ 𝔢) ∧
    γ.2.1 * ρ x = ρ (γ.1.1 *ᵥ x) * γ.2.1
def Loc.bounded_rational_submodule {n : ℕ} {L : structure_alt_jac n} {ι : Type} [Fintype ι] [DecidableEq ι] {c₀ : ℕ} {K : Type} [Field K]
    {O : ValuationSubring K} {β : K} {U : theta_function_properties_trace_identities_and_valuation_bounds n K} (d : Loc L ι c₀ O β U) : Prop :=
  ∀ Γ' ≤ d.Γ, Γ'.relIndex d.Γ ≠ 0 → Γ'.relIndex d.Γ ≤ Fintype.card ι →
    (∃ π : K, π ≠ 0 ∧ ∀ γ ∈ d.Γ, entries_in_ring O (π⁻¹ • (γ.2.1 - 1)) → γ ∈ Γ') →
    ∀ x ∈ U, entries_in_ring O (d.ρ x) → β • d.ρ x ∈ Submodule.span O ((·.2.1) '' (Γ' : Set (GL (Fin n) K × GL ι K)))
def bounded_degree_bound_property_equivariant_pair_congruence : Prop := ∀ n (L : structure_alt_jac n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ : ℕ), (special_mu_set L).Nonempty → ∃ c : ℕ,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.bounded_rational_submodule → good_action_structure L O ((c.factorial * β) ^ c) U

end almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms
