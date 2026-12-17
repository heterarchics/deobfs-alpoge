import Proofs.bounded_complex_properties
import Proofs.equivariant_pair_idempotent

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.equivariant_pair_congruence
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.lie_adjoint_and_bilinear_forms

def parametric_scheme (P : ∀ {n : ℕ} (_ : structure_alt_jac n) (ι : Type) [Fintype ι] [DecidableEq ι], ℕ → ℕ → Prop) : Prop :=
  ∀ n (L : structure_alt_jac n) (ι : Type) [Fintype ι] [DecidableEq ι] (c₀ R : ℕ), growth_param_conditions R → n ≤ R → (∀ i j k, |L.c i j k| ≤ R) →
    Fintype.card ι ≤ R → c₀ ≤ R → P L ι c₀ R
def bounded_degree_bound_property_equivariant_pair_congruence (F : ℕ → ℕ) : Prop := parametric_scheme fun L ι _ _ c₀ R => (special_mu_set L).Nonempty → ∃ c ≤ F R,
  ∀ (O : ValuationSubring ℂ) β U (d : Loc L ι c₀ O β U), d.bounded_rational_submodule → good_action_structure L O ((c.factorial * β) ^ c) U
def uniform_property (F : ℕ → ℕ) : Prop := parametric_scheme fun L ι _ _ c₀ R => valuation_invariance (F R) (pairing_with_nu_definition c₀ L ι)

end fast_growing_bounds_algebraic.equivariant_pair_congruence
