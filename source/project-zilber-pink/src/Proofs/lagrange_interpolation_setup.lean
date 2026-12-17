module
public import Proofs.valuation_rigidity_spectrum
public import Proofs.witt_filtration_axioms

@[expose] public section

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc
open Polynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.Core

def local_factorization_property_local_embedding_approximation_2 : Prop :=
  ∀ (B : Type) [CommRing B] (m a : B[X]), m.Monic → ∃ (t : B) (g : B[X]), g.natDegree ≤ m.natDegree ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (χ : B →+* R) (ι : Type) [Fintype ι] (ρ : ι → R),
      Function.Injective ρ → m.map χ = ∏ i, (X - C (ρ i)) →
      χ t = ∑ i, a.eval₂ χ (ρ i) ∧ g.map χ = ∏ i, (X - C (a.eval₂ χ (ρ i)))) ∧
    ∀ (R : Type) [CommRing R] (χ : B →+* R), IsUnit (χ (g.coeff 0)) → IsCoprime (m.map χ) (a.map χ)

structure root_system_properties_root_system_killing_form (R η ζ A : Type) (E : ζ → Type) where
  s : ∀ i, A → E i
  coefficient_true_branch : ∀ i, E i → R
  ep' : ∀ i, E i → R
  z : ∀ i, E i → R
  term_soudpy : A → R
  be : A → R
  rational_units_to_U_map : A → R
  y : η → A → R
  ia : ζ → A → R
  ib : ζ → A → R
  vp : R
  β : R
  approx_norm : R

namespace root_system_properties_root_system_killing_form
variable {R η ζ A : Type} {E : ζ → Type} [CommRing R] [Fintype η] [Fintype ζ] [Fintype A]
  [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)] (T : root_system_properties_root_system_killing_form R η ζ A E)

def g' (i : ζ) (σ : E i) : R := ∏ σ' ∈ Finset.univ.erase σ, (T.coefficient_true_branch i σ - T.coefficient_true_branch i σ')

def nodal_derivative_expansion (i : ζ) (a : E i → R) : R[X] := ∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (T.coefficient_true_branch i σ'))

def tail_2 : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → R := fun j a => T.term_soudpy a *
  j.elim ![1, T.vp, T.rational_units_to_U_map a] (Sum.elim (T.y · a) fun v => ![T.coefficient_true_branch v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)

def base_change_data (k₁ k₂ : ℕ) : Prop :=
  (∀ i a, T.ia i a * T.g' i (T.s i a) = T.vp ∧ T.ib i a * (T.ep' i (T.s i a) * T.g' i (T.s i a)) = T.vp) ∧
    (∀ a, T.rational_units_to_U_map a * T.β * T.vp ^ (k₁ + 1) = T.be a) ∧ T.approx_norm * ∑ a, T.term_soudpy a ^ k₂ = T.vp

def eval_family_on_support : Set R :=
  {t | t = T.approx_norm ∨
    (∃ i k, t = (∏ σ, (X - C (T.coefficient_true_branch i σ))).coeff k ∨ t = (T.nodal_derivative_expansion i (T.ep' i)).coeff k ∨
      t = (T.nodal_derivative_expansion i (T.ep' i * T.z i)).coeff k) ∨
    (∃ j k, t = (∏ a, (X - C (T.tail_2 j a))).coeff k) ∨
    ∃ μ : Fin 3 ⊕ η ⊕ Fin 3 × ζ → ℕ, (∀ j, μ j < Fintype.card A) ∧ t = ∑ a, ∏ j, T.tail_2 j a ^ μ j}
end root_system_properties_root_system_killing_form

def lagrange_interpolation_eval : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (θ a : ι → R) (i : ι),
    (∑ σ, C (a σ) * ∏ σ' ∈ Finset.univ.erase σ, (X - C (θ σ'))).eval (θ i) =
      a i * ∏ σ' ∈ Finset.univ.erase i, (θ i - θ σ')

def filtration_product_bound_local_embedding_approximation : Prop :=
  ∀ (K S : Type) [Field K] [CommRing S] [Algebra K S] (class_preserves_equivalence : ℕ → Submodule K S) (η ι : Type) [Fintype η] [Fintype ι]
    (y : η → ι → S), Monotone class_preserves_equivalence → (1 : S) ∈ class_preserves_equivalence 0 → (∀ a b, class_preserves_equivalence a * class_preserves_equivalence b ≤ class_preserves_equivalence (a + b)) →
    (∀ a k, (∏ i, (X - C (y a i))).coeff k ∈ class_preserves_equivalence 1) →
    (∀ μ : η → ℕ, (∀ a, μ a < Fintype.card ι) → ∑ i, ∏ a, y a i ^ μ a ∈ class_preserves_equivalence 1) →
    ∀ (b : S) (k : ℕ) (μ : η → ℕ), b ∈ class_preserves_equivalence k → ∑ i, b * ∏ a, y a i ^ μ a ∈ class_preserves_equivalence (k + ∑ a, μ a + 1)

def matrix_left_inverse (c infinite_place_coefficient_data k : ℕ) : ℕ := 2 * c * (k + infinite_place_coefficient_data) + 1

def main_local_existence : Prop :=
  ∀ δ n : ℕ, ∃ combined_param : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infinite_place_coefficient_data k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : root_system_properties_root_system_killing_form (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.base_change_data (combined_param * infinite_place_coefficient_data) (matrix_left_inverse combined_param infinite_place_coefficient_data k) → T.vp.coeff 0 ≠ 0 →
    T.eval_family_on_support ⊆ Set.range r → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (Sum.elim 0 1) infinite_place_coefficient_data →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ bounded_height_framework.V.group_action_separation_structure.witt_filter_submodule p K n r (2 * matrix_left_inverse combined_param infinite_place_coefficient_data k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

def global_witt_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) fun _ : σ => n) (R : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) fun _ : ζ => n) (Ω : Type) [Field Ω]
    [Algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) Ω] (j : main_hypotheses_bundle_automorphic_transfer_framework_2 (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p) (fun _ : σ ⊕ ν => n) →ₐ[entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p] Ω)
    (y : triplet_structure p ζ Ω), 0 < n → Function.Injective j →
    (MvPolynomial.aeval (triplet_structure.map j.toRingHom (teichm_ller_lift p _ _)) D).coeff 0 = 0 ∨
      ((∀ w, MvPolynomial.aeval (triplet_structure.map j.toRingHom (teichm_ller_lift p _ _)) D * y w =
          MvPolynomial.aeval (triplet_structure.map j.toRingHom (teichm_ller_lift p _ _)) (b w)) ∧
        ev _ _ (fun l => triplet_structure.map j.toRingHom (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p)) (.inl l)) Q₀ =
          (triplet_structure.map j.toRingHom (teichm_ller_lift p (fun _ : σ ⊕ ν => n) (entropy_decomposition_determinant.probabilistic_independence_bounds.positive_valuation_set p)) (.inr i)).coeff 0 ^ p ^ (n - 1) *
            ev _ _ y R) →
    coefficient_identity_mod_p p n D b i Q₀ R

end bounded_height_framework.height_bound_implications.Loc
