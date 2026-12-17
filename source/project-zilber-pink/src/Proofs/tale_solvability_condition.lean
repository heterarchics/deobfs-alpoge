import Proofs.valuation_splitting_etale

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.matrix_degree_bounded
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : transcendental_witness p} {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {M : ℕ} (a : refined_local_solution_data v C s M) (b : refined_local_solution_data v C s 3)
  {B : Type} [CommRing B] (ι : a.R →+* B) (is_pull_family : (B →+* v.V) → vec_2 D.n ℝ → sq_matrix D.n ℚ → Prop) (g : Fin (C.r 3) → B)
def weight_pair_condition (k e : ℕ) (i : Fin (C.r 3)) (𝓗 : Set (sq_matrix D.n ℚ)) : Prop :=
  ι.Finite ∧ IsRegular (p : B) ∧ (Localization.awayMap ι p).Etale ∧ IsIntegrallyClosedIn B (Localization.Away (p : B)) ∧
    (∀ x y E, a.is_pull_family x y E → ∀ β ∈ 𝓗, ∃! x', RingHom.comp x' ι = x ∧ is_pull_family x' y β) ∧
    (∀ x' y E, a.is_pull_family (RingHom.comp x' ι) y E → ∃ β ∈ 𝓗, ∀ β', is_pull_family x' y β' ↔ ∃ γ ∈ D.tag_of 3, β' = map_int_to_rat γ.1 * β) ∧
    (∀ x' y β, is_pull_family x' y β → ∀ l, (x' (g l) : ℂ) * (D.twisted_determinant (le_pow_base_bound β) y ^ k * C.θ 3 y i) = p ^ e * C.θ 3 (transpose_2 β y) l) ∧
    ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (x' : B →+* O),
      ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x' (g l) ≠ 0 ∧ ∀ l', x' (g l) ∣ x' (g l')
def comparison_condition (i : Fin (C.r 3)) (f : Fin (C.r 3) → b.R) : Prop := ∃ (e n : ℕ) (u : Fin n → B) (w : Fin n → sq_matrix s.N b.R),
  (∀ x' ψ y β E E', is_pull_family x' y β → a.is_pull_family (x'.comp ι) y E → b.is_pull_family ψ (transpose_2 β y) E' →
    ((p : ℂ) ^ e) • (E' * le_pow_base_bound β) = (∑ k, x' (u k) • (w k).map ψ).map (fun z => (z : ℂ)) * E) ∧
  ∀ (A : Type) [CommRing A] (x' : B →+* A) (ψ : b.R →+* A), IsRegular (p : A) → IsHausdorff (Ideal.span {(p : A)}) A →
    (∀ l, x' (g l) = x' (g i) * ψ (f l)) → ∀ c, c = ∑ k, x' (u k) • (w k).map ψ → strict_weight_vanishing c ∧ commutation_scaling_condition s ((p : A) ^ e) c ∧
      ∀ d : Derivation ℤ A A, c.map d + c * ad s.L A (∑ j, d (x' (ι (a.t j))) • fun r => x' (ι (a.A j r))) =
        ad s.L A (∑ j, d (ψ (b.t j)) • fun r => ψ (b.A j r)) * c
variable (v C s) {l : ℕ} (H : frobenius_lift_framework.graded_structure s.N l)
structure coherent_family_structure (δ : sq_matrix D.n ℚ) (𝒜 : ∀ M, Set (refined_local_solution_data v C s M))
    (Φ : ∀ {M} (a : refined_local_solution_data v C s M), (a.R →+* a.R) → sq_matrix s.N a.R) : Prop extends big_structure_with_etale_algebras_and_frobenius_conditions v C s H δ 𝒜 Φ where
  meet : ∀ M, ∀ a ∈ 𝒜 M, ∀ b ∈ 𝒜 M, ∀ x x' y E E', a.is_pull_family x y E → b.is_pull_family x' y E' → ∃ c ∈ 𝒜 M, ∃ η η' g g' x'',
    Over c a η g 1 ∧ Over c b η' g' 1 ∧ RingHom.comp x'' η = x ∧ RingHom.comp x'' η' = x' ∧ ∃ E'', c.is_pull_family x'' y E''
  uniform_stability_bound : ∃ k : ℕ, ∀ M j 𝓗, Stab v C j 𝓗 → ∀ a ∈ 𝒜 M, ∀ i f, total_variable_type a i f → ∃ (B : Type) (_ : CommRing B) (ι : a.R →+* B),
    ∃ is_pull_family e g, weight_pair_condition a ι is_pull_family g k e i 𝓗 ∧ ∀ b ∈ 𝒜 3, ∀ i' f', total_variable_type b i' f' → comparison_condition a b ι is_pull_family g i' f'
def main_solvability_condition (S : zeta_measure_structure) : Prop := ∀ D c 𝔱, growth_param_conditions D c 𝔱 → ∀ m : ℕ, 0 < m → ∃ (s : CoefficientData) (l : ℕ) (H : frobenius_lift_framework.graded_structure s.N l) (μ : Fin l → ℤ)
  (r N₀ : ℕ) (f : Polynomial ℤ), s.L = H.L ∧ algebraic_group_decomposition.Std H ∧ (∀ i, ((s.w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ μ) ∧ r.Prime ∧ ¬ r ∣ 3 * m ∧
  0 < N₀ ∧ 3 * m * r ∣ N₀ ∧ f.Monic ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ v : transcendental_witness p, (∀ M ∈ admissible_moduli D.n p, ramification_controlled_set v (S.C D) M 0) ∧
    ((f.map (Int.castRingHom (ZMod p))).Splits → ∃ δ, span_condition_with_coprimality_and_red v (S.C D) r (3 * m) c 𝔱 δ ∧
      (IsAdicComplete (Ideal.span {(p : v.V)}) v.V → ∃ 𝒜 Φ, coherent_family_structure v (S.C D) s H δ 𝒜 Φ))

end almost_complex_lattice_automorphic.matrix_degree_bounded
