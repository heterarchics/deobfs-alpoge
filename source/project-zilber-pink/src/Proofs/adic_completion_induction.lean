import Proofs.padic_lift_structure

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.weight_decomposition_data
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2
open frobenius_lift_framework (graded_structure)

section
variable (p : ℕ) {n l m : ℕ} (H : graded_structure n l) (μ : Fin l → ℤ) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) {R S B : Type} [CommRing R] [CommRing S] [CommRing B]
def PerfectoidData (t : Fin m → R) : Prop := p_adic_complete_regular p R ∧ IsDomain (R ⧸ Ideal.span {(p : R)}) ∧
  ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ Ideal.span {(p : R)}, f.Etale ∧ ∀ i, f (.X i) = Ideal.Quotient.mk _ (t i)
def good_point_structure_analytic_rigidity_jet_transfer (η : R →+* S) (h : R) : Prop := p_adic_complete_regular p S ∧ IsUnit (η h) ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
  ∀ s, ∃ (k : ℕ) (r : R), (p : S) ∣ η h ^ k * s - η r
def polynomial_data_structure (η : R →+* S) (s : S) : Prop := ∃ P : Polynomial R, P ≠ 0 ∧ P.eval₂ η s = 0
def has_unit_determinant_submatrix (a : matrix_inverse_data n m R) : Prop := ∃ e : Fin m ≃ {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}, IsUnit (of fun i j => a.A i (e j).1).det
def height_growth_structure {V : ValuationSubring ℂ} {r : ℕ} (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R) (x' : B →+* V) : Prop :=
  x' (g i) ≠ 0 ∧ ∀ j, ∃ F, x' (g j) = x' (g i) * F ∧ ¬ IsUnit (F - x' (ι (F₀ j)))
end
def inductive_hypothesis_master_statement : Prop := ∀ (p m : ℕ) (R : Type) [CommRing R] (t : Fin m → R), p.Prime → PerfectoidData p t → Prime (p : R) ∧ IsDomain R ∧
  IsIntegrallyClosed R ∧ frame_structure_pade_approximation_main p t ∧ (∃ φ : R →+* R, Lift p φ) ∧ ∀ (S : Type) [CommRing S] (η : R →+* S) h, good_point_structure_analytic_rigidity_jet_transfer p η h →
    PerfectoidData p (η ∘ t) ∧ Function.Injective η ∧ ∀ (A : Type) [CommRing A] (I : Ideal A) (x : R →+* A), IsAdicComplete I A → (p : A) ∈ I →
      IsUnit (x h) → ∃! x' : S →+* A, x'.comp η = x
def uniform_in_R (Q : ∀ (_ : ℕ) {n l m : ℕ} (_ : graded_structure n l) (_ : Fin l → ℤ) (_ : algebraic_group_decomposition.lie_algebra_basis_structure l) {R S : Type} [CommRing R] [CommRing S],
    matrix_inverse_data n m R → matrix_inverse_data n m S → (R →+* S) → Prop) : Prop := uniform_predicate_for_all_primes fun p _ _ H μ Λ _ => ∀ m (R S : Type) [CommRing R] [CommRing S]
  (a : matrix_inverse_data _ m R) (b : matrix_inverse_data _ m S) η, padic_data_structure p H Λ a → has_unit_determinant_submatrix H μ Λ a → PerfectoidData p a.t → Q p H μ Λ a b η
def algebra_extension_step : Prop := uniform_in_R fun p _ _ _ H μ Λ R S _ _ a b η => ∀ h, b.base_change_data p H μ Λ → good_point_structure_analytic_rigidity_jet_transfer p η h →
  (∀ i, η (a.t i) = b.t i ∧ ∀ c, η (a.A i c) = b.A i c) → (∀ e : ℕ, 0 < e → ∃ c : ℕ, ∀ I, ∃ Q : sq_matrix _ R,
    p ^ (c + (∑ i, I i) / e) • cons_vector H a (product_eval I) = (∏ i, (I i).factorial) • Q) ∧
  ((∀ i, polynomial_data_structure η (b.φ (b.t i))) → (∀ i j, polynomial_data_structure η (b.G i j)) → ∀ φ, Lift p φ → ∃ G φ', matrix_inverse_data.base_change_data p H μ Λ { a with φ := φ, G := G } ∧
    Lift p φ' ∧ φ'.comp η = η.comp φ ∧ is_eisenstein_conjugate p H b φ' (.id S) (G.map η))
def uniqueness_part_inductive_claim : Prop := uniform_in_R fun p _ _ _ H μ Λ R S _ _ a b η => ∀ g, padic_data_structure p H Λ b → has_unit_determinant_submatrix H μ Λ b → PerfectoidData p b.t → weight_condition_and_lattice_diff H Λ g → strict_weight_vanishing H μ g →
  (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H b a (b.d i) (.id S) η g) → IsUnit (of fun i j => b.d i (η (a.t j))).det ∧ (∀ r, (p : S) ∣ η r → (p : R) ∣ r) ∧
    (∀ φ, Lift p φ → ∃ φ', Lift p φ' ∧ φ'.comp η = η.comp φ) ∧ ∀ (V : Type) [CommRing V] [IsLocalRing V] (x x' : S →+* V),
      IsHausdorff (Ideal.span {(p : V)}) V → (∀ f, ¬ IsUnit (x' f - x f)) → x'.comp η = x.comp η → x' = x
def valuation_agreement_on_range : Prop := strong_induction_scheme fun p _ _ _ H μ Λ R _ a A _ => (∀ m' (b : matrix_inverse_data _ m' A) (η : R →+* A) g G, b.base_change_data p H μ Λ →
    (∀ i, derivation_compatibility_condition_p_adic_valuation_galois_2 H b a (b.d i) (.id A) η g) → is_eisenstein_conjugate p H a b.φ η G → commutes_with_all_tovs b.φ b.G G g → ∀ (B : Type) [CommRing B] (ψ : B →+* B) x G₁ G₂,
      p_adic_complete_regular p B → Lift p ψ → is_eisenstein_conjugate p H b ψ x G₁ → is_eisenstein_conjugate p H a ψ (x.comp η) G₂ → commutes_with_all_tovs ψ G₁ G₂ (g.map x)) ∧
  (∀ (φ : A →+* A) x, x.comp a.φ = φ.comp x → is_eisenstein_conjugate p H a φ x (a.G.map x)) ∧
  (∀ (φ : A →+* A) x G G' g, p_adic_complete_regular p A → Lift p φ → is_eisenstein_conjugate p H a φ x G → index_type_third_coproduct p H μ Λ G' → weight_condition_and_lattice_diff H Λ g → strict_weight_vanishing H μ g → commutes_with_all_tovs φ G' G g →
    (strict_weight_vanishing H μ G ↔ strict_weight_vanishing H μ G') ∧ ∃ w : Aˣ, (p : A) ∣ restricted_submatrix_determinant H μ G' - w * x (restricted_submatrix_determinant H μ a.G)) ∧
  (strict_weight_vanishing H μ a.G → IsUnit (restricted_submatrix_determinant H μ a.G)) ∧
  (IsUnit (restricted_submatrix_determinant H μ a.G) → ∃! φ, Lift p φ ∧ ∃ G, is_eisenstein_conjugate p H a φ (.id R) G ∧ strict_weight_vanishing H μ G)
def def_covering_existence : Prop := ∀ (p r : ℕ) (R B : Type) [CommRing R] [CommRing B] (ι : R →+* B) (g : Fin r → B) (i : Fin r) (F₀ : Fin r → R)
  (V : ValuationSubring ℂ) (𝒳 : Set (R →+* V)), p.Prime → p_adic_complete_regular p R → Prime (p : R) → V.valuation p < 1 → ι.Finite → IsRegular (p : B) →
  (Localization.awayMap ι p).Etale → (∀ x' : B →+* V, ∃ j, x' (g j) ≠ 0) → (∀ f, ¬ (p : R) ∣ f → ∃ x ∈ 𝒳, IsUnit (x f)) →
  (∀ x ∈ 𝒳, ∃! x' : B →+* V, x'.comp ι = x ∧ height_growth_structure ι g i F₀ x') → ∃ h, ¬ (p : R) ∣ h ∧ ∀ (S : Type) [CommRing S] (η : R →+* S),
    p_adic_complete_regular p S → IsUnit (η h) → (∀ f, ¬ (p : S) ∣ f → ∃ y : S →+* V, y.comp η ∈ 𝒳 ∧ IsUnit (y f)) →
    ∃ (s : B →+* S) (F : Fin r → S), s.comp ι = η ∧ (∀ j, s (g j) = s (g i) * F j ∧ (p : S) ∣ F j - η (F₀ j)) ∧
      (∀ y : S →+* V, y.comp η ∈ 𝒳 → height_growth_structure ι g i F₀ (y.comp s)) ∧ ∃ v ∈ η.range ⊔ Subring.closure (Set.range F), IsRegular v ∧
        ∀ β, v * s β ∈ η.range ⊔ Subring.closure (Set.range F)

end almost_complex_lattice_automorphic.weight_decomposition_data
