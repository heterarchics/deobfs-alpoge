module
public import Proofs.fast_growing_dependence_bounds

@[expose] public section

noncomputable section
namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding
open Fintype (card)

def eval_multivar_poly_at_point {τ R : Type} [CommRing R] (w : τ → R) (x : R) (ν : Polynomial (MvPolynomial τ ℤ)) : R :=
  ν.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom x

def has_degree_bound_vanishing (g : ℕ) {τ R : Type} [CommRing R] (w : τ → R) (x : R) : Prop :=
  ∃ ν : Polynomial (MvPolynomial τ ℤ), bounded_univariate_poly_of_mv g ν ∧ (∃ k, aeval w (ν.coeff k) ≠ 0) ∧ eval_multivar_poly_at_point w x ν = 0

def set_has_degree_bound (g : ℕ) {ι : Type} (S : Set (MvPolynomial ι ℤ)) : Prop := ∀ q ∈ S, bounded_height_number_field_structure g q

def common_zeros_of_set {ι R : Type} [CommRing R] (S : Set (MvPolynomial ι ℤ)) (x : ι → R) : Prop := ∀ q ∈ S, aeval x q = 0

def good_point_with_nonzero_eval {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (x : ι → WittVector p K) : Prop := common_zeros_of_set S x ∧ (aeval x D).coeff 0 ≠ 0

structure decomposition_data_ball_containment_transcendence (ι : Type) where
  T : Finset ι
  ν : {l // l ∉ T} → Polynomial (MvPolynomial T ℤ)
  E : MvPolynomial ι ℤ

namespace decomposition_data_ball_containment_transcendence
variable {ι : Type} (𝒟 : decomposition_data_ball_containment_transcendence ι)

def rel (l : {l // l ∉ 𝒟.T}) : MvPolynomial ι ℤ := eval_multivar_poly_at_point (fun i : 𝒟.T => X i.1) (X l.1) (𝒟.ν l)

variable [Fintype ι] [DecidableEq ι]

def derivative_product : MvPolynomial ι ℤ := ∏ l, eval_multivar_poly_at_point (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l))

def lead : MvPolynomial ι ℤ := ∏ l, rename Subtype.val (𝒟.ν l).leadingCoeff

structure field_extension_data (g : ℕ) : Prop where
  card_le : card ι ≤ g
  bounded : ∀ l, bounded_univariate_poly_of_mv g (𝒟.ν l)
  pos : ∀ l, 0 < (𝒟.ν l).natDegree
  field_ext_data_3 : bounded_height_number_field_structure g 𝒟.E
  wronskian_dvd_e : 𝒟.derivative_product ∣ 𝒟.E
  lead_dvd_e : 𝒟.lead ∣ 𝒟.E

omit [Fintype ι] [DecidableEq ι] in
structure dual_vector_structure {F : Type} [CommRing F] (t : ι → F) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) : Prop where
  zero : common_zeros_of_set (Set.range 𝒟.rel) t
  ne_zero : aeval t 𝒟.E ≠ 0
  dvd : D ∣ 𝒟.E
  inside : ∀ (R : Type) [CommRing R] [IsDomain R] (x : ι → R), common_zeros_of_set (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 →
    common_zeros_of_set S x
end decomposition_data_ball_containment_transcendence

def division_with_coefficient_bound : Prop := ∀ (τ : Type) (g e j : ℕ) (ν : Polynomial (MvPolynomial τ ℤ)), bounded_univariate_poly_of_mv g ν →
  0 < ν.natDegree → j ≤ e → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ e * Polynomial.X ^ j = q * ν + r ∧ r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      (∀ k, bounded_height_number_field_structure (e * (g + 1)) (q.coeff k) ∧ bounded_height_number_field_structure (e * (g + 1)) (r.coeff k)) ∧ (j < ν.natDegree → q = 0)

def elimination_step_ball_containment_transcendence : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (t : ι → F),
  bounded_algebraic_dependence g (fun l : T => t l) → ∃ i ∈ T, has_degree_bound_vanishing g (fun l : T.erase i => t l) (t i)

def hensel_lift_witt_vector_ball_containment_transcendence : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (ν : Polynomial (WittVector p K)) (a : K), ν.leadingCoeff.coeff 0 ≠ 0 → ν.eval₂ WittVector.constantCoeff a = 0 →
    (Polynomial.derivative ν).eval₂ WittVector.constantCoeff a ≠ 0 → ∃ y, ν.eval y = 0 ∧ y.coeff 0 = a

variable (G : ℕ → ℕ)

def division_with_growth_bound : Prop := ∀ (τ : Type) (g : ℕ) (ν h : Polynomial (MvPolynomial τ ℤ)), bounded_univariate_poly_of_mv g ν →
  bounded_univariate_poly_of_mv g h → 0 < ν.natDegree → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ g * h = q * ν + r ∧ r.natDegree < ν.natDegree ∧ bounded_univariate_poly_of_mv (G g) r

def resultant_elimination : Prop := ∀ (τ β : Type) [Fintype β] (g : ℕ) (ν : β → Polynomial (MvPolynomial τ ℤ))
  (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)), card β ≤ g → (∀ b, bounded_univariate_poly_of_mv g (ν b) ∧ 0 < (ν b).natDegree) →
  bounded_univariate_poly_of_mv g h → h.Monic → ∃ (χ : Polynomial (MvPolynomial τ ℤ)) (e : ℕ), bounded_univariate_poly_of_mv (G g) χ ∧
    χ.leadingCoeff = (∏ b, (ν b).leadingCoeff) ^ e ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (w : τ → R) (x : β → R)
      (z : R), (∀ b, eval_multivar_poly_at_point w (x b) (ν b) = 0) → eval_multivar_poly_at_point (Sum.elim x w) z h = 0 → eval_multivar_poly_at_point w z χ = 0

def logHeight_reduction : Prop := ∀ (τ F : Type) [Field F] [CharZero F] (g : ℕ) (w : τ → F) (x : F), has_degree_bound_vanishing g w x →
  ∃ ν : Polynomial (MvPolynomial τ ℤ), bounded_univariate_poly_of_mv (G g) ν ∧ 0 < ν.natDegree ∧ aeval w ν.leadingCoeff ≠ 0 ∧
    eval_multivar_poly_at_point w x ν = 0 ∧ eval_multivar_poly_at_point w x (Polynomial.derivative ν) ≠ 0

def transcendence_height_bounds : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (i : ι)
  (t : ι → F) (x : F), i ∈ T → has_degree_bound_vanishing g (fun l : T.erase i => t l) (t i) → has_degree_bound_vanishing g (fun l : T => t l) x →
    has_degree_bound_vanishing (G g) (fun l : T.erase i => t l) x

def finite_bounded_set : Prop := ∀ (ι : Type) [Fintype ι] (g : ℕ), card ι ≤ g →
  ∃ s : Finset (MvPolynomial ι ℤ), s.card ≤ G g ∧ ∀ q, bounded_height_number_field_structure g q → q ∈ s

def main_decomposition_theorem_ball_containment_transcendence : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F) (T : Finset ι), card ι ≤ g → set_has_degree_bound g S →
  bounded_height_number_field_structure g D → common_zeros_of_set S t → aeval t D ≠ 0 → (∀ l ∉ T, has_degree_bound_vanishing g (fun i : T => t i) (t l)) →
    (∃ 𝒟 : decomposition_data_ball_containment_transcendence ι, 𝒟.field_extension_data (G g) ∧ 𝒟.dual_vector_structure t S D) ∨ bounded_algebraic_dependence (G g) fun i : T => t i

def base_nonvanishing_transfer : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F), card ι ≤ g → set_has_degree_bound g S → bounded_height_number_field_structure g D →
  common_zeros_of_set S t → aeval t D ≠ 0 → ∃ 𝒟 : decomposition_data_ball_containment_transcendence ι, 𝒟.field_extension_data (G g) ∧ 𝒟.dual_vector_structure t S D

def embedding_transfer_property {μ ι : Type} [Fintype μ] [Fintype ι] (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F),
    card μ + card ι ≤ g → set_has_degree_bound g S → bounded_height_number_field_structure g D → common_zeros_of_set S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), set_has_degree_bound (G g) S' ∧ bounded_height_number_field_structure (G g) D' ∧
      common_zeros_of_set S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
        [CharP K p] (y : μ → WittVector p K), good_point_with_nonzero_eval S' D' y → ∃ x, good_point_with_nonzero_eval S D x ∧ x ∘ e = y

def option_embedding_transfer : Prop := ∀ (μ : Type) [Fintype μ], embedding_transfer_property G (some : μ → Option μ)

def all_embedding_transfer : Prop := ∀ (μ ι : Type) [Fintype μ] [Fintype ι] (e : μ → ι), embedding_transfer_property G e

def lift_preserves_property_a_ball_containment_transcendence : Prop := division_with_coefficient_bound → ∀ G G', Lift G G' → division_with_growth_bound G'
def main_implication_chain_two_weighted_degree_support : Prop := division_with_coefficient_bound → ∀ G G', Lift G G' → resultant_elimination G'
def lift_preserves_property_c_ball_containment_transcendence : Prop := ∀ G G', Lift G G' → logHeight_reduction G'
def lift_preserves_property_d_prop : Prop := ∀ G G', Lift G G' → resultant_elimination G → logHeight_reduction G → transcendence_height_bounds G'
def lift_preserves_property_e_ball_containment_transcendence_3 : Prop := ∀ G G', Lift G G' → finite_bounded_set G'
def witt_vector_ideal_bounds : Prop := ∀ G G', Lift G G' → resultant_elimination G → logHeight_reduction G → finite_bounded_set G → main_decomposition_theorem_ball_containment_transcendence G'
def prop_implication_i_schanuel_main : Prop := elimination_step_ball_containment_transcendence → ∀ G G', level_relation 1 G G' → transcendence_height_bounds G → main_decomposition_theorem_ball_containment_transcendence G → base_nonvanishing_transfer G'
def shifted_valuation_coefficients : Prop := hensel_lift_witt_vector_ball_containment_transcendence → ∀ G G', Lift G G' → division_with_growth_bound G → resultant_elimination G → logHeight_reduction G →
  finite_bounded_set G → option_embedding_transfer G'
def projection_implies_all_embedding_transfer : Prop := ∀ G G', level_relation 1 G G' → option_embedding_transfer G → all_embedding_transfer G'

end bounded_height_framework.linear_recurrence_and_polynomial_bounds.algebraic_independence_bounding
