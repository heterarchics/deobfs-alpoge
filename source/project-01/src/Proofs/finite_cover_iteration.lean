import Proofs.analytic_galois_covering
import Proofs.analytic_ball_growth

set_option autoImplicit false
noncomputable section
namespace analytic_growth_bounds_2.bounded_by_m
open Filter Topology Metric MvPolynomial reduction_valuation_roth
open Function (Injective Surjective Bijective)
open analytic_galois_covering.approx_def (E admits_quadratic_bound orbit_boundedness)

def zero_set_of_ideal {ι : Type} (I : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) := {x | I ≤ witt_ideal ℂ x}
structure finite_cover_structure {ι κ : Type} [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ)) (f : (ι → ℂ) → κ → ℂ)
    (N : ℕ) (w : MvPolynomial κ ℂ) : Prop where
  ne : w ∉ J
  maps : Continuous f ∧ Set.MapsTo f (zero_set_of_ideal I) (zero_set_of_ideal J)
  card : ∀ x ∈ zero_set_of_ideal J, eval x w ≠ 0 → {y ∈ zero_set_of_ideal I | f y = x}.Finite ∧ {y ∈ zero_set_of_ideal I | f y = x}.ncard = N
  lift : ∀ n a r (s : E n → κ → ℂ), height_growth_analytic s a r → (∀ z ∈ ball a r, s z ∈ zero_set_of_ideal J ∧ eval (s z) w ≠ 0) → ∃ σ : Fin N → E n → ι → ℂ,
    (∀ j, height_growth_analytic (σ j) a r) ∧ ∀ z ∈ ball a r, Injective (σ · z) ∧ Set.range (σ · z) = {y ∈ zero_set_of_ideal I | f y = s z}
  hermitian_norm : ∀ P, ∃ Q, (P ∉ I → Q ∉ J) ∧ (∀ y ∈ zero_set_of_ideal I, eval y P = 0 → eval (f y) Q = 0) ∧
    ∀ x ∈ zero_set_of_ideal J, eval x w ≠ 0 → eval x Q = ∏ᶠ y ∈ {y ∈ zero_set_of_ideal I | f y = x}, eval y P
def complement_existence_property : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (I : Ideal (MvPolynomial ι ℂ)) (J : Ideal (MvPolynomial κ ℂ))
  (f : κ → MvPolynomial ι ℂ), I.IsPrime → IsIntegrallyClosed (MvPolynomial κ ℂ ⧸ J) → (∀ P, P ∈ J ↔ bind₁ f P ∈ I) →
  (∀ i, ∃ χ : Polynomial (MvPolynomial κ ℂ), χ.Monic ∧ χ.eval₂ (bind₁ f).toRingHom (X i) ∈ I) →
    ∃ N w, 0 < N ∧ finite_cover_structure I J (fun y k => eval y (f k)) N w
def bounded_height_difference : Prop := (∀ (ι κ μ : Type) [Fintype ι] [Fintype κ] [Fintype μ] I J (K : Ideal (MvPolynomial μ ℂ)) (f : (ι → ℂ) → κ → ℂ) g N N' w w',
    K.IsPrime → finite_cover_structure I J f N w → finite_cover_structure J K g N' w' → ∃ w'', finite_cover_structure I K (g ∘ f) (N' * N) w'') ∧
  ∀ (ι : Type) [Fintype ι] n I (f : (ι → ℂ) → E n) N w (s : E n → ι → ℂ) z, finite_cover_structure I ⊥ f N w → eval z w ≠ 0 → ContinuousAt s z →
    (∀ᶠ u in 𝓝 z, s u ∈ zero_set_of_ideal I ∧ f (s u) = u) → map s (𝓝 z) = 𝓝[zero_set_of_ideal I] s z
variable (S : graded_system ℂ)
abbrev t (x : S.ι → ℂ) : E S.n := x ∘ Sum.inl
structure iteration_data (N e : ℕ) : Prop where
  le : S.d ≤ N ∧ 0 < e
  F : ∀ i, ∃ w, finite_cover_structure S.I S.I S.primrec_fst_of_tuple^[i] (N ^ i) w
  T : ∀ i, ∃ w, finite_cover_structure S.I ⊥ (t S ∘ S.primrec_fst_of_tuple^[i]) (e * N ^ i) w
  summable_partial_products : ∃ C ≥ (1 : ℝ), ∀ i, ∀ y ∈ zero_set_of_ideal S.I, ‖y‖ ^ S.d ^ i ≤ C ^ S.d ^ i * ‖t S (S.primrec_fst_of_tuple^[i] y)‖
def iteration_data_exists : Prop := ∀ S : graded_system ℂ, ∃ N e, iteration_data S N e
def induction_on_iteration_data (P : graded_system ℂ → ℕ → Prop) : Prop := ∀ S N e, iteration_data S N e → P S N
def local_section_family (i : ℕ) (a : E S.n) (r : ℝ) {J : Type} (σ : J → E S.n → S.ι → ℂ) : Prop := (∀ j, height_growth_analytic (σ j) a r) ∧
  ∀ z ∈ ball a r, Injective (σ · z) ∧ ∀ j, σ j z ∈ zero_set_of_ideal S.I ∧ t S (S.primrec_fst_of_tuple^[i] (σ j z)) = z
def auxiliary_sequence_data (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) : Prop := 0 < r ∧ height_growth_analytic s a r ∧ ∀ z ∈ ball a r, s z ∈ zero_set_of_ideal S.I ∧ t S (s z) = z
def smooth_fiber_analysis : Prop := induction_on_iteration_data fun S N => ∀ P ∉ S.I, ∃ C : ℝ, ∀ i a (r δ : ℝ) (J : Type) [Fintype J] σ, 0 < δ → δ ≤ r → local_section_family S i a r σ →
  (∀ j : J, ∃ z ∈ ball a (r - δ), eval (σ j z) P = 0) → (Fintype.card J : ℝ) ≤ C * (N / S.d) ^ i * (r / δ) ^ (2 * S.n)
def real_span_of_B : Prop := induction_on_iteration_data fun S N => ∀ P ∉ S.I, ∃ W ∉ S.I, ∀ a r s, auxiliary_sequence_data S a r s → (∀ z ∈ ball a r, eval (s z) W ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
  ∃ (m : ℕ) (σ : Fin m → E S.n → S.ι → ℂ), 3 * N ^ i ≤ 4 * m ∧ local_section_family S i a (r / 32) σ ∧ ∀ j, ∀ z ∈ ball a (r / 32),
    S.primrec_fst_of_tuple^[i] (σ j z) = s z ∧ ‖σ j z - σ j a‖ ≤ ε ∧ ∀ k ≤ i, eval (S.primrec_fst_of_tuple^[k] (σ j z)) P ≠ 0
def index_type_a_index_type_construction (Q : S.R) (D : ℝ) : Prop := 1 ≤ D ∧ ∃ K : ℝ, ∃ w ∉ S.I, ∀ x ∈ zero_set_of_ideal S.I, eval x w ≠ 0 → ‖eval x Q‖ ≤ K * (1 + ‖x‖) ^ D
def global_growth_estimate : Prop := induction_on_iteration_data fun S _ => ∀ (a : E S.n) (ρ R : ℝ), 0 < ρ → ∃ C > (0 : ℝ), ∀ Q D (M : ℝ), index_type_a_index_type_construction S Q D →
  (∀ y ∈ zero_set_of_ideal S.I, t S y ∈ ball a ρ → ‖eval y Q‖ ≤ M) → ∀ y₀ ∈ zero_set_of_ideal S.I, ‖y₀‖ ≤ R → ‖eval y₀ Q‖ ≤ M * Real.exp (C * D)
def local_density_estimate : Prop := induction_on_iteration_data fun S _ => ∃ Δ ∉ S.I, ∀ x ∈ zero_set_of_ideal S.I, eval x Δ ≠ 0 → ∀ V ∈ 𝓝[zero_set_of_ideal S.I] x, ∀ R : ℝ, ∃ C > (0 : ℝ), ∀ Q D, index_type_a_index_type_construction S Q D →
  ∀ y₀ ∈ zero_set_of_ideal S.I, ‖y₀‖ ≤ R → ∃ y ∈ V, y ∈ zero_set_of_ideal S.I ∧ ‖eval y₀ Q‖ ≤ ‖eval y Q‖ * Real.exp (C * D)
def one_step_reduction : Prop := induction_on_iteration_data fun S N => ∀ w, finite_cover_structure S.I S.I S.primrec_fst_of_tuple N w → ∀ᶠ R : ℝ in atTop, ∃ C > (0 : ℝ), ∀ Q Q' D, index_type_a_index_type_construction S Q D →
  (∀ x ∈ zero_set_of_ideal S.I, eval x w ≠ 0 → eval x Q' = ∏ᶠ y ∈ {y ∈ zero_set_of_ideal S.I | S.primrec_fst_of_tuple y = x}, eval y Q) → index_type_a_index_type_construction S Q' (D * (N / S.d)) ∧
    ∀ y₀ ∈ zero_set_of_ideal S.I, ‖y₀‖ ≤ R → ∃ y₁ ∈ zero_set_of_ideal S.I, ‖y₁‖ ≤ R ∧ (‖eval y₀ Q‖ * Real.exp (-(C * D))) ^ N ≤ ‖eval y₁ Q'‖
def fibering_condition : Prop := induction_on_iteration_data fun S N => ∀ᶠ R : ℝ in atTop, ∃ C : ℝ, ∀ P : S.R, ∀ y₀ ∈ zero_set_of_ideal S.I, ‖y₀‖ ≤ R → ∀ a r s, auxiliary_sequence_data S a r s → ∀ᶠ i in atTop, ∃ z ∈ ball a r,
  {y ∈ zero_set_of_ideal S.I | S.primrec_fst_of_tuple^[i] y = s z}.Finite ∧ (∀ y ∈ zero_set_of_ideal S.I, S.primrec_fst_of_tuple^[i] y = s z → ‖y‖ ≤ R) ∧ ∀ T > (0 : ℝ),
    ({y ∈ zero_set_of_ideal S.I | S.primrec_fst_of_tuple^[i] y = s z ∧ ‖eval y P‖ < ‖eval y₀ P‖ * Real.exp (-(T * (P.totalDegree + 1)))}.ncard : ℝ) * T ≤ C * N ^ i
def nonzero_variety (h : S.R) (i : ℕ) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) (g : E S.n → E S.n) : Prop :=
  height_growth_analytic g a r ∧ ∀ z ∈ ball a r, g z ∈ ball a' (r' / 8) ∧ S.primrec_fst_of_tuple^[i] (s' (g z)) = s z ∧ ∀ k ≤ i, eval (S.primrec_fst_of_tuple^[k] (s' (g z))) h ≠ 0
def root_coefficient_relations (N : ℕ) (h : S.R) (a : E S.n) (r : ℝ) (s : E S.n → S.ι → ℂ) (a' : E S.n) (r' : ℝ) (s' : E S.n → S.ι → ℂ) : Prop :=
  ∀ π > 0, ∃ c : ℕ, ∃ᶠ i in atTop, π ∣ i ∧ ∃ (m : ℕ) (g : Fin m → E S.n → E S.n), N ^ i ≤ c * m ∧ (∀ j, nonzero_variety S h i a r s a' r' s' (g j)) ∧
    ∀ z ∈ ball a r, Injective (g · z)
def local_analytic_fibration : Prop := induction_on_iteration_data fun S N => ∀ h ∉ S.I, ∃ a r s, auxiliary_sequence_data S a r s ∧ (∀ z ∈ ball a r, s z ≠ 0 ∧ map s (𝓝 z) = 𝓝[zero_set_of_ideal S.I] s z) ∧ root_coefficient_relations S N h a r s a r s
def contraction_fixed_point : Prop := ∀ n (a : E n) (r : ℝ) (g : E n → E n), 0 < r → height_growth_analytic g a r → Set.MapsTo g (ball a r) (ball a (r / 8)) →
  (∀ z ∈ ball a (r / 4), ‖fderiv ℂ g z‖ ≤ 1 / 2 ∧ ∀ z' ∈ ball a (r / 4), ‖g z - g z'‖ ≤ ‖z - z'‖ / 2) ∧ ∃ p ∈ ball a (r / 8), g p = p
def valuation_span_membership : Prop := induction_on_iteration_data fun S N => ∀ h a r s π g₀ p, auxiliary_sequence_data S a r s → root_coefficient_relations S N h a r s a r s → 0 < π → nonzero_variety S h π a r s a r s g₀ → p ∈ ball a r → g₀ p = p →
  ∀ q : E S.n → ℂ, AnalyticAt ℂ q p → (∀ᶠ x in 𝓝 p, (∃ i g, nonzero_variety S h (π * i) a r s a r s g ∧ g p = x) → q x = 0) → q =ᶠ[𝓝 p] 0
def final_contradiction : Prop := iteration_data_exists → local_analytic_fibration → contraction_fixed_point → filtration_from_valuation_bound → valuation_span_membership → orbit_boundedness

end analytic_growth_bounds_2.bounded_by_m
