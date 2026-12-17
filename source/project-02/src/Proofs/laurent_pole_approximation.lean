import Proofs.integral_covering_lifting_2
import Proofs.discriminant_fiber_algebra
import Proofs.integral_covering_lift
import Proofs.multiplicity_chart_invariance

noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
open integral_covering_and_lifting discriminant_fiber_algebra
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)

section
variable {g : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩}

abbrev shift_deriv (y : ℂ⸨X⸩) : ℂ⸨X⸩ := LaurentSeries.derivative ℂ y

def triple_from_pair (A : Subalgebra ℂ ℂ⸨X⸩) : Set ℂ⸨X⸩ := {ω | (∀ n < 0, ω.coeff n = 0) ∧ ∀ y ∈ A, (y * ω).coeff (-1) = 0}

def to_nat_primrec (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin g) : ℕ := Nat.nth (· ∈ C.cardinality_delta_norm_bounds) a

def inv_sq (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (a : Fin g) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ
  (PowerSeries.mk fun n => (if n + 1 = to_nat_primrec C a then 1 else 0) - (C.f (n + 1)).coeff (-(to_nat_primrec C a : ℤ)))

def reindexed_matrix_det (C C' : step_function_structure_matrix_step_filtration_foundations ℂ g) : ℂ := (Matrix.of fun a b => (inv_sq C a).coeff (to_nat_primrec C' b - 1 : ℤ)).det

def multiplicative_homomorphism_structure (φ a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩) : Prop := D ≠ 0 ∧ a.1 * shift_deriv φ.1 = (aeval φ D).1 * ω

def winding_number_integral (φ a : A) (D : ℂ[X]) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' x : adjoin_element_of_sequence φ T, ‖x.1 a / D.eval T‖ₑ ^ 2

def positive_definite_integral_identity (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧ ∀ (c : Fin g → ℂ) (φ a : C.ring)
  (D : ℂ[X]), φ.1.order < 0 → multiplicative_homomorphism_structure φ a D (∑ i, c i • inv_sq C i) → winding_number_integral φ a D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

end

def bundled_prop_structure_with_evaluation_and_reduction : Prop := ∀ (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g), C.good_hypotheses →
  (∀ a b, (inv_sq C a).coeff (to_nat_primrec C b - 1 : ℤ) = if a = b then 1 else 0) ∧
  (∀ ω : ℂ⸨X⸩, ω ∈ triple_from_pair C.ring ↔ ω = ∑ a, ω.coeff (to_nat_primrec C a - 1 : ℤ) • inv_sq C a) ∧
  (∑ a, to_nat_primrec C a = ∑ i ∈ C.cardinality_delta_norm_bounds, i ∧ StrictMono (to_nat_primrec C) ∧ range (to_nat_primrec C) = C.cardinality_delta_norm_bounds) ∧
  ∀ (C' : step_function_structure_matrix_step_filtration_foundations ℂ g) (μ : ℂˣ) Φ, C.matroid_isomorphism C' μ Φ → (∀ y, shift_deriv (Φ y) = Φ (shift_deriv y) * shift_deriv (Φ (HahnSeries.single 1 1))) ∧
    ∀ ω ∈ triple_from_pair C.ring, Φ ω * shift_deriv (Φ (HahnSeries.single 1 1)) ∈ triple_from_pair C'.ring

def polynomial_interpolation_coefficient : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f y : A), order_gap_property A γ → 0 < k → leading_term_at_k k φ.1 →
  leading_term_at_k (k + 1) f.1 → ∃ Q : ℂ[X], (∀ T, (adjoin_element_of_sequence φ T).ncard = k → ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y = Q.eval T) ∧
    ∀ n : ℤ, (y.1 * shift_deriv φ.1 * φ.1 ^ (-n - 1)).coeff (-1) = if 0 ≤ n then -Q.coeff n.toNat else 0

def valuation_implication_chain : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A) (ω : ℂ⸨X⸩), order_gap_property A γ → 0 < k → leading_term_at_k k φ.1 →
  leading_term_at_k (k + 1) f.1 → ((∀ y ∈ A, (y * ω).coeff (-1) = 0) → (∀ D, discriminant_divisibility_discriminant_fiber_algebra k φ D → ∃ a, multiplicative_homomorphism_structure φ a D ω) ∧
    ∀ a D y, multiplicative_homomorphism_structure φ a D ω → ∃ Q : ℂ[X], Q.coeff 0 = -(y.1 * ω / φ.1).coeff (-1) ∧
      ∀ᶠ T in cofinite, ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y * x a = D.eval T * Q.eval T) ∧
  ∀ a D, multiplicative_homomorphism_structure φ a D ω → (∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ adjoin_element_of_sequence φ T, x y * x a = D.eval T * Q.eval T) →
    ∀ y ∈ A, (y * ω).coeff (-1) = 0

def hydra_step_closure_properties : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k n : ℕ) (φ a : A), order_gap_property A γ → 0 < k → leading_term_at_k k φ.1 → a ≠ 0 →
  a.1.order = -n → ∃ c > (0 : ℝ), ∃ R, ∀ x : A →ₐ[ℂ] ℂ, R < ‖x φ‖ → c * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k ∧ c * ‖x a‖ ^ k ≤ ‖x φ‖ ^ n

def integrality_membership_criterion : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩), order_gap_property A γ → 0 < k →
  leading_term_at_k k φ.1 → leading_term_at_k (k + 1) f.1 → IsIntegrallyClosed A → multiplicative_homomorphism_structure φ a D ω → (winding_number_integral φ a D < ⊤ ↔ ω ∈ triple_from_pair A)

def quotient_map_properties : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ a φ' a' : A) (D D' : ℂ[X]) (ω : ℂ⸨X⸩), order_gap_property A γ →
  IsIntegrallyClosed A → φ.1.order < 0 → φ'.1.order < 0 → multiplicative_homomorphism_structure φ a D ω → multiplicative_homomorphism_structure φ' a' D' ω →
    winding_number_integral φ a D = winding_number_integral φ' a' D'

def weight_bound_properties : Prop := ∀ (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g), C.good_hypotheses → IsIntegrallyClosed C.ring → (∃ H, positive_definite_integral_identity C H) ∧
  ∀ (C' : step_function_structure_matrix_step_filtration_foundations ℂ g) (μ : ℂˣ) Φ H H', C.global_zeta_properties → C'.good_hypotheses → C.matroid_isomorphism C' μ Φ → positive_definite_integral_identity C H → positive_definite_integral_identity C' H' →
    H.det.re * ‖reindexed_matrix_det C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, to_nat_primrec C a) * H'.det.re

def analytic_family_of_curves {g : ℕ} (C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧ (C s).good_hypotheses

def determinant_lower_bound_near_zero : Prop := ∀ (g : ℕ) (C : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g), 0 < g → analytic_family_of_curves C → ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
  ∀ H, positive_definite_integral_identity (C s) H → c ≤ H.det.re

def growth_composition_bounds : Prop := ∀ (g : ℕ) (C C' : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g) (μ : ℂ → ℂˣ) (j w : ℕ), 0 < g → analytic_family_of_curves C' →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).good_hypotheses ∧ (C s).global_zeta_properties ∧ (C s).sub_equiv_mapped_inductive ∧ (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧
    ∃ Φ, (C s).matroid_isomorphism (C' s) (μ s) Φ) → AnalyticAt ℂ (fun s => reindexed_matrix_det (C' s) (C 0)) 0 ∧ ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      reindexed_matrix_det (C' s) (C 0) ≠ 0 ∧ ‖(μ s * reindexed_matrix_det (C' s) (C 0)) ^ w * (C s).c j w‖ ≤ M

def integrality_growth_bound : Prop := ∀ (g N : ℕ) (e : ℤ) (C C' : ℂ → step_function_structure_matrix_step_filtration_foundations ℂ g), 0 < g → full_reduction_structure_axioms C N e C' →
  (∀ s, (C s).good_hypotheses ∧ (C s).global_zeta_properties ∧ (C s).sub_equiv_mapped_inductive ∧ (C s).cardinality_delta_norm_bounds = (C 0).cardinality_delta_norm_bounds ∧ IsIntegrallyClosed (C s).ring) →
  ∃ v ≥ (0 : ℝ), (∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C s).c j w‖ * ‖s‖ ^ (w * (e / N + v)) ≤ M) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, positive_definite_integral_identity (C s) H →
      c * ‖s‖ ^ (2 * ((∑ a, to_nat_primrec (C 0) a : ℕ) * (e / N) - v)) ≤ H.det.re

section
variable {B Y : Type}

def fiber_construction_hahn_series_approximation (C : structure_with_polynomial_data B 1) (T : structure_with_polynomial_data Y 2) (q : Y → B) (x : B) : structure_with_polynomial_data Y 1 :=
  ⟨{y ∈ T.Ω | q y = x}, fun y _ => T.p y 1, MvPolynomial.aeval ![MvPolynomial.C (C.p x 0), MvPolynomial.X 0] T.Δ⟩

def omega_tprod (F : structure_with_polynomial_data Y 1) (N : ℕ) : structure_with_polynomial_data (Fin N → Y) N :=
  ⟨{y | ∀ j, y j ∈ F.Ω}, fun y j => F.p (y j) 0, ∏ j, MvPolynomial.rename (fun _ => j) F.Δ⟩

def joint_family_construction (C : structure_with_polynomial_data B 1) (T : structure_with_polynomial_data Y 2) (q : Y → B) (N : ℕ) : structure_with_polynomial_data (B × (Fin N → Y)) (N + 1) :=
  ⟨{z | z.1 ∈ C.Ω ∧ ∀ j, z.2 j ∈ T.Ω ∧ q (z.2 j) = z.1}, fun z => Fin.cons (C.p z.1 0) fun j => T.p (z.2 j) 1,
    MvPolynomial.rename (fun _ => 0) C.Δ * ∏ j : Fin N, MvPolynomial.rename ![0, j.succ] T.Δ⟩

def alternation_sum {g l : ℕ} (F : (Fin (l * g) → Y) → ℂ) (y : Fin g → Y) : ℂ := ∑ σ : Fin l → Equiv.Perm (Fin g),
  (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) * F fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

variable [TopologicalSpace B] [TopologicalSpace Y]

def positive_definite_span_condition {g : ℕ} (F : structure_with_polynomial_data Y 1) (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧
  (∀ i, F.monodromy_around_circle (h i)) ∧ (∀ f ∈ F.submatrix_adjugate_row 0, ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, f y = ∑ i, c i * h i y) ∧
    ∀ c : Fin g → ℂ, F.top_val (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

def valid_fibration_data (C : structure_with_polynomial_data B 1) (T : structure_with_polynomial_data Y 2) (q : Y → B) : Prop := C.valid_branch_chart ∧ T.valid_branch_chart ∧ ContinuousOn q T.Ω ∧
  (∀ y ∈ T.Ω, q y ∈ C.Ω ∧ T.p y 0 = C.p (q y) 0) ∧ ∀ x ∈ C.Ω, (fiber_construction_hahn_series_approximation C T q x).Δ ≠ 0

end

def slice_extension_property : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : structure_with_polynomial_data X (n + 1)) (t : ℂ), U.valid_branch_chart →
  (U.slice (Pi.single 0 t)).Δ ≠ 0 → ∀ f ∈ (U.slice (Pi.single 0 t)).submatrix_adjugate_row 0,
    ∃ F ∈ U.submatrix_adjugate_row fun x => 2 * Real.log (1 + ‖U.p x 0‖ ^ 2), EqOn F f (U.slice (Pi.single 0 t)).Ω

def fibered_integral_decomposition : Prop := ∀ (N : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : structure_with_polynomial_data B 1)
  (T : structure_with_polynomial_data Y 2) (q : Y → B), valid_fibration_data C T q → (joint_family_construction C T q N).valid_branch_chart ∧
  (∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (joint_family_construction C T q N).Ω →
    (joint_family_construction C T q N).top_val G = C.top_val fun x => (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).top_val fun y => G (x, y)) ∧
  ∀ x ∈ C.Ω, (fiber_construction_hahn_series_approximation C T q x).valid_branch_chart ∧ (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).valid_branch_chart ∧
    ((joint_family_construction C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 ∧
    (∀ F, (joint_family_construction C T q N).monodromy_around_circle F → (omega_tprod (fiber_construction_hahn_series_approximation C T q x) N).monodromy_around_circle fun y => F (x, y)) ∧
    ∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (joint_family_construction C T q N).Ω →
      ((joint_family_construction C T q N).slice (Pi.single 0 (C.p x 0))).top_val G =
        ∑' x' : C.fiber_of_p (C.p x), (omega_tprod (fiber_construction_hahn_series_approximation C T q x') N).top_val fun y => G (x', y)

def adelic_height_bounds : Prop := ∀ (g N : ℕ) (Y : Type) [TopologicalSpace Y] (F : structure_with_polynomial_data Y 1) (h : Fin g → Y → ℂ), F.valid_branch_chart →
  positive_definite_span_condition F h 1 → (∀ d : (Fin N → Fin g) → ℂ, (omega_tprod F N).top_val (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) =
    ENNReal.ofReal (squared_norm_sum_main_multivariable_approximation d)) ∧ ∀ G, (omega_tprod F N).monodromy_around_circle G → (omega_tprod F N).top_val (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
      ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (omega_tprod F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)

def determinant_nonvanishing_and_bound : Prop := ∀ (g l : ℕ) (Y : Type) [TopologicalSpace Y] (F : structure_with_polynomial_data Y 1) (h : Fin g → Y → ℂ) H, F.valid_branch_chart →
  positive_definite_span_condition F h H → (∃ y : Fin g → Y, (∀ j, y j ∈ F.Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0) ∧
  (omega_tprod F (l * g)).top_val (fun y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) < ⊤ ∧
  ∀ G, (omega_tprod F (l * g)).monodromy_around_circle G → (omega_tprod F (l * g)).top_val (fun y => ‖G y‖ₑ ^ 2) < ⊤ → ∃ ξ : ℂ,
    (∀ y : Fin g → Y, (∀ j, y j ∈ F.Ω) → alternation_sum G y = ξ * (Matrix.of fun i j => h i (y j)).det ^ l) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2 * H.det.re ^ l) ≤ g.factorial ^ l * (omega_tprod F (l * g)).top_val fun y => ‖G y‖ₑ ^ 2

def weighted_determinant_integrability : Prop := ∀ (g l : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : structure_with_polynomial_data B 1)
  (T : structure_with_polynomial_data Y 2) (q : Y → B) (h : Fin g → Y → ℂ) (H : B → Matrix (Fin g) (Fin g) ℂ), valid_fibration_data C T q →
  (∀ i, T.monodromy_around_circle (h i)) → (∀ x ∈ C.Ω, positive_definite_span_condition (fiber_construction_hahn_series_approximation C T q x) h (H x)) → ∀ t, ∃ ξ, C.monodromy_around_circle ξ ∧ (∀ x ∈ C.fiber_of_p t, ξ x = 1) ∧
    C.top_val (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ 2)) < ⊤

def exponent_sum_nonnegativity : Prop := ∀ (B : Type) [TopologicalSpace B] (C : structure_with_polynomial_data B 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → B) (r : ℝ) (G : B → ℝ) (a : Fin k → ℝ), C.valid_branch_chart → C.chart_parametrization_condition β e σ r →
  (∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a i) ≤ G (σ i s)) → (∀ (l : ℕ) t, ∃ ξ, C.monodromy_around_circle ξ ∧
    (∀ x ∈ C.fiber_of_p t, ξ x = 1) ∧ C.top_val (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ l / (1 + squared_norm_sum_main_multivariable_approximation (C.p x)) ^ 2)) < ⊤) →
    0 ≤ ∑ i, a i

def integrally_closed_determinant_condition : Prop := ∀ (g k : ℕ) (C : step_function_structure_matrix_step_filtration_foundations ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) H (Y : Type)
  [TopologicalSpace Y] (F : structure_with_polynomial_data Y 1) (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ), C.good_hypotheses →
  IsIntegrallyClosed C.ring → 0 < k → leading_term_at_k k φ.1 → leading_term_at_k (k + 1) f.1 → (∀ i, multiplicative_homomorphism_structure φ (a i) D (inv_sq C i)) →
  positive_definite_integral_identity C H → F.valid_branch_chart → (∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.fiber_of_p T) (adjoin_element_of_sequence φ (T 0))) →
  F.polynomial_growth_holomorphic (fun y => x y f) → (∀ i, F.monodromy_around_circle (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0)) → positive_definite_span_condition F h H

def fibered_determinant_existence : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : structure_with_polynomial_data B 1) (C : B → step_function_structure_matrix_step_filtration_foundations ℂ g) (G : Finset ℕ),
  0 < g → U.valid_branch_chart → (∀ x, (C x).good_hypotheses ∧ (C x).sub_equiv_mapped_inductive ∧ (C x).cardinality_delta_norm_bounds = G ∧ IsIntegrallyClosed (C x).ring) →
  (∀ j w, U.polynomial_growth_holomorphic fun x => (C x).c j w) → ∃ (T : structure_with_polynomial_data (B × ℂ × ℂ) 2) (h : Fin g → B × ℂ × ℂ → ℂ),
    valid_fibration_data U T Prod.fst ∧ (∀ i, T.monodromy_around_circle (h i)) ∧ ∀ x ∈ U.Ω, ∀ H, positive_definite_integral_identity (C x) H → positive_definite_span_condition (fiber_construction_hahn_series_approximation U T Prod.fst x) h H

def separable_root_fibration_existence : Prop := ∀ (k d m : ℕ) (B : Type) [TopologicalSpace B] (U : structure_with_polynomial_data B 1) (u : B → integral_data k d)
  (E : Fin (m + 1) → B → ℂ), 0 < k → U.valid_branch_chart → (∀ i, U.polynomial_growth_holomorphic fun x => (u x).1 i) → (∀ i, U.polynomial_growth_holomorphic (E i)) →
  (∀ x ∈ U.Ω, (∃ i, E i x ≠ 0) ∧ ∀ T : ℂ, ∑ i, E i x * T ^ (i : ℕ) ≠ 0 → ((u x).F T).Separable) →
  ∃ T : structure_with_polynomial_data (B × ℂ × ℂ) 2, valid_fibration_data U T Prod.fst ∧ (∀ z, T.p z = ![U.p z.1 0, z.2.1]) ∧ (T.polynomial_growth_holomorphic fun z => z.2.2) ∧
    (∀ f, U.monodromy_around_circle f → T.monodromy_around_circle fun z => f z.1) ∧ (∀ z ∈ T.Ω, ∑ i, E i z.1 * z.2.1 ^ (i : ℕ) ≠ 0) ∧
    T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2}

def growth_exponent_bound : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : structure_with_polynomial_data B 1) (C : B → step_function_structure_matrix_step_filtration_foundations ℂ g) (G : Finset ℕ)
  (ψ : B → ℝ) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → B) (r : ℝ), U.valid_branch_chart →
  U.chart_parametrization_condition β e σ r → good_covering_structure U C G ψ → ∃ b v : Fin k → ℝ, ∑ i, v i ≤ (∑ i ∈ G, i : ℕ) * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧
    log_growth_condition_height_bound_conjectures_3 (σ i) ψ (-b i) ∧ ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ * ‖s‖ ^ (w * (b i + v i)) ≤ M

structure core_hypotheses_bundle : Prop where
  lattice_reduction_axioms : discriminant_fiber_algebra.conjecture_bundle_reduced_basis_valuation
  subalgebra_genus_properties_2 : discriminant_fiber_algebra.subalgebra_genus_properties
  disc_and_sep : discriminant_fiber_algebra.discriminant_and_separability
  monic_discriminant : discriminant_fiber_algebra.monic_discriminant_and_inclusion
  lattice : discriminant_fiber_algebra.padic_integrality
  resultant_chain_conclusion : discriminant_fiber_algebra.resultant_factorization_over_complex
  family : discriminant_fiber_algebra.derivation_interpolation_data
  uniform_discriminant : discriminant_fiber_algebra.uniform_discriminant_family
  section_space_on_open : discriminant_fiber_algebra.analytic_characterization_of_fibers
  conn_near_roots : discriminant_fiber_algebra.special_element_transfer
  jacobian_groupoid_props : integral_covering_and_lifting.chart_compatibility_under_jacobian
  root : integral_covering_and_lifting.eval_polynomial_at_z
  ring_span_char : integral_covering_and_lifting.ring_span_characterization
  normalForm : integral_covering_and_lifting.rigidity_property
  automorphism_ext_field : integral_covering_and_lifting.automorphism_extension_field
  basis_existence : bounded_depth_valuation_condition.basis_existence_and_independence
  cond_implication : bounded_depth_valuation_condition.filtration_characterization
  h_weight_limit : valuation_dimension_and_covering_bounds.weight_asymptotic_limit_existence
  dual : valuation_dimension_and_covering_bounds.Dual
  curve_decomposition_on_zero_set : admissible_axioms

def prop_c_cone_bound_implication_chain : Prop := core_hypotheses_bundle → bundled_prop_structure_with_evaluation_and_reduction

def corollary_statement : Prop := core_hypotheses_bundle → polynomial_interpolation_coefficient

def conditional_result_statement : Prop := core_hypotheses_bundle → polynomial_interpolation_coefficient → valuation_implication_chain

def final_conclusion_statement : Prop := core_hypotheses_bundle → hydra_step_closure_properties

def prop_implication_chain_a_hahn_series_approximation : Prop := entropy_admissibility → core_hypotheses_bundle → valuation_implication_chain → hydra_step_closure_properties → integrality_membership_criterion

def implication_to_shifted_determinant_invariance : Prop := entropy_admissibility → core_hypotheses_bundle → quotient_map_properties

def prop_implication_chain_c_hahn_series_approximation : Prop := entropy_admissibility → core_hypotheses_bundle → bundled_prop_structure_with_evaluation_and_reduction → valuation_implication_chain → integrality_membership_criterion → quotient_map_properties → weight_bound_properties

def prop_implication_chain_d_hahn_series_approximation : Prop := entropy_admissibility → core_hypotheses_bundle → bundled_prop_structure_with_evaluation_and_reduction → valuation_implication_chain → determinant_lower_bound_near_zero

def main_bound_proposal : Prop := core_hypotheses_bundle → bundled_prop_structure_with_evaluation_and_reduction → growth_composition_bounds

def weight_bound_to_coefficient_determinant_implication : Prop := weight_bound_properties → determinant_lower_bound_near_zero → growth_composition_bounds → integrality_growth_bound

def box_twist_len_to_slice_extension_implication : Prop := entropy_admissibility → structure_embedding → slice_extension_property

def box_twist_len_to_fibered_decomposition_implication : Prop := entropy_admissibility → fibered_integral_decomposition

def single_object_property : Prop := entropy_admissibility → adelic_height_bounds

def box_twist_len_to_determinant_nonvanishing_implication : Prop := entropy_admissibility → adelic_height_bounds → determinant_nonvanishing_and_bound

def slice_to_fibered_to_determinant_to_integrability_implication : Prop := entropy_admissibility → slice_extension_property → fibered_integral_decomposition → determinant_nonvanishing_and_bound → weighted_determinant_integrability

def box_twist_len_to_exponent_nonnegativity_implication : Prop := entropy_admissibility → exponent_sum_nonnegativity

def main_hypothesis_to_integrality_criterion_implication : Prop := entropy_admissibility → core_hypotheses_bundle → bundled_prop_structure_with_evaluation_and_reduction → integrality_membership_criterion → integrally_closed_determinant_condition

def box_twist_condition_implies_separable_root_fibration : Prop := entropy_admissibility → separable_root_fibration_existence

def prop_implication_chain_o_hahn_series_approximation : Prop := entropy_admissibility → core_hypotheses_bundle → bundled_prop_structure_with_evaluation_and_reduction → valuation_implication_chain → fibered_integral_decomposition → integrally_closed_determinant_condition → separable_root_fibration_existence → fibered_determinant_existence

def box_twist_implies_growth_exponent_bound : Prop := entropy_admissibility → bundled_prop_structure_with_evaluation_and_reduction → weight_bound_properties → integrality_growth_bound → weighted_determinant_integrability → exponent_sum_nonnegativity → fibered_determinant_existence → growth_exponent_bound

def box_twist_to_main_approximation_via_hypotheses : Prop := entropy_admissibility → core_hypotheses_bundle → growth_exponent_bound → main_approximation_statement_integral_covering_and_lifting

def box_twist_to_constant_coefficient_via_growth_bound : Prop := entropy_admissibility → growth_exponent_bound → constant_coefficient_on_domain

structure valuation_subring_axioms : Prop where
  cone_bound_implication_2 : prop_c_cone_bound_implication_chain
  corollary_statement_2 : corollary_statement
  dual_height_monotonicity_statement : conditional_result_statement
  function_growth_bounds : final_conclusion_statement
  hahn_series_implication : prop_implication_chain_a_hahn_series_approximation
  galois_point_extension : implication_to_shifted_determinant_invariance
  main_implication_13 : prop_implication_chain_c_hahn_series_approximation
  determinant_lower_bound : prop_implication_chain_d_hahn_series_approximation
  h_main_bound_6 : main_bound_proposal
  threshold_bound_power_series_coeff_bounds : weight_bound_to_coefficient_determinant_implication
  slice_extension_impl : box_twist_len_to_slice_extension_implication
  box_twist_implication : box_twist_len_to_fibered_decomposition_implication
  tensor : single_object_property
  box_twist_det_nonvanish : box_twist_len_to_determinant_nonvanishing_implication
  weighted_det_integrability : slice_to_fibered_to_determinant_to_integrability_implication
  positive : box_twist_len_to_exponent_nonnegativity_implication
  def_basis_construction : main_hypothesis_to_integrality_criterion_implication
  box_twist_implies_separable : box_twist_condition_implies_separable_root_fibration
  existence_of_etale_quotient_with_derivations : prop_implication_chain_o_hahn_series_approximation
  defect_at_b : box_twist_implies_growth_exponent_bound
  box_twist_main_approx : box_twist_to_main_approximation_via_hypotheses
  box_twist_const_coeff : box_twist_to_constant_coefficient_via_growth_bound

theorem valuation_subring_axioms.top (s : valuation_subring_axioms) (l : entropy_admissibility) (e : core_hypotheses_bundle) (x : structure_embedding) :
    main_approximation_statement_integral_covering_and_lifting ∧ constant_coefficient_on_domain := by
  have cone_bound_implication_2 := s.cone_bound_implication_2 e
  have corollary_statement_2 := s.corollary_statement_2 e
  have dual_height_monotonicity_statement := s.dual_height_monotonicity_statement e corollary_statement_2
  have function_growth_bounds := s.function_growth_bounds e
  have hahn_series_implication := s.hahn_series_implication l e dual_height_monotonicity_statement function_growth_bounds
  have galois_point_extension := s.galois_point_extension l e
  have main_implication_13 := s.main_implication_13 l e cone_bound_implication_2 dual_height_monotonicity_statement hahn_series_implication galois_point_extension
  have determinant_lower_bound := s.determinant_lower_bound l e cone_bound_implication_2 dual_height_monotonicity_statement
  have h_main_bound_6 := s.h_main_bound_6 e cone_bound_implication_2
  have threshold_bound_power_series_coeff_bounds := s.threshold_bound_power_series_coeff_bounds main_implication_13 determinant_lower_bound h_main_bound_6
  have slice_extension_impl := s.slice_extension_impl l x
  have box_twist_implication := s.box_twist_implication l
  have tensor := s.tensor l
  have box_twist_det_nonvanish := s.box_twist_det_nonvanish l tensor
  have weighted_det_integrability := s.weighted_det_integrability l slice_extension_impl box_twist_implication box_twist_det_nonvanish
  have positive := s.positive l
  have def_basis_construction := s.def_basis_construction l e cone_bound_implication_2 hahn_series_implication
  have box_twist_implies_separable := s.box_twist_implies_separable l
  have existence_of_etale_quotient_with_derivations := s.existence_of_etale_quotient_with_derivations l e cone_bound_implication_2 dual_height_monotonicity_statement box_twist_implication def_basis_construction box_twist_implies_separable
  have defect_at_b := s.defect_at_b l cone_bound_implication_2 main_implication_13 threshold_bound_power_series_coeff_bounds weighted_det_integrability positive existence_of_etale_quotient_with_derivations
  have box_twist_main_approx := s.box_twist_main_approx l e defect_at_b
  have box_twist_const_coeff := s.box_twist_const_coeff l defect_at_b
  exact ⟨box_twist_main_approx, box_twist_const_coeff⟩

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main_3
