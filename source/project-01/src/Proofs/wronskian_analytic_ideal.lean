import Proofs.ideal_saturation_well_behaved
import Proofs.jacobian_valuation_model

noncomputable section

open MvPolynomial Filter Topology derivation_frame_existence
open scoped InnerProductSpace

namespace ideal_saturation_main_theorems

variable {N p : ℕ} {J : Type}

def det_update_col_def {A : Type} [CommRing A] {c : ℕ} (G : J → MvPolynomial (Fin N) A) (ι : Fin c → J) (κ : Fin c → Fin N) :
    MvPolynomial (Fin N) A := (Matrix.of fun i j => pderiv (κ j) (G (ι i))).det

def span_set (G : J → hermitian_complex_structure N) : Set (Fin N → ℂ) := {x | x ≠ 0 ∧ ∀ j, eval x (G j) = 0}

def coefficients_analytic_on (U : Set (Fin p → ℂ)) (f : (Fin p → ℂ) → hermitian_complex_structure N) : Prop := ∀ α, AnalyticOnNhd ℂ (fun y => (f y).coeff α) U

structure good_family_structure (n d a b : ℕ) (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → hermitian_complex_structure N) : Prop where
  isOpen : IsOpen U
  holo : ∀ j, coefficients_analytic_on U fun y => G y j
  form : ∀ y ∈ U, ∀ j, (G y j).IsHomogeneous d
  smooth : ∀ y ∈ U, ∀ x ∈ span_set (G y), ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
    eval x (det_update_col_def (G y) ι κ) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (y, x), (∀ i, eval q.2 (G q.1 (ι i)) = 0) → ∀ j, eval q.2 (G q.1 j) = 0
  canonical : ∃ (e : ℕ) (γ : (Fin p → ℂ) → Fin N → (Fin a → Fin (n + 1) → Fin N) → hermitian_complex_structure N),
    (∀ l S, coefficients_analytic_on U fun y => γ y l S) ∧ ∀ y ∈ U, exists_good_kahler_form n a b e (Ideal.span (Set.range (G y))) (γ y)

def tuple_l_a_P_Q_R (d : ℕ) (G : (Fin p → ℂ) → J → hermitian_complex_structure N) (y v : Fin p → ℂ) : J → hermitian_complex_structure N :=
  fun j => ∑ α ∈ bounded_multi_indices N d, monomial α (fderiv ℂ (fun y' => (G y' j).coeff α) y v)

def analytic_on_subset_ideal_saturation_main_theorems (Z : Set (Fin N → ℂ)) (f : (Fin N → ℂ) → ℂ) : Prop :=
  ∀ x ∈ Z, ∃ g : (Fin N → ℂ) → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ x' in 𝓝[Z] x, f x' = g x'

abbrev lp_two_complex : Type := lp (fun _ : ℕ => ℂ) 2

abbrev V_sum (N : ℕ) (J : Type) : Type := (J → hermitian_complex_structure N) → (J → hermitian_complex_structure N) →ₗ[ℂ] lp_two_complex

def coefficient_true_branch (d : ℕ) (θ : V_sum N J) (G : (Fin p → ℂ) → J → hermitian_complex_structure N) (y v : Fin p → ℂ) : lp_two_complex := θ (G y) (tuple_l_a_P_Q_R d G y v)

def atom_2 (d : ℕ) (θ : V_sum N J) (G : (Fin p → ℂ) → J → hermitian_complex_structure N) (y : Fin p → ℂ) : ℝ :=
  gram_determinant_derivation_frame_existence fun i => coefficient_true_branch d θ G y (Pi.single i 1)

structure admissible_form_structure (n d a b : ℕ) (c : ℝ) (θ : V_sum N J) : Prop where
  pos : 0 < c
  cont : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, good_family_structure n d a b U G → ∀ v v',
    ContinuousOn (fun y => ⟪coefficient_true_branch d θ G y v, coefficient_true_branch d θ G y v'⟫_ℂ) U
  support : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, good_family_structure n d a b U G → ∀ y ∈ U, 0 < atom_2 d θ G y → ∀ v,
    local_lower_bound_via_analytic (fun s => atom_2 d θ G (y + s • v)) 0 (c * ‖coefficient_true_branch d θ G y v‖ ^ 2)
  invariant : ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' (g : (Fin p → ℂ) → Matrix (Fin N) (Fin N) ℂ),
    good_family_structure n d a b U G → good_family_structure n d a b U G' → (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ span_set (G' y) ↔ (g y).mulVec x ∈ span_set (G y)) →
      ∀ y ∈ U, ∀ v, ‖coefficient_true_branch d θ G' y v‖ = ‖coefficient_true_branch d θ G y v‖
  bound : ∃ (B : ℝ) (e e' : ℕ), ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, good_family_structure n d a b U G → ∀ y ∈ U, ∀ (v) (R ρ : ℝ), 1 ≤ R →
    0 ≤ ρ → (∀ j α, ‖(G y j).coeff α‖ ≤ R ∧ ‖(tuple_l_a_P_Q_R d G y v j).coeff α‖ ≤ 1) →
    (∀ x ∈ span_set (G y), ‖x‖ = 1 → ∃ (ι : Fin (N - (n + 1)) → J) (κ : Fin (N - (n + 1)) → Fin N),
      ρ ≤ ‖eval x (det_update_col_def (G y) ι κ)‖) → ‖coefficient_true_branch d θ G y v‖ * ρ ^ e' ≤ B * R ^ e

def syzygy_condition (n d a b : ℕ) (θ : V_sum N J) : Prop := ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G, good_family_structure n d a b U G →
  ∀ y ∈ U, ∀ v, coefficient_true_branch d θ G y v = 0 → ∃ Y : Fin N → (Fin N → ℂ) → ℂ, (∀ i, analytic_on_subset_ideal_saturation_main_theorems (span_set (G y)) (Y i)) ∧
    ∀ x ∈ span_set (G y), (∀ i (t : ℂ), t ≠ 0 → Y i (t • x) = t * Y i x) ∧
      ∀ j, ∑ i, eval x (pderiv i (G y j)) * Y i x = eval x (tuple_l_a_P_Q_R d G y v j)

def height_bounds_and_homogenization (a b : ℕ) : Prop := ∀ (N n d : ℕ) (J : Type) [Fintype J], ∃ (c : ℝ) (θ : V_sum N J),
  admissible_form_structure n d a b c θ ∧ syzygy_condition n d a b θ

end ideal_saturation_main_theorems
