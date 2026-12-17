import Mathlib
import Proofs.iterated_exponential_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace bounded_height_finiteness.K

open Metric Set Module

noncomputable section

structure auxiliary_sequence_data (X : Type) where
  U : Set X
  G : Set (X → ℝ)

inductive hermitian_complex_structure {X : Type} (C : auxiliary_sequence_data X) : ℕ → (X → ℝ) → Prop
  | const (c : ℝ) : hermitian_complex_structure C 0 (fun _ => c)
  | gen {g : X → ℝ} : g ∈ C.G → hermitian_complex_structure C 1 g
  | add {d : ℕ} {f g : X → ℝ} : hermitian_complex_structure C d f → hermitian_complex_structure C d g → hermitian_complex_structure C d (fun x => f x + g x)
  | mul {d e : ℕ} {f g : X → ℝ} : hermitian_complex_structure C d f → hermitian_complex_structure C e g → hermitian_complex_structure C (d + e) (fun x => f x * g x)
  | mono {d e : ℕ} {f : X → ℝ} : d ≤ e → hermitian_complex_structure C d f → hermitian_complex_structure C e f
  | congr {d : ℕ} {f g : X → ℝ} : (∀ x ∈ C.U, g x = f x) → hermitian_complex_structure C d f → hermitian_complex_structure C d g

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def weakly_constructible {X V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (C : auxiliary_sequence_data X) (d : ℕ) (F : X → V) : Prop :=
  ∀ l : V →L[ℝ] ℝ, hermitian_complex_structure C d (fun x => l (F x))
def is_regular_zero {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X) (F : X → V) (x : X) : Prop :=
  x ∈ U ∧ F x = 0 ∧ Function.Bijective (fderiv ℝ F x)
def bounded_zero_count (C : auxiliary_sequence_data X) (d b : ℕ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (F : X → V),
    weakly_constructible C d F → ∀ Z : Finset X, (∀ x ∈ Z, is_regular_zero C.U F x) → Z.card ≤ b
def auxiliary_sequence_data.ext {X : Type} (C : auxiliary_sequence_data X) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] : auxiliary_sequence_data (X × W) :=
  ⟨C.U ×ˢ univ, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ l : W →L[ℝ] ℝ, h = fun p => l p.2}⟩
def uniform_zero_bound (C : auxiliary_sequence_data X) (b : ℕ → ℕ) : Prop :=
  ∀ (M : ℕ) (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W],
    finrank ℝ X + finrank ℝ W ≤ M → bounded_zero_count (C.ext W) M (b M)
def auxiliary_sequence_data.implies_loc {X : Type} (C : auxiliary_sequence_data X) (g : X → ℝ) : auxiliary_sequence_data X :=
  ⟨{x | x ∈ C.U ∧ g x ≠ 0}, insert (fun x => (g x)⁻¹) C.G⟩
def auxiliary_sequence_data.adjoin_element_reduction_mod_p {X : Type} (C : auxiliary_sequence_data X) (r : X → ℂ) : auxiliary_sequence_data X :=
  ⟨C.U, insert (fun x => (r x).re) (insert (fun x => (r x).im) C.G)⟩
def auxiliary_sequence_data.prod_2 {X Y : Type} (C : auxiliary_sequence_data X) (D : auxiliary_sequence_data Y) : auxiliary_sequence_data (X × Y) :=
  ⟨C.U ×ˢ D.U, {h | (∃ g ∈ C.G, h = fun p => g p.1) ∨ ∃ g ∈ D.G, h = fun p => g p.2}⟩
def smooth_homogeneous (C : auxiliary_sequence_data X) : Prop := IsOpen C.U ∧ ∀ g ∈ C.G, ContDiffOn ℝ 1 g C.U
structure frame_structure_lift_frame_transfer (C : auxiliary_sequence_data X) (α : ℕ) (ξ : X → X →L[ℝ] X) : Prop where
  smooth : smooth_homogeneous C
  bij : ∀ x ∈ C.U, Function.Bijective (ξ x)
  frame : ∀ g ∈ C.G, ∀ e : X, hermitian_complex_structure C α (fun x => fderiv ℝ g x (ξ x e))
  D_orthogonal_to_basis : ∃ ρ, hermitian_complex_structure C α ρ ∧ (∀ x ∈ C.U, 0 ≤ ρ x) ∧ ∀ R : ℝ, IsCompact {x | x ∈ C.U ∧ ρ x ≤ R}
  sep : ∀ x ∈ C.U, ∀ ζ : X, ζ ≠ 0 → ∃ g ∈ C.G, fderiv ℝ g x ζ ≠ 0
structure complex_factorization (C : auxiliary_sequence_data X) (α : ℕ) (ξ : X → X →L[ℝ] X) (K : ℕ) (c : X → ℂ) : Prop where
  diff : ContDiffOn ℝ 1 c C.U
  ex : ∃ (μ : X → ℂ) (A : X → X →L[ℝ] ℂ) (k : ℕ) (g : Fin k → X → ℝ), k ≤ α ∧
    DifferentiableOn ℝ μ C.U ∧ (∀ x ∈ C.U, μ x ≠ 0 ∧ ∀ ζ, fderiv ℝ c x ζ = μ x * A x ζ) ∧
    (∀ e : X, weakly_constructible C α (fun x => A x (ξ x e))) ∧ (∀ i, hermitian_complex_structure C α (g i) ∧ ∀ x ∈ C.U, |g i x| ≤ K) ∧
    ∀ x ∈ C.U, ∀ ζ, |(fderiv ℝ μ x ζ / μ x).im| ≤ ∑ i, |fderiv ℝ (g i) x ζ|
end

def threshold_at_least_one_diophantine_approximation : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : auxiliary_sequence_data X),
    (smooth_homogeneous C → ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (F : X → V), weakly_constructible C d F → ContDiffOn ℝ 1 F C.U) ∧
    (∀ α ξ d f, frame_structure_lift_frame_transfer C α ξ → hermitian_complex_structure C d f → ∀ e, hermitian_complex_structure C (d + α) (fun x => fderiv ℝ f x (ξ x e))) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (d : ℕ)
      (L : X → X →L[ℝ] V), (∀ e, weakly_constructible C d (fun x => L x e)) →
      (finrank ℝ V = finrank ℝ X → ∃ J, hermitian_complex_structure C (finrank ℝ X * d) J ∧
        ∀ x, J x ≠ 0 ↔ Function.Bijective (L x)) ∧
      (finrank ℝ V + 1 = finrank ℝ X → ∃ t : X → X, weakly_constructible C (finrank ℝ X * d) t ∧
        ∀ x, L x (t x) = 0 ∧ (Function.Surjective (L x) ↔ t x ≠ 0))) ∧
    (∀ d (f : X → ℂ), weakly_constructible C d f ↔ hermitian_complex_structure C d (fun x => (f x).re) ∧ hermitian_complex_structure C d (fun x => (f x).im)) ∧
    (∀ d (f : X → ℝ), weakly_constructible C d f ↔ hermitian_complex_structure C d f) ∧
    (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] (d e : ℕ) (L : X → X →L[ℝ] V) (t : X → X),
      (∀ v, weakly_constructible C d (fun x => L x v)) → weakly_constructible C e t → weakly_constructible C (d + e) (fun x => L x (t x))) ∧
    ∀ d e (f g : X → ℂ), weakly_constructible C d f → weakly_constructible C e g → weakly_constructible C (d + e) (fun x => f x * g x)
def zero_bound_transfer : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : auxiliary_sequence_data X) (D : auxiliary_sequence_data Y) (b : ℕ → ℕ),
    (∀ (φ : Y → X) (e : ℕ), 1 ≤ e → smooth_homogeneous C → IsOpen D.U → MapsTo φ D.U C.U → InjOn φ D.U →
      (∀ y ∈ D.U, DifferentiableAt ℝ φ y ∧ Function.Bijective (fderiv ℝ φ y)) →
      (∀ h ∈ D.G, ∃ f, hermitian_complex_structure C e f ∧ ∀ y ∈ D.U, h y = f (φ y)) → uniform_zero_bound C b → uniform_zero_bound D (fun M => b (e * M))) ∧
    (smooth_homogeneous C → uniform_zero_bound C b → uniform_zero_bound (C.ext Y) b) ∧
    (smooth_homogeneous C → uniform_zero_bound C b → ∀ M, finrank ℝ X ≤ M → bounded_zero_count C M (b M)) ∧
    ∀ (n : ℕ) (O : Fin n → Set X), C.U ⊆ ⋃ i, O i → (∀ i, uniform_zero_bound ⟨C.U ∩ O i, C.G⟩ b) →
      uniform_zero_bound C (fun M => n * b M)
def implicit_function_bound : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : auxiliary_sequence_data X)
    (b : ℕ → ℕ) (e : ℕ), smooth_homogeneous C →
    (∀ (r : X → ℂ) (p : X × ℂ → ℂ), ContDiffOn ℝ 1 r C.U → weakly_constructible (C.ext ℂ) e p →
      (∀ x ∈ C.U, p (x, r x) = 0 ∧ Function.Bijective (fderiv ℝ (fun y => p (x, y)) (r x))) →
      uniform_zero_bound C b → uniform_zero_bound (C.adjoin_element_reduction_mod_p r) (fun M => b (M + e + 2))) ∧
    (∀ g, hermitian_complex_structure C e g → uniform_zero_bound C b → uniform_zero_bound (C.implies_loc g) (fun M => b (M + e + 3))) ∧
    ∀ (r : X → ℂ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      (F : X → V), weakly_constructible (C.adjoin_element_reduction_mod_p r) e F →
      ∃ F' : X × ℂ → V, weakly_constructible (C.ext ℂ) e F' ∧ ∀ x ∈ C.U, F x = F' (x, r x)
def frame_transfer_lift_frame_transfer : Prop :=
  ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (C : auxiliary_sequence_data X) (α : ℕ)
    (ξ : X → X →L[ℝ] X), 2 ≤ α → frame_structure_lift_frame_transfer C α ξ →
    (∀ e g, hermitian_complex_structure C e g → frame_structure_lift_frame_transfer (C.implies_loc g) (α + e + 2) ξ ∧
      ∀ K c, complex_factorization C α ξ K c → complex_factorization (C.implies_loc g) (α + e + 2) ξ K c) ∧
    frame_structure_lift_frame_transfer (C.ext Y) α (fun p => (ξ p.1).prodMap (ContinuousLinearMap.id ℝ Y)) ∧
    ∀ (D : auxiliary_sequence_data Y) (η : Y → Y →L[ℝ] Y), frame_structure_lift_frame_transfer D α η →
      frame_structure_lift_frame_transfer (C.prod_2 D) α (fun p => (ξ p.1).prodMap (η p.2)) ∧
      ∀ K c, complex_factorization D α η K c → complex_factorization (C.prod_2 D) α (fun p => (ξ p.1).prodMap (η p.2)) K (fun p => c p.2)
def base_case_prop : Prop := uniform_zero_bound (⟨univ, ∅⟩ : auxiliary_sequence_data (Fin 0 → ℂ)) (fun M => (M + 2) ^ (4 * (M + 1) ^ 2))
def Lift {X V : Type} [NormedAddCommGroup X] [NormedAddCommGroup V] [NormedSpace ℝ V] (U : Set X)
    (H : X → V) (v d : V) (a b : ℝ) (σ : ℝ → X) : Prop :=
  ContinuousOn σ (Icc a b) ∧ ∀ t ∈ Icc a b, σ t ∈ U ∧ H (σ t) = v + t • d
def local_diffeomorphism {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] (U : Set X) (H : X → V) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 H U ∧ ∀ x ∈ U, Function.Bijective (fderiv ℝ H x)
def local_diffeomorphism_consequences : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V),
    local_diffeomorphism U H →
    (∀ (a b : ℝ) (σ σ' : ℝ → X), ContinuousOn σ (Icc a b) → ContinuousOn σ' (Icc a b) →
      (∀ t ∈ Icc a b, σ t ∈ U ∧ σ' t ∈ U ∧ H (σ t) = H (σ' t)) → (∃ t ∈ Icc a b, σ t = σ' t) →
        ∀ t ∈ Icc a b, σ t = σ' t) ∧
    (∀ v d a b σ, Lift U H v d a b σ → ∀ t ∈ Ioo a b, ∃ ζ, HasDerivAt σ ζ t ∧ fderiv ℝ H (σ t) ζ = d) ∧
    ∀ power_bound_property : Set X, IsCompact power_bound_property → power_bound_property ⊆ U → ∃ ε > 0, ∀ x ∈ power_bound_property, ∃ s : V → X,
      ContinuousOn s (ball (H x) ε) ∧ s (H x) = x ∧ ∀ v ∈ ball (H x) ε, s v ∈ U ∧ H (s v) = v
def lift_extension_with_barrier : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (U : Set X) (H : X → V)
    (ρ : X → ℝ) (R₀ : ℝ) (ι : Type) [Fintype ι] (p : ι → X) (d : ι → V), local_diffeomorphism U H →
    ContDiffOn ℝ 1 ρ U → (∀ R : ℝ, IsCompact {x | x ∈ U ∧ ρ x ≤ R}) →
    (∀ i, p i ∈ U ∧ ρ (p i) ≤ R₀ ∧ d i ≠ 0) →
      ∃ R, R₀ < R ∧ R < R₀ + 1 ∧ ∀ i, ∃ (τ : ℝ) (σ : ℝ → X), 0 < τ ∧ Lift U H (H (p i)) (d i) 0 τ σ ∧
        σ 0 = p i ∧ ρ (σ τ) = R ∧ ∃ ζ, fderiv ℝ H (σ τ) ζ = d i ∧ fderiv ℝ ρ (σ τ) ζ ≠ 0
def analytic_prop_bundle : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : auxiliary_sequence_data X) (M b : ℕ)
    (ξ : X → X →L[ℝ] X) (F : X → V) (u : X → ℝ) (E : Finset X), frame_structure_lift_frame_transfer C M ξ → bounded_zero_count C M b →
    weakly_constructible C M F → local_diffeomorphism C.U (fun x => (F x, u x)) → (∀ x ∈ E, x ∈ C.U ∧ F x = 0) →
      ∃ (n : ℕ) (a a' : Fin n → ℝ) (σ : Fin n → ℝ → X), n ≤ b ∧
        (∀ j, Lift C.U (fun x => (F x, u x)) (0, 0) (0, 1) (a j) (a' j) (σ j)) ∧
        ∀ x ∈ E, ∃ j, ∃ t ∈ Ioo (a j) (a' j), σ j t = x
def floor_interval_norm_bounds : Prop :=
  ∀ (a b V B ε : ℝ) (G : ℕ) (κ κ' type_var : ℝ → ℂ) (Φ Φ' : ℝ → ℝ) (E : Fin G → Finset ℝ), 0 < ε → 0 ≤ V →
    0 ≤ B → (∀ t ∈ Ioo a b, HasDerivAt κ (κ' t) t ∧ HasDerivAt κ' (type_var t) t ∧ κ' t ≠ 0 ∧
      HasDerivAt Φ (Φ' t) t ∧ |(type_var t / κ' t).im| ≤ Φ' t ∧ |Φ t| ≤ V ∧ ‖κ t‖ ≤ B) →
    (∀ g, ∀ t ∈ E g, t ∈ Ioo a b ∧ (κ t * Complex.exp (-((g : ℝ) / G : ℝ) * Complex.I)).im = 0) →
    (∀ g, ∀ t ∈ E g, ∀ t' ∈ E g, t < t' → ∃ s ∈ Icc t t', ε ≤ ‖κ s - κ t‖) →
      (∑ g, ((E g).card : ℝ)) ≤ (16 * V + 4) * (2 * G + 16 * B / ε + 8)
def field_existence_and_approximation : Prop :=
  ∀ (X V : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (C : auxiliary_sequence_data X) (M K : ℕ) (b : ℕ → ℕ)
    (ξ : X → X →L[ℝ] X) (c : X → ℂ) (F : X → V) (Z : Finset X), 10 ≤ M → 1 ≤ K → finrank ℝ X ≤ M →
    Monotone b → uniform_zero_bound C b → frame_structure_lift_frame_transfer C M ξ → complex_factorization C M ξ K c → weakly_constructible C M F →
    (∀ x ∈ Z, is_regular_zero C.U (fun y => (F y, c y)) x) → Z.card ≤ K * M ^ 4 * b (M ^ 10)
def eight_dim_index : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : auxiliary_sequence_data X) (D : auxiliary_sequence_data ℂ)
    (K : ℕ) (b : ℕ → ℕ) (ξ : X → X →L[ℝ] X) (η : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (r : ℂ → ℂ)
    (g : ℂ × ℂ → ℝ) (c : ℂ × ℂ → ℂ), 1 ≤ K → Monotone b → frame_structure_lift_frame_transfer C 30 ξ → smooth_homogeneous D →
    ContDiffOn ℝ 1 r D.U → hermitian_complex_structure (D.ext ℂ) 2 g →
    frame_structure_lift_frame_transfer ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).implies_loc g).G⟩ 30 η →
    complex_factorization ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).implies_loc g).G⟩ 30 η K c →
    (∀ z ∈ D.U, 0 < g (z, r z) ∧ c (z, r z) = 0 ∧
      Function.Bijective (fderiv ℝ (fun y => c (z, y)) (r z))) →
    uniform_zero_bound (C.prod_2 D) b → uniform_zero_bound (C.prod_2 (D.adjoin_element_reduction_mod_p r)) (fun M => K * (M + 30) ^ 4 * b ((M + 30) ^ 11))
def Base (D : auxiliary_sequence_data ℂ) (n : ℕ) : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : auxiliary_sequence_data X) (b : ℕ → ℕ),
    smooth_homogeneous C → Monotone b → uniform_zero_bound C b → uniform_zero_bound (C.prod_2 D) (fun M => b (M + n))
def main_inductive_statement_lift_frame_transfer : Prop :=
  (∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : auxiliary_sequence_data X) (α : ℕ)
    (ξ : X → X →L[ℝ] X),
    (∀ α', α ≤ α' → frame_structure_lift_frame_transfer C α ξ → frame_structure_lift_frame_transfer C α' ξ) ∧
    (∀ r : X → ℂ, frame_structure_lift_frame_transfer C α ξ → ContDiffOn ℝ 1 r C.U →
      (∀ e, weakly_constructible (C.adjoin_element_reduction_mod_p r) α (fun x => fderiv ℝ r x (ξ x e))) → frame_structure_lift_frame_transfer (C.adjoin_element_reduction_mod_p r) α ξ) ∧
    ∀ e g, smooth_homogeneous C → hermitian_complex_structure C e g → frame_structure_lift_frame_transfer (C.implies_loc g) α ξ → frame_structure_lift_frame_transfer ⟨{x | x ∈ C.U ∧ 0 < g x}, (C.implies_loc g).G⟩ α ξ) ∧
  (∀ (U : Set ℂ) (x : ℂ → ℂ), IsOpen U → DifferentiableOn ℂ x U → InjOn x U → (∀ z ∈ U, deriv x z ≠ 0) →
    Base ⟨U, {fun z => (x z).re, fun z => (x z).im}⟩ 0) ∧
  ∀ (D : auxiliary_sequence_data ℂ) (n e : ℕ), smooth_homogeneous D → Base D n →
    (∀ n', n ≤ n' → Base D n') ∧
    (∀ (r : ℂ → ℂ) (p : ℂ × ℂ → ℂ), ContDiffOn ℝ 1 r D.U → weakly_constructible (D.ext ℂ) e p →
      (∀ z ∈ D.U, p (z, r z) = 0 ∧ ∃ w ≠ 0, HasDerivAt (fun y => p (z, y)) w (r z)) →
      Base (D.adjoin_element_reduction_mod_p r) (n + e + 2)) ∧
    ∀ g, hermitian_complex_structure D e g → (∀ z ∈ D.U, g z ≠ 0) → Base ⟨D.U, insert (fun z => (g z)⁻¹) D.G⟩ (n + e + 3)

def eisenstein_e2 (z : ℂ) : ℂ := EisensteinSeries.E2 (UpperHalfPlane.ofComplex z)
def modular_e4 (z : ℂ) : ℂ := ModularForm.E₄ (UpperHalfPlane.ofComplex z)
def modular_e6 (z : ℂ) : ℂ := ModularForm.E₆ (UpperHalfPlane.ofComplex z)
def eta_to_fourth (z : ℂ) : ℂ := ModularForm.eta z ^ 4
def e4_over_eta4_sq (z : ℂ) : ℂ := modular_e4 z / eta_to_fourth z ^ 2
def eta2_over_eta3_cubed (z : ℂ) : ℂ := modular_e6 z / eta_to_fourth z ^ 3
def threshold_count (z : ℂ) : ℂ := eisenstein_e2 z / eta_to_fourth z
def two_pi_i : ℂ := 2 * Real.pi * Complex.I
def inverse_2pi_i_eta (z : ℂ) : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (two_pi_i * eta_to_fourth z)⁻¹
def eisenstein_lambert_series : Prop :=
  (∀ z ∈ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation, eta_to_fourth z ≠ 0 ∧ eta_to_fourth z ^ 6 = discriminant_of_z z ∧ e4_over_eta4_sq z ^ 3 - eta2_over_eta3_cubed z ^ 2 = 1728 ∧ abc_analytic_foundation.upper_half_part z = e4_over_eta4_sq z ^ 3 ∧
    HasDerivAt eta_to_fourth (two_pi_i * eta_to_fourth z * (eta_to_fourth z * threshold_count z / 6)) z ∧ HasDerivAt e4_over_eta4_sq (two_pi_i * eta_to_fourth z * (-eta2_over_eta3_cubed z / 3)) z ∧
    HasDerivAt eta2_over_eta3_cubed (two_pi_i * eta_to_fourth z * (-e4_over_eta4_sq z ^ 2 / 2)) z ∧
    HasDerivAt threshold_count (two_pi_i * eta_to_fourth z * (-(threshold_count z ^ 2 + e4_over_eta4_sq z) / 12)) z ∧
    HasDerivAt eisenstein_e2 (two_pi_i * (eisenstein_e2 z ^ 2 - modular_e4 z) / 12) z ∧ HasDerivAt modular_e4 (two_pi_i * (eisenstein_e2 z * modular_e4 z - modular_e6 z) / 3) z ∧
    HasDerivAt modular_e6 (two_pi_i * (eisenstein_e2 z * modular_e6 z - modular_e4 z ^ 2) / 2) z) ∧
  ∀ z : ℂ, 7 / 10 ≤ z.im → ‖eisenstein_e2 z - 1‖ ≤ 120 * ‖abc_analytic_foundation.e_anticommutation z‖ ∧ ‖modular_e4 z - 1‖ ≤ 1200 * ‖abc_analytic_foundation.e_anticommutation z‖ ∧
    ‖modular_e6 z - 1‖ ≤ 2520 * ‖abc_analytic_foundation.e_anticommutation z‖ ∧ ‖eta_to_fourth z / abc_analytic_foundation.e_anticommutation (z / 6) - 1‖ ≤ 10 * ‖abc_analytic_foundation.e_anticommutation z‖
structure domain_conditions (D : auxiliary_sequence_data ℂ) : Prop where
  sub : D.U ⊆ abc_analytic_foundation.upper_half_plane_abc_analytic_foundation
  base : Base D 100
  nice : frame_structure_lift_frame_transfer D 10 inverse_2pi_i_eta
  p2 : weakly_constructible D 1 e4_over_eta4_sq
  main_composite_result_height_bounds : weakly_constructible D 1 eta2_over_eta3_cubed
  ex : ∃ (residual_vector lam h_poly_witness : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), weakly_constructible D 2 residual_vector ∧ weakly_constructible D 2 lam ∧ weakly_constructible D 2 h_poly_witness ∧
    DifferentiableOn ℂ residual_vector D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, hermitian_complex_structure D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * h_poly_witness z = 1 ∧ ‖(threshold_count z - residual_vector z) * h_poly_witness z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * eta_to_fourth z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(two_pi_i * eisenstein_e2 z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * eta_to_fourth w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * eta_to_fourth w * (threshold_count w - residual_vector w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|
def galois_sum_bound : Prop :=
  ∀ D : auxiliary_sequence_data ℂ, domain_conditions D → ∃ D' : auxiliary_sequence_data ℂ, D'.U = D.U ∧ frame_structure_lift_frame_transfer D' 30 inverse_2pi_i_eta ∧ weakly_constructible D' 6 id ∧ weakly_constructible D' 6 eisenstein_e2 ∧
    weakly_constructible D' 6 modular_e4 ∧ weakly_constructible D' 6 modular_e6 ∧ weakly_constructible D' 6 (fun z => (discriminant_of_z z)⁻¹) ∧
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] (C : auxiliary_sequence_data X)
      (ξ : X → X →L[ℝ] X) (b : ℕ → ℕ), Monotone b → frame_structure_lift_frame_transfer C 30 ξ → uniform_zero_bound C b →
        uniform_zero_bound (C.prod_2 D') (fun M => (M + 100) ^ 2000 * b ((M + 100) ^ 2000))
def s_unit_equation_bound : Prop :=
  ∀ z₀ : ℂ, 3 / 4 ≤ z₀.im → z₀.im ≤ 20 → ∃ D, domain_conditions D ∧ ball z₀ (1 / 10 ^ 224) ⊆ D.U
def strip_domain_existence : Prop := ∀ a : ℝ, ∃ D, domain_conditions D ∧ {z : ℂ | |z.re - a| ≤ 1 / 8 ∧ 20 ≤ z.im} ⊆ D.U
def product_domain (N : ℕ) : auxiliary_sequence_data (Fin N → ℂ) :=
  ⟨{z | ∀ i, |(z i).re| < 1 ∧ 3 / 4 < (z i).im},
    {h | ∃ i, ∃ f ∈ ({id, eisenstein_e2, modular_e4, modular_e6, fun z => (discriminant_of_z z)⁻¹} : Set (ℂ → ℂ)),
      (h = fun z => (f (z i)).re) ∨ h = fun z => (f (z i)).im}⟩
def product_growth_bound_lift_frame_transfer : Prop := ∀ N, uniform_zero_bound (product_domain N) (fun M => iterated_power_tower_bounded_height_finiteness 6 (M + 16))

end

end bounded_height_finiteness.K
