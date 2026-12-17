import Proofs.spectral_operator_sl2

noncomputable section

open Filter Topology Metric Complex MeasureTheory
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

abbrev E (n : ℕ) : Type := Fin n → ℂ
abbrev sq_matrix (n : ℕ) : Type := Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

def eval_composed_with_w_is_zero (j : Fin n) : E n →L[ℝ] ℂ := ContinuousLinearMap.proj j
def conjugate_clm (ξ : E n →L[ℝ] ℂ) : E n →L[ℝ] ℂ := (conjCLE : ℂ →L[ℝ] ℂ) ∘L ξ
def complex_structure_I (n : ℕ) : E n →L[ℝ] E n := I • ContinuousLinearMap.id ℝ (E n)

def commutes_with_I (A : E n →L[ℝ] E n) : Prop := ∀ y, A (I • y) = I • A y
def to_matrix (A : E n →L[ℝ] E n) : sq_matrix n := Matrix.of fun i j => A (Pi.single j 1) i
def P_monotone_decreasing (X : E n →L[ℝ] E n) : E n →L[ℝ] E n := (1 / 2 : ℝ) • (X + complex_structure_I n ∘L X ∘L complex_structure_I n)

def pull (A : E n →L[ℝ] E n) (g : sq_matrix n) : sq_matrix n := (to_matrix A)ᵀ * g * (to_matrix A).map (starRingEnd ℂ)

def primrec_list_int_get {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) - I • fderiv ℝ f y (Pi.single j I))
def power_basis_from_adjoin {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (j : Fin n) (f : E n → F) (y : E n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ f y (Pi.single j 1) + I • fderiv ℝ f y (Pi.single j I))

structure clifford_module_structure (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] where
  e : (E n →L[ℝ] ℂ) →L[ℂ] V →L[ℂ] V
  i : E n →L[ℝ] V →L[ℂ] V
  quadratic_form_gamma_determinant : V
  Γ : (E n →L[ℝ] E n) → V →L[ℂ] V
  q : V →L⋆[ℂ] V →L[ℂ] ℂ
  e_anticommutation : ∀ ξ ζ, e ξ * e ζ + e ζ * e ξ = 0
  ii : ∀ X Y, i X * i Y + i Y * i X = 0
  block_index_injection : ∀ ξ X, e ξ * i X + i X * e ξ = ξ X • 1
  gamma_det_vanishes : ∀ X, i X quadratic_form_gamma_determinant = 0
  cyc : ∀ W : Submodule ℂ V, quadratic_form_gamma_determinant ∈ W → (∀ ξ, ∀ u ∈ W, e ξ u ∈ W) → W = ⊤
  gamma_det_eq : ∀ A, Γ A quadratic_form_gamma_determinant = quadratic_form_gamma_determinant
  h_gamma_equivariant : ∀ A ξ, Γ A * e ξ = e (ξ ∘L A) * Γ A
  root_of_unity_map : ∀ ξ u v, q (e ξ u) v = q u (e (conjugate_clm ξ) v)
  adjusted_quadratic_form : ∀ X u v, q (i X u) v = q u (i X v)
  star_q_symm : ∀ u v, starRingEnd ℂ (q u v) = q v u
  q_top_top_eq_one : q ((List.ofFn fun j => e (eval_composed_with_w_is_zero j)).prod quadratic_form_gamma_determinant) ((List.ofFn fun j => e (eval_composed_with_w_is_zero j)).prod quadratic_form_gamma_determinant) = 1

namespace clifford_module_structure
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V)

def top : V := (List.ofFn fun j => G.e (eval_composed_with_w_is_zero j)).prod G.quadratic_form_gamma_determinant
def a (j : Fin n) : V →L[ℂ] V := G.e (eval_composed_with_w_is_zero j)
def b (j : Fin n) : V →L[ℂ] V := G.e (conjugate_clm (eval_composed_with_w_is_zero j))
def term_inv (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w - I • G.i (I • w))
def i_component_plus (w : E n) : V →L[ℂ] V := (1 / 2 : ℂ) • (G.i w + I • G.i (I • w))
def a' (j : Fin n) : V →L[ℂ] V := G.term_inv (Pi.single j 1)
def b' (j : Fin n) : V →L[ℂ] V := G.i_component_plus (Pi.single j 1)
def shift_deriv (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, (G.e (eval_composed_with_w_is_zero j ∘L X) * G.a' j + G.e (conjugate_clm (eval_composed_with_w_is_zero j) ∘L X) * G.b' j)
def a_component (X : E n →L[ℝ] E n) : V →L[ℂ] V := ∑ j, G.e (eval_composed_with_w_is_zero j ∘L P_monotone_decreasing X) * G.a' j
def b_component (X : E n →L[ℝ] E n) : V →L[ℂ] V := -∑ j, G.e (conjugate_clm (eval_composed_with_w_is_zero j) ∘L P_monotone_decreasing X) * G.b' j
def N : V →L[ℂ] V := ∑ j, (G.a j * G.a' j - G.b j * G.b' j)
def h : V →L[ℂ] V := ∑ j, (G.a j * G.a' j + G.b j * G.b' j - 1)
def L (g : sq_matrix n) : V →L[ℂ] V := I • ∑ j, ∑ k, g j k • (G.a j * G.b k)
def Λ (g : sq_matrix n) : V →L[ℂ] V := -I • ∑ j, ∑ k, g⁻¹ k j • (G.b' k * G.a' j)
def T (g : sq_matrix n) : V →L[ℂ] V := G.N + I • (G.L g - G.Λ g)
def σ (g : sq_matrix n) : V →L[ℂ] V := sign_of_bool n (G.T g)
def adjoint_relation (X Y : V →L[ℂ] V) : Prop := ∀ u v, G.q (X u) v = G.q u (Y v)
def a_evaluation (f : E n → V) (y : E n) : V := ∑ j, G.a j (primrec_list_int_get j f y)
def b_evaluation (f : E n → V) (y : E n) : V := ∑ j, G.b j (power_basis_from_adjoin j f y)
def vec_val_eq_is_prop (f : E n → V) (y : E n) : V := G.a_evaluation f y + G.b_evaluation f y

end clifford_module_structure

def universal_property_spectral_sl2_analytic_3 (p : ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (_G : clifford_module_structure n V), Prop) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] (G : clifford_module_structure n V), p n V G

def structure_exists : Prop := ∀ n : ℕ, ∃ m : ℕ, Nonempty (clifford_module_structure n (Fin m → ℂ))

def Gamma_properties : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => G.Γ (ContinuousLinearMap.id ℝ (E n)) = 1 ∧
  (∀ A B, G.Γ (A ∘L B) = G.Γ B * G.Γ A) ∧ ContDiff ℝ ∞ G.Γ ∧ (∀ A X, G.Γ A * G.i (A X) = G.i X * G.Γ A) ∧
  (∀ A u v, G.q (G.Γ A u) (G.Γ A v) = (A.det : ℝ) * G.q u v) ∧
  ∀ A, commutes_with_I A → G.Γ A G.top = (to_matrix A).det • G.top ∧ A.det = ‖(to_matrix A).det‖ ^ 2 ∧
    (∀ w, G.Γ A * G.term_inv (A w) = G.term_inv w * G.Γ A) ∧ ∀ B g, commutes_with_I B → pull (A ∘L B) g = pull B (pull A g)

def clifford_module_axioms : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G =>
  (∀ ξ w, G.e ξ * G.term_inv w + G.term_inv w * G.e ξ = ((1 / 2 : ℂ) * (ξ w - I * ξ (I • w))) • 1 ∧
    G.e ξ * G.i_component_plus w + G.i_component_plus w * G.e ξ = ((1 / 2 : ℂ) * (ξ w + I * ξ (I • w))) • 1 ∧ G.adjoint_relation (G.term_inv w) (G.i_component_plus w) ∧
    G.term_inv w = ∑ j, w j • G.a' j) ∧
  (∀ X ξ, G.shift_deriv X * G.e ξ - G.e ξ * G.shift_deriv X = G.e (ξ ∘L X)) ∧ (∀ X, G.shift_deriv X G.quadratic_form_gamma_determinant = 0) ∧
  (∀ A X X', X ∘L A = A ∘L X' → G.Γ A * G.shift_deriv X = G.shift_deriv X' * G.Γ A ∧
    (commutes_with_I A → G.Γ A * G.a_component X = G.a_component X' * G.Γ A ∧ G.Γ A * G.b_component X = G.b_component X' * G.Γ A)) ∧
  G.N = -I • G.shift_deriv (complex_structure_I n) ∧ G.h = G.shift_deriv (ContinuousLinearMap.id ℝ (E n)) - (n : ℂ) • 1 ∧
  (∀ j, weight_data G.N (G.a j) 1 ∧ weight_data G.N (G.b j) (-1) ∧ weight_data G.N (G.a' j) (-1) ∧ weight_data G.N (G.b' j) 1 ∧
    weight_data G.h (G.a j) 1 ∧ weight_data G.h (G.b j) 1 ∧ weight_data G.h (G.a' j) (-1) ∧ weight_data G.h (G.b' j) (-1)) ∧
  G.adjoint_relation G.N G.N ∧ G.N G.top = (n : ℂ) • G.top ∧ G.h G.top = 0 ∧ (∀ j, G.a j G.top = 0 ∧ G.b' j G.top = 0) ∧
  (∀ u, (∀ j, G.a j u = 0 ∧ G.b' j u = 0) → ∃ c : ℂ, u = c • G.top) ∧
  ∀ X, weight_data G.N (G.a_component X) (-2) ∧ G.adjoint_relation (G.a_component X) (G.b_component X) ∧
    -I • G.shift_deriv (complex_structure_I n ∘L X - X ∘L complex_structure_I n) = (2 : ℂ) • (G.a_component X + G.b_component X)

def positive_definite_compatibility_axioms : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => ∀ g : sq_matrix n, g.PosDef → sl2_triple_structure_spectral_sl2_analytic (G.L g) (G.Λ g) G.h ∧ Commute G.N (G.L g) ∧
  Commute G.N (G.Λ g) ∧ (∀ ξ, Commute (G.L g) (G.e ξ)) ∧ G.adjoint_relation (G.L g) (-G.L g) ∧ G.adjoint_relation (G.Λ g) (-G.Λ g) ∧
  G.T g G.top = (n : ℂ) • G.top ∧ ∀ A, commutes_with_I A → A.det ≠ 0 → (pull A g).PosDef ∧ (pull A g).det = (A.det : ℝ) * g.det ∧
    G.Γ A * G.L g = G.L (pull A g) * G.Γ A ∧ G.Γ A * G.Λ g = G.Λ (pull A g) * G.Γ A ∧
      G.Γ A * G.σ g = G.σ (pull A g) * G.Γ A

def quadratic_form_re (g : sq_matrix n) (w : E n) : ℝ := (w ⬝ᵥ g *ᵥ star w).re

def complex_structure_axioms : Prop := ∀ n : ℕ, (∀ A : E n →L[ℝ] E n, commutes_with_I A → A.det = ‖(to_matrix A).det‖ ^ 2 ∧ (∀ w, A w = to_matrix A *ᵥ w) ∧
    (∀ B, to_matrix (A ∘L B) = to_matrix A * to_matrix B) ∧ (∀ X, P_monotone_decreasing (A ∘L X) = A ∘L P_monotone_decreasing X ∧ P_monotone_decreasing (X ∘L A) = P_monotone_decreasing X ∘L A) ∧ P_monotone_decreasing A = 0 ∧
    ∀ g : sq_matrix n, (∀ B, pull (A ∘L B) g = pull B (pull A g)) ∧ (∀ w, quadratic_form_re (pull A g) w = quadratic_form_re g (A w)) ∧
      (pull A g).det = (A.det : ℝ) * g.det ∧ (g.PosDef → A.det ≠ 0 → (pull A g).PosDef)) ∧
  (∀ g : sq_matrix n, g.PosDef → 0 < g.det.re ∧ g.det = (g.det.re : ℝ) ∧
    ∃ A A' : E n →L[ℝ] E n, commutes_with_I A ∧ commutes_with_I A' ∧ A ∘L A' = .id ℝ _ ∧ A' ∘L A = .id ℝ _ ∧ 0 < A.det ∧ g = pull A 1) ∧
  ∀ (a : ℂ) (X Y : E n →L[ℝ] E n), P_monotone_decreasing (a • X + Y) = a • P_monotone_decreasing X + P_monotone_decreasing Y ∧ P_monotone_decreasing (P_monotone_decreasing X) = P_monotone_decreasing X

def sigma_operator_axioms : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => ∀ g : sq_matrix n, g.PosDef → is_nodal_root n (G.T g) ∧ G.adjoint_relation (G.σ g) (G.σ g) ∧
  (∀ u, u ≠ 0 → 0 < (G.q u (G.σ g u)).re) ∧ G.σ g * G.Λ g = -(G.L g * G.σ g) ∧ Commute G.N (G.σ g)

def sigma_bounded_ratio_axiom : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => ∀ (g : sq_matrix n) (X : E n →L[ℝ] E n) (c : ℝ), g.PosDef →
  (∀ w, quadratic_form_re g (P_monotone_decreasing X w) ≤ c ^ 2 * quadratic_form_re g w) → ∀ u,
    (G.q (G.a_component X u) (G.σ g (G.a_component X u))).re ≤ (n * c) ^ 2 * (G.q u (G.σ g u)).re

def eigenspace_decomposition_axioms : Prop := universal_property_spectral_sl2_analytic_3 fun n _ _ _ _ G => is_nodal_root n (G.N - G.h) ∧ is_nodal_root n (G.N + G.h) ∧
  (∀ u, probability_x n 0 (G.N - G.h) u = u ↔ ∀ j, G.b' j u = 0) ∧ (∀ u, probability_x n 0 (G.N + G.h) u = u ↔ ∀ j, G.a j u = 0) ∧
  (∀ u, (∀ j, G.b' j u = 0) → probability_x n 1 (G.N + G.h) u = u → u = G.term_inv (fun j => G.q G.top (G.a j u)) G.top) ∧
  (∀ w j, G.a j (G.term_inv w G.top) = w j • G.top ∧ G.b' j (G.term_inv w G.top) = 0) ∧
  (∀ X, probability_x n 1 (G.N - G.h) (G.a_component X G.top) = G.a_component X G.top ∧ probability_x n 1 (G.N + G.h) (G.a_component X G.top) = G.a_component X G.top ∧
    (G.a_component X G.top = 0 → P_monotone_decreasing X = 0)) ∧
  ∀ (g : sq_matrix n) w, G.L g (G.term_inv w G.top) = -I • ∑ k, (∑ j, w j * g j k) • G.b k G.top

def derivative_identities_axioms : Prop := universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => ∀ (f : E n → V) (y : E n), ContDiffAt ℝ ∞ f y →
  ContDiffAt ℝ ∞ (G.a_evaluation f) y ∧ ContDiffAt ℝ ∞ (G.b_evaluation f) y ∧ G.vec_val_eq_is_prop (G.vec_val_eq_is_prop f) y = 0 ∧ G.b_evaluation (G.b_evaluation f) y = 0 ∧
  G.N (G.vec_val_eq_is_prop f y) - G.vec_val_eq_is_prop (fun z => G.N (f z)) y = G.a_evaluation f y - G.b_evaluation f y ∧
  G.N (G.a_evaluation f y) - G.a_evaluation (fun z => G.N (f z)) y = G.a_evaluation f y ∧
  G.N (G.b_evaluation f y) - G.b_evaluation (fun z => G.N (f z)) y = -G.b_evaluation f y ∧
  G.h (G.vec_val_eq_is_prop f y) - G.vec_val_eq_is_prop (fun z => G.h (f z)) y = G.vec_val_eq_is_prop f y ∧
  (∀ X, G.i X (G.vec_val_eq_is_prop f y) + G.vec_val_eq_is_prop (fun z => G.i X (f z)) y = fderiv ℝ f y X) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.vec_val_eq_is_prop (fun z => φ z • f z) y = φ y • G.vec_val_eq_is_prop f y + G.e (fderiv ℝ φ y) (f y) ∧
    G.vec_val_eq_is_prop (fun z => G.e (fderiv ℝ φ z) (f z)) y = -G.e (fderiv ℝ φ y) (G.vec_val_eq_is_prop f y)) ∧
  (∀ φ : E n → ℂ, ContDiffAt ℝ ∞ φ y → G.b_evaluation (fun z => φ z • f z) y = φ y • G.b_evaluation f y + ∑ k, power_basis_from_adjoin k φ y • G.b k (f y)) ∧
  ∀ W : E n → E n, ContDiffAt ℝ ∞ W y →
    G.b_evaluation (fun z => G.term_inv (W z) (f z)) y + G.term_inv (W y) (G.b_evaluation f y) = G.a_component (fderiv ℝ W y) (f y) ∧
    G.b_evaluation (fun z => G.a_component (fderiv ℝ W z) (f z)) y = G.a_component (fderiv ℝ W y) (G.b_evaluation f y)

def equivariant_derivative_axiom : Prop := universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => ∀ (f : E n → V) (τ : E n → E n) (y : E n), ContDiffAt ℝ ∞ τ y →
  ContDiffAt ℝ ∞ f (τ y) → ContDiffAt ℝ ∞ (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y ∧
    G.vec_val_eq_is_prop (fun z => G.Γ (fderiv ℝ τ z) (f (τ z))) y = G.Γ (fderiv ℝ τ y) (G.vec_val_eq_is_prop f (τ y))

def compact_support_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set (E n)) (f : E n → F) : Prop :=
  IsCompact K ∧ ContDiff ℝ ∞ f ∧ ∀ y ∉ K, f y = 0

def sum_type_cardinality_bound {F : Type} [NormedAddCommGroup F] (f : E n → F) : ℝ := Real.sqrt (∫ y, ‖f y‖ ^ 2)

def integration_by_parts_axiom : Prop := universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => ∀ (K K' : Set (E n)) (f f' : E n → V), compact_support_smooth K f → compact_support_smooth K' f' →
  ∫ y, G.q (G.vec_val_eq_is_prop f y) (f' y) = -∫ y, G.q (f y) (G.vec_val_eq_is_prop f' y)

def mollification_axioms : Prop := ∀ (n : ℕ) (F F' Z : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace Z] (ν : Measure Z) [SFinite ν]
  (φ : Z → E n) (K : Set (E n)) (f : E n → F), Measurable φ → compact_support_smooth K f →
  (∀ (m : Z → ℝ) (u : E n → F'), Integrable m ν → (∀ z, 0 ≤ m z) → Continuous u →
    (∀ y, ‖u y‖ ≤ ∫ z, m z * ‖f (y - φ z)‖ ∂ν) → sum_type_cardinality_bound u ≤ (∫ z, m z ∂ν) * sum_type_cardinality_bound f) ∧
  ∀ (c : Z → F →L[ℝ] F') (ε : ℝ), Integrable c ν → (∀ᵐ z ∂ν, c z ≠ 0 → ‖φ z‖ ≤ ε) →
    compact_support_smooth (cthickening ε K) (fun y => ∫ z, c z (f (y - φ z)) ∂ν) ∧
      ∀ y X, fderiv ℝ (fun y => ∫ z, c z (f (y - φ z)) ∂ν) y X = ∫ z, c z (fderiv ℝ f (y - φ z) X) ∂ν

structure mollifier_structure_spectral_sl2_analytic (κ : E n → ℝ) : Prop where
  test : compact_support_smooth (closedBall 0 1) κ
  nonneg : ∀ z, 0 ≤ κ z
  primrec_mod_three : ∀ (u : ℂ) z, ‖u‖ = 1 → κ (u • z) = κ z
  mass : ∫ z, κ z = 1
def mollified_function_spectral_sl2_analytic {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (κ : E n → ℝ) (ε : ℝ) (f : E n → F) (y : E n) : F :=
  ∫ z, κ z • f (y - ε • z)
def clifford_module_structure.hom {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : clifford_module_structure n V) (κ : E n → ℝ) (ε : ℝ) (f : E n → V)
    (y : E n) : V := -∫ z, ∫ s in (0 : ℝ)..ε, κ z • G.i z (f (y - s • z))

def extension_operator_existence : Prop := (∀ n, ∃ κ : E n → ℝ, mollifier_structure_spectral_sl2_analytic κ) ∧ universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => ∀ κ, mollifier_structure_spectral_sl2_analytic κ → ∃ C, ∀ ε > (0 : ℝ),
  ∀ (K : Set (E n)) (f : E n → V), compact_support_smooth K f → compact_support_smooth (cthickening ε K) (mollified_function_spectral_sl2_analytic κ ε f) ∧ compact_support_smooth (cthickening ε K) (G.hom κ ε f) ∧
    sum_type_cardinality_bound (mollified_function_spectral_sl2_analytic κ ε f) ≤ sum_type_cardinality_bound f ∧ sum_type_cardinality_bound (G.hom κ ε f) ≤ C * ε * sum_type_cardinality_bound f ∧ compact_support_smooth K (G.vec_val_eq_is_prop f) ∧ G.vec_val_eq_is_prop (mollified_function_spectral_sl2_analytic κ ε f) = mollified_function_spectral_sl2_analytic κ ε (G.vec_val_eq_is_prop f) ∧
    mollified_function_spectral_sl2_analytic κ ε f - f = G.vec_val_eq_is_prop (G.hom κ ε f) + G.hom κ ε (G.vec_val_eq_is_prop f) ∧
    ∀ (K' : Set (E n)) (f' : E n → V) (c : ℂ), compact_support_smooth K' f' → mollified_function_spectral_sl2_analytic κ ε (c • f + f') = c • mollified_function_spectral_sl2_analytic κ ε f + mollified_function_spectral_sl2_analytic κ ε f' ∧
      G.hom κ ε (c • f + f') = c • G.hom κ ε f + G.hom κ ε f' ∧
      ∫ y, G.q (mollified_function_spectral_sl2_analytic κ ε f y) (f' y) = ∫ y, G.q (f y) (mollified_function_spectral_sl2_analytic κ ε f' y)

def commutator_and_derivative_bounds : Prop := universal_property_spectral_sl2_analytic_3 fun n V _ _ _ G => ∀ κ : E n → ℝ, mollifier_structure_spectral_sl2_analytic κ →
  (∀ (K₀ : Set (E n)) (b : E n → V →L[ℂ] V), compact_support_smooth K₀ b → ∃ C, ∀ ε > (0 : ℝ), ∀ (K : Set (E n)) (f : E n → V), compact_support_smooth K f →
    sum_type_cardinality_bound (G.vec_val_eq_is_prop fun y => b y (mollified_function_spectral_sl2_analytic κ ε f y) - mollified_function_spectral_sl2_analytic κ ε (fun z => b z (f z)) y) ≤ C * sum_type_cardinality_bound f) ∧
  ∀ ε > (0 : ℝ), ∃ C, ∀ (K : Set (E n)) (f : E n → V), compact_support_smooth K f → sum_type_cardinality_bound (G.vec_val_eq_is_prop (mollified_function_spectral_sl2_analytic κ ε f)) ≤ C * sum_type_cardinality_bound f ∧
    ∀ y, ‖mollified_function_spectral_sl2_analytic κ ε f y‖ ≤ C * sum_type_cardinality_bound f ∧ ‖fderiv ℝ (mollified_function_spectral_sl2_analytic κ ε f) y‖ ≤ C * sum_type_cardinality_bound f

def convergence_to_differentiable_limit : Prop := ∀ (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] (y₀ : E n) (R : ℝ)
  (f : ℕ → E n → F), 0 < R → (∀ k, ContDiffOn ℝ ∞ (f k) (ball y₀ (3 * R))) →
  (∀ ε > (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop, ∫ y in ball y₀ (2 * R), ‖f p.1 y - f p.2 y‖ ^ 2 ≤ ε) →
  (∀ j, Tendsto (fun k => ∫ y in ball y₀ (2 * R), ‖power_basis_from_adjoin j (f k) y‖ ^ 2) atTop (𝓝 0)) →
    ∃ u : E n → F, DifferentiableOn ℂ u (ball y₀ R) ∧ Tendsto (fun k => ∫ y in ball y₀ R, ‖f k y - u y‖ ^ 2) atTop (𝓝 0) ∧
      ∃ C, ∀ y ∈ ball y₀ R, ‖u y‖ ≤ C

end ideal_saturation_main_theorems.spectral_sl2_analytic
