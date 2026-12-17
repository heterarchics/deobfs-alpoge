import Proofs.fast_growing_bounds_algebraic
import Proofs.fast_growing_bounds_algebraic_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation
open MvPolynomial Complex Matrix
open scoped Real Classical

abbrev V (a : ℕ) := Fin a → ℂ
abbrev algebraic_structure_data_centralizer_adjoin_approximation (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
def subspace_data_structure (ρ : ℝ) (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ < ρ}
def monotone_predicate_le (a : ℕ) : Set (V a) := {x | ∀ j, x j ≠ 0 ∧ ‖x j‖ ≤ 1}
section
variable {s a m r : ℕ} (ζ : V s) (R : ℕ)
def is_algebraic_relation {κ : Type} (Q : MvPolynomial κ ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin s ⊕ κ) ℤ, spectral_gap_data R P ∧ Q = aeval (Sum.elim (fun i => C (ζ i)) X) P
structure good_growth_bound (F : ℕ → ℕ) : Prop where
  to_onnf_abbrev : fast_growing_structure F
  up : s ≤ F 0 ∧ ∀ i, ‖ζ i‖ ≤ F 0
  lo : ∀ R (P : MvPolynomial (Fin s) ℤ), spectral_gap_data R P → aeval ζ P ≠ 0 → 1 ≤ F R * ‖aeval ζ P‖
def is_vanishing_on_set (S : Set (V a)) (f : V a → ℂ) : Prop :=
  ∃ Q : MvPolynomial (Option (Fin a)) ℂ, is_algebraic_relation ζ R Q ∧ Q ≠ 0 ∧ ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0
def transcendental_witness (S : Set (V a)) (f : V a → V m) (g : V a → ℂ) : Prop :=
  ∃ P : MvPolynomial (Fin m) ℂ, P.totalDegree ≤ R ∧ ∀ x ∈ S, g x = eval (f x) P
def analytic_with_poly_derivatives (S : Set (V a)) (f : V a → V m) : Prop :=
  AnalyticOnNhd ℂ f S ∧ ∀ i j, transcendental_witness R S f fun x => fderiv ℂ f x (Pi.single j 1) i
def is_good_map (ρ : ℝ) (φ : V a → V r) : Prop := a ≤ R ∧ r ≤ R ∧ ∃ m ≤ R, ∃ f : V a → V m, analytic_with_poly_derivatives R (subspace_data_structure ρ a) f ∧
  (∀ i, is_vanishing_on_set ζ R (subspace_data_structure ρ a) (f · i)) ∧ ∀ k, ∃ i, ∀ x ∈ subspace_data_structure ρ a, φ x k = f x i
def big_bruhat_decomposition_data (ρ : ℝ) (φ : V a → V r) : Prop := is_good_map ζ R ρ φ ∧ ∀ x ∈ subspace_data_structure ρ a, Function.Injective (fderiv ℂ φ x)
def auxiliary_structure_for_height_bound (S : Set (V r)) (Q : ∀ a, (V a → V r) → Prop) : Prop := ∃ N ≤ R, ∃ (a : Fin N → ℕ) (φ : ∀ i, V (a i) → V r),
  (∀ i, big_bruhat_decomposition_data ζ R 1000 (φ i) ∧ Q _ (φ i)) ∧ ∀ p ∈ S, ∃ i, ∃ x ∈ monotone_predicate_le (a i), φ i x = p
def integrality_expansion (a : ℕ) (φ : V a → V r) : Prop := ∀ Q : MvPolynomial (Fin r) ℂ, is_algebraic_relation ζ R Q →
  (∀ x ∈ subspace_data_structure 1000 a, eval (φ x) Q = 0) ∨ ∀ x ∈ subspace_data_structure 1000 a, eval (φ x) Q ≠ 0
def mono (M : Matrix (Fin a) (Fin a) ℕ) (w : V a) : V a := fun j => ∏ i, w i ^ M j i
def box_sum_over_finite_set (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : Polynomial ℂ :=
  aeval (fun o => o.elim Polynomial.X fun i => Polynomial.C (p i)) Q
end
def is_pull_family (k : ℕ) (P : ∀ {s : ℕ}, V s → ℕ → ℕ → Prop) : Prop := ∀ s (ζ : V s) F R, good_growth_bound ζ F → growth_param_conditions R → P ζ R (F^[k] R)

def step_two_vanishing_transfer : Prop := is_pull_family 2 fun ζ R R' => ∀ a m ρ (g : V a → V m) (h : V a → ℂ) (Q : MvPolynomial (Option (Fin m)) ℂ), a ≤ R → m ≤ R →
  AnalyticOnNhd ℂ g (subspace_data_structure ρ a) → AnalyticOnNhd ℂ h (subspace_data_structure ρ a) → (∀ i, is_vanishing_on_set ζ R (subspace_data_structure ρ a) (g · i)) → is_algebraic_relation ζ R Q →
  (∀ x ∈ subspace_data_structure ρ a, (box_sum_over_finite_set Q (g x)).eval (h x) = 0) → (∃ x ∈ subspace_data_structure ρ a, box_sum_over_finite_set Q (g x) ≠ 0) → is_vanishing_on_set ζ R' (subspace_data_structure ρ a) h
def composition_compatibility : Prop := is_pull_family 4 fun ζ R R' => ∀ a r ρ (φ : V a → V r), is_good_map ζ R ρ φ → AnalyticOnNhd ℂ φ (subspace_data_structure ρ a) ∧
  (∀ R₁ ρ₁, R ≤ R₁ → ρ₁ ≤ ρ → is_good_map ζ R₁ ρ₁ φ) ∧
  (∀ a' ρ' (ψ : V a' → V a), is_good_map ζ R ρ' ψ → Set.MapsTo ψ (subspace_data_structure ρ' a') (subspace_data_structure ρ a) → is_good_map ζ R' ρ' (φ ∘ ψ)) ∧
  (∀ r' (φ' : V a → V r'), is_good_map ζ R ρ φ' → is_good_map ζ R' ρ fun x => Fin.append (φ x) (φ' x)) ∧
  ∀ r' ≤ R, ∀ (h : V a → V r') (Q : Fin r' → MvPolynomial (Option (Fin r)) ℂ), AnalyticOnNhd ℂ h (subspace_data_structure ρ a) →
    (∀ i, is_algebraic_relation ζ R (Q i) ∧ ∀ x ∈ subspace_data_structure ρ a, (box_sum_over_finite_set (Q i) (φ x)).eval (h x i) = 0 ∧ (box_sum_over_finite_set (Q i) (φ x)).derivative.eval (h x i) ≠ 0) →
      is_good_map ζ R' ρ h
def step_two_norm_bound : Prop := is_pull_family 2 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (subspace_data_structure 1000 a) → is_vanishing_on_set ζ R (subspace_data_structure 1000 a) f →
  ∀ x ∈ subspace_data_structure 900 a, ‖f x‖ * ∏ j, ‖x j‖ ^ R ≤ R'
def commuting_scaling_property : Prop := is_pull_family 3 fun ζ R R' => ∀ a ≤ R, ∀ f, AnalyticOnNhd ℂ f (subspace_data_structure 1000 a) → is_vanishing_on_set ζ R (subspace_data_structure 1000 a) f →
  (∀ x ∈ subspace_data_structure 1000 a, f x ≠ 0) → ∃ α : Fin a → ℤ, (∀ j, |α j| ≤ R') ∧
    ∀ x ∈ subspace_data_structure 800 a, ‖f x‖ ≤ R' * ∏ j, ‖x j‖ ^ α j ∧ ∏ j, ‖x j‖ ^ α j ≤ R' * ‖f x‖
def lipschitz_bound_statement : Prop := ∀ a (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (subspace_data_structure 3 a) → (∀ x ∈ subspace_data_structure 3 a, ‖f x‖ ≤ B) →
  ∀ x ∈ subspace_data_structure 2 a, ∀ y ∈ subspace_data_structure 2 a, ‖f x - f y‖ ≤ a * B * ‖x - y‖
def submodule_matrix_factorization : Prop := is_pull_family 1 fun ζ R R' => ∀ a ≤ R, auxiliary_structure_for_height_bound ζ R' (monotone_predicate_le a) fun a' ψ =>
  Set.MapsTo ψ (subspace_data_structure 1000 a') (subspace_data_structure (1 + 1 / R) a) ∧ ∀ x ∈ subspace_data_structure 1000 a', ∀ y ∈ subspace_data_structure 1000 a', ‖ψ x - ψ y‖ ≤ 1 / R
def power_series_order_bound : Prop := is_pull_family 1 fun ζ R R' => ∀ a ≤ R, (∀ (M : Matrix (Fin a) (Fin a) ℕ) ρ, (∀ i j, M i j ≤ R) →
    (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 → big_bruhat_decomposition_data ζ R' ρ (mono M)) ∧
  ∀ Γ : Finset (Fin a → ℤ), Γ.card ≤ R → (∀ γ ∈ Γ, ∀ j, |γ j| ≤ R) → ∃ 𝒜 : Finset (Matrix (Fin a) (Fin a) ℕ), 𝒜.card ≤ R' ∧
    (∀ M ∈ 𝒜, (∀ i j, M i j ≤ R') ∧ (M.map (Nat.cast : ℕ → ℤ)).det ≠ 0 ∧
      ∀ γ ∈ Γ, 0 ≤ γ ᵥ* M.map Nat.cast ∨ γ ᵥ* M.map Nat.cast ≤ 0) ∧ ∀ x ∈ monotone_predicate_le a, ∃ M ∈ 𝒜, ∃ w ∈ monotone_predicate_le a, mono M w = x
def polynomial_root_invariance : Prop := is_pull_family 2 fun ζ R R' => ∀ r ≤ R, ∀ Q : MvPolynomial (Option (Fin r)) ℂ, is_algebraic_relation ζ R Q → ∀ p p' : V r,
  (∀ P, is_algebraic_relation ζ R' P → (eval p P = 0 ↔ eval p' P = 0)) →
    (box_sum_over_finite_set Q p).degree = (box_sum_over_finite_set Q p').degree ∧ (box_sum_over_finite_set Q p).roots.toFinset.card = (box_sum_over_finite_set Q p').roots.toFinset.card
def one_implies_rho : Prop := ∀ (a d k : ℕ) (ρ : ℝ) (P : V a → Polynomial ℂ), 0 < ρ → (∀ i, AnalyticOnNhd ℂ (fun x => (P x).coeff i) (subspace_data_structure (ρ ^ d.factorial) a)) →
  (∀ x ∈ subspace_data_structure (ρ ^ d.factorial) a, (P x).degree = d ∧ (P x).roots.toFinset.card = k) → ∃ r : V a → V k, AnalyticOnNhd ℂ r (subspace_data_structure ρ a) ∧
    ∀ w ∈ subspace_data_structure ρ a, Function.Injective (r w) ∧ ∀ Y, (P (w ^ d.factorial)).eval Y = 0 ↔ Y ∈ Set.range (r w)
def pushout_property : Prop := is_pull_family 60 fun ζ R R' => ∀ a k (r : V a → V k), is_good_map ζ R 1000 r → (∀ x ∈ subspace_data_structure 1000 a, Function.Injective (r x)) →
  auxiliary_structure_for_height_bound ζ R' {p : V (a + 1) | Fin.tail p ∈ monotone_predicate_le a ∧ p 0 ∉ Set.range (r (Fin.tail p))} fun a' ψ =>
    ∀ w ∈ subspace_data_structure 1000 a', Fin.tail (ψ w) ∈ subspace_data_structure 1000 a ∧ ψ w 0 ∉ Set.range (r (Fin.tail (ψ w)))
def one_step_reduction : Prop := ∀ s (ζ : V s) F R R₁ r, good_growth_bound ζ F → growth_param_conditions R → r ≤ R → F^[5] R ≤ R₁ →
  auxiliary_structure_for_height_bound ζ R₁ (Set.univ : Set (V r)) (integrality_expansion ζ (F^[5] R)) → auxiliary_structure_for_height_bound ζ (F^[110] R₁) (Set.univ : Set (V (r + 1))) (integrality_expansion ζ R)
def uniform_iteration_covering : Prop := ∀ s (ζ : V s) F R r, good_growth_bound ζ F → growth_param_conditions R → r ≤ R → auxiliary_structure_for_height_bound ζ (F^[115 * r] R) (Set.univ : Set (V r)) (integrality_expansion ζ R)
def existence_of_iteration_function : Prop := ∀ s (ζ : V s), ∃ F, good_growth_bound ζ F
def specific_iteration_function_exists : Prop := ∀ s (ζ : V s) R, growth_param_conditions R → s ≤ R → (∀ i, vanishing_ideal_cone_geometry R (ζ i)) → good_growth_bound ζ fun t => A 10 (t + R)

def full_partition_conditions (η : ℝ) (a : ℕ) : Set (V a) := {z | ∀ j, -η < (z j).im}
def bounded_strip_region (a : ℕ) : Set (V a) := {z | ∀ j, |(z j).re| < 1 ∧ -(1 / 4) < (z j).im}
def exp_decay_factor {a : ℕ} (z : V a) : V a := fun j => exp (2 * π * I * z j)
def polynomial_derivative_sum (N : ℕ) (p : ℕ → Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range N, (p i).eval z * iteratedDeriv i g z
def column_operation_step : Prop := ∀ n K : ℕ, ∃ p : ℕ → Polynomial ℂ, (∀ i, (p i).natDegree ≤ n) ∧
  (∀ q : Polynomial ℂ, q.natDegree < n → ∀ z, polynomial_derivative_sum (n * (K + 2) + 1) p q.eval z = q.eval 0) ∧
  ∀ (g : ℂ → ℂ) (B : ℝ), AnalyticOnNhd ℂ g {z | -(1 / 2) < z.im} →
    (∀ z : ℂ, -(1 / 2) < z.im → (fwdDiff 1)^[n] g z = 0) →
    (∀ z : ℂ, -(1 / 2) < z.im → |z.re| ≤ n + 2 → ‖g z‖ ≤ B * Real.exp (2 * π * K * z.im)) →
    ∀ z : ℂ, -(1 / 4) < z.im → |z.re| < 1 → ‖polynomial_derivative_sum (n * (K + 2) + 1) p g z‖ ≤ iterated_power_tower_bounded_height_finiteness 3 (n + K + 9) * B ∧
      ‖deriv (polynomial_derivative_sum (n * (K + 2) + 1) p g) z‖ ≤ iterated_power_tower_bounded_height_finiteness 3 (n + K + 9) * B * Real.exp (-π * z.im)
def heat_kernel_expansion : Prop := ∀ a L (f : V a → ℂ) (B : ℝ), AnalyticOnNhd ℂ f (full_partition_conditions (3 / 4) a) →
  (∀ z ∈ full_partition_conditions (3 / 4) a, ‖f z‖ ≤ B ∧ ∀ j, f (z + Pi.single j 1) = f z) → ∃ P : MvPolynomial (Fin a) ℂ, P.totalDegree ≤ a * L ∧
    ∀ z ∈ full_partition_conditions (1 / 2) a, ‖f z - eval (exp_decay_factor z) P‖ ≤ (9 * (L + 1)) ^ a * B / 2 ^ L
abbrev complex_matrix_analytic_diophantine_approximation (n m : ℕ) := Matrix (Fin n) (Fin m) ℂ
structure cell_lifting_data (R : ℕ) {a n q : ℕ} (G : V a → complex_matrix_analytic_diophantine_approximation n q) (G' : V a → complex_matrix_analytic_diophantine_approximation q n) (T : Fin a → algebraic_structure_data_centralizer_adjoin_approximation n) : Prop where
  dim : a ≤ R ∧ n ≤ R ∧ q ≤ R
  analytic : ∀ i k, AnalyticOnNhd ℂ (G · i k) (full_partition_conditions (3 / 4) a) ∧ AnalyticOnNhd ℂ (G' · k i) (full_partition_conditions (3 / 4) a)
  teichm_ller_lift : ∀ j, (T j - 1) ^ 3 = 0 ∧ (∀ l, Commute (T j) (T l)) ∧ ∀ i k, ‖T j i k‖ ≤ R
  affine_transform : ∀ z ∈ full_partition_conditions (3 / 4) a, G z * G' z = 1 ∧ ∀ j, G (z + Pi.single j 1) = T j * G z ∧ G' (z + Pi.single j 1) * T j = G' z
  to_onnf_abbrev : ∀ z ∈ full_partition_conditions (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → ∀ i k,
    ‖G z i k‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1)) ∧ ‖G' z k i‖ ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))
def zeta_measure_structure (R : ℕ) {a n q m : ℕ} (f : V a → V m) (G : V a → complex_matrix_analytic_diophantine_approximation n q) : Prop := ∀ j, ∃ Ω : V a → algebraic_structure_data_centralizer_adjoin_approximation q,
  (∀ i k, transcendental_witness R (full_partition_conditions (3 / 4) a) f (Ω · i k)) ∧ ∀ z ∈ full_partition_conditions (3 / 4) a, ∀ i k, fderiv ℂ (G · i k) z (Pi.single j 1) = (G z * Ω z : complex_matrix_analytic_diophantine_approximation n q) i k
def twist_bound_statement : Prop := ∀ R a n q m (f : V a → V m) (G : V a → complex_matrix_analytic_diophantine_approximation n q) G' T, growth_param_conditions R → cell_lifting_data R G G' T → analytic_with_poly_derivatives R (full_partition_conditions (3 / 4) a) f → zeta_measure_structure R f G →
  (∀ j, transcendental_witness R (full_partition_conditions (3 / 4) a) f (· j) ∧ transcendental_witness R (full_partition_conditions (3 / 4) a) f (exp_decay_factor · j) ∧ transcendental_witness R (full_partition_conditions (3 / 4) a) f fun z => (exp_decay_factor z j)⁻¹) →
  ∃ B : V a → complex_matrix_analytic_diophantine_approximation q n, (∀ i k, transcendental_witness (A 1 R) (full_partition_conditions (3 / 4) a) f (B · i k)) ∧ ∀ z ∈ bounded_strip_region a, ∀ i k, ‖(G z * B z - 1 : algebraic_structure_data_centralizer_adjoin_approximation n) i k‖ ≤ 1 / (2 * n) ∧
    ∀ j, ‖fderiv ℂ (fun w => (G w * B w : algebraic_structure_data_centralizer_adjoin_approximation n) i k) z (Pi.single j 1)‖ ≤ A 1 R * Real.exp (-π * (z j).im)

end fast_growing_bounds_algebraic.analytic_diophantine_approximation
