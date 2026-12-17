import Proofs.matrix_gramian_commutator

noncomputable section

open Filter Topology Asymptotics Polynomial Metric
open Matrix hiding vec
open scoped InnerProductSpace
open derivation_frame_existence derivation_frame_existence.spectral_sl2_analytic

namespace ideal_saturation_main_theorems.spectral_sl2_analytic

section Grading
variable {A : Type} [Ring A] [Algebra ℂ A]

def pair_index_to_nat (n j : ℕ) : ℂ := (n : ℂ) - 2 * (j : ℂ)

def is_nodal_root (n : ℕ) (T : A) : Prop := aeval T (Lagrange.nodal (Finset.range (n + 1)) (pair_index_to_nat n)) = 0

def probability_x (n k : ℕ) (T : A) : A := aeval T (Lagrange.basis (Finset.range (n + 1)) (pair_index_to_nat n) k)

def to_module_map (n k : ℕ) (T : A) : A := ∑ j ∈ Finset.range k, probability_x n j T

def sign_of_bool (n : ℕ) (T : A) : A := ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • probability_x n k T

def weight_data (T X : A) (c : ℂ) : Prop := T * X - X * T = c • X

structure sl2_triple_structure_spectral_sl2_analytic (L Λ h : A) : Prop where
  commutator_eq_h : L * Λ - Λ * L = h
  hL : weight_data h L 2
  hΛ : weight_data h Λ (-2)
  nil : IsNilpotent Λ

end Grading

def smooth_implies_analytic_spectral_sl2_analytic_3 : Prop := ∀ (B F : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F] (f : B → F) (O : Set B), IsOpen O →
    DifferentiableOn ℂ f O → ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f O

def spectral_decomposition_axioms : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (n : ℕ) (T : A),
  (∀ T' X : A, T' * X = X * T → (∀ k, probability_x n k T' * X = X * probability_x n k T) ∧ sign_of_bool n T' * X = X * sign_of_bool n T) ∧
  (∀ (R : A → A → Prop) (T' : A), R 1 1 → R T T' → (∀ x x' y y', R x x' → R y y' → R (x + y) (x' + y') ∧ R (x * y) (y' * x')) →
    (∀ (c : ℝ) x x', R x x' → R ((c : ℂ) • x) ((c : ℂ) • x')) → (∀ k, R (probability_x n k T) (probability_x n k T')) ∧ R (sign_of_bool n T) (sign_of_bool n T')) ∧
  (is_nodal_root n T → (∀ j k, probability_x n j T * probability_x n k T = if j = k then probability_x n k T else 0) ∧ (∀ k, n < k → probability_x n k T = 0) ∧
    to_module_map n (n + 1) T = 1 ∧ (∀ k, T * probability_x n k T = pair_index_to_nat n k • probability_x n k T) ∧ sign_of_bool n T * sign_of_bool n T = 1 ∧
    (∀ k, sign_of_bool n T * probability_x n k T = (-1 : ℂ) ^ k • probability_x n k T) ∧
    (∀ X, weight_data T X (-2) → probability_x n 0 T * X = 0 ∧ (∀ k, probability_x n (k + 1) T * X = X * probability_x n k T) ∧ sign_of_bool n T * X = -(X * sign_of_bool n T)) ∧
    (∀ X, weight_data T X 2 → X * probability_x n 0 T = 0 ∧ (∀ k, X * probability_x n (k + 1) T = probability_x n k T * X) ∧ sign_of_bool n T * X = -(X * sign_of_bool n T)) ∧
    (∀ l : List A, (∀ X ∈ l, weight_data T X (-2)) → n < l.length → l.prod = 0)) ∧
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : A →ₐ[ℂ] Module.End ℂ V) (k : ℕ) (v : V), k ≤ n →
    ρ T v = pair_index_to_nat n k • v → (∀ j, j ≤ n → ρ (probability_x n j T) v = if j = k then v else 0) ∧ ρ (sign_of_bool n T) v = (-1 : ℂ) ^ k • v

def no_intermediate_weight : Prop := ∀ (A : Type) [Ring A] [Algebra ℂ A] (L Λ h X : A) (m : ℕ), sl2_triple_structure_spectral_sl2_analytic L Λ h → Commute L X →
  weight_data h X (-((m : ℂ) + 1)) → X = 0

section Period
variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

structure row_op_closed_property {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (n : ℕ) (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A)
    (θ' : B → B →ₗ⋆[ℂ] A) : Prop where
  isOpen : IsOpen O
  subring_of_pairs : ∀ t ∈ O, is_nodal_root n (N t)
  wt : ∀ t ∈ O, ∀ v, weight_data (N t) (θ t v) (-2) ∧ weight_data (N t) (θ' t v) 2
  deriv : ∀ s ∈ O, (fun t => N t - N s - (2 : ℂ) • (θ s (t - s) + θ' s (t - s))) =o[𝓝 s] fun t => t - s

structure star_analytic_gauge_data {A : Type} [Ring A] [Algebra ℂ A] [Star A] (small : (B → A) → B → Prop) (n : ℕ) (O : Set B) (N : B → A)
    (θ : B → B →ₗ[ℂ] A) (U U' : B → A) : Prop where
  isOpen : IsOpen O
  subring_of_pairs : ∀ t ∈ O, is_nodal_root n (N t) ∧ star (N t) = N t
  wt : ∀ t ∈ O, ∀ v, weight_data (N t) (θ t v) (-2)
  inv : ∀ t ∈ O, U t * U' t = 1 ∧ U' t * U t = 1
  flat : ∀ s ∈ O, ∀ t ∈ O, star (U' t) * sign_of_bool n (N t) * U' t = star (U' s) * sign_of_bool n (N s) * U' s
  deriv : ∀ s ∈ O, small (fun t => U t * N t * U' t - U s * N s * U' s -
    (2 : ℂ) • (U s * (θ s (t - s) - star (θ s (t - s))) * U' s)) s

def coefficient_factorization_sieve_bilinear_intersection_axioms {A : Type} [Norm A] (f : B → A) (s : B) : Prop := f =o[𝓝 s] fun t => t - s
def matrix_entries_o_at_point {r : ℕ} (f : B → Matrix (Fin r) (Fin r) ℂ) (s : B) : Prop := ∀ i j, (fun t => f t i j) =o[𝓝 s] fun t => t - s

def eventually_differentiable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (f : B → F) (s : B) : Prop := ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ f t

structure gauge_frame_existence (n r : ℕ) (O : Set B) (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) : Prop where
  isOpen : IsOpen O
  comm : ∀ t ∈ O, ∀ v w, Commute (θ t v) (θ t w)
  nil : ∀ t ∈ O, ∀ l : List B, n < l.length → (l.map (θ t)).prod = 0
  subring_of_pairs : ∀ t ∈ O, ∃ N, is_nodal_root n N ∧ Nᴴ = N ∧ ∀ v, weight_data N (θ t v) (-2)
  frame : ∀ s ∈ O, ∃ (C : ℝ) (A Y : B → Matrix (Fin r) (Fin r) ℂ), 0 ≤ C ∧ A s = 1 ∧ Y s = 1 ∧
    (∀ᶠ t in 𝓝 s, integer_symplectic_pairing (θ s (t - s)) (A t) (Y t) (C * ‖t - s‖ ^ 3)) ∧
    (∀ v i j, eventually_differentiable (fun t => ((Y t)ᴴ * θ t v * A t) i j) s) ∧ ∀ Ω ∈ 𝓗 s, eventually_differentiable (fun t => (Y t)ᴴ *ᵥ Ω t) s

inductive field_data {r : ℕ} (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (𝓗 : B → Set (B → Fin r → ℂ)) (s : B) :
    (B → Fin r → ℂ) → Prop
  | base (Ω) : Ω ∈ 𝓗 s → field_data θ 𝓗 s Ω
  | field (x) (v : B) : field_data θ 𝓗 s x → field_data θ 𝓗 s fun t => θ t v *ᵥ x t
  | add (x y) : field_data θ 𝓗 s x → field_data θ 𝓗 s y → field_data θ 𝓗 s (x + y)
  | smul (x) (f : B → ℂ) : eventually_differentiable f s → field_data θ 𝓗 s x → field_data θ 𝓗 s fun t => f t • x t

end Period

def holds_for_all_complex_spaces (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], Prop) : Prop :=
  ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B], p B

def differentiable_idempotent_approximation : Prop := holds_for_all_complex_spaces fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), row_op_closed_property n O N θ θ' → ∀ k, ∀ s ∈ O,
    coefficient_factorization_sieve_bilinear_intersection_axioms (fun t => to_module_map n k (N t) - to_module_map n k (N s) - ((1 - to_module_map n k (N s)) * θ s (t - s) * to_module_map n k (N s) +
      to_module_map n k (N s) * θ' s (t - s) * (1 - to_module_map n k (N s)))) s

def existence_idempotent_extension : Prop := holds_for_all_complex_spaces fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  (O : Set B) (P : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), IsOpen O → (∀ t ∈ O, P t * P t = P t) →
  (∀ s ∈ O, coefficient_factorization_sieve_bilinear_intersection_axioms (fun t => P t - P s - ((1 - P s) * θ s (t - s) * P s + P s * θ' s (t - s) * (1 - P s))) s) →
    ∀ s ∈ O, ∃ G : B → A, G s = P s ∧ (∀ v, fderiv ℂ G s v = (1 - P s) * θ s v * P s) ∧
      ∀ᶠ t in 𝓝 s, DifferentiableAt ℂ G t ∧ G t * P t = P t ∧ P t * G t = G t ∧ P s * G t = P s ∧ G t * P s = G t ∧
        ∀ v, (1 - P t) * fderiv ℂ G t v = (1 - P t) * θ t v * G t

def unitary_correction_cstar : Prop := holds_for_all_complex_spaces fun B _ _ _ => ∀ (A : Type) [CStarAlgebra A] (n : ℕ) (O : Set B) (N : B → A)
  (θ : B → B →ₗ[ℂ] A) (U U' : B → A), star_analytic_gauge_data coefficient_factorization_sieve_bilinear_intersection_axioms n O N θ U U' → ∀ s ∈ O, ∃ (C : ℝ) (X Y : B → A),
    0 ≤ C ∧ X s = 1 ∧ Y s = 1 ∧ (∀ v, eventually_differentiable (fun t => star (Y t) * θ t v * X t) s) ∧
    ∀ᶠ t in 𝓝 s, star (Y t) * X t = 1 ∧ star (Y t) * probability_x n 0 (N t) = probability_x n 0 (N s) * U' s * U t * probability_x n 0 (N t) ∧
      ‖star (X t) * X t - (1 + θ s (t - s) * star (θ s (t - s)) - star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3 ∧
      ‖star (Y t) * Y t - (1 - θ s (t - s) * star (θ s (t - s)) + star (θ s (t - s)) * θ s (t - s))‖ ≤ C * ‖t - s‖ ^ 3

def commuting_connection_values : Prop := holds_for_all_complex_spaces fun B _ _ _ => ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (n : ℕ)
  (O : Set B) (N : B → A) (θ : B → B →ₗ[ℂ] A) (θ' : B → B →ₗ⋆[ℂ] A), row_op_closed_property n O N θ θ' → ∀ s ∈ O, ∀ v w,
    Commute (θ s v) (θ s w)

def eigenvector_bundle_existence : Prop := holds_for_all_complex_spaces fun B _ _ _ => ∀ (n r : ℕ) (O : Set B) (N : B → Matrix (Fin r) (Fin r) ℂ)
  (θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (U U' : B → Matrix (Fin r) (Fin r) ℂ), star_analytic_gauge_data matrix_entries_o_at_point n O N θ U U' →
    gauge_frame_existence n r O θ fun s => {Ω | (∀ᶠ t in 𝓝 s, N t *ᵥ Ω t = (n : ℂ) • Ω t) ∧ eventually_differentiable (fun t => U t *ᵥ Ω t) s}

def universal_quantifier_over_spectral_data (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (_n r : ℕ) (set_b : Set B)
    (h_embedding_2 : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ) (set_param : B → Set (B → Fin r → ℂ)), Prop) : Prop :=
  holds_for_all_complex_spaces fun B _ _ _ => ∀ n r O θ 𝓗, gauge_frame_existence n r O θ 𝓗 → p B n r O θ 𝓗

abbrev ev {r : ℕ} (x : Fin r → ℂ) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 x

def continuous_inner_product_condition : Prop := universal_quantifier_over_spectral_data fun _ _ _ _ n r O θ 𝓗 => gauge_frame_existence n r O θ (fun s => {x | field_data θ 𝓗 s x}) ∧ ∀ s ∈ O,
  (∀ v w, ContinuousAt (fun t => ⟪to_int_finsupp (θ t v), to_int_finsupp (θ t w)⟫_ℂ) s) ∧
    ∀ x ∈ 𝓗 s, ∀ y ∈ 𝓗 s, ContinuousAt (fun t => ⟪ev (x t), ev (y t)⟫_ℂ) s

def gramian_vanishing_lower_bound : Prop := universal_quantifier_over_spectral_data fun B _ _ _ _ r O θ 𝓗 => ∀ (p : ℕ) (Φ : ℂ → B) (t₀ : ℂ) (x : Fin p → B → Fin r → ℂ),
  AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, x a ∈ 𝓗 (Φ t₀) ∧ ∀ v, θ (Φ t₀) v *ᵥ x a (Φ t₀) = 0) →
  0 < gram_determinant_derivation_frame_existence (fun a => ev (x a (Φ t₀))) → local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => ev (x a (Φ t))) t₀ 0

def matrix_orthogonal_commutator_bound : Prop := ∀ (n r p : ℕ) (N T : Matrix (Fin r) (Fin r) ℂ) (Y : Fin p → Matrix (Fin r) (Fin r) ℂ), is_nodal_root n N →
  Nᴴ = N → weight_data N T (-2) → Orthonormal ℂ (fun a => to_int_finsupp (Y a)) → to_int_finsupp T ∈ Submodule.span ℂ (Set.range fun a => to_int_finsupp (Y a)) →
    4 / ((n : ℝ) + 1) ^ 2 * (‖to_int_finsupp T‖ ^ 2 / r) ≤ ∑ a, ‖to_int_finsupp (Tᴴ * Y a - Y a * Tᴴ)‖ ^ 2

def gramian_log_derivative_bound_analytic : Prop := universal_quantifier_over_spectral_data fun B _ _ _ n r O θ _ =>
  ∀ (p : ℕ) (Φ : ℂ → B) (ξ : Fin p → ℂ → B) (t₀ : ℂ), AnalyticAt ℂ Φ t₀ → Φ t₀ ∈ O → (∀ a, AnalyticAt ℂ (ξ a) t₀) →
    0 < gram_determinant_derivation_frame_existence (fun a => to_int_finsupp (θ (Φ t₀) (ξ a t₀))) →
      local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => to_int_finsupp (θ (Φ t) (ξ a t))) t₀ 0 ∧
      (θ (Φ t₀) (deriv Φ t₀) ∈ Submodule.span ℂ (Set.range fun a => θ (Φ t₀) (ξ a t₀)) →
        local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => to_int_finsupp (θ (Φ t) (ξ a t))) t₀
          (4 / ((n : ℝ) + 1) ^ 2 * (‖to_int_finsupp (θ (Φ t₀) (deriv Φ t₀))‖ ^ 2 / r)))

def gramian_log_derivative_ball_bound : Prop := universal_quantifier_over_spectral_data fun B _ _ _ n r O θ _ =>
  ∀ (Φ : ℂ → B) (t₀ t : ℂ) (R : ℝ), DifferentiableOn ℂ Φ (ball t₀ R) → Set.MapsTo Φ (ball t₀ R) O → t ∈ ball t₀ R →
    4 / ((n : ℝ) + 1) ^ 2 * (‖to_int_finsupp (θ (Φ t) (deriv Φ t))‖ ^ 2 / r) ≤ 2 * R ^ 2 / (R ^ 2 - ‖t - t₀‖ ^ 2) ^ 2

end ideal_saturation_main_theorems.spectral_sl2_analytic
