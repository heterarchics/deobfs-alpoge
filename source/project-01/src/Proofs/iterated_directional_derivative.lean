import Proofs.transcendence_dual_derivations

noncomputable section

open MvPolynomial Topology derivation_frame_existence MeasureTheory Matrix
open Filter hiding map

namespace ideal_saturation_main_theorems

section Defs
variable {k A J' : Type} [Field k] [CommRing A] {σ : monomial_kind} {p : ℕ}

def rel_prod_x {ι : Type} [Fintype ι] [DecidableEq ι] (π : (ι → Fin p) → A) (v : ι → Fin p → A) : A :=
  ∑ I, π I * ∏ i, v i (I i)

variable [Algebra k ℂ] [Algebra k A]

def one_point_from_gamma {N : ℕ} (δ : Fin p → Derivation k A A) (G : J' → exponential_map_posdef N A) (φ : A →ₐ[k] ℂ) (v : Fin p → ℂ) : J' → hermitian_complex_structure N :=
  ∑ a, v a • span_2 (φ : A →+* ℂ) fun j => extend_derivation_to_poly (δ a) (G j)

def iterate_bounded_function_transfer (ϑ : multilinear_map_type σ J') (δ : Fin p → Derivation k A A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) (φ : A →ₐ[k] ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : lp_two_complex := ϑ (span_2 (φ : A →+* ℂ) G') (P.span_2 (φ : A →+* ℂ)) j fun i => one_point_from_gamma δ G' φ (v i)

variable {K L : Type} [Field K] [Field L]

def integral_condition_over_extension (k : Type) [Field k] [Algebra k L] [Algebra K L] (O : ValuationSubring L) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → L) : Prop := ∃ (q : ℕ) (z : Fin q → K) (c : Fin p → Fin q → L)
  (M M' : Matrix (Fin p) (Fin p) L), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧ (∀ b i, c b i ∈ O) ∧
  (∀ (D : Derivation k L L) (b : Fin p),
    ∑ a, M b a * D (algebraMap K L (τ a)) = ∑ i, c b i * (D (algebraMap K L (z i)) / algebraMap K L (z i))) ∧
  M' * Mᵀ = 1 ∧ ∀ i (I : Fin m → Fin p), algebraMap K L (one_2 τ i) * rel_prod_x π (fun t => M' (I t)) ∈ O

def integral_condition_over_base (k : Type) [Field k] [Algebra k K] (O : ValuationSubring K) (Z : Set K) (τ : Fin p → K) {m : ℕ}
    (π : (Fin m → Fin p) → K) : Prop := ∃ (q : ℕ) (z : Fin q → K) (t : Fin p → Fin q → K), (∀ i, z i ≠ 0 ∧ z i ∈ Z) ∧
  (∀ (D : Derivation k K K) (a : Fin p), D (τ a) = ∑ i, t a i * (D (z i) / z i)) ∧
    ∀ i (I : Fin m → Fin q), one_2 τ i * rel_prod_x π (fun s a => t a (I s)) ∈ O

end Defs

def universal_property_quantifier_ideal_saturation_main_theorems (Q : ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E)
    (_ : Fin p → A) (_ : Fin p → Derivation k E E) (_ : Fin p → Derivation k A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p m : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation k E E) (δ : Fin p → Derivation k A A) (y : Fin m → A), hasse_deriv_lift_condition (fun i => (τ i : E)) δ₀ →
    fraction_ring_subalgebra_with_derivations (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q k E p m A τ δ₀ δ y

def field_generation_and_discriminant_condition : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k _ _ _ _ _ _ _ A τ _ _ y => ∃ (B : ℝ) (c : ℕ), 1 ≤ B ∧ ∀ (φ : A →ₐ[k] ℂ) (R : ℝ),
  1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → ∃ Φ, valid_local_branch τ (Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹) Φ ∧
    Φ (fun i => φ (τ i)) = φ ∧ ∀ w ∈ Metric.ball (fun i => φ (τ i)) (B * R ^ c)⁻¹, ∀ i, ‖Φ w (y i) - φ (y i)‖ ≤ 1 / 2

def derivation_extension_property_ideal_saturation_main_theorems : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k E _ _ _ _ p _ A τ _ δ _ => ∀ (U : Set (Fin p → ℂ)) (Φ : _ → A →ₐ[k] ℂ),
  valid_local_branch τ U Φ → (∀ w ∈ U, ∀ x v, fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) ∧
    ∀ (Δ : MvPolynomial (Fin p) k) (A' : Subalgebra k E) (h : A ≤ A'), Δ ≠ 0 →
      A' = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A : Set E)) →
      (∀ φ φ' : A' →ₐ[k] ℂ, aeval (fun i => φ (Subalgebra.inclusion h (τ i))) Δ ≠ 0 ∧
        (φ.comp (Subalgebra.inclusion h) = φ'.comp (Subalgebra.inclusion h) → φ = φ')) ∧
      ∃ Φ' : _ → A' →ₐ[k] ℂ, valid_local_branch (fun i => Subalgebra.inclusion h (τ i)) {w ∈ U | aeval w Δ ≠ 0} Φ' ∧
        ∀ w ∈ U, aeval w Δ ≠ 0 → (Φ' w).comp (Subalgebra.inclusion h) = Φ w

def nonvanishing_density_property : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k _ _ _ _ _ _ _ A τ _ _ _ => ∀ g : A, g ≠ 0 → (∃ φ : A →ₐ[k] ℂ, φ g ≠ 0) ∧
  ∀ (U) (Φ : _ → A →ₐ[k] ℂ), valid_local_branch τ U Φ → ∀ w ∈ U, ∃ᶠ w' in 𝓝 w, Φ w' g ≠ 0

def triviality_implies_triviality : Prop := ∀ (p : ℕ) (k A J J' : Type) [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype J]
  [Fintype J'] (U : Set (Fin p → ℂ)) (Φ : (Fin p → ℂ) → A →ₐ[k] ℂ), IsOpen U →
  (∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) →
  (∀ (N n d a b : ℕ) (G : J → exponential_map_posdef N A), homogeneous_effective_property n d a b G → homogeneous_effective_property n d 0 0 G ∧
    good_family_structure n d a b U (fun w => span_2 (Φ w : A →+* ℂ) G) ∧ ∀ (q : ℕ) (δ : Fin q → Derivation k A A) (c : Fin q → ℂ) w v,
      (∀ x, fderiv ℂ (fun w' => Φ w' x) w v = ∑ i, c i * Φ w (δ i x)) →
        tuple_l_a_P_Q_R d (fun w => span_2 (Φ w : A →+* ℂ) G) w v = one_point_from_gamma δ G (Φ w) c) ∧
  ∀ (σ : monomial_kind) (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A), homogeneous_effective_property σ.n σ.d 0 0 G →
    homogeneous_effective_property (σ.r * σ.n) σ.d' 0 0 G' → patching_condition G G' P → covering_structure U (fun w => span_2 (Φ w : A →+* ℂ) G)
      (fun w => span_2 (Φ w : A →+* ℂ) G') fun w => P.span_2 (Φ w : A →+* ℂ)

structure iterative_bound_structure (k : Type) {A J J' : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] {σ : monomial_kind} (u u' : ℕ)
    (θ : V_sum σ.N' J') (ϑ : multilinear_map_type σ J') (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ) (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A)
    (P : algebraic_patch_data σ A) : Prop where
  iter : main_patching_theorem_hypotheses J u u' θ ϑ ν
  base : homogeneous_effective_property σ.n σ.d 0 0 G
  top : homogeneous_effective_property (σ.r * σ.n) σ.d' 0 0 G'
  patch : patching_condition G G' P
  ne : nonvanishing_at_complex_points k G' P

def inductive_norm_estimate : Prop := ∀ (s N n d u u' : ℕ) (e : NullstellensatzCertificate s N (N - (n + 1)) d), ∃ u₁ : ℕ,
  universal_property_quantifier_ideal_saturation_main_theorems fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (N' d' r q e' : ℕ) (l S) (J' : Type) [Fintype J'] θ ϑ ν (F : approximate_eigen_valuation s N A) G'
    (P : algebraic_patch_data ⟨N, n, d, N', d', r, q, e', l, S⟩ A) (g : GL (Fin N) A), iterative_bound_structure (J' := J') k u u' θ ϑ ν (logHeight_sum_bound d F) G' P →
    support_bounded_by_degree_ideal_saturation_main_theorems d F → homogeneous_effective_property n d 0 0 (logHeight_sum_bound d (matrix_substitution_polynomial g.val F)) → ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (t : Fin e.t) (j : ℕ)
      (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 < ρ → (∀ α, ‖φ ((matrix_substitution_polynomial g.val F).coeff α)‖ ≤ R ∧
        ∀ i, ‖∑ a, v i a * φ (δ a ((matrix_substitution_polynomial g.val F).coeff α))‖ ≤ ρ) →
      ‖iterate_bounded_function_transfer ϑ δ G' P φ v‖ * ‖φ (coefficient_extraction_ring_hom (matrix_substitution_polynomial g.val F) (e.φ t))‖ ^ (u' * j) ≤ (B * R ^ u₁ * ρ) ^ j * ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖

def finite_witness_bound : Prop := ∀ (N n d p : ℕ) (J : Type) [Fintype J] (c : ℝ) (θ : V_sum N J) (k E : Type) [Field k]
  [Algebra k ℂ] [Field E] [Algebra k E] (G₀ : J → exponential_map_posdef N E), admissible_form_structure n d 0 0 c θ → homogeneous_effective_property n d 0 0 G₀ →
  ∃ T : Set E, T.Finite ∧ ∀ (A' A : Subalgebra k E) (e : E) (D : Fin p → Derivation k E E)
    (δ : Fin p → Derivation k A A) (M : Matrix (Fin p) (Fin p) A) (G : J → exponential_map_posdef N A), good_subalgebra_with_derivations T A' e D → A' ≤ A →
    e⁻¹ ∈ A → span_2 (A.val : A →+* E) G = G₀ → (∀ b (x : A), D b x = ∑ a, (M b a : E) * δ a x) →
      ∃ (q : ℕ) (y : Fin q → A) (B : ℝ), (∀ i, (y i : E) ∈ A') ∧ ∀ (φ : A →ₐ[k] ℂ) b,
        ‖θ (span_2 (φ : A →+* ℂ) G) (one_point_from_gamma δ G φ fun a => φ (M b a))‖ ^ 2 ≤ B * ∑ i, ‖φ (y i)‖ ^ 2

def measure_comparison_inequality : Prop := ∀ p : ℕ, ∃ C : ℝ, ∀ (v : (Fin p → ℂ) → ℝ) (w₀ : Fin p → ℂ) (r K B : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  0 < r → K * r ^ 2 ≤ 1 → eval w₀ Δ ≠ 0 → (∀ w ∈ Metric.ball w₀ r, eval w Δ ≠ 0 → ContinuousAt v w ∧ 0 < v w ∧ v w ≤ B ∧
    ∀ z, local_lower_bound_via_analytic (fun t => v (w + t • z)) 0 (-(K * ‖z‖ ^ 2))) →
    ENNReal.ofReal (v w₀ * r ^ (2 * p)) ≤
      ENNReal.ofReal C * ∫⁻ w in {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}, ENNReal.ofReal (v w)

def preconnected_nonvanishing_set : Prop := ∀ (p : ℕ) (w₀ : Fin p → ℂ) (r : ℝ) (Δ : MvPolynomial (Fin p) ℂ),
  IsPreconnected {w ∈ Metric.ball w₀ r | eval w Δ ≠ 0}

def bounded_height_number_field_conditions : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k E _ _ _ _ p _ A₀ τ _ _ y => ∀ c : ℕ, ∃ κ : ℕ, ∀ (Δ : MvPolynomial (Fin p) k)
  (A : Subalgebra k E) (h : A₀ ≤ A) (δ : Fin p → Derivation k A A) (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J']
  u u' θ ϑ ν (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) (B₀ : ℝ), Δ ≠ 0 →
  A = Algebra.adjoin k (insert (aeval (fun i => (τ i : E)) Δ)⁻¹ (A₀ : Set E)) →
  (∀ (U) (Φ : _ → A →ₐ[k] ℂ), valid_local_branch (fun i => Subalgebra.inclusion h (τ i)) U Φ → ∀ w ∈ U, ∀ x v,
    fderiv ℂ (fun w' => Φ w' x) w v = ∑ a, v a * Φ w (δ a x)) → iterative_bound_structure k u u' θ ϑ ν G G' P →
  bounded_growth_of_ratios k (fun i => Subalgebra.inclusion h (y i)) G G' P →
  integral_bound_on_analytic_charts k κ (fun i => Subalgebra.inclusion h (τ i)) (fun i => Subalgebra.inclusion h (y i)) G' P →
  (∀ (φ : A →ₐ[k] ℂ) (R : ℝ) v, 1 ≤ R → (∀ i, ‖φ (Subalgebra.inclusion h (y i))‖ ≤ R) →
    ‖iterate_bounded_function_transfer ϑ δ G' P φ ![v]‖ ≤ B₀ * R ^ c * ‖v‖ * ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖) →
    ∃ B : ℝ, ∀ φ : A →ₐ[k] ℂ,
      ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (Subalgebra.inclusion h (τ i))‖ ^ 2) ≤ B

def reduction_scheme (Q : ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (_ : Fin p → A)
    (_ : Fin p → Derivation ℂ E E) (_ : Fin p → Derivation ℂ A A) (_ : Fin m → A), Prop) : Prop :=
  ∀ (E : Type) [Field E] [Algebra ℂ E] (p m : ℕ) (A : Subalgebra ℂ E) (τ : Fin p → A)
    (δ₀ : Fin p → Derivation ℂ E E) (δ : Fin p → Derivation ℂ A A) (y : Fin m → A), hasse_deriv_lift_condition (fun i => (τ i : E)) δ₀ →
    fraction_ring_subalgebra_with_derivations (fun i => (τ i : E)) δ₀ (fun i => (y i : E)) A → (∀ i (x : A), (δ i x : E) = δ₀ i x) → Q E p m A τ δ₀ δ y

def abstract_proliferation_with_weight : Prop := reduction_scheme fun E _ _ _ _ A τ _ _ y => ∀ (W : (A →ₐ[ℂ] ℂ) → ℝ) (π : (A →ₐ[ℂ] ℂ) → ℂ) (B : ℝ) (c : ℕ),
  (∃ φ, 0 < W φ) → (∀ φ R, 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) → 0 ≤ W φ ∧ (1 + ‖π φ‖ ^ 2) * W φ ≤ B * R ^ c) →
  (∀ U Φ, valid_local_branch τ U Φ → ∀ w ∈ U, ContinuousAt (fun w' => W (Φ w')) w ∧
    (W (Φ w) = 0 → ∃ C : ℝ, ∀ᶠ w' in 𝓝 w, W (Φ w') ≤ C * ‖w' - w‖) ∧ (0 < W (Φ w) →
      AnalyticAt ℂ (fun w' => π (Φ w')) w ∧ ∀ z, local_lower_bound_via_analytic (fun t => W (Φ (w + t • z))) 0 0)) →
    ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g

def abstract_proliferation_locally_constant : Prop := reduction_scheme fun _ _ _ _ _ A τ _ _ _ => ∀ ν : (A →ₐ[ℂ] ℂ) → ℝ,
  (∀ U Φ, valid_local_branch τ U Φ → ∀ w ∈ U, ∀ᶠ w' in 𝓝 w, ν (Φ w') = ν (Φ w)) → ∀ φ φ', ν φ = ν φ'

structure proliferation_data {A J' : Type} [CommRing A] [Algebra ℂ A] {σ : monomial_kind} {p j ρ : ℕ} (ϑ : multilinear_map_type σ J')
    (δ : Fin p → Derivation ℂ A A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) (W : (A →ₐ[ℂ] ℂ) → ℝ)
    (f : (Fin ρ × Fin j → Fin p) → A) (g : A) : Prop where
  pos : 0 < ρ ∧ g ≠ 0 ∧ ∃ I, f I = g
  last : ∀ φ (v : Fin (j + 1) → Fin p → ℂ), iterate_bounded_function_transfer ϑ δ G' P φ v = 0
  gram : ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ ∀ v : Fin ρ × Fin j → Fin p → ℂ,
    W φ * ‖rel_prod_x (fun I => φ (f I)) v‖ ^ 2 = gram_determinant_derivation_frame_existence fun a => iterate_bounded_function_transfer ϑ δ G' P φ fun i => v (a, i)

def main_theorems_and_valuation_conditions : Prop := reduction_scheme fun _ _ _ p _ A _ _ δ y => ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J'] u u' θ ϑ ν
  (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) (B : ℝ) (c : ℕ), iterative_bound_structure ℂ u u' θ ϑ ν G G' P →
  (∀ (φ : A →ₐ[ℂ] ℂ) (R : ℝ) (j : ℕ) (I : Fin j → Fin p), 1 ≤ R → (∀ i, ‖φ (y i)‖ ≤ R) →
    ‖iterate_bounded_function_transfer ϑ δ G' P φ fun i => Pi.single (I i) 1‖ ≤ (B * R ^ c) ^ (j + 1)) →
    ∃ (j ρ : ℕ) (W : _) (f : (Fin ρ × Fin j → Fin p) → A) (g : A), proliferation_data ϑ δ G' P W f g

def proliferation_implies_weight_bound : Prop := ∀ (A J J' : Type) [CommRing A] [Algebra ℂ A] [Fintype J] [Fintype J'] (σ : monomial_kind) (p j ρ : ℕ)
  u u' θ ϑ ν (τ : Fin p → A) (δ : Fin p → Derivation ℂ A A) (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) W
  (f : (Fin ρ × Fin j → Fin p) → A) (g : A), iterative_bound_structure ℂ u u' θ ϑ ν G G' P → proliferation_data ϑ δ G' P W f g → IsUnit g →
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → analytic_weight_continuity δ fun φ => W φ * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ^ ρ

def matrix_norm_bound_ideal_saturation_main_theorems {k A J' κ : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] [Fintype κ] {σ : monomial_kind} {p : ℕ}
    (ϑ : multilinear_map_type σ J') (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ) (δ : Fin p → Derivation k A A) (G' : J' → exponential_map_posdef σ.N' A)
    (P : algebraic_patch_data σ A) (M : Matrix (Fin p) (Fin p) A) (a : κ → A) (b : A) : Prop := ∃ B : ℝ, ∀ (φ : A →ₐ[k] ℂ) (j : ℕ)
  (I : Fin j → Fin p), ‖iterate_bounded_function_transfer ϑ δ G' P φ fun i c => φ (M (I i) c)‖ ^ 2 * ‖φ b‖ ^ (2 * j) ≤
    (B * (1 + ν (span_2 (φ : A →+* ℂ) G') (P.span_2 (φ : A →+* ℂ)) ^ 2) * ∑ β, ‖φ (a β)‖ ^ 2) ^ j * ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖ ^ 2

def matrix_bound_from_derivative_estimate : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (σ : monomial_kind) (J J' κ : Type) [Fintype J] [Fintype J']
  [Fintype κ] u u' θ ϑ ν (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) (M : Matrix (Fin p) (Fin p) A)
  (a : κ → A) (B : ℝ), iterative_bound_structure k u u' θ ϑ ν G G' P → (∀ (φ : A →ₐ[k] ℂ) b,
    ‖θ (span_2 (φ : A →+* ℂ) G') (one_point_from_gamma δ G' φ fun c => φ (M b c))‖ ^ 2 ≤ B * ∑ i, ‖φ (a i)‖ ^ 2) → matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ G' P M a 1

def proliferation_from_polynomial_system : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k _ _ _ _ _ p _ A _ _ δ _ => ∀ (s N n d N' d' r q e' : ℕ) (l S) (J' : Type)
  [Fintype J'] u u' θ ϑ ν (e : NullstellensatzCertificate s N (N - (n + 1)) d) (F : approximate_eigen_valuation s N A) G' (P : algebraic_patch_data ⟨N, n, d, N', d', r, q, e', l, S⟩ A)
  (g : GL (Fin N) A) (t : Fin e.t) (M : Matrix (Fin p) (Fin p) A), iterative_bound_structure (J' := J') k u u' θ ϑ ν (logHeight_sum_bound d F) G' P →
  support_bounded_by_degree_ideal_saturation_main_theorems d F → homogeneous_effective_property n d 0 0 (logHeight_sum_bound d (matrix_substitution_polynomial g.val F)) → ∃ (m : ℕ) (a : Fin m → A),
    (∀ C : Subring A, (∀ α, (matrix_substitution_polynomial g.val F).coeff α ∈ C ∧ ∀ i, ∑ c, M i c * δ c ((matrix_substitution_polynomial g.val F).coeff α) ∈ C) →
      ∀ β, a β ∈ C) ∧ matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ G' P M a (coefficient_extraction_ring_hom (matrix_substitution_polynomial g.val F) (e.φ t) ^ u')

def proliferation_functoriality : Prop := ∀ (k k' A A' J J' : Type) [Field k] [Field k'] [Algebra k ℂ] [Algebra k' ℂ] [CommRing A]
  [CommRing A'] [Algebra k A] [Algebra k' A'] [Fintype J] [Fintype J'] (σ : monomial_kind) (p : ℕ) u u' θ ϑ ν (j : A →+* A')
  (δ : Fin p → Derivation k A A) (δ' : Fin p → Derivation k' A' A') (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A)
  (P : algebraic_patch_data σ A) (res : (A' →ₐ[k'] ℂ) → A →ₐ[k] ℂ), (∀ φ x, res φ x = φ (j x)) → (∀ a x, δ' a (j x) = j (δ a x)) →
  iterative_bound_structure k u u' θ ϑ ν G G' P → iterative_bound_structure k' u u' θ ϑ ν (span_2 j G) (span_2 j G') (P.span_2 j) ∧
    (∀ φ (i : ℕ) (v : Fin i → Fin p → ℂ), iterate_bounded_function_transfer ϑ δ' (span_2 j G') (P.span_2 j) φ v = iterate_bounded_function_transfer ϑ δ G' P (res φ) v) ∧
    ∀ (κ : Type) [Fintype κ] (M : Matrix (Fin p) (Fin p) A) (a : κ → A) b, matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ G' P M a b →
      matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ' (span_2 j G') (P.span_2 j) (M.map j) (j ∘ a) (j b)

def finite_subalgebra_reduction : Prop := main_implication_hypothesis_ideal_saturation_main_theorems fun s N n d _ _ p E _ _ τ δ F => ∀ [Algebra algebraic_closure_Q_galois_stabilizer_arithmetic ℂ], ∃ (N' d' r q e q' u u' : ℕ)
  (l : _) (S : _) (c : ℝ) (θ : V_sum N' (Fin q')) (ϑ : _) (ν : _) (G' : Fin q' → exponential_map_posdef N' E),
  admissible_form_structure (r * n) d' 0 0 c θ ∧ homogeneous_effective_property (r * n) d' 0 0 G' ∧ ∀ T : Set E, T.Finite → ∃ (m : ℕ) (A : Subalgebra algebraic_closure_Q_galois_stabilizer_arithmetic E)
    (τ₁ : Fin p → A) (y : Fin m → A) (δ₁ : Fin p → Derivation algebraic_closure_Q_galois_stabilizer_arithmetic A A) (F₁ : approximate_eigen_valuation s N A) (G₁ : Fin q' → exponential_map_posdef N' A)
    (P : algebraic_patch_data ⟨N, n, d, N', d', r, q, e, l, S⟩ A) (B : ℝ), (fun i => (τ₁ i : E)) = τ ∧
    fraction_ring_subalgebra_with_derivations τ δ (fun i => (y i : E)) A ∧ T ⊆ A ∧ (∀ i (x : A), (δ₁ i x : E) = δ i x) ∧ map (A.val : A →+* E) F₁ = F ∧
    span_2 (A.val : A →+* E) G₁ = G' ∧ iterative_bound_structure algebraic_closure_Q_galois_stabilizer_arithmetic u u' θ ϑ ν (logHeight_sum_bound d F₁) G₁ P ∧
      ∀ φ : A →ₐ[algebraic_closure_Q_galois_stabilizer_arithmetic] ℂ, ‖iterate_bounded_function_transfer ϑ δ₁ G₁ P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ₁ i)‖ ^ 2) ≤ B

def valuation_ring_membership_ideal_saturation_main_theorems (k E : Type) [Field k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ) (A : Subalgebra k E) (τ : Fin p → A)
    (δ : Fin p → Derivation k A A) : Prop := ∀ (σ : monomial_kind) (J J' H : Type) [Fintype J] [Fintype J'] [Fintype H]
  (κ : H → Type) [∀ h, Fintype (κ h)] u u' θ ϑ ν (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A)
  (M : H → Matrix (Fin p) (Fin p) A) (a : ∀ h, κ h → A) (b : H → A) (B : ℝ), 0 < p → iterative_bound_structure k u u' θ ϑ ν G G' P →
  (∀ φ : A →ₐ[k] ℂ, ‖iterate_bounded_function_transfer ϑ δ G' P φ ![]‖ ^ 2 * (1 + ∑ i, ‖φ (τ i)‖ ^ 2) ≤ B) →
  (∀ h, matrix_norm_bound_ideal_saturation_main_theorems ϑ ν δ G' P (M h) (a h) (b h)) → (∃ h, M h = 1 ∧ IsUnit (b h)) →
    ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over k O → ∀ h, (∀ β, (a h β : E) ∈ O) →
      O.valuation (b h : E) = 1 → ∀ i (I : Fin m → Fin p), (one_2 τ i : A) * rel_prod_x π (fun t c => (M h (I t) c : E)) ∈ O

def valuation_membership_over_complex : Prop := reduction_scheme fun E _ _ p _ A τ _ δ _ => valuation_ring_membership_ideal_saturation_main_theorems ℂ E p A τ δ

def extension_to_algebraically_closed : Prop := ∀ (k E : Type) [Field k] [IsAlgClosed k] [Algebra k ℂ] [Field E] [Algebra k E] (p : ℕ)
  (τ : Fin p → E) (δ : Fin p → Derivation k E E), hasse_deriv_lift_condition τ δ → ∃ (E' : Type) (_ : Field E') (_ : Algebra ℂ E')
    (j : E →+* E') (δ' : Fin p → Derivation ℂ E' E'), hasse_deriv_lift_condition (j ∘ τ) δ' ∧
    (∀ c, j (algebraMap k E c) = algebraMap ℂ E' (algebraMap k ℂ c)) ∧ (∀ a x, δ' a (j x) = j (δ a x)) ∧
    IntermediateField.adjoin ℂ (Set.range j) = ⊤ ∧
    (∀ x : E', (∀ O : ValuationSubring E', Over ℂ O → Set.range j ⊆ O → x ∈ O) → x ∈ Submodule.span ℂ (Set.range j)) ∧
    ∀ O : ValuationSubring E, Over k O → ∃ O' : ValuationSubring E', Over ℂ O' ∧ O'.comap j = O ∧
      ∀ (q : ℕ) (c : Fin q → ℂ) (x : Fin q → E), LinearIndependent k c → ∑ i, c i • j (x i) ∈ O' → ∀ i, x i ∈ O

def valuation_membership_alg_closed : Prop := universal_property_quantifier_ideal_saturation_main_theorems fun k E _ _ _ _ p _ A τ _ δ _ => IsAlgClosed k → valuation_ring_membership_ideal_saturation_main_theorems k E p A τ δ

def derivation_valuation_main : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (p : ℕ) (τ : Fin p → E) (T : Set E),
  (⊤ : IntermediateField k E).FG → IsTranscendenceBasis k τ → T.Finite →
    ∃ (q : ℕ) (A : Fin q → Subalgebra k E) (e : Fin q → E) (D : Fin q → Fin p → Derivation k E E) (z : Fin q → Fin p → E),
      (∀ ν, good_subalgebra_with_derivations T (A ν) (e ν) (D ν)) ∧ ∀ O : ValuationSubring E, Over k O → ∃ ν, (∀ a ∈ A ν, a ∈ O) ∧
        (∀ b i, D ν b (z ν i) / z ν i ∈ O) ∧ O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1

def prop_abstract_diophantine_condition : Prop := main_implication_hypothesis_ideal_saturation_main_theorems fun s N n d _ _ p E _ _ τ δ F => ∀ (J : Type) [Finite J] (h : J → GL (Fin N) E), 0 < p →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → E), π ≠ 0 ∧ ∀ O : ValuationSubring E, Over algebraic_closure_Q_galois_stabilizer_arithmetic O →
    (∃ (z : Fin p → E) (M' : Matrix (Fin p) (Fin p) E), M' * (Matrix.of fun a b => δ a (z b) / z b) = 1 ∧
      ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, ramification_condition_ramification_uniformization (N - (n + 1)) d O (matrix_substitution_polynomial (h j).val F) → ∃ (α : Fin p → tree_node_tree_pullback_submodule s N →₀ ℕ) (M' : Matrix (Fin p) (Fin p) E),
      M' * (Matrix.of fun a b => δ a ((matrix_substitution_polynomial (h j).val F).coeff (α b))) = 1 ∧
        ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O

def prop_algebraically_independent_condition : Prop := ∀ (s N n d a b p : ℕ) (L J : Type) [Field L] [CharZero L] [IsAlgClosed L] [Finite J]
  (τ : Fin p → L) (F : approximate_eigen_valuation s N L) (h : J → GL (Fin N) L), 0 < a → 0 < b → 0 < p → AlgebraicIndependent ℚ τ →
  good_polynomial_structure_ideal_saturation_main_theorems n d a b F → (∀ (D : Derivation ℚ L L) Y, derivation_coefficient_map_ideal_saturation_main_theorems D F = matrix_differential_operator_ideal_saturation_main_theorems Y F → ∀ a, D (τ a) = 0) →
  (∀ D : Derivation ℚ L L, (∀ a, D (τ a) = 0) → derivation_coefficient_map_ideal_saturation_main_theorems D F = 0 ∧ ∀ j i i', D ((h j).val i i') = 0) →
  ∃ (m : ℕ) (π : (Fin m → Fin p) → L), π ≠ 0 ∧ ∀ O : ValuationSubring L, Over ℚ O →
    (∃ (z : Fin p → L) (M M' : Matrix (Fin p) (Fin p) L), M' * Mᵀ = 1 ∧
      (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D (z b) / z b) ∧
        ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O) ∧
    ∀ j, ramification_condition_ramification_uniformization (N - (n + 1)) d O (matrix_substitution_polynomial (h j).val F) → ∃ (α : Fin p → tree_node_tree_pullback_submodule s N →₀ ℕ) (M M' : Matrix (Fin p) (Fin p) L),
      M' * Mᵀ = 1 ∧ (∀ (D : Derivation ℚ L L) b, ∑ a, M b a * D (τ a) = D ((matrix_substitution_polynomial (h j).val F).coeff (α b))) ∧
        ∀ i (I : Fin m → Fin p), one_2 τ i * rel_prod_x π (fun t => M' (I t)) ∈ O

def prop_descent_to_base_field : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → AlgebraicClosure K), π ≠ 0 → ∃ (m' : ℕ) (π' : (Fin m' → Fin p) → K), π' ≠ 0 ∧
    ∀ (O : ValuationSubring K) (Z : Set K), (∀ O' : ValuationSubring (AlgebraicClosure K),
      O'.comap (algebraMap K _) = O → integral_condition_over_extension k O' Z τ π) → integral_condition_over_base k O Z τ π'

def prop_valuation_transfer_condition : Prop := ∀ (s N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (F : approximate_eigen_valuation s N K) (𝒯 : Set (Set K)), 0 < a →
  0 < b → good_polynomial_structure_ideal_saturation_main_theorems n d a b F → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → generic_integral_reduction (N - (n + 1)) d O F) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (g : GL (Fin N) (AlgebraicClosure K)),
      AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ α, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a)))
        ((matrix_substitution_polynomial g.val (map (algebraMap K (AlgebraicClosure K)) F)).coeff α)) ∧
      ∀ O : ValuationSubring K, Over ℚ O → integral_condition_over_base ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

def prop_ideal_valuation_transfer_condition : Prop := ∀ (N n d a b : ℕ) (K : Type) [Field K] [CharZero K] (I : Ideal (MvPolynomial (Fin N) K))
  (𝒯 : Set (Set K)), 0 < a → 0 < b → entropy_axioms_full n d a b I → linear_generation_condition I → 𝒯.Finite →
  (∀ T ∈ 𝒯, ∀ O : ValuationSubring K, Over ℚ O → T ⊆ O → well_behaved_after_move n d a b O I) →
    ∃ (p m : ℕ) (τ : Fin p → K) (π : (Fin m → Fin p) → K) (h : GL (Fin N) (AlgebraicClosure K))
      (G : Set (MvPolynomial (Fin N) (AlgebraicClosure K))), AlgebraicIndependent ℚ τ ∧ π ≠ 0 ∧
      (∀ f ∈ G, ∀ α, IsAlgebraic
        (IntermediateField.adjoin ℚ (Set.range fun a => algebraMap K (AlgebraicClosure K) (τ a))) (f.coeff α)) ∧
      (∀ f, f ∈ move h (I.map (map (algebraMap K (AlgebraicClosure K)))) ↔ truncation_cone_approximation (Ideal.span G) f) ∧
      ∀ O : ValuationSubring K, Over ℚ O → integral_condition_over_base ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π

end ideal_saturation_main_theorems
