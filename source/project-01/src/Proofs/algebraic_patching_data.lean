import Proofs.ideal_saturation_main_2

noncomputable section

open MvPolynomial Topology derivation_frame_existence MeasureTheory
open Filter hiding map
open scoped InnerProductSpace

namespace ideal_saturation_main_theorems

structure monomial_kind where
  (N n d N' d' r q e : ℕ)
  l : Fin q → Fin r → Fin N
  S : Fin q → Fin r → Fin n → Fin N

structure algebraic_patch_data (σ : monomial_kind) (A : Type) [CommRing A] where
  h : Fin σ.q → exponential_map_posdef σ.N' A
  u : Fin σ.q → exponential_map_posdef σ.N' A
  ψ : Fin σ.q → Fin σ.r → Fin σ.N → exponential_map_posdef σ.N' A

variable {σ : monomial_kind} {A J J' : Type} [CommRing A] {p : ℕ}

def algebraic_patch_data.span_2 {B : Type} [CommRing B] (φ : A →+* B) (P : algebraic_patch_data σ A) : algebraic_patch_data σ B :=
  ⟨fun β => map φ (P.h β), fun β => map φ (P.u β), fun β i j => map φ (P.ψ β i j)⟩

def algebraic_patch_data.scaled_y0 (P : algebraic_patch_data σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k) (i : Fin σ.r) :
    Fin σ.N → k := fun j => eval₂ φ x (P.ψ β i j) / eval₂ φ x (P.h β)

def algebraic_patch_data.eval_2 (P : algebraic_patch_data σ A) {k : Type} [Field k] (φ : A →+* k) (β : Fin σ.q) (x : Fin σ.N' → k)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → k) : k := eval₂ φ x (P.u β) / eval₂ φ x (P.h β) *
  (Matrix.of fun a b : Fin σ.r × Fin σ.n => ∑ m, eval₂ φ x (P.h β * pderiv m (P.ψ β b.1 (σ.S β b.1 b.2)) -
    P.ψ β b.1 (σ.S β b.1 b.2) * pderiv m (P.h β)) / eval₂ φ x (P.h β) ^ 2 * w a m).det

structure patching_condition (G : J → exponential_map_posdef σ.N A) (G' : J' → exponential_map_posdef σ.N' A) (P : algebraic_patch_data σ A) : Prop where
  hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧
    ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e
  matrix_factorization_consequence : ∀ (k : Type) [Field k] (φ : A →+* k) x, is_pull_family (gen G') φ x → (∃ β, eval₂ φ x (P.h β) ≠ 0) ∧
    ∀ β, eval₂ φ x (P.h β) ≠ 0 → (∀ i, is_pull_family (gen G) φ (P.scaled_y0 φ β x i)) ∧ ∀ β', eval₂ φ x (P.h β') ≠ 0 →
      (∀ i, ∃ t : k, P.scaled_y0 φ β' x i = t • P.scaled_y0 φ β x i) ∧
        ∀ w, (∀ a, w a ∈ base_to_add_hom (gen G') φ x) → P.eval_2 φ β' x w = P.eval_2 φ β x w

structure covering_structure (U : Set (Fin p → ℂ)) (G : (Fin p → ℂ) → J → hermitian_complex_structure σ.N) (G' : (Fin p → ℂ) → J' → hermitian_complex_structure σ.N')
    (P : (Fin p → ℂ) → algebraic_patch_data σ ℂ) : Prop where
  base : good_family_structure σ.n σ.d 0 0 U G
  top : good_family_structure (σ.r * σ.n) σ.d' 0 0 U G'
  holo : ∀ β, coefficients_analytic_on U (fun y => (P y).h β) ∧ coefficients_analytic_on U (fun y => (P y).u β) ∧ ∀ i j, coefficients_analytic_on U fun y => (P y).ψ β i j
  patch : ∀ y ∈ U, patching_condition (G y) (G' y) (P y)

abbrev multilinear_map_type (σ : monomial_kind) (J' : Type) : Type :=
  (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ∀ j : ℕ, MultilinearMap ℂ (fun _ : Fin j => J' → hermitian_complex_structure σ.N') lp_two_complex

def iterate_system (ϑ : multilinear_map_type σ J') (G' : (Fin p → ℂ) → J' → hermitian_complex_structure σ.N') (P : (Fin p → ℂ) → algebraic_patch_data σ ℂ) (y : Fin p → ℂ) {j : ℕ}
    (v : Fin j → Fin p → ℂ) : lp_two_complex := ϑ (G' y) (P y) j fun i => tuple_l_a_P_Q_R σ.d' G' y (v i)

def universal_patching_property (J J' : Type) (Q : ∀ (p : ℕ) (_ : Set (Fin p → ℂ)) (_ : (Fin p → ℂ) → J → hermitian_complex_structure σ.N)
    (_ : (Fin p → ℂ) → J' → hermitian_complex_structure σ.N') (_ : (Fin p → ℂ) → algebraic_patch_data σ ℂ), Prop) : Prop :=
  ∀ (p : ℕ) (U : Set (Fin p → ℂ)) G G' P, covering_structure U G G' P → Q p U G G' P

structure main_patching_theorem_hypotheses (J : Type) (u u' : ℕ) (θ : V_sum σ.N' J') (ϑ : multilinear_map_type σ J') (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ) : Prop where
  nil : universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, iterate_system ϑ G' P y v = 0
  const : universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
  step : universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖iterate_system ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖coefficient_true_branch σ.d' θ G' y v₀‖ * ‖iterate_system ϑ G' P y v‖
  c_prime_is_valid : universal_patching_property J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] lp_two_complex),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, iterate_system ϑ G' P y' v = T y' (η y')
  last : universal_patching_property J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, iterate_system ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < gram_determinant_derivation_frame_existence (fun a => iterate_system ϑ G' P y (v a)) → ∀ w,
      local_lower_bound_via_analytic (fun t => gram_determinant_derivation_frame_existence fun a => iterate_system ϑ G' P (y + t • w) (v a)) 0 0
  first : universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, iterate_system ϑ G' P y ![] ≠ 0 → ∀ w,
    local_lower_bound_via_analytic (fun t => ‖iterate_system ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖iterate_system ϑ G' P y ![w]‖ ^ 2 / ‖iterate_system ϑ G' P y ![]‖ ^ 2))
  ne : universal_patching_property J J' fun _ U _ G' P => ∀ y ∈ U, iterate_system ϑ G' P y ![] = 0 → ∀ x ∈ span_set (G' y), ∀ β w,
    (∀ a, w a ∈ base_to_add_hom (gen (G' y)) (RingHom.id ℂ) x) → (P y).eval_2 (RingHom.id ℂ) β x w = 0
  link : ∃ B : ℝ, universal_patching_property J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → hermitian_complex_structure σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), good_family_structure σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ span_set (G₁ y) ↔ (g y).mulVec x ∈ span_set (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(tuple_l_a_P_Q_R σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ span_set (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (det_update_col_def (G₁ y) ι κ)‖) →
      ‖iterate_system ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖iterate_system ϑ G' P y ![]‖
  sup : universal_patching_property J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ span_set (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ base_to_add_hom (gen (G y)) (RingHom.id ℂ) ((P y).scaled_y0 (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).scaled_y0 (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖iterate_system ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
  mass : universal_patching_property J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ span_set (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖iterate_system ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).eval_2 (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

def transcendence_prop_statement : Prop := ∀ N n d : ℕ, ∃ u u' : ℕ, ∀ (σ : monomial_kind) (J J' : Type) [Fintype J] [Fintype J'], σ.N = N → σ.n = n →
  σ.d = d → ∃ (c : ℝ) (θ : V_sum σ.N' J') (ϑ : multilinear_map_type σ J') (ν : (J' → hermitian_complex_structure σ.N') → algebraic_patch_data σ ℂ → ℝ),
    admissible_form_structure (σ.r * σ.n) σ.d' 0 0 c θ ∧ main_patching_theorem_hypotheses J u u' θ ϑ ν

end ideal_saturation_main_theorems
