module
public import Proofs.jacobian_hilbert_irreducibility

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial bounded_height_framework.V.algebraic_independence_bounding NumberField Height Module Fintype Matrix

def unit_in_subring_closure_admissible_structure_main_existence {ι K : Type} [Field K] (w : ι → K) (a : K) : Prop := a ≠ 0 ∧ a⁻¹ ∈ Subring.closure (Set.range w)

structure cone_lift_data {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) {r k : ℕ} (σ : Fin r ⊕ Fin k ≃ Fin g) {ι K : Type} [Field K]
    (w : ι → K) (τ : Type) [DecidableEq τ] where
  point : 𝒞.θ ⊕ 𝒞.η → ι
  free : τ → 𝒞.θ
  tangent : τ → 𝒞.θ ⊕ 𝒞.η → ι
  frame : Fin g → 𝓗.E
  ν : Fin r → Fin g → ι
  u : (Fin k → 𝓗.E) → ι
  target : (Fin g → 𝓗.E) × 𝒞.Φ → ι
  relations : ∀ G ∈ 𝒞.I, aeval (w ∘ point) G = 0
  units : ∃ α f, unit_in_subring_closure_admissible_structure_main_existence w (aeval (w ∘ point) (𝓗.U α * 𝒞.W f * 𝓗.D frame))
  isTangent : ∀ t, cone_polynomial_data.busemann_retraction_structure 𝒞 (w ∘ point) (w ∘ tangent t)
  simple : ∀ c, ∃ P : MvPolynomial (Option τ) ℤ, let z := fun o : Option τ => w (point (.inl (o.elim c free)))
    aeval z P = 0 ∧ unit_in_subring_closure_admissible_structure_main_existence w (aeval z (pderiv none P)) ∧
      ∀ t, aeval z (pderiv none P) * w (tangent t (.inl c)) + aeval z (pderiv (some t) P) = 0
  kernel : ∃ a, w (point (.inl a)) = 1 ∧
    ∀ i t e, ∑ j, w (ν i j) * 𝓗.swap_properties (w ∘ point) a (w ∘ tangent t) (frame j) e = 0
  split : ∀ i i', w (ν i (σ (.inl i'))) = if i = i' then 1 else 0
  u_eq : ∀ I, aeval (w ∘ point) (𝓗.D frame) ^ k * w (u I) = aeval (w ∘ point) (𝓗.D frame) * (Matrix.of fun i j =>
    Sum.elim (fun i => w ∘ ν i) (fun i => 𝓗.embed_option_sigma (w ∘ point) frame (I i)) i (σ j)).det
  target_eq : ∀ q, w (target q) = aeval (w ∘ point) (𝓗.D q.1 * 𝒞.W q.2 ^ r)

def tangent_approximation_valuation_bounds : Prop := ∀ (𝒞 : Cone) (g r k b s : ℕ) (𝓗 : cone_polynomial_data 𝒞 g) (σ : Fin r ⊕ Fin k ≃ Fin g) (ι K τ : Type)
  [Field K] [CharZero K] [Fintype τ] [DecidableEq τ] (w : ι → K) (Λ : cone_lift_data 𝓗 σ w τ), 𝓗.entropy_admissibility →
    𝓗.matrix_data_bundle b s → polynomial_approximation_property_admissible_structure_main_existence s (r * (𝒞.k₁ + 1)) (r * b) w (Λ.point ∘ .inl) Λ.u Λ.target

variable (G : ℕ → ℕ)

def bilinear_form_polynomial_bound : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [CharZero F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  maximal_nonvanishing_column N col → 0 < k ∧ ∃ Ψ : MvPolynomial (Fin (4 * g ^ 4) × Fin g) F, Ψ ≠ 0 ∧
    Ψ.IsHomogeneous ((2 * card τ - 2) * k) ∧ ∀ I I' m, ∃ Q : MvPolynomial (τ → E × E) ℤ, Q.IsHomogeneous k ∧
      main_estimates_and_descent (G s) Q ∧ submatrix_det N col I * submatrix_det N col I' * (aeval (fun q => ∑ e, C (H e q.2) * X (q.1, e)) Ψ :
        MvPolynomial (Fin (4 * g ^ 4) × E) F).coeff m = aeval (max_det_abs B H) Q

def number_field_height_inequality_admissible_structure_main_existence : Prop := ∀ (s g N k : ℕ) (𝒞 : Cone) (𝓗 : cone_polynomial_data 𝒞 g) (τ L L' : Type) [Fintype τ] [DecidableEq τ]
  [Nonempty τ] [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (y : 𝒞.θ → L)
  (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀ (T : τ → 𝒞.θ) (v : τ → 𝒞.θ ⊕ 𝒞.η → L') (col : Fin k → τ × 𝓗.E), 𝓗.conditions s → 𝓗.entropy_admissibility →
  𝓗.good_function_structure_probabilistic_independence_bounds N s y x a₀ E₀ → (∀ t, cone_polynomial_data.busemann_retraction_structure 𝒞 x (v t) ∧ v t (.inl a₀) = 0 ∧
    ∀ t', v t (.inl (T t')) = if t = t' then 1 else 0) →
  let A := fun e (q : τ × 𝓗.E) => 𝓗.swap_properties x a₀ (v q.1) e q.2
  maximal_nonvanishing_column A col → k ≤ g ∧ 2 * logHeight (submatrix_det A col) + (k * (card τ - 1) - 1 / (N + 1 : ℝ)) * logHeight (x ∘ .inl) ≤
    k * logHeight (gauss_norm (x ∘ .inl) fun t => v t ∘ .inl) + G s * finrank ℚ L'

def implies_cone_lift_height_bound : Prop := derivation_frobenius_formula → tangent_approximation_valuation_bounds
def determinant_span_membership : Prop := symmetric_matrix_nonsingular_combination → ∀ G G', Lift G G' → bilinear_form_polynomial_bound G'
def height_bound_nonvanishing_lemmas : Prop := ∀ G G', Lift G G' → bilinear_form_polynomial_bound G → height_bound_with_column_condition G'
def inner_product_norm : Prop := ∀ G G', Lift G G' → height_bound_with_bilinear_form G → height_bound_with_column_condition G → number_field_height_inequality_admissible_structure_main_existence G'
def valuation_subring_approximation_4 : Prop := tangent_approximation_valuation_bounds → ∀ G G', Lift G G' → combined_conclusion_height_bound_roth_theorem G → weighted_homogenization_evaluation G → cone_height_inequality G'
def main_log_height_bound : Prop := ∀ G G', Lift G G' → combined_conclusion_height_bound_roth_theorem G → number_field_height_inequality_admissible_structure_main_existence G → cone_height_inequality G → field_extension_height_bound_admissible_structure_main_existence G → algebraic_independence_or_height_bound G →
  matrix_reduction_relation G'

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
