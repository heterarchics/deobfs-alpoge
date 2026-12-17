module
public import Proofs.cone_height_tangent
public import Proofs.graded_reduction_smoothness
public import Proofs.cone_frobenius_lifting

@[expose] public section

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
open MvPolynomial descent_data_frobenius_lifting Matrix bounded_height_framework.graded_localization_algebra

structure lambda_data (B E Θ : Type) (g : ℕ) where
  t : Θ → B
  D : (Fin g → E) → B
  R : Θ → E → E → Θ → B

variable {k E Θ : Type} [Field k] [Fintype E] [DecidableEq E] [Fintype Θ] {𝒮 : graded_ring_data k}

structure lifted_frame_data {T : Type} [CommRing T] [Algebra k T] (M : auxiliary_polynomial_system_height_bound_transcendence 𝒮 T) (Λ : lambda_data 𝒮.Base E Θ 𝒮.dim) where
  η : E → Fin 𝒮.dim → M.poly_system_type
  det_eq : ∀ I, (Matrix.of fun i => η (I i)).det = algebraMap _ _ (Λ.D I)
  ℓ : Fin 𝒮.dim → 𝒮.reduction_problem_data → M.Lift
  sub_mem : ∀ b c c', M.polynomial_dual_number_geometry.red (ℓ b c) - M.polynomial_dual_number_geometry.red (ℓ b c') ∈ M.polynomial_dual_number_geometry.overlap c c'
  frame_derivation_id : ∀ f i, ∃ (v : Matrix (Fin 𝒮.dim) (Fin 𝒮.dim) M.poly_system_type) (d : 𝒮.reduction_problem_data → Derivation ℤ M.Lift M.Lift),
    (∀ c b, d c (algebraMap _ _ b) = algebraMap _ _ ((M.comm_ring_polynomial_derivative_structure f).part i b)) ∧
    (∀ c, ∀ z ∈ M.polynomial_dual_number_geometry.jacobian_alg_hom c, d c z ∈ M.polynomial_dual_number_geometry.jacobian_alg_hom c) ∧
    (∀ c z, d c z = d M.polynomial_dual_number_geometry.origin z - ∑ a, ∑ b, v a b • (ℓ b c * M.polynomial_dual_number_geometry.derivation_family a z)) ∧
    ∀ a e e', 2 ^ 𝒮.dim * algebraMap _ _ (Λ.t a) ^ 2 * (η e ⬝ᵥ v *ᵥ η e') =
      ∑ c, algebraMap _ _ (Λ.R a e e' c) * (M.comm_ring_polynomial_derivative_structure f).part i (algebraMap _ _ (Λ.t c))

structure admissible_structure_admissible_structure_main_existence (𝒜 : extended_polynomial_valuation_conditions 𝒮) (Λ : lambda_data 𝒮.Base E Θ 𝒮.dim) where
  gen : lifted_frame_data 𝒜.gen Λ
  loc : ∀ a, lifted_frame_data (𝒜.loc a) Λ
  res : ∀ a e, (𝒜.res a).matrix *ᵥ (fun i => (𝒜.res a).map_coeff_addHom ((𝒜.loc a).polynomial_dual_number_geometry.base ((loc a).η e i))) =
    fun i => 𝒜.gen.polynomial_dual_number_geometry.base (gen.η e i)
  graded_unit_scaling_alg_hom : ∀ t e, (𝒜.graded_unit_scaling_alg_hom t).matrix *ᵥ (fun i => (𝒜.graded_unit_scaling_alg_hom t).map_coeff_addHom (𝒜.gen.polynomial_dual_number_geometry.base (gen.η e i))) =
    fun i => (t : k) • 𝒜.gen.polynomial_dual_number_geometry.base (gen.η e i)

section Laws
variable (𝒜 : extended_polynomial_valuation_conditions 𝒮) (Λ : lambda_data 𝒮.Base E Θ 𝒮.dim) (p b : ℕ) {ℒ : Type} (P₀ : ℒ → 𝒮.Frame → E → 𝒮.Red)
  (P : ℒ → 𝒮.Frame → E → 𝒮.Coord → 𝒮.Red)

def valuation_division : Prop := ∀ l f e, P₀ l f e ∈ 𝒮.grade (p * (𝒮.dim_nat + 1) + b) ∧
  (∀ i, P l f e i ∈ 𝒮.grade (p * 𝒮.dim_nat + b)) ∧ ∑ i, P l f e i * 𝒮.red (𝒮.frame f i) ^ p = 0

def determinant_expansion_condition : Prop := ∀ l f e I,
  𝒮.red (Λ.D I) ^ p * P₀ l f e = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P₀ l f (I j) ∧
    ∀ i, 𝒮.red (Λ.D I) ^ p * P l f e i = ∑ j, 𝒮.red (Λ.D (Function.update I j e)) ^ p * P l f (I j) i

def jacobian_compatibility_condition : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (δ : 𝒮.Base → A), 𝒜.locally_factorable x →
  p_derivative_structure p (x.comp 𝒮.red) 1 δ → ∀ l f f' e,
    x (𝒮.red (𝒮.jacobian f')) ^ p * (x (P₀ l f e) + ∑ i, x (P l f e i) * δ (𝒮.frame f i)) =
      x (𝒮.red (𝒮.jacobian f)) ^ p * (x (P₀ l f' e) + ∑ i, x (P l f' e i) * δ (𝒮.frame f' i))

def derivation_vanishing_condition_admissible_structure_main_existence : Prop := ∀ (A : Type) [CommRing A] (x : 𝒮.Red →+* A) (v : 𝒮.Base →+ A), 𝒜.locally_factorable x →
  (∀ a b, v (a * b) = x (𝒮.red a) * v b + x (𝒮.red b) * v a) → ∀ a f I,
  IsUnit (x (𝒮.red (Λ.t a * 𝒮.jacobian f * Λ.D I))) → ∀ z : E → A,
  (∀ e', ∑ e, z e * ∑ c, x (𝒮.red (Λ.R a e e' c)) * v (Λ.t c) = 0) →
    ∀ l, ∑ e, ∑ i, z e ^ p * x (P l f e i) * v (𝒮.frame f i) ^ p = 0

def linear_independence_condition_admissible_structure_main_existence : Prop := ∀ (A : Type) [Field A] (x : 𝒮.Red →+* A) f I (ξ : 𝒮.Coord → A), 𝒜.place_good_condition x →
  x (𝒮.red (𝒮.jacobian f * Λ.D I)) ≠ 0 →
    LinearIndependent A fun j l => x (P₀ l f (I j)) + ∑ i, x (P l f (I j) i) * ξ i

def all_conditions_conjunction_admissible_structure_main_existence : Prop := valuation_division p b P₀ P ∧ determinant_expansion_condition Λ p P₀ P ∧ jacobian_compatibility_condition 𝒜 p P₀ P ∧ derivation_vanishing_condition_admissible_structure_main_existence 𝒜 Λ p P ∧ linear_independence_condition_admissible_structure_main_existence 𝒜 Λ P₀ P
end Laws

def main_existence_statement_admissible_structure_main_existence : Prop := ∀ (p : ℕ) [Fact p.Prime] (k E Θ : Type) [Field k] [CharP k p] [Infinite k] [Fintype E]
  [DecidableEq E] [Fintype Θ] (𝒮 : graded_ring_data k) (𝒜 : extended_polynomial_valuation_conditions 𝒮) (Λ : lambda_data 𝒮.Base E Θ 𝒮.dim) (b : ℕ), p ≠ 2 →
  admissible_structure_admissible_structure_main_existence 𝒜 Λ → 𝒮.rank * 𝒮.graded_degree + (𝒮.rank + 1) * 𝒮.helper_composition_qt = b →
    ∃ (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _), all_conditions_conjunction_admissible_structure_main_existence 𝒜 Λ p b P₀ P

def char_zero_lambda_condition {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} (F : geometric_data_bundle R K g) (ι : E → F.base_type_2)
    (Λ : lambda_data R E Θ g) : Prop := F.natural_number_field = 1 ∧ (∀ I, Λ.D I = F.minor (ι ∘ I)) ∧
  ∀ f i, ∃ (v : Matrix (Fin g) (Fin g) K) (d : F.base_type → Derivation ℤ K K),
    (∀ c j, d c (algebraMap R K (F.frame f j)) = if i = j then algebraMap R K (F.jacobian f) else 0) ∧
    (∀ o c a, d c (F.coord a / F.coord c) ∈ adjoin_subalgebra (adjoin_inverse_eval K (F.den o)) F.coord c) ∧
    (∀ c z, d c z = d F.origin z - ∑ j, ∑ l, v j l *
      (F.deriv l (F.coord c / F.coord F.origin) / (F.coord c / F.coord F.origin) * F.deriv j z)) ∧
    (∀ o e e', F.grading_map e ⬝ᵥ v *ᵥ F.grading_map e' ∈ adjoin_inverse_eval K (F.den o)) ∧
    ∀ a e e', 2 ^ g * algebraMap R K (Λ.t a) ^ 2 * (F.grading_map (ι e) ⬝ᵥ v *ᵥ F.grading_map (ι e')) =
      ∑ c, algebraMap R K (Λ.R a e e' c) * d F.origin (algebraMap R K (Λ.t c))

def char_zero_construction : Prop := ∀ (R K E Θ : Type) [CommRing R] [IsNoetherianRing R] [Field K] [CharZero K]
  [Algebra R K] [Fintype Θ] (g : ℕ), 0 < g → ∀ (F : geometric_data_bundle R K g) (ι : E → F.base_type_2) (Λ : lambda_data R E Θ g)
  (k : Type) [Field k] (ρ : F.extension_data_valuation_ring_integral_closure k), Nonempty F.Open → char_zero_lambda_condition F ι Λ → ∃ 𝒜 : extended_polynomial_valuation_conditions (F.trivial_polynomial_frame ρ),
    Nonempty (admissible_structure_admissible_structure_main_existence 𝒜 Λ) ∧ (∀ (A : Type) [CommRing A] (x : ρ.Red →+* A) i I,
      IsUnit (x (ρ.red (F.den i * F.minor I))) → ρ.red (F.minor I) ≠ 0 → 𝒜.locally_factorable x) ∧
    ∀ (A : Type) [Field A] (x : ρ.Red →+* A) i, x (ρ.red (F.den i)) ≠ 0 → 𝒜.place_good_condition x

def cone_polynomial_data.cone_target_map {𝒞 : Cone} {g g' : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) (h : g = g') {B : Type} [CommRing B]
    (π : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ →+* B) : lambda_data B 𝓗.E 𝒞.θ g' :=
  ⟨fun a => π (X (.inl a)), fun I => π (𝓗.D (I ∘ Fin.cast h)), fun a e e' c => π (𝓗.R a e e' c)⟩

def cone_polynomial_data.cone_main_condition {𝒞 : Cone} {g : ℕ} (𝓗 : cone_polynomial_data 𝒞 g) (b p₀ : ℕ) : Prop :=
  ∃ (root : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (q : Polynomial ℤ), root.IsWeightedHomogeneous 𝒞.action_2 0 ∧ q.Monic ∧
    Polynomial.aeval root q ∈ 𝒞.I ∧ ∀ (p : ℕ) [Fact p.Prime], p₀ < p →
    (∀ α, ∃ n : ℕ, ¬p ∣ n ∧ 𝒞.Δ α = n • 𝓗.U α) ∧ (q.map (Int.castRingHom (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))).Separable ∧
    ∀ ω : entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p, Polynomial.aeval ω q = 0 → ∃ (𝒮 : graded_ring_data (entropy_decomposition_determinant.probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (𝒜 : extended_polynomial_valuation_conditions 𝒮)
      (π : 𝒞.cone_structure_gaussian_theta_transformations_2 (𝒞.root_ideal_span root ω) 𝒜) (h : g = 𝒮.dim) (ℒ : Type) (P₀ : ℒ → _) (P : ℒ → _),
        𝒮.dim_nat = 𝒞.k₁ ∧ all_conditions_conjunction_admissible_structure_main_existence 𝒜 (𝓗.cone_target_map h π.toBase) p b P₀ P

def weighted_homogeneous_quotient_lift : Prop := ∀ (𝒞 : Cone) (g : ℕ) (𝓗 : cone_polynomial_data 𝒞 g) (b p₀ : ℕ), 𝓗.cone_main_condition b p₀ → 𝓗.matrix_data_bundle b p₀

end bounded_height_framework.gaussian_theta_transformations.single_map_equivalence_data
