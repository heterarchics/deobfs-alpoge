import Proofs.valuation_dual_basis

noncomputable section

open MvPolynomial bounded_height_framework.V.extended_scheme_height_properties NumberField Module Height IntermediateField

namespace bounded_height_framework.height_valuation_transfer

variable {L K : Type} [Field L] [Field K] [Algebra L K]

def generic_point_condition_height_valuation_transfer (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ) (y : Fin (X.M + 1) → L) : Prop := ∃ (b : _) (σ : Fin n → Fin (X.M + 1)), y b ≠ 0 ∧
  ∀ i, ∃ (s : MvPolynomial (Fin (X.M + 1)) L) (r : Fin n → MvPolynomial (Fin (X.M + 1)) L),
    aeval (fun a => y a / y b) s ≠ 0 ∧
      aeval (fun a => X.x a / X.x b) (s * (.X i - C (y i / y b)) - ∑ j, r j * (.X (σ j) - C (y (σ j) / y b))) = 0

def galois_descent_specialization_result (X : auxiliary_polynomial_system_height_bound_transcendence L K) (F : Type) [Field F] [Algebra F L] : Subfield K :=
  Subfield.closure (Set.range (algebraMap L K ∘ algebraMap F L) ∪ Set.range X.x)

def specialization_compatibility_height_valuation_transfer (X : auxiliary_polynomial_system_height_bound_transcendence L K) {F : Type} [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F)
    (y : Fin (X.M + 1) → F) : Prop := (∀ a ∈ galois_descent_specialization_result X F, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧
  ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e → H.IsHomogeneous e →
    aeval (algebraMap F L ∘ y) H ≠ 0 → aeval X.x G / aeval X.x H ∈ galois_descent_specialization_result X F → ∃ h : aeval X.x G / aeval X.x H ∈ A,
      algebraMap F L (φ ⟨_, h⟩) = aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H

def dual_number_ring_specialization_property_height_valuation_transfer_2 : Prop := ∀ (n : ℕ) (F R : Type) [Field F] [CharZero F] [CommRing R] [IsNoetherianRing R] [Algebra F R]
  (ev : R →ₐ[F] F) (t : Fin n → R) (D : Fin n → Derivation F R R), (∀ a, ev a ≠ 0 → IsUnit a) →
  (∀ a, ev a = 0 ↔ a ∈ Ideal.span (Set.range t)) → (∀ a i, D a (t i) = if a = i then 1 else 0) → IsDomain R ∧
    ∀ (K : Type) [Field K] [Algebra R K] [IsFractionRing R K], ∃ (A : Subring K) (φ : A →+* F),
      (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ a, ∃ h : algebraMap R K a ∈ A, φ ⟨_, h⟩ = ev a

def specialized_aeval_points : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (y : Fin (X.M + 1) → L) b
  (P : MvPolynomial (Fin (X.M + 1)) L), is_special_point_height_valuation_transfer X y → y b ≠ 0 → aeval (fun a => X.x a / X.x b) P = 0 →
    aeval (fun a => y a / y b) P = 0

def finite_dg_structure : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), has_transcendence_basis L K n → smooth_locus_def X → is_special_point_height_valuation_transfer X y → generic_point_condition_height_valuation_transfer X n y

def specialization_existence_from_generic_point : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (n : ℕ)
  (y : Fin (X.M + 1) → L), has_transcendence_basis L K n → is_special_point_height_valuation_transfer X y → generic_point_condition_height_valuation_transfer X n y → ∃ (A : Subring K) (φ : A →+* L),
    (∀ a, a ∈ A ∨ ∃ h : a⁻¹ ∈ A, φ ⟨a⁻¹, h⟩ = 0) ∧ ∀ (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ), G.IsHomogeneous e →
      H.IsHomogeneous e → aeval y H ≠ 0 → ∃ h : aeval X.x G / aeval X.x H ∈ A, φ ⟨_, h⟩ = aeval y G / aeval y H

def finite_set_coefficient_descent : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (N : ℕ) (x : Fin N → K), ∃ A : Finset L,
  ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) → ∀ (φ : L →ₗ[F] F)
    (G : MvPolynomial (Fin N) L) (G' : MvPolynomial (Fin N) F), (∀ d, G'.coeff d = φ (G.coeff d)) → aeval x G = 0 →
      aeval x (MvPolynomial.map (algebraMap F L) G') = 0

def specialization_from_finite_set : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K), smooth_locus_def X →
  ∃ A : Finset L, ∀ (F : Type) [Field F] [Algebra F L], (∀ a ∈ A, a ∈ Set.range (algebraMap F L)) →
    ∀ y : Fin (X.M + 1) → F, is_special_point_height_valuation_transfer X (algebraMap F L ∘ y) → ∃ (B : Subring K) (φ : B →+* F), specialization_compatibility_height_valuation_transfer X B φ y

def valuation_aeval_commutes : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (s : Set K) (T : Finset K), ∃ A : Finset L,
  ∀ (k : Type) [Field k] [Algebra k L] [Algebra k K] [IsScalarTower k L K], (∀ a ∈ A, a ∈ Set.range (algebraMap k L)) →
    ∀ a ∈ T, (a ∈ adjoin L s → a ∈ adjoin k s) ∧ (IsAlgebraic (adjoin L s) a → IsAlgebraic (adjoin k s) a)

def homogeneous_polynomial_nonvanishing_condition : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (E : IntermediateField L K)
  (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (G₀ : Finset E), ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [Algebra F L] (A : Subring K) (φ : A →+* F) (y : Fin (X.M + 1) → F) (Q : Fin (Y.M + 1) → L),
      is_special_point_height_valuation_transfer X (algebraMap F L ∘ y) → specialization_compatibility_height_valuation_transfer X A φ y → specialization_exists X Y y Q → aeval Q G ≠ 0 → Q 0 ≠ 0 ∧
        (∀ a ∈ G₀, (a : K) ∈ galois_descent_specialization_result X F → (a : K) ∈ A) ∧
          ∀ i, (Y.x i : K) ∈ galois_descent_specialization_result X F → ∃ h : (Y.x i : K) ∈ A, Q i = Q 0 * algebraMap F L (φ ⟨_, h⟩)

def height_bound_with_finite_places_height_valuation_transfer_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)), ∃ T : Finset F,
  ∑ c ∈ T, logHeight₁ c ≤ finrank ℚ F * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ∧
    ∀ (L K : Type) [Field L] [Field K] [Algebra L K] [Algebra F L] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (Δ : delta_structure X) y,
      number_field_solution_bound_height_valuation_transfer Δ S y → valuation_ring_solution_bound Δ T y

def homogeneous_polynomial_existence_char_zero : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K)
  (Δ : delta_structure X) (p m : ℕ) (E : IntermediateField L K) (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  smooth_locus_def X → has_transcendence_basis L E p → Δ.delta_solution_property m (fun a => (τ a : K)) (fun i => (f i : K)) →
  ∃ (G : MvPolynomial (Fin (Y.M + 1)) L) (g : ℕ), G.IsHomogeneous g ∧ aeval Y.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] [Algebra F L] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      finite_nonvanishing_specializations X Y G {y | valuation_ring_solution_bound Δ T y}

def no_principal_generator : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : auxiliary_polynomial_system_height_bound_transcendence L K) (E : IntermediateField L K)
  (Y : auxiliary_polynomial_system_height_bound_transcendence L E) (p g : ℕ) (G : MvPolynomial (Fin (Y.M + 1)) L) (F : Type) [Field F] [Algebra F L]
  (P : Set (Fin (X.M + 1) → F)), 0 < p → has_transcendence_basis L E p → G.IsHomogeneous g → aeval Y.x G ≠ 0 → finite_nonvanishing_specializations X Y G P →
    ¬ IsDense X P

def transcendence_height_bounds : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X X' : auxiliary_polynomial_system_height_bound_transcendence L K) (F : Type)
  [Field F] [CharZero F] [Algebra F L], (⊤ : IntermediateField ℚ F).FG →
  IsDense X {y : Fin (X.M + 1) → F | is_special_point_height_valuation_transfer X (algebraMap F L ∘ y)} → ∃ F' : IntermediateField ℚ L,
    (⊤ : IntermediateField ℚ F').FG ∧ IsDense X' {y : Fin (X'.M + 1) → F' | is_special_point_height_valuation_transfer X' (algebraMap F' L ∘ y)}

def counterexample_dense_tuple_level_two : Prop := ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (X : auxiliary_polynomial_system_height_bound_transcendence ℚ K) (Δ : delta_structure X),
  Δ.level = 2 ∧ (∀ j, Δ.weight j = 1) ∧ admissible_system Δ 1 ∧ ¬ no_dense_specialization Δ ∧
    IsDense X {y : Fin (X.M + 1) → ℚ | is_special_point_height_valuation_transfer X (algebraMap ℚ ℚ ∘ y)}

end bounded_height_framework.height_valuation_transfer
