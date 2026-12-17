module
public import Proofs.valuation_separation_conditions

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open Module NumberField IsDedekindDomain smooth_frame_approximation_height_bounds
open scoped NNReal ENNReal nonZeroDivisors

def dual_min_weight {L F : Type} [Field L] [Field F] [Algebra L F] {g : ℕ} (σ : L →+* ℂ) (φ : F) (x : Fin g → F) : ℝ≥0∞ :=
  ⨅ (m : transcendence_basis_data_gaussian_theta_transformations L F g) (_ : (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j), m.embedding_weight_integral σ

section
variable {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {g : ℕ}

def dual_nonzero_finite_weight (φ : F) (x : Fin g → F) : Prop :=
  dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x ∧ φ ≠ 0 ∧ ∀ σ : dual_algebraic_closure_Q →+* ℂ, 0 < dual_min_weight σ φ x ∧ dual_min_weight σ φ x < ⊤

def lattice_matrix_approximation (φ : F) (x : Fin g → F) : Prop := ∃ (c : dual_algebraic_closure_Q) (𝒮 : Finset (Finset F)), c ≠ 0 ∧
  (∀ O : ValuationSubring F, ∃ S ∈ 𝒮, ∀ a ∈ S, a ∈ O) ∧
    ∀ S ∈ 𝒮, differential_form_generated_by dual_algebraic_closure_Q (S : Set F) (eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q F c * φ) x)
end

def proper_flat_pullback_cover_structure {L K F : Type} [Field L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F] (a : L →+* dual_algebraic_closure_Q)
    (ψ : K →+* F) : Prop := commuting_square_compatible a (algebraMap L K) (algebraMap dual_algebraic_closure_Q F) ψ

def ultrametric_data.good_bound_structure_ackermann_iterate_bounds_3 (s : ultrametric_data) {L : Type} [Field L] [NumberField L] (a : L →+* dual_algebraic_closure_Q) (w : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ c, s.v (a c) ≤ 1 ↔ w.valuation L c ≤ 1

structure galois_module_structure_dual_space_heights (E H : Type) [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H] where
  t : H → E ≃ₐ[dual_algebraic_closure_Q] E
  H₀ : AddSubgroup H
  r : H → E
  moderate_growth_add : ∀ a b x, t (a + b) x = t a (t b x)
  faithful : ∀ a, (∀ x, t a x = x) → a = 0
  rho_nonzero_on_v : ∀ m, r m ≠ 0
  addition_coefficent : ∀ m m', ∃ c : dual_algebraic_closure_Q, r (m + m') = c • (r m' * t m' (r m))
  const : ∀ l ∈ H₀, r l ∈ Set.range (algebraMap dual_algebraic_closure_Q E)
  left : ∀ l ∈ H₀, (∀ m, t l (r m) = r m) → l = 0
  right : ∀ m, (∀ l ∈ H₀, t l (r m) = r m) → m ∈ H₀

namespace galois_module_structure_dual_space_heights
variable {E H : Type} [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H] (Θ : galois_module_structure_dual_space_heights E H)

def galois_descent_fixed_subgroup (G G' : AddSubgroup H) : Prop := G ≤ Θ.H₀ ∧ ∀ m, m ∈ G' ↔ ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m

def galois_fixed_field_characterization (G : AddSubgroup H) {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] (j : F →ₐ[dual_algebraic_closure_Q] E) : Prop :=
  ∀ x, x ∈ Set.range j ↔ ∀ a ∈ G, Θ.t a x = x

def quotient_structure_theta_galois_modular_2 {Φ : Type} [Field Φ] [Algebra dual_algebraic_closure_Q Φ] (i₁ i₂ μ : E →ₐ[dual_algebraic_closure_Q] Φ) : Prop :=
  dual_algebra_compatibility i₁ i₂ ∧ ∀ (τ : Φ ≃ₐ[dual_algebraic_closure_Q] Φ) a b, (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
    ∀ x, τ (μ x) = μ (Θ.t (a + b) x)

def dual_has_special_pair : Prop := ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra dual_algebraic_closure_Q Φ) (i₁ i₂ μ : E →ₐ[dual_algebraic_closure_Q] Φ), Θ.quotient_structure_theta_galois_modular_2 i₁ i₂ μ
end galois_module_structure_dual_space_heights

def dual_forall (P : ∀ (E H : Type) [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H], galois_module_structure_dual_space_heights E H → Prop) : Prop :=
  ∀ (E H : Type) [Field E] [Algebra dual_algebraic_closure_Q E] [AddCommGroup H] [Finite H] (Θ : galois_module_structure_dual_space_heights E H), P E H Θ

def number_field_forall (P : ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra dual_algebraic_closure_Q F],
    (L →+* dual_algebraic_closure_Q) → (K →+* F) → Prop) : Prop := ∀ (L K F : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  [Field F] [Algebra dual_algebraic_closure_Q F] (a : L →+* dual_algebraic_closure_Q) (ψ : K →+* F), proper_flat_pullback_cover_structure a ψ → P L K F a ψ

def product_height_bound_dual_space_heights (P : ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)] (F : Type)
    [Field F] [Algebra dual_algebraic_closure_Q F] (g G : ℕ), (∀ j, E j) → (∀ j, Fin g → E j) → F → (Fin G → F) → Prop) : Prop :=
  ∀ (J : Type) [Fintype J] (E : J → Type) [∀ j, Field (E j)] [∀ j, Algebra dual_algebraic_closure_Q (E j)] (F : Type) [Field F]
    [Algebra dual_algebraic_closure_Q F] (i : ∀ j, E j →ₐ[dual_algebraic_closure_Q] F) (g G : ℕ) (e : Fin G ≃ J × Fin g) (φ : ∀ j, E j) (x : ∀ j, Fin g → E j),
    dual_independent_adjoin i → IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, Set.range (i j)) = ⊤ → (∀ j, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (x j)) →
    (∀ j, φ j ≠ 0) → P J E F g G φ x (∏ j, i j (φ j)) fun n => i _ (x (e n).1 (e n).2)

def height_one_spectrum_property {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : transcendence_basis_data_gaussian_theta_transformations L K g)
    (Q : ∀ (L' : Type) [Field L'] [NumberField L'], (L →+* L') → HeightOneSpectrum (𝓞 L') → L' → Prop) : Prop :=
  base_change_transfer L K fun L' K' _ _ _ _ _ => ∀ j : L →+* L',
    (algebraMap L' K').comp j = (algebraMap K K').comp (algebraMap L K) → ∀ w',
      ∀ c ∈ integral_form_conductor_set L' (𝓞 L') (m.canonical_kahler_generator L' K'), Q L' j w' c

def dual_full_specialization : Prop := dual_forall fun _ H _ _ _ Θ => (∀ G ≤ Θ.H₀, ∃ G', Θ.galois_descent_fixed_subgroup G G') ∧ Θ.galois_descent_fixed_subgroup Θ.H₀ Θ.H₀ ∧
  (∀ G G', Θ.galois_descent_fixed_subgroup G G' → Θ.H₀ ≤ G' ∧ Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G) ∧
  ∀ (G₀ G₁ G₀' galois_group_eq : AddSubgroup H) (l : ℕ), Θ.galois_descent_fixed_subgroup G₀ G₀' → Θ.galois_descent_fixed_subgroup G₁ galois_group_eq → G₀ ≤ G₁ → l.Prime →
    G₀.relIndex G₁ = l → galois_group_eq ≤ G₀' ∧ galois_group_eq.relIndex G₀' = l ∧ ∃ a ∈ G₁, ∃ b ∈ G₀', ∃ ζ : dual_algebraic_closure_Q, IsPrimitiveRoot ζ l ∧
      Θ.t a (Θ.r b) = ζ • Θ.r b

def theta_image_subgroup : Prop := dual_forall fun E H _ _ _ Θ =>
  (∀ G, ∃ F : IntermediateField dual_algebraic_closure_Q E, Θ.galois_fixed_field_characterization G F.val) ∧ dual_universal_property_pair fun F' F _ _ _ _ _ _ =>
    ∀ (G G' : AddSubgroup H) (j : F →ₐ[dual_algebraic_closure_Q] E) (j' : F' →ₐ[dual_algebraic_closure_Q] E), G ≤ G' → Θ.galois_fixed_field_characterization G j → Θ.galois_fixed_field_characterization G' j' →
      (∀ x, j (algebraMap F' F x) = j' x) → FiniteDimensional F' F ∧ finrank F' F = G.relIndex G' ∧
        ∀ a ∈ G', ∃ σ : F ≃ₐ[F'] F, ∀ x, j (σ x) = Θ.t a (j x)

def dual_pair_product_map_2 : Prop := ∀ (F₁ F₂ F : Type) [Field F₁] [Field F₂] [Field F] [Algebra dual_algebraic_closure_Q F₁] [Algebra dual_algebraic_closure_Q F₂]
  [Algebra dual_algebraic_closure_Q F] (i₁ : F₁ →ₐ[dual_algebraic_closure_Q] F) (i₂ : F₂ →ₐ[dual_algebraic_closure_Q] F), dual_algebra_compatibility i₁ i₂ →
    ∀ (σ₁ : F₁ ≃ₐ[dual_algebraic_closure_Q] F₁) (σ₂ : F₂ ≃ₐ[dual_algebraic_closure_Q] F₂),
      ∃! τ : F ≃ₐ[dual_algebraic_closure_Q] F, (∀ x, τ (i₁ x) = i₁ (σ₁ x)) ∧ ∀ x, τ (i₂ x) = i₂ (σ₂ x)

def inverse_subring : Prop := dual_forall fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ]
  (i₁ i₂ : E →ₐ[dual_algebraic_closure_Q] Φ) (G G' : AddSubgroup H) (y : Φ), dual_algebra_compatibility i₁ i₂ → (∀ (τ : Φ ≃ₐ[dual_algebraic_closure_Q] Φ), ∀ a ∈ G, ∀ b ∈ G',
    (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) → τ y = y) →
    y ∈ IntermediateField.adjoin dual_algebraic_closure_Q (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x})

def dual_map_injectivity : Prop := dual_forall fun E H _ _ _ Θ => ∀ (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ]
  (i₁ i₂ μ : E →ₐ[dual_algebraic_closure_Q] Φ) (G G' : AddSubgroup H), Θ.quotient_structure_theta_galois_modular_2 i₁ i₂ μ → Θ.galois_descent_fixed_subgroup G G' → ∃ β : Φ, β ≠ 0 ∧
    ∀ (τ : Φ ≃ₐ[dual_algebraic_closure_Q] Φ), ∀ a ∈ G, ∀ b ∈ G', (∀ x, τ (i₁ x) = i₁ (Θ.t a x)) → (∀ x, τ (i₂ x) = i₂ (Θ.t b x)) →
      τ β * μ (Θ.r b) = β * i₂ (Θ.r b)

def dual_map_restrictions : Prop := dual_forall fun E H _ _ _ Θ => Θ.dual_has_special_pair → ∀ (F₁ F₂ : Type) [Field F₁] [Field F₂]
  [Algebra dual_algebraic_closure_Q F₁] [Algebra dual_algebraic_closure_Q F₂] (j₁ : F₁ →ₐ[dual_algebraic_closure_Q] E) (j₂ : F₂ →ₐ[dual_algebraic_closure_Q] E) (G₀ G₁ G₀' galois_group_eq : AddSubgroup H)
  (a b : H) (ζ : dual_algebraic_closure_Q) (σ₁ : F₁ ≃ₐ[dual_algebraic_closure_Q] F₁) (σ₂ : F₂ ≃ₐ[dual_algebraic_closure_Q] F₂), Θ.galois_descent_fixed_subgroup G₀ G₀' → Θ.galois_descent_fixed_subgroup G₁ galois_group_eq → G₀ ≤ G₁ →
  a ∈ G₁ → b ∈ G₀' → Θ.t a (Θ.r b) = ζ • Θ.r b → Θ.galois_fixed_field_characterization G₀ j₁ → Θ.galois_fixed_field_characterization galois_group_eq j₂ →
  (∀ x, j₁ (σ₁ x) = Θ.t a (j₁ x)) → (∀ x, j₂ (σ₂ x) = Θ.t b (j₂ x)) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra dual_algebraic_closure_Q F) (i₁ : F₁ →ₐ[dual_algebraic_closure_Q] F) (i₂ : F₂ →ₐ[dual_algebraic_closure_Q] F) (σ τ : F ≃ₐ[dual_algebraic_closure_Q] F)
      (y : F), dual_algebra_compatibility i₁ i₂ ∧ (∀ x, σ (i₁ x) = i₁ (σ₁ x)) ∧ (∀ x, σ (i₂ x) = i₂ x) ∧ (∀ x, τ (i₁ x) = i₁ x) ∧
      (∀ x, τ (i₂ x) = i₂ (σ₂ x)) ∧ y ≠ 0 ∧ σ (τ y) * y = algebraMap dual_algebraic_closure_Q F ζ * (σ y * τ y)

def valuation_implication_chain : Prop := dual_forall fun E H _ _ _ Θ => Θ.dual_has_special_pair → dual_universal_property_pair fun F' F _ _ _ _ _ _ =>
  ∀ (G G' : AddSubgroup H) (j : F →ₐ[dual_algebraic_closure_Q] E) (j' : F' →ₐ[dual_algebraic_closure_Q] E) (s : ultrametric_data) (g : ℕ) (φ : F') (x : Fin g → F'),
    Θ.galois_descent_fixed_subgroup G G' → Θ.galois_fixed_field_characterization G j → Θ.galois_fixed_field_characterization G' j' → (∀ y, j (algebraMap F' F y) = j' y) →
      s.v (G.relIndex Θ.H₀) * dual_supremum_level s φ x ≤ dual_supremum_level s (algebraMap F' F φ) (algebraMap F' F ∘ x)

def germ_adjoin_finite_dim : Prop := ∀ (L F : Type) [Field L] [Field F] [Algebra L F] (g : ℕ),
  (∀ m : transcendence_basis_data_gaussian_theta_transformations L F g, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L (fun j => (m.coord j : F)) ∧
    ∀ σ, dual_min_weight σ (m.coeff : F) (fun j => (m.coord j : F)) = m.embedding_weight_integral σ) ∧
  ∀ (φ : F) (x : Fin g → F), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x → φ ≠ 0 →
    (∃ m : transcendence_basis_data_gaussian_theta_transformations L F g, (m.coeff : F) = φ ∧ ∀ j, (m.coord j : F) = x j) ∧
    ∀ (σ : L →+* ℂ) (c : L), c ≠ 0 → dual_min_weight σ (algebraMap L F c * φ) x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * dual_min_weight σ φ x

def dual_field_extension : Prop := dual_universal_property_pair fun E F _ _ _ _ _ _ => ∀ (g : ℕ) (φ : E) (x : Fin g → E),
  FiniteDimensional E F → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x → φ ≠ 0 → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (algebraMap E F ∘ x) ∧ ∀ σ : dual_algebraic_closure_Q →+* ℂ,
    dual_min_weight σ (algebraMap E F φ) (algebraMap E F ∘ x) = finrank E F * dual_min_weight σ φ x

def algebraic_linear_independence : Prop := product_height_bound_dual_space_heights fun _ _ _ _ _ _ _ _ _ _ _ _ _ y => dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q y

def linear_disjointness_fubini : Prop := product_height_bound_dual_space_heights fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => ∀ σ : dual_algebraic_closure_Q →+* ℂ,
  (∀ j, dual_min_weight σ (φ j) (x j) < ⊤) → dual_min_weight σ ψ y = ∏ j, dual_min_weight σ (φ j) (x j)

def dual_field_transfer : Prop := number_field_forall fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K),
  (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x ↔ dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q (ψ ∘ x)) ∧ (dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x → φ ≠ 0 → ∀ σ : dual_algebraic_closure_Q →+* ℂ,
    dual_min_weight σ (ψ φ) (ψ ∘ x) = dual_min_weight (σ.comp a) φ x)

def dual_map_properties : Prop := (∀ (E F : Type) [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] (i : E →ₐ[dual_algebraic_closure_Q] F) (g : ℕ)
  (φ : E) (x : Fin g → E) (φ' : F) (x' : Fin g → F) (c : dual_algebraic_closure_Q), lattice_matrix_approximation φ x →
    eval_2 dual_algebraic_closure_Q φ' x' = eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q F c * i φ) (i ∘ x) → lattice_matrix_approximation φ' x') ∧
  product_height_bound_dual_space_heights fun _ _ _ _ _ _ _ _ _ _ φ x ψ y => (∀ j, lattice_matrix_approximation (φ j) (x j)) → lattice_matrix_approximation ψ y

def dual_valuation_bounds : Prop := ∀ (L : Type) [Field L] [NumberField L] (a : L →+* dual_algebraic_closure_Q),
  (∀ w, ∃ s : ultrametric_data, s.good_bound_structure_ackermann_iterate_bounds_3 a w) ∧ (∀ s : ultrametric_data, ∃ w, s.good_bound_structure_ackermann_iterate_bounds_3 a w) ∧ (∀ σ : L →+* ℂ, ∃ τ : dual_algebraic_closure_Q →+* ℂ, τ.comp a = σ) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L'), ∃ a' : L' →+* dual_algebraic_closure_Q, a'.comp b = a

def dual_subfield_closure : Prop := number_field_forall fun L K F _ _ _ _ _ _ a ψ =>
  (∀ (S : Finset F) (C : Finset dual_algebraic_closure_Q), ∃ L₁ : IntermediateField ℚ dual_algebraic_closure_Q, FiniteDimensional ℚ L₁ ∧ (C : Set dual_algebraic_closure_Q) ⊆ L₁ ∧
    Set.range a ⊆ L₁ ∧ (S : Set F) ⊆ Subfield.closure (Set.range ψ ∪ algebraMap dual_algebraic_closure_Q F '' L₁)) ∧
  ∀ (L' : Type) [Field L'] [NumberField L'] (b : L →+* L') (a' : L' →+* dual_algebraic_closure_Q), a'.comp b = a →
    (∃ (K' : Type) (_ : Field K') (_ : Algebra L' K') (_ : Algebra K K'),
      commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K')) ∧
    ∀ (K' : Type) [Field K'] [Algebra L' K'] [Algebra K K'],
      commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K') → ∃ ψ' : K' →+* F, proper_flat_pullback_cover_structure a' ψ' ∧
        ψ'.comp (algebraMap K K') = ψ ∧
        ψ'.fieldRange = Subfield.closure (Set.range ψ ∪ algebraMap dual_algebraic_closure_Q F '' Set.range a')

def valuation_extension_kahler_2 : Prop := number_field_forall fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ultrametric_data) w (O : Subalgebra (𝓞 L) K)
  (T : Fin g → K), s.good_bound_structure_ackermann_iterate_bounds_3 a w → smooth_frame_structure w O T → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L T →
    ∃ v : Valuation F ℝ≥0, dual_place_compatibility s v ∧ matrix_submodule_retraction v (ψ ∘ T) ∧ ∀ x, x ∈ O ↔ v (ψ x) ≤ 1

def dual_valuation_lifting_dual_space_heights : Prop := number_field_forall fun L K F _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (s : ultrametric_data) (v : Valuation F ℝ≥0)
  (T : Fin g → F) (φ : F), dual_structure_full s v T → ∃ (L' K' : Type) (_ : Field L') (_ : NumberField L') (_ : Field K')
    (_ : Algebra L' K') (_ : Algebra K K') (b : L →+* L') (a' : L' →+* dual_algebraic_closure_Q) (ψ' : K' →+* F) (w' : _)
    (O : Subalgebra (𝓞 L') K') (T' : Fin g → K') (φ' : K'),
    commuting_square_compatible b (algebraMap L K) (algebraMap L' K') (algebraMap K K') ∧ a'.comp b = a ∧ proper_flat_pullback_cover_structure a' ψ' ∧
      ψ'.comp (algebraMap K K') = ψ ∧ s.good_bound_structure_ackermann_iterate_bounds_3 a' w' ∧ smooth_frame_structure w' O T' ∧ ψ' ∘ T' = T ∧ ψ' φ' = φ ∧
      ∀ x, x ∈ O ↔ v (ψ' x) ≤ 1

def dual_transcendence_basis_discriminant : Prop := number_field_forall fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (φ : K) (x : Fin g → K)
  (I : FractionalIdeal (𝓞 L)⁰ L), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 L x → I ≠ 0 → (I : Set L) = integral_form_conductor_set L (𝓞 L) (eval_2 L φ x) →
    ∀ s : ultrametric_data, ∃ c ∈ I, 1 ≤ s.v (a c) * dual_supremum_level s (ψ φ) (ψ ∘ x)

def dual_finite_dimensional_adjoin : Prop := number_field_forall fun L K _ _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g),
  ∃ S : Finset (HeightOneSpectrum (𝓞 L)), height_one_spectrum_property m fun L' _ _ j w' c =>
    (∀ w ∈ S, ¬@compatible_valuations L L' _ _ _ _ j.toAlgebra w w') → w'.valuation L' c ≤ 1

def dual_valuation_height_one_kaehler : Prop := number_field_forall fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g) (s : ultrametric_data) w
  (n : ℕ) (d : L), s.good_bound_structure_ackermann_iterate_bounds_3 a w → 1 < s.v (a d) * dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ n → 0 < n →
    height_one_spectrum_property m fun L' _ _ j w' c =>
      @compatible_valuations L L' _ _ _ _ j.toAlgebra w w' → w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)

def fractional_ideal_valuations : Prop := ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (m : transcendence_basis_data_gaussian_theta_transformations L K g) (J : FractionalIdeal (𝓞 L)⁰ L) (n : ℕ), J ≠ 0 → 0 < n → nonzero_conductor_element m →
  (height_one_spectrum_property m fun L' _ _ j w' c => ∃ d ∈ J, w'.valuation L' (c ^ n) ≤ w'.valuation L' (j d)) →
    height_bound_property_smooth_frame_approximation_height_bounds m (-(Real.log (FractionalIdeal.absNorm J) / n +
      ∑ σ : L →+* ℂ, Real.log (m.embedding_weight_integral σ).toReal / 2) / finrank ℚ L)

def valuation_bounds : Prop := number_field_forall fun L K _ _ _ _ _ _ _ a ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g)
  (J : FractionalIdeal (𝓞 L)⁰ L) (r : ℕ), J ≠ 0 → 0 < r → nonzero_conductor_element m →
  (∀ s : ultrametric_data, ∃ d ∈ J, 1 ≤ s.v (a d) * dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    height_bound_property_smooth_frame_approximation_height_bounds m (-(Real.log (FractionalIdeal.absNorm J) / r +
      ∑ σ : L →+* ℂ, Real.log (m.embedding_weight_integral σ).toReal / 2) / finrank ℚ L + 1)

def dual_height_comparison : Prop := number_field_forall fun K E _ _ _ _ _ _ _ a ψ => number_field_forall fun L E' _ _ _ _ _ _ _ b ψ' =>
  ∀ (g g' r : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations K E g) (m' : transcendence_basis_data_gaussian_theta_transformations L E' g') (c : dual_algebraic_closure_Q) (H : ℝ), 0 < r → c ≠ 0 → m.analytic_extension_into_cone →
    m'.analytic_extension_into_cone → nonzero_conductor_element m → (∀ s : ultrametric_data, s.v c * dual_supremum_level s (ψ' m'.coeff) (fun j => ψ' (m'.coord j)) ≤
      dual_supremum_level s (ψ m.coeff) (fun j => ψ (m.coord j)) ^ r) →
    (∀ σ : dual_algebraic_closure_Q →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * m'.embedding_weight_integral (σ.comp b) ≤ m.embedding_weight_integral (σ.comp a) ^ r) →
      height_bound_property_smooth_frame_approximation_height_bounds m' H → height_bound_property_smooth_frame_approximation_height_bounds m (H / r + 1)

def adjoin_map_transfer : Prop := number_field_forall fun L K _ _ _ _ _ _ _ _ ψ => ∀ (g : ℕ) (m : transcendence_basis_data_gaussian_theta_transformations L K g),
  lattice_matrix_approximation (ψ m.coeff) (fun j => ψ (m.coord j)) → nonzero_conductor_element m

end bounded_height_framework_2.gaussian_theta_transformations.Dual
