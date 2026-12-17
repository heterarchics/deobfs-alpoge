module
public import Proofs.galois_descent_heights
public import Proofs.dual_height_lattice_bound
public import Proofs.galois_descent_chain

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.Dual
open AlgebraicGeometry Module NumberField IsDedekindDomain Height smooth_frame_approximation_height_bounds Matrix Filter
open scoped NNReal ENNReal

variable {g M : ℕ}

def affine_transform (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) : Fin g → ℂ := fromCols τ 1 *ᵥ fun j => (q j : ℂ)

def star_analytic_gauge_data (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (z : Fin g → ℂ) : Prop :=
  ∃ n : Fin g ⊕ Fin g → ℤ, z = affine_transform τ fun j => M * n j

def swap_properties (a b : Fin g ⊕ Fin g → ℚ) : ℚ := ∑ i, (a (.inl i) * b (.inr i) - a (.inr i) * b (.inl i))

def integer_symplectic_pairing (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (z : Fin g → ℂ) : Prop :=
  ∃ q, z = affine_transform τ q ∧ ∀ l, affine_transform τ l ∈ Λ → ∃ n : ℤ, swap_properties l q = n

abbrev bounded_by_iterate_transcendence_lift_instances (g M : ℕ) : Type := Fin g ⊕ Fin g → ZMod (M ^ 2)

def residue_pair_def (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (Λ : (Fin g → ℂ) → Prop) (G : AddSubgroup (bounded_by_iterate_transcendence_lift_instances g M)) : Prop :=
  ∀ z, Λ z ↔ ∃ n : Fin g ⊕ Fin g → ℤ, z = affine_transform τ (fun j => n j / M) ∧ (fun j => (n j : ZMod (M ^ 2))) ∈ G

variable [Algebra dual_algebraic_closure_Q ℂ]

def is_admissible_theta (τ : Matrix (Fin g) (Fin g) ℂ) : Prop := symmetric_positive_definite_complex_matrix τ ∧ ∀ (M : ℕ) (q : Fin g ⊕ Fin g → ℚ), 0 < M →
  ∃ y, proportional_to_embedding (algebraMap dual_algebraic_closure_Q ℂ) (theta_series_with_shift_gaussian_theta_transformations_3 M τ (affine_transform τ q)) y

def row_op_closed_property (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) (z w : Fin g → ℂ) : Prop :=
  ∃ κ : ℂ, (fun c => σ (theta_series_with_shift_gaussian_theta_transformations_3 M τ z c)) = κ • theta_series_with_shift_gaussian_theta_transformations_3 M τ w

variable {E : Type} [Field E] [Algebra dual_algebraic_closure_Q E]

def is_torsion_point (τ : Matrix (Fin g) (Fin g) ℂ) (hM : 0 < M) (x : derivation_rank_kernel_structure g M → E) : Prop :=
  IntermediateField.adjoin dual_algebraic_closure_Q (Set.range x) = ⊤ ∧ x (zero_cocycle hM) = 1 ∧
    ∀ (P : MvPolynomial (derivation_rank_kernel_structure g M) dual_algebraic_closure_Q) (d : ℕ), P.IsHomogeneous d →
      (MvPolynomial.aeval x P = 0 ↔ P ∈ extended_vanishing_ideal dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q ℂ) τ M)

def theta_evaluation_condition (τ : Matrix (Fin g) (Fin g) ℂ) (x : derivation_rank_kernel_structure g M → E) (z : Fin g → ℂ) (ev : E →ₐ[dual_algebraic_closure_Q] ℂ) : Prop :=
  proportional_to_embedding (ev : E →+* ℂ) (theta_series_with_shift_gaussian_theta_transformations_3 M τ z) x

structure dual_pairing_structure (τ : Matrix (Fin g) (Fin g) ℂ) (x : derivation_rank_kernel_structure g M → E) (Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M)) :
    Prop where
  value : ∀ (n : Fin g ⊕ Fin g → ℤ) z ev, theta_evaluation_condition τ x z ev →
    theta_evaluation_condition τ x (z + affine_transform τ fun j => n j / M) (ev.comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  periods : residue_pair_def τ M (star_analytic_gauge_data τ 1) Θ.H₀
  pair : ∀ l n : Fin g ⊕ Fin g → ℤ, Θ.t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (Θ.r fun j => (n j : ZMod (M ^ 2))) =
    Θ.r (fun j => (n j : ZMod (M ^ 2))) ↔ ∃ k : ℤ, swap_properties (fun j => l j) (fun j => n j / M) = k

structure dense_kernel_structure {K : Type} [Field K] (A : proper_integral_group_scheme K) (a : K →+* dual_algebraic_closure_Q) (τ : Matrix (Fin g) (Fin g) ℂ) (m : ℕ)
    (u : (Fin g → ℂ) →+ A.morphism_group ((algebraMap dual_algebraic_closure_Q ℂ).comp a)) : Prop where
  low : ∀ z, u z = 0 → star_analytic_gauge_data τ 1 z
  high : ∀ z, star_analytic_gauge_data τ m z → u z = 0
  dense : ∀ O : A.toOver.left.Opens, Nonempty O →
    ∀ᶠ z in residual (Fin g → ℂ), ⊤ ≤ (Additive.toMul (u z)).left ⁻¹ᵁ O
  existence_of_bilinear_forms : ∀ (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) h z, ∃ w, A.morphism_group_map (σ : ℂ →+* ℂ) h (u z) = u w ∧ row_op_closed_property τ 4 σ ((4 : ℂ) • z) ((4 : ℂ) • w)

def product_lattice_condition (τ : Matrix (Fin g) (Fin g) ℂ) (Λ : AddSubgroup (Fin g → ℂ)) (W : Matrix (Fin (8 * g)) (Fin (8 * g)) ℂ)
    (T : (Bool × Fin 4 → Fin g → ℂ) ≃ₗ[ℂ] (Fin (8 * g) → ℂ)) : Prop :=
  ∀ z, star_analytic_gauge_data W 1 (T z) ↔ ∀ j, z (false, j) ∈ Λ ∧ integer_symplectic_pairing τ Λ (z (true, j))

omit [Algebra dual_algebraic_closure_Q ℂ]

def theta_value_is_algebraic_multiple (W : Matrix (Fin g) (Fin g) ℂ) (R : ℕ) (H : ℝ) : Prop := ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : derivation_rank_kernel_structure g R → L), proportional_to_embedding i (theta_series_zero_linear_term R W) y → 2 * logHeight y / finrank ℚ L ≤ H

def even_level_induction_scheme (P : ∀ [Algebra dual_algebraic_closure_Q ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → Prop) : Prop :=
  ∀ [Algebra dual_algebraic_closure_Q ℂ] (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Even M → is_admissible_theta τ → P g M hM τ

def torsion_implies_property_scheme (P : ∀ [Algebra dual_algebraic_closure_Q ℂ] (g M : ℕ), 0 < M → Matrix (Fin g) (Fin g) ℂ → ∀ (E : Type) [Field E]
    [Algebra dual_algebraic_closure_Q E], (derivation_rank_kernel_structure g M → E) → Prop) : Prop := even_level_induction_scheme fun g M hM τ =>
  ∀ (E : Type) [Field E] [Algebra dual_algebraic_closure_Q E] (x : derivation_rank_kernel_structure g M → E), is_torsion_point τ hM x → P g M hM τ E x

def algebraic_closure_uniqueness : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (E : Type) [Field E] [Algebra dual_algebraic_closure_Q E] [Countable E]
  (i : E →ₐ[dual_algebraic_closure_Q] ℂ), (∀ a, (∀ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, (∀ y, σ (i y) = i y) → σ a = a) → a ∈ Set.range i) ∧
    ∀ i' : E →ₐ[dual_algebraic_closure_Q] ℂ, ∃ σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ, ∀ y, σ (i y) = i' y

def theta_analytic_properties : Prop := even_level_induction_scheme fun _ M _ τ => (∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z ≠ 0) ∧
  (∀ z w, (∃ κ : ℂ, theta_series_with_shift_gaussian_theta_transformations_3 M τ z = κ • theta_series_with_shift_gaussian_theta_transformations_3 M τ w) ↔ star_analytic_gauge_data τ M (z - w)) ∧
  (∀ σ z, ∃ w, row_op_closed_property τ M σ z w) ∧ DenseRange (affine_transform τ) ∧ Function.Injective (affine_transform τ) ∧
  ∀ c, Differentiable ℂ (fun z => theta_series_with_shift_gaussian_theta_transformations_3 M τ z c) ∧ ∃ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ z c ≠ 0

def product_admissibility_scheme : Prop := even_level_induction_scheme fun g M _ τ => ∀ (g' M' : ℕ) (τ' : Matrix (Fin g') (Fin g') ℂ) (J : Type) [Fintype J]
  (T : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)), 0 < M' → Even M' → is_admissible_theta τ' →
  (∀ z, (∀ j, star_analytic_gauge_data τ M (z j)) → star_analytic_gauge_data τ' M' (T z)) →
    ∀ σ z w, (∀ j, row_op_closed_property τ M σ (z j) (w j)) → row_op_closed_property τ' M' σ (T z) (T w)

def torsion_existence_scheme : Prop := even_level_induction_scheme fun g M hM τ =>
  ∃ (E : Type) (_ : Field E) (_ : Algebra dual_algebraic_closure_Q E) (x : derivation_rank_kernel_structure g M → E), is_torsion_point τ hM x

def good_hypothesis : Prop := torsion_implies_property_scheme fun g _ _ τ E _ _ x => Countable E ∧ ∀ (J : Type) [Fintype J],
  ∀ᶠ z in residual (J → Fin g → ℂ), ∃ ev : J → E →ₐ[dual_algebraic_closure_Q] ℂ, (∀ j, theta_evaluation_condition τ x (z j) (ev j)) ∧
    dual_independent_adjoin (E := fun _ => E) ev

def dual_uniqueness_and_galois : Prop := torsion_implies_property_scheme fun _ M _ τ E _ _ x => ∀ z (ev : E →ₐ[dual_algebraic_closure_Q] ℂ), theta_evaluation_condition τ x z ev →
  (∀ eval2_vanishing_specialized, theta_evaluation_condition τ x z eval2_vanishing_specialized → eval2_vanishing_specialized = ev) ∧
  (∀ σ w, row_op_closed_property τ M σ z w ↔ theta_evaluation_condition τ x w ((σ : ℂ →ₐ[dual_algebraic_closure_Q] ℂ).comp ev)) ∧
  (∀ w, theta_evaluation_condition τ x w ev ↔ star_analytic_gauge_data τ M (z - w)) ∧ ∀ a, a ∈ Set.range ev ↔ ∀ σ, row_op_closed_property τ M σ z z → σ a = a

def dual_algebraic_shift_closure : Prop := torsion_implies_property_scheme fun _ _ _ τ E _ _ x => ∀ q, ∃ t : E ≃ₐ[dual_algebraic_closure_Q] E,
  ∀ z ev, theta_evaluation_condition τ x z ev → theta_evaluation_condition τ x (z + affine_transform τ q) (ev.comp (t : E →ₐ[dual_algebraic_closure_Q] E))

def dual_integer_weight_pair (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) : derivation_rank_kernel_structure g M :=
  haveI := NeZero.of_pos hM
  (fun i => Fin.intCast (n (.inl i)), fun i => Fin.intCast (n (.inr i)))

def theta_series_modular : Prop := ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), symmetric_positive_definite_complex_matrix τ →
  ∀ n n' : Fin g ⊕ Fin g → ℤ, ∃ q : ℚ, (∀ z, theta_series_with_shift_gaussian_theta_transformations_3 M τ (z + affine_transform τ fun j => n' j / M) (dual_integer_weight_pair hM n) *
      theta_series_with_shift_gaussian_theta_transformations_3 M τ z (dual_integer_weight_pair hM n') = Complex.exp (2 * Real.pi * Complex.I * q) *
        theta_series_with_shift_gaussian_theta_transformations_3 M τ z (dual_integer_weight_pair hM (n + n')) *
          theta_series_with_shift_gaussian_theta_transformations_3 M τ (z + affine_transform τ fun j => n' j / M) (zero_cocycle hM)) ∧
    ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) → ∃ k : ℤ, q = swap_properties (fun j => n j / M) (fun j => l j) + k

def dual_theta_torsion : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x =>
  ∃ Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M), dual_pairing_structure τ x Θ

def theta_additive_lift : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x =>
  ∀ Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M), dual_pairing_structure τ x Θ → Θ.dual_has_special_pair

def nsmul_surjective_kernel_card : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x =>
  ∀ Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M), dual_pairing_structure τ x Θ → ∃ ν : E →ₐ[dual_algebraic_closure_Q] E, ∀ a y, Θ.t a (ν y) = ν y

def dual_theta_injectivity : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x => ∀ (Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M)) Λ G z
  (ev : E →ₐ[dual_algebraic_closure_Q] ℂ) (σ : ℂ ≃ₐ[dual_algebraic_closure_Q] ℂ) w, dual_pairing_structure τ x Θ → residue_pair_def τ M Λ G → theta_evaluation_condition τ x z ev →
    row_op_closed_property τ M σ z w → ((∀ y, (∀ a ∈ G, Θ.t a y = y) → σ (ev y) = ev y) ↔ Λ (w - z))

def dual_rational_subgroup : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x => ∀ (Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M))
  (Λ : AddSubgroup (Fin g → ℂ)), dual_pairing_structure τ x Θ → (∀ z ∈ Λ, star_analytic_gauge_data τ 1 z) → (∀ z, star_analytic_gauge_data τ M z → z ∈ Λ) →
    ∃ G G', Θ.galois_descent_fixed_subgroup G G' ∧ residue_pair_def τ M (· ∈ Λ) G ∧ residue_pair_def τ M (integer_symplectic_pairing τ Λ) G'

def dual_scheme_noetherian_countable : Prop := ∀ (K : Type) [Field K] [NumberField K] (A : proper_integral_group_scheme K) (i : K →+* ℂ),
  Countable A.toOver.left.Opens ∧ Countable A.function_field_adjoin ∧ ∀ P : A.morphism_group i,
    (∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (Additive.toMul P).left ⁻¹ᵁ O) → ∃ ψ : A.function_field_adjoin →+* ℂ,
      ψ.comp (algebraMap K _) = i ∧ ∀ (σ : ℂ →+* ℂ) h, A.morphism_group_map σ h P = P ↔ σ.comp ψ = ψ

def dual_linear_independence_preservation : Prop := ∀ (L K F : Type) [Field L] [CharZero L] [Field K] [Algebra L K] [Field F]
  [Algebra dual_algebraic_closure_Q F] (a : L →+* dual_algebraic_closure_Q) (ψ : K →+* F), (∀ y : K, IsIntegral L y → y ∈ Set.range (algebraMap L K)) →
  ψ.comp (algebraMap L K) = (algebraMap dual_algebraic_closure_Q F).comp a → IntermediateField.adjoin dual_algebraic_closure_Q (Set.range ψ) = ⊤ → proper_flat_pullback_cover_structure a ψ

def star_analytic_gauge_data_2 : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x => ∀ (Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M)) (K : Type)
  [Field K] [NumberField K] (A : proper_integral_group_scheme K) (a : K →+* dual_algebraic_closure_Q) (m : ℕ) u G (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F]
  (j : F →ₐ[dual_algebraic_closure_Q] E), dual_pairing_structure τ x Θ → dense_kernel_structure A a τ m u → m ∣ M → residue_pair_def τ M (· ∈ u.ker) G →
    Θ.galois_fixed_field_characterization G j → ∃ ψ : A.function_field_adjoin →+* F, proper_flat_pullback_cover_structure a ψ

def congruence_symmetry : Prop := torsion_implies_property_scheme fun g M _ τ E _ _ x => ∀ (Θ : galois_module_structure_dual_space_heights E (bounded_by_iterate_transcendence_lift_instances g M)) (J : Type)
  [Fintype J] (Λ : J → (Fin g → ℂ) → Prop) (G : J → AddSubgroup (bounded_by_iterate_transcendence_lift_instances g M)) (F : J → IntermediateField dual_algebraic_closure_Q E)
  (g' R : ℕ) (hR : 0 < R) (W : Matrix (Fin g') (Fin g') ℂ) (T : (J → Fin g → ℂ) ≃ₗ[ℂ] (Fin g' → ℂ)) (Ψ : Type) [Field Ψ]
  [Algebra dual_algebraic_closure_Q Ψ] (x' : derivation_rank_kernel_structure g' R → Ψ), dual_pairing_structure τ x Θ → (∀ j, residue_pair_def τ M (Λ j) (G j)) →
  (∀ j, Θ.galois_fixed_field_characterization (G j) (F j).val) → Even R → is_admissible_theta W → is_torsion_point W hR x' →
  (∀ z, star_analytic_gauge_data W 1 (T z) ↔ ∀ j, Λ j (z j)) → ∃ i : ∀ j, F j →ₐ[dual_algebraic_closure_Q] Ψ,
    dual_independent_adjoin (E := fun j => F j) i ∧ IntermediateField.adjoin dual_algebraic_closure_Q (⋃ j, Set.range (i j)) = ⊤

def polynomial_ideal_vanishing : Prop := torsion_implies_property_scheme fun g M hM τ E _ _ x => 0 < g → ∀ S : Finset E,
  ∃ (L : Type) (_ : Field L) (_ : NumberField L) (a : L →+* dual_algebraic_closure_Q) (y : derivation_rank_kernel_structure g M → L) (F : Type) (_ : Field F)
    (_ : Algebra L F) (ρ : MvPolynomial (derivation_rank_kernel_structure g M) L →ₐ[L] F) (ψ : intermediate_field_from_ratio hM ρ →+* E),
    proportional_to_embedding ((algebraMap dual_algebraic_closure_Q ℂ).comp a) (theta_series_zero_linear_term M τ) y ∧ (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) ∧
    ideal_base_change_property L ((algebraMap dual_algebraic_closure_Q ℂ).comp a) τ M ∧ kernel_equals_evaluation_ideal L ((algebraMap dual_algebraic_closure_Q ℂ).comp a) τ M F ρ ∧
    proper_flat_pullback_cover_structure a ψ ∧ (S : Set E) ⊆ Set.range ψ ∧ ∀ c, ψ (normalized_evaluation hM ρ c) = x c

def dual_height_scaling_characterization {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] (φ₀ : F) (x₀ : Fin g → F) : Prop :=
  dual_nonzero_finite_weight φ₀ x₀ ∧ lattice_matrix_approximation φ₀ x₀ ∧ ∀ φ x, (dual_nonzero_finite_weight φ x →
    ∃ c : dual_algebraic_closure_Q, eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q F c * φ₀) x₀) ∧ ∀ c : dual_algebraic_closure_Q, dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x → φ ≠ 0 →
      eval_2 dual_algebraic_closure_Q φ x = eval_2 dual_algebraic_closure_Q (algebraMap dual_algebraic_closure_Q F c * φ₀) x₀ →
        ∀ σ : dual_algebraic_closure_Q →+* ℂ, dual_min_weight σ φ x = (‖σ c‖₊ : ℝ≥0∞) ^ 2 * dual_min_weight σ φ₀ x₀

def modular_form_qexp : Prop := ∃ M₀ : ℕ → ℕ, (∀ g, 0 < M₀ g) ∧ torsion_implies_property_scheme fun g M _ _ E _ _ _ => 0 < g → M₀ g ∣ M →
  ∃ (φ₀ : E) (x₀ : Fin g → E), dual_height_scaling_characterization φ₀ x₀

def dual_preserved_under_algebra_map : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q F] (a : E →ₐ[dual_algebraic_closure_Q] F)
  (j : F →ₐ[dual_algebraic_closure_Q] E) (g : ℕ) (φ₀ : E) (x₀ : Fin g → E), dual_height_scaling_characterization φ₀ x₀ → dual_height_scaling_characterization (a φ₀) (a ∘ x₀)

def dual_pairing_specialization : Prop := number_field_forall fun L K F _ _ _ _ _ _ _ _ => ∀ (g : ℕ) (φ₀ : F) (x₀ : Fin g → F),
  dual_height_scaling_characterization φ₀ x₀ → ∃ m : transcendence_basis_data_gaussian_theta_transformations L K g, m.analytic_extension_into_cone ∧ ∀ m' : transcendence_basis_data_gaussian_theta_transformations L K g,
    m'.analytic_extension_into_cone ↔ ∃ a : L, m'.canonical_kahler_generator L K = algebraMap L K a • m.canonical_kahler_generator L K

def dual_height_bound_statement_dual_space_heights (R : ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ dual_algebraic_closure_Q) [NumberField K] (A : proper_integral_group_scheme K),
    ∃ (_ : Algebra dual_algebraic_closure_Q ℂ) (τ : Matrix (Fin A.dim) (Fin A.dim) ℂ) (m : ℕ) (u : _) (W : _) (T : _), 0 < m ∧
      is_admissible_theta τ ∧ is_admissible_theta W ∧ dense_kernel_structure A (algebraMap K dual_algebraic_closure_Q) τ m u ∧ product_lattice_condition τ u.ker W T ∧
      ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.galois_triviality_on_torsion w) → theta_value_is_algebraic_multiple W (R A.dim n)
        ((4 * A.dim + 1 / (n + 1 : ℝ)) * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) +
          Real.log |(discr K : ℝ)|) / finrank ℚ K) + C A.dim n (finrank ℚ K))

def witt_vector_poly_eval : Prop := ∀ [Algebra dual_algebraic_closure_Q ℂ] (g m R : ℕ) (hR : 0 < R) (K : Type) [Field K] [NumberField K]
  (A : proper_integral_group_scheme K) (a : K →+* dual_algebraic_closure_Q) (τ : Matrix (Fin g) (Fin g) ℂ) u W T, 0 < g → 0 < m → Even R →
  is_admissible_theta τ → is_admissible_theta W → dense_kernel_structure A a τ m u → product_lattice_condition τ u.ker W T →
    ∃ (F Ψ : Type) (_ : Field F) (_ : Field Ψ) (_ : Algebra dual_algebraic_closure_Q F) (_ : Algebra dual_algebraic_closure_Q Ψ) (ψ : A.function_field_adjoin →+* F)
      (φ₀ : F) (x₀ : Fin g → F) (x' : derivation_rank_kernel_structure (8 * g) R → Ψ) (φ₁ : Ψ) (x₁ : Fin (8 * g) → Ψ) (c : dual_algebraic_closure_Q),
      proper_flat_pullback_cover_structure a ψ ∧ dual_height_scaling_characterization φ₀ x₀ ∧ is_torsion_point W hR x' ∧ dual_nonzero_finite_weight φ₁ x₁ ∧ lattice_matrix_approximation φ₁ x₁ ∧ c ≠ 0 ∧
      (∀ s : ultrametric_data, s.v c * dual_supremum_level s φ₁ x₁ ≤ dual_supremum_level s φ₀ x₀ ^ 8) ∧
      ∀ σ : dual_algebraic_closure_Q →+* ℂ, (‖σ c‖₊ : ℝ≥0∞) ^ 2 * dual_min_weight σ φ₁ x₁ ≤ dual_min_weight σ φ₀ x₀ ^ 8

def choice_admissibility : Prop := ∀ (K : IntermediateField ℚ dual_algebraic_closure_Q) [NumberField K] (A : proper_integral_group_scheme K),
  (A.dim = 0 → A.is_abelian_variety ∧ Function.Surjective (algebraMap K A.function_field_adjoin)) ∧
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)), ∀ w ∉ S, A.galois_triviality_on_torsion w

end bounded_height_framework_2.gaussian_theta_transformations.Dual
