import Proofs.laurent_coeff_admissibility
import Proofs.uniform_height_bound_2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def step_function_structure_matrix_step_filtration_foundations.over_of_apply (C : step_function_structure_matrix_step_filtration_foundations R g) {a : ℕ} (b : Fin a → R) : R⸨X⸩ := C.f a + ∑ h, b h • C.f h

def step_function_structure_matrix_step_filtration_foundations.transition_condition (C : step_function_structure_matrix_step_filtration_foundations R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : step_function_structure_matrix_step_filtration_foundations R g) : Prop :=
  (∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0) ∧ C'.valid_basis_conditions ∧ C'.cardinality_delta_norm_bounds = S ∧
    ∃ Φ, C.structure_sigma_decomposition_and_lattice C' 1 Φ ∧ Φ (C.over_of_apply b) = single (-(2 * g : ℕ) : ℤ) 1

def step_function_structure_matrix_step_filtration_foundations.valid_transition (C : step_function_structure_matrix_step_filtration_foundations R g) (S : Finset ℕ) (b : Fin (2 * g) → R) (C' : step_function_structure_matrix_step_filtration_foundations R g) : Prop :=
  C.transition_condition S b C' ∧ C'.sub_equiv_mapped_inductive ∧ IsUnit C'.wronskian_bracket

def step_function_structure_matrix_step_filtration_foundations.none_minus_sum_or_single (C : step_function_structure_matrix_step_filtration_foundations R g) (h : ℕ) : R := (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ))

def step_function_structure_matrix_step_filtration_foundations.covers_finite_family (C : step_function_structure_matrix_step_filtration_foundations R g) {ι : Type} (C' : ι → step_function_structure_matrix_step_filtration_foundations R g) : Prop := (∀ a, ∃ b, C.valid_transition (C' a).cardinality_delta_norm_bounds b (C' a)) ∧
  ∀ (L : Type) [Field L] (ρ : R →+* L) S b (D : step_function_structure_matrix_step_filtration_foundations L g), (C.map ρ).valid_transition S b D → ∃ a, D = (C' a).map ρ

def step_function_structure_matrix_step_filtration_foundations.integrally_closed_criterion_integral_covering_and_lifting (C : step_function_structure_matrix_step_filtration_foundations R g) {ι : Type} (δ : ι → R) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  (∃ l, ρ (δ l) ≠ 0) ↔ IsIntegrallyClosed (C.map ρ).ring

def unique_lift_property : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), 0 < g → IsUnit (small g : R) → C.valid_basis_conditions →
  (∀ S b C', C.transition_condition S b C' → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
    (∀ C'', C.transition_condition S b C'' → C'' = C') ∧ ∀ (R' : Type) [CommRing R'] (ρ : R →+* R'),
      (C.map ρ).transition_condition S (ρ ∘ b) (C'.map ρ)) ∧
  ∀ C' Φ, C'.valid_basis_conditions → C.structure_sigma_decomposition_and_lattice C' 1 Φ → C'.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → ∃ b, C.transition_condition C'.cardinality_delta_norm_bounds b C' ∧
    Φ (C.over_of_apply b) = single (-(2 * g : ℕ) : ℤ) 1

def polynomial_characterization_integral_covering_and_lifting : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g) (S : Finset ℕ), 0 < g →
  IsUnit (small g : R) → C.valid_basis_conditions → ∃ (P : Fin (4 * g) → MvPolynomial (Fin (2 * g)) R) (m : MvPolynomial (Fin (2 * g)) R),
    ∀ (R' : Type) [CommRing R'] [Nontrivial R'] (ρ : R →+* R') (b : Fin (2 * g) → R'),
      (∃ C', (C.map ρ).valid_transition S b C') ↔ IsUnit (m.eval₂ ρ b) ∧ ∀ i, (P i).eval₂ ρ b = 0

def jacobian_approximation : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g) (I : Ideal R) (b : Fin (2 * g) → R), 0 < g →
  IsUnit (small g : R) → C.valid_basis_conditions → C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 → I ≤ Ideal.jacobson ⊥ → (∀ h, b h ∈ I) →
  (∀ h : Fin (2 * g), h.1 ∈ C.cardinality_delta_norm_bounds → b h = 0) → ∃ C', C.transition_condition C.cardinality_delta_norm_bounds b C' ∧ (∀ j w, C'.c j w - C.c j w ∈ I) ∧
    ∀ h < 2 * g, (2 * g : ℕ) * (C'.none_minus_sum_or_single h - C.none_minus_sum_or_single h) - ∑ h', b h' * C.swap_properties C.top (single (2 * g + 1 : ℤ) 1 *
      C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h))) ∈ I ^ 2

def parameter_uniqueness_mod_sq : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C C' C'' : step_function_structure_matrix_step_filtration_foundations R g) (S : Finset ℕ) (I : Ideal R)
  (b b' : Fin (2 * g) → R), 0 < g → IsUnit (small g : R) → C.valid_basis_conditions → I ^ 2 = ⊥ → (∀ h, b h - b' h ∈ I) →
    C.valid_transition S b C' → C.valid_transition S b' C'' → b = b'

def rigidity_property : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), 0 < g → IsUnit (small g : R) → C.valid_basis_conditions →
  C.global_zeta_properties → IsUnit C.wronskian_bracket ∧ (∃ b C', C.valid_transition C.cardinality_delta_norm_bounds b C' ∧ C'.global_zeta_properties) ∧
    ∀ C' Φ, C.sub_equiv_mapped_inductive → C'.valid_basis_conditions → C'.sub_equiv_mapped_inductive → C'.cardinality_delta_norm_bounds = C.cardinality_delta_norm_bounds → C.structure_sigma_decomposition_and_lattice C' 1 Φ → C' = C ∧ Φ = AlgEquiv.refl

def automorphism_extension_field : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations K g) (μ : Kˣ), C.valid_basis_conditions →
  (∀ C' Φ Ψ, 0 < g → (small g : K) ≠ 0 → C.structure_sigma_decomposition_and_lattice C' μ Φ → C.structure_sigma_decomposition_and_lattice C' μ Ψ → Φ = Ψ) ∧
  (∀ Φ, graded_automorphism μ Φ → ∃ C' : step_function_structure_matrix_step_filtration_foundations K g, C'.valid_basis_conditions ∧ C'.global_zeta_properties ∧ C.structure_sigma_decomposition_and_lattice C' μ Φ) ∧ ∀ ι : C.ring →ₐ[K] K⸨X⸩,
    (∀ f, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = (μ : K) ^ f.1.order * f.1.leadingCoeff) →
      ∃ Φ, graded_automorphism μ Φ ∧ ∀ f, ι f = Φ f.1

def recursive_degree_bounds : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (g : ℕ)
  (C : step_function_structure_matrix_step_filtration_foundations O g), 0 < g → IsUnit (small g : O) → C.valid_basis_conditions → (C.map (residue O)).global_zeta_properties → ∃ b C', C.valid_transition C.cardinality_delta_norm_bounds b C'

def nonarchimedean_coefficient_bounds : Prop := ∀ (R K σ τ : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  [Finite σ] (P : τ → MvPolynomial σ R) (m : MvPolynomial σ R), (∀ b b' : σ → DualNumber K, (∀ i, (b i).fst = (b' i).fst) →
    IsUnit (MvPolynomial.aeval b m) → (∀ i, MvPolynomial.aeval b (P i) = 0 ∧ MvPolynomial.aeval b' (P i) = 0) → b = b') →
  ∃ (Z : Finset (σ → K)) (T : Finset K), (∀ b, b ∈ Z ↔ MvPolynomial.aeval b m ≠ 0 ∧ ∀ i, MvPolynomial.aeval b (P i) = 0) ∧
    ∀ R' : Subalgebra R K, (T : Set K) ⊆ R' → ∀ (L : Type) [Field L] (ρ : R' →+* L) (b : σ → L),
      m.eval₂ (ρ.comp (algebraMap R R')) b ≠ 0 → (∀ i, (P i).eval₂ (ρ.comp (algebraMap R R')) b = 0) →
        ∃ z : σ → R', (fun i => (z i : K)) ∈ Z ∧ b = ρ ∘ z

def finite_covering_descent : Prop := ∀ (R K : Type) [CommRing R] [Field K] [IsAlgClosed K] [Algebra R K] [FaithfulSMul R K]
  (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), 0 < g → IsUnit (small g : R) → C.valid_basis_conditions → ∃ T : Finset K, ∀ R' : Subalgebra R K,
    (T : Set K) ⊆ R' → ∃ (r : ℕ) (C' : Fin r → step_function_structure_matrix_step_filtration_foundations R' g), (C.map (algebraMap R R')).covers_finite_family C'

def dvr_completion_embedding_integral_covering_and_lifting : Prop := ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
  (∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (ρ : O →+* O'), Function.Injective ρ ∧
      (maximalIdeal O).map ρ = maximalIdeal O' ∧ Function.Surjective ((residue O').comp ρ)) ∧
  ∀ M : ℕ, ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (ρ : O →+* O'),
    Function.Injective ρ ∧ (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ (M + 1)

def auxiliary_polynomial_system_height_bound_transcendence : Prop := ∀ (O K : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations K g), 0 < g → C.valid_basis_conditions →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, leading_term_at_k j y ∧ bounded_support_step (algebraMap O K).range y) →
  (∀ h < 2 * g, ∃ a ≠ (0 : K), bounded_support_step (algebraMap O K).range (a • C.f h)) →
    ∃ D : step_function_structure_matrix_step_filtration_foundations O g, D.valid_basis_conditions ∧ (D.map (algebraMap O K)).ring = C.ring ∧ (D.map (residue O)).global_zeta_properties

def integral_covering_lifting : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations K g) (C' : ι → step_function_structure_matrix_step_filtration_foundations K g) (D : step_function_structure_matrix_step_filtration_foundations O g) (μ : Kˣ) (Φ : K⸨X⸩ ≃ₐ[K] K⸨X⸩), 0 < g →
  IsUnit (small g : O) → C.valid_basis_conditions → C.covers_finite_family C' → D.valid_basis_conditions → C.structure_sigma_decomposition_and_lattice (D.map (algebraMap O K)) μ Φ →
    ∃ (a : ι) (D' : step_function_structure_matrix_step_filtration_foundations O g) (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩), D'.valid_basis_conditions ∧ (C' a).scale_constraints μ (D'.map (algebraMap O K)) ∧
      D.structure_sigma_decomposition_and_lattice D' 1 Ψ ∧ (D'.map (residue O)).global_zeta_properties

def normal_form_local : Prop := ∀ (O : Type) [CommRing O] [IsLocalRing O] (g : ℕ) (D : step_function_structure_matrix_step_filtration_foundations O g), 0 < g → IsUnit (small g : O) →
  D.valid_basis_conditions → (D.map (residue O)).submodule_bound_def → ∃ (Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩) (y : ℕ → O⸨X⸩), graded_automorphism 1 Ψ ∧
    good_sequence_membership_in_subalgebra g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y ∧
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), bounded_support_step (maximalIdeal O) (y j - single (-(j : ℤ)) 1)

def integral_reduction_criterion : Prop := ∀ (O K ι : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations K g) (C' : ι → step_function_structure_matrix_step_filtration_foundations K g) (μ : Kˣ), 0 < g → IsUnit (small g : O) → C.valid_basis_conditions →
  C.covers_finite_family C' → (∃ a, ∀ p ∈ tail_index_range g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ (algebraMap O K).range) →
  (∀ a, ∃ p ∈ tail_index_range g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∉ algebraMap O K '' maximalIdeal O) →
    ∃ (a : ι) (D : step_function_structure_matrix_step_filtration_foundations O g), D.valid_basis_conditions ∧ (C' a).scale_constraints μ (D.map (algebraMap O K)) ∧ ¬ (D.map (residue O)).submodule_bound_def

def integrally_closed_curve_properties : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations K g), 0 < g → C.valid_basis_conditions →
  (C.submodule_bound_def → ¬ IsIntegrallyClosed C.ring) ∧ ((small g : K) ≠ 0 → C.sub_equiv_mapped_inductive → (∀ p ∈ tail_index_range g, C.c p.1 p.2 = 0) → C.submodule_bound_def) ∧
  (∀ C' μ Φ, C.structure_sigma_decomposition_and_lattice C' μ Φ → C.submodule_bound_def → C'.submodule_bound_def) ∧ ∀ (L : Type) [Field L] (ρ : K →+* L), C.submodule_bound_def → (C.map ρ).submodule_bound_def

def alg_hom_smoothness : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (g a b : ℕ) (C : step_function_structure_matrix_step_filtration_foundations L g) (y z : C.ring)
  (F : MvPolynomial (Fin 2) L), C.valid_basis_conditions → 0 < a → 0 < b → a.Coprime b → leading_term_at_k a y.1 → leading_term_at_k b z.1 →
  bivariate_vanishing_with_weighted_degree_bound a b y.1 z.1 F → (F.coeff 0 = 0 ↔ ∃ χ : C.ring →ₐ[L] L, χ y = 0 ∧ χ z = 0) ∧ ∀ χ : C.ring →ₐ[L] L,
    (MvPolynomial.eval ![χ y, χ z] (MvPolynomial.pderiv 1 F) ≠ 0 ↔
      (∀ χ' : C.ring →ₐ[L] L, χ' y = χ y → χ' z = χ z → χ' = χ) ∧
        RingHom.ker χ ≤ Ideal.span {y - algebraMap L _ (χ y)} ⊔ RingHom.ker χ ^ 2)

def ideal_integral_closure : Prop := ∀ g : ℕ, (∀ (L : Type) [Field L] [IsAlgClosed L] (C : step_function_structure_matrix_step_filtration_foundations L g), C.valid_basis_conditions →
    ((IsIntegrallyClosed C.ring ↔ ∀ χ : C.ring →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2) ∧ (∀ χ : C.ring →ₐ[L] L, ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2) ∧
    ∀ (a : ℕ) (y : C.ring), y ≠ 0 → y.1.order = -a → {χ : C.ring →ₐ[L] L | χ y = 0}.encard ≤ a)) ∧
  ∀ (R : Type) [CommRing R] (C : step_function_structure_matrix_step_filtration_foundations R g), C.valid_basis_conditions → Algebra.Smooth R C.ring →
    ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L), IsIntegrallyClosed (C.map ρ).ring

def existence_of_good_reduction_data : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (g : ℕ) (C : step_function_structure_matrix_step_filtration_foundations R g), 0 < g → IsUnit (small g : R) →
  C.valid_basis_conditions → ∃ (r : ℕ) (δ : Fin r → R), C.integrally_closed_criterion_integral_covering_and_lifting δ

def number_field_subalgebra_normalization : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  smooth_subalgebra_with_pole_count g A → ∃ (C : step_function_structure_matrix_step_filtration_foundations F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.valid_basis_conditions ∧ C.global_zeta_properties ∧ C.sub_equiv_mapped_inductive ∧ C.integrally_closed_criterion_integral_covering_and_lifting (fun _ : Unit => 1) ∧
    graded_automorphism 1 Φ ∧ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring ∧ ∀ w : NumberField.FinitePlace F, height_bounds_product_formula g A w.1 →
      ∃ (O : Subring F) (D : step_function_structure_matrix_step_filtration_foundations O g) (μ : Fˣ) (Ψ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), (∀ a, a ∈ O ↔ w a ≤ 1) ∧ D.valid_basis_conditions ∧
        D.integrally_closed_criterion_integral_covering_and_lifting (fun _ : Unit => 1) ∧ C.structure_sigma_decomposition_and_lattice (D.map O.subtype) μ Ψ

def bounded_coefficient_integral_point : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra F E] (g : ℕ) (A : Subalgebra F F⸨X⸩)
  (C : step_function_structure_matrix_step_filtration_foundations F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (D : step_function_structure_matrix_step_filtration_foundations E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ), C.valid_basis_conditions →
  graded_automorphism 1 Φ → A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring → D.valid_basis_conditions → (C.map (algebraMap F E)).structure_sigma_decomposition_and_lattice D 1 Ψ → μ ≠ 0 →
  (∀ j ∈ Set.Icc (2 * g) (4 * g), ∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) → ∃ ι : A →ₐ[F] E⸨X⸩, absolute_value_embedding_condition g v ι μ

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting
