import Proofs.proper_group_scheme_pullback

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Height Module Matrix Filter

variable {K : intermediate_field_Q_abelian_variety_classification} {g h m : ℕ}

namespace proper_integral_group_scheme

variable {A : proper_integral_group_scheme K}

abbrev number_field_p_adic_transfer (A : proper_integral_group_scheme K) : Type := A.pointed_stalk_hom (RingHom.id K)

def affine_cover_data_matrix_quadratic_forms.coordinate_condition (c : A.affine_cover_data_matrix_quadratic_forms m) (P : A.number_field_p_adic_transfer) (y : Fin m → K) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * pullback_section_to_ring P.left _ (c.ratio j i)

noncomputable def affine_cover_data_matrix_quadratic_forms.conductor_sum [NumberField K] (c : A.affine_cover_data_matrix_quadratic_forms m) (P : A.number_field_p_adic_transfer) : ℝ :=
  sInf {t | ∃ y, c.coordinate_condition P y ∧ t = logHeight y / finrank ℚ K}

def affine_cover_data_matrix_quadratic_forms.asymptotic_quadratic_growth [NumberField K] (c : A.affine_cover_data_matrix_quadratic_forms m) (P : A.number_field_p_adic_transfer) (q : ℝ) : Prop :=
  Tendsto (fun j : ℕ => (c.conductor_sum (P ^ j) + c.conductor_sum (P ^ j)⁻¹) / (2 * j ^ 2)) atTop (nhds q)

def IsDense (S : Set A.number_field_p_adic_transfer) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ Q ∈ S, ⊤ ≤ Q.left ⁻¹ᵁ O

def cyclic_subgroup_range (P : A.number_field_p_adic_transfer) : Set A.number_field_p_adic_transfer := .range fun j : ℤ => P ^ j

def rational_submodule_of_morphism (P : A.number_field_p_adic_transfer) : Set A.number_field_p_adic_transfer := .range fun f : A.toGrp ⟶ A.toGrp => P ≫ f.hom.hom

end proper_integral_group_scheme

open proper_integral_group_scheme

def lattice_intertwining (Λ : AddSubgroup (Fin g → ℂ)) (Ω : symmetric_positive_definite_complex_matrix h) (k : ℕ) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = k • 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) ∧ ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, Q *ᵥ z ∈ Λ

def universal_quantifier_over_fields (c : ℕ → ℕ → ℕ)
    (p : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K}, A.number_field_p_adic_transfer → ℝ → ℕ → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) m (X : A.affine_cover_data_matrix_quadratic_forms m) (P : A.number_field_p_adic_transfer) (q : ℝ),
    X.asymptotic_quadratic_growth P q → p P q (c A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K))

def torsion_or_size_bound (c : ℕ → ℕ → ℕ) : Prop := universal_quantifier_over_fields c fun P q C => (∃ n, 0 < n ∧ n ≤ C ∧ P ^ n = 1) ∨ 1 ≤ C * q

def dense_orbit_prime_bound (c : ℕ → ℕ → ℕ) : Prop := universal_quantifier_over_fields c fun {_ _ A} P q C => A.topological_krull_dim_nat_ramification_uniformization ≠ 0 → IsDense (rational_submodule_of_morphism P) →
  ∃ S : Finset _, (∀ w ∉ S, A.ramification_condition_ramification_uniformization w) ∧ 1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ C * q

def dense_orbit_lattice_cover (c : ℕ → ℕ → ℕ) : Prop := universal_quantifier_over_fields c fun {K _ A} P q C => A.topological_krull_dim_nat_ramification_uniformization ≠ 0 → IsDense (rational_submodule_of_morphism P) →
  ∀ σ Λ, A.uniformization_condition σ Λ → let H := C * (q + Real.log |(discr K : ℝ)|)
    (∃ Ω : symmetric_positive_definite_complex_matrix (8 * A.topological_krull_dim_nat_ramification_uniformization), is_polarizable_by Λ Ω ∧ theta_value_is_algebraic_multiple Ω C H) ∧ ∀ Ω, is_quasi_polarizable_by Λ Ω 1 → theta_value_is_algebraic_multiple Ω C H

def dense_orbit_intertwined_cover (c : ℕ → ℕ → ℕ) : Prop := universal_quantifier_over_fields c fun {_ _ A} P q C => A.topological_krull_dim_nat_ramification_uniformization ≠ 0 →
  IsDense (cyclic_subgroup_range P) → ∀ σ Λ, A.uniformization_condition σ Λ →
    ∃ h ≤ 8 * A.topological_krull_dim_nat_ramification_uniformization, ∃ (Ω : symmetric_positive_definite_complex_matrix h) (k : ℕ), 0 < k ∧ k ≤ C ∧ lattice_intertwining Λ Ω k ∧ theta_value_is_algebraic_multiple Ω C (C * q)

def local_solutions_and_height_equality : Prop := (∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), (∃ m, Nonempty (A.affine_cover_data_matrix_quadratic_forms m)) ∧
  ∀ P : A.number_field_p_adic_transfer, cyclic_subgroup_range P ⊆ rational_submodule_of_morphism P ∧ ∀ m (X : A.affine_cover_data_matrix_quadratic_forms m), (∃ y, X.coordinate_condition P y) ∧
    (∀ y, X.coordinate_condition P y → X.conductor_sum P = logHeight y / finrank ℚ K) ∧ ∃ q, X.asymptotic_quadratic_growth P q) ∧
  well_typed_multi_term_structure 1 fun A => ∃ P : A.number_field_p_adic_transfer, IsDense (cyclic_subgroup_range P)

end abelian_variety_computability
