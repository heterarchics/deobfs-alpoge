import Proofs.locally_quasi_finite_norm
set_option autoImplicit false

noncomputable section
namespace theta_abelian_variety_heights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive bounded_height_framework_2.gaussian_theta_transformations bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds
open bounded_height_framework_2.gaussian_theta_transformations.proper_integral_group_scheme (evaluate_section)

abbrev intermediate_field_Q_abelian_variety_classification := IntermediateField ℚ (AlgebraicClosure ℚ)

variable {K : intermediate_field_Q_abelian_variety_classification} {A : proper_integral_group_scheme K} {m r : ℕ}

def divisibility_condition_construction_data {R : Type} [CommRing R] {i : K →+* R} (P : A.morphism_group i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U

structure cover_data_theta_abelian_variety_heights (A : proper_integral_group_scheme K) (m : ℕ) where
  U : Fin m → A.toOver.left.Opens
  s : ∀ j, Fin m → Γ(A.toOver.left, U j)
  cover : ⨆ j, U j = ⊤
  self : ∀ j, s j j = 1
  inf : ∀ i j, U j ⊓ U i = A.toOver.left.basicOpen (s j i)
  mul : ∀ (R : Type) [Field R] (e : K →+* R) (P : A.morphism_group e) i j k, divisibility_condition_construction_data P (U i) → divisibility_condition_construction_data P (U j) →
    evaluate_section (toMul P).left _ (s j k) = evaluate_section (toMul P).left _ (s j i) * evaluate_section (toMul P).left _ (s i k)
  inj : ∀ (R : Type) [Field R] (e : K →+* R) (P Q : A.morphism_group e) j, divisibility_condition_construction_data P (U j) → divisibility_condition_construction_data Q (U j) →
    (∀ i, evaluate_section (toMul P).left _ (s j i) = evaluate_section (toMul Q).left _ (s j i)) → P = Q

abbrev ratio_in_submodule (A : proper_integral_group_scheme K) : Type := A.morphism_group (RingHom.id K)

def module (S : Set (ratio_in_submodule A)) : AddSubgroup (ratio_in_submodule A) :=
  .closure {Q | ∃ P ∈ S, ∃ f : A.toOver ⟶ A.toOver, IsMonHom f ∧ Q = ofMul (toMul P ≫ f)}

def is_denominator (S : Set (ratio_in_submodule A)) : Prop :=
  ∃ n : ℕ, n ≠ 0 ∧ ∀ O : A.toOver.left.Opens, Nonempty O → ∃ Q, n • Q ∈ module S ∧ divisibility_condition_construction_data Q O

variable [NumberField K] (c : cover_data_theta_abelian_variety_heights A m)

def cover_data_theta_abelian_variety_heights.conductor_sum (P : ratio_in_submodule A) : ℝ :=
  (⨆ j, Height.logHeight fun i => evaluate_section (toMul P).left _ (c.s j i)) / finrank ℚ K

def cover_data_theta_abelian_variety_heights.callahan_height (P : ratio_in_submodule A) : ℝ := limUnder atTop fun n : ℕ => c.conductor_sum (n • P) / n ^ 2

def cover_data_theta_abelian_variety_heights.algebraic_elements_are_base (P : Fin r → ratio_in_submodule A) : ℝ :=
  (Matrix.of fun i j => (c.callahan_height (P i + P j) - c.callahan_height (P i) - c.callahan_height (P j)) / 2).det

def equiv_structure (A : proper_integral_group_scheme K) (H : ℝ) : Prop := 1 ≤ H ∧
  (∃ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ w ∉ S, A.galois_triviality_on_torsion w) ∧
    ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ H) ∧
  ∀ ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, ω.analytic_extension_into_cone →
    (base_change_transfer K A.function_field_adjoin fun L' K' _ _ _ _ _ => height_bound_condition_smooth_frame_approximation_height_bounds ω (integral_form_conductor_set L' (𝓞 L') (ω.canonical_kahler_generator L' K')) H) ∧
    ω.adjusted_height ≤ ((finrank ℚ K * H : ℝ) : EReal) ∧
    ∀ 𝒩 : smooth_model_structure A (𝓞 K), valuation_independence_main_theorems.locally_quasi_finite_condition 𝒩 ∨ IsProper 𝒩.hom →
      height_bound_condition_smooth_frame_approximation_height_bounds ω (𝒩.annihilator_set (ω.canonical_kahler_generator K A.function_field_adjoin)) H

def holds_free_lattice_evaluation (T : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {m : ℕ}, cover_data_theta_abelian_variety_heights A m → ℕ → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (m : ℕ) (c : cover_data_theta_abelian_variety_heights A m), T c (ack 32 (A.dim + finrank ℚ K))

def poly_bound_single_element_poly_main_theorems_and_height_properties_2 : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => A.dim ≠ 0 → ∀ P, is_denominator {P} → equiv_structure A (B * c.callahan_height P)

def poly_bound_threshold_element_poly_main_theorems_and_height_properties_2 : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => A.dim ≠ 0 → ∀ t, is_denominator {P | c.callahan_height P ≤ t} → equiv_structure A (B * t)

def exp_dominance_condition : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => (∀ P, ¬ IsOfFinAddOrder P → 1 ≤ B * c.callahan_height P) ∧
  ∀ (r T : ℕ) (Γ : AddSubgroup (ratio_in_submodule A)), Module.rank ℤ Γ ≤ r →
    {P ∈ Γ | c.callahan_height P ≤ T}.encard ≤ (B * ((B * T).sqrt + 1) ^ r : ℕ)

def poly_bound_linear_independence_poly_main_theorems_and_height_properties_2 : Prop := holds_free_lattice_evaluation fun {_ _ A _} c B => ∀ (r : ℕ) (P : Fin r → ratio_in_submodule A), LinearIndependent ℤ P →
  1 ≤ (B * r) ^ r * c.algebraic_elements_are_base P ∧ (A.dim ≠ 0 → is_denominator (Set.range P) → equiv_structure A ((B * r) ^ r * c.algebraic_elements_are_base P))

def bounded_log_height_finite : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (g : ℕ) (H : ℝ), ∃ l : List (proper_integral_group_scheme K),
  ∀ A : proper_integral_group_scheme K, A.dim = g → equiv_structure A H → ∃ A' ∈ l, ∃ f : A.toOver ≅ A'.toOver, IsMonHom f.hom

def evaluation_continuity_factorization : Prop := (holds_free_lattice_evaluation fun c _ => ∀ P, Tendsto (fun n : ℕ => c.conductor_sum (n • P) / n ^ 2) atTop (nhds (c.callahan_height P)) ∧
    ∀ Q, c.callahan_height (P + Q) + c.callahan_height (P - Q) = 2 * c.callahan_height P + 2 * c.callahan_height Q) ∧
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), (∃ m, Nonempty (cover_data_theta_abelian_variety_heights A m)) ∧
    ∃ ω : transcendence_basis_data_gaussian_theta_transformations K A.function_field_adjoin A.dim, ω.analytic_extension_into_cone

end theta_abelian_variety_heights
