import Mathlib

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev integral_log_derivative := AlgebraicClosure ℚ

abbrev intermediate_field_Q_abelian_variety_classification := IntermediateField ℚ integral_log_derivative

structure proper_integral_group_scheme (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : intermediate_field_Q_abelian_variety_classification} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev spec_map_of_ring_hom_abelian_variety_computability (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def gen_element_of_index_schanuel_main_existence {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace proper_integral_group_scheme

abbrev pointed_stalk_hom {F : Type} [Field F] (A : proper_integral_group_scheme F) (i : F →+* R) : Type :=
  Over.mk (spec_map_of_ring_hom_abelian_variety_computability i) ⟶ A.X

variable (A : proper_integral_group_scheme K)

noncomputable def topological_krull_dim_nat_ramification_uniformization : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def nonarchimedean_absolute_value_condition [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ G : Grp (Over _), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (A.toGrp ≅
      (Over.pullback (spec_map_of_ring_hom_abelian_variety_computability (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def valuation_compatibility_condition_arithmetic_geometry_torsors_and_heights (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : integral_log_derivative →+* PadicAlgCl p)
  (s : integral_log_derivative ≃ₐ[K] integral_log_derivative) (n : ℕ) (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) →
    (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → spec_map_of_ring_hom_abelian_variety_computability (s : integral_log_derivative →+* integral_log_derivative) ≫ P.left = P.left

def cover_condition [NumberField K] (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.topological_krull_dim_nat_ramification_uniformization ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.nonarchimedean_absolute_value_condition w

structure chart_data_matrix_quadratic_forms (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  chosen_section_at_j_is_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    gen_element_of_index_schanuel_main_existence P _ (ratio j k) = gen_element_of_index_schanuel_main_existence P _ (ratio j i) * gen_element_of_index_schanuel_main_existence P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.pointed_stalk_hom e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → gen_element_of_index_schanuel_main_existence P.left (domain j) s = p.eval₂ e fun i =>
      gen_element_of_index_schanuel_main_existence P.left _ (ratio j i)

def chart_data_matrix_quadratic_forms.unit_ratio_condition {A : proper_integral_group_scheme K} (c : A.chart_data_matrix_quadratic_forms m)
    (P : A.pointed_stalk_hom (algebraMap K integral_log_derivative))
    (y : Fin m → integral_log_derivative) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i)

def cone_structure_probabilistic_independence_bounds (o : Fin m → integral_log_derivative) (Z : Set (Fin m → integral_log_derivative)) : Prop :=
  ∃ c : A.chart_data_matrix_quadratic_forms m, c.unit_ratio_condition 1 o ∧ ∀ y, (∃ P, c.unit_ratio_condition P y) ↔ y ≠ 0 ∧ y ∈ Z

def complex_analytic_torsor_condition (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.topological_krull_dim_nat_ramification_uniformization → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.pointed_stalk_hom σ)) (U : _) (t : Fin A.topological_krull_dim_nat_ramification_uniformization → Γ(A.X.left, U)), u.ker = Λ ∧
    Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => gen_element_of_index_schanuel_main_existence (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => gen_element_of_index_schanuel_main_existence (u z).toMul.left U (t i))
      (ContinuousLinearMap.id ℂ _) 0

end proper_integral_group_scheme

def height_bound_siegel_lemma (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def lattice_from_matrix_cols (Ω : height_bound_siegel_lemma g) : Set (Fin g → ℂ) :=
  .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def lattice_bijection_property (Λ : AddSubgroup (Fin g → ℂ)) (Ω : height_bound_siegel_lemma h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ lattice_from_matrix_cols Ω) ∧ ∀ z ∈ lattice_from_matrix_cols Ω,
    Q *ᵥ z ∈ Λ

def scaled_lattice_containment (Λ : AddSubgroup (Fin g → ℂ)) (Ω : height_bound_siegel_lemma g) (k : ℕ) : Prop :=
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ lattice_from_matrix_cols Ω) ∧ ∀ z ∈ lattice_from_matrix_cols Ω, k • N *ᵥ z ∈ Λ

noncomputable def theta_series_with_characteristic (Ω : height_bound_siegel_lemma g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def bounded_number_field_point (Ω : height_bound_siegel_lemma g) (D : ℕ) (H : ℝ) : Prop :=
  ∃ (L : intermediate_field_Q_abelian_variety_classification) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), theta_series_with_characteristic Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def diophantine_height_bounds (c : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.nonarchimedean_absolute_value_condition w) → A.complex_analytic_torsor_condition σ Λ → k ≠ 0 → let D := c (A.topological_krull_dim_nat_ramification_uniformization, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : height_bound_siegel_lemma (8 * A.topological_krull_dim_nat_ramification_uniformization), lattice_bijection_property Λ Ω ∧ bounded_number_field_point Ω D H) ∧ ∀ Ω, scaled_lattice_containment Λ Ω k →
      bounded_number_field_point Ω D H

def finite_torsion_bound (t : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (F : Type) [Field F] [NumberField F] (A : proper_integral_group_scheme F),
  topologicalKrullDim A.X.left ≤ g → finrank ℚ F ≤ d →
    {P : A.pointed_stalk_hom (RingHom.id F) | IsOfFinOrder P}.encard ≤ t g d

def noetherian_fiberwise_analysis (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ b n (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
  ∃ l : List (proper_integral_group_scheme K), l.length ≤ H b n ∧
    ∀ A : proper_integral_group_scheme K, A.cover_condition b n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev signed_nat_list (X : Type) := List X × List (List (X × List ℕ))

def compatibility_condition_algebraic_height_bounds_5 {X : Type} (v : X → integral_log_derivative) (x : signed_nat_list X) (A : proper_integral_group_scheme K) : Prop :=
  A.cone_structure_probabilistic_independence_bounds (x.1.map v).get
  {y | ∀ Q ∈ x.2, (Q.map fun t => v t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def basis_multiplication_table (β : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, β i * β j = ∑ k, T i k j • β k

abbrev solution_set_type_abelian_variety_computability_3 :=
  ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (signed_nat_list (Fin n → ℚ))

def computable_solution_set_abelian_variety_computability_3 (Φ : solution_set_type_abelian_variety_computability_3) : Prop :=
  ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (signed_nat_list (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def solution_completeness (Φ : solution_set_type_abelian_variety_computability_3) (Q : ∀ {X : Type}, (X → Prop) → Prop) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, basis_multiplication_table β T → δ ≠ 0 →
    (∀ x ∈ Φ T (β.equivFun δ) b, ∃ A : proper_integral_group_scheme K, A.cover_condition b δ ∧
      compatibility_condition_algebraic_height_bounds_5 (β.equivFun.symm ·) x A) ∧
      ∀ A : proper_integral_group_scheme K, A.cover_condition b δ → Q fun x => x ∈ Φ T (β.equivFun δ) b ∧
        compatibility_condition_algebraic_height_bounds_5 (β.equivFun.symm ·) x A

def number_field_class (K : intermediate_field_Q_abelian_variety_classification) : Prop := (∃ n β T, basis_multiplication_table (K := K) (n := n) β T) ∧
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def good_abelian_extension [NumberField K] (A : proper_integral_group_scheme K) : Prop :=
  topologicalKrullDim A.X.left = A.topological_krull_dim_nat_ramification_uniformization ∧
  (∀ w, A.nonarchimedean_absolute_value_condition w ↔ A.valuation_compatibility_condition_arithmetic_geometry_torsors_and_heights w) ∧ {w | ¬ A.nonarchimedean_absolute_value_condition w}.Finite ∧ (∀ σ, ∃ Λ, A.complex_analytic_torsor_condition σ Λ) ∧
    ∀ B : proper_integral_group_scheme K, (∀ m o (Z : Set (Fin m → _)), A.cone_structure_probabilistic_independence_bounds o Z →
      (B.cone_structure_probabilistic_independence_bounds o Z ↔ Nonempty (A.toGrp ≅ B.toGrp))) ∧
      ∀ b δ, (A.toGrp ≅ B.toGrp) → A.cover_condition b δ → B.cover_condition b δ

def well_typed_multi_term_structure (g : ℕ) (P : ∀ {K : intermediate_field_Q_abelian_variety_classification} [NumberField K], proper_integral_group_scheme K → Prop) : Prop :=
  ∃ (K : intermediate_field_Q_abelian_variety_classification) (_ : NumberField K) (A : proper_integral_group_scheme K), A.topological_krull_dim_nat_ramification_uniformization = g ∧ P A

def evaluation_continuity_factorization : Prop :=
  (∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], number_field_class K ∧ ∀ A : proper_integral_group_scheme K, good_abelian_extension A) ∧
  (∀ (F : Type) [Field F] (A : proper_integral_group_scheme F), ∃ g : ℕ, topologicalKrullDim A.X.left = g) ∧
  ∀ g, (∀ Ω : height_bound_siegel_lemma g, theta_series_with_characteristic Ω ≠ 0) ∧ (well_typed_multi_term_structure g fun A => ∃ σ Λ Ω, A.complex_analytic_torsor_condition σ Λ ∧
    scaled_lattice_containment Λ Ω 1) ∧
    (well_typed_multi_term_structure (g + 1) fun A => ∃ w, ¬ A.nonarchimedean_absolute_value_condition w) ∧
      ∀ n : ℕ, n ≠ 0 → well_typed_multi_term_structure g fun A => {P : A.pointed_stalk_hom (RingHom.id _) | P ^ n = 1}.encard =
        (n ^ (2 * g) : ℕ)

end abelian_variety_computability
