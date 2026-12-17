import Mathlib

namespace abelian_variety_classification

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev algebraic_closure_Q_abelian_variety_classification := AlgebraicClosure ℚ

abbrev intermediate_field_Q_abelian_variety_classification := IntermediateField ℚ algebraic_closure_Q_abelian_variety_classification

structure proper_integral_group_scheme (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : intermediate_field_Q_abelian_variety_classification} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev spec_map_of_ring_hom_abelian_variety_classification (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def pullback_section_to_ring {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace proper_integral_group_scheme

abbrev pointed_stalk_hom {F : Type} [Field F] (A : proper_integral_group_scheme F) (i : F →+* R) : Type := Over.mk (spec_map_of_ring_hom_abelian_variety_classification i) ⟶ A.X

variable (A : proper_integral_group_scheme K)

noncomputable def topological_krull_dim_nat_ramification_uniformization : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def ramification_condition_ramification_uniformization (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : algebraic_closure_Q_abelian_variety_classification →+* PadicAlgCl p)
  (s : algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification) (n : ℕ) (P : A.pointed_stalk_hom (algebraMap K algebraic_closure_Q_abelian_variety_classification)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → spec_map_of_ring_hom_abelian_variety_classification (s : algebraic_closure_Q_abelian_variety_classification →+* algebraic_closure_Q_abelian_variety_classification) ≫ P.left = P.left

def height_one_property [NumberField K] (P : MorphismProperty Scheme) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ G : Grp (Over _), P G.X.hom ∧
    Nonempty (A.toGrp ≅ (Over.pullback (spec_map_of_ring_hom_abelian_variety_classification (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def cover_structure (b : ℕ) (δ : 𝓞 K) : Prop := A.topological_krull_dim_nat_ramification_uniformization ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.ramification_condition_ramification_uniformization w

structure affine_cover_data_matrix_quadratic_forms (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  chosen_section_at_j_is_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
    pullback_section_to_ring P _ (ratio j k) = pullback_section_to_ring P _ (ratio j i) * pullback_section_to_ring P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.pointed_stalk_hom e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → pullback_section_to_ring P.left (domain j) s = p.eval₂ e fun i => pullback_section_to_ring P.left _ (ratio j i)

def affine_cover_data_matrix_quadratic_forms.integral_point_ratio_condition {A : proper_integral_group_scheme K} (c : A.affine_cover_data_matrix_quadratic_forms m) (P : A.pointed_stalk_hom (algebraMap K algebraic_closure_Q_abelian_variety_classification))
    (y : Fin m → algebraic_closure_Q_abelian_variety_classification) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * pullback_section_to_ring P.left _ (c.ratio j i)

def cone_structure_probabilistic_independence_bounds (o : Fin m → algebraic_closure_Q_abelian_variety_classification) (Z : Set (Fin m → algebraic_closure_Q_abelian_variety_classification)) : Prop :=
  ∃ c : A.affine_cover_data_matrix_quadratic_forms m, c.integral_point_ratio_condition 1 o ∧ ∀ y, (∃ P, c.integral_point_ratio_condition P y) ↔ y ≠ 0 ∧ y ∈ Z

def uniformization_condition (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.topological_krull_dim_nat_ramification_uniformization → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.pointed_stalk_hom σ)) (U : _) (t : Fin A.topological_krull_dim_nat_ramification_uniformization → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => pullback_section_to_ring (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => pullback_section_to_ring (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end proper_integral_group_scheme

def symmetric_positive_definite_complex_matrix (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def lattice_from_period_matrix_abelian_variety_classification (Ω : symmetric_positive_definite_complex_matrix g) : Set (Fin g → ℂ) := .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def is_polarizable_by (Λ : AddSubgroup (Fin g → ℂ)) (Ω : symmetric_positive_definite_complex_matrix h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) ∧ ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, Q *ᵥ z ∈ Λ

def is_quasi_polarizable_by (Λ : AddSubgroup (Fin g → ℂ)) (Ω : symmetric_positive_definite_complex_matrix g) (k : ℕ) : Prop := ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ lattice_from_period_matrix_abelian_variety_classification Ω) ∧ ∀ z ∈ lattice_from_period_matrix_abelian_variety_classification Ω, k • N *ᵥ z ∈ Λ

noncomputable def theta_series_with_characteristic (Ω : symmetric_positive_definite_complex_matrix g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def theta_value_is_algebraic_multiple (Ω : symmetric_positive_definite_complex_matrix g) (D : ℕ) (H : ℝ) : Prop := ∃ (L : intermediate_field_Q_abelian_variety_classification) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), theta_series_with_characteristic Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def theta_algebraicity_bound_property (c : ℕ × ℕ × ℕ → ℕ) : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.ramification_condition_ramification_uniformization w) → A.uniformization_condition σ Λ → k ≠ 0 → let D := c (A.topological_krull_dim_nat_ramification_uniformization, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : symmetric_positive_definite_complex_matrix (8 * A.topological_krull_dim_nat_ramification_uniformization), is_polarizable_by Λ Ω ∧ theta_value_is_algebraic_multiple Ω D H) ∧ ∀ Ω, is_quasi_polarizable_by Λ Ω k → theta_value_is_algebraic_multiple Ω D H

def computable_ideal_bound_exists_computable_ideal_enumeration (t : ℕ → ℕ → ℕ) : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [NumberField F] (A : proper_integral_group_scheme F),
  topologicalKrullDim A.X.left ≤ g → finrank ℚ F ≤ d → {P : A.pointed_stalk_hom (RingHom.id F) | IsOfFinOrder P}.encard ≤ t g d

def noetherian_fiberwise_analysis (H : ℕ → ℕ → ℕ) : Prop := ∀ b n (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
  ∃ l : List (proper_integral_group_scheme K), l.length ≤ H b n ∧
    ∀ A : proper_integral_group_scheme K, A.cover_structure b n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev witness_data_type_abelian_variety_classification (X : Type) := List X × List (List (X × List ℕ))

def cone_lift_structure {X : Type} (v : X → algebraic_closure_Q_abelian_variety_classification) (x : witness_data_type_abelian_variety_classification X) (A : proper_integral_group_scheme K) : Prop := A.cone_structure_probabilistic_independence_bounds (x.1.map v).get
  {y | ∀ Q ∈ x.2, (Q.map fun t => v t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def basis_multiplication_table (β : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, β i * β j = ∑ k, T i k j • β k

def fiber_partition_property (Φ : ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Part (Finset (witness_data_type_abelian_variety_classification (Fin n → ℚ)))) : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, basis_multiplication_table β T → δ ≠ 0 → ∃ out ∈ Φ T (β.equivFun δ) b,
    (∀ x ∈ out, ∃ A : proper_integral_group_scheme K, cone_lift_structure (β.equivFun.symm ·) x A) ∧
      ∀ A : proper_integral_group_scheme K, A.cover_structure b δ ↔ ∃ x ∈ out, cone_lift_structure (β.equivFun.symm ·) x A

def number_field_class (K : intermediate_field_Q_abelian_variety_classification) : Prop := (∃ n β T, basis_multiplication_table (K := K) (n := n) β T) ∧
  (∀ w : HeightOneSpectrum (𝓞 K), ∃ (p : ℕ) (_ : Fact p.Prime) (e : algebraic_closure_Q_abelian_variety_classification →+* PadicAlgCl p),
    ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) ∧
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def is_good_module [NumberField K] (A : proper_integral_group_scheme K) : Prop := (∀ w, A.height_one_property @IsProper w → A.ramification_condition_ramification_uniformization w) ∧
  {w | ¬ A.ramification_condition_ramification_uniformization w}.Finite ∧ (∀ σ, ∃ Λ, A.uniformization_condition σ Λ) ∧ ∀ B : proper_integral_group_scheme K,
    (∀ m o (Z : Set (Fin m → _)), A.cone_structure_probabilistic_independence_bounds o Z → B.cone_structure_probabilistic_independence_bounds o Z → Nonempty (A.toGrp ≅ B.toGrp)) ∧
      ∀ b δ, (A.toGrp ≅ B.toGrp) → A.cover_structure b δ → B.cover_structure b δ

def well_typed_multi_term_structure (g : ℕ) (P : ∀ {K : intermediate_field_Q_abelian_variety_classification}, proper_integral_group_scheme K → Prop) : Prop :=
  ∃ (K : intermediate_field_Q_abelian_variety_classification) (_ : NumberField K) (A : proper_integral_group_scheme K), A.topological_krull_dim_nat_ramification_uniformization = g ∧ P A

def evaluation_continuity_factorization : Prop := (∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], number_field_class K ∧ ∀ A : proper_integral_group_scheme K, is_good_module A) ∧
  ∀ g, (∀ Ω : symmetric_positive_definite_complex_matrix g, theta_series_with_characteristic Ω ≠ 0) ∧ (well_typed_multi_term_structure g fun A => ∃ σ Λ Ω, A.uniformization_condition σ Λ ∧ is_quasi_polarizable_by Λ Ω 1) ∧
    (well_typed_multi_term_structure (g + 1) fun A => ∃ w, ¬ A.ramification_condition_ramification_uniformization w) ∧
      ∀ n : ℕ, n ≠ 0 → well_typed_multi_term_structure g fun A => {P : A.pointed_stalk_hom (RingHom.id _) | P ^ n = 1}.encard = (n ^ (2 * g) : ℕ)

def reduction_smoothness_property (r : ℕ) : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) w, (r : 𝓞 K) ∉ w.asIdeal →
  A.ramification_condition_ramification_uniformization w → A.height_one_property (@IsProper ⊓ @Smooth) w

def pairwise_disjoint_classification (L : (algebraic_closure_Q_abelian_variety_classification × algebraic_closure_Q_abelian_variety_classification) × ℕ → List (witness_data_type_abelian_variety_classification algebraic_closure_Q_abelian_variety_classification)) (b : ℕ) : Prop := ∀ α (δ : 𝓞 ℚ⟮α⟯),
  finrank ℚ ℚ⟮α⟯ ≤ b → δ ≠ 0 → (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : proper_integral_group_scheme ℚ⟮α⟯, cone_lift_structure id x A) ∧
    (∀ A : proper_integral_group_scheme ℚ⟮α⟯, A.cover_structure b δ ↔ ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), cone_lift_structure id x A) ∧
      (L ((α, (δ : ℚ⟮α⟯)), b)).Pairwise fun x y => ∀ A : proper_integral_group_scheme ℚ⟮α⟯, cone_lift_structure id x A → ¬ cone_lift_structure id y A

end abelian_variety_classification
