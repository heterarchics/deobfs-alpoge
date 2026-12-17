import Proofs.empty_module_placeholder_2

namespace abelian_variety_height_bounds

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev algebraic_closure_Q_abelian_variety_classification := AlgebraicClosure ℚ

abbrev intermediate_field_Q_abelian_variety_classification := IntermediateField ℚ algebraic_closure_Q_abelian_variety_classification

structure proper_integral_group_scheme (K : intermediate_field_Q_abelian_variety_classification) extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : intermediate_field_Q_abelian_variety_classification} {R S : Type} [CommRing R] [CommRing S] {g h m : ℕ}

noncomputable abbrev spec_map_of_ring_hom_abelian_variety_classification (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def pullback_section_to_ring {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace proper_integral_group_scheme

variable (A : proper_integral_group_scheme K)

abbrev pointed_stalk_hom (i : K →+* R) : Type := Over.mk (spec_map_of_ring_hom_abelian_variety_classification i) ⟶ A.X

noncomputable def topological_krull_dim_nat_ramification_uniformization : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def ramification_condition_ramification_uniformization (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : algebraic_closure_Q_abelian_variety_classification →+* PadicAlgCl p)
  (s : algebraic_closure_Q_abelian_variety_classification ≃ₐ[K] algebraic_closure_Q_abelian_variety_classification) (n : ℕ) (P : A.pointed_stalk_hom (algebraMap K algebraic_closure_Q_abelian_variety_classification)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → spec_map_of_ring_hom_abelian_variety_classification (s : algebraic_closure_Q_abelian_variety_classification →+* algebraic_closure_Q_abelian_variety_classification) ≫ P.left = P.left

def height_one_property [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop := ∃ G : Grp (Over _), IsProper G.X.hom ∧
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

def computable_ideal_bound_exists_computable_ideal_enumeration (t : ℕ → ℕ → ℕ) : Prop := ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K),
  {P : A.pointed_stalk_hom (RingHom.id K) | IsOfFinOrder P}.encard ≤ t A.topological_krull_dim_nat_ramification_uniformization (finrank ℚ K)

def noetherian_fiberwise_analysis (β : ℕ → ℕ) : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n (K : intermediate_field_Q_abelian_variety_classification) [NumberField K],
  finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → ∃ l : List (proper_integral_group_scheme K), l.length ≤ H n ∧
    ∀ A : proper_integral_group_scheme K, A.cover_structure (β n) n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev witness_data_type_abelian_variety_classification := List algebraic_closure_Q_abelian_variety_classification × List (List (algebraic_closure_Q_abelian_variety_classification × List ℕ))

def cone_lift_structure (x : witness_data_type_abelian_variety_classification) (A : proper_integral_group_scheme K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  A.cone_structure_probabilistic_independence_bounds x.1.get {y | ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def lattice_function_correctness (L : (algebraic_closure_Q_abelian_variety_classification × algebraic_closure_Q_abelian_variety_classification) × ℕ → List witness_data_type_abelian_variety_classification) (b : ℕ) : Prop := ∀ α (δ : 𝓞 ℚ⟮α⟯), finrank ℚ ℚ⟮α⟯ ≤ b →
  δ ≠ 0 → (∀ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), ∃ A : proper_integral_group_scheme ℚ⟮α⟯, A.cover_structure b δ ∧ cone_lift_structure x A) ∧
    ∀ A : proper_integral_group_scheme ℚ⟮α⟯, A.cover_structure b δ → ∃ x ∈ L ((α, (δ : ℚ⟮α⟯)), b), cone_lift_structure x A

def computable_add_mul_on_algebraic_closure [Primcodable algebraic_closure_Q_abelian_variety_classification] : Prop :=
  (Computable₂ fun a b : algebraic_closure_Q_abelian_variety_classification => a + b) ∧ Computable₂ fun a b : algebraic_closure_Q_abelian_variety_classification => a * b

def number_field_class (K : intermediate_field_Q_abelian_variety_classification) : Prop := (∃ α, ℚ⟮α⟯ = K) ∧ (∀ w : HeightOneSpectrum (𝓞 K), ∃ (p : ℕ) (_ : Fact p.Prime)
  (e : algebraic_closure_Q_abelian_variety_classification →+* PadicAlgCl p), ∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) ∧
    ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def is_good_module [NumberField K] (A : proper_integral_group_scheme K) : Prop := (∀ w, A.height_one_property w → A.ramification_condition_ramification_uniformization w) ∧
  {w | ¬ A.ramification_condition_ramification_uniformization w}.Finite ∧ (∀ σ, ∃ Λ, A.uniformization_condition σ Λ) ∧
    ∀ (B : proper_integral_group_scheme K) m o (Z : Set (Fin m → _)), A.cone_structure_probabilistic_independence_bounds o Z → B.cone_structure_probabilistic_independence_bounds o Z → Nonempty (A.toGrp ≅ B.toGrp)

def evaluation_continuity_factorization : Prop := (∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], number_field_class K ∧ ∀ A : proper_integral_group_scheme K, is_good_module A) ∧
  (∃ _ : Primcodable algebraic_closure_Q_abelian_variety_classification, computable_add_mul_on_algebraic_closure) ∧ ∀ g, (∀ Ω : symmetric_positive_definite_complex_matrix g, theta_series_with_characteristic Ω ≠ 0) ∧
    (∃ (K : intermediate_field_Q_abelian_variety_classification) (_ : NumberField K) (A : proper_integral_group_scheme K), A.topological_krull_dim_nat_ramification_uniformization = g ∧
      ∃ σ Λ Ω, A.uniformization_condition σ Λ ∧ is_quasi_polarizable_by Λ Ω 1) ∧ ∀ n : ℕ, n ≠ 0 → ∃ (K : intermediate_field_Q_abelian_variety_classification) (_ : NumberField K)
        (A : proper_integral_group_scheme K), A.topological_krull_dim_nat_ramification_uniformization = g ∧ {P : A.pointed_stalk_hom (RingHom.id K) | P ^ n = 1}.encard = (n ^ (2 * g) : ℕ)

open elimination_height_bounds in
def main_conjunction_statement : Prop := evaluation_continuity_factorization ∧ (height_bound_system → (∃ c, theta_algebraicity_bound_property c) ∧ (∃ t, computable_ideal_bound_exists_computable_ideal_enumeration t) ∧ ∀ b, noetherian_fiberwise_analysis fun _ => b) ∧
  (exists_computable_pair_relation_with_computability → (∃ c, Computable c ∧ theta_algebraicity_bound_property c) ∧ (∃ t, Computable₂ t ∧ computable_ideal_bound_exists_computable_ideal_enumeration t) ∧ noetherian_fiberwise_analysis id) ∧
  ∀ [Primcodable algebraic_closure_Q_abelian_variety_classification], computable_add_mul_on_algebraic_closure →
    (height_bound_system → ∃ L : ℕ → _, Computable₂ L ∧ ∀ b, ∃ c, ∀ E ≥ c, lattice_function_correctness (L E) b) ∧
      (exists_computable_pair_relation_with_computability → ∃ L, Computable L ∧ ∀ b, lattice_function_correctness L b)

end abelian_variety_height_bounds
