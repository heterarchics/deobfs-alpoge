import Proofs.empty_module_placeholder_2

namespace computable_enumeration_number_fields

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

def bounded_rank_property (b n : ℕ) : Prop := A.topological_krull_dim_nat_ramification_uniformization ≤ b ∧ ∀ w, (n.factorial : 𝓞 K) ∉ w.asIdeal → A.ramification_condition_ramification_uniformization w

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

def choice_admissibility (b n : ℕ) (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] : Prop := finrank ℚ K ≤ min b n ∧ (discr K).natAbs ≤ n

def bounded_height_and_integer_relation [NumberField K] (H : ℕ) (L : List (List ℤ)) (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ L, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

variable (β : ℕ → ℕ)

def spec_map_vanishing : Prop := ∃ (H : ℕ → ℕ) (L : ℕ → List (List ℤ)), Computable H ∧ Computable L ∧
  ∀ n (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), choice_admissibility (β n) n K → A.bounded_rank_property (β n) n →
    ∃ m ≤ H n, ∃ d ≤ H n, ∃ (o : Fin m → K) (F : Set ((Fin d → Fin m) → K)), (∀ i, bounded_height_and_integer_relation (H n) (L n) (o i)) ∧
      (∀ Q ∈ F, ∀ t, bounded_height_and_integer_relation (H n) (L n) (Q t)) ∧ A.cone_structure_probabilistic_independence_bounds (o ·) {y | ∀ Q ∈ F, ∑ t, Q t * ∏ j, y (t j) = 0}

def noetherian_fiberwise_analysis : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n (K : intermediate_field_Q_abelian_variety_classification) [NumberField K], choice_admissibility (β n) n K →
  ∃ l : List (proper_integral_group_scheme K), l.length ≤ H n ∧ ∀ A : proper_integral_group_scheme K, A.bounded_rank_property (β n) n →
    ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

def bounded_factorial_witness_existence : Prop := ∃ H : ℕ → ℕ, Computable H ∧
  ∀ n (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K) σ Λ, choice_admissibility (β n) n K → A.bounded_rank_property (β n) n →
    A.uniformization_condition σ Λ → ∃ Ω, is_quasi_polarizable_by Λ Ω (H n).factorial ∧ theta_value_is_algebraic_multiple Ω (H n) (H n)

def evaluation_continuity_factorization : Prop := (∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (A : proper_integral_group_scheme K), (∀ w, A.height_one_property w → A.ramification_condition_ramification_uniformization w) ∧
  {w | ¬ A.ramification_condition_ramification_uniformization w}.Finite ∧ (∀ σ, ∃ Λ, A.uniformization_condition σ Λ) ∧
    ∀ (B : proper_integral_group_scheme K) m o (Z : Set (Fin m → _)), A.cone_structure_probabilistic_independence_bounds o Z → B.cone_structure_probabilistic_independence_bounds o Z → Nonempty (A.toGrp ≅ B.toGrp)) ∧
  ∀ g, ∃ (K : intermediate_field_Q_abelian_variety_classification) (_ : NumberField K) (A : proper_integral_group_scheme K), A.topological_krull_dim_nat_ramification_uniformization = g ∧
    ∃ σ Λ Ω, A.uniformization_condition σ Λ ∧ is_quasi_polarizable_by Λ Ω 1

def main_conjunction_statement : Prop := evaluation_continuity_factorization ∧
  (elimination_height_bounds.height_bound_system → (∃ c, theta_algebraicity_bound_property c) ∧ ∀ b, spec_map_vanishing (fun _ => b) ∧ noetherian_fiberwise_analysis (fun _ => b) ∧ bounded_factorial_witness_existence fun _ => b) ∧
  (elimination_height_bounds.exists_computable_pair_relation_with_computability → (∃ c, Computable c ∧ theta_algebraicity_bound_property c) ∧ spec_map_vanishing id ∧ noetherian_fiberwise_analysis id ∧ bounded_factorial_witness_existence id)

def cone_lift_structure (x : List algebraic_closure_Q_abelian_variety_classification × List (List (algebraic_closure_Q_abelian_variety_classification × List ℕ))) (A : proper_integral_group_scheme K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
    A.cone_structure_probabilistic_independence_bounds x.1.get {y | ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def lattice_function_correctness [Primcodable algebraic_closure_Q_abelian_variety_classification] : Prop := ∃ L : algebraic_closure_Q_abelian_variety_classification × ℕ → List _, Computable L ∧
  ∀ α n [NumberField ℚ⟮α⟯], 2 ≤ n → choice_admissibility (β n) n ℚ⟮α⟯ →
    (∀ x ∈ L (α, n), ∃ A : proper_integral_group_scheme ℚ⟮α⟯, A.bounded_rank_property (β n) n ∧ cone_lift_structure x A) ∧
      ∀ A : proper_integral_group_scheme ℚ⟮α⟯, A.bounded_rank_property (β n) n → ∃ x ∈ L (α, n), cone_lift_structure x A

def computable_add_mul_on_algebraic_closure [Primcodable algebraic_closure_Q_abelian_variety_classification] : Prop :=
  (Computable₂ fun a b : algebraic_closure_Q_abelian_variety_classification => a + b) ∧ Computable₂ fun a b : algebraic_closure_Q_abelian_variety_classification => a * b

def main_computability_assumption : Prop := (∃ _ : Primcodable algebraic_closure_Q_abelian_variety_classification, computable_add_mul_on_algebraic_closure) ∧ ∀ [Primcodable algebraic_closure_Q_abelian_variety_classification],
  computable_add_mul_on_algebraic_closure → (elimination_height_bounds.height_bound_system → ∀ b, lattice_function_correctness fun _ => b) ∧ (elimination_height_bounds.exists_computable_pair_relation_with_computability → lattice_function_correctness id)

end computable_enumeration_number_fields
