import Proofs.abelian_variety_torsors
import Proofs.homogeneous_derivation_gluing

namespace abelian_variety_computability

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module IsDedekindDomain valuation_height_bounds_4.derivation_height_main

structure torque_structure (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  comm : IsCommMonObj X
  base : proper_integral_group_scheme K
  proj : toGrp ⟶ base.toGrp
  t : ℕ
  normalized_weyl_element : ∀ {R : Type} [CommRing R] (i : K →+* R), (Fin t → Rˣ) →* (Over.mk (spec_map_of_ring_hom_abelian_variety_computability i) ⟶ X)
  torque_action : ∀ {R S : Type} [CommRing R] [CommRing S] (i : K →+* R) (f : R →+* S) (u : Fin t → Rˣ),
    (normalized_weyl_element (f.comp i) fun j => Units.map (f : R →* S) (u j)).left = spec_map_of_ring_hom_abelian_variety_computability f ≫ (normalized_weyl_element i u).left
  injective_weyl_element : ∀ {R : Type} [CommRing R] (i : K →+* R), Function.Injective (normalized_weyl_element i)
  exact : ∀ {R : Type} [CommRing R] (i : K →+* R) (P : Over.mk (spec_map_of_ring_hom_abelian_variety_computability i) ⟶ X),
    P ≫ proj.hom.hom = 1 ↔ ∃ u, normalized_weyl_element i u = P
  pullback_subscheme_morphism_exists : ∀ x : base.X.left, ∃ (U : base.X.left.Opens) (s : (U : Scheme) ⟶ X.left),
    x ∈ U ∧ s ≫ proj.hom.hom.left = U.ι

namespace torque_structure

variable {K : intermediate_field_Q_abelian_variety_classification} (G : torque_structure K) {m : ℕ}

abbrev pointed_stalk_hom : Type := Over.mk (spec_map_of_ring_hom_abelian_variety_computability (algebraMap K integral_log_derivative)) ⟶ G.X

structure chart_data_matrix_quadratic_forms (m : ℕ) where
  chart_covering_bijection : Fin m → Prop
  domain : {j // chart_covering_bijection j} → G.X.left.Opens
  ratio : ∀ j, Fin m → Γ(G.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  chosen_section_at_j_is_one : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = G.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ G.X.left) i j l, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j → gen_element_of_index_schanuel_main_existence P _ (ratio j l) = gen_element_of_index_schanuel_main_existence P _ (ratio j i) * gen_element_of_index_schanuel_main_existence P _ (ratio i l)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R)
    (P : Over.mk (spec_map_of_ring_hom_abelian_variety_computability e) ⟶ G.X), ⊤ ≤ P.left ⁻¹ᵁ domain j →
      gen_element_of_index_schanuel_main_existence P.left (domain j) s = p.eval₂ e fun i => gen_element_of_index_schanuel_main_existence P.left _ (ratio j i)

def chart_data_matrix_quadratic_forms.unit_ratio_condition {G : torque_structure K} (c : G.chart_data_matrix_quadratic_forms m) (P : G.pointed_stalk_hom) (y : Fin m → integral_log_derivative) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * gen_element_of_index_schanuel_main_existence P.left _ (c.ratio j i)

noncomputable def chart_data_matrix_quadratic_forms.chart_height {G : torque_structure K} (c : G.chart_data_matrix_quadratic_forms m) {F : Type} [Field F] [NumberField F]
    (z : Fin m → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, c.chart_covering_bijection o → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def diophantine_approximation_statement_diophantine_geometry_main_2 : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (G : torque_structure K), ∃ (r n : ℕ) (c : G.chart_data_matrix_quadratic_forms (r + 1))
    (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (ω : gluing_data_structure_derivation_height_main ρ) (H : ω.group_structure_data)
    (e : Additive G.pointed_stalk_hom ≃+ H.pointed_stalk_hom integral_log_derivative), aeval_scaling_coefficients ρ ∧ ω.derivation_vanishing_property_good_points_derivations ∧ ω.ring_like_structure_on_relation ∧
      (∀ o, ω.Λ o = ∅ ↔ c.chart_covering_bijection o) ∧ (∀ P y, (e (.ofMul P)).compatibility_condition_extension_data_boundedness y ↔ c.unit_ratio_condition P y) ∧
      ∀ X : Set G.X.left, IsClosed X → ∃ (n' : ℕ) (σ : Fin n' → MvPolynomial (Fin (r + 1)) K), aeval_scaling_coefficients σ ∧
        ∀ P : G.pointed_stalk_hom, Set.range P.left ⊆ X ↔ (e (.ofMul P)).is_pull_family σ

def height_bound_statement_diophantine_geometry_main_2 : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (G : torque_structure K), ∃ (m : ℕ) (c : G.chart_data_matrix_quadratic_forms m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (A : ℝ) (B : ℕ → ℝ), ∀ (F : intermediate_field_Q_abelian_variety_classification) [NumberField F], K ≤ F →
      ∀ (P : G.pointed_stalk_hom) (z : Fin m → F), c.unit_ratio_condition P (fun l => z l) → Set.range P.left ⊆ X →
        (∃ H : Subgroup G.pointed_stalk_hom, Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ A * c.chart_height z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def trivially_true_predicate : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) [NumberField K] (G : torque_structure K) (X : Set G.X.left), IsClosed X →
    ∀ Γ : Subgroup G.pointed_stalk_hom, Γ.FG → ∃ s : Finset (G.pointed_stalk_hom × Subgroup G.pointed_stalk_hom),
      ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def split_torus_universal : Prop :=
  ∀ (K : intermediate_field_Q_abelian_variety_classification) (A : proper_integral_group_scheme K) (t : ℕ), ∃ G : torque_structure K, G.base = A ∧ G.t = t

end torque_structure
end abelian_variety_computability
