import Proofs.galois_valuation_ramification
import Proofs.finite_etale_twists

noncomputable section
namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField smooth_frame_approximation_height_bounds

abbrev spec (k R : Type) [CommRing k] [CommRing R] [Algebra k R] : Over (Spec (.of k)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k R)))

def spec_map_of_ring_hom_galois_stabilizer_spec {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] (ψ : R →ₐ[k] S) :
    spec k S ⟶ spec k R := Over.homMk (Spec.map (CommRingCat.ofHom (ψ : R →+* S))) (by
  simp only [Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.comp_algebraMap])

def iterated_frobenius (k R : Type) [Field k] [Fintype k] [CommRing R] [Algebra k R] (m : ℕ) : spec k R ⟶ spec k R :=
  spec_map_of_ring_hom_galois_stabilizer_spec (FiniteField.frobeniusAlgHom k R ^ m)

def finite_n_torsion_points {k : Type} [CommRing k] (G : finite_etale_group_over_spec k) (n : ℕ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω], {P : spec k Ω ⟶ G.X | P ^ n = 1}.Finite

def locally_finite_type_quasi_compact {S : Scheme.{0}} (X : Over S) : Prop := LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

def special_alg_hom_property {k R : Type} [Field k] [CommRing R] [Algebra k R] (f : R →ₐ[k] integral_span k) : Prop :=
  Algebra.FiniteType k R ∧ block_to_move k ∈ f.range ∧ ∀ y, f y ∈ padic_integral_closure (block_to_move k)

def trivial_square_zero_spec : Prop := ∀ (k K : Type) [CommRing k] [Field K] [Algebra k K] (G : finite_etale_group_over_spec k) (n : ℕ)
  (v : spec k (DualNumber K) ⟶ G.X), (n : K) ≠ 0 → spec_map_of_ring_hom_galois_stabilizer_spec (TrivSqZeroExt.fstHom k K K) ≫ v = 1 → v ^ n = 1 → v = 1

def main_alternative : Prop := ∀ (k : Type) [Field k] (Z : Over (Spec (.of k))), locally_finite_type_quasi_compact Z →
  (∀ (Ω : Type) [Field Ω] [Algebra k Ω], Finite (spec k Ω ⟶ Z)) ∨ ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
    (j : spec k R ⟶ Z) (f : R →ₐ[k] integral_span k), IsOpenImmersion j.left ∧ special_alg_hom_property f

def finite_torsion_or_immersion_dichotomy : Prop := ∀ (k : Type) [Field k] (G : finite_etale_group_over_spec k) (n : ℕ), locally_finite_type_quasi_compact G.X → finite_n_torsion_points G n ∨
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R) (j : spec k R ⟶ G.X) (f : R →ₐ[k] integral_span k),
    IsImmersion j.left ∧ j ^ n = 1 ∧ special_alg_hom_property f

def comm_mon_finite_torsion : Prop := ∀ (k : Type) [Field k] (G : finite_etale_group_over_spec k) [IsCommMonObj G.X] (n : ℕ), locally_finite_type_quasi_compact G.X →
  (n : k) ≠ 0 → finite_n_torsion_points G n

def Lift : Prop := ∀ (k O K : Type) [CommRing k] [CommRing O] [IsDomain O] [ValuationRing O] [Field K] [Algebra k O]
  [Algebra k K] [Algebra O K] [IsScalarTower k O K] [IsFractionRing O K] (X : Over (Spec (.of k))), IsProper X.hom →
    Bijective fun P : spec k O ⟶ X => spec_map_of_ring_hom_galois_stabilizer_spec (IsScalarTower.toAlgHom k O K) ≫ P

def matrix_equivalence : Prop := ∀ (k Ω : Type) [CommRing k] [Field Ω] [Algebra k Ω] (X : Over (Spec (.of k)))
  (P : spec k Ω ⟶ X), LocallyOfFiniteType X.hom → ∃ s : Set Ω, s.Finite ∧
    ∀ σ τ : Ω →ₐ[k] Ω, spec_map_of_ring_hom_galois_stabilizer_spec σ ≫ P = spec_map_of_ring_hom_galois_stabilizer_spec τ ≫ P ↔ ∀ x ∈ s, σ x = τ x

def frobenius_power_laws : Prop := ∀ (k : Type) [Field k] [Fintype k] (B : geometrically_integral_proper_over_spec k) (m : ℕ)
  (x : spec k B.functionField_abelian_scheme_morphisms ⟶ B.toOver), 0 < m → x.left = B.toOver.left.fromSpecStalk (genericPoint _) →
    ∃ j : B.functionField_abelian_scheme_morphisms →ₐ[k] B.functionField_abelian_scheme_morphisms, iterated_frobenius k _ m ≫ x = (spec_map_of_ring_hom_galois_stabilizer_spec j ≫ x) * x

def parametrized_height_bounds : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] (B : geometrically_integral_proper_over_spec k)
  (m : ℕ) (P : spec k Ω ⟶ B.toOver), 0 < m → ∃ Q, iterated_frobenius k Ω m ≫ Q = P * Q

def extension_data_valuation_ring_integral_closure : Prop := ∀ (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] (B : geometrically_integral_proper_over_spec k)
  (O : ValuationSubring Ω), (∀ c, algebraMap k Ω c ∈ O) → ∃ N : Subgroup (spec k Ω ⟶ B.toOver),
    (∀ (σ τ : Ω →ₐ[k] Ω) Q, congruent_mod_lattice_matrix_quadratic_forms_2 O σ τ → (spec_map_of_ring_hom_galois_stabilizer_spec σ ≫ Q) / (spec_map_of_ring_hom_galois_stabilizer_spec τ ≫ Q) ∈ N) ∧
    ∀ (m : ℕ) c, 0 < m → iterated_frobenius k Ω m ≫ c = c → (c ∈ N → c = 1) ∧ ∀ (R : Type) [CommRing R] [Algebra k R]
      (j : spec k R ⟶ B.toOver) (f : R →ₐ[k] Ω), IsImmersion j.left → (∀ y, f y ∈ O) → (spec_map_of_ring_hom_galois_stabilizer_spec f ≫ j) / c ∈ N →
        ∃ g : R →ₐ[k] Ω, spec_map_of_ring_hom_galois_stabilizer_spec g ≫ j = c ∧ ∀ y, IsAlgebraic k (g y) ∧ f y - g y ∈ O.nonunits

def finite_field_all_frobenius_powers : Prop := ∀ (k : Type) [Field k] [Fintype k] (p : ℕ) [Fact p.Prime] [CharP k p]
  (B : geometrically_integral_proper_over_spec k), finite_n_torsion_points (.mk B.toOver) p

def ring_hom_group_scheme_pullback_iso : Prop := ∀ (R S : Type) [CommRing R] [CommRing S] (e : R →+* S) (G : finite_etale_group_over_spec R) (Y : Scheme.{0})
  (y : Y ⟶ Spec (.of S)) (y' : Y ⟶ Spec (.of R)), y ≫ Spec.map (CommRingCat.ofHom e) = y' →
    ∃ φ : (Over.mk y ⟶ (map_graded_complex e G).X) ≃* (Over.mk y' ⟶ G.X), ∀ P, (φ P).left = P.left ≫ pullback.fst _ _

def convergent_alg_hom_properties : Prop := ∀ (k : Type) [Field k] (T : finite_etale_group_over_spec k) (n : ℕ), is_twist_of T → n ≠ 0 → finite_n_torsion_points T n

def open_immersion_frobenius_transfer_neron_group_law_main_theorems_3 : Prop := ∀ (k : Type) [Field k] (G₀ G : finite_etale_group_over_spec k) [IsCommMonObj G.X] (j : G₀ ⟶ G) (n : ℕ),
  locally_finite_type_quasi_compact G.X → IsOpenImmersion j.hom.hom.left → finite_n_torsion_points G₀ n → finite_n_torsion_points G n

def finite_field_group_frobenius_all_n : Prop := ∀ (k : Type) [Field k] [Finite k] (G : finite_etale_group_over_spec k) [IsCommMonObj G.X] (n : ℕ),
  locally_finite_type_quasi_compact G.X → has_open_immersion_cover G → n ≠ 0 → finite_n_torsion_points G n

def necronomicon_commutative_group_law : Prop := ∀ (k R : Type) [Field k] [CommRing R] [Algebra R k] (A : geometrically_integral_proper_over_spec k)
  (𝒩 : smooth_model_structure A R) (law : GrpObj (Over.mk 𝒩.hom)), Injective (algebraMap R k) → coupling_measure_structure 𝒩 law →
    IsCommMonObj (Over.mk 𝒩.hom) ∧
      ∀ n : ℕ, 𝒩.build_monic_poly ≫ (𝟙 (Over.mk 𝒩.hom) ^ n).left = (𝟙 A.toOver ^ n).left ≫ 𝒩.build_monic_poly

def finite_fiber_locally_quasi_finite : Prop := ∀ (X Y : Scheme.{0}) (f : X ⟶ Y), LocallyOfFiniteType f →
  (∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) → LocallyQuasiFinite f

def trichotomy_implies_torsion_dichotomy : Prop := main_alternative → finite_torsion_or_immersion_dichotomy
def main_implication_b_neron_group_law_main_theorems : Prop := derivation_dual_number_hom → trivial_square_zero_spec → finite_torsion_or_immersion_dichotomy → comm_mon_finite_torsion
def main_implication_c_neron_group_law_main_theorems : Prop := derivation_dual_number_hom → injectivity_from_fraction_ring_neron_group_law_main_theorems_3 → frobenius_power_laws
def lift_preserves_height_bound : Prop := padic_valuation_subring_and_galois_automorphisms → Lift → frobenius_power_laws → parametrized_height_bounds
def reduction_implication_chain : Prop := Lift → extension_data_valuation_ring_integral_closure
def main_implication_f_neron_group_law_main_theorems : Prop :=
  character_range_cardinality_bound → valuation_subring_construction_neron_group_law_main_theorems → finite_torsion_or_immersion_dichotomy → matrix_equivalence → parametrized_height_bounds → extension_data_valuation_ring_integral_closure → finite_field_all_frobenius_powers
def main_implication_g : Prop := ring_hom_group_scheme_pullback_iso → convergent_alg_hom_properties
def multi_hypothesis_frobenius_finiteness : Prop := comm_mon_finite_torsion → finite_field_all_frobenius_powers → convergent_alg_hom_properties → open_immersion_frobenius_transfer_neron_group_law_main_theorems_3 → finite_field_group_frobenius_all_n
def pullback_iso_implies_necronomicon_group_law : Prop := ring_hom_group_scheme_pullback_iso → necronomicon_commutative_group_law
def five_hypothesis_chain_to_locally_quasi_finite : Prop := ring_hom_group_scheme_pullback_iso → comm_mon_finite_torsion → finite_field_group_frobenius_all_n → necronomicon_commutative_group_law → finite_fiber_locally_quasi_finite → good_neron_implies_property
def pullback_iso_implies_unique_group_law : Prop := ring_hom_group_scheme_pullback_iso → base_change_over_spec

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
