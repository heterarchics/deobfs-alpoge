module
public import Proofs.number_field_frobenius_setup

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField MvPolynomial

def torsion_finite_condition : Prop := ∀ (S : number_field_setup) (m : ℕ), m ≠ 0 → {p : S.G.pointed_stalk_hom S.E | m • p = 0}.Finite

def divisibility_closure_condition : Prop :=
  ∀ (S : number_field_setup) (H : AddSubgroup (S.G.pointed_stalk_hom S.E)), (∀ p : S.G.pointed_stalk_hom S.E, S.vanishing_condition_transcendence_setup H p → p ∈ H) →
    ∃ H₀, S.admissible_pair_transcendence_setup H₀ H

def homogeneous_vanishing_translation : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.is_denominator P → (∀ p : S.G.pointed_stalk_hom S.E, S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P) p → p ∈ S.stabilizer_subgroup_transcendence_setup P) ∧
      ∀ (A : Set (S.G.pointed_stalk_hom S.E)) (U : Finset (S.G.pointed_stalk_hom S.E)), S.good_set_condition_transcendence_setup P A → (∀ u ∈ U, u ∉ S.stabilizer_subgroup_transcendence_setup P) →
        S.good_set_condition_transcendence_setup P {p ∈ A | ∀ u ∈ U, p + u ∉ S.frobenius_twisted_vector P}

def conjugate_difference_condition : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.pointed_stalk_hom K)
    (δ : S.G.pointed_stalk_hom L), S.is_denominator P → S.structure_equivalence_section_bundle_quotient P δ → ∀ c ∈ S.frobenius_twisted_vector δ, ∀ c' ∈ S.frobenius_twisted_vector δ, c - c' ∈ S.stabilizer_subgroup_transcendence_setup P

def polynomial_map_valuation : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (P : S.G.pointed_stalk_hom K)
    (δ : S.G.pointed_stalk_hom L), S.is_denominator P → S.vanishing_condition_transcendence_setup (S.stabilizer_subgroup_transcendence_setup P) δ → S.structure_equivalence_section_bundle_quotient P δ

def equivariant_polynomial_map : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧
      (∀ τ ∈ F.fixingSubgroup, ∀ p, p ∈ S.frobenius_twisted_vector P ↔ S.base_tag_true τ p ∈ S.frobenius_twisted_vector P) ∧
      ∀ A A' : Set (S.G.pointed_stalk_hom S.E), S.vanishing_condition_transcendence_setup A P → (∀ p ∈ A, ∃ τ ∈ F.fixingSubgroup, S.base_tag_true τ p ∈ A') →
        S.vanishing_condition_transcendence_setup A' P

def prop_local_polynomial_lift : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.is_denominator P → ∀ S₀ G₀, S.admissible_pair_transcendence_setup S₀ (S.stabilizer_subgroup_transcendence_setup P) → S.admissible_pair_transcendence_setup G₀ ⊤ →
    ∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.base_point_condition o e → (0 : S.G.pointed_stalk_hom S.E).compatibility_condition_extension_data_boundedness e →
    ∃ (n : ℕ) (f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E), n ≠ 0 ∧ (∀ l, eval e (f l) = e l) ∧
      ∀ p ∈ G₀, ∀ x, p.compatibility_condition_extension_data_boundedness x → x o = 1 → eval x (f o) ≠ 0 → ∃ p' : S.G.pointed_stalk_hom S.E, p'.compatibility_condition_extension_data_boundedness (fun l => eval x (f l)) ∧
        p' - n • p ∈ S₀ ∧ ∀ s ∈ S₀, ∀ y, (p + s).compatibility_condition_extension_data_boundedness y → y o = 1 → eval y (f o) ≠ 0 → p'.compatibility_condition_extension_data_boundedness fun l => eval y (f l)

def chart_compatible_derivations : Prop := derivation_kernel_is_intermediate_field → derivation_decomposition → def_main_prop → conjugate_difference_condition → polynomial_map_valuation → prop_local_polynomial_lift

def derivation_lie_algebra_galois : Prop :=
  ∀ (S : number_field_setup) (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (n p : ℕ) (η : Fin n → S.G.pointed_stalk_hom L) (lam : Fin p → Fin S.ω.g → S.E),
    let w := fun (D : Derivation S.E L L) (i : Fin n × Fin p) => ∑ a, lam i.2 a • S.derivation_component D (η i.1) a
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin n × Fin p → S.E,
        (∀ v : Fin n × Fin p → S.E, (∃ D, w D = fun i => algebraMap S.E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L),
          (∀ j, IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (t j) ∧
            IsAlgebraic (IntermediateField.adjoin S.E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j)

def prop_ultrafilter_limit_object : Prop :=
  ∀ (S : number_field_setup) (I : Type) (𝒰 : Ultrafilter I), ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (g : (I → S.E) →ₐ[S.E] L) (γ : (I → S.G.pointed_stalk_hom S.E) →+ S.G.pointed_stalk_hom L),
    Function.Surjective g ∧ (∀ a, g a = 0 ↔ ∀ᶠ i in (𝒰 : Filter I), a i = 0) ∧
    (∀ (t : I → S.G.pointed_stalk_hom S.E) (x : I → Fin (S.r + 1) → S.E), (∀ᶠ i in (𝒰 : Filter I), (t i).compatibility_condition_extension_data_boundedness (x i)) →
      (γ t).compatibility_condition_extension_data_boundedness fun l => g fun i => x i l) ∧
    (∀ t, ∀ᶠ i in (𝒰 : Filter I), t i ∈ S.frobenius_twisted_vector (γ t)) ∧
    ∀ σ : S.E ≃ₐ[S.k] S.E, ∃ s : L ≃ₐ[S.k] L, (∀ a, s (g a) = g fun i => σ (a i)) ∧
      ∀ t, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (γ t) = γ fun i => S.base_tag_true σ (t i)

def prop_matrix_power_stability : Prop :=
  ∀ (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (s : E ≃+* E), (∀ a, ∃ j : ℕ, j ≠ 0 ∧ (s ^ j) a = a) →
    ∀ (n : Type) [Fintype n] [DecidableEq n] (A : Matrix n n ℚ), IsUnit A → ∃ j : ℕ, j ≠ 0 ∧
      ∀ T : Submodule E (n → E), (∀ v ∈ T, ∃ u ∈ T, (fun i => s (v i)) = (A.map (algebraMap ℚ E)).mulVec u) →
        ∀ v ∈ T, ((A ^ j).map (algebraMap ℚ E)).mulVec v ∈ T

def prop_polynomial_fixed_point : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.is_denominator P → ∃ F : IntermediateField S.k S.E, FiniteDimensional S.k F ∧ ∀ σ ∈ F.fixingSubgroup,
      ∀ Φ : Polynomial ℤ, Φ ≠ 0 → ∀ A, S.good_set_condition_transcendence_setup P A → (∀ t ∈ A, Polynomial.aeval (S.base_tag_true σ) Φ t ∈ S.stabilizer_subgroup_transcendence_setup P) →
        ∃ (j : ℕ) (c : S.G.pointed_stalk_hom S.E), j ≠ 0 ∧ S.good_set_condition_transcendence_setup P {t ∈ A | (S.base_tag_true σ ^ j) t - t - c ∈ S.stabilizer_subgroup_transcendence_setup P}

def prop_main_implication_group2 : Prop :=
  equivariant_polynomial_map → conjugate_difference_condition → polynomial_map_valuation → derivation_lie_algebra_galois → prop_ultrafilter_limit_object → prop_matrix_power_stability → prop_polynomial_fixed_point

def prop_integral_scaling_transfer (R : ℕ) : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.is_denominator P → ∀ S₀ ≤ S.stabilizer_subgroup_transcendence_setup P, divisible_subgroup S₀ → ∀ F : IntermediateField S.k S.E, FiniteDimensional S.k F →
    ∀ (T : Finset S.E) (A : Set (S.G.pointed_stalk_hom S.E)), S.good_set_condition_transcendence_setup P A →
      (∀ x ∈ A, (∀ τ ∈ F.fixingSubgroup, S.base_tag_true τ (R • x) - R • x ∈ S₀) ∧
        ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.Integral O (R • x)) → S.structure_equivalence_section_bundle_quotient P P

def prop_main_implication_group3 : Prop :=
  derivation_kernel_is_intermediate_field → def_main_prop_5 → def_main_prop_4 → schwarz_lemma_type_statement_derivation_height_main → equivariant_polynomial_map → prop_integral_scaling_transfer 1

def prop_scaling_extension : Prop := prop_integral_scaling_transfer 1 → ∀ R, R ≠ 0 → prop_integral_scaling_transfer R

end valuation_height_bounds_4.derivation_height_main
