module
public import Proofs.height_bound_degree_split

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial IsDedekindDomain bounded_height_framework.effective_nullstellensatz_projective
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type}

def aeval_scaling_coefficients {L : Type} [Field L] (ρ : ι → MvPolynomial (Fin (r + 1)) L) : Prop :=
  ∀ i, ∃ e, (ρ i).IsHomogeneous e

def has_empty_index (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0

def ratio_expression (M : ℕ) (c : Fin (r + 1) → MvPolynomial (Fin (r + 1)) k) (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1))
    {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) : L :=
  (∑ l, aeval x (c l) * (if l ∈ Λ then x b / x l else 1) * y l) / x b ^ (M + 1)

structure gluing_data_structure_derivation_height_main (ρ : ι → MvPolynomial (Fin (r + 1)) k) where
  M : ℕ
  g : ℕ
  c : Fin g → Fin (r + 1) → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k
  Λ : Fin (r + 1) → Finset (Fin (r + 1))
  homogeneous : ∀ a b l, (c a b l).IsHomogeneous M
  unit : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → has_empty_index Λ x →
    ∀ b, x b ≠ 0 → ∀ l ∈ Λ b, x l ≠ 0
  kind_one_indicator : ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), (∀ i, aeval x (ρ i) = 0) → has_empty_index Λ x →
    ∀ a b, x b ≠ 0 → ratio_expression M (c a b) (Λ b) b x x = 0
  glue : ∀ (L : Type) [Field L] [Algebra k L] (x y : Fin (r + 1) → L), trivial_square_zero_spec ρ x y → has_empty_index Λ x →
    ∀ a b b', x b ≠ 0 → x b' ≠ 0 → ratio_expression M (c a b) (Λ b) b x y = ratio_expression M (c a b') (Λ b') b' x y

namespace gluing_data_structure_derivation_height_main
variable {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : gluing_data_structure_derivation_height_main ρ)

def base_point_condition (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) : Prop :=
  ω.Λ o = ∅ ∧ x o = 1 ∧ ∀ i, aeval x (ρ i) = 0

def gen_element_of_index_schanuel_main_existence (a : Fin ω.g) (o : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, aeval x (ω.c a o l) * D (x l)

def derivation_vanishing_property_good_points_derivations : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.base_point_condition o x →
    ∀ D : Derivation k L L, (∀ a, ω.gen_element_of_index_schanuel_main_existence a o x D = 0) → ∀ l, D (x l) = 0

def ring_like_structure_on_relation : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (o : Fin (r + 1)) (x : Fin (r + 1) → L), ω.base_point_condition o x →
    ∀ a (D D' : Derivation k L L),
      D (ω.gen_element_of_index_schanuel_main_existence a o x D') - D' (ω.gen_element_of_index_schanuel_main_existence a o x D) = ω.gen_element_of_index_schanuel_main_existence a o x (⁅D, D'⁆ : Derivation k L L)

def schneider_transcendence_height {E : Type} [Field E] [Algebra k E] (z : Fin (r + 1) → E) : Prop :=
  ∃ (o : Fin (r + 1)) (K : Type) (_ : Field K) (_ : Algebra E K) (ξ : Fin (r + 1) → K), ω.Λ o = ∅ ∧ z o ≠ 0 ∧
    ξ o = 1 ∧ IntermediateField.adjoin E (Set.range ξ) = ⊤ ∧ (∀ i, aeval ξ (map (algebraMap k E) (ρ i)) = 0) ∧
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → eval (fun l => z l / z o) q = 0) ∧
    0 < finrank K (KaehlerDifferential E K) ∧
    finrank E (Submodule.span E (Set.range fun a =>
      ∑ l, aeval ξ (map (algebraMap k E) (ω.c a o l)) • KaehlerDifferential.D E K (ξ l))) =
      finrank K (KaehlerDifferential E K)

def restricted_log_height_good_points_derivations {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : ∀ o, ω.Λ o = ∅ → ∃ j, v.valuation F (z o) < v.valuation F (z j)),
    Real.log (Ideal.absNorm v.asIdeal)

def pointed_stalk_hom (L : Type) [Field L] [Algebra k L] : Type :=
  {P : Projectivization L (Fin (r + 1) → L) // (∀ i, aeval P.rep (ρ i) = 0) ∧ has_empty_index ω.Λ P.rep}

def pointed_stalk_hom.compatibility_condition_extension_data_boundedness {ω : gluing_data_structure_derivation_height_main ρ} {L : Type} [Field L] [Algebra k L] (P : ω.pointed_stalk_hom L) (x : Fin (r + 1) → L) : Prop :=
  ∃ h : x ≠ 0, Projectivization.mk L x h = P.1

def pointed_stalk_hom.is_pull_family {ω : gluing_data_structure_derivation_height_main ρ} {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (P : ω.pointed_stalk_hom L)
    (σ : ι' → MvPolynomial (Fin (r + 1)) E) : Prop :=
  ∀ i, aeval P.1.rep (σ i) = 0

structure group_structure_data where
  group : ∀ (L : Type) [Field L] [Algebra k L], AddCommGroup (ω.pointed_stalk_hom L)
  n : ℕ
  law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k
  complete : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.pointed_stalk_hom L) x y, P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y →
    ∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.pointed_stalk_hom L) x y, P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y → ∀ j l,
    aeval (Sum.elim x y) (law j l) ≠ 0 → ((group L).sub P Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (law j l)
  invariant : ∀ (L : Type) [Field L] [Algebra k L] (P Q : ω.pointed_stalk_hom L) x y z o o' h_compat_residue, P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y →
    ((group L).sub P Q).compatibility_condition_extension_data_boundedness z → ω.base_point_condition o x → ω.base_point_condition o' y → ω.base_point_condition h_compat_residue z →
      ∀ a (D : Derivation k L L), ω.gen_element_of_index_schanuel_main_existence a h_compat_residue z D = ω.gen_element_of_index_schanuel_main_existence a o x D - ω.gen_element_of_index_schanuel_main_existence a o' y D

def group_structure_data.pointed_stalk_hom {ω : gluing_data_structure_derivation_height_main ρ} (_ : ω.group_structure_data) (L : Type) [Field L] [Algebra k L] : Type := ω.pointed_stalk_hom L

instance {ω : gluing_data_structure_derivation_height_main ρ} (G : ω.group_structure_data) (L : Type) [Field L] [Algebra k L] : AddCommGroup (G.pointed_stalk_hom L) :=
  G.group L

end gluing_data_structure_derivation_height_main

def field_extension_data (g : ℕ) (θ : k) (p : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∃ q, bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g q ∧ derivations_and_power_series_independence.main_theorem_41 θ q = p

def bounded_complexity_condition_derivation_height_main (g : ℕ) [NumberField k] (θ : k) [Fintype ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k)
    (ω : gluing_data_structure_derivation_height_main ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ bounded_height_framework.V.algebraic_independence_bounding.bounded_height_number_field_structure g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧ (∀ i, field_extension_data g θ (ρ i)) ∧ ∀ a b l, field_extension_data g θ (ω.c a b l)

def height_upper_bound_statement (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ ω : gluing_data_structure_derivation_height_main ρ, ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation →
    bounded_complexity_condition_derivation_height_main g θ ρ ω → ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → has_empty_index ω.Λ z → ¬ ω.schneider_transcendence_height (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ A g * ω.restricted_log_height_good_points_derivations z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def height_bound_with_group_statement (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → bounded_complexity_condition_derivation_height_main g θ ρ ω → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ →
    Fintype.card ι + Fintype.card ι' ≤ g → (∀ i, field_extension_data g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.pointed_stalk_hom E),
      P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) → P.is_pull_family σ →
      (∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family σ) ∨
        logHeight z ≤ A g * ω.restricted_log_height_good_points_derivations z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def uniform_height_bound_existence_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) [Finite ι] [Finite ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations →
    ω.ring_like_structure_on_relation → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, aeval_scaling_coefficients σ → ∃ (A : ℝ) (B : ℕ → ℝ),
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.pointed_stalk_hom E),
      P.compatibility_condition_extension_data_boundedness (fun l => algebraMap F E (z l)) → P.is_pull_family σ →
      (∃ H : AddSubgroup (G.pointed_stalk_hom E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family σ) ∨
        logHeight z ≤ A * ω.restricted_log_height_good_points_derivations z + B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def finitely_generated_coset_decomposition_derivation_height_main_2 (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    aeval_scaling_coefficients ρ → ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ω.derivation_vanishing_property_good_points_derivations → ω.ring_like_structure_on_relation → p ω.Λ →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), aeval_scaling_coefficients σ →
    ∀ Γ : AddSubgroup (G.pointed_stalk_hom E), Γ.FG →
      ∃ s : Finset (G.pointed_stalk_hom E × AddSubgroup (G.pointed_stalk_hom E)), ∀ P, (P ∈ Γ ∧ P.is_pull_family σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

def all_values_empty_derivation_height_main : Prop := finitely_generated_coset_decomposition_derivation_height_main_2 fun Λ => ∀ b, Λ b = ∅

def trivially_true_predicate : Prop := finitely_generated_coset_decomposition_derivation_height_main_2 fun _ => True

end valuation_height_bounds_4.derivation_height_main
