module
public import Proofs.derivation_density_induction
public import Proofs.transcendence_wronskian_heights

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.derivation_height_main
open NumberField Module MvPolynomial

def def_valuation_dominance {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {L : Type} [Field L] (O : ValuationSubring L)
    (x : Fin (r + 1) → L) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def def_specialization (E : Type) {K L n : Type} [Field E] [Field K] [Field L] [Algebra E K] [Algebra E L] (ξ : n → K)
    (x : n → L) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval x q = 0

def def_main_prop_9 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), abelian_function_data ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data), ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L),
    (∀ t ∈ T, algebraMap k L t ∈ O) → ∃ H : AddSubgroup (G.pointed_stalk_hom L), ∀ P x, P.compatibility_condition_extension_data_boundedness x → (P ∈ H ↔ def_valuation_dominance ω.Λ O x)

def def_main_prop_3 : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] [IsDomain S] [Algebra R S] [Algebra.FiniteType R S],
    Function.Injective (algebraMap R S) → ∃ f : R, f ≠ 0 ∧ ∀ (L : Type) [Field L] [IsAlgClosed L] (φ : R →+* L),
      φ f ≠ 0 → ∃ ψ : S →+* L, ψ.comp (algebraMap R S) = φ ∧
        ∀ O : ValuationSubring L, (∀ x, φ x ∈ O) → (φ f)⁻¹ ∈ O → ∀ y, ψ y ∈ O

def def_main_prop : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), abelian_function_data ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.basis_decomposition_data →
  ∀ (E K K₀ : Type) [Field E] [IsAlgClosed E] [Field K] [Field K₀] [Algebra k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] [Algebra E K₀] [Algebra k K₀] [IsScalarTower k E K₀]
    (m p : ℕ) (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E),
    (∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e)) →
    ∀ (o : Fin (r + 1)) (β : Fin (r + 1) → K), ω.base_point_condition o β →
    (∀ (D : Derivation E K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o β D = 0) →
    (∀ j, ∃ D : Derivation E K K, ∀ a, ω.gen_element_of_index_schanuel_main_existence a o β D = algebraMap E K (e j a)) →
    ∀ (orthogonal_pair_l : Fin (r + 1)) (ζ : Fin (r + 1) → K₀), ω.base_point_condition orthogonal_pair_l ζ → IntermediateField.adjoin E (Set.range ζ) = ⊤ →
    ∃ q : MvPolynomial (Fin (r + 1)) E, aeval ζ q ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
        (x : Fin (r + 1) → L), def_specialization E ζ x → aeval x q ≠ 0 →
        ∃ (o' : Fin (r + 1)) (η : Fin (r + 1) → L), ω.base_point_condition o' η ∧
          (∀ O : ValuationSubring L, (∀ c, algebraMap E L c ∈ O) → (∀ l, x l ∈ O) → (aeval x q)⁻¹ ∈ O →
            ∀ l, η l ∈ O) ∧
          ∀ D : Derivation E L L, (∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o' η D = ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l x D) ∧
            ((∀ i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a orthogonal_pair_l x D = 0) → ∀ l, D (η l) = 0)

def def_main_prop_7 : Prop := def_main_prop_3 → def_main_prop

def def_main_prop_8 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (hρ : abelian_function_data ρ)
    (ω : gluing_data_structure_derivation_height_main ρ) (G : ω.group_structure_data)
    (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.pointed_stalk_hom K), ω.base_point_condition o ξ → P.compatibility_condition_extension_data_boundedness ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra E K₀) (_ : Algebra k K₀) (_ : IsScalarTower k E K₀) (orthogonal_pair_l : Fin (r + 1))
      (ζ : Fin (r + 1) → K₀), ω.base_point_condition orthogonal_pair_l ζ ∧ IntermediateField.adjoin E (Set.range ζ) = ⊤ ∧
      ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ζ q ≠ 0 → ∃ (N : ℕ) (s : Fin N → G.pointed_stalk_hom E)
        (x : Fin N → Fin (r + 1) → K),
        (∀ j, (P - G.map hρ (IsScalarTower.toAlgHom k E K) (s j)).compatibility_condition_extension_data_boundedness (x j) ∧ def_specialization E ζ (x j) ∧
          aeval (x j) q ≠ 0) ∧
        ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → def_valuation_dominance ω.Λ O ξ →
          ∃ j, (∀ l, x j l ∈ O) ∧ (aeval (x j) q)⁻¹ ∈ O

def def_main_prop_5 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), abelian_function_data ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (_ : ω.group_structure_data), ω.basis_decomposition_data → ω.ring_like_structure_on_relation →
  ∀ (E C K : Type) [Field E] [IsAlgClosed E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K]
    [Algebra E C] [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.base_point_condition o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (m p : ℕ) (e : Fin m → Fin ω.g → E) (lam : Fin p → Fin ω.g → E),
    (∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e)) →
    (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ v = 0) →
    (∀ j, ∃ v : Derivation C K K, ∀ a, ω.gen_element_of_index_schanuel_main_existence a o ξ v = algebraMap E K (e j a)) →
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (r + 1)) (y : Fin N → Fin (r + 1) → C),
      (∀ j, 0 < n j ∧ ω.base_point_condition (o' j) (y j) ∧
        ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
          ∀ i, algebraMap C K (∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a (o' j) (y j) D') = n j • ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a o ξ D) ∧
      ∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → def_valuation_dominance ω.Λ O ξ →
        ∃ j, def_valuation_dominance ω.Λ O fun l => algebraMap C K (y j l)

def twisted_derivations : Prop := derivation_decomposition → def_main_prop_9 → def_main_prop → def_main_prop_8 → def_main_prop_5

def def_main_prop_4 : Prop :=
  ∀ (r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (E K : Type) [Field E] [Field K] [Algebra E K]
    (ξ : Option (Fin N) × Fin (r + 1) → K),
    (∀ O : ValuationSubring K, (∀ c, algebraMap E K c ∈ O) → def_valuation_dominance Λ O (fun l => ξ (none, l)) →
      ∃ j, def_valuation_dominance Λ O fun l => ξ (some j, l)) →
    ∃ T : Finset E, ∀ x : Option (Fin N) × Fin (r + 1) → E, def_specialization E ξ x → (∀ i, ξ i ≠ 0 → x i ≠ 0) →
      ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) → def_valuation_dominance Λ O (fun l => x (none, l)) →
        ∃ j, def_valuation_dominance Λ O fun l => x (some j, l)

def def_main_prop_2 : Prop := ∀ d, bounded_height_framework.V.height_upper_bound_property_diophantine_approximation_framework_2 {d} fun C L => C * (1 + L)

def def_main_prop_6 : Prop :=
  ∀ (P : diophantine_approximation_height_bounds.Pair) (f : Fin (P.n + 1) → P.K), 0 < P.n → AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (U : Finset P.K) (R : ℕ), 0 < R → ∀ (F : Type) [Field F] [NumberField F], ∃ 𝒢 : Finset P.K,
    ∀ z : bounded_height_framework.V.pointed_stalk_hom P.K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) →
      (∀ v : InfinitePlace F, ∃ u : Fin P.n → P.K, (∀ t, u t ∈ U) ∧
        ∀ i, v (z.val (f i)) ≤ R * v (z.val (P.determinant_ratio u))) →
      ¬ ∀ w : FinitePlace F, ∃ u : Fin P.n → P.K, (∀ t, u t ∈ U) ∧
        (∀ i, w (R * z.val (f i)) ≤ w (z.val (P.determinant_ratio u))) ∧ (w R = 1 → ∀ t, w (z.val (u t)) = 1)

def valuation_height_bounds_4 : Prop := def_main_prop_2 → def_main_prop_6

def schwarz_lemma_type_statement_derivation_height_main : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), abelian_function_data ρ →
  ∀ (ω : gluing_data_structure_derivation_height_main ρ) (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C]
    [Algebra k C] [IsScalarTower k E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (r + 1))
    (y : Fin N × Fin (r + 1) → C) (lam : Fin p → Fin ω.g → E) (w : Derivation E C C → Fin p → C),
    (∀ j, 0 < n j ∧ ω.base_point_condition (o j) (fun l => y (j, l)) ∧
      ∀ (D : Derivation E C C) i, ∑ a, lam i a • ω.gen_element_of_index_schanuel_main_existence a (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, determinant_height_bound w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ∀ T : Finset E,
      ∃ q : MvPolynomial (Fin N × Fin (r + 1)) E, aeval y q ≠ 0 ∧
        ∀ z : Fin N × Fin (r + 1) → E, (∀ i, z i ∈ F) → def_specialization E y z → aeval z q ≠ 0 →
          ∃ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) ∧ ∀ j, ¬ def_valuation_dominance ω.Λ O fun l => z (j, l)

def number_theoretic_property_implies_schwarz_lemma : Prop := def_main_prop_6 → schwarz_lemma_type_statement_derivation_height_main

def dual_basis_nonvanishing_extension : Prop :=
  derivation_kernel_is_intermediate_field → def_main_prop_5 → def_main_prop_4 → def_main_prop_9 → finite_dim_subfield_existence → schwarz_lemma_type_statement_derivation_height_main →
    derivation_density_condition fun _ => True

end valuation_height_bounds_3.derivation_height_main
