module
public import Proofs.polynomial_log_height
public import Proofs.transcendence_setup

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def witt_derivation_formula {r : ℕ} {L : Type} [Field L] (Λ : Finset (Fin (r + 1))) (b : Fin (r + 1)) (x : Fin (r + 1) → L)
    (c : Fin (r + 1) → L) (D : L → L) : L :=
  ∑ l, c l * if l ∈ Λ then D (x l / x b) / (x l / x b) else D (x l / x b)

def number_field_setup.differential_jacobian_criterion (S : number_field_setup) {ι' : Type} (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k) {p : ℕ}
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∃ μ : Fin S.ω.g → Fin p → S.E, ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → L), S.ω.Λ o = ∅ → x o = 1 → (∀ i, aeval x (σ i) = 0) →
    S.ω.base_point_condition o x ∧ ∀ D : Derivation S.E L L,
      (∀ a, S.ω.gen_element_of_index_schanuel_main_existence a o x D = ∑ i, μ a i • ∑ l, aeval x (c i o l) * D (x l)) ∧
      ∀ i b, x b ≠ 0 → ∑ l, aeval x (c i o l) * D (x l) =
        witt_derivation_formula (S.ω.Λ b) b x (fun l => aeval (fun j => x j / x b) (c i b l)) D

variable (G G' : ℕ → ℕ)

def main_transcendence_construction_derivation_height_main : Prop :=
  ∀ (g : ℕ) (γ ι E : Type) [Fintype γ] [Fintype ι] [DecidableEq ι] [Field E] [CharZero E] [IsAlgClosed E]
    [Algebra.IsAlgebraic ℚ E] (c : γ → E) (x : ι → E), Fintype.card γ + Fintype.card ι ≤ g →
    ∃ (m : ℕ) (K K₀ : Type) (_ : Field K) (_ : CharZero K) (_ : Field K₀) (_ : Algebra E K₀) (W : γ ⊕ ι → K)
      (U : Finset γ) (T : Finset ι) (poly_family : ι → K₀) (D : T → Derivation ℚ K K) (D₀ : T → Derivation E K₀ K₀)
      (z : bounded_height_framework.V.pointed_stalk_hom K K₀),
      let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
      g ≤ m ∧ G^[30] m ≤ G' g ∧ gen W = ⊤ ∧ AlgebraicIndependent ℚ v ∧ (∀ i, bounded_dependence_with_constant m v (W i)) ∧
      (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (W (.inr t')) = if t = t' then 1 else 0) ∧
      structure_equivalence_under_substitution W (Sum.elim c x) ∧
      (∀ h : MvPolynomial (γ ⊕ ι) ℤ, bounded_height_number_field_structure (G^[30] m) h → aeval W h ≠ 0 → aeval (Sum.elim c x) h ≠ 0) ∧
      IntermediateField.adjoin E (Set.range poly_family) = ⊤ ∧ IsTranscendenceBasis E (fun t : T => poly_family t) ∧
      def_specialization E poly_family x ∧ (∀ j, z.val (W (.inl j)) = algebraMap E K₀ (c j)) ∧ (∀ l, z.val (W (.inr l)) = poly_family l) ∧
      (∀ t, ∀ a ∈ z.A, D t a ∈ z.A ∧ z.val (D t a) = D₀ t (z.val a)) ∧
      ∀ a, bounded_dependence_with_constant (G^[25] m) v a → a ∈ z.A ∧ (a ≠ 0 → z.val a ≠ 0)

def ackermann_rate_bounds : Prop :=
  ∀ (g r p : ℕ) (γ K : Type) [Fintype γ] [Field K] [CharZero K] (W : γ ⊕ Fin (r + 1) → K) (U : Finset γ)
    (T : Finset (Fin (r + 1))) (D : T → Derivation ℚ K K) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (o : Fin (r + 1))
    (q : Fin p → Fin (r + 1) → Fin (r + 1) → MvPolynomial (γ ⊕ Fin (r + 1)) ℤ) (J : Option T → T → Fin p),
    let v : U ⊕ T → K := Sum.elim (fun j => W (.inl j)) fun t => W (.inr t)
    let ξ : Fin (r + 1) → K := fun l => W (.inr l)
    let w : Fin p → T → K := fun i t => ∑ l, aeval W (q i o l) * D t (ξ l)
    let f : Option T → K := fun s => (Matrix.of fun t t' => w (J s t) t').det
    Fintype.card γ + r + p + 1 ≤ g → gen W = ⊤ → AlgebraicIndependent ℚ v → (∀ i, bounded_dependence_with_constant g v (W i)) →
    (∀ t, (∀ j, D t (W (.inl j)) = 0) ∧ ∀ t' : T, D t (ξ t') = if t = t' then 1 else 0) →
    (∀ i b l, bounded_height_number_field_structure g (q i b l)) → ξ o = 1 →
    (∀ b, ξ b ≠ 0 → (∀ l ∈ Λ b, ξ l ≠ 0) ∧ ∀ i t, w i t = witt_derivation_formula (Λ b) b ξ
      (fun l => aeval (Sum.elim (fun j => W (.inl j)) fun j => ξ j / ξ b) (q i b l)) (D t)) →
    f none ≠ 0 → (Matrix.of fun s t : T => D t (f (some s) / f none)).det ≠ 0 →
    ∃ h : MvPolynomial (γ ⊕ Fin (r + 1)) ℤ, bounded_height_number_field_structure (G g) h ∧ aeval W h ≠ 0 ∧
      ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : Fin (r + 1) → F), structure_equivalence_under_substitution W (Sum.elim c x) →
        aeval (Sum.elim c x) h ≠ 0 → ∀ V : Finset (FinitePlace F), (∀ u ∉ V, dominant_coordinate_at_place Λ u x) →
        logHeight x ≤ G g * (∑ u ∈ V, Real.log (Ideal.absNorm u.maximalIdeal.asIdeal) + ∑ j, logHeight₁ (c j)) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def infinite_value_group : Prop :=
  ∀ (S : number_field_setup) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.pointed_stalk_hom K),
    S.is_denominator P → ∀ D ≠ 0, determinant_height_bound (fun D : Derivation S.E K K => S.derivation_component D P) D → Infinite (S.stabilizer_subgroup_transcendence_setup P)

def height_bound_or_additive_subgroup : Prop :=
  ∀ (S : number_field_setup) (g p : ℕ) (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k)
    (c : Fin p → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k), aeval_scaling_coefficients σ → S.differential_jacobian_criterion σ c →
    Fintype.card ι' + S.r + p ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ i b l, (c i b l).totalDegree ≤ g) →
    ∀ (z : Fin (S.r + 1) → S.k) (P : S.G.pointed_stalk_hom S.E), P.compatibility_condition_extension_data_boundedness (fun l => algebraMap S.k S.E (z l)) → P.is_pull_family σ →
      (∃ H : AddSubgroup (S.G.pointed_stalk_hom S.E), Infinite H ∧ ∀ b ∈ H, (P + b).is_pull_family σ) ∨
        logHeight z ≤ G g * (S.ω.restricted_log_height_good_points_derivations z + ∑ i, polynomial_log_height (σ i) + ∑ a, ∑ b, ∑ l, polynomial_log_height (c a b l)) +
          G (g + finrank ℚ S.k) * (1 + Real.log |(discr S.k : ℝ)|)

def homogeneous_bezout_bound : Prop :=
  ∀ (g m : ℕ) (F ι κ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι F),
    Fintype.card ι + Fintype.card κ + m ≤ g → (∀ i, (f i).IsHomogeneous m) →
    (∀ x : ι → AlgebraicClosure F, (∀ i, aeval x (f i) = 0) → x = 0) → ∀ b, ∃ (N : ℕ) (a : κ → MvPolynomial ι F),
      ∑ i, a i * f i = X b ^ N ∧ ∀ i, (a i).totalDegree ≤ G g ∧
        polynomial_log_height (a i) ≤ G g * (∑ j, polynomial_log_height (f j) + finrank ℚ F)

def bigraded_wronskian_height : Prop :=
  ∀ (S : number_field_setup) (g m n : ℕ) (σ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k), (∀ b, S.ω.Λ b = ∅) →
    aeval_scaling_coefficients σ → (∀ y : Fin (S.r + 1) → S.E, y ≠ 0 → (∀ i, aeval y (σ i) = 0) → ∃ P : S.G.pointed_stalk_hom S.E, P.compatibility_condition_extension_data_boundedness y) →
    (∀ (P Q : S.G.pointed_stalk_hom S.E) x y, P.is_pull_family σ → Q.is_pull_family σ → P.compatibility_condition_extension_data_boundedness x → Q.compatibility_condition_extension_data_boundedness y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).compatibility_condition_extension_data_boundedness fun l => aeval (Sum.elim x y) (law j l)) →
    m + n + S.r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∃ c : Fin (S.r + 1) → Fin (S.r + 1) → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k, S.differential_jacobian_criterion σ c ∧
      ∀ i b l, (c i b l).totalDegree ≤ G g ∧
        polynomial_log_height (c i b l) ≤ G g * (∑ i, polynomial_log_height (σ i) + ∑ j, ∑ l, polynomial_log_height (law j l) + finrank ℚ S.k)

def valuation_specialization_and_algebraic_independence : Prop := ∀ G G', good_function_structure_probabilistic_independence_bounds G → derivation_height_bounds G → algebraic_independence_and_fast_growing_iterates G G' → main_transcendence_construction_derivation_height_main G G'
def derivation_interpolation_setup : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → ackermann_rate_bounds G'
def derivation_zero_locus : Prop := derivation_kernel_is_intermediate_field → derivation_decomposition → conjugate_difference_condition → infinite_value_group
def valuation_height_and_degree_bounds : Prop := infinite_value_group → ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G →
  main_transcendence_construction_derivation_height_main G G' → ackermann_rate_bounds G → height_bound_or_additive_subgroup G''
def homogeneous_system_construction : Prop := ∀ G, height_bound_or_additive_subgroup G → height_bound_property_derivation_height_main_3 G (shifted_bound_function_algebraic_independence_bounding G)
def bezout_from_domination : Prop := ∀ G G', level_relation 1 G G' → homogeneous_bezout_bound G'
def coefficient_bound_from_domination : Prop := ∀ G G', level_relation 1 G G' → homogeneous_bezout_bound G → bigraded_wronskian_height G'

end valuation_height_bounds_4.derivation_height_main
