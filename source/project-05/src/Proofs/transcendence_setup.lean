module
public import Proofs.additive_subgroup_approximation
public import Proofs.ramification_galois_descent
public import Proofs.parametrized_height_bounds
public import Proofs.height_bound_conjecture

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main
open NumberField Height Module MvPolynomial bounded_height_framework.V.algebraic_independence_bounding

def derivation_height_bounds (G : ℕ → ℕ) : Prop :=
  size_bound_class.entropy_admissibility G ∧ Field.jacobian_determinant_nonvanishing ∧ Field.field_nonvanishing_polynomial G ∧ Field.field_integral_bound G ∧ Field.field_height_bound_field_extension_transfer G ∧
    height_bound_from_witness G ∧ parametrized_height_bounds.log_height_bounds_2 G ∧ parametrized_height_bounds.auxiliary_polynomial_construction_parametrized_height_bounds_2 G ∧ height_bound_implication_chain.valuation_derivation_height_inequality G

namespace number_field_setup
variable (S : number_field_setup)

def setup_satisfies_conditions (g : ℕ) (θ : S.k) : Prop := ∃ _ : Fintype S.ι, bounded_complexity_condition_derivation_height_main g θ S.ρ S.ω ∧ S.G.polynomial_evaluation_condition_derivation_height_main g θ

def good_tuple_condition_transcendence_setup (g : ℕ) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] (δ : S.G.pointed_stalk_hom L) (o : Fin (S.r + 1))
    (b : Fin (S.r + 1) → L) (T : Finset (Fin (S.r + 1))) : Prop :=
  S.ω.base_point_condition o b ∧ δ.compatibility_condition_extension_data_boundedness b ∧ AlgebraicIndependent S.E (fun t : T => b t) ∧ ∀ l, bounded_dependence_with_constant g (fun t : T => b t) (b l)

structure transcendence_data_transcendence_setup (g : ℕ) (θ : S.k) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω) (C : Type) [Field C]
    [Algebra C Ω] where
  a : ℕ
  u : Fin a → C
  T : Finset (Fin (S.r + 1))
  p : ℕ
  lam : Fin p → Fin S.ω.g → S.E
  rename_to_expanded_vars_extension_existence_and_growth_bounds : S.ω.base_point_condition o ξ
  map_4 : P.compatibility_condition_extension_data_boundedness ξ
  card : a + p + S.r + 1 ≤ g
  basis : IsTranscendenceBasis ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t)
  closure : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x
  size : ∀ l, bounded_dependence_with_constant g (Sum.elim (fun i => algebraMap C Ω (u i)) fun t : T => ξ t) (ξ l)
  quot : ∀ i, bounded_rational_expression g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap C Ω (u i))
  bounded_algebraic_dependence_2 : ∀ i b, bounded_algebraic_dependence g (fun _ : Unit => lam i b) ∧
    bounded_rational_expression g (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) (algebraMap S.E Ω (lam i b))
  stationary : ∀ D, determinant_height_bound (fun D : Derivation S.E Ω Ω => S.derivation_component D P) D ↔ ∀ i, D (algebraMap C Ω (u i)) = 0
  kernel : ∀ D : Derivation S.E Ω Ω,
    (∀ i, D (algebraMap C Ω (u i)) = 0) ↔ ∀ i, ∑ b, lam i b • S.derivation_component D P b = 0
  constant : ∀ v : Fin S.ω.g → S.E,
    (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.derivation_component D P = fun b => algebraMap S.E Ω (v b)

end number_field_setup

variable (G G' : ℕ → ℕ)

def algebraic_independence_and_fast_growing_iterates : Prop :=
  ∀ (g : ℕ) (ι E : Type) [Fintype ι] [Field E] [CharZero E] (x : ι → E), Fintype.card ι ≤ g + 1 →
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra E Ω) (W : ι → Ω) (T : Finset ι),
      g ≤ m ∧ G^[50] m ≤ G' g ∧ def_specialization E W x ∧ IsTranscendenceBasis E (fun t : T => W t) ∧
      (∀ i, bounded_dependence_with_constant m (fun t : T => W t) (W i)) ∧
      ∀ h : MvPolynomial ι ℤ, bounded_height_number_field_structure (G^[50] m) h → aeval W h ≠ 0 → aeval x h ≠ 0

def polynomial_root_preservation : Prop :=
  ∀ (E : alg_indep_data_algebraic_independence_bounding) (g : ℕ) (R : Polynomial E.K) (x : E.K), Fintype.card E.τ ≤ g → R ≠ 0 → R.natDegree ≤ g →
    (∀ i, bounded_dependence_with_constant g E.y (R.coeff i)) → R.eval x = 0 → bounded_dependence_with_constant (G g) E.y x

def affine_linear_polynomial : Prop :=
  ∀ (g : ℕ) (Ω C τ τ' ι : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω] [Fintype τ]
    [Fintype τ'] [Fintype ι] (u : τ → C) (t : τ' → Ω) (w : ι → Ω),
    Fintype.card τ + Fintype.card τ' + Fintype.card ι ≤ g →
    AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (u i)) t) →
    (∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen fun i => algebraMap C Ω (u i)) x) →
    (∀ l, bounded_dependence_with_constant g (Sum.elim (fun i => algebraMap C Ω (u i)) t) (w l)) →
    ∃ a : MvPolynomial τ' ℤ, a ≠ 0 ∧ a.totalDegree ≤ G g ∧ ∀ (g' : ℕ) (c : τ' → ℕ), g ≤ g' → (∀ i, c i ≤ g') →
      eval (fun i => (c i : ℤ)) a ≠ 0 → ∃ w' : ι → C, (∀ l, bounded_dependence_with_constant (G g') u (w' l)) ∧
        def_specialization C (Sum.elim t w) (Sum.elim (fun i => (c i : C)) w')

def existence_of_good_extension : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.good_point_condition_good_points_derivations o ζ →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (h_q : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
      S.good_tuple_condition_transcendence_setup (G g) Z orthogonal_pair_l h_q T₀ ∧ S.frobenius_twisted_vector Z = Set.univ

def intermediate_field_existence_derivation_height_main : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.pointed_stalk_hom Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (T : Finset (Fin (S.r + 1))), S.good_tuple_condition_transcendence_setup g P o ξ T → IsTranscendenceBasis S.E (fun t : T => ξ t) →
    ∃ C : IntermediateField S.E Ω, Nonempty (S.transcendence_data_transcendence_setup (G g) θ P o ξ C)

def derivation_decomposition_derivation_height_main : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.pointed_stalk_hom Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C),
    ∃ (Q : S.G.pointed_stalk_hom C) (η : Fin (S.r + 1) → C) (H : AddSubgroup (S.G.pointed_stalk_hom S.E)) (δ : S.G.pointed_stalk_hom Ω)
      (o' : Fin (S.r + 1)) (b : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      S.ω.base_point_condition o η ∧ Q.compatibility_condition_extension_data_boundedness η ∧ (∀ l, bounded_dependence_with_constant (G g) Γ.u (η l)) ∧ def_specialization C ξ η ∧
      δ = P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q ∧ S.frobenius_twisted_vector δ = H ∧ H ≤ S.stabilizer_subgroup_transcendence_setup P ∧
      S.good_tuple_condition_transcendence_setup (G g) δ o' b T

def polynomial_root_transfer_derivation_height_main : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀ → S.frobenius_twisted_vector Z = Set.univ →
    ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (δ : S.G.pointed_stalk_hom L) o b T,
    S.good_tuple_condition_transcendence_setup g δ o b T →
    ∃ (R : Fin (S.r + 1) → Polynomial (MvPolynomial (Fin (S.r + 1)) ℤ)) (K₁ : Type) (_ : Field K₁)
      (_ : Algebra S.k K₁) (_ : Algebra S.E K₁) (κ : S.G.pointed_stalk_hom K₁),
      (∀ l, poly_of_mv_poly_bounded_bounded_model_framework (G g) (R l) ∧ aeval ζ (R l).leadingCoeff ≠ 0) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.pointed_stalk_hom M) x,
        X.compatibility_condition_extension_data_boundedness x → x orthogonal_pair_l = 1 →
        (∀ (η : S.G.pointed_stalk_hom M) y, κ.structure_equivalence_under_substitution S.E η → δ.structure_equivalence_under_substitution S.E (X - η) → η.compatibility_condition_extension_data_boundedness y → y orthogonal_pair_l = 1 →
          ∀ l, (R l).eval₂ (aeval x).toRingHom (y l) = 0) ∧
        (IsAlgClosed M → (∀ l, aeval x (R l).leadingCoeff ≠ 0) → ∃ (η : S.G.pointed_stalk_hom M) (y : Fin (S.r + 1) → M),
          κ.structure_equivalence_under_substitution S.E η ∧ δ.structure_equivalence_under_substitution S.E (X - η) ∧ η.compatibility_condition_extension_data_boundedness y ∧ y orthogonal_pair_l = 1)

def nonvanishing_witness_decomposition : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀ → S.frobenius_twisted_vector Z = Set.univ →
    ∀ q : MvPolynomial (Fin (S.r + 1)) ℤ, bounded_height_number_field_structure g q → aeval ζ q ≠ 0 →
    ∃ (N : ℕ) (s : Fin N → S.G.pointed_stalk_hom S.E) (y : Fin N → Fin (S.r + 1) → S.E), N ≤ G g ∧
      (∀ j, (s j).compatibility_condition_extension_data_boundedness (y j) ∧ ∀ l, bounded_algebraic_dependence (G g) fun _ : Unit => y j l) ∧
      ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.pointed_stalk_hom M),
        ∃ j, ∀ τ, ∃ x, (X - S.const M (S.base_tag_true τ (s j))).compatibility_condition_extension_data_boundedness x ∧ x orthogonal_pair_l = 1 ∧ aeval x q ≠ 0

def valuation_ring_witness : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (K₀ : Type) [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (Z : S.G.pointed_stalk_hom K₀) (orthogonal_pair_l : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀) (T₀ : Finset (Fin (S.r + 1))),
    S.good_tuple_condition_transcendence_setup g Z orthogonal_pair_l ζ T₀ → S.frobenius_twisted_vector Z = Set.univ →
    ∀ (Ω C : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] [Algebra C Ω]
    [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] (P : S.G.pointed_stalk_hom Ω) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → Ω)
    (Γ : S.transcendence_data_transcendence_setup g θ P o ξ C),
    ∃ (N : ℕ) (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C), N ≤ G g ∧
      (∀ j, 0 < n j ∧ n j ≤ G g ∧ S.ω.base_point_condition (o' j) (y j) ∧ (∀ l, bounded_dependence_with_constant (G g) Γ.u (y j l) ∧
        algebraMap C Ω (y j l) ∈ gen fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) ∧
        ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C), (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
          ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.gen_element_of_index_schanuel_main_existence b (o' j) (y j) D') =
            n j • ∑ b, Γ.lam i b • S.derivation_component D P b) ∧
      ∀ O : ValuationSubring Ω, (∀ c, algebraMap S.E Ω c ∈ O) → minimal_at_v S.ω.Λ O ξ →
        ∃ j, minimal_at_v S.ω.Λ O fun l => algebraMap C Ω (y j l)

def dominant_coordinate_at_place {r : ℕ} (Λ : Fin (r + 1) → Finset (Fin (r + 1))) {F : Type} [Field F] [NumberField F]
    (w : FinitePlace F) (x : Fin (r + 1) → F) : Prop :=
  ∃ o, Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, w (x l) ≤ w (x o)

def place_transfer_via_polynomial : Prop :=
  ∀ (E : alg_indep_data_algebraic_independence_bounding) (g r N : ℕ) (Λ : Fin (r + 1) → Finset (Fin (r + 1))) (ξ : Option (Fin N) × Fin (r + 1) → E.K),
    E.good_tuple_structure_truncated_gauge_approximation g ξ → (∀ O : ValuationSubring E.K, (∀ c : ℚ, (c : E.K) ∈ O) → minimal_at_v Λ O (fun l => ξ (none, l)) →
      ∃ j, minimal_at_v Λ O fun l => ξ (some j, l)) →
    ∃ (h : MvPolynomial (Option (Fin N) × Fin (r + 1)) ℤ) (R : ℕ), bounded_height_number_field_structure (G g) h ∧ aeval ξ h ≠ 0 ∧ 0 < R ∧
      R ≤ G g ∧ ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin N) × Fin (r + 1) → F), structure_equivalence_under_substitution ξ x →
        aeval x h ≠ 0 → ∀ w : FinitePlace F, w R = 1 → dominant_coordinate_at_place Λ w (fun l => x (none, l)) →
          ∃ j, dominant_coordinate_at_place Λ w fun l => x (some j, l)

def schwarz_lemma_auxiliary_bound : Prop :=
  ∀ (S : number_field_setup) (g : ℕ) (θ : S.k), S.setup_satisfies_conditions g θ → ∀ (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (a N p : ℕ) (u : Fin a → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C),
    0 < N → a + N + p ≤ g → AlgebraicIndependent ℚ u → (∀ i, bounded_dependence_with_constant g u (y i)) →
    (∀ i, bounded_algebraic_dependence g fun _ : Unit => lam i) →
    (∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.base_point_condition (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.gen_element_of_index_schanuel_main_existence b (o j) (fun l => y (j, l)) D = n j • w D i) →
    (∀ D, determinant_height_bound w D → D = 0) →
    let W : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → C :=
      fun i => i.elim (algebraMap S.k C θ) (Sum.elim (fun i => algebraMap S.E C (lam i)) y)
    ∃ h : MvPolynomial _ ℤ, bounded_height_number_field_structure (G g) h ∧ aeval W h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), structure_equivalence_under_substitution W x → aeval x h ≠ 0 →
      ∀ T : Finset (FinitePlace F), (∀ v ∉ T, ∃ j, dominant_coordinate_at_place S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G g * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def step_base_height_bound_derivation_height_main_3 : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → algebraic_independence_and_fast_growing_iterates G G'
def step_base_auxiliary_bound : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → polynomial_root_preservation G'
def step_base_weak_bound : Prop := ∀ G G', level_relation 1 G G' → affine_linear_polynomial G'
def step_conditional_height_bound_derivation_height_main_3 : Prop := divisibility_closure_condition → ∀ G G', good_function_structure_probabilistic_independence_bounds G → algebraic_independence_and_fast_growing_iterates G G' → existence_of_good_extension G'
def transcendence_derivation_height : Prop := derivation_kernel_is_intermediate_field → ∀ G G', level_relation 1 G G' → derivation_height_bounds G → intermediate_field_existence_derivation_height_main G'
def step_conditional_strong_bound : Prop :=
  conjugate_difference_condition → polynomial_map_valuation → ∀ G G', level_relation 1 G G' → derivation_height_bounds G → affine_linear_polynomial G → derivation_decomposition_derivation_height_main G'
def step_unconditional_bound_a : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → affine_linear_polynomial G → polynomial_root_transfer_derivation_height_main G'
def step_unconditional_bound_b : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → affine_linear_polynomial G → nonvanishing_witness_decomposition G'
def galois_valuation_approximation_2 : Prop := polynomial_map_valuation → def_main_prop_9 → ∀ G G', level_relation 1 G G' → derivation_height_bounds G → polynomial_root_preservation G → derivation_decomposition_derivation_height_main G →
  polynomial_root_transfer_derivation_height_main G → nonvanishing_witness_decomposition G → valuation_ring_witness G'
def step_base_bound : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → place_transfer_via_polynomial G'
def schanuel_main_existence_2 : Prop := ∀ G G', level_relation 1 G G' → derivation_height_bounds G → schwarz_lemma_auxiliary_bound G'
def schur_vanishing_and_height_bounds : Prop := ∀ G G' G'', level_relation 1 G G' → level_relation 1 G' G'' → derivation_height_bounds G → algebraic_independence_and_fast_growing_iterates G G' →
  existence_of_good_extension G → intermediate_field_existence_derivation_height_main G → derivation_decomposition_derivation_height_main G → valuation_ring_witness G → place_transfer_via_polynomial G → schwarz_lemma_auxiliary_bound G →
  height_bound_main_property G'' (shifted_bound_function_algebraic_independence_bounding G'')

end valuation_height_bounds_4.derivation_height_main
