import Proofs.adelic_height_polynomial
import Proofs.witt_vector_valuation_transfer
import Proofs.valuation_height_framework

noncomputable section

open Matrix IntermediateField Set derivation_approximation_framework transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)

namespace ideal_saturation_main_theorems.K

section Defs
variable (k : Type) {E : Type} [Field k] [Field E] [Algebra k E] {n m q : ℕ}

def good_tuple_definition (y : Fin q → E) (μ : ValuationSubring E → ℕ) : Prop := adjoin k (range y) = ⊤ ∧
  (∀ O, (∀ i, y i ∈ O) → μ O = 1) ∧ {O | ¬ (∀ i, y i ∈ O) ∧ μ O ≠ 0}.Finite

def bounded_degree_condition_witness_weighted_valuation (z : Fin n → E) (μ : ValuationSubring E → ℕ) (w : ∀ O : ValuationSubring E, O.ValueGroup)
    (π : (Fin m → Fin n) → E) : Prop := ∀ O (u : Fin n → E) i D, transcendence_basis_special_element k O u i → proper_analytic_action_data O (u i) → tangent_space_structure (k := k) u D → ∀ I,
  O.valuation (rel_prod_x π (fun s a => D (I s) (z a)) * u i ^ (wt I i - wt I i ⌈/⌉ μ O)) ≤ w O

variable {k}

def growth_param_conditions (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (x : Fin q → E) : Prop :=
  ∃ M > 0, ∃ g ≠ 0, type_g D μ M (fun O => (ht x O)⁻¹) g

def set_valuation_condition (D : Fin n → Derivation k E E) (μ : ValuationSubring E → ℕ) (𝒜 : Set (ValuationSubring E)) : Prop :=
  (∀ O ∈ 𝒜, ∃ (u : Fin n → E) (i : Fin n), transcendence_basis_special_element k O u i ∧ proper_analytic_action_data O (u i)) ∧ (∀ f, {O ∈ 𝒜 | f ∉ O}.Finite) ∧
    {O ∈ 𝒜 | ¬ ∀ j, good_matrix_predicate (D j) O univ}.Finite ∧ ∀ M g, (∀ O ∈ 𝒜, ∀ π, proper_analytic_action_data O π → tale_point_data D O M (g * π ^ (M - M ⌈/⌉ μ O)) 1) → type_g D μ M (fun _ => 1) g

variable {L : Type} [Field L] [Algebra k L] [Algebra E L]

structure derivation_frame_structure (O : ValuationSubring E) (μ : ℕ) (v : AbsoluteValue L ℝ) (F : Subfield L)
    (ξ : Fin n → Derivation k L L) : Prop where
  val : ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b
  sub : ∀ a, algebraMap E L a ∈ F
  keep : ∀ j, ∀ a ∈ F, ξ j a ∈ F ∧ (v a ≤ 1 → v (ξ j a) ≤ 1)
  comm : ∀ i j a, ξ i (ξ j a) = ξ j (ξ i a)
  frame : ∃ (u : Fin n → E) (i : Fin n) (D : Fin n → Derivation k E E) (s : L), transcendence_basis_special_element k O u i ∧ proper_analytic_action_data O (u i) ∧ tangent_space_structure u D ∧
    (∀ j a, ξ j (algebraMap E L a) = (if j = i then s else 1) * algebraMap E L (D j a)) ∧
    (∀ c : ℕ, v s ^ c ≤ v (algebraMap E L (u i)) ^ (c - c ⌈/⌉ μ)) ∧
      v s ^ max μ 1 = v (algebraMap E L (u i)) ^ (max μ 1 - max μ 1 ⌈/⌉ μ)

variable (k L) in
structure admissible_cover_structure (n : ℕ) (μ : ValuationSubring E → ℕ) where
  A : adelic_data E L
  O : A.P → ValuationSubring E
  F : A.P → Subfield L
  ξ : A.P → Fin n → Derivation k L L
  emb : ∀ p, A.e p = algebraMap E L
  germ : ∀ p, derivation_frame_structure (O p) (μ (O p)) (A.v p) (F p) (ξ p)

variable {μ : ValuationSubring E → ℕ}

def admissible_cover_structure.co (X : admissible_cover_structure k L n μ) (z : Fin n → E) (p : X.A.P) : Matrix (Fin n) (Fin n) L :=
  of fun j a => X.ξ p j (algebraMap E L (z a))

def admissible_cover_structure.conductor_sum (X : admissible_cover_structure k L n μ) (x : Fin q → E) : ℝ :=
  ∑ᶠ p, Real.log (⨆ i, X.A.v p (algebraMap E L (derivation_frame_existence.one_2 x i)))

structure derivation_lattice_structure (X : admissible_cover_structure k L n μ) {r : ℕ} (η : Fin r → Derivation k E E) (c : X.A.P → Matrix (Fin r) (Fin r) L)
    (ε : ℝ) : Prop where
  pos : 0 < ε
  ind : LinearIndependent E η
  adelic_gauge_prop : adelic_gauge_condition X.A c
  slope : height_bound_condition_derivation_valuation_framework X.A c univ (-ε)
  lattice : ∀ p i, ∃ κ : Fin n → L, (∀ j, κ j ∈ X.F p ∧ X.A.v p (κ j) ≤ 1) ∧
    ∀ a, ∑ j, κ j * X.ξ p j (algebraMap E L a) = ∑ j, c p i j * algebraMap E L (η j a)
  closed : ∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a

def cons_derivations {r : ℕ} {J : Type} [Fintype J] (η : Fin r → Derivation k E E) (a b : J → E) (w : List (Fin r)) : E :=
  ∑ j, a j * w.foldr (fun i f => η i f) (b j)

def theta_growth_bound {r : ℕ} (η : Fin r → Derivation k E E) (x : Fin q → E) : Prop := ∃ C : ℕ, ∀ (N : ℕ) (J : Type) [Fintype J]
  (a b : J → E), (∀ j, a j ∈ Submodule.span k (range (derivation_frame_existence.one_2 x)) ^ N ∧ b j ∈ Submodule.span k (range (derivation_frame_existence.one_2 x)) ^ N) →
    (∀ w : List (Fin r), w.length ≤ C * N → cons_derivations η a b w = 0) → ∀ w, cons_derivations η a b w = 0

end Defs

def induction_scheme_for_properties (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n q : ℕ) (_ : Fin n → E) (_ : Fin n → Derivation k E E)
    (_ : Fin q → E) (_ : ValuationSubring E → ℕ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E]
  [Algebra k E] (n q : ℕ) z D y μ, tangent_space_structure z D → good_tuple_definition k y μ → Q k E n q z D y μ

def atlas_data : Prop := induction_scheme_for_properties fun _ _ _ _ _ _ _ _ D _ μ => ∃ 𝒜, set_valuation_condition D μ 𝒜

def rational_cone_dichotomy : Prop := ∀ (P : Type) (Γ : AddSubgroup (P →₀ ℚ)) (H K : P →₀ ℚ), 0 ≤ H →
  (∀ p, ∃ γ ∈ Γ, ∃ c : ℕ, Finsupp.single p 1 ≤ γ + c • H) → (∃ N > 0, ∃ γ ∈ Γ, H ≤ γ + (N : ℕ) • K) ∨
    ∃ w : P → ℝ, (∀ p, 0 ≤ w p) ∧ (∀ γ ∈ Γ, (γ.sum fun p a => w p * a) = 0) ∧ (H.sum fun p a => w p * a) = 1 ∧
      (K.sum fun p a => w p * a) ≤ 0

def extension_of_nonarchimedean_valuation : Prop := ∀ (E L : Type) [Field E] [Field L] [Algebra E L] [Algebra.IsAlgebraic E L] (O : ValuationSubring E)
  (π : E) (w : ℝ), IsDiscreteValuationRing O → proper_analytic_action_data O π → 0 < w → ∃ v : AbsoluteValue L ℝ, IsNonarchimedean v ∧
    v (algebraMap E L π) = Real.exp (-w) ∧
      ∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b

def Germ : Prop := ∀ (k E L : Type) [Field k] [CharZero k] [Field E] [Field L] [Algebra k E] [Algebra k L] [Algebra E L]
  [IsScalarTower k E L] [IsAlgClosure E L] (n μ : ℕ) (O : ValuationSubring E) (u : Fin n → E) (i : Fin n)
  (v : AbsoluteValue L ℝ), field_extension_finitely_generated k E → transcendence_basis_special_element k O u i → proper_analytic_action_data O (u i) → IsNonarchimedean v →
  (∀ a b, v (algebraMap E L a) ≤ v (algebraMap E L b) ↔ O.valuation a ≤ O.valuation b) →
    ∃ (F : Subfield L) (ξ : Fin n → Derivation k L L), derivation_frame_structure O μ v F ξ

def extension_to_larger_index : Prop := induction_scheme_for_properties fun k E _ _ _ n _ z D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → growth_param_conditions D μ x ∨ ∃ X : admissible_cover_structure k (AlgebraicClosure E) n μ,
    adelic_gauge_condition X.A (X.co z) ∧ X.conductor_sum x = 1 ∧ degree_2 X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0

def induction_scheme_with_lattice (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n : ℕ) (_ : Fin n → E) (μ : ValuationSubring E → ℕ)
    (_ : admissible_cover_structure k (AlgebraicClosure E) n μ), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E]
  (n : ℕ) (z : Fin n → E) D μ (X : admissible_cover_structure k (AlgebraicClosure E) n μ), tangent_space_structure (k := k) z D → adelic_gauge_condition X.A (X.co z) →
    Q k E n z μ X

def derivation_independence_property : Prop := induction_scheme_with_lattice fun k E _ _ _ n z μ X => ∀ (l m : ℕ) (x : Fin l → E) (π : (Fin m → Fin n) → E), π ≠ 0 →
  bounded_degree_condition_witness_weighted_valuation k z μ (fun O => (ht x O)⁻¹) π → 0 < X.conductor_sum x → ¬ height_bound_condition_derivation_valuation_framework X.A (X.co z) univ 0

def nonzero_slope_implies_lattice_existence_derivation_valuation_framework_3 : Prop := induction_scheme_with_lattice fun k E _ _ _ n z _ X => degree_2 X.A (X.co z) (1 : Matrix (Fin n) (Fin n) E) ≤ 0 →
  ¬ height_bound_condition_derivation_valuation_framework X.A (X.co z) univ 0 → ∃ (r : ℕ) (η : Fin r → Derivation k E E) (c : _) (ε : ℝ), 0 < r ∧ r < n ∧ derivation_lattice_structure X η c ε

def combinatorial_structure_probabilistic_independence_bounds_2 : Prop := induction_scheme_with_lattice fun k E _ _ _ _ _ _ X => ∀ (r l : ℕ) (η : Fin r → Derivation k E E) c ε (x : Fin l → E),
  derivation_lattice_structure X η c ε → theta_growth_bound η x

def polynomial_growth_of_powers : Prop := ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n l : ℕ) (x : Fin l → E), Algebra.trdeg k E = n →
  ∃ C : ℕ, ∀ N, Module.finrank k ↥(Submodule.span k (range (derivation_frame_existence.one_2 x)) ^ N) ≤ C * (N + 1) ^ n

def induction_scheme_for_derivations (Q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E] (n r : ℕ) (_ : Fin n → E)
    (_ : Fin r → Derivation k E E), Prop) : Prop := ∀ (k E : Type) [Field k] [CharZero k] [Field E] [Algebra k E] (n r : ℕ)
  (z : Fin n → E) D (η : Fin r → Derivation k E E), tangent_space_structure (k := k) z D → LinearIndependent E η →
    (∀ i j, ∃ b : Fin r → E, ∀ a, η i (η j a) - η j (η i a) = ∑ l, b l * η l a) → Q k E n r z η

def Flat {k E : Type} [Field k] [Field E] [Algebra k E] {r : ℕ} (η : Fin r → Derivation k E E) (u : Fin (r + 1) → E) :
    Prop := ∃ P : MvPolynomial (Fin (r + 1)) E, P ≠ 0 ∧
  ∀ w, cons_derivations η (fun α : P.support => P.coeff α) (fun α => ∏ i, u i ^ α.1 i) w = 0

def noetherian_fiberwise_analysis : Prop := induction_scheme_for_derivations fun _ _ _ _ _ n r z η => theta_growth_bound η z → ∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)

def valuation_aeval_commutes : Prop := induction_scheme_for_derivations fun k E _ _ _ n r z η => (∀ f : Fin (r + 1) → Fin n, Flat η (z ∘ f)) →
  ∃ (Ω : IntermediateField k E) (y : Fin r → E) (D : Fin r → Derivation Ω E E), (∀ a ∈ Ω, ∀ i, η i a = 0) ∧ field_extension_finitely_generated k Ω ∧
    algebraic_elements_in_bottom Ω E ∧ tangent_space_structure y D

def iterative_approximation_estimates : Prop := entropy_method_data fun k Ω E _ _ _ _ _ _ => ∀ (n r m : ℕ) (z : Fin n → E) D (y : Fin r → E) D' μ w
  (π : (Fin m → Fin n) → E), tangent_space_structure (k := k) z D → tangent_space_structure (k := Ω) y D' → π ≠ 0 → bounded_degree_condition_witness_weighted_valuation k z μ w π →
    ∃ (m' : ℕ) (π' : (Fin m' → Fin r) → E), π' ≠ 0 ∧ bounded_degree_condition_witness_weighted_valuation Ω y μ w π'

def algebraic_element_valuation_property : Prop := induction_scheme_for_properties fun k E _ _ _ _ _ _ D _ μ => ∀ (l : ℕ) (x : Fin l → E),
  Algebra.IsAlgebraic (adjoin k (range x)) E → growth_param_conditions D μ x → abelian_module_periodicity_structure D μ

def universal_quantifier_over_field_tower (Q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] (d r q : ℕ)
    (_ : Fin d → Ω) (_ : Fin r → R) (_ : Fin r → Derivation Ω R R) (_ : Fin q → R) (_ : ValuationSubring R → ℕ), Prop) :
    Prop := ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra dual_algebraic_closure_Q Ω] [Algebra Ω R] [Algebra dual_algebraic_closure_Q R] [IsScalarTower dual_algebraic_closure_Q Ω R]
  (d r q : ℕ) t z D y μ, field_extension_finitely_generated dual_algebraic_closure_Q Ω → IsTranscendenceBasis dual_algebraic_closure_Q t → tangent_space_structure z D → algebraic_elements_in_bottom Ω R → good_tuple_definition Ω y μ → abelian_module_periodicity_structure D μ →
    Q Ω R d r q t z D y μ

def valuation_extension_with_triviality : Prop := universal_quantifier_over_field_tower fun Ω R _ _ _ _ _ _ _ _ t z D y μ => ∃ ν : valuation_function_type Ω R, graded_system dual_algebraic_closure_Q ν t z D ∧
  (∀ O, derivation_on_ideal_derivation_extension_algebraic Ω O → ν.one_2 O = μ O) ∧ ∀ (I L : Type) [Field L] [Algebra Ω L] ι O, (∀ i j, ι i (y j) ∈ O) → ν I L ι O = 1

def derivation_valuation_nonexistence (k : Type) {Ω R : Type} [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] {r : ℕ}
    (D : Fin r → Derivation Ω R R) (μ : ValuationSubring R → ℕ) : Prop := ∃ m > 0, ∃ (l : ℕ) (b : Fin l → R)
  (γ : ValuationSubring R → R), (∀ O, γ O ≠ 0 ∧ ((∀ i, b i ∈ O) → γ O = 1)) ∧ ∀ s : ℕ, ∃ G ≠ 0,
    type_g D μ (m * (s + 1)) (fun _ => 1) G ∧ ∀ O (n : ℕ) (u : Fin n → R) i, transcendence_basis_special_element k O u i → ¬ reduction_valuation_roth.Over Ω O →
      tale_point_data D O (m * (s + 1)) G (O.valuation (γ O))

def polynomial_membership_under_valuation : Prop := universal_quantifier_over_field_tower fun Ω R _ _ _ _ _ _ _ _ t z _ y _ => ∀ (l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
  ∃ (l' : ℕ) (b' : Fin l' → R), ∀ (m s : ℕ), universal_embedding_property dual_algebraic_closure_Q Ω R (Fin (s + 1)) fun L _ _ _ _ ι => ∀ (a : (Fin (s + 1) → Fin r) → Ω) D,
    tangent_space_structure (k := dual_algebraic_closure_Q) (derivation_approximation_framework.Z t z ι) D → (∀ O, derivation_on_ideal_derivation_extension_algebraic dual_algebraic_closure_Q O → (∀ i, algebraMap Ω L (b i) ∈ O) → (∀ i j, ι i (y j) ∈ O) →
      tale_point_data D O m (∑ J, a J • ∏ i, ι i (ψ (J i))) 1) → ∀ O : ValuationSubring R, reduction_valuation_roth.Over dual_algebraic_closure_Q O → (∀ i, b' i ∈ O) →
        ∑ J, a J • ∏ i, ψ (J i) ∈ O

def valuation_subring_compatibility_derivation_valuation_framework : Prop := char_zero_quantifier fun k _ => ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R]
  [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (y : κ → R)
  (D : κ → Derivation Ω R R), field_extension_finitely_generated k Ω → IsTranscendenceBasis k t → tangent_space_structure y D → algebraic_elements_in_bottom Ω R → ∀ (O : ValuationSubring R) i₀,
    transcendence_basis_special_element k O (Sum.elim (algebraMap Ω R ∘ t) y) (.inl i₀) → ∀ n, universal_embedding_property k Ω R (Fin (n + 1)) fun L _ _ _ _ ι =>
      let T := {O' : ValuationSubring L | transcendence_basis_special_element k O' (derivation_approximation_framework.Z t y ι) (.inl i₀) ∧ ∀ i, O'.comap (ι i : R →+* L) = O}
      (∀ (A : Type) [Fintype A] (f : A → Fin (n + 1) → R), (∀ O' ∈ T, ∑ a, ∏ i, ι i (f a i) ∈ O') → ∑ a, ∏ i, f a i ∈ O) ∧
        (proper_analytic_action_data O (algebraMap Ω R (t i₀)) → ∀ O' ∈ T, ∀ D, tangent_space_structure (k := k) (derivation_approximation_framework.Z t y ι) D → ∀ a, good_matrix_predicate (D a) O' univ)

def decomposition_data_ball_containment_transcendence : Prop := universal_quantifier_over_field_tower fun _ _ _ _ _ _ _ _ _ _ _ _ D _ μ => derivation_valuation_nonexistence dual_algebraic_closure_Q D μ

def nonexistence_under_flatness : Prop := induction_scheme_with_lattice fun k E _ _ _ _ _ μ X => ∀ (r : ℕ) (η : Fin r → Derivation k E E) c ε (Ω : IntermediateField k E)
  (y : Fin r → E) (D : Fin r → Derivation Ω E E), 0 < r → derivation_lattice_structure X η c ε → (∀ a ∈ Ω, ∀ i, η i a = 0) → tangent_space_structure y D → ¬ derivation_valuation_nonexistence k D μ

def main_valuation_theorem_finite_bertini_kolmogorov : Prop := induction_scheme_for_properties fun k E _ _ _ n _ z D _ μ => ∀ [Algebra dual_algebraic_closure_Q k] (l m : ℕ) (x : Fin l → E)
  (π : (Fin m → Fin n) → E), field_extension_finitely_generated dual_algebraic_closure_Q k → Algebra.IsAlgebraic (adjoin k (range x)) E → π ≠ 0 →
    bounded_degree_condition_witness_weighted_valuation k z μ (fun O => (ht x O)⁻¹) π → growth_param_conditions D μ x

def transcendence_degree_quantifier (Q : ∀ (k E K : Type) [Field k] [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] (_p _r : ℕ),
    Prop) : Prop := entropy_method_data fun k E K _ _ _ _ _ _ => field_extension_finitely_generated k K → ∀ p r : ℕ, Algebra.trdeg k E = p → Algebra.trdeg E K = r →
      Q k E K p r

def valuation_extension_compatibility : Prop := transcendence_degree_quantifier fun k E K _ _ _ _ _ _ p r => ∀ (h_valuation_subring_6 : ValuationSubring E) (u : Fin p → E) i, transcendence_basis_special_element k h_valuation_subring_6 u i →
  (∃ (O : ValuationSubring K) (w : Fin r → K), O.comap (algebraMap E K) = h_valuation_subring_6 ∧
    transcendence_basis_special_element k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)) ∧ ∀ (O : ValuationSubring K) (n : ℕ) (u' : Fin n → K) i',
      transcendence_basis_special_element k O u' i' → O.comap (algebraMap E K) = h_valuation_subring_6 → ∃ w : Fin r → K, transcendence_basis_special_element k O (Sum.elim (algebraMap E K ∘ u) w) (.inl i)

def derivation_extension_lattice_reduction : Prop := induction_scheme_height_bound_dynamical_systems fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i D π, transcendence_basis_special_element k O u i → tangent_space_structure (k := k) u D → proper_analytic_action_data O π → ∀ j a,
  (if j = i then u i else 1) * D j a / a ∈ O ∧ (a ∈ O → (if j = i then u i / π else 1) * D j a ∈ O)

def all_splitting_conditions {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K) (e : ℕ) : Prop := ∀ π₀ π,
  proper_analytic_action_data (O.comap (algebraMap E K)) π₀ → proper_analytic_action_data O π → O.valuation (algebraMap E K π₀) = O.valuation π ^ e

def valuation_subring_transcendence_property : Prop := transcendence_degree_quantifier fun k E K _ _ _ _ _ _ p _ => ∀ (m q : ℕ) (τ : Fin p → E) (π : (Fin m → Fin p) → E)
  (y : Fin q → E) (ℬ : Set (ValuationSubring K)), IsTranscendenceBasis k τ → adjoin k (range y) = ⊤ → range τ ⊆ range y →
  range π ⊆ range y → ℬ.Finite → (∀ O ∈ ℬ, (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), transcendence_basis_special_element k O u i) ∧
    ¬ ∀ i, algebraMap E K (y i) ∈ O) → (∀ O : ValuationSubring K, derivation_frame_existence.Over k O →
      integral_condition_over_base k O {z | O ∈ ℬ → O.valuation z = 1} (algebraMap E K ∘ τ) (algebraMap E K ∘ π)) →
  ∃ μ, good_tuple_definition k y μ ∧ bounded_degree_condition_witness_weighted_valuation k τ μ (fun O => (ht τ O)⁻¹) π ∧
    ∀ O ∈ ℬ, ∃ e, all_splitting_conditions (E := E) O e ∧ 0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e

def exterior_power_derivations : Prop := transcendence_degree_quantifier fun k E K _ _ _ _ _ _ p _ => ∀ (q : ℕ) (τ : Fin p → E) D (y : Fin q → E)
  (A : Subalgebra k K) [IsFractionRing A K], tangent_space_structure (k := k) τ D → A.FG → ∃ ℬ : Set (ValuationSubring K), ℬ.Finite ∧
    (∀ O ∈ ℬ, (A : Set K) ⊆ O ∧ (∃ (n : ℕ) (u : Fin n → K) (i : Fin n), transcendence_basis_special_element k O u i) ∧ ¬ ∀ i, algebraMap E K (y i) ∈ O) ∧
    ∀ μ M g (δ : Fin p → Derivation k K K), good_tuple_definition k y μ → (∀ O ∈ ℬ, ∃ e, all_splitting_conditions (E := E) O e ∧
      0 < μ (O.comap (algebraMap E K)) ∧ μ (O.comap (algebraMap E K)) ≤ e) → type_g D μ M (fun _ => 1) g →
      (∀ i, ∀ a ∈ A, δ i a ∈ A) → IsIntegral A (algebraMap E K g * wronskian_2x2 δ (algebraMap E K ∘ τ) ^ M)

def algebraic_independence_valuation_condition : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (p m : ℕ) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), field_extension_finitely_generated k K → AlgebraicIndependent k τ →
  (∀ O : ValuationSubring K, derivation_frame_existence.Over k O → integral_condition_over_base k O univ τ π) → ∀ I, IsAlgebraic (adjoin k (range τ)) (π I)

def multi_subalgebra_valuation_integrality : Prop := ∀ (K : Type) [Field K] [Algebra dual_algebraic_closure_Q K] (p m c : ℕ) (A : Fin c → Subalgebra dual_algebraic_closure_Q K)
  [∀ ν, IsFractionRing (A ν) K] (τ : Fin p → K) (π : (Fin m → Fin p) → K), field_extension_finitely_generated dual_algebraic_closure_Q K → (∀ ν, (A ν).FG) →
  AlgebraicIndependent dual_algebraic_closure_Q τ → π ≠ 0 → (∀ O : ValuationSubring K, derivation_frame_existence.Over dual_algebraic_closure_Q O →
    integral_condition_over_base dual_algebraic_closure_Q O {z | (∃ ν, (A ν : Set K) ⊆ O) → O.valuation z = 1} τ π) → ∃ (M : ℕ) (f : K), 0 < M ∧ f ≠ 0 ∧
    (∀ O : ValuationSubring K, derivation_frame_existence.Over dual_algebraic_closure_Q O → ∃ (h : Fin p → K) (N : Matrix (Fin p) (Fin p) K), (∀ b, h b ≠ 0 ∧
      ∀ D : Derivation dual_algebraic_closure_Q K K, ∑ a, N b a * D (τ a) = D (h b) / h b) ∧
        ∀ i, O.valuation (f * derivation_frame_existence.one_2 τ i) ≤ O.valuation N.det ^ M) ∧
    ∀ ν (δ : Fin p → Derivation dual_algebraic_closure_Q K K), (∀ i, ∀ a ∈ A ν, δ i a ∈ A ν) →
      ∀ i, IsIntegral (A ν) (f * derivation_frame_existence.one_2 τ i * wronskian_2x2 δ τ ^ M)

def finite_set_valuation_frame_property : Prop := ∀ (K : Type) [Field K] [CharZero K] (p m : ℕ) (𝒯 : Set (Set K)) (τ : Fin p → K)
  (π : (Fin m → Fin p) → K), field_extension_finitely_generated ℚ K → 𝒯.Finite → (∀ T ∈ 𝒯, T.Finite ∧ adjoin ℚ T = ⊤) → AlgebraicIndependent ℚ τ → π ≠ 0 →
  (∀ O : ValuationSubring K, derivation_frame_existence.Over ℚ O → integral_condition_over_base ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ π) →
    ∃ (M : ℕ) (f : K), f ≠ 0 ∧ ∀ O : ValuationSubring K, derivation_frame_existence.Over ℚ O →
      ∃ ρ, derivation_frame_existence.Frame ℚ O {z | (∃ T ∈ 𝒯, T ⊆ O) → O.valuation z = 1} τ ρ ∧ ∀ i, f * derivation_frame_existence.one_2 τ i * ρ ^ M ∈ O

end ideal_saturation_main_theorems.K
