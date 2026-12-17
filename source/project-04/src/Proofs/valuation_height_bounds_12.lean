import Proofs.derivation_valuation_bound_5
import Proofs.valuation_ring_extension
import Proofs.transcendental_derivation_valuation
import Proofs.finite_place_norm_bounds
import Proofs.finite_place_conductor
import Proofs.differential_order_condition

set_option autoImplicit false
noncomputable section
namespace valuation_height_framework
open IntermediateField E291425 reduction_valuation_roth derivation_approximation_framework GT Set NumberField Module Height
open Real (log posLog)
section feasible_set_def
variable {k E F : Type} [Field k] [Field E] [Algebra k E] [Field F]
def cross_term_type (v : surjective_valuation_structure k E) (ζ : E) : Prop := v.to_fin_conversion ζ < 0 ∧ ∀ v' : surjective_valuation_structure k E, v' ≠ v → v'.valuation_bound_by_exp ζ 0
variable (k) in
def join_of_ring_hom_ranges (t ω : E) (d : ℕ) : Prop := ∀ v : surjective_valuation_structure k E, v.valuation_bound_by_exp ω (d * min (v.to_fin_conversion t) 0)
def lam (ζ : surjective_valuation_structure k E → E) (p : E → F) (w : AbsoluteValue F ℝ) (v : surjective_valuation_structure k E) : ℝ := posLog (w (p (ζ v))) / (-v.to_fin_conversion (ζ v) : ℤ)
def entropy_height_bounds [NumberField F] (ζ : surjective_valuation_structure k E → E) (p : E → F) (v : surjective_valuation_structure k E) : ℝ := logHeight₁ (p (ζ v)) / (-v.to_fin_conversion (ζ v) : ℤ)
open Classical in
def implies_loc {σ : Type} (j : E) (u : σ → E) (v : surjective_valuation_structure k E) : ℤ := -v.to_fin_conversion j - if ∃ i, v.to_fin_conversion (u i) ≠ 0 then 1 else 0
def bounded_height_via_log_composition {B σ : Type} [NumberField F] (p : E → F) (j : B → E) (u : B → σ → E) (a : InfinitePlace F → B) (b : FinitePlace F → B) : ℝ :=
  height_correction_sum (fun w => log (norm_from_origin w)) (p ∘ j) (fun β i => p (u β i)) a b
variable (k E)
def witt_congruence_pair (q : ∀ (F : Type) [Field F], (E → F) → AbsoluteValue F ℝ → ℝ → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] (p : E → F) (w : AbsoluteValue F ℝ), valuation_ring_structure ℤ G p → (IsNonarchimedean w ∨ w 2 = 2) →
    q F p w C (C * (posLog (w 2) + ∑ c ∈ T, posLog (w (p (algebraMap k E c)))))
def bounded_valuation_family (q : ∀ (F : Type) [Field F] [NumberField F], (E → F) → ℝ → Prop) : Prop := ∃ (G : Finset E) (T : Finset k) (C : ℕ),
  ∀ (F : Type) [Field F] [NumberField F] (p : E → F), valuation_ring_structure ℤ G p → q F p (C * (finrank ℚ F + ∑ c ∈ T, logHeight₁ (p (algebraMap k E c))))
end feasible_set_def
def alg_closed_field_property (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], Prop) : Prop :=
  ∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [transcendental_extension_class_derivation_conductor_valuation k E], q k E
def fintype_indexed_property (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], E → Prop) : Prop := alg_closed_field_property fun k E _ _ _ => ∀ t : E, Transcendental k t → q k E t
def ring_map_uniform_bound (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (q : ℕ → ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (R → E) → ℕ → Prop) : Prop :=
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ), alg_closed_field_property fun k E _ _ _ => ∀ p : R → E, valuation_ring_structure ℤ G p → q C k E p (∑ c ∈ T, max_fiber_cardinality k (p (algebraMap Ω R c)))

def linear_independent_valuation_bound_valuation_height_framework : Prop := fintype_indexed_property fun k E _ _ _ t => ∀ (ω : Fin (max_fiber_cardinality k t) → E) (d : Fin (max_fiber_cardinality k t) → ℕ), LinearIndependent k⟮t⟯ ω → (∀ j, join_of_ring_hom_ranges k t (ω j) (d j)) →
  ∀ D : surjective_valuation_structure k E →₀ ℕ, ∃ f : Fin (D.degree + max_fiber_cardinality k t - ∑ j, d j) → E, LinearIndependent k f ∧ ∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (-D v)
def valuation_dimension_property : Prop := alg_closed_field_property fun k E _ _ _ => (∀ D : surjective_valuation_structure k E →₀ ℕ, (∃ f : Fin (D.degree + 1 - defect_of_curve k E) → E, LinearIndependent k f ∧ ∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (-D v)) ∧
    (∀ n (f : Fin n → E), LinearIndependent k f → (∀ i (v : surjective_valuation_structure k E), v.valuation_bound_by_exp (f i) (-D v)) → n ≤ D.degree + 1) ∧
    ∀ D' : surjective_valuation_structure k E →₀ ℕ, defect_of_curve k E + D'.degree ≤ D.degree → ∃ f ≠ (0 : E), ∀ v : surjective_valuation_structure k E, v.valuation_bound_by_exp f (D' v - D v)) ∧
  (∀ v : surjective_valuation_structure k E, ∃ ζ, cross_term_type v ζ ∧ max_fiber_cardinality k ζ ≤ defect_of_curve k E + 1) ∧ ∀ t : E, Transcendental k t → ∀ (ω : Fin (max_fiber_cardinality k t) → E) (d : Fin (max_fiber_cardinality k t) → ℕ),
    LinearIndependent k⟮t⟯ ω → (∀ j, join_of_ring_hom_ranges k t (ω j) (d j)) → defect_of_curve k E + max_fiber_cardinality k t ≤ ∑ j, d j + 1
def valuation_basis_expansion : Prop := fintype_indexed_property fun k E _ _ _ t => ∃ (ω : Fin (max_fiber_cardinality k t) → E) (d : Fin (max_fiber_cardinality k t) → ℕ), LinearIndependent k⟮t⟯ ω ∧ (∀ j, join_of_ring_hom_ranges k t (ω j) (d j)) ∧
  ∑ j, d j + 1 ≤ defect_of_curve k E + max_fiber_cardinality k t ∧ ∀ r f, join_of_ring_hom_ranges k t f r → ∃ c : Fin (max_fiber_cardinality k t) → Polynomial k, f = ∑ j, Polynomial.aeval t (c j) * ω j ∧ ∀ j, c j ≠ 0 → (c j).natDegree + d j ≤ r
def prop_intermediate_field_decomposition : Prop := fintype_indexed_property fun k E _ _ _ t => ∀ a d, join_of_ring_hom_ranges k t a d → ∃ τ : Polynomial k, τ.natDegree ≤ d ∧ (Algebra.trace k⟮t⟯ E a : E) = Polynomial.aeval t τ
def valuation_extension_property_valuation_height_framework : Prop := alg_closed_field_property fun k E _ _ _ => ∀ S : Finset (surjective_valuation_structure k E), 2 * defect_of_curve k E + S.card ≤ 2 → ∃ (E' : Type) (_ : Field E') (_ : Algebra k E') (_ : transcendental_extension_class_derivation_conductor_valuation k E')
  (φ : E →ₐ[k] E') (S' : Finset (surjective_valuation_structure k E')), rank_in_subset φ = 2 ∧ 2 * defect_of_curve k E' + S'.card ≤ 2 ∧ ∀ v ∈ S, ∀ w : surjective_valuation_structure k E', (∀ u, v.valuation_bound_by_exp u 0 → w.valuation_bound_by_exp (φ u) 0) → w ∈ S'
def homogeneous_poly_vanishing_closure : Prop := alg_closed_field_property fun k E _ _ _ => alg_hom_eval k E = 2 - 2 * defect_of_curve k E

def zilber_pink_proof : Prop := alg_closed_field_property fun k E _ _ _ => ∀ (Y : Finset E) (a : E), (∀ v : surjective_valuation_structure k E, (∀ y ∈ Y, v.valuation_bound_by_exp y 0) → v.valuation_bound_by_exp a 0) →
  witt_congruence_pair k E fun _ _ p w C e => posLog (w (p a)) ≤ C * ∑ y ∈ Y, posLog (w (p y)) + e
def universal_quantifier_over_valuations (q : ∀ (k E : Type) [Field k] [Field E] [Algebra k E], (surjective_valuation_structure k E → E) → Prop) : Prop := alg_closed_field_property fun k E _ _ _ => ∀ ζ, (∀ v, cross_term_type v (ζ v)) → q k E ζ
def approximation_property_valuation_height_framework : Prop := universal_quantifier_over_valuations fun k E _ _ _ ζ => ∀ (S : Finset (surjective_valuation_structure k E)) (Y : Finset E), (∀ f ∈ Y, f ≠ 0 ∧ ∀ v ∉ S, v.to_fin_conversion f = 0) → witt_congruence_pair k E fun _ _ p w _ e =>
  (∀ f ∈ Y, p f ≠ 0 ∧ |log (w (p f)) + ∑ v ∈ S, v.to_fin_conversion f * lam ζ p w v| ≤ e) ∧ ∀ v ∈ S, ∀ v' ∈ S, v ≠ v' → min (lam ζ p w v) (lam ζ p w v') ≤ e
def continuity_estimate : Prop := universal_quantifier_over_valuations fun k E _ _ _ ζ => ∀ (v₀ v : surjective_valuation_structure k E) (y : E), ∀ δ > (0 : ℝ), bounded_valuation_family k E fun _ _ _ p e =>
  |entropy_height_bounds ζ p v - entropy_height_bounds ζ p v₀| ≤ δ * entropy_height_bounds ζ p v₀ + e ∧ |logHeight₁ (p y) - max_fiber_cardinality k y * entropy_height_bounds ζ p v₀| ≤ δ * entropy_height_bounds ζ p v₀ + e
def parametrized_sum_bound : Prop := universal_quantifier_over_valuations fun k E _ _ _ ζ => ∀ (B σ : Type) [Fintype B] [Fintype σ] (j : B → E) (u : B → σ → E) (b : surjective_valuation_structure k E → B) (S : Finset (surjective_valuation_structure k E)),
  (∀ β, j β ≠ 0 ∧ (∀ i, u β i ≠ 0) ∧ ∀ v ∉ S, v.to_fin_conversion (j β) = 0 ∧ ∀ i, v.to_fin_conversion (u β i) = 0) → bounded_valuation_family k E fun _ _ _ p e =>
    ∃ a b', ∑ v ∈ S, implies_loc (j (b v)) (u (b v)) v * entropy_height_bounds ζ p v ≤ bounded_height_via_log_composition p j u a b' + e
def height_amplification_under_independence : Prop := ∀ (F₀ : Type) [Field F₀] [NumberField F₀] (n : ℕ) (M : ℝ), 0 < n → ∃ C : ℝ, ∀ (A : Type) [CommRing A] [Algebra F₀ A] (ω : Basis (Fin n) F₀ A) (r : Fin n → ℝ),
  (∀ i, IsIntegral ℤ (ω i) ∧ 1 ≤ r i) → Algebra.discr F₀ ω ≠ 0 → (∀ (s : F₀ →+* ℂ) i j, ‖s (Algebra.trace F₀ A (ω i * ω j))‖ ≤ M * (r i * r j)) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F₀ F) (_ : A →ₐ[F₀] F), finrank F₀ F ≤ n ∧
      n * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * ∑ i, log (r i) + C)
def specialization_discriminant_bound_valuation_height_framework : Prop := fintype_indexed_property fun k E _ _ _ t => ∀ (G : Finset E) (T : Finset k), ∃ C b₀ : ℕ, ∀ b ≥ b₀, ∃ (F : Type) (_ : Field F) (_ : NumberField F) (p : E → F),
  valuation_ring_structure ℤ G p ∧ p t = b ∧ finrank ℚ F ≤ C ∧ (∀ c ∈ T, logHeight₁ (p (algebraMap k E c)) ≤ C) ∧
    max_fiber_cardinality k t * log |(discr F : ℝ)| ≤ finrank ℚ F * (2 * (defect_of_curve k E + max_fiber_cardinality k t - 1 : ℕ) * log b + C)
def lie_algebra_padic_definitions : Prop := alg_closed_field_property fun k E _ _ _ => ∀ (B σ ι : Type) [Fintype B] [Fintype σ] [Fintype ι] (j : B → E) (u : B → σ → E) (y : ι → E) (e : ι → ℝ) (C : ℕ) (c : ℕ → ℝ)
  (G : Finset E), (∀ β, j β ≠ 0 ∧ ∀ i, u β i ≠ 0) → (∀ (F : Type) [Field F] [NumberField F] (p : E → F), valuation_ring_structure ℤ G p → ∀ a b,
    bounded_height_via_log_composition p j u a b ≤ ∑ i, e i * logHeight₁ (p (y i)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|) →
  ∀ b : surjective_valuation_structure k E → B, (∑ᶠ v, implies_loc (j (b v)) (u (b v)) v : ℤ) ≤ ∑ i, e i * max_fiber_cardinality k (y i) + 4 * C * defect_of_curve k E

def derivation_quantifier_scheme (q : ∀ (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Prop) : Prop :=
  uniform_bound_alg_closed fun Ω R _ _ _ => ∀ n z D, represents z D → q Ω R n z D
def derivation_height_bound_valuation_height_framework : Prop := derivation_quantifier_scheme fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, normalized_jacobian_ratio D (u β) ≠ 0) → ∀ ε > (0 : ℝ),
  ∃ (G : Finset R) (T : Finset Ω) (C : ℕ) (c : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (p : R → F), valuation_ring_structure ℤ G p → ∀ a b,
    bounded_height_via_log_composition p (fun β => normalized_jacobian_ratio D (u β)) u a b ≤ ε * ∑ i, (logHeight₁ (p (z i)) + ∑ β, logHeight₁ (p (u β i))) +
      C * ∑ t ∈ T, logHeight₁ (p (algebraMap Ω R t)) + c (finrank ℚ F) + C * log |(discr F : ℝ)|
def algebraic_element_height_bound_valuation_height_framework : Prop := uniform_bound_alg_closed fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → R) (y : R), IsAlgebraic (adjoin Ω (range s)) y →
  ring_map_uniform_bound Ω R fun C k _ _ _ _ p h => max_fiber_cardinality k (p y) ≤ C * (∑ i, max_fiber_cardinality k (p (s i)) + h)
def derivation_sum_height_bound : Prop := derivation_quantifier_scheme fun Ω R _ _ _ n z D => ∀ (B : Type) [Fintype B] (u : B → Fin n → R), (∀ β, normalized_jacobian_ratio D (u β) ≠ 0) → ∀ ε > (0 : ℝ), ring_map_uniform_bound Ω R fun C k E _ _ _ p h =>
  ∀ b : surjective_valuation_structure k E → B, (∑ᶠ v, implies_loc (p (normalized_jacobian_ratio D (u (b v)))) (p ∘ u (b v)) v : ℤ) ≤ ε * ∑ i, max_fiber_cardinality k (p (z i)) + C * (defect_of_curve k E + h)
def valuation_comparison_monotonicity : Prop := ∀ (R E : Type) [Field R] [Field E] (G : Finset R) (p : R → E) (V : ValuationSubring E), valuation_ring_structure ℤ G p → ∃ O : ValuationSubring R,
  ∀ a ∈ Algebra.adjoin ℤ (G : Set R), ∀ a' ∈ Algebra.adjoin ℤ (G : Set R), p a' ≠ 0 → (O.valuation a ≤ O.valuation a' ↔ V.valuation (p a) ≤ V.valuation (p a'))
def bounded_quantifier_property : Prop := uniform_bound_alg_closed fun Ω R _ _ _ => (∀ (A : Type) (q : A → ValuationSubring R → Prop), (∀ a, ∃ Y : Finset R, ∀ O O', (∀ y ∈ Y, y ∈ O ↔ y ∈ O') → q a O → q a O') →
    (∀ O, Over Ω O → ∃ a, q a O) → ∃ (U : Finset A) (T : Finset Ω), ∀ O, (∀ c ∈ T, algebraMap Ω R c ∈ O) → ∃ a ∈ U, q a O) ∧
  ∀ (ι : Type) [Fintype ι] (y : ι → R) (f : R), (∀ O, Over Ω O → O.valuation f ≤ value_group_of_family O y) →
    ∃ T : Finset Ω, ∀ O : ValuationSubring R, O.valuation f ≤ derivation_approximation_framework.ht (fun c : T => algebraMap Ω R c) O * value_group_of_family O y
def derivation_order_bound : Prop := derivation_quantifier_scheme fun Ω R _ _ _ _ _ D => ∀ m > 0, ∀ (ι : Type) [Fintype ι] (s : ι → R) c g, full_diophantine_data D m (fun O => derivation_approximation_framework.ht s O ^ c) g →
  ∀ O, Over Ω O → (∀ i, s i ∈ O) → cone_small_valuation D O m g 1
def derivation_jacobi_bound_scheme (q : ∀ (Ω R ι α : Type) [Field Ω] [Field R] [Algebra Ω R] [Fintype ι] [Fintype α] (n : ℕ), (Fin n → R) → (Fin n → Derivation Ω R R) → Set ι → (ι → R) → ι →
    ℕ → (α → R) → Prop) : Prop := derivation_quantifier_scheme fun Ω R _ _ _ n z D => ∀ (ι α : Type) [Fintype ι] [Fintype α] J x j₀, j₀ ∈ J → x j₀ ≠ 0 → ∀ m > 0, ∀ a ≠ 0, q Ω R ι α n z D J x j₀ m a
def valuation_bound_from_derivations_valuation_height_framework : Prop := derivation_jacobi_bound_scheme fun Ω R _ _ _ _ _ _ _ n _ D J x j₀ m a => ∀ f, cone_bound_implication_chain D J x m a f → ∀ A > 0, ∀ O, Over Ω O → ∃ u : Fin n → R, normalized_jacobian_ratio D u ≠ 0 ∧
  (exists_nonvanishing_homogeneous J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation (f ^ A * x j₀) ≤ (value_group_of_family O a * O.valuation (normalized_jacobian_ratio D u) ^ m) ^ A * value_group_of_family O x
def height_bound_from_derivations_valuation_height_framework : Prop := derivation_jacobi_bound_scheme fun Ω R _ _ _ _ _ _ _ _ z D J x _ m a => ∀ s (f : Fin s → R), (∀ i, cone_bound_implication_chain D J x m a (f i)) → ∀ ε > (0 : ℝ), ring_map_uniform_bound Ω R fun C k E _ _ _ p h =>
  (E291425.ht k (p ∘ f) : ℝ) ≤ m * fiber_card k J (p ∘ x) + E291425.ht k (p ∘ a) + ε * (E291425.ht k (p ∘ x) + ∑ i, max_fiber_cardinality k (p (z i))) + C * (defect_of_curve k E + h)
def simple_height_bound : Prop := uniform_bound_alg_closed fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] (J : Set ι) (x : ι → R), (∃ j ∈ J, x j ≠ 0) → derivation_system_property Ω J x →
  ring_map_uniform_bound Ω R fun C k E _ _ _ p h => E291425.ht k (p ∘ x) ≤ (C * (2 * defect_of_curve k E + fiber_card k J (p ∘ x) - 2 + h) : ℕ)
def nonempty_index_height_equivalence : Prop := uniform_bound_alg_closed fun Ω R _ _ _ => ∀ (ι : Type) [Fintype ι] [Nonempty ι] (x : ι → R), derivation_system_property Ω univ x ↔ transcendence_basis_derivation_property Ω R
def main_implication_chain_one_valuation_height_framework : Prop := algebraic_element_height_bound_valuation_height_framework → (height_bound_from_derivations_valuation_height_framework → approximation_teichmuller) ∧ (simple_height_bound → simplified_height_bound)
def main_implication_chain_two_valuation_height_framework : Prop := height_transfer_through_algebraic_map_derivation_approximation_framework → adjoin_transfer_property_derivation_approximation_framework → nonempty_index_height_equivalence → simple_height_bound → main_multivariable_approximation
def main_implication_chain_three_valuation_height_framework : Prop := implies_full_data → approximation_teichmuller → homogeneous_polynomial_height_bound_valuation_height_framework
end valuation_height_framework
