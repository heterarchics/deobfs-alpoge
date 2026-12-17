import Proofs.valuation_ring_quantifiers
import Proofs.height_presentation_bounds
import Proofs.height_transcendence_reduction

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module TensorProduct CategoryTheory AlgebraicGeometry smooth_proper_integral_curve
open scoped Classical Polynomial.Bivariate

structure proper_integral_group_object_etale_derivations_galois_spectrum (F : Type) [Field F] : Type 1 where
  X : Scheme.{0}
  b : X ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper b]
  ι : X.functionField →+* F

attribute [instance] proper_integral_group_object_etale_derivations_galois_spectrum.integral proper_integral_group_object_etale_derivations_galois_spectrum.proper

namespace proper_integral_group_object_etale_derivations_galois_spectrum
variable {F : Type} [Field F] (M : proper_integral_group_object_etale_derivations_galois_spectrum F)

def computable_with_exp_bound (y : M.X) : Subring F := (stalk_image_subring y).map M.ι

def good_parametrization_structure (U : M.X.Opens) (A : Subring F) : Prop := IsAffineOpen U ∧ genericPoint M.X ∈ U ∧
  M.ι '' degree_submodule U = A ∧ ∀ y, y ∈ U ↔ A ≤ M.computable_with_exp_bound y

end proper_integral_group_object_etale_derivations_galois_spectrum

variable {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ}

structure lifting_data_valuation_ring_axioms {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L} {k : ℕ} (A : extended_polynomial_valuation_conditions Q d k) : Type 1 where
  X : proper_integral_group_object_etale_derivations_galois_spectrum L
  T : proper_integral_group_object_etale_derivations_galois_spectrum K
  π : X.X ⟶ T.X
  [proper : IsProper π]
  V : Fin A.n → T.X.Opens
  U : Fin A.n → Bool → X.X.Opens
  local_deriv_bound : ∀ j ∈ A.J, T.good_parametrization_structure (V j) (witt_bilinear_form A.ρ j) ∧ (∀ b, X.good_parametrization_structure (U j b) ((A.Δ j).ring (witt_bilinear_form A.ρ j) b)) ∧
    π ⁻¹ᵁ V j = U j false ⊔ U j true
  cover : ∀ t, ∃ j ∈ A.J, t ∈ V j
  compat : ∀ (y : X.X) (a : T.X.presheaf.stalk (π y)),
    X.ι (algebraMap _ _ (π.stalkMap y a)) = algebraMap K L (T.ι (algebraMap _ _ a))
  chart_scheme : ∀ y, ∃ j ∈ A.J, ∃ b, ∃ c ∈ (A.Δ j).torsor_construction b, ∃ O, y ∈ O ∧ O ≤ U j b ∧ X.good_parametrization_structure O (c.ring (witt_bilinear_form A.ρ j))

def lifting_data_valuation_ring_axioms.canonical_table_structure {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L} {k : ℕ} {A : extended_polynomial_valuation_conditions Q d k} (S : lifting_data_valuation_ring_axioms A) (l : L)
    (g : S.X.X → S.X.X.functionField) (w : reduction_problem_data K L m → L) : Prop := ∀ j ∈ A.J, ∀ b, ∀ c ∈ (A.Δ j).torsor_construction b, ∀ y,
  c.ring (witt_bilinear_form A.ρ j) ≤ S.X.computable_with_exp_bound y → is_unit_in_subring_valuation_ring_axioms (S.X.computable_with_exp_bound y) (l * S.X.ι (g y) / w c)

structure pullback_context (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) (R : Subring K) (Q : Fin m → place_type_measure_minkowski_constructions K L) (E : Type) {M : Type} [Field E] [Field M]
    [Algebra E M] (P : Set (ValuationSubring M)) : Type where
  ψ : R →+* E
  χ : ∀ b, Δ.ring R b →+* M
  x : M
  tr : Transcendental E x
  const : ∀ b a, χ b (algebraMap R _ a) = algebraMap E M (ψ a)
  overlap : ∀ (y : Δ.ring R false) (y' : Δ.ring R true) (n : ℕ), y.1 = y'.1 * Δ.f ^ n → χ false y = χ true y' * x ^ n
  range : ∀ b, gen (⊤ : Subring E) (Set.range (χ b)) = integral_closure_gen_valuation_ring_axioms (⊤ : Subring E) (if b then x⁻¹ else x)
  inj : ∀ b, letI := ψ.toAlgebra; ∀ Λ : E ⊗[R] Δ.ring R b →+* M, (∀ a y, Λ (a ⊗ₜ y) = algebraMap E M a * χ b y) →
    Function.Injective Λ
  marks : ∀ b, ∀ c ∈ Δ.torsor_construction b, ∀ (h a : Δ.ring R b) (O : ValuationSubring M), h.1 = c.val c.h → a.1 = c.denominator_2 Q →
    Over E O → (if b then x⁻¹ else x) ∈ O → O.valuation (χ b h) = 1 → (O.valuation (χ b a) < 1 ↔ O ∈ P)

structure derivation_setup (m : ℕ) : Type 1 where
  K : Type
  L : Type
  [small : Field K]
  [closed : IsAlgClosed K]
  [zero : CharZero K]
  [cubic_growth_dominance : Field L]
  [algebra : Algebra K L]
  [fn : transcendence_cone_data K L]
  Q : Fin m → place_type_measure_minkowski_constructions K L
  d : Derivation K L L
  ne : d ≠ 0
  A : extended_polynomial_valuation_conditions Q d 16
  j : Fin A.n
  mem : j ∈ A.J

attribute [instance] lifting_data_valuation_ring_axioms.proper derivation_setup.small derivation_setup.closed derivation_setup.zero derivation_setup.cubic_growth_dominance derivation_setup.algebra derivation_setup.fn

def derivation_setup.compatibility_condition_extension_data_boundedness (σ : derivation_setup m) (E : Type) {M : Type} [Field E] [Field M] [Algebra E M] (P : Set (ValuationSubring M)) :
    Prop := Nonempty (pullback_context (σ.A.Δ σ.j) (witt_bilinear_form σ.A.ρ σ.j) σ.Q E P)

structure full_reduction_structure_axioms (N : ℕ) (P : Fin m → place_type_measure_minkowski_constructions K L) (x y : L) (G : K[X][Y]) (a b : Fin m → K) : Prop where
  tr : Transcendental K x
  monic : G.Monic
  degree : G.natDegree = finrank K⟮x⟯ L
  le : G.natDegree ≤ N ∧ ∀ i, (G.coeff i).natDegree ≤ N
  root : aevalAeval x y G = 0
  top : K⟮x, y⟯ = ⊤
  point : ∀ j (P' : place_type_measure_minkowski_constructions K L), P' = P j ↔ P'.1 (x - algebraMap K L (a j)) < 1 ∧ P'.1 (y - algebraMap K L (b j)) < 1

def universal_over_nontrivial_derivations (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} {Q : Fin m → place_type_measure_minkowski_constructions K L} {d : Derivation K L L}
    {k : ℕ} {A : extended_polynomial_valuation_conditions Q d k}, lifting_data_valuation_ring_axioms A → Prop) : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L)
  (d : Derivation K L L) (k : ℕ) (A : extended_polynomial_valuation_conditions Q d k) (S : lifting_data_valuation_ring_axioms A), d ≠ 0 → 0 < k → P S

def graded_localization_algebra : Prop := ∀ (F : Type) [Field F] [CharZero F], (∀ (ι : Type) [Fintype ι] (ρ : ι → F), ρ ≠ 0 →
  ∃ (M : proper_integral_group_object_etale_derivations_galois_spectrum F) (U : ι → M.X.Opens), (∀ j, ρ j ≠ 0 → M.good_parametrization_structure (U j) (witt_bilinear_form ρ j)) ∧ ∀ y, ∃ W : ValuationSubring F,
    M.computable_with_exp_bound y ≤ W.toSubring ∧ ∀ j, ρ j ≠ 0 → witt_bilinear_form ρ j ≤ W.toSubring → y ∈ U j) ∧ ∀ M : proper_integral_group_object_etale_derivations_galois_spectrum F,
  (∀ U A, M.good_parametrization_structure U A → ∀ h ∈ A, h ≠ 0 → ∃ O ≤ U, M.good_parametrization_structure O (Subring.closure (insert h⁻¹ A))) ∧
    ∀ (F' : Type) [Field F'] (i : F →+* F') (M' : proper_integral_group_object_etale_derivations_galois_spectrum F'), (∀ y, ∃ U A, M.good_parametrization_structure U A ∧ A.map i ≤ M'.computable_with_exp_bound y) →
      ∃ π : M'.X ⟶ M.X, IsProper π ∧ ∀ (y : M'.X) (a : M.X.presheaf.stalk (π y)),
        M'.ι (algebraMap _ _ (π.stalkMap y a)) = i (M.ι (algebraMap _ _ a))

def nonempty_structure_exists : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) (d : Derivation K L L) (k : ℕ)
  (A : extended_polynomial_valuation_conditions Q d k), Nonempty (lifting_data_valuation_ring_axioms A)

def geometrically_connected_property : Prop := universal_over_nontrivial_derivations fun S => GeometricallyConnected S.π

def away_ring_indexed : Prop := alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) (R : Subring K) (c : reduction_problem_data K L m),
  c.good_function_structure_probabilistic_independence_bounds R Q → (∃ δ : Derivation R (c.ring R) (c.ring R), derivation_is_jacobian δ ∧ derivation_formally_unramified δ ∧ ∀ y : c.ring R, y.1 = c.φ →
    is_unit_in_subring_valuation_ring_axioms (c.ring R) ((δ y).1 / c.val (derivative c.G))) ∧ ∃ a : c.ring R, a.1 = c.denominator_2 Q ∧ a ≠ 0 ∧
      Algebra.Etale R (c.ring R ⧸ Ideal.span {a}) ∧ ∀ y : c.ring R, y ∈ Ideal.span {a} ↔
        ∀ j, (∀ z ∈ c.ring R, (Q j).1 z ≤ 1) → (Q j).1 y.1 < 1

def differential_form_with_local_trivialization : Prop := universal_over_nontrivial_derivations fun {_ L} _ _ _ {_ _ d _ _} S => ∃ (θ : Ω[S.X.X.functionField⁄Base S.π])
  (c : S.X.X → S.X.X.functionField) (l : L), θ ≠ 0 ∧
  (∀ y, ∃ U e, y ∈ U ∧ derivation_condition_on_open S.π U (e • θ) ∧ ∀ z ∈ U, regular_and_invertible z (e / c z)) ∧
    S.canonical_table_structure l c fun c => d c.φ / c.val (derivative c.G)

def closed_immersion_etale_cover : Prop := universal_over_nontrivial_derivations fun {_ _} _ _ _ {_ Q _ _ _} S => ∃ (Z : Scheme.{0}) (z : Z ⟶ S.X.X)
  (f : S.X.X → S.X.X.functionField), IsClosedImmersion z ∧ Etale (z ≫ S.π) ∧ (∀ y, ∃ (U : S.X.X.affineOpens)
    (h : genericPoint S.X.X ∈ U.1) (a : Γ(S.X.X, U.1)), y ∈ U.1 ∧ z.ker.ideal U = Ideal.span {a} ∧
      ∀ w ∈ U.1, regular_and_invertible w ((S.X.X.presheaf.germ U.1 _ h a : S.X.X.functionField) / f w)) ∧
    S.canonical_table_structure 1 f (fun c => c.denominator_2 Q) ∧ ∀ y, y ∈ Set.range z ↔ ¬ regular_and_invertible y (f y)

def bounded_factorization_property_valuation_ring_axioms : Prop := universal_over_nontrivial_derivations fun {_ L} _ _ _ {_ Q d k _} S => ∀ (l : L) g, S.canonical_table_structure l g (fun c => c.log_of_bounded Q d) →
  integral_closeness_condition S.π g ∧ ∃ (n n' : ℕ) (s : Fin n → _) (r : Fin n' → _), good_frame_structure_algebraic_number_theory_minkowski g s r k

def pullback_compatibility_with_valuations_valuation_ring_axioms_2 : Prop := universal_over_nontrivial_derivations fun {_ _} _ _ _ {_ Q _ _ A} S => ∀ j ∈ A.J, ∀ (E : Type) [Field E] [CharZero E]
  (C : smooth_proper_integral_curve E) (P : Set (ValuationSubring C.field)) f, pullback_context (A.Δ j) (witt_bilinear_form A.ρ j) Q E P →
  S.canonical_table_structure 1 f (fun c => c.denominator_2 Q) → ∃ (t : Spec (.of E) ⟶ S.T.X) (i : C.X ⟶ S.X.X), IsPullback i C.hom S.π t ∧
    ∀ p : C.X, ¬ regular_and_invertible (i p) (f (i p)) ↔ ∃ O ∈ P, O.toSubring = stalk_image_subring p

def valid_partition_main_estimates_and_descent : Prop := ∀ g m : ℕ, ∃ N, alg_closed_char_zero_extension_quantifier fun K L _ _ _ => ∀ P : Fin m → place_type_measure_minkowski_constructions K L, genus_2 K L = g → Function.Injective P →
  ∃ x y G a b, full_reduction_structure_axioms N P x y G a b

def bivariate_eval_subalgebra : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → place_type_measure_minkowski_constructions K L) d k (Δ : geometric_setup_linear_recurrence_and_polynomial_bounds K L m) (R : Subring K),
  d ≠ 0 → Δ.good_function_structure_probabilistic_independence_bounds R Q d k → (∀ b, ∀ c ∈ Δ.torsor_construction b, c.coprime_condition ⊤) ∧ (R ≤ W.toSubring →
    (∀ b, ∀ c ∈ Δ.torsor_construction b, c.coprime_condition R) → ∀ V, relevant_valuations_set W Δ.f = {V} → Nonempty (pullback_context Δ R Q (ResidueField W)
      {O | ∃ j P, O = P.1.valuationSubring ∧ tower_solution.center_subring ⟨V, P⟩ Δ.f = center_subring W Δ.f (core_K_indexed W (Q j))}))

def galois_action_invariant : Prop := valuation_subring_quantifier fun {K} L _ _ _ W => ∀ (k M : Type) [Field k] [IsAlgClosed k] [Field M] [Algebra k M] [transcendence_cone_data k M]
  (ψ : W →+* k) (x y : L) (G : W[X][Y]) (x' y' : M), Function.Surjective ψ → Transcendental K x → G.Monic →
  K⟮x, y⟯ = ⊤ → aevalAeval x y (G.map (mapRingHom W.subtype)) = 0 → Transcendental k x' → k⟮x', y'⟯ = ⊤ →
  G.natDegree = finrank k⟮x'⟯ M → aevalAeval x' y' (G.map (mapRingHom ψ)) = 0 → genus_2 k M ≤ genus_2 K L ∧
    ∃ (V : lifted_valuation L W) (e : ResidueField W ≃+* k) (e' : V.residue_field_of_lift ≃+* M), relevant_valuations_set W x = {V} ∧ y ∈ V.V ∧ e' (V.subgroup_map x) = x' ∧
      e' (V.subgroup_map y) = y' ∧ (∀ a, e (residue W a) = ψ a) ∧ (∀ a, e' (algebraMap _ _ a) = algebraMap k M (e a)) ∧
      G.natDegree = finrank K⟮x⟯ L

def good_hypothesis : Prop := ∀ g m : ℕ, 2 < 2 * g + m → ∃ (N : ℕ) (σ : Fin N → derivation_setup m), ∀ (M : Type) [Field M]
  [Algebra (AlgebraicClosure ℚ) M] [transcendence_cone_data (AlgebraicClosure ℚ) M] (P : Fin m → place_type_measure_minkowski_constructions (AlgebraicClosure ℚ) M),
  genus_2 (AlgebraicClosure ℚ) M = g → Function.Injective P →
    ∃ i, (σ i).compatibility_condition_extension_data_boundedness (AlgebraicClosure ℚ) (Set.range fun j => (P j).1.valuationSubring)

def ramification_height : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F) (m : ℕ), P.frame_degree = m → ∃ (M : Type)
  (_ : Field M) (_ : Algebra (AlgebraicClosure ℚ) M) (_ : transcendence_cone_data (AlgebraicClosure ℚ) M)
  (y : Fin m → place_type_measure_minkowski_constructions (AlgebraicClosure ℚ) M), genus_2 (AlgebraicClosure ℚ) M = P.C.genus_2 ∧ Function.Injective y ∧
  ∀ σ : derivation_setup m, σ.compatibility_condition_extension_data_boundedness (AlgebraicClosure ℚ) (Set.range fun j => (y j).1.valuationSubring) → ∃ (E : Type) (_ : Field E)
    (_ : NumberField E) (_ : Algebra F E) (τ : P.matrix_split_data E m),
      σ.compatibility_condition_extension_data_boundedness E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = stalk_image_subring (τ.y j).sequence_term}

end bounded_height_framework.filter_structure_shift_lift_convexity
