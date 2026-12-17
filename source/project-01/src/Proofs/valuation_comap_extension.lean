module
public import Proofs.dual_valuation_props

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
open Dual IntermediateField
open scoped NNReal ENNReal

variable {F E Ω : Type} [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q Ω] {g : ℕ}

abbrev edge_point (w : Valuation Ω ℝ≥0) (a : F →ₐ[dual_algebraic_closure_Q] Ω) : Valuation F ℝ≥0 := w.comap (a : F →+* Ω)

def preserves_linear_independence_valuation_independence_main_theorems (a : F →ₐ[dual_algebraic_closure_Q] Ω) (b : E →ₐ[dual_algebraic_closure_Q] Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  ∀ (n : ℕ) (x : Fin n → F), LinearIndependent dual_algebraic_closure_Q x → LinearIndependent E (a ∘ x)

def valuation_extends_value_group (s : ultrametric_data) (w : Valuation Ω ℝ≥0) : Prop := (∀ c, w (algebraMap dual_algebraic_closure_Q Ω c) = s.v c) ∧ ∀ x, ∃ c, w x = s.v c

def approximation_property_comap (b : E →ₐ[dual_algebraic_closure_Q] Ω) (w : Valuation Ω ℝ≥0) (t : Fin g → Ω) : Prop := letI := (b : E →+* Ω).toAlgebra
  kahler_metric_condition (edge_point w b) w t

def independent_pair_structure (s : ultrametric_data) (w : Valuation Ω ℝ≥0) (a : F →ₐ[dual_algebraic_closure_Q] Ω) (b : E →ₐ[dual_algebraic_closure_Q] Ω) : Prop := ∀ (n : ℕ) (x : Fin n → F),
  (∀ c : Fin n → dual_algebraic_closure_Q, w (a (∑ i, c i • x i)) = Finset.univ.sup fun i => s.v (c i)) →
    ∀ e : Fin n → E, w (∑ i, a (x i) * b (e i)) = Finset.univ.sup fun i => w (b (e i))

def exists_trivializing_tuple (s : ultrametric_data) (g : ℕ) (v : Valuation F ℝ≥0) : Prop := ∃ T : Fin g → F, dual_structure_full s v T

def integral_closure_condition_valuation_independence_main_theorems (w : Valuation Ω ℝ≥0) (K S : Set Ω) : Prop :=
  ∀ x ∈ K, w x ≤ 1 → ∃ a ∈ Subring.closure S, ∃ b ∈ Subring.closure S, w b = 1 ∧ x * b = a

def fiber_data_structure (s : ultrametric_data) (v : Valuation F ℝ≥0) (K : Subfield F) (π : dual_algebraic_closure_Q) : Prop :=
  algebraMap dual_algebraic_closure_Q F π ∈ K ∧ π ≠ 0 ∧ s.v π < 1 ∧ ∀ x ∈ K, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n

def dense_subring (s : ultrametric_data) (L : Subfield dual_algebraic_closure_Q) : Prop := ∀ c, s.v c ≤ 1 → ∃ d ∈ L, s.v (c - d) < 1

structure additive_point_functor (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] where
  P : ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω], AddCommGrpCat.{0}
  map : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'], (Ω →ₐ[dual_algebraic_closure_Q] Ω') → P Ω →+ P Ω'
  pt : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω], (F →ₐ[dual_algebraic_closure_Q] Ω) → P Ω
  injective : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (a b : F →ₐ[dual_algebraic_closure_Q] Ω), pt a = pt b → a = b
  map_pt : ∀ {Ω Ω' : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [Field Ω'] [Algebra dual_algebraic_closure_Q Ω'] (l : Ω →ₐ[dual_algebraic_closure_Q] Ω')
    (a : F →ₐ[dual_algebraic_closure_Q] Ω), map l (pt a) = pt (l.comp a)
  add : ∀ {Ω : Type} [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (a b : F →ₐ[dual_algebraic_closure_Q] Ω), preserves_linear_independence_valuation_independence_main_theorems a b →
    ∃ c, pt c = pt a + pt b ∧ preserves_linear_independence_valuation_independence_main_theorems c b
  neg : ∃ ι : F →ₐ[dual_algebraic_closure_Q] F, pt ι = -pt (AlgHom.id dual_algebraic_closure_Q F)

def wedge_product_def (a b : F →ₐ[dual_algebraic_closure_Q] Ω) (φ : F) (x : Fin g → F) : ⋀[Ω]^(g + g) Ω[Ω⁄dual_algebraic_closure_Q] :=
  eval_2 dual_algebraic_closure_Q (a φ * b φ) (Fin.append (a ∘ x) (b ∘ x))

def additive_point_functor.addition_predicate (G : additive_point_functor F) (P : ∀ (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ] (_ _ _ : F →ₐ[dual_algebraic_closure_Q] Φ), Prop) : Prop :=
  ∀ (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ] (a b c : F →ₐ[dual_algebraic_closure_Q] Φ), dual_algebra_compatibility a b → G.pt c = G.pt a + G.pt b → P Φ a b c

def additive_point_functor.smooth_scale_invariant (G : additive_point_functor F) (φ : F) (x : Fin g → F) : Prop := dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x ∧ φ ≠ 0 ∧
  G.addition_predicate fun _ _ _ a b c => wedge_product_def c b φ x = wedge_product_def a b φ x ∨ wedge_product_def c b φ x = -wedge_product_def a b φ x

def universal_property_template_valuation_independence_main_theorems (P : ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q Ω],
    (F →ₐ[dual_algebraic_closure_Q] Ω) → (E →ₐ[dual_algebraic_closure_Q] Ω) → ultrametric_data → Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q Ω] a b s w,
    valuation_extends_value_group s w → P F E Ω a b s w

def adjoin_linear_independence_valuation : Prop := ∀ (k F E Ω : Type) [Field k] [IsAlgClosed k] [Field F] [Field E] [Field Ω]
  [Algebra k F] [Algebra k E] [Algebra k Ω] [Algebra E Ω] [IsScalarTower k E Ω] (a : F →ₐ[k] Ω) (g : ℕ) (T : Fin g → F),
  Algebra.IsSeparable (adjoin k (Set.range T)) F → AlgebraicIndependent E (a ∘ T) →
    ∀ (n : ℕ) (x : Fin n → F), LinearIndependent k x → LinearIndependent E (a ∘ x)

def pi_measure_box : Prop := ∀ (F E : Type) [Field F] [Field E] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E],
  (∀ (g : ℕ) (T : Fin g → F), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T → ∃ (Φ : Type) (_ : Field Φ) (_ : Algebra dual_algebraic_closure_Q Φ) (i₁ : F →ₐ[dual_algebraic_closure_Q] Φ)
    (i₂ : E →ₐ[dual_algebraic_closure_Q] Φ), dual_algebra_compatibility i₁ i₂) ∧ ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (a : F →ₐ[dual_algebraic_closure_Q] Ω)
  (b : E →ₐ[dual_algebraic_closure_Q] Ω), (preserves_linear_independence_valuation_independence_main_theorems a b → preserves_linear_independence_valuation_independence_main_theorems b a) ∧
    (dual_algebra_compatibility a b ↔ preserves_linear_independence_valuation_independence_main_theorems a b ∧ adjoin dual_algebraic_closure_Q (Set.range a ∪ Set.range b) = ⊤) ∧
    ∀ (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ] (i₁ : F →ₐ[dual_algebraic_closure_Q] Φ) (i₂ : E →ₐ[dual_algebraic_closure_Q] Φ), dual_algebra_compatibility i₁ i₂ → preserves_linear_independence_valuation_independence_main_theorems a b →
      ∃ l : Φ →ₐ[dual_algebraic_closure_Q] Ω, l.comp i₁ = a ∧ l.comp i₂ = b

def integral_element_valuation_bounds : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0) (y : F), dual_integral_valuation_separable_condition E v y →
  ∀ x, v x ≤ 1 → ∃ a ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}),
    ∃ b ∈ Subring.closure (insert y {z ∈ Set.range (algebraMap E F) | v z ≤ 1}), v b = 1 ∧ x * b = a

def localization_away_quotient_monomial : Prop := dual_universal_property_single fun F _ _ s v => (dual_place_compatibility s v → valuation_extends_value_group s v) ∧ ∀ g, exists_trivializing_tuple s g v →
  ∃ S : Finset F, (∀ x ∈ S, v x ≤ 1) ∧ integral_closure_condition_valuation_independence_main_theorems v Set.univ (S ∪ algebraMap dual_algebraic_closure_Q F '' {c | s.v c ≤ 1})

def independence_valuation_transfer : Prop := universal_property_template_valuation_independence_main_theorems fun F _ _ _ _ _ _ _ _ a b s w => ∀ (g : ℕ) (T : Fin g → F),
  exists_trivializing_tuple s g (edge_point w a) → approximation_property_comap b w (a ∘ T) → independent_pair_structure s w a b

def symmetric_valuation_condition : Prop := universal_property_template_valuation_independence_main_theorems fun F _ _ _ _ _ _ _ _ a b s w => independent_pair_structure s w a b → independent_pair_structure s w b a ∧
  (∀ (g : ℕ) (T : Fin g → F), kahler_metric_condition s.v (edge_point w a) T → approximation_property_comap b w (a ∘ T)) ∧
  ∀ g, exists_trivializing_tuple s g (edge_point w a) → preserves_linear_independence_valuation_independence_main_theorems a b

def FreeRing : Prop := universal_property_template_valuation_independence_main_theorems fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g, dual_algebra_compatibility a b → exists_trivializing_tuple s g (edge_point w a) →
  independent_pair_structure s w a b → integral_closure_condition_valuation_independence_main_theorems w Set.univ (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ∧
    (dual_place_compatibility s (edge_point w b) → dual_place_compatibility s w)

def valuation_uniqueness_valuation_independence_main_theorems : Prop := universal_property_template_valuation_independence_main_theorems fun _ _ _ _ _ _ _ _ _ a b s w => ∀ g w', valuation_extends_value_group s w' → dual_algebra_compatibility a b →
  exists_trivializing_tuple s g (edge_point w a) → independent_pair_structure s w a b → independent_pair_structure s w' a b → edge_point w' a = edge_point w a → edge_point w' b = edge_point w b → w' = w

def valuation_existence_valuation_independence_main_theorems : Prop := ∀ (F E Ω : Type) [Field F] [Field E] [Field Ω] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q E]
  [Algebra dual_algebraic_closure_Q Ω] (a : F →ₐ[dual_algebraic_closure_Q] Ω) (b : E →ₐ[dual_algebraic_closure_Q] Ω) s g v u, dual_algebra_compatibility a b → exists_trivializing_tuple s g v → valuation_extends_value_group s u →
    ∃ w, valuation_extends_value_group s w ∧ edge_point w a = v ∧ edge_point w b = u ∧ independent_pair_structure s w a b

def independence_valuation_equivalence : Prop := universal_property_template_valuation_independence_main_theorems fun F E _ _ _ _ _ _ _ a b s w => ∀ (g g' : ℕ) (T : Fin g → F) (T' : Fin g' → E),
  dual_algebra_compatibility a b → dual_place_compatibility s w → dual_structure_full s (edge_point w a) T → dual_structure_full s (edge_point w b) T' →
    (independent_pair_structure s w a b ↔ matrix_submodule_retraction w (Fin.append (a ∘ T) (b ∘ T')))

def residue_map_and_algebraic_transfer : Prop := universal_property_template_valuation_independence_main_theorems fun F E Ω _ _ _ _ _ _ b e s w => ∀ (g : ℕ) (Φ : Type) [Field Φ] [Algebra dual_algebraic_closure_Q Φ]
  (i₁ i₂ c : F →ₐ[dual_algebraic_closure_Q] Φ) (l : Φ →ₐ[dual_algebraic_closure_Q] Ω) (u : F →ₐ[dual_algebraic_closure_Q] E), dual_algebra_compatibility i₁ i₂ → l.comp i₁ = e.comp u →
  l.comp i₂ = b → exists_trivializing_tuple s g (edge_point w b) → exists_trivializing_tuple s g (edge_point w (l.comp c)) → independent_pair_structure s w b e →
    independent_pair_structure s (edge_point w l) c i₁ → independent_pair_structure s w (l.comp c) e

def determinant_valuation_transfer : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Φ] (a b c : F →ₐ[dual_algebraic_closure_Q] Φ)
  s (w : Valuation Φ ℝ≥0) (g : ℕ) (φ : F) (x : Fin g → F) (t₁ t₂ : ℝ≥0), dual_algebra_compatibility a b → dual_algebra_compatibility c b → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x →
  φ ≠ 0 → wedge_product_def c b φ x = wedge_product_def a b φ x ∨ wedge_product_def c b φ x = -wedge_product_def a b φ x → dual_place_compatibility s w → independent_pair_structure s w a b →
  dual_form_representable s (edge_point w a) (eval_2 dual_algebraic_closure_Q φ x) t₁ → dual_form_representable s (edge_point w b) (eval_2 dual_algebraic_closure_Q φ x) t₂ →
    ∃ t₃, dual_form_representable s (edge_point w c) (eval_2 dual_algebraic_closure_Q φ x) t₃ ∧ t₁ ≤ t₃ ∧ (independent_pair_structure s w c b ↔ t₃ = t₁)

def valuation_approximation_and_span : Prop := universal_property_template_valuation_independence_main_theorems fun F E _ _ _ _ _ _ _ a b s w => ∀ (L : Subfield dual_algebraic_closure_Q) (K₁ : Subfield F)
  (K₂ : Subfield E) (π π₂ : dual_algebraic_closure_Q), independent_pair_structure s w a b → dense_subring s L → π ∈ L → (∀ c ∈ L, algebraMap dual_algebraic_closure_Q F c ∈ K₁) →
  (∀ c ∈ L, algebraMap dual_algebraic_closure_Q E c ∈ K₂) → fiber_data_structure s (edge_point w a) K₁ π → fiber_data_structure s (edge_point w b) K₂ π₂ →
    fiber_data_structure s w (Subfield.closure (a '' K₁ ∪ b '' K₂)) π₂ ∧ integral_closure_condition_valuation_independence_main_theorems w (Subfield.closure (a '' K₁ ∪ b '' K₂))
      (a '' {x ∈ K₁ | w (a x) ≤ 1} ∪ b '' {x ∈ K₂ | w (b x) ≤ 1})

def discriminant_real_arithmetic : Prop := ∀ s : ultrametric_data, ∃ L : Subfield dual_algebraic_closure_Q, dense_subring s L ∧ ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F]
  (v : Valuation F ℝ≥0) K π, (∀ c, v (algebraMap dual_algebraic_closure_Q F c) = s.v c) → fiber_data_structure s v K π →
    fiber_data_structure s v (Subfield.closure (K ∪ algebraMap dual_algebraic_closure_Q F '' L)) π

def simultaneous_valuation_approximation_valuation_independence_main_theorems : Prop := dual_universal_property_single fun F _ _ s v => ∀ v' (S : Finset F) (C : Finset dual_algebraic_closure_Q), dual_place_compatibility s v →
  dual_place_compatibility s v' → ∃ (L : Subfield dual_algebraic_closure_Q) (π : dual_algebraic_closure_Q), dense_subring s L ∧ π ∈ L ∧ (C : Set dual_algebraic_closure_Q) ⊆ L ∧
    fiber_data_structure s v (Subfield.closure (S ∪ algebraMap dual_algebraic_closure_Q F '' L)) π ∧
    fiber_data_structure s v' (Subfield.closure (S ∪ algebraMap dual_algebraic_closure_Q F '' L)) π

def valuation_of_determinant_is_power : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (φ : F) (x : Fin g → F) (L : Subfield dual_algebraic_closure_Q)
  (K : Subfield F) (π : dual_algebraic_closure_Q) (t : ℝ≥0), dense_subring s L → π ∈ L → (∀ c ∈ L, algebraMap dual_algebraic_closure_Q F c ∈ K) → fiber_data_structure s v K π →
  adjoin dual_algebraic_closure_Q (K : Set F) = ⊤ → φ ∈ K → (∀ i, x i ∈ K) → dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q x → φ ≠ 0 → dual_form_representable s v (eval_2 dual_algebraic_closure_Q φ x) t →
    ∃ n : ℤ, t = s.v π ^ n

def universal_quantifier_over_fields (P : ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F], additive_point_functor F → ultrametric_data → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Algebra dual_algebraic_closure_Q F] G s g, P F G s g

def automorphism_extension_with_point_shift : Prop := universal_quantifier_over_fields fun F _ _ G _ g => ∀ (T : Fin g → F) (E Ψ : Type) [Field E] [Field Ψ]
  [Algebra dual_algebraic_closure_Q E] [Algebra dual_algebraic_closure_Q Ψ] (c : F →ₐ[dual_algebraic_closure_Q] Ψ) (e : E →ₐ[dual_algebraic_closure_Q] Ψ) (a : F →ₐ[dual_algebraic_closure_Q] E), dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 dual_algebraic_closure_Q T →
  dual_algebra_compatibility c e → ∃ τ : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ, (∀ y, τ (e y) = e y) ∧ dual_algebra_compatibility ((τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c) e ∧
    G.pt ((τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c) = G.pt c + G.pt (e.comp a)

def valuation_set_with_maximal_element : Prop := universal_quantifier_over_fields fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) v v', G.smooth_scale_invariant φ x →
  dual_supremum_level s φ x < ⊤ → exists_trivializing_tuple s g v → exists_trivializing_tuple s g v' → ∃ (𝒞 : Set (Valuation F ℝ≥0)) (N : Valuation F ℝ≥0 → ℝ≥0),
    v ∈ 𝒞 ∧ v' ∈ 𝒞 ∧ (∀ y ∈ 𝒞, dual_form_representable s y (eval_2 dual_algebraic_closure_Q φ x) (N y)) ∧ (∃ z ∈ 𝒞, ∀ y ∈ 𝒞, N y ≤ N z) ∧
    G.addition_predicate fun _ _ _ a b c => ∀ w, dual_place_compatibility s w → independent_pair_structure s w a b → edge_point w a ∈ 𝒞 → edge_point w b ∈ 𝒞 → edge_point w c ∈ 𝒞

def polynomial_evaluation_injectivity : Prop := dual_universal_property_single fun F _ _ s v => ∀ (g : ℕ) (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] [IsAlgClosed Ω]
  (w : Valuation Ω ℝ≥0) (ι : v.valuationSubring →+* IsLocalRing.ResidueField w.valuationSubring), exists_trivializing_tuple s g v →
  valuation_extends_value_group s w → (∀ x, ι x = 0 ↔ v x < 1) →
  (∀ c h h', ι ⟨algebraMap dual_algebraic_closure_Q F c, h⟩ = IsLocalRing.residue _ ⟨algebraMap dual_algebraic_closure_Q Ω c, h'⟩) →
    ∃ a : F →ₐ[dual_algebraic_closure_Q] Ω, edge_point w a = v ∧ ∀ x h h', ι ⟨x, h⟩ = IsLocalRing.residue _ ⟨a x, h'⟩

def residue_map_valuation_subring : Prop := ∀ (F Φ : Type) [Field F] [Field Φ] [Algebra dual_algebraic_closure_Q F] [Algebra dual_algebraic_closure_Q Φ] (a b c : F →ₐ[dual_algebraic_closure_Q] Φ) s
  (w : Valuation Φ ℝ≥0) (g : ℕ), dual_algebra_compatibility a b → valuation_extends_value_group s w → independent_pair_structure s w a b → exists_trivializing_tuple s g (edge_point w a) →
  exists_trivializing_tuple s g (edge_point w c) → ¬independent_pair_structure s w c b → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra dual_algebraic_closure_Q Ω) (w₀ : Valuation Ω ℝ≥0)
    (l l' : Φ →ₐ[dual_algebraic_closure_Q] Ω), valuation_extends_value_group s w₀ ∧ edge_point w₀ l = w ∧ edge_point w₀ l' = w ∧ l'.comp b = l.comp b ∧
      (∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1) ∧ ∃ f, approximation_property_comap (l.comp a) w₀ ![l' (a f)]

def wronskian_transcendence_independence : Prop := dual_universal_property_single fun Ψ _ _ s W => ∀ (τ : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) (ρ δ : ℝ≥0), valuation_extends_value_group s W → ρ < 1 → 0 < δ →
  (∀ f, W (τ f - f) ≤ ρ * W f) → ∃ n₀, ∀ n ≥ n₀, ∀ f, W ((τ ^ s.p ^ n) f - f) ≤ δ * W f

def additive_point_functor.existence_of_contracting_extension (G : additive_point_functor F) (s : ultrametric_data) (g : ℕ) (w₀ : Valuation Ω ℝ≥0) (h : G.P Ω) : Prop :=
  ∃ (Ψ : Type) (_ : Field Ψ) (_ : Algebra dual_algebraic_closure_Q Ψ) (W : Valuation Ψ ℝ≥0) (c : F →ₐ[dual_algebraic_closure_Q] Ψ) (e : Ω →ₐ[dual_algebraic_closure_Q] Ψ)
    (τ : Ψ ≃ₐ[dual_algebraic_closure_Q] Ψ) (ρ : ℝ≥0), valuation_extends_value_group s W ∧ edge_point W e = w₀ ∧ independent_pair_structure s W c e ∧ exists_trivializing_tuple s g (edge_point W c) ∧
    (∀ y, τ (e y) = e y) ∧ G.pt ((τ : Ψ →ₐ[dual_algebraic_closure_Q] Ψ).comp c) = G.pt c + G.map e h ∧ ρ < 1 ∧ ∀ f, W (τ f - f) ≤ ρ * W f

def valuation_pullback_relations : Prop := universal_quantifier_over_fields fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (w₀ : Valuation Ω ℝ≥0)
  (u u' : F →ₐ[dual_algebraic_closure_Q] Ω) (x : Valuation F ℝ≥0), valuation_extends_value_group s w₀ → edge_point w₀ u' = edge_point w₀ u → exists_trivializing_tuple s g (edge_point w₀ u) →
  exists_trivializing_tuple s g x → (∀ f, w₀ (u f) ≤ 1 → w₀ (u' f - u f) < 1) → (G.addition_predicate fun _ _ _ a b c => ∀ w, dual_place_compatibility s w →
    independent_pair_structure s w a b → edge_point w a = edge_point w₀ u → edge_point w b = x → independent_pair_structure s w c a ∧ exists_trivializing_tuple s g (edge_point w c)) →
      G.existence_of_contracting_extension s g w₀ (G.pt u' - G.pt u)

def is_universal_admissible : Prop := universal_quantifier_over_fields fun F _ _ G s g => ∀ (Ω : Type) [Field Ω] [Algebra dual_algebraic_closure_Q Ω] (w₀ : Valuation Ω ℝ≥0)
  (a a' : F →ₐ[dual_algebraic_closure_Q] Ω) (ν : F →ₐ[dual_algebraic_closure_Q] F) (m : ℕ) (η : Valuation F ℝ≥0), 0 < m →
  G.pt ν = s.p ^ m • G.pt (AlgHom.id dual_algebraic_closure_Q F) → edge_point η ν = η → exists_trivializing_tuple s g η → edge_point w₀ a = η → edge_point w₀ a' = η →
    G.existence_of_contracting_extension s g w₀ (G.pt a' - G.pt a) → ∀ f, ¬approximation_property_comap a w₀ ![a' f]

def maximal_prime_divisibility : Prop := universal_quantifier_over_fields fun F _ _ G s g => ∀ (φ : F) (x : Fin g → F) (ν : F →ₐ[dual_algebraic_closure_Q] F) (m : ℕ) η (t : ℝ≥0),
  G.smooth_scale_invariant φ x → dual_supremum_level s φ x < ⊤ → 0 < m → G.pt ν = s.p ^ m • G.pt (AlgHom.id dual_algebraic_closure_Q F) → edge_point η ν = η →
    dual_form_representable s η (eval_2 dual_algebraic_closure_Q φ x) t → dual_supremum_level s φ x ≤ t

def finite_valuation_extensions : Prop := ∀ (E F : Type) [Field E] [Field F] [Algebra E F] [FiniteDimensional E F]
  (u : Valuation E ℝ≥0), {v : Valuation F ℝ≥0 | v.comap (algebraMap E F) = u}.Finite

end bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems
