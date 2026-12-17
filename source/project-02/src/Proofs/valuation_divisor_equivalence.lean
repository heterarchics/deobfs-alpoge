import Proofs.uniform_boundedness_valuation

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.integral_element_structure

open Module reduced_basis_valuation IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

variable (L Ω : Type) {K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]

def weight_function_sieve_bilinear_intersection_axioms (D : lattice_integral_closure K) (V : ValuationSubring K) : V.ValueGroup := V.valuation (Classical.epsilon (good_element_structure_derivation_valuation_approximation D V))

def equivalent_characters (D D' : lattice_integral_closure K) : Prop := ∀ V, Over L Ω V → weight_function_sieve_bilinear_intersection_axioms D V = weight_function_sieve_bilinear_intersection_axioms D' V

def linear_constraints (D D' : lattice_integral_closure K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → weight_function_sieve_bilinear_intersection_axioms D V = V.valuation s * weight_function_sieve_bilinear_intersection_axioms D' V

def finset_nontrivial (S : Finset F) : Prop := ∃ s ∈ S, s ≠ 0

abbrev monomial_order_type (σ : Type) := MonomialOrder.{0, 0} σ

section Lattice

variable {W σ : Type} [AddCommGroup W] [Module K W]

def mem_3 (V : ValuationSubring K) (γ : V.ValueGroup) (G : Set W) : AddSubgroup W :=
  .closure {w | ∃ c : K, ∃ g ∈ G, V.valuation c ≤ γ ∧ w = c • g}

def matrix_reduction_step (G : Finset W) (A : Submodule K W) (w : W) (M : lattice_integral_closure K) : Prop := w ∉ A ∧ ∀ V, Over L Ω V → ∀ a : K,
  (∃ z ∈ A, a • w + z ∈ mem_3 V 1 (G : Set W)) ↔ V.valuation a ≤ weight_function_sieve_bilinear_intersection_axioms M V

def monomial_order_lt_single (o : monomial_order_type σ) (i j : σ) : Prop := Finsupp.single i 1 ≺[o] Finsupp.single j 1

def chain_of_boxes (o : monomial_order_type σ) (G : Finset W) (e : Basis σ K W) (M : σ → lattice_integral_closure K) : Prop :=
  ∀ i, matrix_reduction_step L Ω G (.span K (e '' {j | monomial_order_lt_single o j i})) (e i) (M i)

structure height_function_structure_valuation_module_main_theorems (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) (G : Finset W) (D : lattice_integral_closure K) (c : Submodule K W → lattice_integral_closure K)
    (ch : Submodule K W → ℝ) : Prop where
  span : Submodule.span K (G : Set W) = ⊤
  bot : c ⊥ = 0 ∧ ch ⊥ = 0
  step : ∀ A w M, matrix_reduction_step L Ω G A w M →
    linear_constraints L Ω (c (A ⊔ K ∙ w) - c A) (M - D) ∧ ch (A ⊔ K ∙ w) - ch A = B (M - D) (M - D)

def valuation_eventually_max (e : Basis σ K W) : W →ₗ[K] MvPolynomial σ K := e.constr K X

def invariant_point_nearby (G : Finset W) (e : Basis σ K W) (m : ℕ) (D : lattice_integral_closure K) (V : ValuationSubring K) (φ : MvPolynomial σ K) : Prop :=
  φ ∈ mem_3 V (weight_function_sieve_bilinear_intersection_axioms D V) ((valuation_eventually_max e '' (G : Set W)) ^ m)

def mono [Fintype σ] (M : σ → lattice_integral_closure K) (α : σ →₀ ℕ) : lattice_integral_closure K := ∑ i, (α i : ℚ) • M i

def genus_bound_with_ratios [Fintype σ] (o : monomial_order_type σ) (m : ℕ) (I : Finset (σ →₀ ℕ)) : Prop :=
  ∀ α ∈ I, ∑ i, α i = m ∧ ∀ β : σ →₀ ℕ, ∑ i, β i = m → β ≺[o] α → β ∈ I

end Lattice

variable (K) in
def norm_of_finset [Algebra F K] (S : Finset F) : lattice_integral_closure K := mk_word (algebraMap F K ∘ fun s : S => (s : F))

variable (K) in
def list_norm_sum [Algebra F K] (l : List F) : lattice_integral_closure K := (l.map fun u => norm_of_finset K {1, u}).sum

def list_not_in_image [Algebra Ω F] (l : List F) : Prop := ∀ u ∈ l, ∀ c : Ω, u ≠ algebraMap Ω F c

def height_condition_complex {W σ : Type} [AddCommGroup W] [Module K W] [Algebra F K] (o : monomial_order_type σ) (G : Finset W)
    (e : Basis σ K W) (M : σ → lattice_integral_closure K) (E : lattice_integral_closure K) (H : σ → Finset (σ →₀ F)) : Prop := ∀ i,
  (∀ h ∈ H i, (∀ j, monomial_order_lt_single o i j → h j = 0) ∧ ∀ V, Over L Ω V →
    h.sum (fun j a => algebraMap F K a • e j) ∈ mem_3 V (weight_function_sieve_bilinear_intersection_axioms E V) (G : Set W)) ∧
  finset_nontrivial ((H i).image (· i)) ∧ equivalent_characters L Ω (norm_of_finset K ((H i).image (· i))) (M i + E)

variable (F) in
def norm_decomposition [Algebra F K] (N : lattice_integral_closure K) : Prop := ∃ S T : Finset F, finset_nontrivial S ∧ finset_nontrivial T ∧ equivalent_characters L Ω N (norm_of_finset K S - norm_of_finset K T)

variable (F) in
def line_chart [Algebra F K] (N : lattice_integral_closure K) (V : ValuationSubring K) : Set F := {a | V.valuation (algebraMap F K a) ≤ weight_function_sieve_bilinear_intersection_axioms N V}

variable {L Ω}

def valuation_subring_condition_valuation_module_main_theorems (b : Valuation Ω ℝ≥0) (V : ValuationSubring K) : Prop := ∀ a, b a ≤ 1 → algebraMap Ω K a ∈ V

variable {t : Ω} {Y : Type} [AddCommGroup Y] [Module Ω Y]

def bounded_to_subring (Λ : ValuationSubring K → Set Y) (ν : ring_hom_data L t → Y → ℝ≥0) (U : Submodule Ω Y) : Prop :=
  admissible_norm ν U ∧ ∀ (b : ring_hom_data L t) V, valuation_subring_condition_valuation_module_main_theorems b.1 V → ∀ φ ∈ U, ν b φ ≤ 1 → φ ∈ Λ V

def adjoin_simple_condition (ν : ring_hom_data L t → Y → ℝ≥0) (U : Submodule Ω Y) (S : Set Y) : Prop := ∀ s ∈ S, s ∈ U ∧ ∀ b, ν b s ≤ 1

variable (Ω) in
def ring_like_structure_on_relation (Λ : ValuationSubring K → Set Y) : Prop := ∀ V, 0 ∈ Λ V ∧ (∀ φ ∈ Λ V, ∀ ψ ∈ Λ V, φ + ψ ∈ Λ V) ∧
  ∀ c : Ω, algebraMap Ω K c ∈ V → ∀ φ ∈ Λ V, c • φ ∈ Λ V

def const_map_witt_vector_valuation_filtration_2 {J : Type} [Fintype J] (l : J → ring_hom_data L t → ℝ≥0) (b : ring_hom_data L t) (z : J → Ω) : ℝ≥0 :=
  Finset.univ.sup fun j => b.1 (z j) / l j b

def has_nat_size (l : ring_hom_data L t → ℝ≥0) : Prop := (∀ b, ∃ c : Ω, c ≠ 0 ∧ b.1 c = l b) ∧ finite_dg_structure fun b => neg_log (l b)

variable [Algebra Ω F] [Algebra F K]

variable (L) in
def filtration_data_structure_module_map_teichmuller {ι : Type} [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) (N : ι → lattice_integral_closure K) : Prop :=
  ∀ V, Over L Ω V → ∀ φ ∈ Λ V, ((∀ i, p i φ = 0) → φ = 0) ∧ ∀ i, (∀ j, i < j → p j φ = 0) → p i φ ∈ line_chart F (N i) V

variable (L Ω F) in
structure geometric_data [Module F Y] {ι : Type} (Λ : lattice_integral_closure K → ValuationSubring K → Set Y) (N : ι → lattice_integral_closure K) : Prop where
  T_r_determine_point : ∀ D D', equivalent_characters L Ω D D' → ∀ V, Over L Ω V → Λ D V = Λ D' V
  down : ∀ D (u : F) V φ, φ ∈ Λ (D + norm_of_finset K {1, u}) V → u • φ ∈ Λ (D + norm_of_finset K {1, u}) V → φ ∈ Λ D V
  up : ∀ D (u : F) V, ∀ φ ∈ Λ D V, ∀ ψ ∈ Λ D V, φ + u • ψ ∈ Λ (D + norm_of_finset K {1, u}) V
  adjusted_value : ∃ (_ : LinearOrder ι) (p : ι → Y →ₗ[Ω] F), ∀ D, filtration_data_structure_module_map_teichmuller L (Λ D) p fun i => N i + D

variable (F) in
def submodule_map_by_matrix {W σ : Type} [AddCommGroup W] [Module K W] (G : Finset W) (e : Basis σ K W) (m : ℕ) (I : Finset (σ →₀ ℕ))
    (D : lattice_integral_closure K) (V : ValuationSubring K) : Set (MvPolynomial σ F) :=
  {φ | φ.support ⊆ I ∧ invariant_point_nearby G e m D V (map (algebraMap F K) φ)}

@[reducible] def finset_linear_order_lift {σ : Type} (o : monomial_order_type σ) (I : Finset (σ →₀ ℕ)) : LinearOrder I :=
  LinearOrder.lift' (fun α => o.toSyn α.1) fun _ _ h => Subtype.ext (o.toSyn.injective h)

variable (K) in
def tag_of {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : lattice_integral_closure K :=
  norm_of_finset K S₀ + mono (fun j => norm_of_finset K (S j)) α

def cross_product_finset {J : Type} [Fintype J] (S₀ : Finset F) (S : J → Finset F) (α : J →₀ ℕ) : Finset F := S₀ * ∏ j, S j ^ α j

variable (Ω) in
def monomial_weight (S : Finset F) : divisor_data Ω F := neg_low_s Ω fun s : S => (s : F)

variable (L) in
def is_data_bundle (S : Finset F) (a : F) (Z : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) : Prop := a ≠ 0 ∧
  (∃ l : S → L, a = ∑ s : S, card_le_pow_self Ω (l s) * (s : F)) ∧ property_closed_under_division Ω a + monomial_weight Ω S = ∑ P ∈ Z, Finsupp.single P 1

variable (Ω) in
def field_setup (S₀ S : Finset F) : Prop := finset_nontrivial S₀ ∧ finset_nontrivial S ∧ Submodule.span Ω (S₀ : Set F) = bounded_element_submodule Ω (monomial_weight Ω S₀) ∧
  0 < (monomial_weight Ω S).degree_2 ∧ 2 * (genus_2 Ω F : ℤ) + (monomial_weight Ω S).degree_2 ≤ (monomial_weight Ω S₀).degree_2

variable (t) (y : F) (B : lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ)

variable (Ω) in
def scaled_finrank_bilinear_form (N N' : lattice_integral_closure K) : ℝ := finrank Ω⟮y⟯ F * B N N'

def threshold_count (N : lattice_integral_closure K) : ℝ := scaled_finrank_bilinear_form Ω y B (ef K t) N + 1 - genus_2 Ω F

variable (L)

def nonneg_pairing_def_lipschitz_homomorphism_fiber_function_2 (N : lattice_integral_closure K) : Prop := norm_decomposition L Ω F N ∧ 2 * (genus_2 Ω F : ℝ) ≤ scaled_finrank_bilinear_form Ω y B (ef K t) N

def compatibility_condition_extension_data_boundedness {ι : Type} [Fintype ι] (Λ : ValuationSubring K → Set Y) (N : ι → lattice_integral_closure K) (a : ℝ) : Prop :=
  ∃ (ν : ring_hom_data L t → Y → ℝ≥0) (U : Submodule Ω Y), bounded_to_subring Λ ν U ∧ (finrank Ω U : ℝ) = ∑ i, threshold_count t y B (N i) ∧
    ∑ i, scaled_finrank_bilinear_form Ω y B (N i) (N i) / 2 - a ≤ volume_of_submodule ν U

variable {L t}

structure Loc (E : lattice_integral_closure K → divisor_data Ω F) (l : lattice_integral_closure K → valuation_subring_data_reduced_basis_valuation Ω F → ring_hom_data L t → ℝ≥0) : Prop where
  add : ∀ N N' N'', norm_decomposition L Ω F N → norm_decomposition L Ω F N' → equivalent_characters L Ω N'' (N + N') → E N'' = E N + E N' ∧ l N'' = l N * l N'
  cl : ∀ S, finset_nontrivial S → E (norm_of_finset K S) = monomial_weight Ω S ∧ ∀ P b, l (norm_of_finset K S) P b = center_subring (fun s : S => (s : F)) P b.1
  size : ∀ N, norm_decomposition L Ω F N → ∀ P, has_nat_size (l N P)
  deg : ∀ N, norm_decomposition L Ω F N → scaled_finrank_bilinear_form Ω y B (ef K t) N = (E N).degree_2
  val : ∀ N, norm_decomposition L Ω F N → ∀ (b : ring_hom_data L t) a, (∀ V, valuation_subring_condition_valuation_module_main_theorems b.1 V → a ∈ line_chart F N V) →
    a ∈ bounded_element_submodule Ω (E N) ∧ ∀ P, b.1 (P.val (a * P.frame_K_of_other_place ^ E N P)) ≤ l N P b

def Base : Prop := conjecture_bundle_reduced_basis_valuation ∧ combined_axioms_bundle

def implies_for_all_valuation_extensions (p : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω], Ω → Prop) : Prop :=
  ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), transcendental_extension_setup L t → p L Ω t

def unconditional_property_lift (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K →
    (lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  universal_quantifier_wrapper_scheme_height_bounds fun L Ω K _ _ _ _ _ t x => ∀ B, bilinear_form_axioms L t x B → p L Ω K t x B

def valuation_transcendence_main (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → F → (lattice_integral_closure K →ₗ[ℚ] lattice_integral_closure K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  unconditional_property_lift fun L Ω K _ _ _ _ _ t x B => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [alg_closed_char_zero_with_transcendental_ext Ω F] (y : F), algebraMap F K y = x → p L Ω K F t y B

end bounded_height_framework.scheme_height_bounds.integral_element_structure
