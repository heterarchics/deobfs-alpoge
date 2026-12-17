import Proofs.derivation_galois_properties
import Proofs.valuation_divisibility_scheme

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.C
open IntermediateField Set GT Module Submodule Filter
open derivation_approximation_framework (uniform_bound_alg_closed for_all_finite_index_char_zero uniform_bound_forall for_all_field_extensions inductive_hypothesis_two_field inductive_property_scheme_degree_finrank_bounds entropy_method_data tangent_space_structure field_extension_finitely_generated cone_small_valuation type_g uniform_derivation_bound derivation_on_ideal_derivation_extension_algebraic transcendence_basis_special_element uniform_random_variable Box main_existence_theorem sl2_triple_quadratic_forms quotients_generate_top algebraic_elements_in_bottom independent_pair_structure ht rank_in_subset span_of_images project_2)
open transcendence_main_conjectures.P (uniformizer_weighted_valuation_condition finite_difference_condition)
open reduction_valuation_roth (Over)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open Fintype (card)
open special_subvariety_dynamical_conjectures (dual_algebraic_closure_Q)
open scoped Classical
section feasible_set_def
variable {k K M σ ι κ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def C_valuation_submodule_constructions_2 (m : ℕ) : Submodule k K := span k {g | type_g D μ m (fun _ => 1) g}
def Lw (m : ℕ) : Prop := 0 < m ∧ ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ C_valuation_submodule_constructions_2 D μ m
def reduction_maps_element_into_image (w : ℕ) (b : ι → K) (O : ValuationSubring K) : ℕ := max 1 (sInf {r | 0 < r ∧ ∀ i, uniformizer_weighted_valuation_condition D (fun _ => r) O w (b i) 1})
def digit_decomposition_quadratic_forms [Algebra K M] [Algebra k M] (y : M) (c : ℕ) : Submodule k M := span k {f | ∃ a ≤ c, ∃ g ∈ C_valuation_submodule_constructions_2 D μ a, f = algebraMap K M g * y ^ a}
def C_valuation_submodule_constructions_5 (Θ : K) (O : ValuationSubring K) : Prop := derivation_on_ideal_derivation_extension_algebraic k O ∧ ∀ g, cone_small_valuation D O 1 g 1 → O.valuation g ≤ O.valuation Θ
def gauge_maps_and_lattice_decompositions (F : Type) [Field F] [Algebra F K] (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) : Prop := ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ j, 1 ≤ O.valuation (f j) →
  uniformizer_weighted_valuation_condition D 0 O m (f j * Θ ^ m) 1 ∧ ((∀ i, b i ∈ O) → cone_small_valuation D O m (f j * Θ ^ m) 1)
def det_valuation (h : σ → K) : K := wronskian_det_derivation_valuation_bounds_6 D h / ∏ i, h i
def integral_valuation_lift (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) (A : Set K) : Prop := range f ⊆ A ∨ ∃ (ε l : K) (h : σ → K) (B : ℕ), wronskian_det_derivation_valuation_bounds_6 D h ≠ 0 ∧ l ≠ 0 ∧ l ∈ A ∧ (ε = l ∨ ε = 1 ∧ l⁻¹ ∈ range b) ∧
  (∀ i, l ^ B * h i ∈ A ∧ l ^ B / h i ∈ A) ∧ ∀ a ∈ insert 1 (range f), a / (ε * det_valuation D h / Θ) ^ m ∈ A
def good_tuple_condition_valuation_submodule_constructions (Θ : K) (b : ι → K) (m : ℕ) (f : κ → K) {N : ℕ} (x : Fin N → K) : Prop := 1 ∈ range x ∧ adjoin k (range x) = ⊤ ∧ ∃ (q : ℕ) (X : Fin q → K),
  (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ integral_valuation_lift D Θ b m f ((· / X i) '' range x)) ∧ ∀ c, ∃ e, span_of_images k x ^ (c + e) ≤ span_of_images k (X ^ c) * span_of_images k x ^ e
structure filtration_structure_valuation_submodule_constructions {F : Type} [Field F] [Algebra F K] (Θ : K) (x : ι → K) (Ψ : ℕ → ℕ → Submodule F K) : Prop where
  one : 1 ∈ Ψ 0 0 ∧ 1 ∈ Ψ 1 0 ∧ ∀ i, x i ∈ Ψ 0 1
  mul : ∀ c d c' d', Ψ c d * Ψ c' d' ≤ Ψ (c + c') (d + d')
  ext : ∀ (v : σ → K) (P : MvPolynomial σ k) g n r c c' d, wronskian_det_derivation_valuation_bounds_6 D v ≠ 0 → 0 < n → r % n = 1 % n → ∀ γ ∈ P.support, g ^ n ∈ Ψ (n * c) (n * d) →
    g ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ γ i) * det_valuation D v / Θ ∈ Ψ c' (r * d) → g * det_valuation D v / Θ ∈ Ψ (c + 1) d
def pull (j : K →+* M) (O : ValuationSubring M) : ℕ := if ∀ a, j a ∈ O then 1 else μ (O.comap j)
variable (k)
def finite_trivializing_set_exists : Prop := ∃ T : Finset K, ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∀ t ∈ T, t ∈ O) → μ O = 1
def sc_reaches_class (A : Finset K) (u : σ → K) (i : σ) (O : ValuationSubring K) : Prop := transcendence_basis_special_element k O u i ∧ uniform_random_variable O (u i) ∧ finite_difference_condition k A u ∧ (∀ a ∈ A, a ∈ O) ∧ ∀ O', (∀ a ∈ A, a ∈ O') → transcendence_basis_special_element k O' u i → O' = O
end feasible_set_def
def inductive_step_on_derivations (p : ∀ (k K M σ : Type) [Field k] [Field K] [Field M] [Algebra k K] [Algebra K M] [Algebra k M] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → M →
    (Option σ → Derivation k M M) → Prop) : Prop := entropy_method_data fun k K M _ _ _ _ _ _ => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D (y : M) E, tangent_space_structure (k := k) z D →
  adjoin K {y} = ⊤ → tangent_space_structure (k := k) (Option.elim · y (algebraMap K M ∘ z)) E → p k K M σ D y E
def inductive_step_on_valuations (k : Type) [Field k] (p : ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (O : ValuationSubring L), (O →+* S) →
    (σ → L) → σ → (σ → Derivation k L L) → (τ → Derivation k S S) → Prop) : Prop := ∀ (L S σ τ : Type) [Field L] [Field S] [Algebra k L] [Algebra k S] [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (O : ValuationSubring L) (φ : O →+* S) u i E (ε : {j // j ≠ i} ≃ τ) (w : τ → S) Δ, Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) → tangent_space_structure (k := k) u E → transcendence_basis_special_element k O u i → uniform_random_variable O (u i) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w (ε j)) → tangent_space_structure (k := k) w Δ → p L S σ τ O φ u i E Δ
def bounded_witt_vector_condition (v : Prop) (n B : ℕ) : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ [Algebra dual_algebraic_closure_Q k] μ l, field_extension_finitely_generated dual_algebraic_closure_Q k → (v → algebraic_elements_in_bottom k K) → card σ = n → (∀ O, 0 < μ O) → finite_trivializing_set_exists k μ → Lw D μ l → ∃ m ≤ B, Lw D μ m

def witt_vector_axioms : Prop := uniform_bound_forall fun k K _ _ _ _ _ _ _ D => (∀ μ m, (∀ g, g ∈ C_valuation_submodule_constructions_2 D μ m ↔ type_g D μ m (fun _ => 1) g) ∧ (finite_trivializing_set_exists k μ → (C_valuation_submodule_constructions_2 D μ m).FG) ∧ ((∀ O, 0 < μ O) → ∀ g ∈ C_valuation_submodule_constructions_2 D μ m, uniform_derivation_bound D m g) ∧
    (0 < m → C_valuation_submodule_constructions_2 D μ m ≠ ⊥ → Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ C_valuation_submodule_constructions_2 D μ m, ∃ g' ∈ C_valuation_submodule_constructions_2 D μ m, a = g / g'}) K → Lw D μ m)) ∧
  (∀ (ι : Type) [Finite ι] (b : ι → K), ∀ w > 0, finite_trivializing_set_exists k (reduction_maps_element_into_image D w b) ∧ ((∀ i, uniform_derivation_bound D w (b i)) → ∀ i, b i ∈ C_valuation_submodule_constructions_2 D (reduction_maps_element_into_image D w b) w)) ∧
  ∀ (F τ : Type) [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] [Fintype τ] [DecidableEq τ] (y : τ → K) D', tangent_space_structure (k := F) y D' →
    ∃ c ≠ (0 : K), ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ m g γ, cone_small_valuation D' O m (g * c ^ m) γ ↔ cone_small_valuation D O m g γ
def witt_vector_independence : Prop := ∀ n B, bounded_witt_vector_condition True n B → bounded_witt_vector_condition False n B
def witt_vector_compatibility_under_map : Prop := for_all_field_extensions fun k F _ K _ _ _ _ _ _ _ _ j => algebraic_elements_in_bottom k K → independent_pair_structure F j → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → K) D D', tangent_space_structure (k := k) z D → tangent_space_structure (k := F) (j ∘ z) D' →
  (∀ μ m, finite_trivializing_set_exists k μ → C_valuation_submodule_constructions_2 D' (pull μ j.toRingHom) m = span F (j '' C_valuation_submodule_constructions_2 D μ m)) ∧ ∀ (ι : Type) [Finite ι] (b : ι → K) μ', ∀ w > 0, (∀ O, 0 < μ' O) → (∀ i, j (b i) ∈ C_valuation_submodule_constructions_2 D' μ' w) →
    (∀ i, uniform_derivation_bound D w (b i)) ∧ ∀ m, ∀ g ∈ C_valuation_submodule_constructions_2 D (reduction_maps_element_into_image D w b) m, j g ∈ C_valuation_submodule_constructions_2 D' μ' m
def valuation_characterization_via_subrings_valuation_submodule_constructions : Prop := inductive_step_on_derivations fun _ _ M _ _ _ _ _ _ _ _ _ D y E => ∀ μ, ∃ (𝒱 : Set (ValuationSubring M)) (I : ValuationSubring M), (∀ O ∈ insert I 𝒱, C_valuation_submodule_constructions_5 E (y ^ 2)⁻¹ O) ∧ uniform_random_variable I y⁻¹ ∧
  ∀ c f, f ∈ digit_decomposition_quadratic_forms D μ y c ↔ (∀ O ∈ 𝒱, f ∈ O) ∧ I.valuation f ≤ I.valuation y ^ c
def derivation_valuation_transfer_valuation_submodule_constructions : Prop := inductive_step_on_derivations fun k K M _ _ _ _ _ _ _ _ _ D y E => ∀ w > 0, (∀ g, uniform_derivation_bound D w g → ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∃ a, algebraMap K M a ∉ O) → uniformizer_weighted_valuation_condition E (fun _ => w) O w (algebraMap K M g * y ^ w * (y ^ 2)⁻¹ ^ w) 1) ∧
  ∀ (ι κ : Type) [Finite ι] (b : ι → K) (g : κ → K), ∀ m > 0, b ≠ 0 → (∀ i, uniform_derivation_bound D w (b i)) → (∀ j, g j ∈ C_valuation_submodule_constructions_2 D (reduction_maps_element_into_image D w b) m) →
    gauge_maps_and_lattice_decompositions E k (y ^ 2)⁻¹ (fun i => algebraMap K M (b i) * y ^ w) m fun j => algebraMap K M (g j) * y ^ m

def filtration_existence_under_map : Prop := inductive_step_on_valuations dual_algebraic_closure_Q fun L S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (𝒱 : Set (ValuationSubring L)) (I : ValuationSubring L) (Θ y : L) (h : u i * Θ ∈ O) (F ι : Type) [Field F] [Algebra F S]
  [Fintype ι] (x : ι → O), (∀ U ∈ insert I 𝒱, C_valuation_submodule_constructions_5 E Θ U) → uniform_random_variable I y⁻¹ → φ ⟨u i * Θ, h⟩ ≠ 0 → range (algebraMap F S) ⊆ project_2 φ {a | ∀ U ∈ insert I 𝒱, a ∈ U} → ∃ Ψ : ℕ → ℕ → Submodule F S,
    filtration_structure_valuation_submodule_constructions Δ (φ ⟨_, h⟩) (φ ∘ x) Ψ ∧ ∀ c d, (Ψ c d : Set S) = project_2 φ {f | (∀ U ∈ 𝒱, U.valuation f ≤ ht (fun i => (x i : L)) U ^ d) ∧ I.valuation f ≤ I.valuation y ^ c * ht (fun i => (x i : L)) I ^ d}
def module_membership_property : Prop := inductive_property_scheme_degree_finrank_bounds fun F K S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ _ D Δ => ∀ N (x : Fin N → K) (Ψ : ℕ → ℕ → Submodule F S) (ι κ : Type) (Θ a : K) (b : ι → K) (f : κ → K) m w lam W,
  filtration_structure_valuation_submodule_constructions Δ (algebraMap K S Θ) (algebraMap K S ∘ x) Ψ → Θ ≠ 0 → good_tuple_condition_valuation_submodule_constructions D Θ b m f x → (∀ i, algebraMap K S (b i) ∈ Ψ w 0) → sl2_triple_quadratic_forms (Ψ (lam * W) 0) (algebraMap K S a) ξ W →
    ∃ d, ∀ J, ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), algebraMap K S (a ^ (m * J) * g) ∈ Ψ ((lam + 1) * m * W * J) d
def valuation_subring_implication_valuation_submodule_constructions : Prop := uniform_bound_forall fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite ι] [Finite κ] (Θ : K) (b : ι → K) (f : κ → K), ∀ m > 0, Θ ≠ 0 → gauge_maps_and_lattice_decompositions D F Θ b m f → ∀ O : ValuationSubring K, Over F O → integral_valuation_lift D Θ b m f O
def valuation_to_finite_sequence : Prop := uniform_bound_forall fun F K _ _ _ _ _ _ _ D => ∀ (ι κ : Type) [Finite κ] (Θ : K) (b : ι → K) (f : κ → K) m, (∀ O : ValuationSubring K, Over F O → integral_valuation_lift D Θ b m f O) → ∃ (N : ℕ) (x : Fin N → K), good_tuple_condition_valuation_submodule_constructions D Θ b m f x
def holds_for_all_fields (p : ∀ (k K M σ F : Type) [Field k] [Field K] [Field M] [Field F] [Algebra k K] [Algebra K M] [Algebra k M] [Algebra k F] [Algebra F M] [Fintype σ] [DecidableEq σ],
    (σ → Derivation k K K) → (ValuationSubring K → ℕ) → M → (Option σ → Derivation k M M) → Prop) : Prop := inductive_step_on_derivations fun k K M σ _ _ _ _ _ _ _ _ D y E => ∀ [Algebra dual_algebraic_closure_Q k] μ l (F : Type) [Field F]
  [Algebra k F] [Algebra F M] [IsScalarTower k F M], field_extension_finitely_generated dual_algebraic_closure_Q k → algebraic_elements_in_bottom k K → (∀ O, 0 < μ O) → finite_trivializing_set_exists k μ → Lw D μ l → p k K M σ F D μ y E
def graded_algebra_growth_property : Prop := inductive_step_on_derivations fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ l, finite_trivializing_set_exists k μ → Lw D μ l → (∀ c c', (digit_decomposition_quadratic_forms D μ y c).FG ∧ digit_decomposition_quadratic_forms D μ y c * digit_decomposition_quadratic_forms D μ y c' ≤ digit_decomposition_quadratic_forms D μ y (c + c')) ∧ ∃ J > 0,
  quotients_generate_top k (digit_decomposition_quadratic_forms D μ y (2 * l * J) : Set M) ∧ ∀ i > 0, l * (i * J) ^ (card σ + 1) ≤ (card σ + 1).factorial * finrank k (digit_decomposition_quadratic_forms D μ y (2 * l * J) ^ i :)
def box_span_membership_property : Prop := holds_for_all_fields fun k _ M _ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ lam, ∀ W > 0, Box k F (digit_decomposition_quadratic_forms D μ y (lam * W) : Set M) (2 * W) →
  (Function.Surjective (algebraMap F M) → Algebra.IsAlgebraic (adjoin k (digit_decomposition_quadratic_forms D μ y (lam + 1) : Set M)) M) ∧ ∀ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → M) (f : κ → M) w, ∀ m > 0,
    (∀ i, b i ∈ digit_decomposition_quadratic_forms D μ y w) → gauge_maps_and_lattice_decompositions E F (y ^ 2)⁻¹ b m f → ∃ w', ∀ J, ∃ θ ≠ (0 : M), ∀ g ∈ span F (insert 1 (range f)) ^ (W * J), θ * g ∈ span F (digit_decomposition_quadratic_forms D μ y ((lam + 1) * m * W * J + w') : Set M)

def valuation_covering_property : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w : ℕ), finite_trivializing_set_exists k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) → ∃ (N : ℕ) (x : Fin N → K)
  (𝒢 : Set (ValuationSubring K)), (∀ O ∈ 𝒢, ∃ c, pivot_condition k x σ O c) ∧ {O ∈ 𝒢 | μ O = 0}.Finite ∧ ∀ m g, (∀ O ∈ 𝒢, uniformizer_weighted_valuation_condition D μ O m g 1) → g ∈ C_valuation_submodule_constructions_2 D μ m
def transcendence_finiteness_property : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => (∀ O (u : σ → K) i (T : Finset K), transcendence_basis_special_element k O u i → uniform_random_variable O (u i) → (∀ t ∈ T, t ∈ O) → ∃ A ⊇ T, sc_reaches_class k A u i O) ∧
  ∀ N (x : Fin N → K), ∀ a ≠ (0 : K), {O : ValuationSubring K | O.valuation a < 1 ∧ ∃ c, pivot_condition k x σ O c}.Finite
def transcendental_element_valuation_property : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ (ι : Type) [Finite ι] (b : ι → K) μ (w l e : ℕ) (T : ValuationSubring K → Finset K), finite_trivializing_set_exists k μ → (∀ O : ValuationSubring K, if ∀ i, b i ∈ O then 0 < μ O ∧ μ O ≤ w else μ O = 0) →
  Lw D μ l → (∃ i, Transcendental k (b i)) → (∀ O, ∀ t ∈ T O, t ∈ O) → ∃ (O : ValuationSubring K) (u : σ → K) (i : σ) (A : Finset K) (m : ℕ) (t : K), 0 < m ∧ μ O = 0 ∧ sc_reaches_class k A u i O ∧ T O ⊆ A ∧
    (∀ U, derivation_on_ideal_derivation_extension_algebraic k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) ∧ type_g D μ m (fun U => (ht (Subtype.val : A → K) U)⁻¹ ^ e) t ∧ O.valuation (t * u i ^ m) = O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m
def local_ring_approximation_property : Prop := ∀ (k : Type) [Field k] [CharZero k], inductive_step_on_valuations k fun L _ _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ (A : Finset L) μ g, ∀ m > 0, sc_reaches_class k A u i O → finite_trivializing_set_exists k μ → (∀ U, derivation_on_ideal_derivation_extension_algebraic k U → (∀ a ∈ A, a ∈ U) → U.valuation (u i) = 1 → μ U = 1) →
  type_g E μ m (fun U => (ht (Subtype.val : A → L) U)⁻¹) g → (∀ U ≠ O, derivation_on_ideal_derivation_extension_algebraic k U → uniformizer_weighted_valuation_condition E (fun _ => m) U m g 1 ∧ ((∀ a ∈ A, a ∈ U) → cone_small_valuation E U 1 (u i)⁻¹ 1)) ∧ ∃ h, uniform_derivation_bound Δ m (φ ⟨u i ^ m * g, h⟩)
def reduction_mod_W {k L S σ : Type} [Field k] [Field L] [Field S] [Algebra k L] [Fintype σ] [DecidableEq σ] {O : ValuationSubring L} (φ : O →+* S) (π : L) (E : σ → Derivation k L L)
    (μ : ValuationSubring L → ℕ) (m : ℕ) : Set S := project_2 φ ((π ^ m * ·) '' C_valuation_submodule_constructions_2 E μ m)
def valuation_subring_extension_to_rational_function : Prop := ∀ (L S : Type) [Field L] [Field S] (O : ValuationSubring L) (φ : O →+* S), Function.Surjective φ → IsLocalHom φ → ∃ (O' : ValuationSubring (RatFunc L)) (φ' : O' →+* RatFunc S),
  Function.Surjective φ' ∧ IsLocalHom φ' ∧ O'.comap (algebraMap L (RatFunc L)) = O ∧ (∀ π, uniform_random_variable O π → uniform_random_variable O' (algebraMap L (RatFunc L) π)) ∧ (∃ h, φ' ⟨RatFunc.X, h⟩ = RatFunc.X) ∧
    ∀ a : O, ∃ h, φ' ⟨algebraMap L (RatFunc L) (a : L), h⟩ = algebraMap S (RatFunc S) (φ a)
def nonarchimedean_extension_exists : Prop := ∀ (k : Type) [Field k] [Algebra dual_algebraic_closure_Q k], inductive_step_on_valuations k fun _ S _ _ _ _ _ _ _ _ _ _ O φ u i E Δ => ∀ μ (ι κ : Type) [Finite ι] [Finite κ] (b : ι → S) (g : κ → S), ∀ w > 0, ∀ m > 0, field_extension_finitely_generated dual_algebraic_closure_Q k → μ O = 0 → b ≠ 0 →
  (∀ j, b j ∈ reduction_mod_W φ (u i) E μ w ∧ uniform_derivation_bound Δ w (b j)) → quotients_generate_top k (range b) → (∃ c ≠ 0, c ∈ reduction_mod_W φ (u i) E μ (w + 1)) → (∀ j, g j ∈ C_valuation_submodule_constructions_2 Δ (reduction_maps_element_into_image Δ w b) m) →
    ∃ c ≠ 0, ∃ a, ∀ J, ∀ p ∈ span_of_images k g ^ J, c * p ∈ reduction_mod_W φ (u i) E μ (a + m * J)
def complex_finite_type_ranking : Prop := ∀ (k : Type) [Field k] [Algebra dual_algebraic_closure_Q k], inductive_step_on_valuations k fun _ S _ τ _ _ _ _ _ _ _ _ O φ u i E _ => ∀ μ (z : τ → S) (g c : S) a w, ∀ m > 0, field_extension_finitely_generated dual_algebraic_closure_Q k → μ O = 0 → (∀ U ≠ O, 0 < μ U) → IsTranscendenceBasis k z → g ≠ 0 → c ≠ 0 →
  (∀ j ≤ 1, ∃ c' ≠ 0, c' ∈ reduction_mod_W φ (u i) E μ (w + j)) → (∀ J, ∀ p ∈ span k (insert 1 (range z)) ^ J, c * (g ^ J * p) ∈ reduction_mod_W φ (u i) E μ (a + m * J)) →
    ∃ h ≠ 0, ∀ p ∈ insert 1 (range z), h * p ∈ reduction_mod_W φ (u i) E μ ((card τ + 3) * m + 1)
def inductive_transcendence_basis_property_valuation_submodule_constructions : Prop := ∀ d B, bounded_witt_vector_condition False d B → uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ [Algebra dual_algebraic_closure_Q k] (Θ : K) (b : Option σ → K), ∀ w > 0, field_extension_finitely_generated dual_algebraic_closure_Q k → card σ = d + 1 → Θ ≠ 0 → (∀ o, uniform_derivation_bound D w (b o * Θ ^ w)) →
  (IsTranscendenceBasis k fun i => b (some i) / b none) → ∃ m > 0, m ≤ (d + 4) * B ∧ ∃ f : σ → K, IsTranscendenceBasis k f ∧ gauge_maps_and_lattice_decompositions D k Θ b m f

def relation_degree_field_existence : Prop := holds_for_all_fields fun _ _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y E => ∀ d B : ℕ, bounded_witt_vector_condition False d B → d < card σ → Algebra.trdeg F M = (d + 1 : ℕ) → ∃ (w q : ℕ) (b : Fin q → M) (f : Fin (d + 1) → M),
  ∃ m > 0, m ≤ (d + 4) * B ∧ (∀ i, b i ∈ digit_decomposition_quadratic_forms D μ y w) ∧ IsTranscendenceBasis F f ∧ gauge_maps_and_lattice_decompositions E F (y ^ 2)⁻¹ b m f
def transcendence_linear_dependence_condition_valuation_submodule_constructions : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ ξ D => ∀ J ≠ (0 : K), ∀ i₀, let γ := fun i => ξ i * D i J / J; 2 ≤ Algebra.trdeg (adjoin k (range γ)) K →
  ∃ a ≠ (0 : σ → ℤ), ∃ c : ℤ, a i₀ = 0 ∧ ∑ i, (a i : K) * γ i = c
def height_multiplicative_transcendence_main_conjectures : Prop := inductive_step_on_derivations fun k _ M σ _ _ _ _ _ _ _ _ D y _ => ∀ μ c, (∀ O, 0 < μ O) → Algebra.IsAlgebraic (adjoin k (digit_decomposition_quadratic_forms D μ y c : Set M)) M → ∃ m ≤ 2 * (1 + (card σ + 1) * c), Lw D μ m
def box_condition_from_span_valuation_submodule_constructions : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ f _ => ∀ N (V : Set K), ∀ θ ≠ (0 : K), (∀ g ∈ span k (insert 1 (range f)) ^ (card σ * N), θ * g ∈ V) → Box k K V N
def inductive_linear_witness_bound_valuation_submodule_constructions : Prop := holds_for_all_fields fun k _ M σ F _ _ _ _ _ _ _ _ _ _ _ D μ y _ => ∀ d B t w N : ℕ, algebraic_elements_in_bottom F M → Algebra.trdeg F M = d → d ≤ card σ → 0 < B → (∀ d', d = d' + 1 → bounded_witt_vector_condition False d' B) → 0 < w → w ≤ t * N →
  Box k F (digit_decomposition_quadratic_forms D μ y w : Set M) N → ∃ m ≤ 32 * (card σ + 3) ^ 3 * B * t, Lw D μ m
def homogeneous_dynamical_system {k K : Type} [Field k] [Field K] [Algebra k K] (U : Submodule k K) (T : ℕ) : Prop := ∀ (E : IntermediateField k K) (q : ℕ), Algebra.trdeg k E = q → ∀ i > 0,
  finrank k (U ^ i :) ≤ (T * i + 1) ^ q * rank_in_subset E ((U ^ i :) : Set K)
def rank_bound_implies_growth_bound : Prop := inductive_hypothesis_two_field fun _ _ _ _ _ _ τ U => ∀ T, main_existence_theorem τ U T → homogeneous_dynamical_system U T
def existence_of_intermediate_field_with_box_valuation_submodule_constructions : Prop := uniform_bound_alg_closed fun k K _ _ _ => field_extension_finitely_generated k K → algebraic_elements_in_bottom k K → ∀ n : ℕ, Algebra.trdeg k K = n → 0 < n → ∀ U : Submodule k K, U.FG → quotients_generate_top k (U : Set K) → ∃ F : IntermediateField k K, F ≠ ⊥ ∧
  algebraic_elements_in_bottom F K ∧ ∃ j > 0, ∃ T > 0, ∃ j' > 0, ∃ N, homogeneous_dynamical_system (U ^ j) T ∧ Box k F ((U ^ (j * j') :) : Set K) N ∧ T * j' ≤ 2 ^ (2 * (n + 2) ^ 2) * N
def frequently_rank_product_bound : Prop := uniform_bound_alg_closed fun k K _ _ _ => field_extension_finitely_generated k K → algebraic_elements_in_bottom k K → ∀ n : ℕ, Algebra.trdeg k K = n → ∀ (U : Submodule k K) (τ : ℕ → ℝ), U.FG → U ≠ ⊥ → quotients_generate_top k (U : Set K) → (∀ d, 0 < τ d) → Antitone τ →
  (∀ (F : IntermediateField k K) (d j N : ℕ), algebraic_elements_in_bottom F K → Algebra.trdeg F K = d → d < n → 0 < j → Box k F ((U ^ j :) : Set K) N → τ d * N ≤ j) →
    ∃ᶠ i : ℕ in atTop, (finrank k (U ^ i :) : ℝ) ≤ ∏ d ∈ Finset.range n, (n * 2 ^ (2 * (n + 2) ^ 2) * i / τ d + 1)
def inductive_bound_propagation_valuation_submodule_constructions : Prop := ∀ (n : ℕ) (b : ℕ → ℕ), Monotone b → 0 < b 0 → (∀ d < n, bounded_witt_vector_condition False d (b d)) → bounded_witt_vector_condition True n (2 ^ (4 * (n + 3) ^ 3) * ∏ d ∈ Finset.range n, b d)
def tower_exponential_bound_valuation_submodule_constructions : Prop := ∀ n, bounded_witt_vector_condition False n (2 ^ 2 ^ (n + 10))
def linear_witness_implies_w0_condition : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ [Algebra dual_algebraic_closure_Q k] μ l, field_extension_finitely_generated dual_algebraic_closure_Q k → (∀ O, 0 < μ O) → Lw D μ l → ∀ m ≥ (card σ + 2) * (l + 1) ^ 2, quotients_generate_top k (C_valuation_submodule_constructions_2 D μ m : Set K)
def p_adic_density_averaging : Prop := valuation_axioms_and_properties.height_data_structure_ultrafilter_limit_independence
def conjecture_implies_weak_conjecture : Prop := valuation_axioms_and_properties.height_data_structure_ultrafilter_limit_independence → valuation_axioms_and_properties.algebraic_closure_property_valuation_divisibility_property_scheme
def auxiliary_plus_conjecture_implies_conjecture : Prop := derivation_approximation_framework.adjugate_height_bound → valuation_axioms_and_properties.height_data_structure_ultrafilter_limit_independence → valuation_axioms_and_properties.automorphism_count_bound_property
end transcendence_main_conjectures.C
