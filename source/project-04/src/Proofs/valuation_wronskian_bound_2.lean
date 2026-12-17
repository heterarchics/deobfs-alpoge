import Proofs.field_extension_decomposition
import Proofs.transcendence_valuation_cover
import Proofs.derivation_valuation_extension_2

set_option autoImplicit false
noncomputable section
namespace derivation_approximation_framework
open IntermediateField GT reduction_valuation_roth transcendence_bounded_freeness.dual_pair_separation.J Submodule Set
section feasible_set_def
variable {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
structure tangent_space_structure (z : σ → K) (D : σ → Derivation k K K) : Prop where
  fg : (⊤ : IntermediateField k K).FG
  tb : IsTranscendenceBasis k z
  dual : ∀ a b, D a (z b) = if a = b then 1 else 0
def cone_small_valuation (D : σ → Derivation k K K) (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop :=
  ∃ u : σ → K, (∀ i, u i ∈ O) ∧ O.valuation g ≤ γ * O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m
variable (k) in
def derivation_on_ideal_derivation_extension_algebraic (O : ValuationSubring K) : Prop := IsDiscreteValuationRing O ∧ Over k O
def full_diophantine_data (D : σ → Derivation k K K) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop := ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → cone_small_valuation D O m g (w O)
def ht [Fintype ι] (b : ι → K) (O : ValuationSubring K) : O.ValueGroup := max 1 (value_group_of_family O b)
variable (k) in
def transcendence_basis_special_element (O : ValuationSubring K) (u : σ → K) (i : σ) : Prop := IsTranscendenceBasis k u ∧ O.valuation (u i) < 1 ∧
  ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (MvPolynomial.aeval u P) = 1
def uniform_random_variable (O : ValuationSubring K) (π : K) : Prop := π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π
def is_orthogonal_all_levels (δ : K → K) (O : ValuationSubring K) (S : Set K) : Prop := ∀ a ∈ S, a ∈ O → δ a ∈ O
def etale_coordinate_sections (O : ValuationSubring K) (θ : K) (χ : Polynomial k) : Prop := χ.Monic ∧ Polynomial.aeval θ χ = 0 ∧
  (∀ n, algebraMap k K (χ.coeff n) ∈ O) ∧ O.valuation (Polynomial.aeval θ χ.derivative) = 1
variable (k K) in
def complex_points_of_subalgebra : Prop := ∀ S : Finset K, Nonempty (Algebra.adjoin k (S : Set K) →ₐ[k] k)
def independent_pair_structure (F : Type) {L : Type} [Field F] [Field L] [Algebra F L] [Algebra k L] (j : K →ₐ[k] L) : Prop :=
  adjoin F (range j) = ⊤ ∧ Algebra.trdeg F L = Algebra.trdeg k K
end feasible_set_def
abbrev field_extension_finitely_generated (k K : Type) [Field k] [Field K] [Algebra k K] : Prop := (⊤ : IntermediateField k K).FG
def uniform_bound_alg_closed (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], p k K
def for_all_finite_index_char_zero (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], Prop) : Prop :=
  uniform_bound_alg_closed fun k K _ _ _ => field_extension_finitely_generated k K → ∀ (σ : Type) [Fintype σ] [DecidableEq σ], p k K σ
def uniform_bound_forall (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → K) → (σ → Derivation k K K) → Prop) : Prop :=
  for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ z D, tangent_space_structure z D → p k K σ z D
def for_all_field_extensions (p : ∀ (k F L K : Type) [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K], (K →ₐ[k] L) → Prop) : Prop :=
  entropy_method_data fun k F L _ _ _ _ _ _ => ∀ (K : Type) [Field K] [Algebra k K] j, p k F L K j

def implies_full_data : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ z : σ → K, IsTranscendenceBasis k z → (∃! D, tangent_space_structure (k := k) z D) ∧
  ∀ z' D, tangent_space_structure (k := k) z' D → wronskian_det_derivation_valuation_bounds_6 D z ≠ 0 ∧ ∀ D', tangent_space_structure (k := k) z D' → ∀ u, wronskian_det_derivation_valuation_bounds_6 D u = wronskian_det_derivation_valuation_bounds_6 D z * wronskian_det_derivation_valuation_bounds_6 D' u
def valuation_extension_property_derivation_approximation_framework : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, transcendence_basis_special_element k O u i → derivation_on_ideal_derivation_extension_algebraic k O ∧ (∀ j, u j ∈ O) ∧ (∃ π, uniform_random_variable O π) ∧ (∀ π, uniform_random_variable O π → transcendence_basis_special_element k O (Function.update u i π) i) ∧
  (∀ D, tangent_space_structure (k := k) u D → ∀ z : σ → K, O.valuation (wronskian_det_derivation_valuation_bounds_6 D z * u i) ≤ ∏ j, O.valuation (z j) ∧ ((∀ j, z j ∈ O) → O.valuation (wronskian_det_derivation_valuation_bounds_6 D z * u i) < 1)) ∧
  ∀ (S : Type) [Field S] [Algebra k S] (φ : O →+* S) (w : {j // j ≠ i} → S), Function.Surjective φ → IsLocalHom φ →
    (∀ c : k, ∃ h, φ ⟨algebraMap k K c, h⟩ = algebraMap k S c) → (∀ j, ∃ h, φ ⟨u j.1, h⟩ = w j) → field_extension_finitely_generated k S ∧ IsTranscendenceBasis k w
def derivation_valuation_dichotomy_derivation_approximation_framework : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → (∀ a, cone_small_valuation D O 1 a 1) ∨ ∃ (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ uniform_random_variable O (u i)
def valuation_ring_derivation_extension_derivation_approximation_framework : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ (O : ValuationSubring K) θ (χ : Polynomial k) (δ : Derivation ℤ K K), etale_coordinate_sections O θ χ →
  is_orthogonal_all_levels δ O (range (algebraMap k K)) → is_orthogonal_all_levels δ O (adjoin k {θ})
def valuation_ring_special_element_existence : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i, transcendence_basis_special_element k O u i → (∃ h, IsIntegral (O.comap (algebraMap (adjoin k (range u)) K)) h ∧ O.valuation h = 1 ∧
    ∀ O', transcendence_basis_special_element k O' u i → O' = O ∨ O'.valuation h < 1) ∧
  (uniform_random_variable O (u i) → ∃ (θ : K) (χ : Polynomial (adjoin k (range u))), adjoin (adjoin k (range u)) {θ} = ⊤ ∧ etale_coordinate_sections O θ χ)
def derivation_vanishing_on_adjoin_derivation_approximation_framework : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ O (u : σ → K) i (δ : Derivation ℤ K K), transcendence_basis_special_element k O u i → uniform_random_variable O (u i) →
  is_orthogonal_all_levels δ O (range (algebraMap k K) ∪ range u) → is_orthogonal_all_levels δ O univ
def height_function_diameter_properties_derivation_approximation_framework : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ z D => ∀ O, derivation_on_ideal_derivation_extension_algebraic k O → cone_small_valuation D O 1 1 (ht z O ^ (2 * Fintype.card σ)) ∧
  (∀ (u : σ → K) i m g γ, transcendence_basis_special_element k O u i → uniform_random_variable O (u i) → (cone_small_valuation D O m g γ ↔ O.valuation g ≤ γ * O.valuation (wronskian_det_derivation_valuation_bounds_6 D u) ^ m)) ∧
  ∀ m g γ, cone_small_valuation D O m g γ → (∀ g', cone_small_valuation D O m g' γ → cone_small_valuation D O m (g + g') γ) ∧ (∀ m' g' γ', cone_small_valuation D O m' g' γ' → cone_small_valuation D O (m + m') (g * g') (γ * γ')) ∧
    ∀ a γ', O.valuation a * γ ≤ γ' → cone_small_valuation D O m (a * g) γ'
def height_bound_via_algebraic_map_derivation_approximation_framework : Prop := for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → K) D (y : τ → L) D',
  tangent_space_structure (k := k) z D → tangent_space_structure (k := F) y D' → Algebra.IsAlgebraic (adjoin F (range j)) L →
    ∃ φ ≠ 0, ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ u, (∀ i, j (u i) ∈ O) → cone_small_valuation D' O 1 (φ * j (wronskian_det_derivation_valuation_bounds_6 D u)) 1
def multivariate_polynomial_vanishing_condition : Prop := entropy_method_data fun k F L _ _ _ _ _ _ => ∀ (σ τ : Type) [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (z : σ → L) D D' (e : τ ↪ σ),
  tangent_space_structure (k := k) z D → tangent_space_structure (k := F) (z ∘ e) D' → (∀ i ∉ range e, z i ∈ range (algebraMap F L)) →
    (∀ i a, D (e i) a = D' i a) ∧ ∀ O, derivation_on_ideal_derivation_extension_algebraic F O → ∀ m g γ, cone_small_valuation D O m g γ ↔ cone_small_valuation D' O m g γ
def uniform_bounded_property : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (z : ι → K) (x : κ → K), (∀ i, IsAlgebraic (adjoin k (range z)) (x i)) →
  ∃ d ≠ 0, ∃ l, ∀ O : ValuationSubring K, Over k O → O.valuation d * ht x O ≤ ht z O ^ l
def height_reduction_statement : Prop := uniform_bound_forall fun k K _ _ _ _ _ _ _ D => ∀ (ι : Type) [Fintype ι] (x : ι → K), (transcendence_basis_derivation_property k K → ∃ m > 0, ∃ g ≠ 0, full_diophantine_data D m (fun O => (ht x O)⁻¹) g) ∧
  (Algebra.IsAlgebraic (adjoin k (range x)) K → ∀ m > 0, ∀ g ≠ 0, full_diophantine_data D m (fun O => (ht x O)⁻¹) g → transcendence_basis_derivation_property k K)
def height_transfer_through_algebraic_map_derivation_approximation_framework : Prop := for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => transcendence_basis_derivation_property k K → field_extension_finitely_generated F L → Algebra.IsAlgebraic (adjoin F (range j)) L → transcendence_basis_derivation_property F L
def implies_integral_closure : Prop := uniform_bound_alg_closed fun K L _ _ _ => Algebra.IsAlgebraic K L → ∀ g ≠ (0 : L), ∃ e > 0, ∃ N ≠ (0 : K), ∀ (h_valuation_subring_5 : ValuationSubring K) (a : K),
  (∀ O : ValuationSubring L, O.comap (algebraMap K L) = h_valuation_subring_5 → O.valuation g ≤ O.valuation (algebraMap K L a)) → h_valuation_subring_5.valuation N ≤ h_valuation_subring_5.valuation a ^ e
def height_property_from_product_bound : Prop := entropy_method_data fun k K L _ _ _ _ _ _ => ∀ (σ ι κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] (z : σ → L) D (x : κ → K) M (w : Fin M → ι → K) g,
  tangent_space_structure (k := k) z D → Algebra.IsAlgebraic (adjoin k (range x)) K → Algebra.IsAlgebraic K L → 0 < M → g ≠ 0 →
  (∀ l, ∃ (θ : L) (χ : Polynomial K), adjoin K {θ} = ⊤ ∧ ∀ O, Over k O → (∀ i, algebraMap K L (w l i) ∈ O) → etale_coordinate_sections O θ χ) →
  full_diophantine_data D M (fun O => (ht (algebraMap K L ∘ x) O * ∏ l, ht (algebraMap K L ∘ w l) O)⁻¹) g → transcendence_basis_derivation_property k K
def height_property_from_algebraically_independent_set : Prop := for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => ∀ n (s : Fin n → F), AlgebraicIndependent k s → adjoin k (range s) = ⊤ → field_extension_finitely_generated k K → independent_pair_structure F j →
  transcendence_basis_derivation_property F L → transcendence_basis_derivation_property k K
def height_property_simplified_transfer : Prop := for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => field_extension_finitely_generated k K → independent_pair_structure F j → transcendence_basis_derivation_property F L → transcendence_basis_derivation_property k K
def eventually_prime_field_condition : Prop := uniform_bound_alg_closed fun K L _ _ _ => ∀ t : L, Transcendental K t → adjoin K {t} = ⊤ → ¬ transcendence_basis_derivation_property K L
def number_field_finiteness_bound : Prop := uniform_bound_alg_closed fun k K _ _ _ => ∀ (ι : Type) [Fintype ι] (s : ι → K) (u : K) (m : ℕ), Transcendental k u → ∃ W ≤ span k (range s),
  (∀ f ∈ W, ∀ O : ValuationSubring K, Over k O → O.valuation (u ^ m * f) ≤ value_group_of_family O s) ∧
  Module.finrank k (span k (range s)) ≤ Module.finrank k W + m * Module.finrank k⟮u⟯ (span k⟮u⟯ (range s))
def height_property_existence_and_transfer_derivation_approximation_framework : Prop := (for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => field_extension_finitely_generated k K → algebraic_elements_in_bottom k K → independent_pair_structure F j → algebraic_elements_in_bottom F L ∧
    (∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) ∧
    ∀ (F' L' : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Algebra k L'] [IsScalarTower k F' L'] (j' : K →ₐ[k] L') (s : F →ₐ[k] F'),
      independent_pair_structure F' j' → ∃ α : L →ₐ[k] L', (∀ a, α (j a) = j' a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F' L' (s c)) ∧
  uniform_bound_alg_closed fun k K _ _ _ => field_extension_finitely_generated k K → ∀ (F : Type) [Field F] [Algebra k F], ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra k L) (_ : IsScalarTower k F L)
    (j : K →ₐ[k] L), independent_pair_structure F j
def holds_for_all_fields (p : ∀ (Ω R L I : Type) [Field Ω] [Field R] [Field L] [Algebra Ω R] [Algebra Ω L] [Fintype I] [DecidableEq I], (I → R →ₐ[Ω] L) → Prop) : Prop :=
  uniform_bound_alg_closed fun Ω R _ _ _ => field_extension_finitely_generated Ω R → algebraic_elements_in_bottom Ω R → ∀ (L I : Type) [Field L] [Algebra Ω L] [Fintype I] [DecidableEq I] ι, derivation_extension_data ι → p Ω R L I ι
def steinberg_definition : Prop := (uniform_bound_alg_closed fun Ω R _ _ _ => field_extension_finitely_generated Ω R → ∀ (I : Type) [Fintype I], ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : I → R →ₐ[Ω] L), derivation_extension_data ι) ∧
  holds_for_all_fields fun Ω R L I _ _ _ _ _ _ _ ι => field_extension_finitely_generated Ω L ∧ algebraic_elements_in_bottom Ω L ∧ (complex_points_of_subalgebra Ω R → complex_points_of_subalgebra Ω L) ∧
    (∀ (κ : Type) (y : κ → R), IsTranscendenceBasis Ω y → IsTranscendenceBasis Ω fun p : I × κ => ι p.1 (y p.2)) ∧
    (∀ (κ : Type) (ψ : κ → R), LinearIndependent Ω ψ → LinearIndependent Ω fun J : I → κ => ∏ i, ι i (ψ (J i))) ∧
    (∀ i, independent_pair_structure (⨆ j : {j // j ≠ i}, (ι j.1).fieldRange :) (ι i)) ∧
    ∀ (L' I' : Type) [Field L'] [Algebra Ω L'] [Fintype I'] (ι' : I' → R →ₐ[Ω] L') (e : I ↪ I'), derivation_extension_data ι' → ∃ α : L →ₐ[Ω] L', ∀ i a, α (ι i a) = ι' (e i) a
def derivation_matrix_scalar : Prop := uniform_bound_alg_closed fun F K _ _ _ => ∀ r (ψ : Fin r → K) (B : Matrix (Fin r) (Fin r) F) (μ : K) (δ : Derivation F K K), transcendence_basis_derivation_property F K → algebraic_elements_in_bottom F K →
  LinearIndependent F ψ → adjoin F {a | ∃ i j, a = ψ i / ψ j} = ⊤ → (∀ i, δ (ψ i) = ∑ j, B i j • ψ j + μ * ψ i) → ∃ c : F, B = Matrix.scalar _ c
def property_closed_under_supremum : Prop := uniform_bound_alg_closed fun k L _ _ _ => ∀ (ι : Type) [Finite ι] (W : ι → IntermediateField k L), (∀ i, transcendence_basis_derivation_property k (W i)) → transcendence_basis_derivation_property k (⨆ i, W i :)
def torus_fourier_theta_series : Prop := for_all_field_extensions fun k F L K _ _ _ _ _ _ _ _ j => IsAlgClosed F → field_extension_finitely_generated k K → algebraic_elements_in_bottom k K → independent_pair_structure F j → ∀ W : IntermediateField F L, transcendence_basis_derivation_property F W →
  ∃ C : IntermediateField k K, transcendence_basis_derivation_property k C ∧ W ≤ adjoin F (j '' C)
def valuation_subring_existence_derivation_approximation_framework : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ (z : σ → K) (A : Subalgebra k K) (a : K), IsTranscendenceBasis k z → A.FG → a ∈ A → a ≠ 0 → a⁻¹ ∉ A →
  ∃ (O : ValuationSubring K) (u : σ → K) (i : σ), transcendence_basis_special_element k O u i ∧ (A : Set K) ⊆ O ∧ O.valuation a < 1
def valuation_over_or_comap : Prop := entropy_method_data fun k Ω R _ _ _ _ _ _ => field_extension_finitely_generated k R → ∀ (τ κ : Type) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] (t : τ → Ω) (u : τ ⊕ κ → R) O i,
  IsTranscendenceBasis k t → transcendence_basis_special_element k O u i → Over Ω O ∨ ∃ (u₀ : τ → Ω) (w : κ → R) (i₀ : τ), transcendence_basis_special_element k O (Sum.elim (algebraMap Ω R ∘ u₀) w) (.inl i₀) ∧
    transcendence_basis_special_element k (O.comap (algebraMap Ω R)) u₀ i₀ ∧ uniform_random_variable (O.comap (algebraMap Ω R)) (u₀ i₀) ∧ IsTranscendenceBasis Ω w
def derivation_trivial_action_derivation_approximation_framework : Prop := uniform_bound_forall fun k _ _ _ _ _ _ _ _ D => ∀ m > 0, ∀ g, full_diophantine_data D m (fun _ => 1) g → ∀ O, Over k O → cone_small_valuation D O m g 1
end derivation_approximation_framework
