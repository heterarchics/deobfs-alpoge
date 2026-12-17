import Proofs.valuation_covering_conditions
import Proofs.derivation_valuation_bound_2

set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.P
open MvPolynomial IntermediateField Set Module
open derivation_approximation_framework (uniform_bound_alg_closed for_all_finite_index_char_zero uniform_bound_forall tangent_space_structure cone_small_valuation type_g derivation_on_ideal_derivation_extension_algebraic transcendence_basis_special_element uniform_random_variable ht)
open transcendence_main_conjectures.W (hensel_lift_main stabilized_up_to_n valuation_derivation_degree)
open derivation_frame_existence.algebraic_independence_bounding (computable_function_closure_3)
open reduction_valuation_roth (witt_ideal Over)
open transcendence_bounded_freeness.dual_pair_separation.J (wronskian_det_derivation_valuation_bounds_6)
open Fintype (card)
open arithmetical_definability.evaluation_construction_data
section feasible_set_def
variable (k : Type) {K ι κ σ : Type} [Field k] [Field K] [Algebra k K] [Fintype ι] [Fintype κ] [Fintype σ] [DecidableEq σ]
def valuation_int_part (O : ValuationSubring K) (a : K) : ℕ := sSup {e | ∀ π, uniform_random_variable O π → O.valuation a ≤ O.valuation π ^ e}
def finite_difference_condition (A : Finset K) (h : σ → K) : Prop := (∀ i, h i ∈ A) ∧ ∃ D, tangent_space_structure (k := k) h D ∧ ∀ i a, stabilized_up_to_n k A a → stabilized_up_to_n k A (D i a)
def Sc (z : ι → K) (p : K) (A : Finset K) (h : σ → K) (η : K) : Prop := finite_difference_condition k A h ∧ η ∈ range z ∧ ∀ O : ValuationSubring K, Over k O → (∀ a ∈ A, a ∈ O) →
  O.valuation η = ht z O ∧ ((∀ i, O.valuation (h i) = 1) → O.valuation η = 1 ∧ O.valuation p = 1)
variable (σ) in
def Sc_dense (z : ι → K) (p : K) (Ξ : Set K) : Prop := ∀ O : ValuationSubring K, Over k O → ∃ (A : Finset K) (h : σ → K) (η : K), ↑A ⊆ Ξ ∧ (∀ a ∈ A, a ∈ O) ∧ Sc k z p A h η
def valuation_adjusted_sequence (O : ValuationSubring K) (h : σ → K) : Prop := ∃ (i : σ) (y : σ → K), transcendence_basis_special_element k O y i ∧ y i = h i ∧ ∀ j ≠ i, y j = h j ^ valuation_int_part O (h i) / h i ^ valuation_int_part O (h j)
def fast_growing_structure (n s : ℕ) (Λ : ℕ → Submodule k K) (x : ι → K) : Prop := (∀ i j, Λ i * Λ j ≤ Λ (i + j)) ∧ (∃ u ≠ 0, ∀ i, u * x i ∈ Λ 1) ∧ 1 ∈ Λ 0 ∧ ∀ j > 0, (Λ j).FG ∧ finrank k (Λ j) ≤ (s * j) ^ n
variable {k} (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ)
def uniformizer_weighted_valuation_condition (O : ValuationSubring K) (m : ℕ) (g : K) (γ : O.ValueGroup) : Prop := ∀ π, uniform_random_variable O π → cone_small_valuation D O m (g * π ^ (m - m ⌈/⌉ μ O)) γ
def linear_combination_tau (z : ι → K) (m c : ℕ) : Submodule k K := Submodule.span k {g | type_g D μ m (fun O => ht z O ^ c) g}
def nontrivial_span (c : ℕ) (z : ι → K) : Prop := ∀ m > 0, linear_combination_tau D μ z m c ≠ ⊥
def growth_param_conditions (l : ℕ) (z : ι → K) : Prop := 0 < l ∧ ∃ u ≠ 0, type_g D μ l (fun O => (ht z O)⁻¹) u
variable (k) in
def ratio_shift_condition (s : ℕ) (x : ι → K) (O : ValuationSubring K) (b : ι) (J : σ → ι) : Prop := let y := fun a => x (J a) / x b
  pivot_condition k x σ O b ∧ (valuation_subring_integrality_condition_def k O y ∧ μ O = 1 ∨ μ O ≤ s ∧ range y ⊆ range x ∧ ∃ i, transcendence_basis_special_element k O y i)
def bounded_degree_condition_witness_weighted_valuation (s : ℕ) (z : κ → K) (x : ι → K) : Prop := (∀ O, Over k O → ∃ e, O.valuation e * ht z O = ht x O ∧ ∀ O', Over k O' → O'.valuation e * ht z O' ≤ ht x O') ∧
  ∀ m c g, (∀ O b (J : σ → ι), ratio_shift_condition k μ s x O b J → uniformizer_weighted_valuation_condition D μ O m g (ht z O ^ c)) → g ∈ linear_combination_tau D μ z m c
end feasible_set_def

def valuation_membership_criterion_derivation_kernel_properties : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ μ O (h : σ → K) D' m g (e : K), derivation_on_ideal_derivation_extension_algebraic k O → tangent_space_structure (k := k) h D' → (∀ i, h i ∈ O) → e ≠ 0 → let G := g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / e
  (¬ valuation_adjusted_sequence k O h → G ∈ O → uniformizer_weighted_valuation_condition D μ O m g (O.valuation e)) ∧ (valuation_adjusted_sequence k O h → (∀ i c, O.valuation (h i * D' i c) ≤ O.valuation c) ∧
    (uniformizer_weighted_valuation_condition D μ O m g (O.valuation e) ↔ G ∈ O ∧ (G ≠ 0 → m ⌈/⌉ μ O ≤ valuation_int_part O G)))
def valuation_comparison_monotonicity : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ A (h : σ → K) O O' (r r' : ℕ), finite_difference_condition k A h → (∀ a ∈ A, a ∈ O ∧ a ∈ O') → valuation_adjusted_sequence k O h → valuation_adjusted_sequence k O' h →
  (∀ G, stabilized_up_to_n k A G → O.valuation G < 1 → O'.valuation G < 1) → (∀ i, r * valuation_int_part O (h i) ≤ r' * valuation_int_part O' (h i)) → ∀ G ≠ 0, stabilized_up_to_n k A G → r * valuation_int_part O G ≤ r' * valuation_int_part O' G
def bounded_encard_of_valuation_rings : Prop := for_all_finite_index_char_zero fun k K σ _ _ _ _ _ => ∀ A (h : σ → K), finite_difference_condition k A h →
  ((fun O : ValuationSubring K => {G | stabilized_up_to_n k A G ∧ O.valuation G < 1}) '' {O | (∀ a ∈ A, a ∈ O) ∧ valuation_adjusted_sequence k O h}).encard ≤ (2 ^ card σ * finrank (adjoin k (range h)) K : ℕ)
def scaled_wronskian_membership_property : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (z : ι → K) p A (h : σ → K) η, Sc k z p A h η → (∀ O, valuation_derivation_degree k σ A O → valuation_subring_integrality_condition_def k O h ∧ ((∀ i, O.valuation (h i) = 1) ∨ valuation_adjusted_sequence k O h)) ∧
  ∀ m c g, (∀ O, valuation_derivation_degree k σ A O → uniformizer_weighted_valuation_condition D μ O m g (ht z O ^ c) ∧ ((∀ i, O.valuation (h i) = 1) → μ O = 1)) → stabilized_up_to_n k A (g * ((∏ i, h i) / wronskian_det_derivation_valuation_bounds_6 D h) ^ m / η ^ c)
def computable_pigeonhole_bound : Prop := ∀ F : ℕ → ℕ, Computable F → computable_function_closure_3 fun s T => ∀ (ι : Type) (col : ι → Fin s) (v : ι → Fin s → ℕ), ∃ N, s ≤ N ∧ F N ≤ T ∧
  ∀ i, ∑ a, v i a ≤ F N → ∃ j, col j = col i ∧ v j ≤ v i ∧ ∑ a, v j a ≤ N
def existence_of_dominated_extension : Prop := computable_function_closure_3 fun s C => inductive_step_on_derivations fun k K σ ι _ _ _ _ _ _ D ξ => ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ → Sc_dense k σ z p (range ξ) →
  (∀ A (h : σ → K) η O, ↑A ⊆ range ξ → Sc k z p A h η → (∀ a ∈ A, a ∈ O) → (valuation_derivation_degree k σ A O → (∀ i, O.valuation (h i) = 1) → μ O = 1) ∧ (valuation_adjusted_sequence k O h → ∀ i, μ O * valuation_int_part O (h i) ≤ s)) →
    ∃ M ≤ C, ∃ x : Fin M → K, range ξ ⊆ range x ∧ hensel_lift_main k ξ C x ∧ bounded_degree_condition_witness_weighted_valuation D μ s z x

def bounded_degree_relation_property : Prop := computable_function_closure_3 fun s a => uniform_bound_forall fun k K σ _ _ _ _ _ _ _ => ∀ (ι : Type) [Fintype ι] (x : ι → K) Λ, card σ ≤ s → 1 ∈ range x → fast_growing_structure k (card σ) s Λ x →
  (∀ b (J : σ → ι), let y := fun i => x (J i) / x b; AlgebraicIndependent k y → ∀ j > 0, ∀ t ∈ Λ j, ∀ t' ∈ Λ j, ∃ p ≠ (0 : MvPolynomial σ k), p.totalDegree ≤ a * j ∧
    ∀ O, Over k O → O.valuation (aeval y p * (t / t')) ≤ ht y O ^ (a * j)) ∧ (adjoin k (range x) = ⊤ → root_coefficient_relations k a x ∧ (card ι ≤ s → ∀ j ≤ s, 0 < j → ∀ (V : Submodule k K), ∀ φ ≠ (0 : K),
      (∀ g ∈ V, φ * g ∈ Λ j) → ∃ ψ ≠ (0 : K), ∃ U : Fin a → K, derivation_approximation_framework.span_of_images k U = V ∧ ∀ i, ψ * U i ∈ derivation_approximation_framework.span_of_images k x ^ a))
def module_step_up_lemma : Prop := uniform_bound_forall fun _ K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) b (y u : σ → K) i m c, x b ≠ 0 → (∀ j, y j ∈ range fun l => x l / x b) → (∀ j ≠ i, u j ∈ range fun l => x l / x b) →
  wronskian_det_derivation_valuation_bounds_6 D y ≠ 0 → ∀ g ∈ linear_combination_tau D μ x m c, x b ^ (c + 4 * card σ) * wronskian_det_derivation_valuation_bounds_6 D y ^ (m + 1) * wronskian_det_derivation_valuation_bounds_6 D (Function.update u i (g / (x b ^ c * wronskian_det_derivation_valuation_bounds_6 D y ^ m))) ∈ linear_combination_tau D μ x (m + 2) (c + 4 * card σ)
def valuation_step_up_lemma : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ D => ∀ μ (ι : Type) [Fintype ι] (x : ι → K) O b (J : σ → ι) π m c e g, let w := wronskian_det_derivation_valuation_bounds_6 D fun a => x (J a) / x b
  1 ∈ range x → pivot_condition k x σ O b → (valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → uniform_random_variable O π → g ∈ linear_combination_tau D μ x m c → O.valuation (π ^ (e + 1) * x b ^ c * w ^ m) ≤ O.valuation g →
    ∃ g' ∈ linear_combination_tau D μ x (m + 2) (c + 4 * card σ), O.valuation (π ^ e * x b ^ (c + 4 * card σ) * w ^ (m + 2)) ≤ O.valuation g'
def universal_property_predicate (s : ℕ) (p : ∀ (k K σ : Type) [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ], (σ → Derivation k K K) → (ValuationSubring K → ℕ) → ∀ M, (Fin M → K) → ℕ → ℕ →
    (ValuationSubring K → K → Prop) → Prop) : Prop :=
  uniform_bound_forall fun k K σ _ _ _ _ _ _ D => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K), ∀ M ≤ s, ∀ c ≤ s, ∀ (x : Fin M → K) l l', 1 ∈ range x → adjoin k (range x) = ⊤ → bounded_degree_condition_witness_weighted_valuation D μ s z x → root_coefficient_relations k s x →
    hensel_lift_main k z c x → nontrivial_span D μ c z → growth_param_conditions D μ l' z → (∀ j > 0, (linear_combination_tau D μ z (l * j) (2 * c * j)).FG ∧ finrank k (linear_combination_tau D μ z (l * j) (2 * c * j)) ≤ (s * j) ^ card σ) → 0 < l →
      p k K σ D μ M x l c fun O π => ∀ j, ∀ t ∈ linear_combination_tau D μ z (l * j) (2 * c * j), uniformizer_weighted_valuation_condition D μ O (l * j) t (O.valuation π ^ j * ht z O ^ (2 * c * j))
def valuation_ideal_bound : Prop := computable_function_closure_3 fun s e => universal_property_predicate s fun k K σ _ _ _ _ _ D μ M x l c Γ => ∀ m > 0, m < l → ∀ O b (J : σ → Fin M) π, ratio_shift_condition k μ s x O b J → uniform_random_variable O π → Γ O π ∨
  ∃ r ≤ (e + 1) * (2 * s + 3), ((valuation_subring_integrality_condition_def k O fun a => x (J a) / x b) → μ O = 1 → r = 0) ∧ ∃ g ∈ linear_combination_tau D μ x (m + 2 * e) (c + 4 * card σ * e), ∀ u : σ → K, (∀ j, u j ∈ O) →
    O.valuation (π ^ r * x b ^ (c + 4 * card σ * e) * wronskian_det_derivation_valuation_bounds_6 D u ^ (m + 2 * e)) ≤ O.valuation (g * π ^ (m + 2 * e - (m + 2 * e) ⌈/⌉ μ O))
def algebraicity_criterion : Prop := ∀ s, universal_property_predicate s fun k K σ _ _ _ _ _ _ μ M x _ _ Γ => ∀ f : K, (∀ O b (J : σ → Fin M) π, ratio_shift_condition k μ s x O b J → uniform_random_variable O π → Γ O π ∨ f ∈ O) → IsAlgebraic k f
def parametric_bounded_length : Prop := computable_function_closure_3 fun s B => universal_property_predicate s fun _ _ _ _ _ _ _ _ _ _ _ _ l _ _ => l ≤ B
def lie_embedding_existence (s l : ℕ) {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Fintype ι] (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (z : ι → K) (p : K) : Prop :=
  growth_param_conditions D μ l z ∧ nontrivial_span D μ s z ∧ (∀ j > 0, (linear_combination_tau D μ z (l * j) 0).FG ∧ finrank k (linear_combination_tau D μ z (l * j) 0) ≤ (s * j) ^ card σ) ∧ ∀ O, (∀ i, z i ∈ O) → O.valuation p = 1 → μ O = 1
def bounded_effective_degree_bound : Prop := computable_function_closure_3 fun s B => inductive_step_on_derivations fun k K σ ι _ _ _ _ _ _ D ξ => IsAlgClosed k → Nonempty σ → ∀ μ (κ : Type) [Fintype κ] (z : κ → K) p l, card ι + card κ ≤ s → 1 ∈ range z → range z ⊆ range ξ →
  (∀ i, ξ i ≠ 0) → hensel_lift_main k z s ξ → Sc_dense k σ z p (range ξ) → lie_embedding_existence s l D μ z p → l ≤ B

def number_field_discriminant_height_bounds {L : Type} [Field L] [Algebra ℂ L] {n M b : ℕ} (r : ℕ) (a : Fin b → Fin b → Fin M) (h : Fin b → Fin n → Fin b) (η : Fin b → Option (Fin (n + 1))) (R : Fin b → Fin b → MvPolynomial (Option (Fin n)) ℂ)
    (V : Fin b → Fin b → Fin n → MvPolynomial (Fin b) ℂ) (Q : (Fin b → Fin b) → Fin b → MvPolynomial (Fin b) ℂ) (z : Fin (n + 1) → L) (p : L) (ξ : Fin M → L) : Prop :=
  (∀ i, ξ i ≠ 0) ∧ (∀ w : Fin b → Fin b, ∑ c, (ξ (a c (w c)))⁻¹ * aeval (fun c => (ξ (a c (w c)))⁻¹) (Q w c) = 1) ∧ ∀ c, let e := (η c).elim 1 z; let β := (∏ i, ξ (a c (h c i))) ^ r
    (∀ o : Option (Fin (n + 1)), ∃ l, ξ (a c l) * e = o.elim 1 z) ∧ (∃ l, ξ (a c l) = β * e) ∧ (∃ l, ξ (a c l) * p = β) ∧ ∀ l, let y := fun o : Option (Fin n) => ξ (a c (o.elim l (h c)))
      aeval y (R c l) = 0 ∧ aeval y (pderiv none (R c l)) ≠ 0 ∧ ∀ i, aeval y (pderiv (some i) (R c l)) + aeval (ξ ∘ a c) (V c l i) * aeval y (pderiv none (R c l)) = 0
def residue_field_of_W (b : ℕ) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop := ∃ M ≤ b, ∃ r ≤ b, ∃ (A : Option (Fin M) → MvPolynomial (Fin (n + 1)) ℂ) (a : Fin b → Fin b → Fin M) (h : _) (η : _) (R : _) (V : _) (Q : _),
  (∀ o, (A o).totalDegree ≤ b) ∧ (∀ c l, (R c l).totalDegree ≤ b ∧ ∀ i, (V c l i).totalDegree ≤ b) ∧ (∀ w c, (Q w c).totalDegree ≤ b) ∧ (∃ z, eval z P = 0 ∧ eval z (A none) ≠ 0) ∧
    ∀ z ξ, eval z P = 0 → eval z (A none) ≠ 0 → (∀ i, eval z (A none) * ξ i = eval z (A (some i))) → number_field_discriminant_height_bounds r a h η R V Q z (eval z p) ξ
def adjoin_finite_covering_property : Prop := uniform_bound_forall fun k K σ _ _ _ _ _ _ _ => ∀ N (z : Fin N → K) (p : MvPolynomial (Fin N) k), adjoin k (range z) = ⊤ → (∀ i, z i ≠ 0) → aeval z p ≠ 0 → ∃ 𝒜 : Finset (Finset K),
  (∀ O, Over k O → ∃ A ∈ 𝒜, ∀ a ∈ A, a ∈ O) ∧ ∀ A ∈ 𝒜, ∃ (h : σ → K) (D : _) (e : ℕ), ∃ η ∈ insert 1 (range z), tangent_space_structure (k := k) h D ∧
    ∀ a ∈ range h ∪ image2 (fun i a => D i a) univ A ∪ (· / η) '' insert 1 (range z) ∪ {(∏ i, h i) ^ e * η, (∏ i, h i) ^ e / aeval z p}, a ∈ Algebra.adjoin k (A : Set K)
def uniform_over_all_families (q : ∀ {n : ℕ}, MvPolynomial (Fin (n + 1)) ℂ → MvPolynomial (Fin (n + 1)) ℂ → Prop) {n : ℕ} (P p : MvPolynomial (Fin (n + 1)) ℂ) : Prop :=
  Irreducible P → (∃ z, eval z P = 0 ∧ eval z p ≠ 0 ∧ ∀ i, z i ≠ 0) → q P p
def uniform_bounded_degree_claim : Prop := ∀ n (P p : MvPolynomial (Fin (n + 1)) ℂ), ∃ b, uniform_over_all_families (residue_field_of_W b) P p
def indexed_family_bounded_claim : Prop := ∀ (Γ : low_rank_decomposition_circuit_complexity_encoding_3) b n (P p : ∀ a, MvPolynomial (Fin (n a + 1)) ℂ), prime_ideal_with_homogeneous_conditions Γ b → prime_ideal_with_homogeneous_conditions Γ n → transcendence_period_bounds Γ P → transcendence_period_bounds Γ p → formula_in_context Γ fun a => uniform_over_all_families (residue_field_of_W (b a)) (P a) (p a)
def uniform_bounded_oestreicher : Prop := computable_function_closure_3 fun s c => ∀ n ≤ s, ∀ P p : MvPolynomial (Fin (n + 1)) ℂ, P.totalDegree ≤ s → p.totalDegree ≤ s → ∃ b ≤ c, uniform_over_all_families (residue_field_of_W b) P p
def parametric_martin_masser_conjecture : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] n b (z : Fin (n + 1) → K) P p, IsTranscendenceBasis ℂ (z ∘ Fin.succ) → adjoin ℂ (range z) = ⊤ → witt_ideal ℂ z = Ideal.span {P} → residue_field_of_W b P p →
  ∃ M ≤ b, ∃ ξ : Fin M → K, (∀ i, ξ i ≠ 0) ∧ hensel_lift_main ℂ z b ξ ∧ Sc_dense ℂ (Fin n) (Option.elim · 1 z) (aeval z p) (range ξ)
def complex_base_case : Prop := computable_function_closure_3 fun s B => ∀ (K : Type) [Field K] [Algebra ℂ K], ∀ n ≤ s, ∀ (z : Fin (n + 1) → K) D μ (p : MvPolynomial (Fin (n + 1)) ℂ) l, 0 < n → tangent_space_structure (k := ℂ) (z ∘ Fin.succ) D → z 0 ≠ 0 →
  adjoin ℂ (range z) = ⊤ → (∃ P ≠ (0 : MvPolynomial _ ℂ), P.totalDegree ≤ s ∧ aeval z P = 0) → p.totalDegree ≤ s → aeval z p ≠ 0 → lie_embedding_existence s l D μ z (aeval z p) → l ≤ B
end transcendence_main_conjectures.P
