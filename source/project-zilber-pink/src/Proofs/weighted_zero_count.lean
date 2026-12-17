import Mathlib
import Proofs.smooth_span_jacobian

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def dvd_map (v : ι → bracket_structure ι) (f : bracket_structure ι) : bracket_structure ι := ∑ j, v j * prime_span_is_prime j f
def theta_function_properties_trace_identities_and_valuation_bounds (f : bracket_structure ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def structure_morphism_data (v : ι → bracket_structure ι) (s : bracket_structure ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def list_is_alpha_good (α : ℕ) (L : List (bracket_structure ι)) : Prop := ∀ φ ∈ L, theta_function_properties_trace_identities_and_valuation_bounds φ ∧ ∀ j, prime_span_is_prime j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : bracket_structure ι) : bracket_structure κ := fun x => f (x ∘ e)

structure local_data_structure_local_embedding_approximation_2 (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (bracket_structure ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (bracket_structure ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ list_is_alpha_good S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → bracket_structure ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ structure_morphism H p) →
      P.card ≤ iterated_power_tower_bounded_height_finiteness c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def zeta_measure_structure {c : ℕ} (K : local_data_structure_local_embedding_approximation_2 c) {A : Type} (S : ℕ) (L : List (bracket_structure ι)) (H : ι → bracket_structure ι) (valid_params_probabilistic_independence_bounds : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ valid_params_probabilistic_independence_bounds → H i (pt a) = 0) ∧ structure_morphism H (pt a)
def shift_le_out {A μ : Type} [Fintype μ] (S : ℕ) (L : List (bracket_structure ι)) (F : μ → bracket_structure ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def dense_subset {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def low_rank_approximability {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def master_axioms : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (bracket_structure ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → bracket_structure ι) (f : bracket_structure ι) x, dvd_map v f x = fderiv ℝ f x fun j => v j x) ∧
    (chain_of_boxes α L → list_is_alpha_good α L ∧ (∀ α', α ≤ α' → chain_of_boxes α' L) ∧ (∀ L', chain_of_boxes α L' → chain_of_boxes α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), chain_of_boxes α (L.map (pull e))) ∧
    (list_is_alpha_good α L → (∀ f ∈ W L ^ D, theta_function_properties_trace_identities_and_valuation_bounds f ∧ ∀ j, prime_span_is_prime j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → bracket_structure ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → bracket_structure ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → dvd_map v (H i) = 0) ∧
        ∀ f x, (structure_morphism (Function.update H a f) x ↔ dvd_map v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', dense_subset Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, iterated_power_tower_bounded_height_finiteness a (iterated_power_tower_bounded_height_finiteness b x) = iterated_power_tower_bounded_height_finiteness (a + b) x ∧ (a ≤ b → x ≤ y → iterated_power_tower_bounded_height_finiteness a x ≤ iterated_power_tower_bounded_height_finiteness b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def flow_uniqueness_and_extension : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → bracket_structure ι), (∀ j, theta_function_properties_trace_identities_and_valuation_bounds (v j)) →
    (∀ (s : bracket_structure ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), theta_function_properties_trace_identities_and_valuation_bounds s → structure_morphism_data v s γ a b → structure_morphism_data v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → bracket_structure ι) (f : bracket_structure ι) (P : Finset (ι → ℝ)), (∀ k, theta_function_properties_trace_identities_and_valuation_bounds (h k)) → theta_function_properties_trace_identities_and_valuation_bounds f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → dvd_map v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ structure_morphism_data v (dvd_map v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ dvd_map v (h k) (γ t) ≠ 0

def adjoin_set_from_b (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (bracket_structure ι)) (H : ι → bracket_structure ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → chain_of_boxes D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ structure_morphism H p) → P.card ≤ B
def base_case_zero_polys : Prop := ∀ N D : ℕ, adjoin_set_from_b N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def inductive_step_zero_count : Prop := ∀ N q D B : ℕ, adjoin_set_from_b (N + 1) q (4 * (N + 2) * (D + 1)) B → adjoin_set_from_b N (q + 1) D (6 * (N + 1) * B)

def taylor_remainder_bound_zero_count_main : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def one_step_reduction : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (bracket_structure ι)) (H : ι → bracket_structure ι)
    (valid_params_probabilistic_independence_bounds : Finset ι) (F : μ → bracket_structure ι) (pt : A → ι → ℝ) (P : Finset A), zeta_measure_structure K S L H valid_params_probabilistic_independence_bounds pt P → shift_le_out S L F pt P →
    valid_params_probabilistic_independence_bounds.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (bracket_structure (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → bracket_structure (Option (ι ⊕ ι))) (h_finset_2 : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → bracket_structure (Option (ι ⊕ ι))) (nonvanishing_specialization_derivation_wronskian_galois_invariance : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      dense_subset (iterated_power_tower_bounded_height_finiteness 2 S / ρ ^ 2) P P' ∧ zeta_measure_structure K (2 ^ S) L' H' h_finset_2 nonvanishing_specialization_derivation_wronskian_galois_invariance P' ∧ shift_le_out (2 ^ S) L' F' nonvanishing_specialization_derivation_wronskian_galois_invariance P' ∧ h_finset_2.card + 1 = valid_params_probabilistic_independence_bounds.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ iterated_power_tower_bounded_height_finiteness 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (nonvanishing_specialization_derivation_wronskian_galois_invariance a)| ≤ iterated_power_tower_bounded_height_finiteness 2 S * ρ ^ (κ + 1)

def heat_kernel_expansion : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (bracket_structure ι)) (H : ι → bracket_structure ι)
    (valid_params_probabilistic_independence_bounds : Finset ι) (F : μ → bracket_structure ι) (pt : A → ι → ℝ) (P : Finset A), zeta_measure_structure K S L H valid_params_probabilistic_independence_bounds pt P → shift_le_out S L F pt P →
    valid_params_probabilistic_independence_bounds.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', dense_subset (iterated_power_tower_bounded_height_finiteness (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      low_rank_approximability ((κ + 1) ^ m) ((2 * iterated_power_tower_bounded_height_finiteness (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def integer_weighted_vanishing : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), low_rank_approximability r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def ring_closure_property : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : bracket_structure ι) (valid_params_probabilistic_independence_bounds : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), theta_function_properties_trace_identities_and_valuation_bounds g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ valid_params_probabilistic_independence_bounds, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ valid_params_probabilistic_independence_bounds → prime_span_is_prime i g (pt p) = c i) ∧
        structure_morphism (fun i x => if i ∈ valid_params_probabilistic_independence_bounds then x i else prime_span_is_prime i g x - c i) (pt p)

def vanishing_sum_condition {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def polynomial_construction_step : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (bracket_structure ι)) (g : bracket_structure ι) (valid_params_probabilistic_independence_bounds : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ valid_params_probabilistic_independence_bounds → 1 ≤ e →
    (2 * e) ^ (valid_params_probabilistic_independence_bounds.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ valid_params_probabilistic_independence_bounds, x i = p i) → x = p) ∧
      ∀ i ∈ insert l valid_params_probabilistic_independence_bounds, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', dense_subset (iterated_power_tower_bounded_height_finiteness (valid_params_probabilistic_independence_bounds.card + c + 3) S * T ^ (8 * (valid_params_probabilistic_independence_bounds.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        vanishing_sum_condition ((2 * e) ^ (valid_params_probabilistic_independence_bounds.card + 1)) (insert l valid_params_probabilistic_independence_bounds) P'

def false_elimination_base : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (bracket_structure ι)) (g : bracket_structure ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ matroid_isomorphism g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ iterated_power_tower_bounded_height_finiteness (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure cumulative_implication_chain_structure : Prop where
  alg : master_axioms
  exit : flow_uniqueness_and_extension
  auxiliary_existence_result : master_axioms → base_case_zero_polys
  non_pivot_value : master_axioms → flow_uniqueness_and_extension → inductive_step_zero_count
  uniform_zero_bound_2 : master_axioms → base_case_zero_polys → inductive_step_zero_count → uniform_zero_bound
  lan : taylor_remainder_bound_zero_count_main
  step : master_axioms → flow_uniqueness_and_extension → taylor_remainder_bound_zero_count_main → one_step_reduction
  norm_bound_via_real_span : master_axioms → one_step_reduction → heat_kernel_expansion
  det : integer_weighted_vanishing
  reg : ring_closure_property
  hyp : master_axioms → heat_kernel_expansion → integer_weighted_vanishing → ring_closure_property → polynomial_construction_step
  cardinality_bound_5 : master_axioms → ring_closure_property → polynomial_construction_step → false_elimination_base
  finsupp_of_tuple : master_axioms → uniform_zero_bound → false_elimination_base → property_with_bound

theorem main_theorem_from_bundle_zero_count_main (l : cumulative_implication_chain_structure) : uniform_zero_bound ∧ property_with_bound ∧ false_elimination_base :=
  have k := l.uniform_zero_bound_2 l.alg (l.auxiliary_existence_result l.alg) (l.non_pivot_value l.alg l.exit)
  have c := l.cardinality_bound_5 l.alg l.reg (l.hyp l.alg (l.norm_bound_via_real_span l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.finsupp_of_tuple l.alg k c, c⟩

end

end zero_count_main
