import Mathlib
import Proofs.smooth_span_jacobian

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace zero_count_main

open Filter Topology Set

noncomputable section

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def adjugate_times_eval (v : ι → expressible_with_equality_constraint ι) (f : expressible_with_equality_constraint ι) : expressible_with_equality_constraint ι := ∑ j, v j * pderiv_lift_coeff j f
def cost_structure (f : expressible_with_equality_constraint ι) : Prop := ∀ k : ℕ, ContDiff ℝ k f
def periodicity_data_structure (v : ι → expressible_with_equality_constraint ι) (s : expressible_with_equality_constraint ι) (γ : ℝ → ι → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Icc a b, s (γ t) ≠ 0 ∧ HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t
def list_is_alpha_good (α : ℕ) (L : List (expressible_with_equality_constraint ι)) : Prop := ∀ φ ∈ L, cost_structure φ ∧ ∀ j, pderiv_lift_coeff j φ ∈ W L ^ α
end
def pull {ι κ : Type} (e : ι → κ) (f : expressible_with_equality_constraint ι) : expressible_with_equality_constraint κ := fun x => f (x ∘ e)

structure local_data_structure_local_embedding_approximation_2 (c : ℕ) where
  ok : ∀ {ι : Type} [Fintype ι] [DecidableEq ι], ℕ → List (expressible_with_equality_constraint ι) → Prop
  two : 2 ≤ c
  out : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {S : ℕ} {L : List (expressible_with_equality_constraint ι)}, ok S L →
    16 ≤ S ∧ Fintype.card ι ≤ S ∧ list_is_alpha_good S L ∧ (∀ S', S ≤ S' → ok S' L) ∧
    ok (ι := Option (ι ⊕ ι)) (2 * S + 1) (L.map (pull (some ∘ .inl)) ++ L.map (pull (some ∘ .inr))) ∧
    ∀ (H : ι → expressible_with_equality_constraint ι) (P : Finset (ι → ℝ)), (∀ i, H i ∈ W L ^ S) → (∀ p ∈ P, (∀ i, H i p = 0) ∧ is_regular_at_valuation_homogeneous_polynomials_3 H p) →
      P.card ≤ iterated_power_tower_bounded_height_finiteness c S

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
def graded_system {c : ℕ} (K : local_data_structure_local_embedding_approximation_2 c) {A : Type} (S : ℕ) (L : List (expressible_with_equality_constraint ι)) (H : ι → expressible_with_equality_constraint ι) (sieve_parameter_conditions : Finset ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  K.ok S L ∧ (∀ i, H i ∈ W L ^ S) ∧ ∀ a ∈ P, (∀ i, i ∉ sieve_parameter_conditions → H i (pt a) = 0) ∧ is_regular_at_valuation_homogeneous_polynomials_3 H (pt a)
def bounded_by_m {A μ : Type} [Fintype μ] (S : ℕ) (L : List (expressible_with_equality_constraint ι)) (F : μ → expressible_with_equality_constraint ι) (pt : A → ι → ℝ) (P : Finset A) : Prop :=
  Fintype.card μ ≤ S ∧ (∀ l, F l ∈ W L ^ S) ∧ ∀ a ∈ P, ∀ l, |F l (pt a)| < 1
end
def dense_subset {A : Type} (K : ℝ) (P P' : Finset A) : Prop := P' ⊆ P ∧ (P.card : ℝ) ≤ K * P'.card
def low_rank_approximability {A μ : Type} (r : ℕ) (ε : ℝ) (y : A → μ → ℝ) (P : Finset A) : Prop :=
  ∃ V : Submodule ℝ (μ → ℝ), Module.finrank ℝ V ≤ r ∧ ∀ a ∈ P, ∃ v ∈ V, ∀ l, |y a l - v l| ≤ ε

def master_axioms : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (expressible_with_equality_constraint ι)) (α D : ℕ),
    (∀ D', D ≤ D' → W L ^ D ≤ W L ^ D') ∧ (∀ L', W L ^ D ≤ W (L ++ L') ^ D ∧ W L' ^ D ≤ W (L ++ L') ^ D) ∧
    (∀ (κ : Type) (e : ι → κ), ∀ f ∈ W L ^ D, pull e f ∈ W (L.map (pull e)) ^ D) ∧
    (∀ φ, ∀ f ∈ W (φ :: L) ^ D, ∃ f' ∈ W (L.map (pull some)) ^ D, ∀ x, f x = f' fun o => o.elim (φ x) x) ∧
    (∀ G : MvPolynomial ι ℝ, G.totalDegree ≤ D → (fun x => MvPolynomial.eval x G) ∈ W L ^ D) ∧
    (∀ (v : ι → expressible_with_equality_constraint ι) (f : expressible_with_equality_constraint ι) x, adjugate_times_eval v f x = fderiv ℝ f x fun j => v j x) ∧
    (chain_of_boxes α L → list_is_alpha_good α L ∧ (∀ α', α ≤ α' → chain_of_boxes α' L) ∧ (∀ L', chain_of_boxes α L' → chain_of_boxes α (L ++ L')) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : ι → κ), chain_of_boxes α (L.map (pull e))) ∧
    (list_is_alpha_good α L → (∀ f ∈ W L ^ D, cost_structure f ∧ ∀ j, pderiv_lift_coeff j f ∈ W L ^ (D + α)) ∧
      ∀ (H : ι → expressible_with_equality_constraint ι) (a : ι), (∀ i, i ≠ a → H i ∈ W L ^ D) → ∃ v : ι → expressible_with_equality_constraint ι,
        (∀ j, v j ∈ W L ^ (Fintype.card ι * (D + α))) ∧ (∀ i, i ≠ a → adjugate_times_eval v (H i) = 0) ∧
        ∀ f x, (is_regular_at_valuation_homogeneous_polynomials_3 (Function.update H a f) x ↔ adjugate_times_eval v f x ≠ 0))) ∧
  (∀ (A B : Type) (P : Finset A) (Q : Finset B) (r : A → B → Prop), (∀ a ∈ P, ∃ b ∈ Q, r a b) → P.Nonempty →
    ∃ b ∈ Q, ∃ P', dense_subset Q.card P P' ∧ ∀ a ∈ P', r a b) ∧
  ∀ a b x y : ℕ, iterated_power_tower_bounded_height_finiteness a (iterated_power_tower_bounded_height_finiteness b x) = iterated_power_tower_bounded_height_finiteness (a + b) x ∧ (a ≤ b → x ≤ y → iterated_power_tower_bounded_height_finiteness a x ≤ iterated_power_tower_bounded_height_finiteness b y) ∧ (16 ≤ x → x ^ 4 ≤ 2 ^ x)

def flow_uniqueness_and_extension : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (v : ι → expressible_with_equality_constraint ι), (∀ j, cost_structure (v j)) →
    (∀ (s : expressible_with_equality_constraint ι) (γ γ' : ℝ → ι → ℝ) (a b : ℝ), cost_structure s → periodicity_data_structure v s γ a b → periodicity_data_structure v s γ' a b → γ b = γ' b → a ≤ b → γ a = γ' a) ∧
    ∀ (κ : Type) [Fintype κ] (h : κ → expressible_with_equality_constraint ι) (f : expressible_with_equality_constraint ι) (P : Finset (ι → ℝ)), (∀ k, cost_structure (h k)) → cost_structure f →
      Bornology.IsBounded {x | ∀ k, 0 < h k x} → (∀ x, (∀ k, 0 < h k x) → adjugate_times_eval v f x ≠ 0) → (∀ p ∈ P, ∀ k, 0 < h k p) →
      ∃ η, 0 < η ∧ ∀ p ∈ P, ∃ (γ : ℝ → ι → ℝ) (a b : ℝ), a < 0 ∧ 0 < b ∧ γ 0 = p ∧ periodicity_data_structure v (adjugate_times_eval v f) γ a b ∧
        (∀ t ∈ Ioo a b, ∀ k, η < h k (γ t)) ∧ ∀ t, t = a ∨ t = b → ∃ k, h k (γ t) = η ∧ adjugate_times_eval v (h k) (γ t) ≠ 0

def zero_count_bound_zero_count_main (N q D B : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (L : List (expressible_with_equality_constraint ι)) (H : ι → expressible_with_equality_constraint ι) (P : Finset (ι → ℝ)),
    Fintype.card ι = N → L.length = q → chain_of_boxes D L → (∀ i, H i ∈ W L ^ D) →
      (∀ p ∈ P, (∀ i, H i p = 0) ∧ is_regular_at_valuation_homogeneous_polynomials_3 H p) → P.card ≤ B
def base_case_zero_polys : Prop := ∀ N D : ℕ, zero_count_bound_zero_count_main N 0 D ((2 * (N + 1) * (D + 1)) ^ ((N + 1) * N))
def inductive_step_zero_count : Prop := ∀ N q D B : ℕ, zero_count_bound_zero_count_main (N + 1) q (4 * (N + 2) * (D + 1)) B → zero_count_bound_zero_count_main N (q + 1) D (6 * (N + 1) * B)

def taylor_remainder_bound_zero_count_main : Prop :=
  ∀ (κ : ℕ) (φ : ℕ → ℝ → ℝ) (lam : ℝ), 0 < lam → lam ≤ 1 → (∀ i, ∀ t ∈ Ioo (-lam) lam, HasDerivAt (φ i) (φ (i + 1) t) t) →
    (∀ t ∈ Ioo (-lam) lam, |φ 0 t| ≤ 1) →
    ((∀ t ∈ Ioo (-lam) lam, -1 ≤ φ (κ + 2) t) ∨ ∀ t ∈ Ioo (-lam) lam, φ (κ + 2) t ≤ 1) → ∀ t, |t| ≤ lam / 2 →
      (∀ i ≤ κ + 1, |φ i t| * lam ^ i ≤ 2 ^ ((κ + 5) ^ 2)) ∧
      |φ 0 0 - ∑ i ∈ Finset.range (κ + 1), φ i t * (-t) ^ i / i.factorial| ≤ 2 ^ ((κ + 5) ^ 2) * (|t| / lam) ^ (κ + 1)

def one_step_reduction : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (expressible_with_equality_constraint ι)) (H : ι → expressible_with_equality_constraint ι)
    (sieve_parameter_conditions : Finset ι) (F : μ → expressible_with_equality_constraint ι) (pt : A → ι → ℝ) (P : Finset A), graded_system K S L H sieve_parameter_conditions pt P → bounded_by_m S L F pt P →
    sieve_parameter_conditions.Nonempty → κ < S → 0 < ρ → ρ ≤ 1 / 2 → P.Nonempty →
    ∃ (L' : List (expressible_with_equality_constraint (Option (ι ⊕ ι)))) (H' : Option (ι ⊕ ι) → expressible_with_equality_constraint (Option (ι ⊕ ι))) (h_finset_3 : Finset (Option (ι ⊕ ι)))
      (F' : Fin (κ + 1) × μ → expressible_with_equality_constraint (Option (ι ⊕ ι))) (nonvanishing_specialization_derivation_wronskian_galois_invarian : A → Option (ι ⊕ ι) → ℝ) (P' : Finset A),
      dense_subset (iterated_power_tower_bounded_height_finiteness 2 S / ρ ^ 2) P P' ∧ graded_system K (2 ^ S) L' H' h_finset_3 nonvanishing_specialization_derivation_wronskian_galois_invarian P' ∧ bounded_by_m (2 ^ S) L' F' nonvanishing_specialization_derivation_wronskian_galois_invarian P' ∧ h_finset_3.card + 1 = sieve_parameter_conditions.card ∧
      ∀ a ∈ P', ∃ b : Fin (κ + 1) → ℝ, ∑ i, |b i| ≤ iterated_power_tower_bounded_height_finiteness 2 S ∧
        ∀ l, |F l (pt a) - ∑ i, b i * F' (i, l) (nonvanishing_specialization_derivation_wronskian_galois_invarian a)| ≤ iterated_power_tower_bounded_height_finiteness 2 S * ρ ^ (κ + 1)

def full_low_rank_reduction : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (m : ℕ) (ι A μ : Type) [Fintype ι] [DecidableEq ι] [Fintype μ] (S κ : ℕ) (ρ : ℝ) (L : List (expressible_with_equality_constraint ι)) (H : ι → expressible_with_equality_constraint ι)
    (sieve_parameter_conditions : Finset ι) (F : μ → expressible_with_equality_constraint ι) (pt : A → ι → ℝ) (P : Finset A), graded_system K S L H sieve_parameter_conditions pt P → bounded_by_m S L F pt P →
    sieve_parameter_conditions.card = m → κ < S → 0 < ρ → ρ ≤ 1 / 2 → ∃ P', dense_subset (iterated_power_tower_bounded_height_finiteness (m + c) S ^ (m + 1) / ρ ^ (2 * m)) P P' ∧
      low_rank_approximability ((κ + 1) ^ m) ((2 * iterated_power_tower_bounded_height_finiteness (m + c) S) ^ m * ρ ^ (κ + 1)) (fun a l => F l (pt a)) P'

def hypothesis_a : Prop :=
  ∀ (A μ : Type) [Fintype μ] (r : ℕ) (ε U : ℝ) (y : A → μ → ℝ) (w : μ → ℝ) (P : Finset A), low_rank_approximability r ε y P →
    2 * r ≤ Fintype.card μ → 0 < Fintype.card μ → (∀ l, 1 ≤ w l ∧ w l ≤ U) →
    (∀ a ∈ P, ∀ l, |y a l| ≤ 1 ∧ ∃ k : ℤ, y a l * w l = k) → ε * (4 * Fintype.card μ * U) ^ 2 < 1 →
      ∃ c : μ → ℝ, c ≠ 0 ∧ ∀ a ∈ P, ∑ l, c l * y a l = 0

def auxiliary_adjoin_property : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : expressible_with_equality_constraint ι) (sieve_parameter_conditions : Finset ι) (P : Finset (ι → ℝ)) (δ : ℝ), cost_structure g →
    (∀ x, 0 ≤ g x) → 0 < δ → (∀ p ∈ P, g p = 0 ∧ ∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ sieve_parameter_conditions, x i = p i) → x = p) →
      ∃ (c : ι → ℝ) (pt : (ι → ℝ) → ι → ℝ), ∀ p ∈ P, dist (pt p) p < δ ∧ (∀ i, i ∉ sieve_parameter_conditions → pderiv_lift_coeff i g (pt p) = c i) ∧
        is_regular_at_valuation_homogeneous_polynomials_3 (fun i x => if i ∈ sieve_parameter_conditions then x i else pderiv_lift_coeff i g x - c i) (pt p)

def vanishing_sum_condition {ι : Type} (D : ℕ) (J : Finset ι) (P : Finset (ι → ℝ)) : Prop :=
  ∃ G : MvPolynomial ι ℝ, G ≠ 0 ∧ G.totalDegree ≤ D ∧ (∀ i ∈ G.vars, i ∈ J) ∧ ∀ p ∈ P, MvPolynomial.eval p G = 0

def polynomial_construction_step : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (expressible_with_equality_constraint ι)) (g : expressible_with_equality_constraint ι) (sieve_parameter_conditions : Finset ι) (l : ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → (∀ x, 0 ≤ g x) → 1 ≤ T → l ∉ sieve_parameter_conditions → 1 ≤ e →
    (2 * e) ^ (sieve_parameter_conditions.card + 1) ^ 2 ≤ S →
    (∀ p ∈ P, g p = 0 ∧ (∀ᶠ x in 𝓝 p, g x = 0 → (∀ i ∈ sieve_parameter_conditions, x i = p i) → x = p) ∧
      ∀ i ∈ insert l sieve_parameter_conditions, |p i| ≤ T ∧ ∃ k : ℤ, p i = k) →
      ∃ P', dense_subset (iterated_power_tower_bounded_height_finiteness (sieve_parameter_conditions.card + c + 3) S * T ^ (8 * (sieve_parameter_conditions.card + 1 : ℝ) ^ 2 / e)) P P' ∧
        vanishing_sum_condition ((2 * e) ^ (sieve_parameter_conditions.card + 1)) (insert l sieve_parameter_conditions) P'

def cardinality_bound_vanishing_points : Prop :=
  ∀ (c : ℕ) (K : local_data_structure_local_embedding_approximation_2 c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (expressible_with_equality_constraint ι)) (g : expressible_with_equality_constraint ι) (Λ : Finset ι) (T : ℝ)
    (P : Finset (ι → ℝ)), K.ok S L → g ∈ W L ^ S → 1 ≤ T →
    (∀ p ∈ P, g p = 0 ∧ structure_sigma_decomposition_and_lattice g Λ p ∧ ∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) →
      (P.card : ℝ) ≤ iterated_power_tower_bounded_height_finiteness (Λ.card + c + 9) S * T ^ (1 / (S : ℝ))

structure proof_dependency_graph : Prop where
  alg : master_axioms
  exit : flow_uniqueness_and_extension
  prop_holds : master_axioms → base_case_zero_polys
  non_pivot_value : master_axioms → flow_uniqueness_and_extension → inductive_step_zero_count
  uniform_zero_bound_2 : master_axioms → base_case_zero_polys → inductive_step_zero_count → uniform_zero_bound
  lan : taylor_remainder_bound_zero_count_main
  step : master_axioms → flow_uniqueness_and_extension → taylor_remainder_bound_zero_count_main → one_step_reduction
  bounded_counting_estimate : master_axioms → one_step_reduction → full_low_rank_reduction
  det : hypothesis_a
  reg : auxiliary_adjoin_property
  hyp : master_axioms → full_low_rank_reduction → hypothesis_a → auxiliary_adjoin_property → polynomial_construction_step
  cardinality_bound_4 : master_axioms → auxiliary_adjoin_property → polynomial_construction_step → cardinality_bound_vanishing_points
  homogeneous_independent_count_bound : master_axioms → uniform_zero_bound → cardinality_bound_vanishing_points → property_with_bound

theorem main_composite_bound (l : proof_dependency_graph) : uniform_zero_bound ∧ property_with_bound ∧ cardinality_bound_vanishing_points :=
  have k := l.uniform_zero_bound_2 l.alg (l.prop_holds l.alg) (l.non_pivot_value l.alg l.exit)
  have c := l.cardinality_bound_4 l.alg l.reg (l.hyp l.alg (l.bounded_counting_estimate l.alg (l.step l.alg l.exit l.lan)) l.det l.reg)
  ⟨k, l.homogeneous_independent_count_bound l.alg k c, c⟩

end

end zero_count_main
