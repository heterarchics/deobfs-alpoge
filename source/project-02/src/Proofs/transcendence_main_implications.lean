import Proofs.two_generator_field_interp

noncomputable section

namespace bounded_height_framework.algebraic_independence_bounding

open MvPolynomial reduced_basis_valuation Module IntermediateField
open scoped Classical

def valuation_transcendence_main (p : ∀ (k K : Type) [Field k] [Field K] [Algebra k K], Prop) : Prop :=
  ∀ (k K : Type) [Field k] [Field K] [Algebra k K] [alg_closed_char_zero_with_transcendental_ext k K], p k K

structure height_function_axioms_transcendence_main_implications (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  const (c : k) : element_degree_as_nat k (algebraMap k K c) = 0
  add (f g : K) : element_degree_as_nat k (f + g) ≤ element_degree_as_nat k f + element_degree_as_nat k g
  mul (f g : K) : element_degree_as_nat k (f * g) ≤ element_degree_as_nat k f + element_degree_as_nat k g
  inv (f : K) : element_degree_as_nat k f⁻¹ = element_degree_as_nat k f
  rank (f : K) : (∀ c, f ≠ algebraMap k K c) → element_degree_as_nat k f = finrank k⟮f⟯ K ∧ 0 < element_degree_as_nat k f
  zeros (f : K) : f ≠ 0 → {P : valuation_subring_data_reduced_basis_valuation k K | P.upper_tail_sup 1 f}.Finite ∧ {P : valuation_subring_data_reduced_basis_valuation k K | P.upper_tail_sup 1 f}.ncard ≤ element_degree_as_nat k f ∧
    {P : valuation_subring_data_reduced_basis_valuation k K | ¬P.upper_tail_sup 0 f}.Finite ∧ {P : valuation_subring_data_reduced_basis_valuation k K | ¬P.upper_tail_sup 0 f}.ncard ≤ element_degree_as_nat k f
  ord (f : K) (P : valuation_subring_data_reduced_basis_valuation k K) : (P.to_fin_conversion f).natAbs ≤ element_degree_as_nat k f
  le (f : K) (e : ℕ) : element_degree_as_nat k f ≤ e ↔ ∃ E : divisor_data k K, 0 ≤ E ∧ E.degree_2 ≤ e ∧ f ∈ bounded_element_submodule k E
  list (f : K) (e : ℕ) : element_degree_as_nat k f ≤ e ↔ ∃ Q : Fin e → valuation_subring_data_reduced_basis_valuation k K, ∀ P, ∃ A : Finset (Fin e), (∀ i ∈ A, Q i = P) ∧
    P.upper_tail_sup (-A.card) f

def height_axioms_hold_transcendence_main_implications : Prop := valuation_transcendence_main height_function_axioms_transcendence_main_implications

structure frame_properties_axioms (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  restricted_degree (X : Frame k K) : {P | X.K P ≠ 0}.ncard ≤ 2 * genus_2 k K + 4 * element_degree_as_nat k X.x
  form (X : Frame k K) (w : ℕ) : ∀ φ ∈ X.R w 0, element_degree_as_nat k φ ≤ w * (2 * genus_2 k K + 2 * element_degree_as_nat k X.x)
  shift_deriv (X : Frame k K) (f : K) : element_degree_as_nat k (X.D f) ≤ 2 * element_degree_as_nat k f + 2 * genus_2 k K + 2 * element_degree_as_nat k X.x
  single (P : valuation_subring_data_reduced_basis_valuation k K) : ∃ f : K, element_degree_as_nat k f ≤ genus_2 k K + 1 ∧ ∀ Q : valuation_subring_data_reduced_basis_valuation k K, Q.upper_tail_sup 1 f ↔ Q = P
  param (P : valuation_subring_data_reduced_basis_valuation k K) : ∃ u : K, element_degree_as_nat k u ≤ 2 * genus_2 k K + 1 ∧ P.to_fin_conversion u = 1
  mem (X : Frame k K) (w : ℕ) (φ : K) : φ ∈ X.R w 0 ↔ ∀ P : valuation_subring_data_reduced_basis_valuation k K, ∃ u : K, P.to_fin_conversion u = 1 ∧ P.upper_tail_sup 0 (φ / X.D u ^ w)
  rank (X : Frame k K) : finrank k (X.R 1 0) = genus_2 k K
  ext (X Y : Frame k K) : X.x = Y.x → X = Y

def frame_properties_hold : Prop := valuation_transcendence_main frame_properties_axioms

def transcendence_degree_bound_transcendence_main_implications_2 : Prop := valuation_transcendence_main fun k K _ _ _ => ∀ (z : Fin 2 → K) (G : MvPolynomial (Fin 2) k) (n : ℕ),
  adjoin k (Set.range z) = ⊤ → G ≠ 0 → G.totalDegree ≤ n → aeval z G = 0 →
    (∀ j, element_degree_as_nat k (z j) ≤ n) ∧ genus_2 k K ≤ n ^ 2 ∧ ∃ j, ∀ c, z j ≠ algebraMap k K c

structure complex_encoding_properties : Prop where
  surjective_cover (p : MvPolynomial (Fin 2) ℂ) (D : ℕ) : (∀ j, p.degreeOf j ≤ D) → q_cross_term D (fun m => p.coeff
    (Finsupp.equivFunOnFinite.symm ![m.1, m.2])) = p
  deg (D : ℕ) (y) : (q_cross_term D y).totalDegree ≤ 2 * D
  null (C : two_generator_field_structure) (p : MvPolynomial (Fin 2) ℂ) : aeval C.z p = 0 ↔ ∀ a, C.is_pull_family a → eval a p = 0
  irreducible_of_monic_mod_maximal (C : two_generator_field_structure) (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → aeval C.z G = 0 →
    ∃ G', Irreducible G' ∧ G' ∣ G ∧ aeval C.z G' = 0
  on (C : two_generator_field_structure) (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → aeval C.z G = 0 → ∀ a, C.is_pull_family a ↔ eval a G = 0
  def_X (G : MvPolynomial (Fin 2) ℂ) : Irreducible G → ∃ C : two_generator_field_structure, aeval C.z G = 0
  cutoff_function_def {Γ : reduction_problem_data} {D : Γ.P → ℕ} {y a} : admissible_growth D → is_section_with_fiber Γ (fun _ => ℕ × ℕ) y → is_section_with_fiber Γ (fun _ => Fin 2) a →
    is_section_transcendence_main_implications Γ fun π x => eval (a π x) (q_cross_term (D π) (y π x))
  chain_tails_section {Γ : reduction_problem_data} {D : Γ.P → ℕ} {y} : admissible_growth D → is_section_with_fiber Γ (fun _ => ℕ × ℕ) y →
    norm_decomposition Γ fun π x => Irreducible (q_cross_term (D π) (y π x)) ∧ (q_cross_term (D π) (y π x)).totalDegree ≤ D π

def homogeneous_eval_membership_relation : Prop := ∀ (C : two_generator_field_structure) (n : ℕ), C.filtered_ring_structure_witt_verschiebung_filtration n → (∀ D y, element_degree_as_nat ℂ (C.submodule_of_sub D y) ≤ 4 * D * n) ∧
  ∀ (f : C.K) (D : ℕ), element_degree_as_nat ℂ f + (n + 1) ^ 2 ≤ D → ∃ y, f = C.submodule_of_sub D y

def integral_degree_bound : Prop := ∀ (K : Type) [Field K] [Algebra ℂ K] [alg_closed_char_zero_with_transcendental_ext ℂ K] (u v : K) (D : ℕ), element_degree_as_nat ℂ u < D →
  element_degree_as_nat ℂ v < D → ((∃ P : valuation_subring_data_reduced_basis_valuation ℂ K, P.upper_tail_sup 1 u ∧ P.upper_tail_sup 1 v) ↔ ∀ y, aeval ![u, v] (q_cross_term D y) = 0 → y (0, 0) = 0) ∧
    ∀ (X : Frame ℂ K) (ψ : K), X.x = u → (ψ = X.D v ↔ ∀ y, aeval ![u, v] (q_cross_term D y) = 0 →
      aeval ![u, v] (q_cross_term D fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) +
        aeval ![u, v] (q_cross_term D fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) * ψ = 0)

structure defining_structure : Prop where
  el {Γ : reduction_problem_data} {C} {D : Γ.P → ℕ} {y} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth D → is_section_with_fiber Γ (fun _ => Bool × ℕ × ℕ) y →
    bounded_and_interpolates Γ C fun π x => (C π x).submodule_of_sub (D π) (y π x)
  eq {Γ C φ ψ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C ψ → norm_decomposition Γ fun π x => φ π x = ψ π x
  const {Γ C a} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → is_section_transcendence_main_implications Γ a → bounded_and_interpolates Γ C fun π x => algebraMap ℂ _ (a π x)
  gen {Γ : reduction_problem_data} {C} (j : Γ.P → Fin 2) : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C fun π x => (C π x).z (j π)
  add {Γ C φ ψ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C ψ → bounded_and_interpolates Γ C fun π x => φ π x + ψ π x
  mul {Γ C φ ψ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C ψ → bounded_and_interpolates Γ C fun π x => φ π x * ψ π x
  inv {Γ C φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C fun π x => (φ π x)⁻¹
  graph {Γ : reduction_problem_data} {C} {φ : ∀ π x, (C π x).K} {e : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth e → (∀ π x, element_degree_as_nat ℂ (φ π x) ≤ e π) →
    (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) ψ, bounded_and_interpolates Γ' (ρ.pull_2 C) ψ → norm_decomposition Γ' fun π x => ψ π x = φ (ρ.par π) (ρ.pt x)) →
      bounded_and_interpolates Γ C φ
  ex {Γ : reduction_problem_data} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → (C π x).K) → Prop} (e : Γ.P → ℕ) : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth e →
    (∀ π x f, R π x f → ∃ f', (∀ w, element_degree_as_nat ℂ (f' w) ≤ e π) ∧ R π x f') → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) f,
      bounded_and_interpolates_with_type Γ' (ρ.pull_2 C) (fun π => W (ρ.par π)) f → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) →
        norm_decomposition Γ fun π x => ∃ f, R π x f

structure extended_defining_structure : Prop extends defining_structure where
  base_degree_dominates_2 {Γ C} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → ∃ g : Γ.P → ℕ, admissible_growth g ∧ ∀ π x, genus_2 ℂ (C π x).K ≤ g π
  zero {Γ C} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C fun _ _ => 0
  one {Γ C} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C fun _ _ => 1
  nat {Γ : reduction_problem_data} {C} {n : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth n → bounded_and_interpolates Γ C fun π _ => n π
  sub {Γ C φ ψ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C ψ → bounded_and_interpolates Γ C fun π x => φ π x - ψ π x
  div {Γ C φ ψ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C ψ → bounded_and_interpolates Γ C fun π x => φ π x / ψ π x
  smul {Γ C a φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → is_section_transcendence_main_implications Γ a → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C fun π x => a π x • φ π x
  pow {Γ : reduction_problem_data} {C φ} {n : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → admissible_growth n → bounded_and_interpolates Γ C fun π x => φ π x ^ n π
  zpow {Γ : reduction_problem_data} {C φ} {n : Γ.P → ℤ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → admissible_growth n → bounded_and_interpolates Γ C fun π x => φ π x ^ n π
  sum {Γ : reduction_problem_data} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → uniform_measure_bound J → bounded_and_interpolates_with_type Γ C J φ →
    bounded_and_interpolates Γ C fun π x => ∑ j, φ π x j
  prod {Γ : reduction_problem_data} {C} {J : Γ.P → Type} [∀ π, Fintype (J π)] {φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → uniform_measure_bound J → bounded_and_interpolates_with_type Γ C J φ →
    bounded_and_interpolates Γ C fun π x => ∏ j, φ π x j
  q_cross_term {Γ : reduction_problem_data} {C φ ψ y} {D : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth D → bounded_and_interpolates Γ C φ → bounded_and_interpolates Γ C ψ → is_section_with_fiber Γ (fun _ => ℕ × ℕ) y →
    bounded_and_interpolates Γ C fun π x => aeval ![φ π x, ψ π x] (q_cross_term (D π) (y π x))
  h_zero_result {Γ : reduction_problem_data} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth e →
    (∀ π x f, R π x f → ∃ f', element_degree_as_nat ℂ f' ≤ e π ∧ R π x f') → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) f,
      bounded_and_interpolates Γ' (ρ.pull_2 C) f → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → norm_decomposition Γ fun π x => ∃ f, R π x f
  h_congr {Γ : reduction_problem_data} {C} {R : ∀ π x, (C π x).K → Prop} (e : Γ.P → ℕ) : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth e →
    (∀ π x, (∀ f, element_degree_as_nat ℂ f ≤ e π → R π x f) → ∀ f, R π x f) → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) f,
      bounded_and_interpolates Γ' (ρ.pull_2 C) f → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (f π x)) → norm_decomposition Γ fun π x => ∀ f, R π x f
  shift_deriv {Γ : reduction_problem_data} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → (bounded_and_interpolates Γ C fun π x => (X π x).x) → bounded_and_interpolates Γ C φ →
    bounded_and_interpolates Γ C fun π x => (X π x).D (φ π x)
  h_fn_construction {Γ : reduction_problem_data} {C} {R : ∀ π x, Frame ℂ (C π x).K → Prop} (e : Γ.P → ℕ) : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth e →
    (∀ π x X, R π x X → ∃ X', element_degree_as_nat ℂ X'.x ≤ e π ∧ R π x X') → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ)
      (X : ∀ π x, Frame ℂ (ρ.pull_2 C π x).K), (bounded_and_interpolates Γ' (ρ.pull_2 C) fun π x => (X π x).x) →
        norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (X π x)) → norm_decomposition Γ fun π x => ∃ X, R π x X
  indep {Γ : reduction_problem_data} {C} {J : Γ.P → Type} {φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → uniform_measure_bound J → bounded_and_interpolates_with_type Γ C J φ →
    norm_decomposition Γ fun π x => LinearIndependent ℂ (φ π x)
  span {Γ : reduction_problem_data} {C} {J : Γ.P → Type} {φ ψ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → uniform_measure_bound J → bounded_and_interpolates_with_type Γ C J φ → bounded_and_interpolates Γ C ψ →
    norm_decomposition Γ fun π x => ψ π x ∈ Submodule.span ℂ (Set.range (φ π x))

structure quasi_module_structure : Prop where
  zero {Γ C Q φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → vanishes_at_ratio Γ C Q → bounded_and_interpolates Γ C φ → norm_decomposition Γ fun π x => (Q π x).upper_tail_sup 1 (φ π x)
  ex {Γ : reduction_problem_data} {C} {W : Γ.P → Type} {R : ∀ π x, (W π → valuation_subring_data_reduced_basis_valuation ℂ (C π x).K) → Prop} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → uniform_measure_bound W →
    (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q, vanishes_with_type Γ' (ρ.pull_2 C) (fun π => W (ρ.par π)) Q →
      norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → norm_decomposition Γ fun π x => ∃ Q, R π x Q

structure full_module_structure : Prop extends quasi_module_structure where
  h_zero_result {Γ : reduction_problem_data} {C} {R : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K → Prop} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q,
    vanishes_at_ratio Γ' (ρ.pull_2 C) Q → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → norm_decomposition Γ fun π x => ∃ Q, R π x Q
  h_congr {Γ : reduction_problem_data} {C} {R : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K → Prop} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q,
    vanishes_at_ratio Γ' (ρ.pull_2 C) Q → norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (Q π x)) → norm_decomposition Γ fun π x => ∀ Q, R π x Q
  eq {Γ C Q Q'} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → vanishes_at_ratio Γ C Q → vanishes_at_ratio Γ C Q' → norm_decomposition Γ fun π x => Q π x = Q' π x
  val {Γ C Q φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → vanishes_at_ratio Γ C Q → bounded_and_interpolates Γ C φ → is_section_transcendence_main_implications Γ fun π x => (Q π x).val (φ π x)
  param {Γ C Q φ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → vanishes_at_ratio Γ C Q → bounded_and_interpolates Γ C φ → norm_decomposition Γ fun π x => (Q π x).to_fin_conversion (φ π x) = 1
  ge {Γ : reduction_problem_data} {C Q φ} {n : Γ.P → ℤ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth n → vanishes_at_ratio Γ C Q → bounded_and_interpolates Γ C φ →
    norm_decomposition Γ fun π x => (Q π x).upper_tail_sup (n π) (φ π x)
  degree_bounded {Γ : reduction_problem_data} {C φ} {e : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth e → bounded_and_interpolates Γ C φ → norm_decomposition Γ fun π x => element_degree_as_nat ℂ (φ π x) ≤ e π
  formally_unramified_quotient_subalgebra {Γ : reduction_problem_data} {C Q} {X : ∀ π x, Frame ℂ (C π x).K} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → (bounded_and_interpolates Γ C fun π x => (X π x).x) → vanishes_at_ratio Γ C Q →
    norm_decomposition Γ fun π x => (X π x).K (Q π x) = 0
  form {Γ : reduction_problem_data} {C φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → (bounded_and_interpolates Γ C fun π x => (X π x).x) →
    admissible_growth w → bounded_and_interpolates Γ C φ → norm_decomposition Γ fun π x => φ π x ∈ (X π x).R (w π) 0
  triple_from_pair {Γ : reduction_problem_data} {C} {J : Γ.P → Type} {φ} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C →
    (bounded_and_interpolates Γ C fun π x => (X π x).x) → admissible_growth w → uniform_measure_bound J → bounded_and_interpolates_with_type Γ C J φ →
      norm_decomposition Γ fun π x => Submodule.span ℂ (Set.range (φ π x)) = (X π x).R (w π) 0
  genus_2 {Γ : reduction_problem_data} {C} {g : Γ.P → ℕ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → admissible_growth g → norm_decomposition Γ fun π x => genus_2 ℂ (C π x).K = g π
  fiber_sum_evaluation {Γ : reduction_problem_data} {C φ} {ψ : ∀ π x, valuation_subring_data_reduced_basis_valuation ℂ (C π x).K → ℂ} : transcendental_extension_transcendental_valuation_approximation_2 Γ C → bounded_and_interpolates Γ C φ → (∀ π x, φ π x ≠ 0) →
    (∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) Q, vanishes_at_ratio Γ' (ρ.pull_2 C) Q → is_section_transcendence_main_implications Γ' fun π x => ψ (ρ.par π) (ρ.pt x) (Q π x)) →
      is_section_transcendence_main_implications Γ fun π x => ∑ᶠ (y : valuation_subring_data_reduced_basis_valuation ℂ (C π x).K) (_ : y.upper_tail_sup 1 (φ π x)), ψ π x y

def uniformly_definable (Γ : reduction_problem_data) (R : ∀ π, Γ.X π → two_generator_field_structure → Prop) : Prop := ∀ (Γ' : reduction_problem_data) (ρ : Hom Γ' Γ) C, transcendental_extension_transcendental_valuation_approximation_2 Γ' C →
  norm_decomposition Γ' fun π x => R (ρ.par π) (ρ.pt x) (C π x)

structure definable_enumeration_structure : Prop where
  ex {Γ : reduction_problem_data} {R} {n : Γ.P → ℕ} : admissible_growth n → uniformly_definable Γ R → norm_decomposition Γ fun π x => ∃ C : two_generator_field_structure, C.filtered_ring_structure_witt_verschiebung_filtration (n π) ∧ R π x C
  list (G : MvPolynomial (Fin 2) ℂ) : G ≠ 0 → ∃ (m : ℕ) (T : Fin m → two_generator_field_structure), ∀ C : two_generator_field_structure, aeval C.z G = 0 →
    ∃ i, ∀ Γ R, uniformly_definable Γ R → ∀ π x, R π x C ↔ R π x (T i)
  all {P : Type} [has_nat_size P] {n : P → ℕ} : admissible_growth n → ∃ (Γ : reduction_problem_data) (ρ : Hom Γ (.lift_to_extended_index P)) (C : _), transcendental_extension_transcendental_valuation_approximation_2 Γ C ∧
    ∃ s : P → Γ.P, admissible_growth s ∧ (∀ π, ρ.par (s π) = π) ∧ ∀ π (C₀ : two_generator_field_structure), C₀.filtered_ring_structure_witt_verschiebung_filtration (n π) → ∃ x : Γ.X (s π), C _ x = C₀

def main_theorem_statement_transcendence_main_implications : Prop := conjecture_bundle_reduced_basis_valuation → height_axioms_hold_transcendence_main_implications
def theorem_with_aux_conclusion : Prop := conjecture_bundle_reduced_basis_valuation → height_axioms_hold_transcendence_main_implications → frame_properties_hold
def theorem_with_aux_conclusion_2 : Prop := conjecture_bundle_reduced_basis_valuation → height_axioms_hold_transcendence_main_implications → transcendence_degree_bound_transcendence_main_implications_2
def theorem_with_four_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → forcing_relation_axioms → definable_complex_functions_axioms → complex_encoding_properties
def theorem_with_five_hypotheses : Prop := conjecture_bundle_reduced_basis_valuation → height_axioms_hold_transcendence_main_implications → transcendence_degree_bound_transcendence_main_implications_2 → complex_encoding_properties → homogeneous_eval_membership_relation
def theorem_yielding_interpolation_condition : Prop := conjecture_bundle_reduced_basis_valuation → height_axioms_hold_transcendence_main_implications → complex_encoding_properties → integral_degree_bound
def theorem_yielding_defining_structure_2 : Prop := forcing_relation_axioms → definable_complex_functions_axioms → height_axioms_hold_transcendence_main_implications → transcendence_degree_bound_transcendence_main_implications_2 → complex_encoding_properties → homogeneous_eval_membership_relation → defining_structure
def theorem_yielding_extended_structure : Prop := conjecture_bundle_reduced_basis_valuation → forcing_relation_axioms → definable_complex_functions_axioms → height_axioms_hold_transcendence_main_implications → frame_properties_hold → transcendence_degree_bound_transcendence_main_implications_2 → integral_degree_bound → defining_structure → extended_defining_structure
def theorem_yielding_quasi_module : Prop := conjecture_bundle_reduced_basis_valuation → forcing_relation_axioms → definable_complex_functions_axioms → height_axioms_hold_transcendence_main_implications → frame_properties_hold → homogeneous_eval_membership_relation → integral_degree_bound → extended_defining_structure → quasi_module_structure
def nine_prop_implication_chain : Prop := conjecture_bundle_reduced_basis_valuation → forcing_relation_axioms → definable_complex_functions_axioms → height_axioms_hold_transcendence_main_implications → frame_properties_hold → transcendence_degree_bound_transcendence_main_implications_2 → extended_defining_structure → quasi_module_structure → full_module_structure
def four_prop_implication_chain_transcendence_main_implications : Prop := forcing_relation_axioms → definable_complex_functions_axioms → complex_encoding_properties → definable_enumeration_structure

end bounded_height_framework.algebraic_independence_bounding
