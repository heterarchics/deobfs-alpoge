import Proofs.system_encoding_descent
import Proofs.braid_monodromy_data

noncomputable section

open Set Filter Topology Metric IsLocalRing
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
open Cone

structure germ_structure : Type 1 where
  K : Type
  [field : Field K]
  [char : CharZero K]
  ι : K →+* Germ (𝓝[≠] (0 : ℂ)) ℂ
  range : ∀ f : ℂ → ℂ, (∃ a, ι a = f) ↔ MeromorphicAt f 0
  O : ValuationSubring K
  mem : ∀ a, a ∈ O ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ι a = f
  s : Kˣ
  coord : ι s = (id : ℂ → ℂ)
  ev : O →+* ℂ
  value : ∀ (a : O) (f : ℂ → ℂ), AnalyticAt ℂ f 0 → ι a = f → ev a = f 0

attribute [instance] germ_structure.field germ_structure.char

def germ_structure.structure_equivalence_section_bundle_quotient (G : germ_structure) {R : Type} [CommRing R] (ρ : ℂ → R →+* ℂ) (N : ℕ) (ρ' : R →+* G.K) : Prop :=
  ∀ a, G.ι (ρ' a) = (fun s => ρ (s ^ N) a : ℂ → ℂ)

def germ_structure.tensor_extension_data (G : germ_structure) (N : ℕ) (τ : G.K → G.K) : Prop :=
  ∀ a (f : ℂ → ℂ), G.ι a = f → G.ι (τ a) = (fun s => f (s ^ N) : ℂ → ℂ)

def valuation_attains_power {K ι : Type} [Field K] (O : ValuationSubring K) (s : Kˣ) (a : ι → K) (n : ℤ) : Prop :=
  (∀ l, O.valuation (a l) ≤ O.valuation (s ^ n : Kˣ)) ∧ ∃ l, O.valuation (a l) = O.valuation (s ^ n : Kˣ)

def dominates_or_invertible {K : Type} [Field K] (O : ValuationSubring K) (ev : O →+* ℂ) : Prop :=
  IsDiscreteValuationRing O ∧ (∀ c : ℚ, (c : K) ∈ O) ∧ Function.Surjective ev ∧ RingHom.ker ev = maximalIdeal O

def germ_structure_exists : Prop := Nonempty germ_structure

def germ_factorization_property : Prop := ∀ G : germ_structure, dominates_or_invertible G.O G.ev ∧ G.O.valuation G.s < 1 ∧
  (∀ a ≠ (0 : G.K), ∃ n : ℤ, G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ)) ∧
  (∀ N > 0, ∃ τ : G.K →+* G.K, G.tensor_extension_data N τ ∧ ∀ a, G.O.valuation (τ a) = G.O.valuation a ^ N) ∧
  ∀ (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ), (∀ a, MeromorphicAt (fun s => ρ s a) 0) → ∃ ρ', G.structure_equivalence_section_bundle_quotient ρ 1 ρ'

def nonvanishing_implies_approximation_property : Prop := ∀ (G : germ_structure) (R X : Type) [CommRing R] (ρ : X → R →+* ℂ) (σ : ℂ → X) (N len : ℕ) ρ'
  (w : Fin len → R), 0 < N → G.structure_equivalence_section_bundle_quotient (ρ ∘ σ) N ρ' → (∃ l, ρ' (w l) ≠ 0) →
    ∃ n, valuation_attains_power G.O G.s (ρ' ∘ w) n ∧ log_growth_condition_height_bound_conjectures_3 σ (masked_perturbed_ratio_flat_main_constructions ρ w) (n / N)

def field_extension_trace_bound : Prop := ∀ (G : germ_structure) (L : Type) [Field L] [Algebra G.K L], FiniteDimensional G.K L →
  ∃ N > 0, ∃ τ : L →+* G.K, G.tensor_extension_data N (τ ∘ algebraMap G.K L)

def lattice_approximation : Prop := ∀ (G : germ_structure) (S : Subalgebra ℚ G.K), S.FG → ∃ r > (0 : ℝ), ∃ e : ℂ → S →+* ℂ, ∀ a,
  DifferentiableOn ℂ (fun s => e s a) (ball 0 r \ {0}) ∧ G.ι a = (fun s => e s a : ℂ → ℂ) ∧
    ∀ h : a.1 ∈ G.O, DifferentiableOn ℂ (Function.update (fun s => e s a) 0 (G.ev ⟨a, h⟩)) (ball 0 r)

def hahn_series_liftability : Prop := ∀ (K : Type) [Field K] (g : ℕ) (C D : step_function_structure_matrix_step_filtration_foundations K g) (μ : Kˣ) Φ, 0 < g → C.matroid_isomorphism D μ Φ →
  D.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 → ∃ T : Finset K, ∀ (S : Type) [CommRing S] (ρ : S →+* K)
    (C₀ D₀ : step_function_structure_matrix_step_filtration_foundations S g) (μ₀ : Sˣ), Function.Injective ρ → ↑T ⊆ range ρ → IsUnit (small g : S) → C₀.good_hypotheses → D₀.good_hypotheses →
      C₀.map ρ = C → D₀.map ρ = D → ρ μ₀ = μ → ∃ Φ₀, C₀.matroid_isomorphism D₀ μ₀ Φ₀

def deformation_existence_property : Prop := ∀ (G : germ_structure) (g N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]
  (C : step_function_structure_matrix_step_filtration_foundations R g) (ρ : ℂ → R →+* ℂ) ρ' (D : step_function_structure_matrix_step_filtration_foundations G.O g) Φ, 0 < g → 0 < N → C.good_hypotheses → G.structure_equivalence_section_bundle_quotient ρ N ρ' → D.good_hypotheses → D.sub_equiv_mapped_inductive →
  (C.map ρ').matroid_isomorphism (D.map G.O.subtype) (G.s ^ e) Φ → ∃ C', full_reduction_structure_axioms (fun s => C.map (ρ s)) N e C' ∧ C' 0 = D.map G.ev

def splitting_and_finiteness_property : Prop := ∀ g > 0, (∀ (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (C : step_function_structure_matrix_step_filtration_foundations R g)
    (C' : ι → step_function_structure_matrix_step_filtration_foundations R g), IsUnit (small g : R) → C.good_hypotheses → C.parametrizes_all C' → (C.map ρ).parametrizes_all fun a => (C' a).map ρ) ∧
  ∀ (G : germ_structure) (C : step_function_structure_matrix_step_filtration_foundations G.K g), C.good_hypotheses → ∃ N > 0, ∃ (τ : G.K →+* G.K) (r : ℕ) (C' : Fin r → step_function_structure_matrix_step_filtration_foundations G.K g),
    G.tensor_extension_data N τ ∧ (C.map τ).parametrizes_all C'

def induction_scheme_on_systems (P : ∀ {g r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → ℕ × ℤ) → step_function_structure_matrix_step_filtration_foundations K g → (Fin r → step_function_structure_matrix_step_filtration_foundations K g) →
    Prop) : Prop := ∀ g S₀ Q co cell, 0 < g → system_compatibility g S₀ Q co cell → ∀ (K : Type) [Field K] [CharZero K] (r : ℕ)
  (C : step_function_structure_matrix_step_filtration_foundations K g) (C' : Fin r → step_function_structure_matrix_step_filtration_foundations K g), C.period_matrix_structure S₀ → Q.is_cone_point (C.pad_with_one co) → C.parametrizes_all C' → P Q co C C'

def differential_operator_structure : Prop := induction_scheme_on_systems fun {g r _} _ Q co C C' => Q.bounded_orbit_point (C.pad_with_one co) ∧ 0 < r ∧
  Prod.snd '' Q.triple_from_pair (C.pad_with_one co) = range (fun a => (C' a).pad_with_one co) ∧ ∀ a, ∃ p ∈ tail_index_range g, (C' a).c p.1 p.2 ≠ 0

def has_nat_size : Prop := induction_scheme_on_systems fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a j w, (C' a).c j w ≠ 0 → ∃ n : ℤ, O.valuation ((C' a).c j w) = O.valuation (s ^ n : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.equiv_structure (C.pad_with_one co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ tail_index_range g, ((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) ∧
    ∀ a, ∃ p ∈ tail_index_range g, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.2 * (C' a).c p.1 p.2)

def integral_closure_property_germ_structure_main_theorem : Prop := induction_scheme_on_systems fun {g _ K} _ Q co C C' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  dominates_or_invertible O ev → (∃ a, ∀ p ∈ tail_index_range g, (μ : K) ^ p.2 * (C' a).c p.1 p.2 ∈ O) →
  (∀ a, ∃ p ∈ tail_index_range g, 1 ≤ O.valuation ((μ : K) ^ p.2 * (C' a).c p.1 p.2)) → ∃ (D : step_function_structure_matrix_step_filtration_foundations O g) (Φ : _), D.good_hypotheses ∧
    D.sub_equiv_mapped_inductive ∧ C.matroid_isomorphism (D.map O.subtype) μ Φ ∧ ¬(D.map ev).axiomatic_witness_structure ∧
    (μ = 1 → IsIntegrallyClosed (D.map ev).ring → Q.good_function_structure_probabilistic_independence_bounds (C.pad_with_one co) O)

def integrally_closed_image_property : Prop := induction_scheme_on_systems fun {g _ K} _ Q co C _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), dominates_or_invertible O ev →
  Q.good_function_structure_probabilistic_independence_bounds (C.pad_with_one co) O → ∃ (D : step_function_structure_matrix_step_filtration_foundations O g) (Φ : _), D.good_hypotheses ∧ D.sub_equiv_mapped_inductive ∧ C.matroid_isomorphism (D.map O.subtype) 1 Φ ∧
    IsIntegrallyClosed (D.map ev).ring

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.germ_structure_main_theorem
