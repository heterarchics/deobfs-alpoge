import Proofs.multiplicative_seq_eval
import Proofs.germ_valuation_structure

noncomputable section

open Set
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
open Cone integral_covering_and_lifting integral_covering_and_lifting.germ_structure_main_theorem

def main_approximation_property_resolution_approximation_system : Prop := ∀ (G : germ_structure) (g n N : ℕ) (e : ℤ) (R : Type) [CommRing R] [Algebra ℚ R]
  [Algebra.FiniteType ℚ R] (M : extended_curve_data R g n) (ρ : ℂ → R →+* ℂ) ρ' (D : extended_curve_data G.O g n) Φ, 0 < g → 0 < N → M.good_hypotheses →
  G.structure_equivalence_section_bundle_quotient ρ N ρ' → D.good_hypotheses → D.sub_equiv_mapped_inductive → (M.map ρ').matroid_isomorphism (D.map G.O.subtype) (G.s ^ e) Φ →
    ∃ M', full_reduction_structure_axioms (fun s => M.map (ρ s)) N e M' ∧ M' 0 = D.map G.ev

def ring_hom_preserves_system_properties : Prop := ∀ (g n : ℕ) (R R' ι : Type) [CommRing R] [CommRing R'] (ρ : R →+* R') (M : extended_curve_data R g n),
  0 < g → IsUnit (small g : R) → M.good_hypotheses → (M.map ρ).good_hypotheses ∧ (∀ S b D, M.valid_transition S b D → (M.map ρ).valid_transition S (ρ ∘ b) (D.map ρ)) ∧
    ∀ M' : ι → extended_curve_data R g n, M.parametrizes_all M' → (M.map ρ).parametrizes_all fun a => (M' a).map ρ

def system_property_scheme (P : ∀ {g n r : ℕ} {K : Type} [Field K] (Q : System), (Fin Q.N → index_type_resolution_approximation_system n) → extended_curve_data K g n →
    (Fin r → extended_curve_data K g n) → Prop) : Prop := ∀ g n S₀ Q co cell, 0 < g → system_compatibility g n S₀ Q co cell → ∀ (K : Type)
  [Field K] [CharZero K] (r : ℕ) (M : extended_curve_data K g n) (M' : Fin r → extended_curve_data K g n), M.period_matrix_structure S₀ →
    Q.is_cone_point (M.indicator_map ∘ co) → M.parametrizes_all M' → P Q co M M'

def nondegeneracy_and_range_property : Prop := system_property_scheme fun {g n r _} _ Q co M M' => Q.bounded_orbit_point (M.indicator_map ∘ co) ∧ 0 < r ∧
  Prod.snd '' Q.triple_from_pair (M.indicator_map ∘ co) = range (fun a => (M' a).indicator_map ∘ co) ∧ ∀ a, ∃ p ∈ tail_index_range g n, (M' a).indicator_map p ≠ 0

def valuation_bound_property_resolution_approximation_system : Prop := system_property_scheme fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (s : Kˣ), O.valuation s < 1 →
  (∀ a p, (M' a).indicator_map p ≠ 0 → ∃ l : ℤ, O.valuation ((M' a).indicator_map p) = O.valuation (s ^ l : Kˣ) ^ small g) → ∃ e : ℤ,
    (∀ j : ℤ, Q.equiv_structure (M.indicator_map ∘ co) O (s ^ j : Kˣ) ↔ -e ≤ j) ∧
    (∃ a, ∀ p ∈ tail_index_range g n, ((s ^ e : Kˣ) : K) ^ p.masked_perturbed_ratio_flat_main_constructions * (M' a).indicator_map p ∈ O) ∧
    ∀ a, ∃ p ∈ tail_index_range g n, 1 ≤ O.valuation (((s ^ e : Kˣ) : K) ^ p.masked_perturbed_ratio_flat_main_constructions * (M' a).indicator_map p)

def approximation_with_nonvanishing_property : Prop := system_property_scheme fun {g n _ K} _ Q co M M' => ∀ (O : ValuationSubring K) (ev : O →+* ℂ) (μ : Kˣ),
  dominates_or_invertible O ev → (∃ a, ∀ p ∈ tail_index_range g n, (μ : K) ^ p.masked_perturbed_ratio_flat_main_constructions * (M' a).indicator_map p ∈ O) →
  (∀ a, ∃ p ∈ tail_index_range g n, 1 ≤ O.valuation ((μ : K) ^ p.masked_perturbed_ratio_flat_main_constructions * (M' a).indicator_map p)) → ∃ (D : extended_curve_data O g n) (Φ : _),
    D.good_hypotheses ∧ D.sub_equiv_mapped_inductive ∧ M.matroid_isomorphism (D.map O.subtype) μ Φ ∧ ¬(D.map ev).axiomatic_witness_structure ∧
    (μ = 1 → (D.map ev).eventually_proj_converges → Q.good_function_structure_probabilistic_independence_bounds (M.indicator_map ∘ co) O)

def specialization_with_vanishing_property : Prop := system_property_scheme fun {g n _ K} _ Q co M _ => ∀ (O : ValuationSubring K) (ev : O →+* ℂ), dominates_or_invertible O ev →
  Q.good_function_structure_probabilistic_independence_bounds (M.indicator_map ∘ co) O → ∃ (D : extended_curve_data O g n) (Φ : _), D.good_hypotheses ∧ D.sub_equiv_mapped_inductive ∧ M.matroid_isomorphism (D.map O.subtype) 1 Φ ∧
    (D.map ev).eventually_proj_converges

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system
