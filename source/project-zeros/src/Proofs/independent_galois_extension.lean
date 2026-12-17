module

public import Proofs.weighted_sum_truncation
public import Proofs.convex_average_bounds
public import Proofs.galois_field_decomposition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.main_structure_spectral_character_approximation
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space katet_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_independent_extension_diophantine_approximation_main_10 {D : Type} [Fintype D] [DecidableEq D] {q q₁ : ℕ} [NeZero q] [NeZero q₁]
    (X : product_finite_type → vec_mod_q D q) (hX : uniform_random_variable X) (M : ℕ) :
    ∃ is_bounded_element_bounded_integer_matrix_constructions : Fin M → product_finite_type → vec_mod_q D q₁, uniform_random_variable fun ω => (X ω, fun k => is_bounded_element_bounded_integer_matrix_constructions k ω) := by
  obtain ⟨E, hE, hind⟩ := entropy_decomposition_determinant.probabilistic_independence_bounds.exists_independent_rename (Fin M → vec_mod_q D q₁) hX.1
  exact ⟨fun k ω => E ω k, entropy_decomposition_determinant.probabilistic_independence_bounds.indep_pair_iff_probabilistic_independence_bounds_3.2 ⟨hX, hE, hind.symm⟩⟩

open Classical

variable (E : main_structure_spectral_character_approximation L)

instance nonempty_X_instance : Nonempty E.S.X := ⟨E.S.base_point 0⟩

def map_to_X_via_action (u : E.w.W.M.F) : E.S.X := E.S.base_point (E.A • u)

structure construction_parameters_structure where
  m : ℕ
  r : ℕ
  q : ℕ
  [hq : NeZero q]
  q₁ : ℕ
  [hq₁ : NeZero q₁]
  M : ℕ
  σ : ℕ → ℝ
  τ : L ≃ₐ[ℚ] L
  i : ℕ
  f : ℕ
  X : product_finite_type → vec_mod_q E.w.D q
  is_bounded_element_bounded_integer_matrix_constructions : Fin M → product_finite_type → vec_mod_q E.w.D q₁
  q₁_eq : q₁ = q / E.Υ
  one_le_m_plus_one : 1 ≤ M
  m_ge_one : 1 ≤ m
  r_le : r ≤ m
  m_le_z : (m : ℝ) ≤ E.Z
  m_le_n : m ≤ E.sc.n
  sigma_antitone : Antitone σ
  filtration_bound : ∀ j, σ j ≤ E.A
  flow_inv_invariant : ∀ j, r ≤ j → σ j = 0
  sigma_gap_bound : ∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)
  sigma_decay_bound : ∀ j, σ j - σ (j + 1) ≤ E.exponential_threshold_diophantine_approximation_main_10 (E.alg_closure_zmod_p_unitary_approximation_setup - E.m₁)
  relfinrank_bounded_by_prime : i + E.m₁ < E.alg_closure_zmod_p_unitary_approximation_setup
  f_eval_valuation_le_one : f ≤ r
  adm : is_admissible_packing E.w E.sc m q
  side : E.size_condition_diophantine_approximation_main_10_3 m (2 * r) q
  q_satisfies_weight_condition : (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2)
  unit_interval_measure : uniform_random_variable fun ω => (X ω, fun k => is_bounded_element_bounded_integer_matrix_constructions k ω)

namespace construction_parameters_structure

attribute [instance] construction_parameters_structure.hq construction_parameters_structure.hq₁

variable {E} (F : E.construction_parameters_structure)

def V : (L ≃ₐ[ℚ] L) × ℕ := E.galois_action_shift (F.τ, F.i)

def y : bounded_measurable_function L := E.mk_word (single_embedding_indicator F.τ F.i F.f)

def s : bounded_measurable_function L := E.mk_word (single_embedding_indicator F.τ F.i F.f + single_embedding_indicator F.V.1 F.V.2 F.r)

def sigma_r_V : bounded_measurable_function L := E.weighted_step_function (E.single_pair_truncation F.σ F.r F.V)

def constant_sigma_r : bounded_measurable_function L := E.weighted_step_function (E.multi_pair_truncation (fun _ => F.σ) F.r)

def c : bounded_measurable_function L :=
  E.weighted_step_function fun τ' j k => if (τ', j) = F.V then 0 else E.multi_pair_truncation (fun _ => F.σ) F.r τ' j k

def Y_main : E.w.W.M.F := E.ℛ.sieve_map_definition F.y F.q F.X

def Y_sum_component : E.w.W.M.F := span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.y F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)

def Y : E.w.W.M.F := F.Y_main ⊞₂ F.Y_sum_component

def p : E.w.W.M.F := E.ℛ.sieve_map_definition F.sigma_r_V F.q F.X ⊞₂ span_of_finset_pairwise Finset.univ fun k => E.ℛ.sieve_map_definition F.s F.q₁ (F.is_bounded_element_bounded_integer_matrix_constructions k)

def indexed_c (k : Fin F.M) : E.w.W.M.F := E.ℛ.sieve_map_definition F.c F.q (E.add_mod_q F.X (F.is_bounded_element_bounded_integer_matrix_constructions k))

def C : E.w.W.M.F := span_of_finset_pairwise Finset.univ F.indexed_c

def C_normalized : E.w.W.M.F := (F.M : ℝ≥0)⁻¹ • F.C

def count_ones : ℝ := norm_from_origin (E.ℛ.sieve_map_definition F.c F.q F.X)

def count_ones_squared_times_one_minus_inverse_m : ℝ := F.count_ones ^ 2 * (1 - (F.M : ℝ)⁻¹)

def S_k (k : Fin F.M) : E.S.X := E.map_to_X_via_action (F.p ⊞₂ F.indexed_c k)

def x' : E.S.X := E.map_to_X_via_action (F.p ⊞₂ F.C_normalized)

def stab_preserved_under : E.S.X := modular_action_structure.convex_average_bounds.step_mean Finset.univ F.S_k

end construction_parameters_structure

end spectral_character_approximation.main_structure_spectral_character_approximation

end
