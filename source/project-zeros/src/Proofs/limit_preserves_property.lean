module

public import Proofs.witt_vector_decomposition
public import Proofs.zeta_measure_existence
public import Proofs.measurable_function_basics
public import Proofs.submodule_invariant_endomorphism
public import Proofs.step_function_symmetry

@[expose] public section

open Filter Topology
noncomputable section
namespace spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller spectral_character_approximation.witt_vector_p_adic_framework

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem inf_of_submodules (n : filtration_pair M) {ι : Type} (S : ι → M.Sub Unit) (h : ∀ i, n.is_orthogonal_at_level (S i)) :
    n.is_orthogonal_at_level (⨅ i, S i) := by
  obtain ⟨C, -, -, transitive_via⟩ := n.exists_step_function_coupling
  refine (transitive_via _).1 (stab_indicator_implies_stab_cell fun E _ => ?_)
  refine le_iInf fun i => (matroid_structure_entropy_decomposition_determinant_4.Sub.monotone_in_sub_submodule_rank_support _ (iInf_le S i)).trans ?_
  exact stab_cell_implies_stab_simple_func ((transitive_via (S i)).2 (h i)) _

private theorem step_limit_intersection {L : Type} [valued_complete_lattice L] (z : ℕ → step_function_structure_entropy_decomposition_determinant L) (w : step_function_structure_entropy_decomposition_determinant L) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (Z_satisfies_relation : ∀ D, corner_distance_structure (z D) w (e D)) (a : ℝ) :
    w.step a = ⨅ D, (z D).step (a - e D) := by
  refine le_antisymm (le_iInf fun D => (Z_satisfies_relation D).2 a) ?_
  rw [w.left a]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨D, hD⟩ := (he.eventually (gt_mem_nhds (half_pos (sub_pos.2 (Set.mem_Iio.1 hb))))).exists
  refine (iInf_le _ D).trans (((Z_satisfies_relation D).1 (a - e D)).trans (w.anti ?_))
  linarith

private theorem limit_preserves_property_witt_vector_advanced_properties {p : ℕ} (hp : 1 < p) (n : filtration_pair M) {z : ℕ → M.F} {w : M.F}
    (hz : ∀ D, n.good_matrix_predicate (z D)) (lim : cauchy_seq_witt_vector p z w) : n.good_matrix_predicate w := by
  obtain ⟨c, hc⟩ := lim
  obtain ⟨D₀, h_eventually⟩ := eventually_atTop.1 hc
  have pos : (1 : ℝ) < p := by exact_mod_cast hp
  have he : Tendsto (fun D : ℕ => |c| / (p : ℝ) ^ (D + D₀)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop_atTop_of_one_lt pos).comp (tendsto_add_atTop_nat D₀))
  have Z_satisfies_relation : ∀ D, corner_distance_structure (z (D + D₀)) w (|c| / (p : ℝ) ^ (D + D₀)) := fun D =>
    (h_eventually _ (Nat.le_add_left D₀ D)).mono (div_le_div_of_nonneg_right (le_abs_self c) (by positivity))
  intro a
  rw [step_limit_intersection (fun D => z (D + D₀)) w _ he Z_satisfies_relation a]
  exact inf_of_submodules n _ fun D => hz (D + D₀) _

theorem over_closure_under_limit_witt_vector_advanced_properties_2 : over_closure_under_limit_witt_vector_advanced_properties_3 := by
  intro p _ m Ω κ X 𝒩 x y hx lim M Φ h n hn
  obtain ⟨c, hc⟩ := lim
  exact limit_preserves_property_witt_vector_advanced_properties (Fact.out : p.Prime).one_lt n (fun D => hx D M Φ h n hn)
    ⟨c, hc.mono fun D hD => (transported_distance_eq h).2 hD⟩

end spectral_character_approximation.witt_vector_p_adic_framework.witt_vector_fundamentals.main_theorems_and_valuation_conditions
