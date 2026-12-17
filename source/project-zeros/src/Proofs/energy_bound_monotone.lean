module
public import Proofs.energy_cone_scaling_bounds
public import Proofs.matrix_map_step_indicator
public import Proofs.relation_map_invariance
public import Proofs.polynomial_coeff_identities
import Proofs.sublattice_pairing_rel
import Proofs.submodule_relation_props

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace bounded_antitone_word

theorem energy_lower_bound {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.stab_preserved_under S ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hon)) ?_
  have h := ring_like_structure_on_relation.antitone_in_time (show -E ≤ 0 by linarith) hB.1
  rwa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hB.1] at h

theorem o_bound_under_negative_energy {T : ring_like_structure_on_relation} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.power_2 (-E) T.o := by
  have h_valuation_eq : T.o ∈ T.C Unit := T.pointwise_bound Unit entropy_decomposition_determinant.drop_distance_truncation.zero_mem_L
  have h := ring_like_structure_on_relation.antitone_in_time (show -E ≤ 0 by linarith) h_valuation_eq
  rwa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq] at h

theorem energy_bound_for_subunit {T : ring_like_structure_on_relation} {n : T.Sub Unit} {E : ℝ} (cost_bound_scaled : n ∈ T.C Unit) (n_le_e : n ≤ T.power_2 (-E) T.o) :
    T.power_2 E n ≤ T.o := by
  have h_valuation_eq : T.o ∈ T.C Unit := T.pointwise_bound Unit entropy_decomposition_determinant.drop_distance_truncation.zero_mem_L
  have h := (ring_like_structure_on_relation.strict_mono_iff E cost_bound_scaled (T.power_in_span_2 _ _ h_valuation_eq)).2 n_le_e
  rwa [← ring_like_structure_on_relation.add_apply_2 _ _ h_valuation_eq, add_neg_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity h_valuation_eq] at h

theorem monotonicity_of_fiber_count_bounds {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : step_indicator_diff_orthogonal_pair_lattice_steps b n E S ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E S' :=
  inf_le_inf_left _ ((ring_like_structure_on_relation.strict_mono_iff (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.stab_preserved_under.monotone h))

theorem monotone_in_n_energy_bound_and_relation_properties {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    step_indicator_diff_orthogonal_pair_lattice_steps b T.o E S ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E S :=
  inf_le_inf_right _ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hon)

theorem shift_bound_energy_bound_and_relation_properties {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (n_le_e : n ≤ T.power_2 (-E) T.o) (S : M.Sub ι) : T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E S) ≤ step_indicator_diff_orthogonal_pair_lattice_steps b T.o E S := by
  have cost_bound_scaled : n ∈ T.C Unit := T.pointwise_bound Unit hn
  rw [← inf_scaling_distributes b hE hn hon n_le_e S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [ring_like_structure_on_relation.translate_pow_commutes _ cost_bound_scaled]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono (energy_bound_for_subunit cost_bound_scaled n_le_e)

theorem rel_scaled_eq_measure {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (n_le_e : n ≤ T.power_2 (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E S) (T.power_2 t (step_indicator_diff_orthogonal_pair_lattice_steps b n E S)) = ENNReal.ofReal (t * finite_strict_complete_distance.is_pow_of_succ S) := by
  rw [← rel_energy_scaled_power b hE hn hon n_le_e S ht]
  apply distance_structure_entropy_decomposition_determinant.rel_meet_congr
  rw [inf_scaling_distributes b hE hn hon n_le_e S ht, inf_eq_right.2 (T.infl_bound_via t ht _ (energy_in_cone b hn S))]

theorem rel_ne_top_energy_bound_and_relation_properties {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (n_le_e : n ≤ T.power_2 (-E) T.o) (S : M.Sub ι) : T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E S) (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [rel_scaled_eq_measure b hE hn hon n_le_e S hE]; exact ENNReal.ofReal_ne_top)
    (distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ (shift_bound_energy_bound_and_relation_properties b hE hn hon n_le_e S))

theorem matrix_right_inverse_exists (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * bidiagonal_matrix (1 : ℤ) (-u) N = 1 := by
  refine ⟨quotient_matrix (arithmetic_polynomial u 1 1) N (N + 1), ?_⟩
  have h := (bezout_identities u 1 1 N).2.2.1
  have hq : poly_coeff_matrix_matrix_step_filtration_foundations (arithmetic_polynomial u 1 1) N (N + 1) = bidiagonal_matrix (1 : ℤ) (-u) N := by
    have hp : arithmetic_polynomial u 1 1 = Polynomial.X - Polynomial.C u := by simp [arithmetic_polynomial]
    ext r i
    rw [hp]
    simp only [poly_coeff_matrix_matrix_step_filtration_foundations, bidiagonal_matrix, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

theorem meet_map_decomposition {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.power_2 (-E) T.o)
    (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) (u : ℤ) :
    step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).preimage_2 (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) =
      (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N)).map (bidiagonal_matrix (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := matrix_right_inverse_exists u N
  rw [inf_map_eq b hE hn, G.noetherian_eventually_exact_vanishing N u, map_eq_exponential_sum_lattice_energy b hE hn hon n_le_e _ s hs]

theorem rel_recursive_step {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.power_2 (-E) T.o)
    (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) (u : ℤ) :
    T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))) (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))) =
      T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)))
          ((step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N)) (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := matrix_right_inverse_exists u N
  rw [rel_decomposition_map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) (monotone_in_n_energy_bound_and_relation_properties b E hon _),
    meet_map_decomposition b hE hn hon n_le_e G N u,
    meet_map_decomposition b hE entropy_decomposition_determinant.drop_distance_truncation.zero_mem_L le_rfl (o_bound_under_negative_energy hE) G N u, rel_map_left_inverse _ s hs]

theorem rel_energy_identity {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.power_2 (-E) T.o)
    (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) (u : ℤ) :
    T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1)))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * finite_strict_complete_distance.is_pow_of_succ (G.S N)) = ENNReal.ofReal (E * finite_strict_complete_distance.is_pow_of_succ (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := matrix_right_inverse_exists u N
  have hXC : step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := energy_in_cone b hn _
  have step_in_lattice : step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N) ∈ T.C (Fin N) := energy_in_cone b hn _
  have h1 := rel_decomposition_map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) (T.infl_bound_via E hE _ hXC)
  have hk : T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).preimage_2 (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N))).map (bidiagonal_matrix (1 : ℤ) (-u) N) := by
    rw [← ring_like_structure_on_relation.map_commutes_shift_lift_convexity E _ step_in_lattice, ← meet_map_decomposition b hE hn hon n_le_e G N u]
    have e := ring_like_structure_on_relation.translate_inf_matrix_action E (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [ring_like_structure_on_relation.shift_preserves_bot] at e
    exact e.symm
  rw [hk, meet_map_decomposition b hE hn hon n_le_e G N u, rel_map_left_inverse _ s hs, rel_scaled_eq_measure b hE hn hon n_le_e _ hE,
    rel_scaled_eq_measure b hE hn hon n_le_e _ hE] at h1
  exact h1.symm

theorem rel_fibonacci_rank {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.power_2 (-E) T.o)
    (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) (u : ℤ) :
    T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))
        ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N)).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) N) ⊔ T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))) +
      T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N)).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) N)) (T.power_2 E n) = ENNReal.ofReal (E * G.rk) := by
  have h_log_bound_113 : (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N)).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) N) ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u) :=
    (map_le_exponential_sum_lattice_energy b hE hn _ _).trans (monotonicity_of_fiber_count_bounds b n E (G.finitely_many_eventually_all N u))
  have hXC : step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u) ∈ T.C Unit := energy_in_cone b hn _
  have hpX := T.infl_bound_via E hE _ hXC
  have e := T.rel_add (le_sup_right : T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u)) ≤
    (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S N)).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) N) ⊔ T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))) (sup_le h_log_bound_113 hpX)
  rw [rel_scaled_eq_measure b hE hn hon n_le_e _ hE, G.norm_of_eq_step_size, distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties] at e
  rw [e]
  congr 1
  apply distance_structure_entropy_decomposition_determinant.rel_meet_congr
  rw [← inf_scaling_distributes b hE hn hon n_le_e _ hE, ring_like_structure_on_relation.sub_pow_unit_eq_id, ← inf_assoc, inf_eq_left.2 h_log_bound_113]

end bounded_antitone_word

open bounded_antitone_word in
theorem fibonacci_difference_bounds (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.power_2 (-E) T.o) (G : growth_data_exponential_sum_lattice_energy M) (N : ℕ) (u : ℤ) :
    twisted_rel_value b n E (G.S (N + 1)) - twisted_rel_value b n E (G.S N) - delta_i b T.o E G (N + 1) u E ≤
        T.limit_under_at_top_def (b.stab_preserved_under (G.fib u)) n ∧
      T.limit_under_at_top_def (b.stab_preserved_under (G.fib u)) n ≤
        twisted_rel_value b n E (G.S (N + 1)) - twisted_rel_value b n E (G.S N) + delta_i b n E G (N + 1) u E := by
  classical
  have h_degree_bound_34 : T.o ∈ T.L Unit := entropy_decomposition_determinant.drop_distance_truncation.zero_mem_L
  have h_elim_le_n : T.o ≤ T.power_2 (-E) T.o := o_bound_under_negative_energy hE
  have hrk : 0 ≤ G.rk := by rw [← G.norm_of_eq_step_size u]; unfold finite_strict_complete_distance.is_pow_of_succ; exact ENNReal.toReal_nonneg
  have h_alg_map_nonzero : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have scaled_eval_bound_2 : T.limit_under_at_top_def (b.stab_preserved_under (G.fib u)) n =
      (T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u)) (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u))).toReal := by
    have h0 := rel_finite_and_toReal b hE h_degree_bound_34 le_rfl h_elim_le_n (G.fib u)
    rw [ring_like_structure_on_relation.height_of_zero_is_zero_shift_lift_convexity (b.pure _).1] at h0
    have hz : T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u)) (b.stab_preserved_under (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u) = b.stab_preserved_under (G.fib u) := le_antisymm (T.strict hz) (energy_lower_bound b hE le_rfl _)
    rw [(rel_finite_and_toReal b hE hn hon n_le_e (G.fib u)).2, hY]
  have hXC : step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u) ∈ T.C Unit := energy_in_cone b hn _
  have h_second_3 : step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u) ∈ T.C Unit := energy_in_cone b h_degree_bound_34 _
  have h_in_lattice : step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := energy_in_cone b hn _
  have lambda_in_t : (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.map_preserves _ _ h_in_lattice
  have h_power_le_step : T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u)) ≤ step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u) := shift_bound_energy_bound_and_relation_properties b hE hn hon n_le_e _
  have hYX : step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u) ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u) := monotone_in_n_energy_bound_and_relation_properties b E hon _
  have lattice_steps_map_le : (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u) :=
    (map_le_exponential_sum_lattice_energy b hE hn _ _).trans (monotonicity_of_fiber_count_bounds b n E (G.finitely_many_eventually_all (N + 1) u))
  have map_le_bound : (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ≤ step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u) :=
    (map_le_exponential_sum_lattice_energy b hE h_degree_bound_34 _ _).trans (monotonicity_of_fiber_count_bounds b T.o E (G.finitely_many_eventually_all (N + 1) u))
  have h_map_bound : (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (monotone_in_n_energy_bound_and_relation_properties b E hon _)
  have h_power_map_bound : (T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1)))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) :=
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (shift_bound_energy_bound_and_relation_properties b hE hn hon n_le_e _)
  have mapped_power_bound : (T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1)))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u)) := by
    rw [← ring_like_structure_on_relation.map_commutes_shift_lift_convexity E _ h_in_lattice]
    exact (ring_like_structure_on_relation.strict_mono_iff E lambda_in_t hXC).2 lattice_steps_map_le
  have power_le_power : T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u)) ≤ T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u)) :=
    (ring_like_structure_on_relation.strict_mono_iff E h_second_3 hXC).2 hYX
  have zmod_two := rel_recursive_step b hE hn hon n_le_e G N u
  have zmod_two_2 := rel_ne_top_energy_bound_and_relation_properties b hE hn hon n_le_e (G.S (N + 1))
  have h_applied_lemma := rel_ne_top_energy_bound_and_relation_properties b hE hn hon n_le_e (G.S N)
  rw [zmod_two] at zmod_two_2
  have hg := (ENNReal.add_ne_top.1 zmod_two_2).1
  have gb_result : twisted_rel_value b n E (G.S (N + 1)) - twisted_rel_value b n E (G.S N) =
      (T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)))
        ((step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold twisted_rel_value
    rw [zmod_two, ENNReal.toReal_add hg h_applied_lemma]
    ring
  have parameter_bundle_sections := rel_fibonacci_rank b hE hn hon n_le_e G (N + 1) u
  have coordinate_projection_convergence := rel_fibonacci_rank b hE h_degree_bound_34 le_rfl h_elim_le_n G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (parameter_bundle_sections ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (coordinate_projection_convergence ▸ ENNReal.ofReal_ne_top)
  have real_inequality_convexity := congrArg ENNReal.toReal parameter_bundle_sections
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal h_alg_map_nonzero] at real_inequality_convexity
  have zmod4_eval_ring_hom := congrArg ENNReal.toReal coordinate_projection_convergence
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal h_alg_map_nonzero] at zmod4_eval_ring_hom
  have galois_action_eq : delta_i b n E G (N + 1) u E = E * G.rk -
      (T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) (T.power_2 E n)).toReal := rfl
  have h_galois_dim : delta_i b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) (T.power_2 E T.o)).toReal := rfl
  have compactness_and_coefficient_bounds : T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u)) (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u)) ≤
      T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))
          ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))) +
        T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)))
          ((step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u)) (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u)) :=
          distance_structure_entropy_decomposition_determinant.rel_monotone_left _ (sup_le_sup_left h_power_le_step _) _
      _ = _ := distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties _ _ _
      _ ≤ _ := distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ map_le_bound
  have etale_lifting_2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) compactness_and_coefficient_bounds
  rw [ENNReal.toReal_add h3.1 hg] at etale_lifting_2
  have multiset_summability_identities := T.rel_add h_power_le_step hYX
  rw [rel_scaled_eq_measure b hE hn hon n_le_e _ hE, G.norm_of_eq_step_size] at multiset_summability_identities
  have reduction_coordinate_height_dichotomy := ENNReal.add_ne_top.1 (multiset_summability_identities ▸ ENNReal.ofReal_ne_top)
  have invariant_poly_extension := congrArg ENNReal.toReal multiset_summability_identities
  rw [ENNReal.toReal_add reduction_coordinate_height_dichotomy.1 reduction_coordinate_height_dichotomy.2, ENNReal.toReal_ofReal h_alg_map_nonzero] at invariant_poly_extension
  have measurability_and_witness_data := rel_energy_identity b hE hn hon n_le_e G N u
  have eval_sum_result := ENNReal.add_ne_top.1 (measurability_and_witness_data ▸ ENNReal.ofReal_ne_top)
  have h_remaining_15 := congrArg ENNReal.toReal measurability_and_witness_data
  rw [ENNReal.toReal_add eval_sum_result.1 eval_sum_result.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold finite_strict_complete_distance.is_pow_of_succ; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold finite_strict_complete_distance.is_pow_of_succ; exact ENNReal.toReal_nonneg))] at h_remaining_15
  have stabilizer_lattice_factor := T.rel_add h_power_map_bound h_map_bound
  have h_sub_ne_zero := ENNReal.add_ne_top.1 (stabilizer_lattice_factor ▸ eval_sum_result.1)
  have h_aux_result_3 := congrArg ENNReal.toReal stabilizer_lattice_factor
  rw [ENNReal.toReal_add h_sub_ne_zero.1 h_sub_ne_zero.2] at h_aux_result_3
  have clifford_algebra_representations : T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u)) (T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))) ≤
      T.rel (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u))
          ((step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.fib u))) +
        T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.S (N + 1)))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((step_indicator_diff_orthogonal_pair_lattice_steps b T.o E (G.S (N + 1))).map (row_vector_from_pair ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))) (T.power_2 E (step_indicator_diff_orthogonal_pair_lattice_steps b n E (G.fib u))) :=
          distance_structure_entropy_decomposition_determinant.rel_monotone_left _ (sup_le_sup_left power_le_power _) _
      _ = _ := distance_structure_entropy_decomposition_determinant.rel_sup_right_eq_submodule_relation_properties _ _ _
      _ ≤ _ := distance_structure_entropy_decomposition_determinant.rel_antitone_right_submodule_relation_properties _ _ mapped_power_bound
  have valuation_growth_bound := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, h_sub_ne_zero.2⟩) clifford_algebra_representations
  rw [ENNReal.toReal_add h4.1 h_sub_ne_zero.2] at valuation_growth_bound
  have hsucc := mul_le_mul_of_nonneg_left (G.h_log_cubed_diff N) hE
  rw [scaled_eval_bound_2, gb_result, galois_action_eq, h_galois_dim]
  constructor <;> linarith [hsucc, real_inequality_convexity, zmod4_eval_ring_hom, etale_lifting_2, invariant_poly_extension, valuation_growth_bound, h_aux_result_3, h_remaining_15]

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
