module
public import Proofs.twisted_subspace_growth
import Proofs.sublattice_pairing_rel
import Proofs.submodule_relation_props

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem energy_in_cone (hn : n ∈ T.L Unit) (S : M.Sub ι) : predicate_monotone_in_radius_v2 b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (ring_like_structure_on_relation.pow_mem_closed (T.pointwise_bound Unit hn)) (T.power_in_span _ _ (b.pure S).1.1)

theorem scaling_commutes {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.nat_poly_bound_growth_bound_predicates t (T.nat_poly_bound_growth_bound_predicates s X) = T.nat_poly_bound_growth_bound_predicates s (T.nat_poly_bound_growth_bound_predicates t X) := by
  rw [← ring_like_structure_on_relation.add_apply_2 _ _ hX, ← ring_like_structure_on_relation.add_apply_2 _ _ hX, add_comm]

theorem pow_scaling_inequality {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o) : n.pow ι ≤ T.nat_poly_bound_growth_bound_predicates (-E) (T.o.pow ι) := by
  have h_valuation_eq : T.o ∈ T.C Unit := T.pointwise_bound Unit entropy_decomposition_determinant.drop_distance_truncation.zero_mem_L
  rw [ring_like_structure_on_relation.power_le_exp_ge_two _ h_valuation_eq]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono n_le_e

theorem energy_lower_bound {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.conjugate_tau S ≤ predicate_monotone_in_radius_v2 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_pow_mono hon)) ?_
  have h := ring_like_structure_on_relation.antitone_in_time (show -E ≤ 0 by linarith) hB.1
  rwa [ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity hB.1] at h

theorem energy_relation_not_top {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (predicate_monotone_in_radius_v2 b n E S) (b.conjugate_tau S) ≠ ⊤ := by
  have h := distance_structure_entropy_decomposition_determinant.rel_mono_left_modular_lattice_metric_3 _ (inf_le_right : predicate_monotone_in_radius_v2 b n E S ≤ T.nat_poly_bound_growth_bound_predicates (-E) (b.conjugate_tau S)) (b.conjugate_tau S)
  rw [entropy_decomposition_determinant.drop_distance_truncation.rel_shift_zero (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem inf_scaling_distributes (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    predicate_monotone_in_radius_v2 b n E S ⊓ T.nat_poly_bound_growth_bound_predicates t (n.pow ι) = T.nat_poly_bound_growth_bound_predicates t (predicate_monotone_in_radius_v2 b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.conjugate_tau S ∈ T.C ι := hB.1
  have h_padic_norm_eq : n.pow ι ∈ T.C ι := ring_like_structure_on_relation.pow_mem_closed (T.pointwise_bound Unit hn)
  have h_valuation_eq : T.o.pow ι ∈ T.C ι := ring_like_structure_on_relation.pow_in_class
  have h_sup_le_sup : T.nat_poly_bound_growth_bound_predicates (-E) (b.conjugate_tau S) ∈ T.C ι := T.power_in_span _ _ hBC
  have hnt : T.nat_poly_bound_growth_bound_predicates t (n.pow ι) ≤ T.nat_poly_bound_growth_bound_predicates (-E) (T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) := by
    rw [← scaling_commutes h_valuation_eq]
    exact (ring_like_structure_on_relation.strict_mono_iff t h_padic_norm_eq (T.power_in_span _ _ h_valuation_eq)).2 (pow_scaling_inequality n_le_e)
  have existence_special_eigenvector : T.nat_poly_bound_growth_bound_predicates (-E) (T.nat_poly_bound_growth_bound_predicates t (b.conjugate_tau S)) = T.nat_poly_bound_growth_bound_predicates (-E) (b.conjugate_tau S) ⊓ T.nat_poly_bound_growth_bound_predicates (-E) (T.nat_poly_bound_growth_bound_predicates t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, ring_like_structure_on_relation.inf_shift_lift_convexity _ hBC (T.power_in_span _ _ h_valuation_eq)]
  have hmono : T.nat_poly_bound_growth_bound_predicates (-E) (T.nat_poly_bound_growth_bound_predicates t (b.conjugate_tau S)) ≤ T.nat_poly_bound_growth_bound_predicates (-E) (b.conjugate_tau S) :=
    (ring_like_structure_on_relation.strict_mono_iff (-E) (T.power_in_span _ _ hBC) hBC).2 (T.infl_bound_via t ht _ hBC)
  rw [predicate_monotone_in_radius_v2, ring_like_structure_on_relation.inf_shift_lift_convexity t h_padic_norm_eq h_sup_le_sup, scaling_commutes hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [existence_special_eigenvector]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.infl_bound_via t ht _ h_padic_norm_eq)) (inf_le_right.trans hmono)) inf_le_left

theorem rel_energy_scaled_power (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (predicate_monotone_in_radius_v2 b n E S) (T.nat_poly_bound_growth_bound_predicates t (n.pow ι)) = ENNReal.ofReal (t * finite_strict_complete_distance.theta_log_map S) := by
  have hB := (b.pure S).1
  have hBC : b.conjugate_tau S ∈ T.C ι := hB.1
  have hX : predicate_monotone_in_radius_v2 b n E S ∈ T.C ι := energy_in_cone b hn S
  have hBX : b.conjugate_tau S ≤ predicate_monotone_in_radius_v2 b n E S := energy_lower_bound b hE hon S
  have hfin := energy_relation_not_top b (n := n) (E := E) S
  have fderiv_input : T.nat_poly_bound_growth_bound_predicates t (predicate_monotone_in_radius_v2 b n E S) ≤ predicate_monotone_in_radius_v2 b n E S := T.infl_bound_via t ht _ hX
  have hBt : T.nat_poly_bound_growth_bound_predicates t (b.conjugate_tau S) ≤ b.conjugate_tau S := T.infl_bound_via t ht _ hBC
  have power_shift_le : T.nat_poly_bound_growth_bound_predicates t (b.conjugate_tau S) ≤ T.nat_poly_bound_growth_bound_predicates t (predicate_monotone_in_radius_v2 b n E S) := (ring_like_structure_on_relation.strict_mono_iff t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add power_shift_le fderiv_input
  rw [ring_like_structure_on_relation.rel_scaled_by_t t hX hBC, e1] at e2
  have g_inverse_lipschitz : T.rel (predicate_monotone_in_radius_v2 b n E S) (T.nat_poly_bound_growth_bound_predicates t (n.pow ι)) = T.rel (predicate_monotone_in_radius_v2 b n E S) (T.nat_poly_bound_growth_bound_predicates t (predicate_monotone_in_radius_v2 b n E S)) := by
    apply distance_structure_entropy_decomposition_determinant.rel_meet_congr
    rw [inf_scaling_distributes b hE hn hon n_le_e S ht, inf_eq_right.2 fderiv_input]
  rw [g_inverse_lipschitz, ← (b.pure S).2, ← entropy_decomposition_determinant.drop_distance_truncation.rel_zero_shift hB t]
  rw [add_comm (T.rel (predicate_monotone_in_radius_v2 b n E S) (T.nat_poly_bound_growth_bound_predicates t (predicate_monotone_in_radius_v2 b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

theorem rel_finite_and_toReal (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o)
    (S : M.Sub ι) :
    T.rel (predicate_monotone_in_radius_v2 b n E S) (b.conjugate_tau S) ≠ ⊤ ∧ T.limit_under_at_top_def (b.conjugate_tau S) n = (T.rel (predicate_monotone_in_radius_v2 b n E S) (b.conjugate_tau S)).toReal := by
  refine ⟨energy_relation_not_top b S, ?_⟩
  rw [ring_like_structure_on_relation.limit_equals_meet_under_bound (b.pure S).1 hn n_le_e]
  exact entropy_decomposition_determinant.drop_distance_truncation.of_le_pos_rel (energy_lower_bound b hE hon S)

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
