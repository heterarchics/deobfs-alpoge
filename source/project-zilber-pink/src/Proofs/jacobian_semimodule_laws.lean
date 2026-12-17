module
public import Proofs.scalar_submodule_action

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace additive_combinatorics_sieve.Field
open entropy_decomposition_determinant

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

namespace jacobian_semimodule_scaling
variable {T : ring_like_structure_on_relation} {ω : Module.Basis D ℤ O} {f : ℕ} {p_ne_o : measure_preserving_embedding_structure T ω f} {B : field_structure_field_valuation_galois T ω f}

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem jacobian_of_power_is_unit (κ : Type) [Fintype κ] : p_ne_o.J κ ((p_ne_o.unit_of_not_dvd_O B).pow κ) = B.u κ := p_ne_o.J_pow_eq_Bu B κ

theorem jacobian_commutes_with_matrix_map (t : Matrix κ ι ℤ) (A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι) :
    p_ne_o.J κ (A.map t) = (p_ne_o.J ι A).map (at_4 ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) := p_ne_o.map_j_ideal t A

theorem jacobian_commutes_with_matrix_preimage (t : Matrix κ ι ℤ) (A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) :
    p_ne_o.J ι (A.preimage_2 t) = (p_ne_o.J κ A).preimage_2 (at_4 ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) := p_ne_o.matrix_sub_bound_2 t A

theorem jacobian_preserves_scaling {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : p_ne_o.J κ A ∈ T.C (κ × D)) (r : ℝ) :
    p_ne_o.J κ (scale_submodule p_ne_o r A) = T.nat_poly_bound_growth_bound_predicates r (p_ne_o.J κ A) := by
  classical
  exact p_ne_o.j_k_involutive_on_range (smul_preserved hA (p_ne_o.J_maps_into_closed A) r)

theorem unit_group_monotonicity (t : Matrix κ ι ℤ) : B.u ι ≤ (B.u κ).preimage_2 (at_4 ω (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)) :=
  matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (B.op (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t))

theorem bot_mem_semimodule : (⊥ : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) ∈ all_germs_degenerate p_ne_o B κ := by
  refine ⟨?_, ?_⟩ <;> rw [p_ne_o.jacobian_preserves_bottom]
  exacts [T.bot_mem' _, field_structure_field_valuation_galois.bot_is_transverse B]

theorem map_mem_semimodule (t : Matrix κ ι ℤ) : ∀ S ∈ all_germs_degenerate p_ne_o B ι, S.map t ∈ all_germs_degenerate p_ne_o B κ := by
  intro S hS
  refine ⟨?_, ?_⟩ <;> rw [jacobian_commutes_with_matrix_map]
  exacts [T.map_preserves _ _ hS.1, field_structure_field_valuation_galois.monotone_predicate_le.graph_is_open B hS.2 (tomain_hypotheses_bundle_automorphic_transfer_framework_2 t)]

theorem inf_mul_mem_semimodule (t : Matrix κ ι ℤ) : ∀ S ∈ all_germs_degenerate p_ne_o B ι, ∀ S' ∈ all_germs_degenerate p_ne_o B κ, S ⊓ S'.preimage_2 t ∈ all_germs_degenerate p_ne_o B ι := by
  intro S hS S' hS'
  refine ⟨?_, ?_⟩ <;> rw [p_ne_o.embedding_preserves_inf, jacobian_commutes_with_matrix_preimage]
  exacts [T.inf_map_2 _ _ hS.1 _ hS'.1, field_structure_field_valuation_galois.monotone_predicate_le.mono B hS.2 inf_le_left]

theorem rel_pow_finite_jacobian_semimodule_scaling (hf : 0 < f) : ∀ A ∈ finite_rel_sublattice p_ne_o B κ,
    p_ne_o.Q.rel A ((p_ne_o.unit_of_not_dvd_O B).pow κ) ≠ ∞ ∧ p_ne_o.Q.rel ((p_ne_o.unit_of_not_dvd_O B).pow κ) A ≠ ∞ := by
  intro A hA
  rw [p_ne_o.q_rel_finite_iff_t_rel_finite hf, p_ne_o.q_rel_finite_iff_t_rel_finite hf, jacobian_of_power_is_unit]
  exact ⟨B.rel_finite_under_B hA.1.2, hA.2⟩

theorem inf_mul_mem_cone (t : Matrix κ ι ℤ) : ∀ A ∈ finite_rel_sublattice p_ne_o B ι, ∀ A' ∈ finite_rel_sublattice p_ne_o B κ, A ⊓ A'.preimage_2 t ∈ finite_rel_sublattice p_ne_o B ι := by
  intro A hA A' hA'
  refine ⟨inf_mul_mem_semimodule t A hA.1 A' hA'.1, ?_⟩
  rw [p_ne_o.embedding_preserves_inf, jacobian_commutes_with_matrix_preimage]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hA.2, ?_⟩) (rel_inf_right_subadditive _ _ _)
  exact ne_top_of_le_ne_top hA'.2 ((rel_mono_left_field_valuation_galois (unit_group_monotonicity t) _).trans (distance_structure_entropy_decomposition_determinant.rel_monotone_under_map _ _ _ _))

theorem map_sup_mem_cone (t : Matrix κ ι ℤ) : ∀ A ∈ finite_rel_sublattice p_ne_o B ι, ∀ A' ∈ finite_rel_sublattice p_ne_o B κ, A.map t ⊔ A' ∈ finite_rel_sublattice p_ne_o B κ := by
  intro A hA A' hA'
  refine ⟨(all_germs_degenerate p_ne_o B κ).sup_mem (map_mem_semimodule t A hA.1) hA'.1, ?_⟩
  rw [p_ne_o.embedding_preserves_sup]
  exact ne_top_of_le_ne_top hA'.2 (rel_anti_right_field_valuation_galois _ le_sup_right)

theorem map_and_mul_mem_cone [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : t * s = 1) :
    (∀ A ∈ finite_rel_sublattice p_ne_o B ι, A.map t ∈ finite_rel_sublattice p_ne_o B κ) ∧ ∀ A ∈ finite_rel_sublattice p_ne_o B ι, A.preimage_2 s ∈ finite_rel_sublattice p_ne_o B κ := by
  refine ⟨fun A hA => ⟨map_mem_semimodule t A hA.1, ?_⟩, fun A hA => ⟨?_, ?_⟩⟩
  · have hle : (p_ne_o.unit_of_not_dvd_O B).pow κ ≤ ((p_ne_o.unit_of_not_dvd_O B).pow ι).map t := by
      calc (p_ne_o.unit_of_not_dvd_O B).pow κ = ((p_ne_o.unit_of_not_dvd_O B).pow κ).map (t * s) := by rw [h, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
        _ = (((p_ne_o.unit_of_not_dvd_O B).pow κ).map s).map t := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp _ _ _).symm
        _ ≤ ((p_ne_o.unit_of_not_dvd_O B).pow ι).map t := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (by
          rw [← (p_ne_o.J ι).le_iff_le, jacobian_commutes_with_matrix_map, jacobian_of_power_is_unit, jacobian_of_power_is_unit]
          exact B.op (tomain_hypotheses_bundle_automorphic_transfer_framework_2 s))
    have h1 := rel_mono_left_field_valuation_galois ((p_ne_o.J κ).monotone hle) (p_ne_o.J κ (A.map t))
    rw [jacobian_of_power_is_unit, jacobian_commutes_with_matrix_map, jacobian_commutes_with_matrix_map, jacobian_of_power_is_unit] at h1
    rw [jacobian_commutes_with_matrix_map]
    exact ne_top_of_le_ne_top hA.2 (h1.trans (distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _))
  · rw [submodule_map_decomposition h]
    exact map_mem_semimodule t _ (inf_mul_mem_semimodule _ A hA.1 ⊥ bot_mem_semimodule)
  · rw [jacobian_commutes_with_matrix_preimage]
    exact ne_top_of_le_ne_top hA.2 ((rel_mono_left_field_valuation_galois (unit_group_monotonicity s) _).trans (distance_structure_entropy_decomposition_determinant.rel_monotone_under_map _ _ _ _))

theorem cone_le_semimodule (κ : Type) [Fintype κ] : finite_rel_sublattice p_ne_o B κ ≤ all_germs_degenerate p_ne_o B κ := fun _ hA => hA.1

theorem scalar_le_id_semimodule (t : ℝ) (ht : 0 ≤ t) : ∀ S ∈ all_germs_degenerate p_ne_o B κ, scale_submodule p_ne_o t S ≤ S := by
  intro S hS
  rw [← (p_ne_o.J κ).le_iff_le, scale_J_commutes hS]
  exact T.infl_bound_via t ht _ hS.1

theorem scalar_sup_distributivity (t φ : ℝ) : ∀ S ∈ all_germs_degenerate p_ne_o B κ, scale_submodule p_ne_o t S ⊔ scale_submodule p_ne_o φ ((p_ne_o.unit_of_not_dvd_O B).pow κ) =
    scale_submodule p_ne_o t (S ⊔ scale_submodule p_ne_o (φ - t) ((p_ne_o.unit_of_not_dvd_O B).pow κ)) := by
  intro S hS
  have ho := pow_in_admissible (p_ne_o := p_ne_o) (B := B) κ
  have hs : S ⊔ scale_submodule p_ne_o (φ - t) ((p_ne_o.unit_of_not_dvd_O B).pow κ) ∈ all_germs_degenerate p_ne_o B κ := (all_germs_degenerate p_ne_o B κ).sup_mem hS (scale_preserves_admissible ho _)
  apply (p_ne_o.J κ).injective
  rw [p_ne_o.embedding_preserves_sup, scale_J_commutes hS, scale_J_commutes ho, scale_J_commutes hs, p_ne_o.embedding_preserves_sup, scale_J_commutes ho, jacobian_of_power_is_unit,
    ring_like_structure_on_relation.sup_shift_lift_convexity _ hS.1 (T.power_in_span _ _ B.u_is_closed), ← ring_like_structure_on_relation.add_apply_2 _ _ B.u_is_closed, add_sub_cancel]

theorem sup_scalar_pow_mem_cone (φ : ℝ) : ∀ S ∈ all_germs_degenerate p_ne_o B κ, S ⊔ scale_submodule p_ne_o φ ((p_ne_o.unit_of_not_dvd_O B).pow κ) ∈ finite_rel_sublattice p_ne_o B κ := by
  intro S hS
  refine ⟨(all_germs_degenerate p_ne_o B κ).sup_mem hS (scale_preserves_admissible (pow_in_admissible κ) _), ?_⟩
  rw [p_ne_o.embedding_preserves_sup, scale_pow_equals_u]
  exact ne_top_of_le_ne_top (rel_not_infinite φ) (rel_anti_right_field_valuation_galois _ le_sup_right)

theorem scalar_sup_additive (r : ℝ) {A A' : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA : A ∈ all_germs_degenerate p_ne_o B κ) (hA' : A' ∈ all_germs_degenerate p_ne_o B κ) :
    scale_submodule p_ne_o r (A ⊔ A') = scale_submodule p_ne_o r A ⊔ scale_submodule p_ne_o r A' := by
  apply (p_ne_o.J κ).injective
  rw [scale_J_commutes ((all_germs_degenerate p_ne_o B κ).sup_mem hA hA'), p_ne_o.embedding_preserves_sup, p_ne_o.embedding_preserves_sup, scale_J_commutes hA, scale_J_commutes hA', ring_like_structure_on_relation.sup_shift_lift_convexity _ hA.1 hA'.1]

theorem scalar_map_commute (r : ℝ) (t : Matrix κ ι ℤ) {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : A ∈ all_germs_degenerate p_ne_o B ι) :
    scale_submodule p_ne_o r (A.map t) = (scale_submodule p_ne_o r A).map t := by
  apply (p_ne_o.J κ).injective
  rw [scale_J_commutes (map_mem_semimodule t A hA), jacobian_commutes_with_matrix_map, jacobian_commutes_with_matrix_map, scale_J_commutes hA, ring_like_structure_on_relation.phi_map_matrix_commutes _ _ hA.1]

theorem scalar_inf_mul_commute (r : ℝ) (t : Matrix κ ι ℤ) {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : A ∈ all_germs_degenerate p_ne_o B ι)
    {A' : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ} (hA' : A' ∈ all_germs_degenerate p_ne_o B κ) :
    scale_submodule p_ne_o r (A ⊓ A'.preimage_2 t) = scale_submodule p_ne_o r A ⊓ (scale_submodule p_ne_o r A').preimage_2 t := by
  apply (p_ne_o.J ι).injective
  rw [scale_J_commutes (inf_mul_mem_semimodule t A hA A' hA'), p_ne_o.embedding_preserves_inf, p_ne_o.embedding_preserves_inf, jacobian_commutes_with_matrix_preimage, jacobian_commutes_with_matrix_preimage, scale_J_commutes hA, scale_J_commutes hA',
    ring_like_structure_on_relation.translate_inf_matrix_action _ _ hA.1 hA'.1]

theorem scalar_bot_eq_bot (r : ℝ) : scale_submodule p_ne_o r (⊥ : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ) = ⊥ := by
  apply (p_ne_o.J κ).injective
  rw [jacobian_preserves_scaling (by rw [p_ne_o.jacobian_preserves_bottom]; exact T.bot_mem' _), p_ne_o.jacobian_preserves_bottom, ring_like_structure_on_relation.shift_preserves_bot]

theorem scalar_mul_commute_jacobian_semimodule_scaling [DecidableEq ι] [DecidableEq κ] (r : ℝ) {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (h : t * s = 1) {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : A ∈ all_germs_degenerate p_ne_o B ι) :
    scale_submodule p_ne_o r (A.preimage_2 s) = (scale_submodule p_ne_o r A).preimage_2 s := by
  rw [submodule_map_decomposition h, submodule_map_decomposition h, scalar_map_commute r t (inf_mul_mem_semimodule _ A hA ⊥ bot_mem_semimodule),
    scalar_inf_mul_commute r _ hA bot_mem_semimodule, scalar_bot_eq_bot]

theorem scaling_commutes_with_subtraction (r : ℝ) {A : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub ι} (hA : A ∈ all_germs_degenerate p_ne_o B ι) {A' : p_ne_o.Q.tomatroid_structure_entropy_decomposition_determinant_4.Sub κ}
    (hA' : A' ∈ all_germs_degenerate p_ne_o B κ) : scale_submodule p_ne_o r (A.sum_submodule A') = (scale_submodule p_ne_o r A).sum_submodule (scale_submodule p_ne_o r A') := by
  classical
  have hC : p_ne_o.J (ι ⊕ κ) (A.sum_submodule A') ∈ T.C ((ι ⊕ κ) × D) := by
    rw [p_ne_o.measure_preserving]
    exact T.map_preserves _ _ (T.sum_submodule_mem_2 _ hA.1 _ hA'.1)
  apply (p_ne_o.J (ι ⊕ κ)).injective
  rw [jacobian_preserves_scaling hC, p_ne_o.measure_preserving, p_ne_o.measure_preserving, scale_J_commutes hA, scale_J_commutes hA',
    ring_like_structure_on_relation.phi_map_matrix_commutes _ _ (T.sum_submodule_mem_2 _ hA.1 _ hA'.1), ring_like_structure_on_relation.translate_preserves_operation _ hA.1 hA'.1]

theorem scaling_additive_composition_jacobian_semimodule_scaling (s t : ℝ) (κ : Type) [Fintype κ] (A : finite_rel_sublattice p_ne_o B κ) :
    shift_conjugated_by_iso p_ne_o B (s + t) κ A = shift_conjugated_by_iso p_ne_o B s κ (shift_conjugated_by_iso p_ne_o B t κ A) := by
  apply Subtype.ext
  rw [neg_scalar_iso_apply, neg_scalar_iso_apply, neg_scalar_iso_apply, neg_add, scalar_action_additive _ _ A.2.1]

theorem scaling_preserves_relation_jacobian_semimodule_scaling (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (A A' : finite_rel_sublattice p_ne_o B κ) :
    p_ne_o.Q.rel (shift_conjugated_by_iso p_ne_o B s κ A).1 (shift_conjugated_by_iso p_ne_o B s κ A').1 = p_ne_o.Q.rel A.1 A'.1 := by
  rw [neg_scalar_iso_apply, neg_scalar_iso_apply, p_ne_o.rel_scaled_via_approx hf, p_ne_o.rel_scaled_via_approx hf, scale_J_commutes A.2.1, scale_J_commutes A'.2.1,
    ring_like_structure_on_relation.rel_scaled_by_t _ A.2.1.1 A'.2.1.1]

theorem scaling_pow_bound_and_relation_value (hf : 0 < f) (s : ℝ) (κ : Type) [Fintype κ] (hs : 0 ≤ s) :
    (p_ne_o.unit_of_not_dvd_O B).pow κ ≤ (shift_conjugated_by_iso p_ne_o B s κ ⟨_, pow_in_finite_rel κ⟩).1 ∧
    p_ne_o.Q.rel (shift_conjugated_by_iso p_ne_o B s κ ⟨_, pow_in_finite_rel κ⟩).1 ((p_ne_o.unit_of_not_dvd_O B).pow κ) = ENNReal.ofReal (s * Fintype.card κ) := by
  rw [neg_scalar_iso_apply]
  have hm : T.nat_poly_bound_growth_bound_predicates (-s) (B.u κ) ∈ T.C (κ × D) := T.power_in_span _ _ B.u_is_closed
  have e : B.u κ = T.nat_poly_bound_growth_bound_predicates s (T.nat_poly_bound_growth_bound_predicates (-s) (B.u κ)) := by
    rw [← ring_like_structure_on_relation.add_apply_2 _ _ B.u_is_closed, add_neg_cancel, ring_like_structure_on_relation.shift_zero_eq_id_shift_lift_convexity B.u_is_closed]
  refine ⟨?_, ?_⟩
  · rw [← (p_ne_o.J κ).le_iff_le, scale_pow_equals_u, jacobian_of_power_is_unit]
    calc B.u κ = T.nat_poly_bound_growth_bound_predicates s (T.nat_poly_bound_growth_bound_predicates (-s) (B.u κ)) := e
      _ ≤ T.nat_poly_bound_growth_bound_predicates (-s) (B.u κ) := T.infl_bound_via s hs _ hm
  · rw [p_ne_o.rel_scaled_via_approx hf, scale_pow_equals_u, jacobian_of_power_is_unit]
    have e2 : T.rel (T.nat_poly_bound_growth_bound_predicates (-s) (B.u κ)) (B.u κ) = T.rel (B.u κ) (T.nat_poly_bound_growth_bound_predicates s (B.u κ)) := by
      rw [← ring_like_structure_on_relation.rel_scaled_by_t s hm B.u_is_closed, ← e]
    rw [e2, (B.pure κ).rel_scaled_by_t hs, B.rk]
    have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
    rw [show s * ((f : ℝ) * (Fintype.card κ : ℝ)) = (f : ℝ) * (s * Fintype.card κ) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ← mul_assoc,
      ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

end jacobian_semimodule_scaling

end additive_combinatorics_sieve.Field
