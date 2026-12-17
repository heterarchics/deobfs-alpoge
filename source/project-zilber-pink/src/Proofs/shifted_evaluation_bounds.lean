module
public import Proofs.binomial_lattice_energy
public import Proofs.lattice_monotone_thickening
public import Proofs.padic_binomial_bound
import Proofs.submodule_relation_lattice
import Proofs.sublattice_pairing_rel
import Proofs.indicator_matrix_lattice

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pow_eval_le_eval_shifted {T : ring_like_structure_on_relation} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).preimage_2 (power_matrix_exponential_sum_lattice_energy v P J N) ≤ U.preimage_2 (row_vector_from_pair ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x]
  convert hx j using 1
  funext _
  simp [mulVec_apply_x, row_vector_from_pair, power_matrix_exponential_sum_lattice_energy]

theorem le_of_forall_shifted_le_pow_eval {T : ring_like_structure_on_relation} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.preimage_2 (row_vector_from_pair ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).preimage_2 (power_matrix_exponential_sum_lattice_energy v P J N) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro x hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow]
  intro j
  have hj := (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (h j)) hx
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x] at hj
  convert hj using 1
  funext _
  simp [mulVec_apply_x, row_vector_from_pair, power_matrix_exponential_sum_lattice_energy]

theorem rel_inf_le_sum_rel {T : ring_like_structure_on_relation} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.rel_inf_eq_rel A ⊤, inf_top_eq, entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_self_zero_ultrafilter_limit_completeness]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_triangle_ineq _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.rel_inf_eq_rel]
          · have h := entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_meet_contract _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem rel_map_triangle_inequality {T : ring_like_structure_on_relation} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (h_step_infimum_3 : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.nat_poly_bound_growth_bound_predicates s n).preimage_2 e) :
    T.rel (Γ.map e) (T.nat_poly_bound_growth_bound_predicates s n) + T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 e) ≤ T.rel (Γ.map e) (T.nat_poly_bound_growth_bound_predicates (2 * s) n) := by
  have cost_bound_scaled : n ∈ T.C Unit := T.pointwise_bound Unit hn
  have hle : T.nat_poly_bound_growth_bound_predicates (2 * s) n ≤ T.nat_poly_bound_growth_bound_predicates s n := ring_like_structure_on_relation.antitone_in_time (by linarith) cost_bound_scaled
  have bound_add_diophantine_approximation_bounds_7 := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.nat_poly_bound_growth_bound_predicates s n) (C := Γ.map e ⊓ T.nat_poly_bound_growth_bound_predicates (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have matrix_right_inverse : T.rel (Γ.map e ⊓ T.nat_poly_bound_growth_bound_predicates s n) (Γ.map e ⊓ T.nat_poly_bound_growth_bound_predicates (2 * s) n) =
      T.rel (Γ.map e ⊓ T.nat_poly_bound_growth_bound_predicates s n) (T.nat_poly_bound_growth_bound_predicates (2 * s) n) := by
    rw [← T.rel_inf_eq_rel (Γ.map e ⊓ T.nat_poly_bound_growth_bound_predicates s n) (T.nat_poly_bound_growth_bound_predicates (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.rel_inf_eq_rel, T.rel_inf_eq_rel, matrix_right_inverse] at bound_add_diophantine_approximation_bounds_7
  rw [bound_add_diophantine_approximation_bounds_7, ← entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_map_commutation]
  gcongr
  exact entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_mono_left_modular_lattice_metric_3 _ (le_inf (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono e h_step_infimum_3) (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 he)) _

theorem sum_differences_bounded_by_s_times_degree {P : ℕ} (hP : P.Prime) (h_extra_24 : T.scalar_map_padic_val_property P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (n_le_e : n ≤ T.nat_poly_bound_growth_bound_predicates (-E) T.o) (G : growth_data_exponential_sum_lattice_energy M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (p_pow_j_factorial P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (delta_i b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - delta_i b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (p_pow_j_factorial P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have cost_bound_scaled : n ∈ T.C Unit := T.pointwise_bound Unit hn
  have h_pow_mem : n.pow (Fin J) ∈ T.C (Fin J) := ring_like_structure_on_relation.pow_mem_closed cost_bound_scaled
  have h_pow_in_t : n.pow (Fin J) ∈ T.L (Fin J) := ring_like_structure_on_relation.pow_mem_lattice hn
  set Γ := predicate_monotone_in_radius_v2 b n E (G.S (k + J)) with h_gamma_def
  have hΓ : Γ ∈ T.C (Fin (k + J)) := energy_in_cone b hn _
  have h_house_bound_7 : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := power_matrix_exponential_sum_lattice_energy v P J J with h_eval_3
  set sign_matching_condition := remainder_matrix (arithmetic_polynomial v P J) J (k + J) with h_sign_matching
  have h_eval_eq_17 : power_matrix_exponential_sum_lattice_energy v P J (k + J) = V * sign_matching_condition := evaluation_multiplicative_exponential_sum_lattice_energy v P J k
  set Ps := T.nat_poly_bound_growth_bound_predicates s (n.pow (Fin J)) with ps_def_eq
  set lie_adjoint_and_bilinear_forms := T.nat_poly_bound_growth_bound_predicates (2 * s) (n.pow (Fin J)) with h_lie_adjoint_def
  have h_power_in_span_2 : Ps ∈ T.C (Fin J) := T.power_in_span _ _ h_pow_mem
  have h_in_span_3 : lie_adjoint_and_bilinear_forms ∈ T.C (Fin J) := T.power_in_span _ _ h_pow_mem
  have boolean_weight_sum : Ps = (T.nat_poly_bound_growth_bound_predicates s n).pow (Fin J) := ring_like_structure_on_relation.power_le_exp_ge_two s cost_bound_scaled
  have two_pow_le_bound : lie_adjoint_and_bilinear_forms = (T.nat_poly_bound_growth_bound_predicates (2 * s) n).pow (Fin J) := ring_like_structure_on_relation.power_le_exp_ge_two (2 * s) cost_bound_scaled
  set Γ' := Γ ⊓ Ps.preimage_2 (power_matrix_exponential_sum_lattice_energy v P J (k + J)) with h_gamma_def_3
  set R := Γ.map sign_matching_condition with r_def
  have hR : R ∈ T.C (Fin J) := T.map_preserves sign_matching_condition Γ hΓ
  have h_integrally_closed : R ≤ n.pow (Fin J) := (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono sign_matching_condition h_house_bound_7).trans (matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps sign_matching_condition n)
  set B := n.pow (Fin J) ⊓ Ps.preimage_2 V with b_def
  have hB : B ∈ T.C (Fin J) := T.inf_map_2 V _ h_pow_mem Ps h_power_in_span_2
  have h_subalgebra_le : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have h_le_inf : Ps ≤ B := le_inf (T.infl_bound_via s hs _ h_pow_mem)
    (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.1 (by rw [boolean_weight_sum]; exact matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (entropy_decomposition_determinant.drop_distance_truncation.rel_C_L_finite h_pow_mem (ring_like_structure_on_relation.eval_of_le_member_in_le s h_pow_in_t)) ?_
    exact entropy_decomposition_determinant.ultrafilter_limit_completeness.equivalence_preserves_inequality _ inf_le_right h_le_inf
  set X := (R ⊓ B) ⊓ lie_adjoint_and_bilinear_forms.preimage_2 V with h_ratio_quantity_eq
  have hXC : X ∈ T.C (Fin J) := T.inf_map_2 V _ h_subalgebra_le lie_adjoint_and_bilinear_forms h_in_span_3
  have x_le_ps : X ≤ Ps := by
    obtain ⟨L, hL⟩ := left_inverse_modular_matrix v hP.pos J
    have hc : ((p_pow_j_factorial P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((p_pow_j_factorial P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ lie_adjoint_and_bilinear_forms := by
      rw [← hL, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
      refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono L (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.2 inf_le_right)).trans ?_
      rw [two_pow_le_bound]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.pow_map_le_pow_interval_module_maps L _
    rw [h_extra_24 X hXC _ hc] at h1
    have boolean_component_weight : padicValInt P ((p_pow_j_factorial P J : ℕ) : ℤ) = padicValNat P (p_pow_j_factorial P J) :=
      padicValInt.of_nat
    rw [boolean_component_weight] at h1
    have e2 : lie_adjoint_and_bilinear_forms = T.nat_poly_bound_growth_bound_predicates (padicValNat P (p_pow_j_factorial P J) : ℝ)
        (T.nat_poly_bound_growth_bound_predicates (2 * s - padicValNat P (p_pow_j_factorial P J)) (n.pow (Fin J))) := by
      rw [h_lie_adjoint_def, ← ring_like_structure_on_relation.add_apply_2 _ _ h_pow_mem]
      congr 1
      ring
    rw [e2, ring_like_structure_on_relation.strict_mono_iff _ hXC (T.power_in_span _ _ h_pow_mem)] at h1
    exact h1.trans (ring_like_structure_on_relation.antitone_in_time (by linarith) h_pow_mem)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => row_vector_from_pair ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with eval_eq_2
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j)) := by
    have is_unit_preserved_under_ring_map : Γ'.map sign_matching_condition = R ⊓ B := by
      rw [h_gamma_def_3, h_eval_eq_17, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq, b_def, ← inf_assoc, inf_eq_left.2 h_integrally_closed]
    have power_eq_reindex : T.nat_poly_bound_growth_bound_predicates s B = Ps ⊓ lie_adjoint_and_bilinear_forms.preimage_2 V := by
      rw [b_def, ring_like_structure_on_relation.translate_inf_matrix_action s V h_pow_mem h_power_in_span_2, ps_def_eq, h_lie_adjoint_def, ← ring_like_structure_on_relation.add_apply_2 _ _ h_pow_mem, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.nat_poly_bound_growth_bound_predicates s (n.pow (Fin J))) := by rw [inf_eq_left.2 h_integrally_closed]
      _ ≤ T.rel (R ⊓ B) (T.nat_poly_bound_growth_bound_predicates s B) := rel_monotone_in_second_arg hR hB h_pow_mem inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (lie_adjoint_and_bilinear_forms.preimage_2 V) := by
          refine entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_meet_congr _ ?_
          rw [power_eq_reindex]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf x_le_ps inf_le_right))
      _ = T.rel Γ' ((lie_adjoint_and_bilinear_forms.preimage_2 V).preimage_2 sign_matching_condition) := by rw [← is_unit_preserved_under_ring_map, entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_map_commutation]
      _ = T.rel Γ' (lie_adjoint_and_bilinear_forms.preimage_2 (power_matrix_exponential_sum_lattice_energy v P J (k + J))) := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, h_eval_eq_17]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j)) := by
          refine entropy_decomposition_determinant.ultrafilter_limit_completeness.rel_antitone_right_submodule_relation_properties _ _ ?_
          rw [two_pow_le_bound]
          exact le_of_forall_shifted_le_pow_eval _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j)) := rel_inf_le_sum_rel _ _ _
  have reduce_polynomial_identity_to_S : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.nat_poly_bound_growth_bound_predicates s n) + T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.nat_poly_bound_growth_bound_predicates (2 * s) n) := fun j =>
    rel_map_triangle_inequality hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [boolean_weight_sum]; exact pow_eval_le_eval_shifted _ v P J (k + J) j))
  have rel_ne_top : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.nat_poly_bound_growth_bound_predicates t n) ≠ ⊤ := fun j t =>
    entropy_decomposition_determinant.drop_distance_truncation.rel_C_L_finite (T.map_preserves _ _ hΓ) (ring_like_structure_on_relation.eval_of_le_member_in_le t hn)
  have finite_dim_alg_closure : ∀ j : Fin J, T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (rel_ne_top j (2 * s)) (le_trans le_add_self (reduce_polynomial_identity_to_S j))
  have finrank_eq_3 : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.nat_poly_bound_growth_bound_predicates s n)).toReal +
      (T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.nat_poly_bound_growth_bound_predicates (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (rel_ne_top j s) (finite_dim_alg_closure j)]
    exact ENNReal.toReal_mono (rel_ne_top j _) (reduce_polynomial_identity_to_S j)
  have h_sum_eq_5 : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => finite_dim_alg_closure j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => finite_dim_alg_closure j)) hsum
  have lin_diff_eq := lower_bound_exponential_sum_lattice_energy b hE hn hon n_le_e G v hP.pos J k hs
  have existence_special_eigenvector : ∀ j : Fin J, delta_i b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - delta_i b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j))).toReal := by
    intro j
    have h := finrank_eq_3 j
    simp only [delta_i, lam]
    rw [← h_gamma_def]
    change _ - (T.rel (Γ.map (ev j)) (T.nat_poly_bound_growth_bound_predicates (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.nat_poly_bound_growth_bound_predicates s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (delta_i b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - delta_i b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j))).toReal) := Finset.sum_le_sum fun j _ => existence_special_eigenvector j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.nat_poly_bound_growth_bound_predicates (2 * s) n).preimage_2 (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := lin_diff_eq
        nlinarith

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
