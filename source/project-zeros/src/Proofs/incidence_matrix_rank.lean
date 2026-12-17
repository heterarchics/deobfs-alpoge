module

public import Proofs.relation_measure_decomposition

@[expose] public section

noncomputable section

namespace spectral_character_approximation.arithmetic_geometry_heights.rank_submodule_and_taylor_bounds

open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_3 Matrix
open scoped ENNReal

variable {A : matroid_structure_entropy_decomposition_determinant_3} {ι J κ : Type} [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq ι] [DecidableEq J]

theorem incidence_matrix_orthogonality (v : J) :
    ite_choice ℤ (fun i : ι => (i, v)) * (ite_choice ℤ (fun i : ι => (i, v)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, v)]
  · by_cases h : i = i' <;> simp [ite_choice, Matrix.transpose_apply, h]
  · intro b _ hb
    simp [ite_choice, Matrix.transpose_apply, hb]
  · simp

theorem determinant_scalar_compatibility (c : ℤ) (t : Matrix κ ι ℤ) : matrix_map_int_to_ring ℚ (c • t) = (c : ℚ) • matrix_map_int_to_ring ℚ t := by
  ext i j
  simp [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply]

theorem rank_int_to_rat_eq_id {μ : Type} (f : μ → ι) : matrix_map_int_to_ring ℚ (ite_choice ℤ f) = ite_choice ℚ f := by
  ext i j
  by_cases h : j = f i <;> simp [matrix_map_int_to_ring, ite_choice, h]

theorem rank_int_to_rat_mul {μ : Type} (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring ℚ (s * t) = matrix_map_int_to_ring ℚ s * matrix_map_int_to_ring ℚ t := by
  ext i j
  simp [matrix_map_int_to_ring, Matrix.mul_apply]

theorem span_map_le_submodule (c : ℤ) (v : J) (T : J → A.M.Sub ι) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T).map (matrix_map_int_to_ring ℚ (c • ite_choice ℤ (fun i : ι => (i, v)))) ≤ T v := by
  rw [determinant_scalar_compatibility, rank_int_to_rat_eq_id, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  rw [matrix_vec_mul_smul, reindex_map_apply_eq_comp]
  exact (T v).1.smul_mem _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hx v)

theorem submodule_map_le_span (v : J) (T : J → A.M.Sub ι) :
    (T v).map (matrix_map_int_to_ring ℚ (ite_choice ℤ (fun i : ι => (i, v)))ᵀ) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [mulVec_apply_x, Finset.sum_eq_single i]
    · simp [matrix_map_int_to_ring, ite_choice, Matrix.transpose_apply, Matrix.map_apply]
    · intro b _ hb
      simp [matrix_map_int_to_ring, ite_choice, Matrix.transpose_apply, Matrix.map_apply, Ne.symm hb]
    · simp
  · have h0 : (fun i => base_tag_true A.M.W (matrix_map_int_to_ring ℚ (ite_choice ℤ (fun i : ι => (i, v)))ᵀ) x (i, j)) = 0 := by
      funext i
      rw [mulVec_apply_x]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [matrix_map_int_to_ring, ite_choice, Matrix.transpose_apply, Matrix.map_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem rank_intersection_bound (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0) (v : J)
    (hQ : Q * P = c • ite_choice ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T).map (matrix_map_int_to_ring ℚ P) ⊓ (T' v).preimage_2 (matrix_map_int_to_ring ℚ Q) ≤ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T').map (matrix_map_int_to_ring ℚ P) := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf] at hy
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy1
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.2 ⟨x, ?_, rfl⟩
  have h2 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hy2
  rw [← tensor_action_mul, ← rank_int_to_rat_mul, hQ, determinant_scalar_compatibility, rank_int_to_rat_eq_id, matrix_vec_mul_smul, reindex_map_apply_eq_comp] at h2
  have cq_ne_zero : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h3 : x ∘ (fun i : ι => (i, v)) ∈ (T' v).1 := by
    have h4 := (T' v).1.smul_mem ((c : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ cq_ne_zero, one_smul] at h4
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    exact h3
  · rw [hoff j hj]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hx j

theorem mem_sup_iff_exists_add_rank_submodule_and_taylor_bounds {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p q : Submodule R N}
    {x : N} : x ∈ p ⊔ q ↔ ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup

theorem submodule_sub_closed {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p : Submodule R N} {x y : N}
    (hx : x ∈ p) (hy : y ∈ p) : x - y ∈ p :=
  p.sub_mem hx hy

theorem rel_monotone_left (T : ring_like_structure_on_relation) {U U' V : T.Sub ι} (h : U ≤ U') : T.rel U V ≤ T.rel U' V := by
  have h1 := distance_structure_entropy_decomposition_determinant.rel_meet_contract _ U' V U
  rwa [inf_eq_right.2 h, inf_comm, T.rel_inf_eq_rel] at h1

theorem rel_antitone_right_submodule_relation_properties (T : ring_like_structure_on_relation) {U V V' : T.Sub ι} (h : V ≤ V') : T.rel U V' ≤ T.rel U V := by
  calc T.rel U V' ≤ T.rel U V + T.rel V V' := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
    _ = T.rel U V := by rw [T.rel_zero_of_le h, add_zero]

theorem matroid_rank_change_bound (ℓ : Nat.Primes) (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0)
    (v : J) (hQ : Q * P = c • ite_choice ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.prime_local_relation_measure ℓ P (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T) ≤ A.prime_local_relation_measure ℓ P (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T') +
      ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (finite_strict_complete_distance.is_pow_of_succ (T v) - finite_strict_complete_distance.is_pow_of_succ (T' v))) := by
  classical
  have h_indep_family_2 : matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T' ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_supr_monotone fun w => by
    by_cases hw : w = v
    · subst hw
      exact hle
    · rw [hoff w hw]
  set theta_shifted_by_characteristic := (A.pl ℓ).T with h_continuous_3
  set X := A.stab_preserved_under ℓ ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T).map (matrix_map_int_to_ring ℚ P)) with hX
  set X' := A.stab_preserved_under ℓ ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T').map (matrix_map_int_to_ring ℚ P)) with hX'
  set sl2_triple_module_conversion := (A.stab_preserved_under ℓ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T)).map P with hB1
  set w_subst := (A.stab_preserved_under ℓ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x T')).map P with h_lift_seq_eq_limit
  set C := A.stab_preserved_under ℓ (T' v) with hC
  set lift_modular := A.stab_preserved_under ℓ (T v) with h_moller_condition
  set D := sl2_triple_module_conversion.map Q ⊔ C with hD
  have h_le_module : sl2_triple_module_conversion ≤ X := A.homomorphism_commutes_with_map ℓ P _
  have h_sub_mono : w_subst ≤ sl2_triple_module_conversion := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono P ((A.stab_preserved_under ℓ).monotone h_indep_family_2)
  have h2 : theta_shifted_by_characteristic.rel (sl2_triple_module_conversion ⊔ X') sl2_triple_module_conversion ≤ theta_shifted_by_characteristic.rel X' w_subst := by
    have e1 : theta_shifted_by_characteristic.rel (sl2_triple_module_conversion ⊔ X') sl2_triple_module_conversion = theta_shifted_by_characteristic.rel X' sl2_triple_module_conversion := by
      have h := theta_shifted_by_characteristic.rel_map (1 : Matrix κ κ ℤ) X' sl2_triple_module_conversion
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection] at h
      rw [sup_comm]
      exact h
    rw [e1]
    exact rel_antitone_right_submodule_relation_properties theta_shifted_by_characteristic h_sub_mono
  have v_le_bound_expr : X ⊓ D.preimage_2 Q ≤ sl2_triple_module_conversion ⊔ X' := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro x hx
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier] at hx
    obtain ⟨x_eq_phi_zero, hxD⟩ := hx
    have x_in_support := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.1 hxD
    rw [hD, matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier] at x_in_support
    obtain ⟨y, hy, z, hz, hyz⟩ := (mem_sup_iff_exists_add_rank_submodule_and_taylor_bounds _).1 x_in_support
    obtain ⟨b, hb, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 hy
    have hxb : x - b ∈ (X ⊓ C.preimage_2 Q).1 := by
      rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier]
      refine ⟨submodule_sub_closed _ x_eq_phi_zero (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 h_le_module hb), ?_⟩
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.2 ?_
      rw [map_sub]
      convert hz using 1
      rw [← hyz]
      abel
    have hXC : X ⊓ C.preimage_2 Q ≤ X' := by
      rw [hX, hC, ← A.image_intersection ℓ Q]
      exact (A.stab_preserved_under ℓ).monotone (rank_intersection_bound P Q hc v hQ T T' hoff)
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_sup_carrier]
    exact (mem_sup_iff_exists_add_rank_submodule_and_taylor_bounds _).2 ⟨b, hb, x - b, matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.1 hXC hxb, by abel⟩
  have le_lift_modular : C ≤ lift_modular := (A.stab_preserved_under ℓ).monotone hle
  have h_x_le_qx : X.map Q ≤ lift_modular := by
    refine (A.homomorphism_commutes_with_map ℓ Q _).trans ?_
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← rank_int_to_rat_mul, hQ]
    exact (A.stab_preserved_under ℓ).monotone (span_map_le_submodule c v T)
  have map_q_le_lift : sl2_triple_module_conversion.map Q ≤ lift_modular := by
    rw [hB1, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hQ]
    exact (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone (span_map_le_submodule c v T))
  have h_lift_modular_mem : lift_modular ∈ theta_shifted_by_characteristic.C ι := (A.approx_dual_basis ℓ (T v)).1.1
  have intro_hypothesis_4 : C ∈ theta_shifted_by_characteristic.C ι := (A.approx_dual_basis ℓ (T' v)).1.1
  have hE : theta_shifted_by_characteristic.power_2 (padicValInt ℓ c) lift_modular ≤ sl2_triple_module_conversion.map Q := by
    rw [← A.cross_rel ℓ lift_modular h_lift_modular_mem c hc]
    have hm : c • (1 : Matrix ι ι ℤ) = Q * (P * (ite_choice ℤ (fun i : ι => (i, v)))ᵀ) := by
      rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, incidence_matrix_orthogonality]
    rw [hm, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono Q (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono P ?_)
    exact (A.homomorphism_commutes_with_map ℓ _ _).trans ((A.stab_preserved_under ℓ).monotone (submodule_map_le_span v T))
  have h3 : theta_shifted_by_characteristic.rel X (sl2_triple_module_conversion ⊔ X') ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (finite_strict_complete_distance.is_pow_of_succ (T v) - finite_strict_complete_distance.is_pow_of_succ (T' v))) := by
    calc theta_shifted_by_characteristic.rel X (sl2_triple_module_conversion ⊔ X') ≤ theta_shifted_by_characteristic.rel X (X ⊓ D.preimage_2 Q) := rel_antitone_right_submodule_relation_properties theta_shifted_by_characteristic v_le_bound_expr
      _ = theta_shifted_by_characteristic.rel X (D.preimage_2 Q) := theta_shifted_by_characteristic.rel_inf_eq_rel X _
      _ = theta_shifted_by_characteristic.rel (X.map Q ⊔ D) D := (theta_shifted_by_characteristic.rel_map Q X D).symm
      _ ≤ theta_shifted_by_characteristic.rel lift_modular D := rel_monotone_left theta_shifted_by_characteristic (sup_le h_x_le_qx (sup_le map_q_le_lift le_lift_modular))
      _ ≤ theta_shifted_by_characteristic.rel lift_modular (C ⊔ theta_shifted_by_characteristic.power_2 (padicValInt ℓ c) lift_modular) :=
          rel_antitone_right_submodule_relation_properties theta_shifted_by_characteristic (by rw [sup_comm, hD]; exact sup_le_sup_right hE C)
      _ ≤ (padicValInt ℓ c : ℝ≥0∞) * theta_shifted_by_characteristic.rel lift_modular (C ⊔ theta_shifted_by_characteristic.power_2 1 lift_modular) := spectral_character_approximation.arithmetic_geometry_heights.relation_bound_by_scaled_unit theta_shifted_by_characteristic intro_hypothesis_4 h_lift_modular_mem le_lift_modular _
      _ = (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (theta_shifted_by_characteristic.rank_in_subset lift_modular - theta_shifted_by_characteristic.rank_in_subset C) := by
          rw [spectral_character_approximation.arithmetic_geometry_heights.relation_equals_volume_difference theta_shifted_by_characteristic (A.approx_dual_basis ℓ (T' v)).1 (A.approx_dual_basis ℓ (T v)).1 le_lift_modular]
      _ = ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (finite_strict_complete_distance.is_pow_of_succ (T v) - finite_strict_complete_distance.is_pow_of_succ (T' v))) := by
          rw [(A.approx_dual_basis ℓ (T v)).2, (A.approx_dual_basis ℓ (T' v)).2, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  show theta_shifted_by_characteristic.rel X sl2_triple_module_conversion ≤ theta_shifted_by_characteristic.rel X' w_subst + _
  calc theta_shifted_by_characteristic.rel X sl2_triple_module_conversion ≤ theta_shifted_by_characteristic.rel X (sl2_triple_module_conversion ⊔ X') + theta_shifted_by_characteristic.rel (sl2_triple_module_conversion ⊔ X') sl2_triple_module_conversion := distance_structure_entropy_decomposition_determinant.rel_triangle_ineq _ _ _ _
    _ ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (finite_strict_complete_distance.is_pow_of_succ (T v) - finite_strict_complete_distance.is_pow_of_succ (T' v))) + theta_shifted_by_characteristic.rel X' w_subst :=
        add_le_add h3 h2
    _ = _ := add_comm _ _

end spectral_character_approximation.arithmetic_geometry_heights.rank_submodule_and_taylor_bounds
