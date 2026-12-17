import Proofs.matrix_submodule_action

open scoped BigOperators ENNReal
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module height_bound_monomial_system

namespace filter_extension_data
variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (ℓ : Nat.Primes) {T' : ring_like_structure_on_relation}
  (h : tensor_extension_data (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽)))

private theorem scalar_map_fixes_standard_lattice (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (E.st.e Unit S).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => c))) = E.st.e Unit S := by
  have hc' : (algebraMap (𝓞 𝔽) 𝔽 c) ≠ 0 := by simpa using hc
  have ht : quotient_alg_hom_cyclotomic_quotient_ring_construction (Matrix.of fun _ _ : Unit => c) = (algebraMap (𝓞 𝔽) 𝔽 c) • (1 : Matrix Unit Unit 𝔽) := by
    ext i j
    simp [quotient_alg_hom_cyclotomic_quotient_ring_construction]
  rw [← matrix_det_basis_change E.b_eq, ← E.st.map, ht, map_smul_identity_eq_self hc']

private theorem scalar_map_le_standard_lattice (c : 𝓞 𝔽) (hc : c ≠ 0) (S : E.B.M.Sub Unit) :
    (A.conjugate_tau ℓ (E.st.e Unit S)).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => c)) ≤ A.conjugate_tau ℓ (E.st.e Unit S) := by
  have key := A.op_commutes_with ℓ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => c)) (E.st.e Unit S)
  rwa [scalar_map_fixes_standard_lattice E c hc S] at key

private theorem inf_with_scaled_module_eq_map (a : 𝓞 𝔽) (ha : a ≠ 0) (S : E.B.M.Sub Unit) :
    A.conjugate_tau ℓ (E.st.e Unit S) ⊓ ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => a)) =
      (A.conjugate_tau ℓ (E.st.e Unit S)).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => a)) := by
  classical
  set T := (A.pl ℓ).T
  set nat_le_mul_class := A.conjugate_tau ℓ (E.st.e Unit S)
  set O := T.o.pow (Unit × Fin (finrank ℚ 𝔽))
  set R := left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => a)
  have hpure := (A.approx_dual_basis ℓ (E.st.e Unit S)).1
  have hC : nat_le_mul_class ∈ T.C _ := hpure.1
  have o_in_class : O ∈ T.C _ := ring_like_structure_on_relation.pow_in_class
  refine le_antisymm ?_ (le_inf (scalar_map_le_standard_lattice E ℓ a ha S) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ hpure.2.1))
  set Y := nat_le_mul_class ⊓ O.map R
  have hY : Y ∈ T.C _ := (T.C _).inf_mem hC (T.map_preserves R O o_in_class)
  set Z := O ⊓ Y.preimage_2 R
  have one_point_weighted_sum_probabilistic_independence_bounds : Z ∈ T.C _ := T.inf_map_2 R O o_in_class Y hY
  have map_eq_target : Z.map R = Y := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_inf_comap_eq]
    exact inf_eq_right.2 inf_le_right
  obtain ⟨a', ha'⟩ : a ∣ (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 𝔽) := by
    have key := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton] at key
    exact Ideal.mem_span_singleton.1 key
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ)
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [q] using hN
  have h_a_ne_zero_3 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero, Nat.cast_eq_zero, Int.natAbs_eq_zero] at ha'
    exact hN ha'
  set R' := left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => a')
  have h_matrix_eq : R' * R = q • (1 : Matrix (Unit × Fin (finrank ℚ 𝔽)) (Unit × Fin (finrank ℚ 𝔽)) ℤ) := by
    have e1 : (Matrix.of fun _ _ : Unit => a') * (Matrix.of fun _ _ : Unit => a) =
        matrix_map_int_to_ring (𝓞 𝔽) (q • (1 : Matrix Unit Unit ℤ)) := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.mul_apply, Matrix.of_apply, Finset.univ_unique, Finset.sum_singleton, matrix_map_int_to_ring,
        Matrix.map_apply, Matrix.smul_apply, Subsingleton.elim i j, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      rw [mul_comm, ← ha']
      exact (Int.cast_natCast _).symm
    show left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω _ * left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω _ = _
    rw [← basis_map_mul, e1, change_ring_block_matrix, scalar_matrix_block_diagonal]
    exact Matrix.ext fun i j => by simp only [matrix_map_int_to_ring, Matrix.map_apply, Int.cast_id]
  have h1 : Z.map (q • 1) = T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ q) Z := A.val_is_valuation ℓ Z one_point_weighted_sum_probabilistic_independence_bounds q hq
  have h2 : nat_le_mul_class ⊓ O.map (q • 1) = T.nat_poly_bound_growth_bound_predicates (padicValInt ℓ q) nat_le_mul_class := by
    rw [A.val_is_valuation ℓ O o_in_class q hq]
    exact hpure.2.2 _ (Nat.cast_nonneg _)
  have h3 : Z.map (q • 1) ≤ nat_le_mul_class ⊓ O.map (q • 1) := by
    rw [← h_matrix_eq, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, map_eq_target]
    exact le_inf ((matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans (scalar_map_le_standard_lattice E ℓ a' h_a_ne_zero_3 S))
      (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_right)
  rw [h1, h2] at h3
  rw [← map_eq_target]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ ((ring_like_structure_on_relation.strict_mono_iff _ one_point_weighted_sum_probabilistic_independence_bounds hC).1 h3)

theorem relation_equals_padic_norm_formula (hs : E.padic_valuation_formula_algebraic_number_theory_minkowski fun _ _ _ => True) (a : 𝓞 𝔽) (S : E.B.M.Sub Unit) (ha : a ≠ 0) :
    T'.rel (E.submodule_transfer_morphism ℓ h Unit S) (h.matrix_submodule_action ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * finite_strict_complete_distance.theta_log_map S) := by
  classical
  have hidx := hs ℓ Unit S a trivial ha
  have e1 : (a • (1 : Matrix Unit Unit (𝓞 𝔽))) = Matrix.of fun _ _ => a := by
    ext i j
    simp
  rw [e1] at hidx
  simp only [matroid_structure_entropy_decomposition_determinant_3.local_relation_at_prime] at hidx
  rw [scalar_map_fixes_standard_lattice E a ha S] at hidx
  have hrel := h.rel (E.submodule_transfer_morphism ℓ h Unit S) (h.matrix_submodule_action ω (Matrix.of fun _ _ : Unit => a) T'.o)
  have base_result_concludes_main_package : h.e Unit (h.matrix_submodule_action ω (Matrix.of fun _ _ : Unit => a) T'.o) =
      ((A.pl ℓ).T.o.pow (Unit × Fin (finrank ℚ 𝔽))).map (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (Matrix.of fun _ _ : Unit => a)) := by
    rw [tensor_extension_data.matrix_submodule_action, OrderIso.apply_symm_apply, h.e_unit_equals_pow]
  rw [E.submodule_transfer_simp, base_result_concludes_main_package, ← (A.pl ℓ).T.rel_inf_eq_rel,
    inf_with_scaled_module_eq_map E ℓ a ha S, hidx, Fintype.card_fin] at hrel
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  rw [show (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / finrank ℚ 𝔽 * finite_strict_complete_distance.theta_log_map S =
      padicValInt ℓ (Algebra.norm ℤ a) * finite_strict_complete_distance.theta_log_map S / finrank ℚ 𝔽 by ring, ENNReal.ofReal_div_of_pos hd,
    ENNReal.ofReal_natCast, ENNReal.eq_div_iff (by exact_mod_cast hd.ne') (ENNReal.natCast_ne_top _)]
  exact hrel

end filter_extension_data
end bounded_height_framework.algebraic_number_theory_minkowski
