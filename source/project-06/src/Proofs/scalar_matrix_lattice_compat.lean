import Proofs.scalar_extension_lattices
import Proofs.matrix_map_lattice_preservation
import Proofs.submodule_relation_laws
import Proofs.submodule_lattice_basic
import Proofs.modular_lattice_metric

open scoped ENNReal
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] [DecidableEq ι]

private theorem left_mul_matrix_identity (b : Basis n R S) (c : S) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, h, Matrix.one_apply]

private theorem left_mul_matrix_multiplicative [Fintype ι] (b : Basis n R S) (c c' : S) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (c • (1 : Matrix ι ι S)) * left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (c' • (1 : Matrix ι ι S)) =
      left_mul_matrix_block_algebraic_number_theory_minkowski_2 b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [left_mul_matrix_identity, left_mul_matrix_identity, left_mul_matrix_identity, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem left_mul_matrix_algebra_map [Fintype ι] (b : Basis n R S) (r : R) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [left_mul_matrix_identity, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 = i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem repr_int_basis_compat (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽) (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem scalar_matrix_reduction_compat [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) = left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (matrix_map_algebra_map_algebraic_number_theory_minkowski_2 t) := by
  ext k i
  simp only [matrix_map_int_to_ring, left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_algebra_map_algebraic_number_theory_minkowski_2, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, repr_int_basis_compat ω b hb]

end Cast

private theorem scalar_identity_reduction {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    matrix_map_algebra_map_algebraic_number_theory_minkowski_2 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [matrix_map_algebra_map_algebraic_number_theory_minkowski_2, h]

private theorem map_scalar_identity {ι : Type} [DecidableEq ι] (q : ℤ) :
    matrix_map_int_to_ring ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [matrix_map_int_to_ring, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : adelic_structure} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem lattice_decomposition_scalar {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.map_stab ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.map_stab ℓ S).reindex_T (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.index_map_matrix ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [map_scalar_identity, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one, top_inf_eq,
    entropy_decomposition_determinant.adelic_structure.matrix_sub_top_eq_pow] at h

private theorem adjoint_matrix_index_relation {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1) (S : A.M.Sub κ)
    (ht : S.map (matrix_map_int_to_ring ℚ t) = S) (hs : S.map (matrix_map_int_to_ring ℚ s) = S) :
    A.local_relation_at_prime ℓ t S = (A.pl ℓ).T.rel (A.map_stab ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have fderiv_input : (A.map_stab ℓ S).map t ≤ A.map_stab ℓ S := (A.op_commutes_with ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.map_stab ℓ S).map s ≤ A.map_stab ℓ S := (A.op_commutes_with ℓ s S).trans_eq (by rw [hs])
  have h_subset_orbit : A.map_stab ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.approx_dual_basis ℓ S).1).2.1
  have third_component_4 : (A.map_stab ℓ S).map t = A.map_stab ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf fderiv_input (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono t h_subset_orbit)) ?_
    have hc : (A.map_stab ℓ S).reindex_T t ≤ (A.map_stab ℓ S).reindex_T (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap]
      exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono t (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_le_iff_le_comap.1 hXs)
    have opaque_X_property_from_group_data : (A.pl ℓ).T.o.pow κ ⊓ (A.map_stab ℓ S).reindex_T t ≤ A.map_stab ℓ S :=
      (inf_le_inf_left _ hc).trans (lattice_decomposition_scalar ℓ hq S).ge
    rw [inf_comm, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_inf_comap]
    exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono t opaque_X_property_from_group_data
  rw [entropy_decomposition_determinant.adelic_structure.local_relation_at_prime, ht]
  refine ultrafilter_limit_completeness.rel_eq_of_inf_eq (A.pl ℓ).T.todistance_structure_entropy_decomposition_determinant ?_
  rw [inf_eq_right.2 fderiv_input, third_component_4]

private theorem adjoint_matrix_index_sum {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (height_one_spectrum_of_maximal : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (matrix_map_int_to_ring ℚ t) = S) :
    A.local_relation_at_prime ℓ s S + A.local_relation_at_prime ℓ t S = ENNReal.ofReal (padicValInt ℓ q * finite_strict_complete_distance.log_cubed_bound S) := by
  have existence_of_differentiable_determinant_function : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ s) ⊥ ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ s) (matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ t) ⊥) :=
          matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_mono _ bot_le
      _ = matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (matrix_map_int_to_ring ℚ (t * s)) ⊥ := by
          rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_comap]
          congr 1
          ext i j
          simp [matrix_map_int_to_ring, Matrix.mul_apply]
      _ = ⊥ := by
        rw [height_one_spectrum_of_maximal, map_scalar_identity, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_comap_smul_matrix_eq (Int.cast_ne_zero.2 hq).isUnit, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_one]
  have h := entropy_decomposition_determinant.adelic_structure.valuation_subadditivity_submodule_elimination_and_entropy ℓ s t S
  have h_zero_locus_prop : entropy_decomposition_determinant.adelic_structure.mapped_sub t S = S := ht
  have house_one_le_one_house_function_and_theta_polynomials : A.local_relation_at_prime ℓ (1 : Matrix κ κ ℤ) S = 0 := entropy_decomposition_determinant.adelic_structure.valuation_of_inverse_zero ℓ (Matrix.mul_one 1) S
  have h_mapped_sub : entropy_decomposition_determinant.adelic_structure.mapped_sub (1 : Matrix κ κ ℤ) S = S := by
    show S.map (matrix_map_int_to_ring ℚ 1) = S
    rw [matrix_map_int_to_ring, Matrix.map_one _ Int.cast_zero Int.cast_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  have hk : entropy_decomposition_determinant.adelic_structure.psi_bot_comap s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [existence_of_differentiable_determinant_function, inf_bot_eq]
  rw [h_zero_locus_prop, hk, entropy_decomposition_determinant.adelic_structure.lattice_map_bot_is_bot, (A.pl ℓ).T.rel_eq_zero_of_le_modular_lattice_metric bot_le, add_zero, hst,
    entropy_decomposition_determinant.adelic_structure.smith_normal_form_scalar_mul ℓ hq, house_one_le_one_house_function_and_theta_polynomials, zero_add, h_mapped_sub] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [valued_lattice L]

private theorem monotone_decomposition_lipschitz {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * valued_lattice.join_meet_val_diff x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * valued_lattice.join_meet_val_diff x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [valued_lattice.join_meet_val_diff]
    linarith
  have h₂ : F y - F x ≤ c * valued_lattice.join_meet_val_diff x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [valued_lattice.join_meet_val_diff]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem lipschitz_extension_to_linear {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (boolean_component_weight : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * valued_lattice.join_meet_val_diff x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ valued_lattice.join_meet_val_diff x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ valued_lattice.join_meet_val_diff x y := (valued_lattice.abs_val_diff_le_dist_modular_lattice_metric_2 y x).trans_eq (valued_lattice.dist_comm_modular_lattice_metric_2 y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg boolean_component_weight])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := valued_lattice.symmetric_rel_nonneg x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ boolean_component_weight]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem main_result_word_condition_weakening : word_condition_weakening := by
  intro feasible_set_def hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with h_def_q
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [h_def_q] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [h_def_q] using h
  obtain ⟨a', ha'⟩ := hdvd
  have h_a_ne_zero : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have boolean_component_weight : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by simp [h_def_q, padicValInt, Int.natAbs_abs]
  set t := left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with h_t_def_2
  set s := left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with h_s_def
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [h_s_def, h_t_def_2, left_mul_matrix_multiplicative, mul_comm, ← ha', hqc, left_mul_matrix_algebra_map]
  have height_one_spectrum_of_maximal : t * s = q • 1 := by
    rw [h_s_def, h_t_def_2, left_mul_matrix_multiplicative, ← ha', hqc, left_mul_matrix_algebra_map]
  have h_weyl_norm : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [scalar_matrix_reduction_compat ω E.b E.b_eq, scalar_identity_reduction, ← E.st.map, matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_map_smul_matrix_eq hc'.isUnit,
      matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.local_relation_at_prime ℓ s (E.st.e ι S) + A.local_relation_at_prime ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * finite_strict_complete_distance.log_cubed_bound S) := by
    intro S
    rw [adjoint_matrix_index_sum ℓ hq hst height_one_spectrum_of_maximal _ (h_weyl_norm a ha S), E.st.log_cubed_bound, hd, mul_assoc]
  have h_measure_ne_top : ∀ S : E.B.M.Sub ι, A.local_relation_at_prime ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have prime_measure_finite : ∀ S : E.B.M.Sub ι, A.local_relation_at_prime ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matrix_map_int_to_ring ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matrix_map_int_to_ring ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.local_relation_at_prime ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [adjoint_matrix_index_relation ℓ hq hwu _ (hu S) (hw' S), adjoint_matrix_index_relation ℓ hq hwu _ (hu S') (hw' S')]
    exact ultrafilter_limit_completeness.rel_mono_left_modular_lattice_metric_2 _ ((A.map_stab ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have h_mono_apply := hmono hst (h_weyl_norm a ha) (h_weyl_norm a' h_a_ne_zero)
  have height_mono_apply := hmono height_one_spectrum_of_maximal (h_weyl_norm a' h_a_ne_zero) (h_weyl_norm a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.local_relation_at_prime ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.local_relation_at_prime ℓ s (E.st.e ι S)).toReal with hG
  have h_measurable : Monotone F := fun S S' h => ENNReal.toReal_mono (h_measure_ne_top S') (h_mono_apply h)
  have measurable_g : Monotone G := fun S S' h => ENNReal.toReal_mono (prime_measure_finite S') (height_mono_apply h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (prime_measure_finite S) (h_measure_ne_top S), ENNReal.toReal_ofReal (mul_nonneg hc (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S))] at h
    rw [finite_strict_complete_distance.val_unfold, ← h, hF, hG]
    ring
  have hlip := monotone_decomposition_lipschitz h_measurable measurable_g hFG
  have h_intro_54 : ∀ S', E.B.sub_module_closure_inductive S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule S')),
      finite_strict_complete_distance.val_unfold]
  have key := lipschitz_extension_to_linear hc (Nat.cast_nonneg _) hlip _ h_intro_54 (fun S ε hε => (feasible_set_def A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (h_measure_ne_top S)]
  change ENNReal.ofReal (F S) = _
  rw [key, finite_strict_complete_distance.val_unfold]

end bounded_height_framework.algebraic_number_theory_minkowski
