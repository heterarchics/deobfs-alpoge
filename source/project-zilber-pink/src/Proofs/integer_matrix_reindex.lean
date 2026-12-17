import Proofs.scalar_extension_lattices

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

namespace integer_matrix_map_reindex

private theorem map_matrix_mul_is_mul (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem rank_one_eq_one (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matrix_map_int_to_ring R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem change_ring_map_index (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matrix_map_int_to_ring R (ite_choice ℤ f) = ite_choice R f :=
  diagonal_matrix_map (Int.castRingHom R) f

private theorem integer_matrix_map_transpose_reindex (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matrix_map_int_to_ring R (Matrix.transpose (ite_choice ℤ f)) = Matrix.transpose (ite_choice R f) := by
  show (Matrix.transpose (ite_choice ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (change_ring_map_index R f)

private theorem reindex_matrix_mul_symm (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β] (e : α ≃ β) :
    ite_choice R e.symm * ite_choice R e = 1 := by
  rw [diagonal_matrix_mul, e.self_comp_symm, diagonal_matrix_id]

private theorem reindex_equiv_mul_inverse_self (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α] (e : α ≃ β) :
    ite_choice R e * ite_choice R e.symm = 1 := by
  rw [diagonal_matrix_mul, e.symm_comp_self, diagonal_matrix_id]

private theorem red_commutes_with_matrix_map_integer_matrix_map_reindex_2 (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (height_one_spectrum_of_maximal : t * s = 1) (X : A.M.Sub ι) :
    A.red P (X.map (matrix_map_int_to_ring ℚ t)) = (A.red P X).map (matrix_map_int_to_ring _ t) := by
  refine le_antisymm ?_ (A.image_map_matrix_compatibility P t X).1
  have h := (A.image_map_matrix_compatibility P s (X.map (matrix_map_int_to_ring ℚ t))).1
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_matrix_mul_is_mul, hst, rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self] at h
  calc A.red P (X.map (matrix_map_int_to_ring ℚ t))
      = ((A.red P (X.map (matrix_map_int_to_ring ℚ t))).map (matrix_map_int_to_ring _ s)).map (matrix_map_int_to_ring _ t) := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← map_matrix_mul_is_mul, height_one_spectrum_of_maximal, rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ (A.red P X).map (matrix_map_int_to_ring _ t) := matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h

private theorem red_commutes_with_reindex (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.preimage_2 (ite_choice ℚ e)) = (A.red P Z).preimage_2 (ite_choice _ e) := by
  classical
  rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (reindex_matrix_mul_symm ℚ e) (reindex_equiv_mul_inverse_self ℚ e),
    ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (reindex_matrix_mul_symm _ e) (reindex_equiv_mul_inverse_self _ e), ← change_ring_map_index,
    red_commutes_with_matrix_map_integer_matrix_map_reindex_2 A P (reindex_equiv_mul_inverse_self ℤ e) (reindex_matrix_mul_symm ℤ e), change_ring_map_index]

private theorem index_map_commutes_with {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (ite_choice S f) = ite_choice R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, ite_choice]
    · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, ite_choice, h', Ne.symm h']
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, ite_choice, h]

private theorem dual_map_eval_formula {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (algebraic_closure_zmod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : multiplicative_action_instance W (embedding_matrix ω π ι) x i = ∑ j, π.lift_zmod_equidistribution_approximation (ω j) • x (i, j) := by
  classical
  rw [mulVec_apply_x, Fintype.sum_prod_type]
  simp [embedding_matrix, ite_smul]

private theorem basis_expansion_via_pairing {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : algebraic_closure_zmod π.1) * π.lift_zmod_equidistribution_approximation (ω a) = π.lift_zmod_equidistribution_approximation y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem pair_scalar_identity_action {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    embedding_matrix ω π κ * matrix_map_int_to_ring (algebraic_closure_zmod π.1) (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) = t.map π.lift_zmod_equidistribution_approximation * embedding_matrix ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [embedding_matrix, left_mul_matrix_block_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← basis_expansion_via_pairing ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem matrix_det_basis_change {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : left_mul_matrix_block_algebraic_number_theory_minkowski_2 E.b (quotient_alg_hom_cyclotomic_quotient_ring_construction t) = matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, quotient_alg_hom_cyclotomic_quotient_ring_construction, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem transpose_pairing_reindex_eval {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W] {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    multiplicative_action_instance W (Matrix.transpose (ite_choice R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [mulVec_apply_x]
  by_cases h : j' = j
  · subst h; simp [ite_choice, Matrix.transpose_apply]
  · simp [ite_choice, Matrix.transpose_apply, h]

private theorem red_commutes_with_sigma_map (A : matroid_structure_entropy_decomposition_determinant_3) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J] (U : A.M.Sub ι) :
    A.red P (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => U) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j => ?_
    have hU : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => U).map (ite_choice ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [reindex_map_apply_eq_comp]
      exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hy j
    have hle : (A.red P (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => U)).map (ite_choice _ fun i : ι => (i, j)) ≤ A.red P U := by
      rw [← change_ring_map_index]
      refine le_trans (A.image_map_matrix_compatibility P _ _).1 ((A.red P).monotone ?_)
      rwa [change_ring_map_index]
    have := hle ⟨x, hx, rfl⟩
    rwa [reindex_map_apply_eq_comp] at this
  · intro x hx
    have hx' : x = ∑ j, multiplicative_action_instance (A.res P).M.W (Matrix.transpose (ite_choice (algebraic_closure_zmod P) fun i : ι => (i, j))) (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, transpose_pairing_reindex_eval]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (ite_choice ℚ fun i : ι => (i, j))) ≤ matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [transpose_pairing_reindex_eval] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [transpose_pairing_reindex_eval, h]
    have hle : (A.red P U).map (Matrix.transpose (ite_choice _ fun i : ι => (i, j))) ≤ A.red P (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : J => U) := by
      rw [← integer_matrix_map_transpose_reindex]
      refine le_trans (A.image_map_matrix_compatibility P _ _).1 ((A.red P).monotone ?_)
      rwa [integer_matrix_map_transpose_reindex]
    exact hle ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hx j, rfl⟩

private theorem dual_map_trivial_submodule_identity {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : matroid_structure_entropy_decomposition_determinant_4.{0} (algebraic_closure_zmod π.1)} (V : M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun _ : Fin (finrank ℚ 𝔽) => V).map (embedding_matrix ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : multiplicative_action_instance M.W (embedding_matrix ω π Unit) x = ∑ j, π.lift_zmod_equidistribution_approximation (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [dual_map_eval_formula]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hx j)
  · intro v boolean_component_weight
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : algebraic_closure_zmod π.1) • v p.1, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : algebraic_closure_zmod π.1) boolean_component_weight
    · funext i
      rw [dual_map_eval_formula]
      calc ∑ j, π.lift_zmod_equidistribution_approximation (ω j) • ((ω.repr 1 j : ℤ) : algebraic_closure_zmod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : algebraic_closure_zmod π.1) * π.lift_zmod_equidistribution_approximation (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [basis_expansion_via_pairing, map_one, one_smul]

private theorem dual_map_preserves_submodule_join {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (π : Pair 𝔽) {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.truncated_composition_in_kernel π (S.sum_submodule S' : E.B.M.Sub (ι ⊕ κ)) = (E.truncated_composition_in_kernel π S).sum_submodule (E.truncated_composition_in_kernel π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.sum_submodule S') = ((E.st.e ι S).sum_submodule (E.st.e κ S')).preimage_2 (ite_choice ℚ e) := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_sup_eq_inf_comap_inl_inr, map_inf, E.st.comap, E.st.comap, index_map_commutes_with, index_map_commutes_with]
    ext x
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup]
    rfl
  simp only [filter_extension_data.truncated_composition_in_kernel]
  rw [hY, red_commutes_with_reindex, A.dual_map_preserves_submodule_join]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem.1 hx)
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [dual_map_eval_formula, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', boolean_component_weight, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem.2 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_sup.2 ⟨hu, boolean_component_weight⟩)
    · funext s
      rcases s with i | k
      · calc _ = multiplicative_action_instance _ (embedding_matrix ω π ι) u i := by rw [dual_map_eval_formula, dual_map_eval_formula]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = multiplicative_action_instance _ (embedding_matrix ω π κ) u' k := by rw [dual_map_eval_formula, dual_map_eval_formula]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end integer_matrix_map_reindex

open integer_matrix_map_reindex in
theorem existence_of_injectivity_result_algebraic_number_theory_minkowski_2 : existence_of_injectivity := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => dual_map_preserves_submodule_join E π S S', fun ι κ _ _ t S => ?_, fun U => ?_⟩
  · simp only [filter_extension_data.truncated_composition_in_kernel]
    rw [E.act, A.commutes_with_action_lattice_configuration_box_element, ← ((A.res π.1).act.hom g).eval_map_commutes_group_action_estimates]
  · simp only [filter_extension_data.truncated_composition_in_kernel]
    rw [E.st.map, matrix_det_basis_change]
    calc ((A.red π.1 (E.st.e ι S)).map (embedding_matrix ω π ι)).map (t.map π.lift_zmod_equidistribution_approximation)
        = ((A.red π.1 (E.st.e ι S)).map (matrix_map_int_to_ring _ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t))).map (embedding_matrix ω π κ) := by
          rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, pair_scalar_identity_action]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω t)))).map (embedding_matrix ω π κ) :=
          matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (A.image_map_matrix_compatibility π.1 _ _).1
  · simp only [filter_extension_data.truncated_composition_in_kernel]
    rw [E.poly_eq_of_sum_type, red_commutes_with_sigma_map, dual_map_trivial_submodule_identity]

end bounded_height_framework.algebraic_number_theory_minkowski
