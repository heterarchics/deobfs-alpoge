import Proofs.lattice_galois_extension

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

namespace integer_matrix_map_reindex

private theorem map_mul_multiplicative_matrix_product_submodule_identities (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t :=
  Matrix.map_mul (f := Int.castRingHom R)

private theorem rank_one_eq_one (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matrix_map_int_to_ring R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem change_ring_map_index (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matrix_map_int_to_ring R (if_then_pick ℤ f) =
    if_then_pick R f :=
  reindex_map_ring_hom (Int.castRingHom R) f

private theorem integer_matrix_map_transpose_reindex (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matrix_map_int_to_ring R (Matrix.transpose (if_then_pick ℤ f)) = Matrix.transpose (if_then_pick R f) := by
  show (Matrix.transpose (if_then_pick ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (change_ring_map_index R f)

private theorem reindex_matrix_mul_symm (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β]
    (e : α ≃ β) :
    if_then_pick R e.symm * if_then_pick R e = 1 := by
  rw [reindex_mul_reindex, e.self_comp_symm, reindex_id_eq_one]

private theorem perm_matrix_mul_symm_eq_one (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α]
    (e : α ≃ β) :
    if_then_pick R e * if_then_pick R e.symm = 1 := by
  rw [reindex_mul_reindex, e.symm_comp_self, reindex_id_eq_one]

private theorem red_commutes_with_matrix_map_integer_matrix_map_reindex_3 (A : adelic_structure) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (height_one_spectrum_of_maximal : t * s = 1)
    (X : A.M.Sub ι) :
    A.red P (X.map (matrix_map_int_to_ring ℚ t)) = (A.red P X).map (matrix_map_int_to_ring _ t) := by
  refine le_antisymm ?_ (A.transfer_map_matrix_compatibility P t X).1
  have h := (A.transfer_map_matrix_compatibility P s (X.map (matrix_map_int_to_ring ℚ t))).1
  rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← map_mul_multiplicative_matrix_product_submodule_identities, hst, rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one] at h
  calc A.red P (X.map (matrix_map_int_to_ring ℚ t))
      = ((A.red P (X.map (matrix_map_int_to_ring ℚ t))).map (matrix_map_int_to_ring _ s)).map (matrix_map_int_to_ring _ t) := by
        rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, ← map_mul_multiplicative_matrix_product_submodule_identities, height_one_spectrum_of_maximal, rank_one_eq_one, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]
    _ ≤ (A.red P X).map (matrix_map_int_to_ring _ t) := matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ h

private theorem red_commutes_with_equiv_map (A : adelic_structure) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β]
    (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.reindex_T (if_then_pick ℚ e)) = (A.red P Z).reindex_T (if_then_pick _ e) := by
  classical
  rw [← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (reindex_matrix_mul_symm ℚ e) (perm_matrix_mul_symm_eq_one ℚ e),
    ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_2 (reindex_matrix_mul_symm _ e) (perm_matrix_mul_symm_eq_one _ e), ← change_ring_map_index,
    red_commutes_with_matrix_map_integer_matrix_map_reindex_3 A P (perm_matrix_mul_symm_eq_one ℤ e) (reindex_matrix_mul_symm ℤ e), change_ring_map_index]

private theorem index_map_commutes_with {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : left_mul_matrix_block_algebraic_number_theory_minkowski_3 b (if_then_pick S f) =
        if_then_pick R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, if_then_pick]
    · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, if_then_pick, h', Ne.symm h']
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_3, if_then_pick, h]

private theorem dual_basis_eval_expansion {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (algebraic_closure_zmod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : base_tag_true W (embedding_matrix ω π ι) x i = ∑ j,
        π.project_x (ω j) • x (i, j) := by
  classical
  rw [mulVec_apply_x, Fintype.sum_prod_type]
  simp [embedding_matrix, ite_smul]

private theorem dual_basis_reconstruction_integer_matrix_map_reindex {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : algebraic_closure_zmod π.1) * π.project_x (ω a) = π.project_x y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]

private theorem pair_scalar_ideal_eigenvalue {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    embedding_matrix ω π κ * matrix_map_int_to_ring (algebraic_closure_zmod π.1) (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) = t.map π.project_x * embedding_matrix ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [embedding_matrix, left_mul_matrix_block_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← dual_basis_reconstruction_integer_matrix_map_reindex ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

private theorem basis_map_commutes_with_lifting {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) {ι κ : Type}
        [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : left_mul_matrix_block_algebraic_number_theory_minkowski_3 E.b (matrix_map_algebra_map_algebraic_number_theory_minkowski_3 t) = matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_3, matrix_map_algebra_map_algebraic_number_theory_minkowski_3, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply,
      Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]

private theorem transpose_single_col_eval {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
    {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    base_tag_true W (Matrix.transpose (if_then_pick R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [mulVec_apply_x]
  by_cases h : j' = j
  · subst h; simp [if_then_pick, Matrix.transpose_apply]
  · simp [if_then_pick, Matrix.transpose_apply, h]

private theorem red_prod_sub_commute (A : adelic_structure) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J]
    (U : A.M.Sub ι) :
    A.red P (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => U) = matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun j => ?_
    have hU : (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => U).map (if_then_pick ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [reindex_map_apply_eq_comp]
      exact matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.1 hy j
    have hle : (A.red P (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => U)).map (if_then_pick _ fun i : ι => (i, j)) ≤
        A.red P U := by
      rw [← change_ring_map_index]
      refine le_trans (A.transfer_map_matrix_compatibility P _ _).1 ((A.red P).monotone ?_)
      rwa [change_ring_map_index]
    have := hle ⟨x, hx, rfl⟩
    rwa [reindex_map_apply_eq_comp] at this
  · intro x hx
    have hx' : x = ∑ j, base_tag_true (A.res P).M.W (Matrix.transpose (if_then_pick (algebraic_closure_zmod P) fun i : ι => (i, j)))
        (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, transpose_single_col_eval]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (if_then_pick ℚ fun i : ι => (i, j))) ≤ matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [transpose_single_col_eval] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [transpose_single_col_eval, h]
    have hle : (A.red P U).map (Matrix.transpose (if_then_pick _ fun i : ι => (i, j))) ≤
        A.red P (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : J => U) := by
      rw [← integer_matrix_map_transpose_reindex]
      refine le_trans (A.transfer_map_matrix_compatibility P _ _).1 ((A.red P).monotone ?_)
      rwa [integer_matrix_map_transpose_reindex]
    exact hle ⟨_, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.1 hx j, rfl⟩

private theorem dual_basis_repeated_map_trivial {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : matroid_structure_entropy_decomposition_determinant_2.{0} (algebraic_closure_zmod π.1)} (V : M.Sub Unit) :
    (matroid_structure_entropy_decomposition_determinant_2.Sub.Sub_prod fun _ : Fin (finrank ℚ 𝔽) => V).map (embedding_matrix ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : base_tag_true M.W (embedding_matrix ω π Unit) x = ∑ j, π.project_x (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [dual_basis_eval_expansion]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.1 hx j)
  · intro v boolean_component_weight
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : algebraic_closure_zmod π.1) • v p.1, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_iSup.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : algebraic_closure_zmod π.1) boolean_component_weight
    · funext i
      rw [dual_basis_eval_expansion]
      calc ∑ j, π.project_x (ω j) • ((ω.repr 1 j : ℤ) : algebraic_closure_zmod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : algebraic_closure_zmod π.1) * π.project_x (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [dual_basis_reconstruction_integer_matrix_map_reindex, map_one, one_smul]

private theorem preserves_sum_submodule {A : adelic_structure} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : number_field_lattice_compatibility A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω) (π : Pair 𝔽)
    {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) :
    E.subgroup_map π (S.Sub_sum S' : E.B.M.Sub (ι ⊕ κ)) = (E.subgroup_map π S).Sub_sum (E.subgroup_map π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.Sub_sum S') = ((E.st.e ι S).Sub_sum (E.st.e κ S')).reindex_T (if_then_pick ℚ e) := by
    rw [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_prod_eq_inf_map, map_inf, E.st.comap, E.st.comap, index_map_commutes_with, index_map_commutes_with]
    ext x
    simp only [matroid_structure_entropy_decomposition_determinant_2.Sub.submodule_inf_carrier, Submodule.mem_inf, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem, matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup]
    rfl
  simp only [number_field_lattice_compatibility.subgroup_map]
  rw [hY, red_commutes_with_equiv_map, A.preserves_sum_submodule]
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup.1 (matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem.1 hx)
    refine matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [dual_basis_eval_expansion, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', boolean_component_weight, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact matroid_structure_entropy_decomposition_determinant_2.Sub.sub_comap_of_linearMap_mem.2 (matroid_structure_entropy_decomposition_determinant_2.Sub.mem_sub_sup.2 ⟨hu, boolean_component_weight⟩)
    · funext s
      rcases s with i | k
      · calc _ = base_tag_true _ (embedding_matrix ω π ι) u i := by rw [dual_basis_eval_expansion, dual_basis_eval_expansion]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = base_tag_true _ (embedding_matrix ω π κ) u' k := by rw [dual_basis_eval_expansion, dual_basis_eval_expansion]; rfl
          _ = y (Sum.inr k) := congrFun hv' k

end integer_matrix_map_reindex

open integer_matrix_map_reindex in
theorem existence_of_injectivity_result_algebraic_number_theory_minkowski_3 : existence_of_injectivity := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => preserves_sum_submodule E π S S', fun ι κ _ _ t S => ?_,
      fun U => ?_⟩
  · simp only [number_field_lattice_compatibility.subgroup_map]
    rw [E.act, A.group_action_submodule_compat, ← ((A.res π.1).act.hom g).graded_component_homomorphism_compat]
  · simp only [number_field_lattice_compatibility.subgroup_map]
    rw [E.st.map, basis_map_commutes_with_lifting]
    calc ((A.red π.1 (E.st.e ι S)).map (embedding_matrix ω π ι)).map (t.map π.project_x)
        = ((A.red π.1 (E.st.e ι S)).map (matrix_map_int_to_ring _ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t))).map (embedding_matrix ω π κ) := by
          rw [matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, pair_scalar_ideal_eigenvalue]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_3 ω t)))).map (embedding_matrix ω π κ) :=
          matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_mono _ (A.transfer_map_matrix_compatibility π.1 _ _).1
  · simp only [number_field_lattice_compatibility.subgroup_map]
    rw [E.poly_eq_of_sum_type, red_prod_sub_commute, dual_basis_repeated_map_trivial]

end bounded_height_framework.algebraic_number_theory_minkowski
