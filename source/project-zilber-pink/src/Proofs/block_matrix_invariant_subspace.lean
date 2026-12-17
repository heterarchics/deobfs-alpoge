import Proofs.scalar_extension_lattices

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant NumberField Module

universe u

section section_start_42
variable {K G T : Type} [Field K] [CommRing G]

private theorem distinguished_characters_span (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra kernel_nonzero
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 kernel_nonzero)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) :=
    (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0)) (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])

private def block_matrix_from_family {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i

variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : finite_strict_complete_distance.{u} K}

private theorem block_matrix_invariant_subspace (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (block_matrix_from_family s R) = matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), multiplicative_action_instance M.W (R τ) x = fun k => multiplicative_action_instance M.W (block_matrix_from_family s R) x (k, τ) :=
    fun _ _ => rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.1 (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s,
        multiplicative_action_instance M.W (R τ) w = (if τ = σ then (1 : K) else 0) • multiplicative_action_instance M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a),
          ∃ w ∈ Z.1, ∀ τ : s, multiplicative_action_instance M.W (R τ) w = v τ • multiplicative_action_instance M.W (R τ) (z σ) := by
        intro v boolean_component_weight
        induction boolean_component_weight using Submodule.span_induction with
        | mem v boolean_component_weight =>
          obtain ⟨a, rfl⟩ := boolean_component_weight
          exact ⟨multiplicative_action_instance M.W (ρ a) (z σ), one_point_weighted_sum_probabilistic_independence_bounds a ⟨z σ, hz σ, rfl⟩, fun τ => by rw [← action_composition_group_action_height_bounds_2, hR, matrix_vec_mul_smul]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ boolean_component_weight hv' =>
          obtain ⟨w, hw, e⟩ := boolean_component_weight
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw', fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ boolean_component_weight =>
          obtain ⟨w, hw, e⟩ := boolean_component_weight
          exact ⟨c • w, Z.1.smul_mem c hw, fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [distinguished_characters_span s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k

private theorem relative_dimension_sum_bound (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ} (one_point_weighted_sum_probabilistic_independence_bounds : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') :
    ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) :=
        (Finset.sum_coe_sort s _).symm
    _ = M.rel (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun τ : s => Z'.map (R τ)) (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x fun τ : s => Z.map (R τ)) :=
        (distance_structure_entropy_decomposition_determinant.rel_pi_eq_sum_submodule_relation_properties _ _ _).symm
    _ = M.rel (Z'.map (block_matrix_from_family s R)) (Z.map (block_matrix_from_family s R)) := by
        rw [block_matrix_invariant_subspace s χ hχ R ρ hR hZ', block_matrix_invariant_subspace s χ hχ R ρ hR one_point_weighted_sum_probabilistic_independence_bounds]
    _ ≤ M.rel Z' Z := distance_structure_entropy_decomposition_determinant.rel_monotone_map_le _ _ _ _

end section_start_42


section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}

private theorem left_mul_matrix_entry_of_scalar {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k = i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2]
  · simp [left_mul_matrix_block_algebraic_number_theory_minkowski_2, h]

private theorem base_change_preserves_matrix_product (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matrix_map_int_to_ring L (s * t) = matrix_map_int_to_ring L s * matrix_map_int_to_ring L t :=
  Matrix.map_mul (f := Int.castRingHom L)

private theorem change_ring_block_matrix {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℤ) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b (matrix_map_int_to_ring 𝔽 t) = matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [left_mul_matrix_block_algebraic_number_theory_minkowski_2, scalar_block_matrix_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]

private theorem repr_int_basis_compat {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem scalar_matrix_repr_commute {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) = matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [left_mul_matrix_entry_of_scalar, matrix_map_int_to_ring, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← repr_int_basis_compat hb]
    push_cast
    rfl
  · simp

private theorem scalar_identity_commutes_with_integer_matrix {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) :
    left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t =
      scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t * left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, left_mul_matrix_entry_of_scalar, scalar_block_matrix_algebraic_number_theory_minkowski_2, mul_comm]

private theorem pair_scalar_identity_action (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    embedding_matrix ω π κ * matrix_map_int_to_ring (algebraic_closure_zmod π.1) (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) = π.lift_zmod_equidistribution_approximation a • embedding_matrix ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.lift_zmod_equidistribution_approximation (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algebraic_closure_zmod π.1) = π.lift_zmod_equidistribution_approximation a * π.lift_zmod_equidistribution_approximation (ω j) := by
    have h1 : ∀ j', π.lift_zmod_equidistribution_approximation (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : algebraic_closure_zmod π.1) =
        π.lift_zmod_equidistribution_approximation ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, embedding_matrix, left_mul_matrix_entry_of_scalar, matrix_map_int_to_ring, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, embedding_matrix, left_mul_matrix_entry_of_scalar, matrix_map_int_to_ring, h]

private theorem pair_integer_matrix_change_of_basis (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    matrix_map_int_to_ring (algebraic_closure_zmod π.1) t * embedding_matrix ω π ι = embedding_matrix ω π κ * matrix_map_int_to_ring (algebraic_closure_zmod π.1) (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, embedding_matrix, scalar_block_matrix_algebraic_number_theory_minkowski_2, matrix_map_int_to_ring, mul_comm]

end Extension

section Stable
variable {A : matroid_structure_entropy_decomposition_determinant_3} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : filter_extension_data A.toadmissible_structure_entropy_decomposition_determinant 𝔽 ω)

private theorem st_e_map_le_self {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (matrix_map_int_to_ring ℚ (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← scalar_matrix_repr_commute E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_vec_mul_smul, gl_rep_one]
  exact U.1.smul_mem _ hx

private theorem red_map_le_self (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤
      A.red P (E.st.e μ U) :=
  (A.image_map_matrix_compatibility P _ _).1.trans ((A.red P).monotone (st_e_map_le_self E U a))

end Stable

theorem prime_implies_bijectivity_algebraic_number_theory_minkowski_3 : prime_implies_bijectivity_algebraic_number_theory_minkowski_2 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (matrix_map_int_to_ring 𝔽 t)) = (E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, change_ring_block_matrix]
  refine le_trans ?_ (A.image_map_matrix_compatibility P (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, E.truncated_composition_in_kernel ⟨P, τ⟩ (S.map (matrix_map_int_to_ring 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t)))).map (embedding_matrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [filter_extension_data.truncated_composition_in_kernel, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* witt_vector_over_Zp P, (E.truncated_composition_in_kernel ⟨P, τ⟩ S).map (matrix_map_int_to_ring _ t) =
      ((A.red P (E.st.e ι S)).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t))).map (embedding_matrix ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [filter_extension_data.truncated_composition_in_kernel, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, pair_integer_matrix_change_of_basis]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t)))).map
      (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (matrix_map_int_to_ring ℚ (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact red_map_le_self E P _ a
  have one_point_weighted_sum_probabilistic_independence_bounds : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t))).map
      (matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (matrix_map_int_to_ring (algebraic_closure_zmod P) (scalar_block_matrix_algebraic_number_theory_minkowski_2 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← base_change_preserves_matrix_product, scalar_identity_commutes_with_integer_matrix, base_change_preserves_matrix_product, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (red_map_le_self E P S a)
  refine relative_dimension_sum_bound s (fun τ => Pair.lift_zmod_equidistribution_approximation ⟨P, τ⟩) ?_ (fun τ => embedding_matrix ω ⟨P, τ⟩ κ)
    (fun a => matrix_map_int_to_ring (algebraic_closure_zmod P) (left_mul_matrix_block_algebraic_number_theory_minkowski_2 ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) (fun τ a => pair_scalar_identity_action ⟨P, τ⟩ a)
    one_point_weighted_sum_probabilistic_independence_bounds hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a

end bounded_height_framework.algebraic_number_theory_minkowski
