module
public import Proofs.twisted_subspace_growth

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations

variable {𝔽 : Type} [Field 𝔽] {M : finite_strict_complete_distance.{0} 𝔽} {T : ring_like_structure_on_relation} (b : subspace_embedding M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem mul_homomorphism_exponential_sum_lattice_energy (R : Type) [CommRing R] {μ κ' ι' : Type} [Fintype κ'] (s : Matrix μ κ' ℤ)
    (t : Matrix κ' ι' ℤ) : matrix_map_int_to_ring R (s * t) = matrix_map_int_to_ring R s * matrix_map_int_to_ring R t := by
  ext i j
  simp [matrix_map_int_to_ring, Matrix.mul_apply]

theorem preserves_one_exponential_sum_lattice_energy (R : Type) [CommRing R] {ι' : Type} [DecidableEq ι'] :
    matrix_map_int_to_ring R (1 : Matrix ι' ι' ℤ) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [matrix_map_int_to_ring, Matrix.one_apply, hij]

theorem pow_submatrix_inequality {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ' ι' ℤ) (U : T.Sub Unit) :
    (U.pow ι').map t ≤ U.pow κ' := by
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_pow] at hx ⊢
  intro k
  have hmem := Submodule.sum_mem U.1 (t := (Finset.univ : Finset ι'))
    (fun i _ => Submodule.smul_mem U.1 (t k i) (hx i))
  convert hmem using 1
  funext u
  simp [mulVec_apply_x, Finset.sum_apply]

theorem map_le_exponential_sum_lattice_energy (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    (step_indicator_diff_orthogonal_pair_lattice_steps b n E S).map t ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t)) := by
  have hB := (b.pure S).1.1
  have hB' := (b.pure (S.map (matrix_map_int_to_ring 𝔽 t))).1.1
  refine (le_inf (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t inf_le_left) (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t inf_le_right)).trans
    (inf_le_inf (pow_submatrix_inequality t n) ?_)
  rw [← ring_like_structure_on_relation.map_commutes_shift_lift_convexity (-E) t hB, ring_like_structure_on_relation.strict_mono_iff (-E) (T.map_preserves t _ hB) hB']
  exact b.map t S

theorem map_eq_exponential_sum_lattice_energy [DecidableEq ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (n_le_e : n ≤ T.power_2 (-E) T.o) (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (S : M.Sub ι) :
    (step_indicator_diff_orthogonal_pair_lattice_steps b n E S).map t = step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t)) := by
  classical
  have hst : matrix_map_int_to_ring 𝔽 s * matrix_map_int_to_ring 𝔽 t = 1 := by rw [← mul_homomorphism_exponential_sum_lattice_energy, h, preserves_one_exponential_sum_lattice_energy]
  have h_rk_apply : (S.map (matrix_map_int_to_ring 𝔽 t)).map (matrix_map_int_to_ring 𝔽 s) = S := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hst, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
  have hz : (1 - t * s) * t = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one, sub_self]
  have s_prime_bound : S.map (matrix_map_int_to_ring 𝔽 t) ≤ (⊥ : M.Sub κ).preimage_2 (matrix_map_int_to_ring 𝔽 (1 - t * s)) := by
    rw [← matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, ← mul_homomorphism_exponential_sum_lattice_energy, hz]
    simp [matrix_map_int_to_ring]
  have scaled_eval_bound_2 : b.stab_preserved_under (S.map (matrix_map_int_to_ring 𝔽 t)) ≤ (⊥ : T.Sub κ).preimage_2 (1 - t * s) := by
    have e := b.comap (1 - t * s) (S.map (matrix_map_int_to_ring 𝔽 t)) (⊥ : M.Sub κ)
    rw [inf_eq_left.mpr s_prime_bound, b.bot] at e
    rw [e]
    exact inf_le_right
  have hB' := (b.pure (S.map (matrix_map_int_to_ring 𝔽 t))).1.1
  have h_submodule_pow_le : T.power_2 (-E) (b.stab_preserved_under (S.map (matrix_map_int_to_ring 𝔽 t))) ≤ (⊥ : T.Sub κ).preimage_2 (1 - t * s) := by
    have e := ring_like_structure_on_relation.translate_inf_matrix_action (-E) (1 - t * s) hB' (T.bot_mem' κ)
    rw [inf_eq_left.mpr scaled_eval_bound_2, ring_like_structure_on_relation.shift_preserves_bot] at e
    rw [e]
    exact inf_le_right
  apply le_antisymm (map_le_exponential_sum_lattice_energy b hE hn t S)
  have hY : step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t)) ≤ (⊤ : T.Sub ι).map t := by
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le]
    intro y hy
    let _ : Module ℤ T.W := T.mod
    have h0 := matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (inf_le_right.trans h_submodule_pow_le) hy
    rw [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_bot_coe, Submodule.mem_bot, matrix_vec_mul_sub, matrix_vec_mul_one, tensor_action_mul,
      sub_eq_zero] at h0
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨_, by simp, h0.symm⟩
  calc step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t))
      = ((step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t))).preimage_2 t).map t := by
        rw [matroid_structure_entropy_decomposition_determinant_4.Sub.comap_map_of_le_pow, inf_eq_right.mpr hY]
    _ ≤ (step_indicator_diff_orthogonal_pair_lattice_steps b n E S).map t := by
        apply matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono t
        calc (step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t))).preimage_2 t
            = (((step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t))).preimage_2 t).map t).map s := by
              rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, h, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
          _ ≤ (step_indicator_diff_orthogonal_pair_lattice_steps b n E (S.map (matrix_map_int_to_ring 𝔽 t))).map s :=
              matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono s (matroid_structure_entropy_decomposition_determinant_4.Sub.map_le_iff_le_comap_2.mpr le_rfl)
          _ ≤ step_indicator_diff_orthogonal_pair_lattice_steps b n E ((S.map (matrix_map_int_to_ring 𝔽 t)).map (matrix_map_int_to_ring 𝔽 s)) := map_le_exponential_sum_lattice_energy b hE hn s _
          _ = step_indicator_diff_orthogonal_pair_lattice_steps b n E S := by rw [h_rk_apply]

theorem inf_map_eq (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    step_indicator_diff_orthogonal_pair_lattice_steps b n E S ⊓ (⊥ : T.Sub κ).preimage_2 t = step_indicator_diff_orthogonal_pair_lattice_steps b n E (S ⊓ (⊥ : M.Sub κ).preimage_2 (matrix_map_int_to_ring 𝔽 t)) := by
  have hB := (b.pure S).1.1
  unfold step_indicator_diff_orthogonal_pair_lattice_steps
  rw [b.comap, b.bot, ring_like_structure_on_relation.translate_inf_matrix_action (-E) t hB (T.bot_mem' κ), ring_like_structure_on_relation.shift_preserves_bot, inf_assoc]

end additive_combinatorics_sieve.Field.sieve_bilinear_intersection_axioms
