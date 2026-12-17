module

public import Proofs.bounded_function_step_shift

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space katet_metric_space
namespace matrix_step_filtration_foundations
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}
open matroid_structure_entropy_decomposition_determinant_2 matroid_structure_entropy_decomposition_determinant_2.Sub

section decomposable_predicate
variable {u : Matrix (Fin 2) (Fin 2) K}

private def corner_pair (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (matrix_row_to_poly u 0 ^ (j : ℕ) * matrix_row_to_poly u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_upper_triangular_power_product (hu : u 0 1 = 0) (i j n : ℕ) : (matrix_row_to_poly u 0 ^ j * matrix_row_to_poly u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (matrix_row_to_poly u 1 ^ n).coeff (i - j) else 0 := by
  rw [matrix_row_to_poly, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem trunc_commutes_with_v (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * matrix_to_companion_matrix u e = corner_pair u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, matrix_to_companion_matrix, corner_pair]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [matrix_to_companion_matrix, coeff_upper_triangular_power_product hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem v_matrix_nonsingular (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (corner_pair u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [corner_pair, coeff_upper_triangular_power_product hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [corner_pair, coeff_upper_triangular_power_product hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [matrix_row_to_poly] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem v_matrix_submodule_ineq (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (singletons_iInf fun i : Fin q => X i).map (corner_pair u q e) ≤ singletons_iInf fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_sub_mem_iff _ _).2 fun i => ?_
  have sum : (fun _ : Unit => base_tag_true M.W (corner_pair u q e) x i) = ∑ j, corner_pair u q e i j • fun _ : Unit => x j := by
    funext _
    simp [mulVec_apply_x]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((pi_sub_mem_iff _ _).1 hx j))
  · rw [corner_pair, coeff_upper_triangular_power_product hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem b_invariant_mul_ineq (𝔟 : integral_element_structure M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.bounded_function_def (u * g) q X ≤ 𝔟.bounded_function_def g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.monotone_truncation_map hg' q
  rw [integral_element_structure.bounded_function_def, inf_comm, integral_element_structure.truncation_submodule, valued_complete_lattice.inf_iSup_distrib mono.directed_le]
  refine (valued_complete_lattice.val_iSup_is_lub (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (valued_lattice.val_monotone_modular_lattice_metric_2 (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : matroid_structure_entropy_decomposition_determinant_2.Sub.reindex_T (M := M.tomatroid_structure_entropy_decomposition_determinant_2) (corner_pair u q (max e q)) ⊥ = ⊥ :=
    sub_comap_bot_eq_bot (Matrix.nonsing_inv_mul _ (v_matrix_nonsingular hu hd q _).isUnit)
  rw [finite_strict_complete_distance.val_unfold, ← finite_strict_complete_distance.rank_map_eq_rank_of_ker_trivial ker, integral_element_structure.bounded_function_def, inf_comm (𝔟.truncation_submodule g q)]
  refine valued_lattice.val_monotone_modular_lattice_metric_2 ((sub_map_inf_le _ _ _).trans (inf_le_inf (v_matrix_submodule_ineq hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.sub_map_map, ← trunc_commutes_with_v hu (le_max_right e q), ← Sub.sub_map_map, charpoly_mul_reversal, ← Sub.sub_comap_comap]
  exact Sub.sub_map_mono _ (sub_comap_map_le_submodule_lattice_operations _ _)

private theorem b_invariant_row_scaling_ineq (𝔟 : integral_element_structure M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.bounded_function_def g' q X ≤ 𝔟.bounded_function_def g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact b_invariant_mul_ineq 𝔟 hg hu hd q hX

theorem integral_element_structure.b_invariant_row_scaling_eq (𝔟 : integral_element_structure M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.bounded_function_def g' q X = 𝔟.bounded_function_def g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (b_invariant_row_scaling_ineq 𝔟 hg hg' h q hX)
    (b_invariant_row_scaling_ineq 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end decomposable_predicate

theorem phi_app_composition {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2) {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (singletons_iInf A) = singletons_iInf (M := N) fun j => φ.app Unit (A j) := by
  simp only [singletons_iInf, ← Finset.inf_univ_eq_iInf, φ.hom_map_finset_inf_hom_submodule_lattice_action_2]
  exact congrArg _ (funext fun j => φ.reindex_t_app _ _)

theorem integral_element_structure.b_invariant_hom_invariant (𝔟 : integral_element_structure M) {N : finite_strict_complete_distance.{0} K} (φ : M.tomatroid_structure_entropy_decomposition_determinant_2.Hom N.tomatroid_structure_entropy_decomposition_determinant_2)
    (hφ : ∀ A : M.Sub Unit, finite_strict_complete_distance.log_cubed_bound (M := N) (φ.app Unit A) = finite_strict_complete_distance.log_cubed_bound A) (g : Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).bounded_function_def g q (fun i => φ.app Unit (X i)) = 𝔟.bounded_function_def g q X := by
  rw [integral_element_structure.bounded_function_def, integral_element_structure.bounded_function_def, 𝔟.hom_lattice_eq_app φ hφ, ← phi_app_composition φ fun i : Fin q => X i, ← φ.hom_map_inf_hom_submodule_lattice_action_2, measurable_card_app_eq φ hφ]

private theorem mul_add_lt_mul_matrix_step_filtration_foundations {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem mem_pull_iff {p m : ℕ} (a : good_tuple_structure_truncated_gauge_approximation M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, mul_add_lt_mul_matrix_step_filtration_foundations j r⟩) ∈ (a m).1 := by
  rw [good_tuple_structure_truncated_gauge_approximation.pull, finite_strict_complete_distance.mem_iinf_iff_forall]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (base_tag_true M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, mul_add_lt_mul_matrix_step_filtration_foundations j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [matrix_vecMul_of_selection_matrix (fun j => ⟨p * j + r, mul_add_lt_mul_matrix_step_filtration_foundations j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem integral_element_structure.b_invariant_pull_decomposition (𝔟 : integral_element_structure M) (Λ : chain_threshold_structure K) (s : OnePoint K) (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).bounded_function_def (one_point_to_matrix_matrix_step_filtration_foundations s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.bounded_function_def (one_point_to_matrix_matrix_step_filtration_foundations (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, mul_add_lt_mul_matrix_step_filtration_foundations j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [integral_element_structure.bounded_function_def]
  rw [← finite_strict_complete_distance.entropy_pi_eq_sum, ← finite_strict_complete_distance.rank_invariant_under_permutation_matrix e, 𝔟.pull_lattice_eq_scaled_pull]
  congr 1
  refine sub_ext_iff_mem fun x => ?_
  rw [sub_comap_of_linearMap_mem, Sub.mem_sub_iSup]
  simp only [Sub.mem_submodule_inf_iff, mem_pull_iff, pi_sub_mem_iff, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, mul_add_lt_mul_matrix_step_filtration_foundations j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end matrix_step_filtration_foundations
end entropy_decomposition_determinant
