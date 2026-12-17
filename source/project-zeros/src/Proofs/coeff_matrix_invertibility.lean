module
public import Proofs.sylvester_module_height
public import Proofs.step_function_subunit

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace spectral_character_approximation.coprime_polynomial_existence.coefficient_matrix_invertibility
open entropy_decomposition_determinant entropy_decomposition_determinant.matrix_step_filtration_foundations entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space spectral_character_approximation.coprime_polynomial_existence

section Poly
variable {K : Type} [Field K]

private def coeff_matrix_entry (w : K[X]) (e R N : ℕ) : Matrix (Fin N) (Fin (2 * R) × Fin e) K :=
  fun k p => (X ^ (p.2 : ℕ) * w ^ (p.1 : ℕ)).coeff k

private theorem coeff_zero_below_degree_shift {w : K[X]} {e : ℕ} (hw : X ^ e ∣ w) (r j k : ℕ) (hk : k < e * j + r) :
    (X ^ r * w ^ j).coeff k = 0 := by
  have h : X ^ (e * j + r) ∣ X ^ r * w ^ j := by
    rw [pow_add, pow_mul, mul_comm]
    exact mul_dvd_mul_left _ (pow_dvd_pow_of_dvd hw j)
  exact (Polynomial.X_pow_dvd_iff.mp h) k hk

private theorem coeff_at_degree_shift_power (w₀ : K[X]) (e r j : ℕ) :
    (X ^ r * (X ^ e * w₀) ^ j).coeff (e * j + r) = w₀.coeff 0 ^ j := by
  have : X ^ r * (X ^ e * w₀) ^ j = w₀ ^ j * X ^ (e * j + r) := by ring
  have h := Polynomial.coeff_mul_X_pow (w₀ ^ j) (e * j + r) 0
  rw [zero_add] at h
  rw [this, h, Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow]

private theorem coeff_sum_shift_identity_house_bound_infrastructure (u p : K[X]) {d : ℕ} (hp : p.natDegree < d) (l : ℕ) :
    ∑ m : Fin d, (u * X ^ (m : ℕ)).coeff l * p.coeff m = (u * p).coeff l := by
  conv_rhs => rw [p.as_sum_range' d hp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

private theorem divisibility_of_power_difference {F G h_poly : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_poly * F - 1) (r n i : ℕ) (hi : i < n) :
    X ^ N ∣ X ^ r * h_poly ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_poly) ^ i := by
  obtain ⟨m, hm, hn⟩ : ∃ m, n - 1 - i = m ∧ n - 1 = i + m := ⟨n - 1 - i, rfl, by omega⟩
  have : X ^ r * h_poly ^ (n - 1) * (G ^ i * F ^ (n - 1 - i)) - X ^ r * (G * h_poly) ^ i =
      X ^ r * G ^ i * h_poly ^ i * ((h_poly * F) ^ m - 1 ^ m) := by
    rw [hm, hn]; ring
  rw [this]
  exact Dvd.dvd.mul_left (hinv.trans (sub_dvd_pow_sub_pow _ _ _)) _

end Poly

section Inv
variable {K : Type} [Field K]

private def fin_prod_fin_equiv (e R : ℕ) : Fin (2 * R) × Fin e ≃ Fin (2 * (e * R)) :=
  finProdFinEquiv.trans (finCongr (by ring))

private theorem fin_prod_fin_equiv_val (e R : ℕ) (p : Fin (2 * R) × Fin e) :
    ((fin_prod_fin_equiv e R p : Fin (2 * (e * R))) : ℕ) = e * p.1 + p.2 := by
  simp [fin_prod_fin_equiv, finProdFinEquiv]
  ring

private theorem injective_mulvec_adjugate_exists (w₀ : K[X]) (hw₀ : w₀.coeff 0 ≠ 0) (e R : ℕ) :
    ∃ Ψ : Matrix (Fin (2 * R) × Fin e) (Fin (2 * (e * R))) K,
      Ψ * coeff_matrix_entry (X ^ e * w₀) e R (2 * (e * R)) = 1 := by
  classical
  set σ := fin_prod_fin_equiv e R
  set Φ' : Matrix (Fin (2 * (e * R))) (Fin (2 * (e * R))) K :=
    (coeff_matrix_entry (X ^ e * w₀) e R (2 * (e * R))).submatrix id σ.symm with diagonalize_cover_result
  have distance_triangle_ineq : Φ'.IsLowerTriangular := by
    intro i k hik
    have hik' : (i : ℕ) < e * (σ.symm k).1 + (σ.symm k).2 := by
      have := fin_prod_fin_equiv_val e R (σ.symm k)
      rw [Equiv.apply_symm_apply] at this
      rw [← this]; exact hik
    exact coeff_zero_below_degree_shift (dvd_mul_right _ _) _ _ _ hik'
  have det_bound_divisibility : IsUnit Φ'.det := by
    rw [Matrix.det_of_isLowerTriangular _ distance_triangle_ineq, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    have hi := fin_prod_fin_equiv_val e R (σ.symm i)
    rw [Equiv.apply_symm_apply] at hi
    show (X ^ ((σ.symm i).2 : ℕ) * (X ^ e * w₀) ^ ((σ.symm i).1 : ℕ)).coeff i ≠ 0
    rw [hi, coeff_at_degree_shift_power]
    exact pow_ne_zero _ hw₀
  refine ⟨Φ'⁻¹.submatrix σ (Equiv.refl _), ?_⟩
  have hΦ : coeff_matrix_entry (X ^ e * w₀) e R (2 * (e * R)) = Φ'.submatrix (Equiv.refl _) σ := by
    ext k p; simp [diagonalize_cover_result]
  rw [hΦ, Matrix.submatrix_mul_equiv, Matrix.nonsing_inv_mul _ det_bound_divisibility, Matrix.submatrix_one_equiv]

end Inv

section Lattice
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem submodule_le_pi_iff {J : Type} [Fintype J] (A : J → M.Sub Unit) (B : M.Sub J) :
    B ≤ singletons_iInf A ↔ ∀ j, ∀ y ∈ B.1, (fun _ : Unit => y j) ∈ (A j).1 := by
  unfold singletons_iInf
  rw [le_iInf_iff]
  refine forall_congr' fun j => ?_
  constructor
  · intro h y hy
    have := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mp (matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp h hy)
    convert this using 1
    funext u
    erw [mulVec_apply_x]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp
  · intro h
    refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mpr fun y hy => matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x.mpr ?_
    convert h y hy using 1
    funext u
    erw [mulVec_apply_x]
    simp only [ite_smul, one_smul, zero_smul]
    rw [Fintype.sum_eq_single j (fun x hx => by simp [hx])]
    simp

private theorem step_bound_matrix_image {w : K[X]} {e R : ℕ} (hw : X ^ e ∣ w) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ)))
    (A : Fin e → M.Sub (Fin (2 * R))) (hA : ∀ r, A r ≤ reverse_window_sequence (v r) R) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A).map (coeff_matrix_entry w e R (2 * (e * R))) ≤ reverse_window_sequence u (e * R) := by
  unfold reverse_window_sequence
  rw [submodule_le_pi_iff]
  intro k y hy
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy
  have hxs : ∀ p : Fin (2 * R) × Fin e, (fun _ : Unit => x p) ∈ ((v p.2).step ((R : ℝ) - ((p.1 : ℕ) : ℝ))).1 := by
    intro p
    have h1 := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.mp hx p.2
    have h2 := (submodule_le_pi_iff _ _).mp (hA p.2) p.1 _ h1
    simpa using h2
  have : (fun _ : Unit => base_tag_true M.W (coeff_matrix_entry w e R (2 * (e * R))) x k) =
      ∑ p, coeff_matrix_entry w e R (2 * (e * R)) k p • (fun _ : Unit => x p) := by
    funext t
    rw [mulVec_apply_x, Finset.sum_apply]
    rfl
  rw [this]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : (k : ℕ) < e * p.1 + p.2
  · have : coeff_matrix_entry w e R (2 * (e * R)) k p = 0 := coeff_zero_below_degree_shift hw _ _ _ hp
    rw [this, zero_smul]
    exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp (hvu p.1 p.1.2 p.2 k k.2 (not_lt.mp hp)) (hxs p)

end Lattice

section combinatorial_structure_probabilistic_independence_bounds_3
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem matrix_from_fin3_eval_zero_eq_one : matrix_from_fin3 ((0 : K) : OnePoint K) = 1 := by
  simp [matrix_from_fin3, Matrix.one_fin_two]

private theorem matrix_fn_identity (n : ℕ) : matrix_from_poly_coeffs (1 : Matrix (Fin 2) (Fin 2) K) n = 1 := by
  ext i j
  simp [matrix_from_poly_coeffs, matrix_row_to_poly, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem trunc_one_diag_eq_one (n : ℕ) : poly_coeff_matrix_matrix_step_filtration_foundations (1 : K[X]) n n = 1 := by
  ext i j
  simp [poly_coeff_matrix_matrix_step_filtration_foundations, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.val_inj]

private theorem seq_le_norm_seq (a : approximation_data_field_sieve_construction M) (n : ℕ) : a n ≤ a.polynomial_closure_of_family n := by
  unfold approximation_data_field_sieve_construction.polynomial_closure_of_family
  refine le_trans ?_ (le_iSup_of_le 0 (le_iSup_of_le (fun i => i.elim0) (le_iSup_of_le (fun i => i.elim0) le_rfl)))
  simp [trunc_one_diag_eq_one]

private def poly_coeff_matrix_coefficient_matrix_invertibility (w : K[X]) (e R : ℕ) (r : Fin e) : Matrix (Fin (2 * (e * R))) (Fin (2 * R)) K :=
  fun k j => (X ^ (r : ℕ) * w ^ (j : ℕ)).coeff k

private theorem poly_coeff_matrix_trunc_mul (w : K[X]) {e R : ℕ} (hw : X ^ e ∣ w) (r : Fin e) (n : ℕ)
    (k : Fin (2 * (e * R))) (i : Fin n) :
    (poly_coeff_matrix_coefficient_matrix_invertibility w e R r * trunc K (2 * R) n) k i =
      (X ^ (r : ℕ) * w ^ (i : ℕ)).coeff k := by
  rw [Matrix.mul_apply]
  by_cases hi : (i : ℕ) < 2 * R
  · rw [Fintype.sum_eq_single ⟨i, hi⟩ (fun j hj => by
      have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
      simp [trunc, this])]
    simp [trunc, poly_coeff_matrix_coefficient_matrix_invertibility]
  · rw [Fintype.sum_eq_zero _ (fun j => by
      have : (j : ℕ) ≠ i := by omega
      simp [trunc, this])]
    refine (coeff_zero_below_degree_shift hw _ _ _ ?_).symm
    have := k.2
    nlinarith

end combinatorial_structure_probabilistic_independence_bounds_3

section term_esgfgf
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem trunc_mul_identity_approx_inverse {F G h_poly : K[X]} {N : ℕ} (hinv : X ^ N ∣ h_poly * F - 1) (r n : ℕ)
    (k : Fin N) (i : Fin n) :
    (trunc K N ((X ^ r * h_poly ^ (n - 1)).natDegree + (max_nat_degree F G * (n - 1) + 1)) *
      (poly_coeff_matrix_matrix_step_filtration_foundations (X ^ r * h_poly ^ (n - 1)) (max_nat_degree F G * (n - 1) + 1)
        ((X ^ r * h_poly ^ (n - 1)).natDegree + (max_nat_degree F G * (n - 1) + 1)) * sylvester_matrix_def F G (max_nat_degree F G) n)) k i =
      (X ^ r * (G * h_poly) ^ (i : ℕ)).coeff k := by
  set u := X ^ r * h_poly ^ (n - 1) with hu
  set d := max_nat_degree F G * (n - 1) + 1 with hd
  set p := G ^ (i : ℕ) * F ^ (n - 1 - (i : ℕ)) with hp
  have hpd : p.natDegree < d := by
    have hG : G.natDegree ≤ max_nat_degree F G := le_max_right _ _
    have hF : F.natDegree ≤ max_nat_degree F G := le_max_left _ _
    have hi : (i : ℕ) + (n - 1 - i) = n - 1 := by omega
    calc p.natDegree ≤ (i : ℕ) * G.natDegree + (n - 1 - i) * F.natDegree :=
          Polynomial.natDegree_mul_le.trans (add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le)
      _ ≤ (i : ℕ) * max_nat_degree F G + (n - 1 - i) * max_nat_degree F G :=
          add_le_add (Nat.mul_le_mul_left _ hG) (Nat.mul_le_mul_left _ hF)
      _ = max_nat_degree F G * (n - 1) := by rw [← add_mul, hi, mul_comm]
      _ < d := Nat.lt_succ_self _
  have hcong : (u * p).coeff k = (X ^ r * (G * h_poly) ^ (i : ℕ)).coeff k := by
    have h := Polynomial.X_pow_dvd_iff.mp (divisibility_of_power_difference (G := G) hinv r n i i.2) k k.2
    rw [Polynomial.coeff_sub, sub_eq_zero] at h
    exact h
  rw [← hcong, Matrix.mul_apply]
  by_cases hk : (k : ℕ) < u.natDegree + d
  · rw [Fintype.sum_eq_single ⟨k, hk⟩ (fun l hl => by
      have : (k : ℕ) ≠ l := fun h => hl (Fin.ext h.symm)
      simp [trunc, this])]
    simp only [trunc, ite_true, one_mul, Matrix.mul_apply]
    rw [← coeff_sum_shift_identity_house_bound_infrastructure u p hpd]
    rfl
  · rw [Fintype.sum_eq_zero _ (fun l => by
      have : (k : ℕ) ≠ l := by omega
      simp [trunc, this])]
    refine (Polynomial.coeff_eq_zero_of_natDegree_lt ?_).symm
    calc (u * p).natDegree ≤ u.natDegree + p.natDegree := Polynomial.natDegree_mul_le
      _ < u.natDegree + d := by omega
      _ ≤ k := not_lt.mp hk

end term_esgfgf

section h_section_14
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem map_bound_at_zero_point (𝔟 : integral_element_structure M) {F G h_poly : K[X]} {e R : ℕ} (hw : X ^ e ∣ G * h_poly)
    (hinv : X ^ (2 * (e * R)) ∣ h_poly * F - 1) (r : Fin e) :
    (𝔟.truncation_submodule (matrix_from_fin3 ((0 : K) : OnePoint K)) (2 * R)).map (poly_coeff_matrix_coefficient_matrix_invertibility (G * h_poly) e R r) ≤
      (generated_module_def F G (max_nat_degree F G) 𝔟).truncation_submodule (matrix_from_fin3 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
  simp only [integral_element_structure.truncation_submodule, matrix_from_fin3_eval_zero_eq_one, matrix_fn_identity, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]
  rw [finite_strict_complete_distance.map_sup_commutes]
  refine iSup_le fun n => ?_
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  set u := X ^ (r : ℕ) * h_poly ^ (n - 1) with hu
  set d := max_nat_degree F G * (n - 1) + 1 with hd
  refine le_trans ?_ (le_iSup _ (u.natDegree + d))
  have h1 : ((𝔟.b n).map (sylvester_matrix_def F G (max_nat_degree F G) n)).map (poly_coeff_matrix_matrix_step_filtration_foundations u d (u.natDegree + d)) ≤
      (generated_module_def F G (max_nat_degree F G) 𝔟).b (u.natDegree + d) := by
    refine le_trans ?_ (seq_le_norm_seq (sup_module_map_def F G (max_nat_degree F G) 𝔟.b) _)
    unfold sup_module_map_def
    exact le_iSup_of_le n (le_iSup_of_le u (le_iSup_of_le le_rfl le_rfl))
  refine le_trans ?_ (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ h1)
  rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  rw [Matrix.mul_assoc]
  refine le_of_eq (congrArg (fun t => matroid_structure_entropy_decomposition_determinant_4.Sub.map t (𝔟.b n)) ?_)
  ext k i
  rw [poly_coeff_matrix_trunc_mul _ hw]
  exact (trunc_mul_identity_approx_inverse (G := G) hinv (r : ℕ) n k i).symm

end h_section_14

section Main
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

private theorem sub_map_sup_bound (w : K[X]) {e R : ℕ} (A : Fin e → M.Sub (Fin (2 * R))) :
    (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A).map (coeff_matrix_entry w e R (2 * (e * R))) ≤
      Finset.univ.sup fun r => (A r).map (poly_coeff_matrix_coefficient_matrix_invertibility w e R r) := by
  refine matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mpr fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mp hy
  have hsum : base_tag_true M.W (coeff_matrix_entry w e R (2 * (e * R))) x =
      ∑ r, base_tag_true M.W (poly_coeff_matrix_coefficient_matrix_invertibility w e R r) (fun j => x (j, r)) := by
    funext k
    rw [mulVec_apply_x, Finset.sum_apply]
    simp only [mulVec_apply_x]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [hsum]
  refine Submodule.sum_mem _ fun r _ => ?_
  have hle : (A r).map (poly_coeff_matrix_coefficient_matrix_invertibility w e R r) ≤ Finset.univ.sup fun r => (A r).map (poly_coeff_matrix_coefficient_matrix_invertibility w e R r) :=
    Finset.le_sup (f := fun r => (A r).map (poly_coeff_matrix_coefficient_matrix_invertibility w e R r)) (Finset.mem_univ r)
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.le_iff_forall_b_le.mp hle (matroid_structure_entropy_decomposition_determinant_4.Sub.mem_map_iff_exists.mpr ⟨_, matroid_structure_entropy_decomposition_determinant_4.Sub.mem_sub_iSup.mp hx r, rfl⟩)

private theorem std_consequences {F G : K[X]} {e : ℕ}
    (hψ : reduce_modulo_place F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    (he : boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) = e)
    (he0 : e ≠ 0) :
    F.coeff 0 ≠ 0 ∧ ∃ G' : K[X], G = X ^ e * G' ∧ G'.coeff 0 ≠ 0 := by
  have hF : F.eval 0 ≠ 0 := by
    intro h
    simp [reduce_modulo_place, slope_to_one_point, h] at hψ
  rw [hψ] at he
  simp [boundary_weight_probabilistic_independence_bounds, linear_combination_at_point] at he
  refine ⟨by rwa [Polynomial.coeff_zero_eq_eval_zero], ?_⟩
  have hG : G ≠ 0 := by
    rintro rfl
    simp at he
    exact he0 he.symm
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  simp only [map_zero, sub_zero, he] at hq hnd
  exact ⟨q, hq, fun h => hnd (Polynomial.X_dvd_iff.mpr h)⟩

private theorem exists_inverse_mod_power {F : K[X]} (hF : F.coeff 0 ≠ 0) (N : ℕ) : ∃ h_poly : K[X], X ^ N ∣ h_poly * F - 1 := by
  have h : IsCoprime (X : K[X]) F :=
    (Polynomial.irreducible_X).coprime_iff_not_dvd.mpr fun h => hF (Polynomial.X_dvd_iff.mp h)
  obtain ⟨a, b, hab⟩ := h.pow_left (m := N)
  exact ⟨b, -a, by linear_combination hab⟩

end Main

variable {K : Type} [Field K] [Infinite K] {M : finite_strict_complete_distance.{0} K} {F G : K[X]} {𝔟 : integral_element_structure M}

theorem sum_step_bound_coprime (hFG : IsCoprime F G) (hδ : 1 ≤ max_nat_degree F G) (hψ : reduce_modulo_place F G ((0 : K) : OnePoint K) = ((0 : K) : OnePoint K))
    {e : ℕ} (he : boundary_weight_probabilistic_independence_bounds ((0 : K) : OnePoint K) (max_nat_degree F G) (linear_combination_at_point (reduce_modulo_place F G ((0 : K) : OnePoint K)) F G) = e) (R : ℕ) (v : Fin e → M.F) (u : M.F)
    (hvu : ∀ j : ℕ, j < 2 * R → ∀ r : Fin e, ∀ k : ℕ, k < 2 * (e * R) → e * j + (r : ℕ) ≤ k →
      (v r).step ((R : ℝ) - (j : ℝ)) ≤ u.step (((e * R : ℕ) : ℝ) - (k : ℝ))) :
    ∑ r : Fin e, finite_strict_complete_distance.is_pow_of_succ (M := M) (𝔟.truncation_submodule (matrix_from_fin3 ((0 : K) : OnePoint K)) (2 * R) ⊓ reverse_window_sequence (v r) R) ≤
      finite_strict_complete_distance.is_pow_of_succ (M := M) ((generated_module_def F G (max_nat_degree F G) 𝔟).truncation_submodule (matrix_from_fin3 ((0 : K) : OnePoint K)) (2 * (e * R)) ⊓ reverse_window_sequence u (e * R)) := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact ENNReal.toReal_nonneg
  obtain ⟨hF, G', hG', h_pow_nonneg_4⟩ := std_consequences hψ he he0.ne'
  obtain ⟨h_poly, hinv⟩ := exists_inverse_mod_power hF (2 * (e * R) + 1)
  have hinv' : X ^ (2 * (e * R)) ∣ h_poly * F - 1 := (pow_dvd_pow X (Nat.le_succ _)).trans hinv
  have coeff_zero_nonzero : h_poly.coeff 0 ≠ 0 := by
    have h := Polynomial.X_pow_dvd_iff.mp hinv 0 (Nat.succ_pos _)
    rw [Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_one_zero, sub_eq_zero] at h
    exact left_ne_zero_of_mul_eq_one h
  set w₀ := G' * h_poly with w_zero_def
  have hw : G * h_poly = X ^ e * w₀ := by rw [hG', w_zero_def]; ring
  have hw₀ : w₀.coeff 0 ≠ 0 := by
    rw [w_zero_def, Polynomial.mul_coeff_zero]
    exact mul_ne_zero h_pow_nonneg_4 coeff_zero_nonzero
  obtain ⟨Ψ, hΨ⟩ := injective_mulvec_adjugate_exists w₀ hw₀ e R
  set A : Fin e → M.Sub (Fin (2 * R)) := fun r => 𝔟.truncation_submodule (matrix_from_fin3 ((0 : K) : OnePoint K)) (2 * R) ⊓ reverse_window_sequence (v r) R
    with hA
  set Φ := coeff_matrix_entry (X ^ e * w₀) e R (2 * (e * R)) with hΦ
  have h_det_bound : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A).map Φ ≤ reverse_window_sequence u (e * R) :=
    step_bound_matrix_image (dvd_mul_right _ _) v u hvu A fun r => inf_le_right
  have h_sum_eq_5 : (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A).map Φ ≤
      (generated_module_def F G (max_nat_degree F G) 𝔟).truncation_submodule (matrix_from_fin3 ((0 : K) : OnePoint K)) (2 * (e * R)) := by
    refine (sub_map_sup_bound _ A).trans (Finset.sup_le fun r _ => ?_)
    refine (matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ inf_le_left).trans ?_
    have := map_bound_at_zero_point 𝔟 (h_poly := h_poly) (by rw [hw]; exact dvd_mul_right _ _) hinv' r
    rwa [hw] at this
  calc ∑ r, finite_strict_complete_distance.is_pow_of_succ (M := M) (A r) = finite_strict_complete_distance.is_pow_of_succ (matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A : M.Sub (Fin (2 * R) × Fin e)) := (finite_strict_complete_distance.rank_of_pi_sub_eq_sum_rank A).symm
    _ = finite_strict_complete_distance.is_pow_of_succ (M := M) (((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A).map Φ).map Ψ) := by rw [matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp, hΨ, matroid_structure_entropy_decomposition_determinant_4.Sub.map_one_eq_self]
    _ ≤ finite_strict_complete_distance.is_pow_of_succ (M := M) ((matroid_structure_entropy_decomposition_determinant_4.Sub.iInf_mem_x A).map Φ) := finite_strict_complete_distance.rank_map_leq _ _
    _ ≤ _ := finite_strict_complete_distance.val_strictMono_x.monotone (le_inf h_sum_eq_5 h_det_bound)

end spectral_character_approximation.coprime_polynomial_existence.coefficient_matrix_invertibility
