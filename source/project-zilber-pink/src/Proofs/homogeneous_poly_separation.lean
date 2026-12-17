module
public import Proofs.hermite_quadratic_form

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
namespace projective_line_submodule_rank
open normed_smul_metric_space katet_metric_space matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub finite_strict_complete_distance
variable {K : Type} [Field K]

theorem inverse_matrix_polynomial_values {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    cons_vector H (linear_combination_of_evaluations (H⁻¹ 0)) = X * C X ∧ cons_vector H (linear_combination_of_evaluations (H⁻¹ 1)) = X ∧ cons_vector H (linear_combination_of_evaluations (H⁻¹ 2)) = 1 := by
  have e : ∀ r, Matrix.vecMul (H⁻¹ r) H = (1 : Matrix (Fin 3) (Fin 3) K) r := fun r => by
    rw [← Matrix.mul_apply_eq_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hH)]
  refine ⟨?_, ?_, ?_⟩ <;> simp [is_linear_map, e]

theorem divisibility_product_one {A : Type} [CommRing A] {t a b : A} (ha : t ∣ a - 1) (hb : t ∣ b - 1) : t ∣ a * b - 1 := by
  convert dvd_add (hb.mul_left a) ha using 1
  ring

private theorem coeff_agree_mod_power {A : Type} [CommRing A] {G G' : A[X]} {q e : ℕ}
    (h : X ^ q ∣ G - G') (he : e < q) : G.coeff e = G'.coeff e := by
  simpa [sub_eq_zero] using X_pow_dvd_iff.1 h e he

theorem homogeneous_poly_separation {H H' : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) {l : Fin 3 → K}
    (h₁ : Matrix.vecMul l H 2 = 1) (h₀ : Matrix.vecMul l H' 2 = 0) (q : ℕ) :
    ∃ u : poly3 K, u.IsHomogeneous q ∧ X ^ q ∣ cons_vector H u - 1 ∧ X ∣ cons_vector H' u := by
  set m := linear_combination_of_evaluations (H⁻¹ 2)
  refine ⟨m ^ q - (m - linear_combination_of_evaluations l) ^ q, ?_, ?_, ?_⟩
  · convert ((row_poly_is_homogeneous_degree_one _).pow q).sub (((row_poly_is_homogeneous_degree_one _).sub (row_poly_is_homogeneous_degree_one _)).pow q) using 1
    simp
  · rw [map_sub, _root_.map_pow, _root_.map_pow, map_sub, (inverse_matrix_polynomial_values hH).2.2, is_linear_map, h₁]
    refine ⟨-(-C (C (Matrix.vecMul l H 0) * X + C (Matrix.vecMul l H 1))) ^ q, ?_⟩
    simp only [_root_.map_one]
    ring
  · refine dvd_trans ?_ (map_dvd (cons_vector H') (sub_dvd_pow_sub_pow m (m - linear_combination_of_evaluations l) q))
    simp [is_linear_map, h₀]

variable {P : Type} [Fintype P] [DecidableEq P] {H : P → Matrix (Fin 3) (Fin 3) K} (hH : ∀ x, (H x).det ≠ 0)
  (reduced_matrix_construction : ∀ x y, x ≠ y → ∃ l, Matrix.vecMul l (H x) 2 = 1 ∧ Matrix.vecMul l (H y) 2 = 0)
include hH reduced_matrix_construction

theorem homogeneous_poly_delta (q : ℕ) (x : P) : ∃ u : poly3 K, u.IsHomogeneous ((Fintype.card P - 1) * (q * q)) ∧
    ∀ y, X ^ q ∣ cons_vector (H y) u - if y = x then 1 else 0 := by
  have pair : ∀ y, y ≠ x → ∃ w : poly3 K, w.IsHomogeneous q ∧ X ^ q ∣ cons_vector (H x) w - 1 ∧ X ∣ cons_vector (H y) w :=
    fun y hy => (reduced_matrix_construction x y (Ne.symm hy)).elim fun _ h => homogeneous_poly_separation (hH x) h.1 h.2 q
  choose! w hw using pair
  refine ⟨∏ y ∈ Finset.univ.erase x, w y ^ q, ?_, fun z => ?_⟩
  · simpa [Finset.card_erase_of_mem, Finset.card_univ] using
      MvPolynomial.IsHomogeneous.prod (Finset.univ.erase x) (fun y => w y ^ q)
        (fun _ => q * q) fun y hy => (hw y (Finset.ne_of_mem_erase hy)).1.pow q
  rw [map_prod]
  split_ifs with hz
  · subst hz
    refine Finset.prod_induction _ (fun a => X ^ q ∣ a - 1) (fun _ _ => divisibility_product_one) (by simp) fun y hy => ?_
    rw [_root_.map_pow]
    exact dvd_trans (hw y (Finset.ne_of_mem_erase hy)).2.1 (by simpa using sub_dvd_pow_sub_pow _ (1 : K[X][X]) q)
  · rw [sub_zero, ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hz, Finset.mem_univ z⟩), _root_.map_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hw z hz).2.2 q) _

theorem matrix_split_idempotent (q : ℕ) {n : ℕ} (hn : (Fintype.card P - 1) * (q * q) + q ≤ n) :
    ∃ S : P → Matrix (spanning_communicator_condition n) (local_chart_data_theta_series_lie_algebra q) K, ∀ x y, quadratic_form_monomial_coefficient_matrix (H x) q n * S y = if x = y then 1 else 0 := by
  choose u hu h_j_comp_u using homogeneous_poly_delta hH reduced_matrix_construction q
  generalize (Fintype.card P - 1) * (q * q) = D at hn hu
  let F : P → local_chart_data_theta_series_lie_algebra q → poly3 K := fun y a =>
    u y * linear_combination_of_evaluations ((H y)⁻¹ 0) ^ (a.2 : ℕ) * linear_combination_of_evaluations ((H y)⁻¹ 1) ^ ((a.1 : ℕ) - a.2) * linear_combination_of_evaluations ((H y)⁻¹ 2) ^ (n - D - a.1)
  have hF : ∀ y a, (F y a).IsHomogeneous n := fun y a => by
    convert (((hu y).mul ((row_poly_is_homogeneous_degree_one _).pow _)).mul ((row_poly_is_homogeneous_degree_one _).pow _)).mul
      ((row_poly_is_homogeneous_degree_one _).pow _) using 1
    omega
  refine ⟨fun y => coeff_matrix_projective_line_submodule_rank (F y) n, fun x y => ?_⟩
  rw [homogeneous_component_identity _ _ (hF y)]
  ext a b
  simp only [quadratic_form_coefficient_matrix]
  rw [coeff_agree_mod_power (G' := if x = y then C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) else 0) ?_ a.1.2]
  · split_ifs with hxy
    · rw [coeff_C_mul_X_pow, Matrix.one_apply]
      obtain ⟨d, i⟩ := a
      obtain ⟨d', i'⟩ := b
      rcases eq_or_ne d d' with rfl | hd
      · simp [coeff_X_pow, Fin.ext_iff]
      · simp [hd, Fin.val_inj]
    · simp
  split_ifs with hxy
  · subst hxy
    obtain ⟨h0, h1, h2⟩ := inverse_matrix_polynomial_values (hH x)
    have hb : (b.2 : ℕ) ≤ b.1 := by omega
    have hp : (X * C X : K[X][X]) ^ (b.2 : ℕ) * X ^ ((b.1 : ℕ) - b.2) = C (X ^ (b.2 : ℕ)) * X ^ (b.1 : ℕ) := by
      rw [mul_pow, C_pow, mul_comm (X ^ (b.2 : ℕ) : K[X][X]), mul_assoc, ← pow_add, Nat.add_sub_cancel' hb]
    simp only [F, map_mul, _root_.map_pow, h0, h1, h2, one_pow, mul_one, mul_assoc, hp, ← sub_one_mul]
    exact dvd_mul_of_dvd_left (by simpa using h_j_comp_u x x) _
  · simp only [sub_zero, F, map_mul, _root_.map_pow]
    apply_rules [dvd_mul_of_dvd_left]
    simpa [hxy] using h_j_comp_u y x

end projective_line_submodule_rank
end entropy_decomposition_determinant.probabilistic_independence_bounds
