module

public import Proofs.step_projection_volume
public import Proofs.matrix_right_invertibility
public import Proofs.empty_module_8

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

private theorem coeff_binomial_divisibility (a b : A) (n k : ℕ) :
    b ^ (n - k) ∣ ((C a * X + C b) ^ n).coeff k := by
  induction n generalizing k with
  | zero => rcases k with _ | k <;> simp
  | succ n ih =>
    rw [pow_succ, mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
    rcases k with _ | k
    · simpa [pow_succ] using mul_dvd_mul (ih 0) (dvd_refl b)
    · rw [coeff_mul_X, coeff_mul_C]
      refine dvd_add (by simpa using (ih k).mul_right a) ?_
      refine (pow_dvd_pow b (by omega : n + 1 - (k + 1) ≤ n - (k + 1) + 1)).trans ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih (k + 1)) dvd_rfl

theorem matrix_entry_divisibility_eisenstein_lattice_construction (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ matrix_from_poly_coeffs g e i j := by
  unfold matrix_from_poly_coeffs matrix_row_to_poly
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => Dvd.dvd.mul_right ?_ _
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  exact (pow_dvd_pow _ (by omega)).trans (coeff_binomial_divisibility _ _ _ _)

theorem upper_triangular_entry_zero (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : matrix_from_poly_coeffs g e i j = 0 := by
  have hdvd := matrix_entry_divisibility_eisenstein_lattice_construction (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at hdvd

theorem upper_triangular_matrix_entry_formula (a c : A) (j i : Fin e) :
    matrix_from_poly_coeffs !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  simp only [matrix_from_poly_coeffs, matrix_row_to_poly]
  simp
  rw [← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def truncated_binomial_matrix (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * matrix_from_poly_coeffs !![1, a; 0, c] e

private theorem trunc_eq_castLE {q : ℕ} (h : q ≤ e) : trunc A q e = ite_choice A (Fin.castLE h) := by
  ext j i
  simp only [trunc, ite_choice, Fin.ext_iff, Fin.val_castLE, eq_comm]

theorem trunc_mul_selects_rows {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  simp [trunc_eq_castLE h, Matrix.mul_apply, ite_choice]

theorem truncated_binomial_entry_formula {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    truncated_binomial_matrix a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [truncated_binomial_matrix, trunc_mul_selects_rows h, upper_triangular_matrix_entry_formula]
  rfl

theorem cast_int_to_rat {q : ℕ} (h : q ≤ e) (a c : ℕ) :
    matrix_map_int_to_ring ℚ (truncated_binomial_matrix (a : ℤ) c q e) = truncated_binomial_matrix (a : ℚ) c q e := by
  ext j i
  simp [matrix_map_int_to_ring, truncated_binomial_entry_formula h]

theorem entry_divisibility {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (truncated_binomial_matrix a c q e * matrix_from_poly_coeffs g e) j i := by
  have hg : (g * !![1, a; 0, c]) 0 1 = g 0 0 * a + g 0 1 * c := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [truncated_binomial_matrix, Matrix.mul_assoc, ← mul_anti, trunc_mul_selects_rows h, ← hg]
  exact matrix_entry_divisibility_eisenstein_lattice_construction (j.castLE h) i

end Ring

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem sup_map_matrix_inequality {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (singletons_iInf U).map t ≤ singletons_iInf V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_mem_iff_forall V _).2 fun k => ?_
  simp only [mulVec_apply_x]
  rw [← Finset.sum_fn]
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases hki : t k i = 0
  · simp only [hki, zero_smul]
    exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ (t k i) (h k i hki ((pi_mem_iff_forall U x).1 hx i))

def galois_equivariance_basis_repr (z : M.F) (R e : ℕ) : M.Sub (Fin e) := singletons_iInf fun j : Fin e => z.step (R - j)
def slope_at_prime (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) :=
  (galois_equivariance_basis_repr z R e).map (matrix_from_poly_coeffs g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem bool_fin_index_equals_step_submodule : slope_at_prime 1 z R e = galois_equivariance_basis_repr z R e := by
  simp [slope_at_prime, matrix_fn_identity]

theorem main_lemma_large (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    slope_at_prime g' z R e ≤ slope_at_prime g z R e := by
  have hτ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-(g.det)⁻¹) * h
  unfold slope_at_prime
  rw [← Matrix.nonsing_inv_mul_cancel_right g g' (isUnit_iff_ne_zero.2 hg), mul_anti,
    ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp]
  exact matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_mono _ (sup_map_matrix_inequality fun _ _ hki => z.anti (sub_le_sub_left (Nat.cast_le.2
    (not_lt.1 fun hlt => hki (upper_triangular_entry_zero hτ hlt))) _))

theorem transformed_step_submodule_eq (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    slope_at_prime g' z R e = slope_at_prime g z R e :=
  le_antisymm (main_lemma_large hg h) (main_lemma_large hg' (by linear_combination -h))

theorem mul_equivariance (hγ : γ.det ≠ 0) : (slope_at_prime (g * γ) z R e).preimage_2 (matrix_from_poly_coeffs γ e) = slope_at_prime g z R e := by
  have hu : IsUnit (matrix_from_poly_coeffs γ e).det := isUnit_iff_ne_zero.2 (matrix_map_det_nonzero hγ e)
  unfold slope_at_prime
  rw [mul_anti, ← matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_map_comp,
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_map_eq_comap_of_inverse_submodule_lattice_operations_3 (Matrix.mul_nonsing_inv _ hu) (Matrix.nonsing_inv_mul _ hu),
    matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose, Matrix.nonsing_inv_mul _ hu, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_one_eq_self_matrix_split_and_selection]

theorem eq_trunc_pullback (hz : is_step_function_matrix_step_filtration_foundations z R) (he : 2 * R ≤ e) :
    galois_equivariance_basis_repr z R e = (reverse_window_sequence z R).preimage_2 (trunc K (2 * R) e) := by
  ext x
  rw [trunc_eq_castLE he, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_of_linearMap_mem, reverse_window_sequence, pi_mem_iff_forall, galois_equivariance_basis_repr, pi_mem_iff_forall]
  refine ⟨fun hx i => by simpa using hx (i.castLE he), fun hx j => ?_⟩
  by_cases hj : (j : ℕ) < 2 * R
  · simpa using hx ⟨j, hj⟩
  · have hle : (2 * R : ℝ) ≤ (j : ℕ) := by exact_mod_cast not_lt.1 hj
    have htop : z.step (R - j) = ⊤ :=
      top_unique (hz.2.1.symm.le.trans (z.anti (by linarith)))
    rw [htop]
    trivial

theorem eq_pullback {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a])
    (hz : is_step_function_matrix_step_filtration_foundations z R) (he : 2 * R ≤ e) :
    slope_at_prime g z R e = (reverse_window_sequence z R).preimage_2 (truncated_binomial_matrix a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]; simpa using hc
  have h0 : (g * !![1, a; 0, c]) 0 1 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, h, mul_comm]
  have det_bound_divisibility : (g * !![1, a; 0, c]).det ≠ 0 := by simpa [Matrix.det_mul] using mul_ne_zero hg hγ
  rw [truncated_binomial_matrix, ← mul_equivariance (g := g) hγ, transformed_step_submodule_eq (g := 1) (by simp) det_bound_divisibility (by rw [h0]; simp),
    bool_fin_index_equals_step_submodule, eq_trunc_pullback hz he, matroid_structure_entropy_decomposition_determinant_4.Sub.sub_comap_compose]

variable {k : ℕ} {D D' : matrix_step_function_data_structure M k}

theorem decomposition_eval_eq_infimum (D : matrix_step_function_data_structure M k) (e : ℕ) : D.step_infimum_submodule e = ⨅ v, slope_at_prime (D.g v) (D.z v) (D.R v) e := rfl

theorem congruence_eisenstein_lattice_construction (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.step_infimum_submodule e = D.step_infimum_submodule e := by
  rw [decomposition_eval_eq_infimum, decomposition_eval_eq_infimum, hz, hR]
  exact iInf_congr fun v => transformed_step_submodule_eq (D.det v) (D'.det v)
    (by simp [hg v, mul_comm])

theorem preserved_properties_under_equal_data (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R)
    {p : K × K} (hp : D.twisted_all_steps_in_complement p) : D'.twisted_all_steps_in_complement p ∧ D'.support_pair p = D.support_pair p := by
  have hoff : D'.twisted_all_steps_in_complement p :=
    ⟨hp.1, fun v => by simpa only [matrix_step_function_data_structure.integral_step_def, congrFun (hg v) 0, congrFun (hg v) 1] using hp.2 v⟩
  have hidx : D'.top_index = D.top_index := funext fun a => by simp only [matrix_step_function_data_structure.top_index, matrix_step_function_data_structure.total_rank_sum, hR]
  refine ⟨hoff, step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)⟩
  rw [D'.step_map_divisor_eval hoff, D.step_map_divisor_eval hp, hidx, congruence_eisenstein_lattice_construction hg hz hR]

theorem recursive_decomposition_of (D : matrix_step_function_data_structure M (k + 1)) (D₀ : matrix_step_function_data_structure M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.step_infimum_submodule e = D₀.step_infimum_submodule e ⊓ slope_at_prime (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have h₀ : ∀ v, slope_at_prime (D₀.g v) (D₀.z v) (D₀.R v) e =
      slope_at_prime (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e := fun v => by
    rw [hz, hR]
    exact transformed_step_submodule_eq (D.det _) (D₀.det v) (by simp [hg v, mul_comm])
  rw [decomposition_eval_eq_infimum, decomposition_eval_eq_infimum]
  simp only [h₀]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  induction v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem cardinality_formula_for (D : matrix_step_function_data_structure M k) (he : 2 * D.total_rank_sum ≤ e) :
    finite_strict_complete_distance.is_pow_of_succ (D.step_infimum_submodule e) = (e - 2 * D.total_rank_sum) * M.top_val + ∑ v, ((D.z v).step_mean + D.R v * M.top_val) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.degree_of_module_equals_linear_plus_sum d]
  push_cast
  ring

theorem cardinality_of_eisenstein_lattice_construction (hz : is_step_function_matrix_step_filtration_foundations z R) : finite_strict_complete_distance.is_pow_of_succ (reverse_window_sequence z R) = z.step_mean + R * M.top_val := by
  rw [hz.eq_integral_step, reverse_window_sequence, card_pi_unit_eq_sum, Finset.sum_range]

end eisenstein_lattice_construction
end entropy_decomposition_determinant
