module

public import Proofs.stepped_point_degree_decomposition
public import Proofs.matrix_right_inverse
public import Proofs.empty_module_8

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub

section Ring
variable {A : Type} [CommRing A] {g : Matrix (Fin 2) (Fin 2) A} {e : ℕ}

theorem binomial_divisibility (i j : Fin e) : g 0 1 ^ ((j : ℕ) - i) ∣ matrix_to_companion_matrix g e i j := by
  rw [matrix_to_companion_matrix, coeff_mul]
  refine Finset.dvd_sum fun p hp => Dvd.dvd.mul_right ?_ _
  have hp : p.1 ≤ i := Nat.le.intro (by simpa using hp)
  rw [matrix_row_to_poly, add_pow, finsetSum_coeff]
  refine Finset.dvd_sum fun m _ => ?_
  rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, coeff_mul_C, coeff_C_mul, coeff_X_pow]
  split_ifs with h
  · exact ((pow_dvd_pow _ (by omega)).mul_left _).mul_right _
  · simp

theorem binomial_vanishing (h : g 0 1 = 0) {i j : Fin e} (hij : i < j) : matrix_to_companion_matrix g e i j = 0 := by
  have := binomial_divisibility (g := g) i j
  rwa [h, zero_pow (Nat.sub_ne_zero_of_lt hij), zero_dvd_iff] at this

theorem binomial_matrix_entry_formula (a c : A) (j i : Fin e) :
    matrix_to_companion_matrix !![1, a; 0, c] e j i = a ^ ((i : ℕ) - j) * (i : ℕ).choose j * c ^ (e - 1 - i) := by
  have l : matrix_row_to_poly !![1, a; 0, c] 0 = X + C a := by simp [matrix_row_to_poly]
  have l' : matrix_row_to_poly !![1, a; 0, c] 1 = C c := by simp [matrix_row_to_poly]
  rw [matrix_to_companion_matrix, l, l', ← C_pow, coeff_mul_C, coeff_X_add_C_pow]

def truncated_binomial_matrix (a c : A) (q e : ℕ) : Matrix (Fin q) (Fin e) A := trunc A q e * matrix_to_companion_matrix !![1, a; 0, c] e

theorem trunc_mul_entry {q : ℕ} (h : q ≤ e) {ι : Type} (t : Matrix (Fin e) ι A) (j : Fin q) (i : ι) :
    (trunc A q e * t) j i = t (j.castLE h) i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (j.castLE h) (fun k _ hk => ?_) (by simp)]
  · simp [trunc]
  · rw [trunc, ite_eq_right fun e => hk (Fin.ext e.symm), zero_mul]

theorem truncated_binomial_entry_formula {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    truncated_binomial_matrix a c q e j i = a ^ (i.1 - j.1) * i.1.choose j * c ^ (e - 1 - i) := by
  rw [truncated_binomial_matrix, trunc_mul_entry h, binomial_matrix_entry_formula]
  rfl

theorem truncated_binomial_coe_int {q : ℕ} (h : q ≤ e) (a c : ℕ) : matrix_map_int_to_ring ℚ (truncated_binomial_matrix (a : ℤ) c q e) = truncated_binomial_matrix (a : ℚ) c q e := by
  ext j i
  simp [truncated_binomial_entry_formula h]

theorem truncated_binomial_product_divisibility {q : ℕ} (h : q ≤ e) (a c : A) (j : Fin q) (i : Fin e) :
    (g 0 0 * a + g 0 1 * c) ^ (i.1 - j.1) ∣ (truncated_binomial_matrix a c q e * matrix_to_companion_matrix g e) j i := by
  rw [truncated_binomial_matrix, Matrix.mul_assoc, ← charpoly_mul_reversal, trunc_mul_entry h]
  simpa [Matrix.mul_apply] using binomial_divisibility (g := g * !![1, a; 0, c]) (j.castLE h) i
end Ring

variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem constant_submodule_map_le {t : Matrix κ ι K} {U : ι → M.Sub Unit} {V : κ → M.Sub Unit}
    (h : ∀ k i, t k i ≠ 0 → U i ≤ V k) : (singletons_iInf U).map t ≤ singletons_iInf V := by
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_sub_mem_iff _ _).2 fun k => ?_
  have : (fun _ : Unit => base_tag_true M.W t x k) = ∑ i, t k i • fun _ : Unit => x i := by
    funext; simp [mulVec_apply_x]
  rw [this]
  refine (V k).1.sum_mem fun i _ => ?_
  by_cases hi : t k i = 0
  · rw [hi, zero_smul]; exact (V k).1.zero_mem
  · exact (V k).1.smul_mem _ (h k i hi ((pi_sub_mem_iff _ _).1 hx i))

def step_submodule_eisenstein_lattice_construction (z : M.F) (R e : ℕ) : M.Sub (Fin e) := singletons_iInf fun j : Fin e => z.step (R - j)
def pair_index_to_nat (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R e : ℕ) : M.Sub (Fin e) := (step_submodule_eisenstein_lattice_construction z R e).map (matrix_to_companion_matrix g e)

variable {g g' γ : Matrix (Fin 2) (Fin 2) K} {z : M.F} {R e : ℕ}

theorem transformed_step_submodule_identity : pair_index_to_nat 1 z R e = step_submodule_eisenstein_lattice_construction z R e := by rw [pair_index_to_nat, charpoly_one_x, matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_one]

theorem transformed_step_submodule_le (hg : g.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) : pair_index_to_nat g' z R e ≤ pair_index_to_nat g z R e := by
  have e₁ : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right g g' hg.isUnit).symm
  have e₂ : (g' * g⁻¹) 0 1 = 0 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.mul_smul]
    simp [Matrix.mul_apply, h]
  rw [pair_index_to_nat, e₁, charpoly_mul_reversal, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map]
  refine sub_map_mono _ (constant_submodule_map_le fun k i hk => z.anti (sub_le_sub_left ?_ _))
  exact_mod_cast not_lt.1 fun hlt => hk (binomial_vanishing e₂ hlt)

theorem transformed_step_submodule_eq (hg : g.det ≠ 0) (hg' : g'.det ≠ 0) (h : g' 0 0 * g 0 1 = g' 0 1 * g 0 0) :
    pair_index_to_nat g' z R e = pair_index_to_nat g z R e :=
  le_antisymm (transformed_step_submodule_le hg h) (transformed_step_submodule_le hg' (by linear_combination -h))

theorem transformed_step_submodule_mul_equiv (hγ : γ.det ≠ 0) : (pair_index_to_nat (g * γ) z R e).reindex_T (matrix_to_companion_matrix γ e) = pair_index_to_nat g z R e := by
  rw [pair_index_to_nat, charpoly_mul_reversal, ← matroid_structure_entropy_decomposition_determinant_2.Sub.sub_map_map, sub_comap_map,
    sub_comap_bot_eq_bot (Matrix.nonsing_inv_mul _ (charpoly_det_nonzero hγ e).isUnit), sup_bot_eq, pair_index_to_nat]

theorem step_submodule_trunc_eq (hz : is_step_function_matrix_step_filtration_foundations z R) (he : 2 * R ≤ e) : step_submodule_eisenstein_lattice_construction z R e = (reverse_window_sequence z R).reindex_T (trunc K (2 * R) e) := by
  have trunc_cast_le_explicit : ∀ x : Fin e → M.W, base_tag_true M.W (trunc K (2 * R) e) x = fun j => x (j.castLE he) := fun x =>
    matrix_vecMul_of_selection_matrix _ _ (fun j => by simp [trunc]) (fun j i h => by simpa [trunc] using fun e => h (Fin.ext e.symm)) x
  refine sub_ext_iff_mem fun x => ?_
  rw [mem_sub_comap, trunc_cast_le_explicit, step_submodule_eisenstein_lattice_construction, reverse_window_sequence, pi_sub_mem_iff, pi_sub_mem_iff]
  refine ⟨fun h j => h (j.castLE he), fun h j => ?_⟩
  rcases lt_or_ge (j : ℕ) (2 * R) with hj | hj
  · exact h ⟨j, hj⟩
  · have hj : 2 * (R : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    rw [top_le_iff.1 (hz.2.1.ge.trans (z.anti (show (R : ℝ) - (j : ℕ) ≤ -R by linarith)))]
    exact top_sub_contains_all _

theorem transformed_step_submodule_specific_matrix {a c : K} (hc : c ≠ 0) (hg : g.det ≠ 0) (h : g 0 = ![c, -a]) (hz : is_step_function_matrix_step_filtration_foundations z R)
    (he : 2 * R ≤ e) : pair_index_to_nat g z R e = (reverse_window_sequence z R).reindex_T (truncated_binomial_matrix a c (2 * R) e) := by
  have hγ : (!![1, a; 0, c] : Matrix (Fin 2) (Fin 2) K).det ≠ 0 := by simpa using hc
  rw [← transformed_step_submodule_mul_equiv hγ, truncated_binomial_matrix, ← sub_comap_comap, ← step_submodule_trunc_eq hz he, ← transformed_step_submodule_identity,
    transformed_step_submodule_eq (g := 1) (by simp) (by rw [Matrix.det_mul]; exact mul_ne_zero hg hγ)]
  simp [Matrix.mul_apply, h, mul_comm]

variable {k : ℕ} {D D' : matrix_step_function_data_structure M k}

theorem decomposition_eval_eq_infimum (D : matrix_step_function_data_structure M k) (e : ℕ) : D.step_infimum_submodule e = ⨅ v, pair_index_to_nat (D.g v) (D.z v) (D.R v) e := rfl

theorem decomposition_eval_congr (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) (e : ℕ) :
    D'.step_infimum_submodule e = D.step_infimum_submodule e := by
  rw [decomposition_eval_eq_infimum, decomposition_eval_eq_infimum, hz, hR]
  exact iInf_congr fun v => transformed_step_submodule_eq (D.det v) (D'.det v) (by rw [hg, mul_comm])

theorem decomposition_membership_preserved (hg : ∀ v, D'.g v 0 = D.g v 0) (hz : D'.z = D.z) (hR : D'.R = D.R) {p : K × K} (hp : D.twisted_all_steps_in_complement p) :
    D'.twisted_all_steps_in_complement p ∧ D'.support_pair p = D.support_pair p := by
  have hp' : D'.twisted_all_steps_in_complement p := ⟨hp.1, fun v => by rw [matrix_step_function_data_structure.linear_2, hg]; exact hp.2 v⟩
  refine ⟨hp', step_function_structure_entropy_decomposition_determinant.ext (funext fun a => ?_)⟩
  have idx : D'.top_index a = D.top_index a := by rw [matrix_step_function_data_structure.top_index, matrix_step_function_data_structure.total_rank_sum, hR]; rfl
  rw [D'.step_map_divisor_eval hp', D.step_map_divisor_eval hp, decomposition_eval_congr hg hz hR, idx]

theorem decomposition_succ_eval_eq (D : matrix_step_function_data_structure M (k + 1)) (D₀ : matrix_step_function_data_structure M k) (hg : ∀ v, D₀.g v 0 = D.g v.castSucc 0)
    (hz : ∀ v, D₀.z v = D.z v.castSucc) (hR : ∀ v, D₀.R v = D.R v.castSucc) (e : ℕ) :
    D.step_infimum_submodule e = D₀.step_infimum_submodule e ⊓ pair_index_to_nat (D.g (Fin.last k)) (D.z (Fin.last k)) (D.R (Fin.last k)) e := by
  have T_r_determine_point : ∀ v, pair_index_to_nat (D₀.g v) (D₀.z v) (D₀.R v) e = pair_index_to_nat (D.g v.castSucc) (D.z v.castSucc) (D.R v.castSucc) e :=
    fun v => by rw [hz, hR]; exact transformed_step_submodule_eq (D.det _) (D₀.det v) (by rw [hg, mul_comm])
  rw [decomposition_eval_eq_infimum, decomposition_eval_eq_infimum]
  simp only [T_r_determine_point]
  refine le_antisymm (le_inf (le_iInf fun v => iInf_le _ _) (iInf_le _ _)) (le_iInf fun v => ?_)
  cases v using Fin.lastCases
  exacts [inf_le_right, inf_le_left.trans (iInf_le _ _)]

theorem decomposition_eval_cardinality_formula (D : matrix_step_function_data_structure M k) (he : 2 * D.total_rank_sum ≤ e) :
    finite_strict_complete_distance.log_cubed_bound (D.step_infimum_submodule e) = (e - 2 * D.total_rank_sum) * M.top_val + ∑ v, ((D.z v).step_mean + D.R v * M.top_val) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  rw [D.norm_divisor_shifted_formula_public]
  push_cast
  ring

theorem step_submodule_cardinality_formula (hz : is_step_function_matrix_step_filtration_foundations z R) : finite_strict_complete_distance.log_cubed_bound (reverse_window_sequence z R) = z.step_mean + R * M.top_val := by
  rw [reverse_window_sequence, rank_iSup_family, hz.F_image_has_zero_mean, ← Fin.sum_univ_eq_sum_range fun i => finite_strict_complete_distance.log_cubed_bound (z.step (R - i))]

end eisenstein_lattice_construction
end entropy_decomposition_determinant
