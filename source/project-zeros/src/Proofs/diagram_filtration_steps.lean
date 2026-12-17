module
public import Proofs.step_infimum_distance_metric
public import Proofs.submodule_matrix_action
import Proofs.submodule_rank_reindex

@[expose] public section

open Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant
open normed_smul_metric_space
namespace matrix_step_filtration_foundations
namespace step_data_invariance_submodule
open matroid_structure_entropy_decomposition_determinant_4 matroid_structure_entropy_decomposition_determinant_4.Sub
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K} {k k' : ℕ}

def approximation_step_frobenius_approximation_convergence (D : matrix_step_function_data_structure M k) (v : Fin k) (j : ℕ) : M.Sub Unit := (D.z v).step (D.R v - j)

theorem monotone_of_structure (D : matrix_step_function_data_structure M k) (v : Fin k) : Monotone (approximation_step_frobenius_approximation_convergence D v) := fun _ _ hij =>
  (D.z v).anti (by gcongr)

theorem mem_D_basis_iff_existence {D : matrix_step_function_data_structure M k} {e : ℕ} {x : Fin e → M.W} :
    x ∈ (D.step_infimum_submodule e).1 ↔ ∀ v, x ∈ (submodule_map_by_matrix (D.g v) (approximation_step_frobenius_approximation_convergence D v) e).1 :=
  finite_strict_complete_distance.mem_iInf_submodule_iff_matroid_filtration_valuation (S := fun v => submodule_map_by_matrix (D.g v) (approximation_step_frobenius_approximation_convergence D v) e)

def update_rank_function (D : matrix_step_function_data_structure M k) (R : Fin k → ℕ) (h : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) :
    matrix_step_function_data_structure M k := { D with R := R, int := h }

theorem diagram_eq_of_fields_eq {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hz : D'.z = D.z) (hR : D'.R = D.R) :
    D' = D := by
  cases D; cases D'; subst hg hz hR; rfl

private theorem monotone_in_R_approximation_bounds_3 {N : finite_strict_complete_distance.{0} K} {z : N.F} {R R' : ℕ} (h : is_step_function_matrix_step_filtration_foundations z R) (hR : R ≤ R') :
    is_step_function_matrix_step_filtration_foundations z R' := by
  exact ⟨h.1, top_unique (h.2.1 ▸ z.anti (by gcongr)), le_bot_iff.1 (h.2.2 ▸ z.anti (by gcongr))⟩

theorem common_divisibility_bound_exists {N : finite_strict_complete_distance.{0} K} (D : matrix_step_function_data_structure M k) (D' : matrix_step_function_data_structure N k) :
    ∃ R : Fin k → ℕ, (∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) ∧ ∀ v, is_step_function_matrix_step_filtration_foundations (D'.z v) (R v) :=
  ⟨fun v => max (D.R v) (D'.R v), fun v => monotone_in_R_approximation_bounds_3 (D.int v) (le_max_left _ _),
    fun v => monotone_in_R_approximation_bounds_3 (D'.int v) (le_max_right _ _)⟩

theorem diagram_step_succ_at_incremented_vertex {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k} (boolean_component_weight : D'.R v = D.R v + 1)
    (hw : ∀ w ≠ v, D'.R w = D.R w) (e : ℕ) :
    D'.step_infimum_submodule (e + 1) = (D.step_infimum_submodule e).map (bidiagonal_matrix (D.g v 0 0) (D.g v 0 1) e) := by
  have almost_every : ∀ w ≠ v, approximation_step_frobenius_approximation_convergence D' w = approximation_step_frobenius_approximation_convergence D w := fun w hw' =>
    funext fun j => by simp only [approximation_step_frobenius_approximation_convergence, hz, hw w hw']
  have cons_le_sum_pairs : approximation_step_frobenius_approximation_convergence D' v 0 = ⊥ := by simpa [approximation_step_frobenius_approximation_convergence, hz, boolean_component_weight] using (D.int v).2.2
  have hvs : ∀ j, approximation_step_frobenius_approximation_convergence D' v (j + 1) = approximation_step_frobenius_approximation_convergence D v j := fun j => by simp [approximation_step_frobenius_approximation_convergence, hz, boolean_component_weight]
  have cone_witt_cond := fun w (hw' : w ≠ v) => monotone_truncation_identity (D.det w) (D.reduced_matrix_construction hw') (monotone_of_structure D w) e
  have integrality_under_hasse_derivative_property := shifted_sequence_map_decomposition (g := D.g v) cons_le_sum_pairs hvs e
  ext x
  rw [mem_D_basis_iff_existence, mem_map_iff_exists]
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_map_iff_exists.1 (integrality_under_hasse_derivative_property ▸ hg ▸ hx v)
    refine ⟨y, mem_D_basis_iff_existence.2 fun w => ?_, rfl⟩
    by_cases hw' : w = v
    · exact hw' ▸ hy
    · rw [← cone_witt_cond w hw', mem_preimage_iff_x]; simpa only [hg, almost_every w hw'] using hx w
  · rintro ⟨y, hy, rfl⟩ w
    rw [hg]
    by_cases hw' : w = v
    · subst hw'; rw [integrality_under_hasse_derivative_property]; exact ⟨y, mem_D_basis_iff_existence.1 hy w, rfl⟩
    · rw [almost_every w hw', ← mem_preimage_iff_x, cone_witt_cond w hw']; exact mem_D_basis_iff_existence.1 hy w

variable [Infinite K]

theorem diagram_bound_iff_step_bound {D : matrix_step_function_data_structure M k} {e : ℕ} {𝔟 : integral_element_structure M} : D.make_bound_element e ≤ 𝔟 ↔ D.step_infimum_submodule e ≤ 𝔟.b e :=
  ⟨fun h => (D.single_lower_le_upper_bound le_rfl).trans (integral_element_structure.le_iff_forall_b_le.1 h e), D.divided_power_le_basis⟩

theorem diagram_bound_congr {D : matrix_step_function_data_structure M k} {D' : matrix_step_function_data_structure M k'} {e : ℕ} (h : D'.step_infimum_submodule e = D.step_infimum_submodule e) :
    D'.make_bound_element e = D.make_bound_element e :=
  le_antisymm (diagram_bound_iff_step_bound.2 (h ▸ diagram_bound_iff_step_bound.1 le_rfl))
    (diagram_bound_iff_step_bound.2 (h ▸ diagram_bound_iff_step_bound.1 le_rfl))

private theorem step_invariant_under_rank_increment {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hz : D'.z = D.z) {v : Fin k}
    (boolean_component_weight : D'.R v = D.R v + 1) (hw : ∀ w ≠ v, D'.R w = D.R w) (hR : D'.total_rank_sum = D.total_rank_sum + 1) (a : ℝ) :
    D'.mk_step_function_data.step a = D.mk_step_function_data.step a := by
  show D'.make_bound_element (D'.top_index a) = D.make_bound_element (D.top_index a)
  have key : D'.top_index a = D.top_index a + 1 ∨ (D'.top_index a = 0 ∧ D.top_index a = 0) := by
    simp only [matrix_step_function_data_structure.top_index, hR]; push_cast; omega
  rcases key with hi | ⟨h0, k_nonneg⟩
  · rw [hi]
    have hl : (D.g v 0 0, D.g v 0 1) ≠ 0 := fun h0 => D.det v (by simp_all [Matrix.det_fin_two])
    have hG := diagram_step_succ_at_incremented_vertex hg hz boolean_component_weight hw (D.top_index a)
    refine le_antisymm (diagram_bound_iff_step_bound.2 ?_) (diagram_bound_iff_step_bound.2 ?_)
    · rw [hG, map_le_iff_le_comap_2, (D.make_bound_element _).sat _ _ _ hl]; exact diagram_bound_iff_step_bound.1 le_rfl
    · rw [← (D'.make_bound_element _).sat _ _ _ hl, ← map_le_iff_le_comap_2, ← hG]; exact diagram_bound_iff_step_bound.1 le_rfl
  · rw [h0, k_nonneg]
    exact integral_element_structure.ext (funext fun e' => (D'.diag_zero_eq_bot e').trans (D.diag_zero_eq_bot e').symm)

private theorem step_invariant_under_rank_domination (a : ℝ) {D D' : matrix_step_function_data_structure M k} (hg : D'.g = D.g) (hz : D'.z = D.z)
    (hle : D.R ≤ D'.R) : D'.mk_step_function_data.step a = D.mk_step_function_data.step a := by
  obtain ⟨n, h_matrix_eq⟩ : ∃ n, D'.total_rank_sum = D.total_rank_sum + n := Nat.exists_eq_add_of_le (Fintype.sum_mono hle)
  induction n generalizing D with
  | zero =>
    rw [diagram_eq_of_fields_eq hg hz (hle.eq_or_lt.resolve_right fun h =>
      (Fintype.sum_strictMono h).ne h_matrix_eq.symm).symm]
  | succ n ih =>
    obtain ⟨-, v, boolean_component_weight⟩ := Pi.lt_def.1 <| lt_of_le_of_ne hle fun h => by
      simp only [matrix_step_function_data_structure.total_rank_sum, h] at h_matrix_eq; omega
    let D₁ := update_rank_function D (D.R + Pi.single v 1) fun w => monotone_in_R_approximation_bounds_3 (D.int w) (Nat.le_add_right _ _)
    have e1 : D₁.total_rank_sum = D.total_rank_sum + 1 := by simp [D₁, update_rank_function, matrix_step_function_data_structure.total_rank_sum, Finset.sum_add_distrib]
    have hle₁ : D₁.R ≤ D'.R := fun w => by
      have := hle w
      by_cases h : w = v <;> simp [D₁, update_rank_function, h] <;> omega
    rw [ih (D := D₁) hg hz hle₁ (by omega)]
    exact step_invariant_under_rank_increment (D := D) (D' := D₁) (v := v) rfl rfl (by simp [D₁, update_rank_function])
      (fun w hw => by simp [D₁, update_rank_function, hw]) e1 a

theorem step_of_lifted_diagram_eq_original (D : matrix_step_function_data_structure M k) (R : Fin k → ℕ) (h : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) (a : ℝ) :
    (update_rank_function D R h).mk_step_function_data.step a = D.mk_step_function_data.step a := by
  let E := update_rank_function D (fun v => max (D.R v) (R v)) fun v => monotone_in_R_approximation_bounds_3 (D.int v) (le_max_left _ _)
  rw [← step_invariant_under_rank_domination a (D := update_rank_function D R h) (D' := E) rfl rfl fun v => le_max_right _ _,
    step_invariant_under_rank_domination a (D := D) (D' := E) rfl rfl fun v => le_max_left _ _]

theorem evaluation_of_lifted_diagram_eq_original (D : matrix_step_function_data_structure M k) (R : Fin k → ℕ) (h : ∀ v, is_step_function_matrix_step_filtration_foundations (D.z v) (R v)) (p : K × K) :
    (update_rank_function D R h).mk_step_function_data.support_pair p = D.mk_step_function_data.support_pair p := by
  unfold matrix_step_function_data_structure.mk_step_function_data; congr 2; exact funext (step_of_lifted_diagram_eq_original D R h)

end step_data_invariance_submodule
end matrix_step_filtration_foundations
end entropy_decomposition_determinant
