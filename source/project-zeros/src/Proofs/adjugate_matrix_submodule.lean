module
public import Proofs.step_function_degree_bounds
import Proofs.indicator_matrix_lattice
import Proofs.submodule_rank_reindex

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_4.Sub
variable {k : ℕ}

abbrev sigma_type_of_fin_pairs (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem card_fintype_eq_double_sum (R : Fin k → ℕ) : Fintype.card (sigma_type_of_fin_pairs R) = 2 * ∑ v, R v := by
  simp [sigma_type_of_fin_pairs, Fintype.card_sigma, Finset.mul_sum]

def co (parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (sigma_type_of_fin_pairs R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * matrix_from_poly_coeffs (parameterized_level_map i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (sigma_type_of_fin_pairs R) := singletons_iInf fun i => (z i.1).step (R i.1 - i.2)

private theorem matrix_map_cast_eq {ι κ : Type} (t : Matrix κ ι ℤ) : matrix_map_int_to_ring K t = t.map (Int.castRingHom K) := rfl

theorem adjugate_trunc_commute {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    matrix_map_int_to_ring K (trunc ℤ q e * matrix_from_poly_coeffs g.adjugate e) = trunc_times_inverse (matrix_map_int_to_ring K g) q e := by
  have hinv : (matrix_from_poly_coeffs (matrix_map_int_to_ring K g) e)⁻¹ = matrix_map_int_to_ring K (matrix_from_poly_coeffs g.adjugate e) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [matrix_map_cast_eq, matrix_map_cast_eq, ← matrix_fn_commutes_with_map, ← Matrix.map_mul, ← mul_anti,
      Matrix.adjugate_mul, hg, one_smul, matrix_fn_identity, Matrix.map_one _ (map_zero _) (map_one _)]
  have h_diag_approx : matrix_map_int_to_ring K (trunc ℤ q e) = trunc K q e := by
    ext
    simp [matrix_map_int_to_ring, trunc]
  rw [trunc_times_inverse, hinv, matrix_map_cast_eq, Matrix.map_mul, ← matrix_map_cast_eq, ← matrix_map_cast_eq, h_diag_approx]

variable (D : matrix_step_function_data_structure M k) {parameterized_level_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem co_reduce_entrywise (hg : ∀ v, D.g v = matrix_map_int_to_ring K (parameterized_level_map v)) (one : ∀ v, (parameterized_level_map v).det = 1) (e : ℕ) :
    matrix_map_int_to_ring K (co parameterized_level_map D.R e) = Matrix.of fun i j => trunc_times_inverse (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext ⟨v, j⟩ i
  rw [Matrix.of_apply, hg v, ← adjugate_trunc_commute (one v)]
  rfl

theorem decomposition_eval_eq_infimum (hg : ∀ v, D.g v = matrix_map_int_to_ring K (parameterized_level_map v)) (one : ∀ v, (parameterized_level_map v).det = 1) (e : ℕ) :
    D.step_infimum_submodule e = (lam D.z D.R).preimage_2 (matrix_map_int_to_ring K (co parameterized_level_map D.R e)) := by
  have key : ∀ x : Fin e → M.W, x ∈ ((lam D.z D.R).preimage_2 (matrix_map_int_to_ring K (co parameterized_level_map D.R e))).1 ↔
      ∀ v, x ∈ ((reverse_window_sequence (D.z v) (D.R v)).preimage_2 (trunc_times_inverse (D.g v) (2 * D.R v) e)).1 := fun x => by
    simp only [matroid_structure_entropy_decomposition_determinant_4.Sub.mem_preimage_iff_x, lam, reverse_window_sequence, matrix_step_filtration_foundations.pi_mem_iff_forall, Sigma.forall, base_tag_true, LinearMap.coe_mk,
      AddHom.coe_mk, co_reduce_entrywise D hg one, Matrix.of_apply]
  rw [matrix_step_function_data_structure.distance_function_infimum_formula]
  exact le_antisymm (fun x hx => (key x).2 fun v => iInf_le (fun w =>
    (reverse_window_sequence (D.z w) (D.R w)).preimage_2 (trunc_times_inverse (D.g w) (2 * D.R w) e)) v hx)
    (le_iInf fun v x hx => (key x).1 hx v)

theorem co_map_top_is_top (hg : ∀ v, D.g v = matrix_map_int_to_ring K (parameterized_level_map v)) (one : ∀ v, (parameterized_level_map v).det = 1) {e : ℕ} (he : 2 * D.total_rank_sum ≤ e) :
    (⊤ : M.Sub (Fin e)).map (matrix_map_int_to_ring K (co parameterized_level_map D.R e)) = ⊤ := by
  obtain ⟨e', rfl⟩ := Nat.exists_eq_add_of_le' (show ∑ v, 2 * D.R v ≤ e by
    rwa [← Finset.mul_sum])
  convert (pairwise_distinct_eigenvalue_matrix_construction (M := M) D.g D.det D.reduced_matrix_construction (fun v => 2 * D.R v) e').1 using 2
  exact congrArg (matroid_structure_entropy_decomposition_determinant_4.Sub.map · ⊤) (co_reduce_entrywise D hg one _)
end Field

theorem coeff_bound_linear_factor_matrix_submodule_construction_3 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have hm : ∀ j {c : ℤ}, |c| ≤ H → |p.coeff j * c| ≤ B * H := fun j c hc => by
    rw [abs_mul]; exact mul_le_mul (hp j) hc (abs_nonneg _) hB
  rcases i with _ | i <;>
    simp only [mul_add, ← mul_assoc, coeff_add, coeff_mul_C, coeff_mul_X, coeff_mul_X_zero, zero_add]
  · linarith [hm 0 hb, abs_nonneg (p.coeff 0 * b)]
  · linarith [abs_add_le (p.coeff i * a) (p.coeff (i + 1) * b), hm i ha, hm (i + 1) hb]

theorem coeff_bound_linear_power {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ (C a * X + C b), ← mul_assoc, pow_succ (2 * H), ← mul_assoc B]
    exact coeff_bound_linear_factor_matrix_submodule_construction_3 ih ha hb i

theorem entry_bound_matrix_submodule_construction {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |matrix_from_poly_coeffs g e i j| ≤ (2 * H) ^ (e - 1) := by
  have h := coeff_bound_linear_power (p := 1 * matrix_row_to_poly g 0 ^ (j : ℕ))
    (coeff_bound_linear_power (B := 1) (fun n => by rw [Polynomial.coeff_one]; split_ifs <;> simp)
      (hg 0 0) (hg 0 1) _) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_cancel' (by omega)] at h

open matroid_structure_entropy_decomposition_determinant_3 hiding X
variable {A : matroid_structure_entropy_decomposition_determinant_3} (E : bounded_matrix_family A k)
theorem E_matrix_entry_bound (v : Fin k) (i j : Fin 2) : |E.parameterized_level_map v i j| ≤ E.H := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (Finset.le_sup (f := fun q : Fin 2 × Fin 2 => (E.parameterized_level_map v q.1 q.2).natAbs)
    (Finset.mem_univ (i, j))).trans (E.bound v)

theorem H_at_least_one (hR : 1 ≤ E.total_rank_sum) : 1 ≤ E.H := by
  rcases k with _ | k
  · simp [matrix_step_filtration_foundations.matrix_step_function_data_structure.total_rank_sum] at hR
  by_contra! hH
  have hz : E.parameterized_level_map 0 = 0 := by
    ext i j
    simpa [show E.H = 0 by omega] using E_matrix_entry_bound E 0 i j
  simpa [hz] using E.one 0

theorem bound_matrix_submodule_construction (e : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (co E.parameterized_level_map E.R e)) ((2 * E.H) ^ (e - 1)) := by
  intro r j
  have hf := entry_bound_matrix_submodule_construction (g := (E.parameterized_level_map r.1).adjugate) (H := E.H) (fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simp [E_matrix_entry_bound E r.1]) e
  have hint : |co E.parameterized_level_map E.R e r j| ≤ (2 * (E.H : ℤ)) ^ (e - 1) := by
    simp only [co, Matrix.mul_apply, trunc, ite_mul, one_mul, zero_mul]
    by_cases hr : (r.2 : ℕ) < e
    · rw [Finset.sum_eq_single_of_mem ⟨r.2, hr⟩ (Finset.mem_univ _)
        fun a _ ha => ite_eq_right fun h => ha (Fin.ext h.symm), ite_eq_left rfl]
      exact hf _ j
    · rw [Finset.sum_eq_zero fun a _ => ite_eq_right fun h => hr (by omega), abs_zero]
      positivity
  simpa [matrix_map_int_to_ring] using (by exact_mod_cast hint : |((co E.parameterized_level_map E.R e r j : ℤ) : ℝ)| ≤ _)

theorem lam_satisfies_property : A.sub_module_closure_inductive (lam E.z E.R) := fintype_submodule_property fun i => (E.fin i.1).2 _

theorem red_lam_commute (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.field_map P (E.z v)) E.R := by
  rw [lam, lam, red_commutes_with_supr]
  rfl

theorem sum_Ioc_reindex_matrix_submodule_construction_3 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hx ⊢ <;> try omega
  · have h : ((((R : ℤ) - x).toNat : ℕ) : ℝ) = (R : ℝ) - x := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ R - x)
    rw [h, sub_sub_cancel]

theorem sum_neg_matrix_submodule_construction (d : entropy_structure A) (ν : geometric_data A) : d.degree_plus_weighted_log ν (lam E.z E.R) = ∑ v, -d.corrected_integral_def ν (E.z v) := by
  rw [lam, d.degree_of_direct_sum_decomposition ν (U := fun i : sigma_type_of_fin_pairs E.R => (E.z i.1).step ((E.R i.1 : ℝ) - ((i.2 : ℕ) : ℝ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.height_as_finite_sum_of_step ν (E.fin v) (E.int v), neg_neg, sum_Ioc_reindex_matrix_submodule_construction_3 (E.R v) fun a => d.degree_plus_weighted_log ν ((E.z v).step a),
    ← Fin.sum_univ_eq_sum_range (fun j => d.degree_plus_weighted_log ν ((E.z v).step ((E.R v : ℝ) - j)))]

end matrix_submodule_construction
end entropy_decomposition_determinant
