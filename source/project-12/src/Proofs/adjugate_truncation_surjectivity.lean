module

public import Proofs.degree_truncation_shift
import Proofs.indicator_matrix_submodule
import Proofs.submodule_rank_invariance

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace matrix_submodule_construction
open matrix_step_filtration_foundations matroid_structure_entropy_decomposition_determinant_2.Sub
variable {k : ℕ}

abbrev sigma_type_of_fin_pairs (R : Fin k → ℕ) : Type := Σ v, Fin (2 * R v)

theorem sigma_type_card (R : Fin k → ℕ) : Fintype.card (sigma_type_of_fin_pairs R) = 2 * ∑ v, R v := by
  simp [Finset.mul_sum]

def co (degree_shifted_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (R : Fin k → ℕ) (e : ℕ) : Matrix (sigma_type_of_fin_pairs R) (Fin e) ℤ :=
  fun i j => (trunc ℤ (2 * R i.1) e * matrix_to_companion_matrix (degree_shifted_map i.1).adjugate e) i.2 j

section Field
variable {K : Type} [Field K] {M : finite_strict_complete_distance.{0} K}

def lam (z : Fin k → M.F) (R : Fin k → ℕ) : M.Sub (sigma_type_of_fin_pairs R) := singletons_iInf fun i => (z i.1).step (R i.1 - i.2)

theorem adjugate_trunc_commutes {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) (q e : ℕ) :
    matrix_map_int_to_ring K (trunc ℤ q e * matrix_to_companion_matrix g.adjugate e) = truncated_inverse_product (matrix_map_int_to_ring K g) q e := by
  have inv : matrix_to_companion_matrix g.adjugate e * matrix_to_companion_matrix g e = 1 := by
    rw [← charpoly_mul_reversal, Matrix.mul_adjugate, hg, one_smul, charpoly_one_x]
  have inv_mapped := congrArg (fun t => t.map (Int.castRingHom K)) inv
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), charpoly_map_commute _ g] at inv_mapped
  have cut : (trunc ℤ q e).map (Int.castRingHom K) = trunc K q e := by
    ext i j
    simp [trunc]
  rw [truncated_inverse_product, ← cut]
  exact (Matrix.map_mul (f := Int.castRingHom K)).trans (congrArg _ (Matrix.inv_eq_left_inv inv_mapped).symm)

variable (D : matrix_step_function_data_structure M k) {degree_shifted_map : Fin k → Matrix (Fin 2) (Fin 2) ℤ}

theorem co_map_eq_coefficient (hg : ∀ v, D.g v = matrix_map_int_to_ring K (degree_shifted_map v)) (one : ∀ v, (degree_shifted_map v).det = 1) (e : ℕ) :
    matrix_map_int_to_ring K (co degree_shifted_map D.R e) = Matrix.of fun i j => truncated_inverse_product (D.g i.1) (2 * D.R i.1) e i.2 j := by
  ext i j
  rw [Matrix.of_apply, hg, ← adjugate_trunc_commutes (one i.1)]
  rfl

theorem decomposition_eval_eq_infimum (hg : ∀ v, D.g v = matrix_map_int_to_ring K (degree_shifted_map v)) (one : ∀ v, (degree_shifted_map v).det = 1) (e : ℕ) :
    D.atom_for_index_i e = (lam D.z D.R).reindex_T (matrix_map_int_to_ring K (co degree_shifted_map D.R e)) := by
  refine sub_ext_iff_mem fun x => ?_
  simp only [D.as_valuation_composition, co_map_eq_coefficient D hg one, finite_strict_complete_distance.mem_iinf_iff_forall, mem_sub_comap, reverse_window_sequence, lam, pi_sub_mem_iff, Sigma.forall]
  rfl

theorem co_map_surjective (hg : ∀ v, D.g v = matrix_map_int_to_ring K (degree_shifted_map v)) (one : ∀ v, (degree_shifted_map v).det = 1) {e : ℕ} (he : 2 * D.total_rank_sum ≤ e) :
    (⊤ : M.Sub (Fin e)).map (matrix_map_int_to_ring K (co degree_shifted_map D.R e)) = ⊤ := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + ∑ v, 2 * D.R v :=
    ⟨e - 2 * D.total_rank_sum, by rw [← Finset.mul_sum]; exact (Nat.sub_add_cancel he).symm⟩
  rw [co_map_eq_coefficient D hg one]
  exact (pairwise_distinct_slopes_kernel D.g D.det D.reduced_matrix_construction (fun v => 2 * D.R v) e).1
end Field

theorem coeff_bound_linear_factor_matrix_submodule_construction_2 {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (i : ℕ) : |(p * (C a * X + C b)).coeff i| ≤ B * (2 * H) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hp 0)
  have term : ∀ {c : ℤ} (_ : |c| ≤ H) j, |p.coeff j * c| ≤ B * H := fun hc j =>
    (abs_mul _ _).trans_le (mul_le_mul (hp j) hc (abs_nonneg _) hB)
  have shifted_polynomial_map : |(p * C a * X).coeff i| ≤ B * H := by
    cases i with
    | zero => simpa using mul_nonneg hB ((abs_nonneg _).trans ha)
    | succ i => simpa only [coeff_mul_X, coeff_mul_C] using term ha i
  rw [mul_add, ← mul_assoc, coeff_add, coeff_mul_C]
  linarith [abs_add_le ((p * C a * X).coeff i) (p.coeff i * b), term hb i]

theorem coeff_bound_power_linear_factor {p : ℤ[X]} {B H a b : ℤ} (hp : ∀ i, |p.coeff i| ≤ B) (ha : |a| ≤ H) (hb : |b| ≤ H)
    (n i : ℕ) : |(p * (C a * X + C b) ^ n).coeff i| ≤ B * (2 * H) ^ n := by
  induction n generalizing i with
  | zero => simpa using hp i
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
    exact coeff_bound_linear_factor_matrix_submodule_construction_2 ih ha hb i

theorem trunc_entry_bound {g : Matrix (Fin 2) (Fin 2) ℤ} {H : ℤ} (hg : ∀ i j, |g i j| ≤ H) (e : ℕ) (i j : Fin e) :
    |matrix_to_companion_matrix g e i j| ≤ (2 * H) ^ (e - 1) := by
  have one : ∀ i, |(1 : ℤ[X]).coeff i| ≤ 1 := fun i => by
    rw [coeff_one]
    split_ifs <;> simp
  have h := coeff_bound_power_linear_factor (coeff_bound_power_linear_factor one (hg 0 0) (hg 0 1) j) (hg 1 0) (hg 1 1) (e - 1 - j) i
  rwa [one_mul, one_mul, ← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt j.2)] at h

open adelic_structure hiding X
variable {A : adelic_structure} (E : bounded_matrix_family A k)

theorem matrix_coefficient_bound_height_and_prime_bounds (v : Fin k) (i j : Fin 2) : |E.degree_shifted_map v i j| ≤ E.H := by
  have le : (E.degree_shifted_map v i j).natAbs ≤ matrix_max_abs_entry (E.degree_shifted_map v) :=
    Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.degree_shifted_map v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
  rw [Int.abs_eq_natAbs]
  exact_mod_cast le.trans (E.bound v)

theorem height_at_least_one_height_and_prime_bounds (hR : 1 ≤ E.total_rank_sum) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  refine Nat.one_le_iff_ne_zero.2 fun h => ?_
  have zero : E.degree_shifted_map v = 0 := by
    ext i j
    simpa [h] using matrix_coefficient_bound_height_and_prime_bounds E v i j
  simpa [zero] using E.one v

theorem co_rational_bound (e : ℕ) : matrix_bounded_by_entropy_decomposition_determinant (matrix_map_int_to_ring ℚ (co E.degree_shifted_map E.R e)) ((2 * E.H) ^ (e - 1)) := by
  rintro ⟨v, i⟩ j
  have adj : ∀ a b, |(E.degree_shifted_map v).adjugate a b| ≤ E.H := fun a b => by
    rw [Matrix.adjugate_fin_two]
    fin_cases a <;> fin_cases b <;> simpa using matrix_coefficient_bound_height_and_prime_bounds E v _ _
  have int : |co E.degree_shifted_map E.R e ⟨v, i⟩ j| ≤ (2 * E.H) ^ (e - 1) := by
    rw [co, Matrix.mul_apply]
    by_cases h : (i : ℕ) < e
    · rw [Finset.sum_eq_single ⟨i, h⟩ (fun a _ ha => by simp [trunc, Fin.val_ne_iff.2 ha.symm]) (by simp)]
      simpa [trunc] using trunc_entry_bound adj e _ j
    · rw [Finset.sum_eq_zero fun a _ => by simp [trunc, (a.2.trans_le (not_lt.1 h)).ne'], abs_zero]
      positivity
  simp only [Matrix.map_apply]
  exact_mod_cast int

theorem lam_satisfies_property : A.sub_module_closure_inductive (lam E.z E.R) := vanishing_pi_subunit fun i => (E.fin i.1).2 _

theorem red_commutes_lam (P : Nat.Primes) : A.red P (lam E.z E.R) = lam (fun v => A.res_functorial_map P (E.z v)) E.R := red_commutes_with_sup_iInf P _

theorem sum_Ioc_eq_sum_fin (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f (R - j) := by
  refine Finset.sum_nbij' (fun i => (R - i).toNat) (fun j => R - j) (fun i hi => ?_) (fun j hj => ?_)
    (fun i hi => ?_) (fun j _ => by simp) fun i hi => ?_
  all_goals simp only [Finset.mem_Ioc, Finset.mem_range] at *
  · omega
  · omega
  · omega
  · rw [← Int.cast_natCast (R - i : ℤ).toNat, Int.toNat_of_nonneg (by omega)]
    simp

theorem degree_valuation_sum (d : entropy_structure A) (ν : geometric_data A) : d.degree_plus_weighted_log ν (lam E.z E.R) = ∑ v, -d.deficiency_minus_weighted_log ν (E.z v) := by
  rw [lam, d.degree_sum_over_family ν fun i : sigma_type_of_fin_pairs E.R => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [d.defect_as_finite_sum ν (E.fin v) (E.int v), neg_neg, sum_Ioc_eq_sum_fin _ fun a => d.degree_plus_weighted_log ν ((E.z v).step a),
    Finset.sum_range]

end matrix_submodule_construction
end entropy_decomposition_determinant
