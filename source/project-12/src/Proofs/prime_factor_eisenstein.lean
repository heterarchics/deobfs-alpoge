module

public import Proofs.degree_truncation_shift
import Proofs.delta_bounded_paths
import Proofs.telescoping_integral_bounds
import Proofs.orthogonal_pair_projection
import Proofs.step_function_infimum
import Proofs.log_absval_padic_sum
import Proofs.empty_module_17

@[expose] public section

open scoped BigOperators
noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open normed_smul_metric_space adelic_structure

theorem sum_Ioc_eq_sum_fin (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range fun j => f (R - j)]
  refine (Finset.sum_nbij (fun j : ℕ => (R : ℤ) - j) (fun j hj => ?_) (fun i _ j _ h => ?_) (fun i hi => ?_)
    fun j _ => ?_).symm
  · rw [Finset.mem_range] at hj
    rw [Finset.mem_Ioc]
    omega
  · simpa using h
  · rw [Finset.coe_Ioc, Set.mem_Ioc] at hi
    exact ⟨(R - i).toNat, by rw [Finset.coe_range, Set.mem_Iio]; omega, by simp only; omega⟩
  · push_cast
    rfl

def prime_count_in_range (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem mem_prime_factors_iff_dvd {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ prime_count_in_range u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (Nat.mem_primeFactors.trans ⟨fun h => h.2.1, fun h => ⟨ℓ.2, h, hu⟩⟩)

theorem coprime_prime_factors_disjoint {u v : ℕ} (hu : u ≠ 0) (boolean_component_weight : v ≠ 0) (h : u.Coprime v) : Disjoint (prime_count_in_range u) (prime_count_in_range v) :=
  Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
    ℓ.2.one_lt.ne' (Nat.eq_one_of_dvd_coprimes h ((mem_prime_factors_iff_dvd hu).1 h₁) ((mem_prime_factors_iff_dvd boolean_component_weight).1 h₂))

theorem log_factorization_identity_eisenstein_lattice_construction {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ prime_count_in_range u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  have h := log_absval_as_sum_padic_valuations u
  rw [Int.cast_natCast, Nat.abs_cast] at h
  refine (hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique h
  rw [padicValInt.eq_zero_of_not_dvd fun hd => hℓ ((mem_prime_factors_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 hd)),
    Nat.cast_zero, mul_zero]

variable {A : adelic_structure}

theorem multiplicative_function_euler_product {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) : A.defect_term u y z = ∑ ℓ ∈ prime_count_in_range u, A.local_log_bilinear_form ℓ u y z :=
  adelic_pairing_prime_decomposition (Int.natCast_ne_zero.2 hu) y z _ fun _ h => (mem_prime_factors_iff_dvd hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem bounded_z_le_R (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : norm_from_origin z ≤ R :=
  (bounded_iff.2 hz).exists_bounded.bounded_z_le_R R.cast_nonneg A.mass.le

theorem proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : norm_from_origin z.shift_by_neg_mean ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.proj_norm_le_norm_orthogonal_pair_lattice_steps_2 (L := A.M.Sub Unit) A.mass z).trans (bounded_z_le_R hz)

theorem abs_v_bounded_by_R (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : |z.step_mean| ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.value_bounded_by_norm (L := A.M.Sub Unit) A.mass z).trans (bounded_z_le_R hz)

def sub_mod_rank (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - finite_strict_complete_distance.log_cubed_bound (z.step (R - j))

theorem step_complement_in_unit_interval (j : Fin (2 * R)) : sub_mod_rank z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((finite_strict_complete_distance.rank_mono_x le_top).trans_eq A.mass), sub_le_self _ (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)⟩

theorem sum_of_step_gaps (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : ∑ j, sub_mod_rank z R j = R - z.step_mean := by
  have h := hz.F_image_has_zero_mean
  rw [← Fin.sum_univ_eq_sum_range fun i => finite_strict_complete_distance.log_cubed_bound (z.step (R - i)), A.mass] at h
  simp only [sub_mod_rank, Finset.sum_sub_distrib, ← h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

def weighted_step_sum (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), sub_mod_rank z R j * j

theorem weighted_step_sum_nonneg : 0 ≤ weighted_step_sum z R := Finset.sum_nonneg fun j _ => mul_nonneg (step_complement_in_unit_interval j).1 (Nat.cast_nonneg _)

theorem weighted_step_sum_upper_bound : weighted_step_sum z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ => mul_le_of_le_one_left (by positivity) (step_complement_in_unit_interval j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range fun j => (j : ℝ), ← Nat.cast_sum]
  have h : (∑ i ∈ Finset.range (2 * R), i) * 2 ≤ 2 * R ^ 2 * 2 := (Finset.sum_range_id_mul_two (2 * R)).trans_le
    ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans_eq (by ring))
  exact_mod_cast Nat.le_of_mul_le_mul_right h two_pos

theorem linear_functional_step_complement (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) {f : Fin (2 * R) → ℝ} (α β : ℝ) (hf : ∀ j, f j = α - β * j) :
    ∑ j, sub_mod_rank z R j * f j = α * (R - z.step_mean) - β * weighted_step_sum z R := by
  rw [← sum_of_step_gaps hz, weighted_step_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem bound_log_quadratic {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) : entropy_bound_m m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine (scaled_c0_times_lambda_sq_is_monotone h).trans ?_
  have : Real.log (2 * (8 * n ^ 2)) ≤ 4 * Real.log (2 * n) :=
    calc Real.log (2 * (8 * n ^ 2)) ≤ Real.log ((2 * n) ^ 4) := by
          refine Real.log_le_log (by positivity) ?_
          nlinarith [pow_le_pow_right₀ hn (show 2 ≤ 4 by norm_num)]
      _ = 4 * Real.log (2 * n) := by rw [Real.log_pow]; norm_num
  rw [entropy_bound_m]
  push_cast
  nlinarith [sq_nonneg (n : ℝ)]

end eisenstein_lattice_construction
end entropy_decomposition_determinant
