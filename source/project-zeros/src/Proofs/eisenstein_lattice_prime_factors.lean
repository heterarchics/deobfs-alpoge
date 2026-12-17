module

public import Proofs.step_function_degree_bounds
import Proofs.step_function_discretization_2
import Proofs.riemann_sum_norm_bounds
import Proofs.projection_orth_decomp
import Proofs.step_function_convolution_2
import Proofs.padic_val_log_sum
import Proofs.empty_module_8

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant
namespace eisenstein_lattice_construction
open normed_smul_metric_space matroid_structure_entropy_decomposition_determinant_3

theorem sum_Ioc_reindex_matrix_submodule_construction_3 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j : Fin (2 * R), f (R - j) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => f (R - j))]
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => R - j) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioc, Finset.mem_range] at hi ⊢
  all_goals try omega
  rw [← Int.cast_natCast (R := ℝ) ((R : ℤ) - i).toNat, Int.toNat_of_nonneg (by omega)]
  push_cast; ring_nf

def prime_factors_finset_eisenstein_lattice_construction (u : ℕ) : Finset Nat.Primes := u.primeFactors.subtype Nat.Prime

theorem prime_divides_iff {u : ℕ} (hu : u ≠ 0) {ℓ : Nat.Primes} : ℓ ∈ prime_factors_finset_eisenstein_lattice_construction u ↔ (ℓ : ℕ) ∣ u :=
  Finset.mem_subtype.trans (by simp [ℓ.2, hu])

theorem coprime_prime_sets_disjoint {u v : ℕ} (hu : u ≠ 0) (boolean_component_weight : v ≠ 0) (h : u.Coprime v) :
    Disjoint (prime_factors_finset_eisenstein_lattice_construction u) (prime_factors_finset_eisenstein_lattice_construction v) :=
  Finset.disjoint_left.2 fun ℓ hu' hv' => ℓ.2.ne_one
    (Nat.eq_one_of_dvd_coprimes h ((prime_divides_iff hu).1 hu') ((prime_divides_iff boolean_component_weight).1 hv'))

theorem log_prime_factorization {u : ℕ} (hu : u ≠ 0) :
    ∑ ℓ ∈ prime_factors_finset_eisenstein_lattice_construction u, Real.log ℓ * padicValInt ℓ u = Real.log u := by
  refine ((hasSum_sum_of_ne_finset_zero fun ℓ hℓ => ?_).unique (has_sum_log_padic_val_int u)).trans
    (by simp)
  rw [padicValInt.eq_zero_of_not_dvd fun d => hℓ ((prime_divides_iff hu).2 (Int.natCast_dvd_natCast.1 d))]
  simp

variable {A : matroid_structure_entropy_decomposition_determinant_3}

theorem integral_sum_formula {u : ℕ} (hu : u ≠ 0) (y z : A.M.F) :
    A.defect_term u y z = ∑ ℓ ∈ prime_factors_finset_eisenstein_lattice_construction u, A.local_log_bilinear_form ℓ u y z :=
  global_pairing_decomposes_over_primes (by exact_mod_cast hu) y z _ fun _ h =>
    (prime_divides_iff hu).2 (Int.natCast_dvd_natCast.1 h)

variable {z : A.M.F} {R : ℕ}

theorem ball_bounds (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : norm_from_origin z ≤ R :=
  (bounded_at_one_iff.2 hz).scaled_component_has.ball_bounds R.cast_nonneg A.mass.le

theorem le_R (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : norm_from_origin z.is_rat_of ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.le_R (L := A.M.Sub Unit) A.mass z).trans (ball_bounds hz)

theorem absolute_value_leq_norm (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : |z.step_mean| ≤ R :=
  (step_function_structure_entropy_decomposition_determinant.abs_value_bound_by_norm (L := A.M.Sub Unit) A.mass z).trans (ball_bounds hz)

def sub_mod_rank (z : A.M.F) (R : ℕ) (j : Fin (2 * R)) : ℝ := 1 - finite_strict_complete_distance.is_pow_of_succ (z.step (R - j))

theorem step_complement_in_unit_interval (j : Fin (2 * R)) : sub_mod_rank z R j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 ((finite_strict_complete_distance.rank_monotone_in_naturals le_top).trans_eq A.mass), sub_le_self _ (finite_strict_complete_distance.rank_nonneg_matrix_rank_submodule _)⟩

theorem sum_step_difference (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) : ∑ j, sub_mod_rank z R j = R - z.step_mean := by
  have hm : entropy_decomposition_determinant.top_val (A.M.Sub Unit) = 1 := A.mass
  have W := (bounded_at_one_iff.2 hz).scaled_component_has
  have hc : (Finset.Ioc (-(R : ℤ)) R).filter (· ≤ 0) = Finset.Ioc (-(R : ℤ)) 0 := by
    ext; simp; omega
  rw [step_function_structure_entropy_decomposition_determinant.value_as_integral, integral_of_step_function_via_riemann_sum one_pos (r := R) (fun a => ?_) (fun a ha => ?_)
    (fun a ha => ?_)]
  · simp [sub_mod_rank, ← sum_Ioc_reindex_matrix_submodule_construction_3 R fun a => finite_strict_complete_distance.is_pow_of_succ (z.step a), hc, hm, finite_strict_complete_distance.val_unfold,
      Finset.sum_sub_distrib]; ring
  · simp only [one_mul, div_one, ← hz.1 a, Int.cast_nonpos, Int.ceil_le, Int.cast_zero]
  · simp [W.low a (by simpa using ha), (ha.trans (by simp) : a ≤ 0), top_val]
  · simp [W.high a (by simpa using ha), valued_complete_lattice.val_bot, (by simpa using ha : (R : ℝ) < a).trans_le']

def weighted_step_sum (z : A.M.F) (R : ℕ) : ℝ := ∑ j : Fin (2 * R), sub_mod_rank z R j * j

theorem weight_sum_nonneg : 0 ≤ weighted_step_sum z R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (step_complement_in_unit_interval j).1 (Nat.cast_nonneg _)

theorem weight_sum_upper_bound_eisenstein_lattice_construction : weighted_step_sum z R ≤ 2 * R ^ 2 := by
  refine (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_left (Nat.cast_nonneg _) (step_complement_in_unit_interval j).2).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => (i : ℝ)), ← Nat.cast_sum]
  exact_mod_cast (by nlinarith [Finset.sum_range_id_mul_two (2 * R),
    Nat.mul_le_mul_left (2 * R) (Nat.sub_le (2 * R) 1)] : ∑ i ∈ Finset.range (2 * R), i ≤ 2 * R ^ 2)

theorem weighted_sum_linear_function (hz : matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations z R) {f : Fin (2 * R) → ℝ} (α β : ℝ)
    (hf : ∀ j, f j = α - β * j) :
    ∑ j, sub_mod_rank z R j * f j = α * (R - z.step_mean) - β * weighted_step_sum z R := by
  rw [← sum_step_difference hz, weighted_step_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [hf]; ring

theorem entropy_bound_log_upper {m n : ℕ} (hn : 1 ≤ n) (h : m ≤ 8 * n ^ 2) :
    entropy_bound_m m ≤ 32 * n ^ 2 * Real.log (2 * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (m : ℝ) ≤ 8 * n ^ 2 := by exact_mod_cast h
  have hL := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * n)
  obtain rfl | h0 := m.eq_zero_or_pos
  · simp [entropy_bound_m]; nlinarith [sq_nonneg (n : ℝ)]
  have := Real.log_le_log (by positivity)
    (by nlinarith [pow_le_pow_right₀ hn' (by norm_num : 2 ≤ 4)] : 2 * (m : ℝ) ≤ (2 * n) ^ 4)
  push_cast [Real.log_pow] at this
  unfold entropy_bound_m; nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg m)]

end eisenstein_lattice_construction
end entropy_decomposition_determinant
