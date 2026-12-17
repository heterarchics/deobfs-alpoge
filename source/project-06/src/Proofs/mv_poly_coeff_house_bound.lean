import Proofs.irreducibility_height_bounds
import Proofs.homogeneous_poly_house_bounds

noncomputable section
namespace bounded_height_framework.irreducibility_height_bounds
open NumberField Polynomial D.auxiliary_solution_data
open height_bound_monomial_system (log_house)

namespace fiber_count_coeff_bounds
section
variable {R : Type} [CommRing R] {a N : ℕ} {G : R[X][X]}

def index_var (a N : ℕ) (G : R[X][X]) (x w : R) (i : ℕ) : R :=
  ∑ j ∈ (G.coeff i).support, (G.coeff i).coeff j * x ^ j * w ^ (2 * N * (a * N - a * i - j))

theorem degree_decomposition_exists_fiber_count_coeff_bounds (hG : weighted_shape_condition a N G) {i j : ℕ} (hi : i ≤ N) (hj : j ∈ (G.coeff i).support) :
    ∃ r, a * N = a * i + j + r := by
  have h := (le_natDegree_of_mem_supp j hj).trans (hG.wt i)
  have h2 := Nat.mul_le_mul_left a hi
  rw [Nat.mul_sub] at h
  exact ⟨a * N - a * i - j, by omega⟩

theorem mv_poly_expansion (hG : weighted_shape_condition a N G) (m0 : R) : density_x a N G m0 0 = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ (G.coeff i).support,
    MvPolynomial.C ((G.coeff i).coeff j) * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  show MvPolynomial.rename _ (weighted_homogenization_irreducibility_height_bounds a N G) = _
  rw [weighted_homogenization_irreducibility_height_bounds, sum_over_range _ (by simp), hG.deg]
  simp [sum_def]

theorem eval_as_power_series (hG : weighted_shape_condition a N G) (m0 x y w u1 primrec_snd_unpair : R) :
    MvPolynomial.eval ![x, y, w, u1, primrec_snd_unpair] (density_x a N G m0 0) = ∑ i ∈ Finset.range (N + 1), index_var a N G x w i * y ^ i := by
  rw [mv_poly_expansion hG]
  simp only [index_var, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [mul_right_comm]

theorem top_coeff_is_one [Nontrivial R] (hG : weighted_shape_condition a N G) (x w : R) : index_var a N G x w N = 1 := by
  have h : G.coeff N = C 1 := hG.deg ▸ hG.monic.coeff_natDegree
  rw [index_var, h, support_C one_ne_zero]
  simp

theorem plus_two_bounded_by_l (hG : weighted_shape_condition a N G) (i : ℕ) : (((G.coeff i).support.card : ℕ) : ℝ) ≤ a * N + 1 := by
  have h := (card_supp_le_succ_natDegree (G.coeff i)).trans
    (Nat.succ_le_succ ((hG.wt i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))))
  exact_mod_cast h
end

variable {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]}

theorem tensor_decomposition_full (hG : weighted_shape_condition a N G) {s t : F} {x w : 𝓞 F} (h : D.eval_polynomial_at_pair (up G) t s = 0) (hx : (x : F) = t * (w : F) ^ (2 * N)) :
    ∑ i ∈ Finset.range (N + 1), algebraMap (𝓞 F) F (index_var a N G x w i) * (s * (w : F) ^ (2 * N * a)) ^ i = 0 := by
  rw [D.eval_polynomial_at_pair, eval_map, eval₂_eq_sum_range, hG.deg, eval_finset_sum] at h
  rw [← mul_zero ((w : F) ^ (2 * N * (a * N))), ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [eval_mul, eval_pow, eval_C, coe_mapRingHom, eval_map, eval₂_eq_sum, sum_def, index_var, map_sum, Finset.sum_mul,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨r, hr⟩ := degree_decomposition_exists_fiber_count_coeff_bounds hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
  rw [map_mul, map_mul, map_pow, map_pow, show a * N - a * i - j = r by omega, hr,
    show algebraMap (𝓞 F) F x = _ from hx, show algebraMap (𝓞 F) F w = (w : F) from rfl]
  ring

theorem house_bound_exp (hG : weighted_shape_condition a N G) {Λ L : ℝ} (hB : bounded_by_m G Λ) {x w : 𝓞 F} (hx : log_house x ≤ L) (hw : 2 * N * log_house w ≤ L)
    {i : ℕ} (hi : i ≤ N) :
    house ((index_var a N G x w i : 𝓞 F) : F) ≤ (a * N + 1) * (Real.exp Λ * (Real.exp L ^ a) ^ (N - i)) := by
  refine (house_sum_bound _ _ fun j hj => ?_).trans (mul_le_mul_of_nonneg_right (plus_two_bounded_by_l hG i) (by positivity))
  obtain ⟨r, hr⟩ := degree_decomposition_exists_fiber_count_coeff_bounds hG hi hj
  have h1 : house ((w : F) ^ (2 * N)) ≤ Real.exp L := by
    rw [house_pow]
    refine (pow_le_pow_left₀ (house_nonneg _) (house_le_exp_log w) _).trans ?_
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by exact_mod_cast hw)
  rw [show a * N - a * i - j = r by omega, ← pow_mul, Nat.mul_sub, show a * N - a * i = j + r by omega, pow_add,
    pow_mul, ← mul_assoc]
  push_cast
  refine (house_mul_le _ _).trans (mul_le_mul ((house_mul_le _ _).trans (mul_le_mul
    ((house_le_exp_log _).trans (Real.exp_le_exp.2 (hB i j))) ?_ (house_nonneg _) (by positivity))) ?_
    (house_nonneg _) (by positivity)) <;> rw [house_pow]
  · exact pow_le_pow_left₀ (house_nonneg _) ((house_le_exp_log x).trans (Real.exp_le_exp.2 hx)) _
  · exact pow_le_pow_left₀ (house_nonneg _) h1 _

theorem monomial_coeff_house_leq (k : 𝓞 F) (d μ : Fin 5 →₀ ℕ) :
    house (((MvPolynomial.monomial d k).coeff μ : 𝓞 F) : F) ≤ house (k : F) := by
  classical
  rw [MvPolynomial.coeff_monomial]
  split_ifs
  · exact le_rfl
  · simp [NumberField.house]

end fiber_count_coeff_bounds

open fiber_count_coeff_bounds in
theorem main_theorem_10 : fiber_count_coeff_bounds := by
  intro a N F _ _ G s t x w u1 primrec_snd_unpair m0 Λ L ha hN hG hB existence_special_eigenvector hx hm hxL h_witness_13 h_comp_decomp
  have hΛ : 0 ≤ Λ := le_trans (Real.log_nonneg (le_max_left 1 _)) h_comp_decomp
  have hL : 0 ≤ L := le_trans (Real.log_nonneg (le_max_left 1 _)) hxL
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have haN : (N : ℝ) ≤ a * N := le_mul_of_one_le_left (by linarith) ha'
  have hb : (N : ℝ) + a * N ≤ lift_to_extended_index a N 1 := by unfold lift_to_extended_index; push_cast; nlinarith
  have hc : ((N : ℝ) + 1) * (a * N + 1) ≤ Real.exp (lift_to_extended_index a N 1) := by
    refine le_trans ?_ (Real.exp_le_exp.2 hb)
    rw [Real.exp_add]
    exact mul_le_mul (Real.add_one_le_exp _) (Real.add_one_le_exp _) (by positivity) (by positivity)
  have hE := Real.one_le_exp hΛ
  have bounded_integral_power_and_root := tensor_decomposition_full hG existence_special_eigenvector hx
  have h_aeval_zero_4 := bounded_integral_power_and_root
  rw [Finset.sum_range_succ, top_coeff_is_one hG, map_one, one_mul, add_comm] at h_aeval_zero_4
  have hint : IsIntegral (𝓞 F) (s * (w : F) ^ (2 * N * a)) := by
    refine ⟨X ^ N + ∑ i : Fin N, C (index_var a N G x w i) * X ^ (i : ℕ), monic_X_pow_add (degree_sum_fin_lt _), ?_⟩
    rw [Finset.sum_range] at h_aeval_zero_4
    simpa [eval₂_finset_sum] using h_aeval_zero_4
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy] at bounded_integral_power_and_root h_aeval_zero_4
  refine ⟨y, mahler_measure_log_bound _ (by nlinarith) ?_, Fin.forall_fin_two.2 ⟨⟨?_, fun μ => ?_, ?_⟩, ?_, fun μ => ?_, ?_⟩⟩
  · refine bounded_height_framework.F.house_function_and_height_multiplicativity.house_le_of_uniform_bound _ (by positivity) fun φ => ?_
    have hφ := congrArg φ h_aeval_zero_4
    simp only [map_add, map_sum, map_zero, map_mul, map_pow] at hφ
    refine (root_magnitude_bound_homogeneous_poly_house_bounds (μ := (a * N + 1) * Real.exp Λ * Real.exp L ^ a) (by omega) (by positivity) _ _
      (fun i hi => ?_) hφ).trans ?_
    · refine (bounded_height_framework.F.house_function_and_height_multiplicativity.house_bound_by_sup_embeddings _ φ).trans ((house_bound_exp hG hB hxL h_witness_13 hi.le).trans ?_)
      rw [mul_pow _ (_ ^ a), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by nlinarith) (by omega)) (by positivity)
    · rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul]
      have : 0 ≤ Real.exp L ^ a * Real.exp Λ := by positivity
      nlinarith
  · rw [mv_poly_expansion hG]
    refine MvPolynomial.totalDegree_finsetSum_le fun i hi => MvPolynomial.totalDegree_finsetSum_le fun j hj => ?_
    obtain ⟨r, hr⟩ := degree_decomposition_exists_fiber_count_coeff_bounds hG (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hj
    refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add_right ((MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _)) _).trans ?_)
    simp only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow]
    rw [show a * N - a * i - j = r by omega, show 2 * a * N ^ 2 = 2 * N * (a * N) by ring, hr]
    nlinarith [Nat.le_mul_of_pos_left i ha]
  · refine mahler_measure_log_bound _ (by linarith) ?_
    rw [mv_poly_expansion hG, MvPolynomial.coeff_sum]
    refine (house_sum_bound (B := (a * N + 1) * Real.exp Λ) _ _ fun i _ => ?_).trans ?_
    · rw [MvPolynomial.coeff_sum]
      refine (house_sum_bound _ _ fun j _ => ?_).trans (mul_le_mul_of_nonneg_right (plus_two_bounded_by_l hG i) (by positivity))
      simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul, mul_one]
      exact (monomial_coeff_house_leq _ _ _).trans ((house_le_exp_log _).trans (Real.exp_le_exp.2 (hB i j)))
    · rw [Finset.card_range, Real.exp_add]
      push_cast
      nlinarith
  · apply IsFractionRing.injective (𝓞 F) F
    rw [eval_as_power_series hG, map_zero, ← bounded_integral_power_and_root]
    simp only [map_sum, map_mul, map_pow]
  · have h2 : 2 ≤ 2 * a * N ^ 2 := by nlinarith [Nat.mul_le_mul ha (Nat.one_le_pow 2 N (by omega))]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
      (max_le ?_ ?_)) ?_)
    · rw [MvPolynomial.totalDegree_C]; omega
    all_goals
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]; omega
  · have h_one_mem : house ((1 : 𝓞 F) : F) = 1 := by simpa using house_intCast (K := F) 1
    have h_idempotent_eq : ∀ i j : Fin 5,
        house ((((MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F)) : F) ≤ 1 := by
      intro i j
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
      exact (monomial_coeff_house_leq _ _ _).trans h_one_mem.le
    have hC := (monomial_coeff_house_leq m0 0 μ).trans ((house_le_exp_log _).trans (Real.exp_le_exp.2 h_comp_decomp))
    refine mahler_measure_log_bound _ (by linarith) ?_
    show house (((MvPolynomial.monomial 0 m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 : MvPolynomial (Fin 5) (𝓞 F)).coeff μ : 𝓞 F) : F) ≤ _
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, Real.exp_add]
    push_cast
    refine ((house_sub_triangle _ _).trans (add_le_add ((house_sub_triangle _ _).trans (add_le_add hC (h_idempotent_eq 3 0)))
      (h_idempotent_eq 4 2))).trans ?_
    have : 3 ≤ Real.exp (lift_to_extended_index a N 1) := by linarith [Real.add_one_le_exp (lift_to_extended_index a N 1)]
    nlinarith
  · simp [density_x, hm]

end bounded_height_framework.irreducibility_height_bounds
