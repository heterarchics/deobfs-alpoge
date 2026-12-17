module
public import Proofs.ultrafilter_asymptotic_dominance
import Proofs.convex_fixed_point

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {u : ℕ → ℕ}

theorem prime_in_primeFactors_iff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ support_function_set m ↔ (ℓ : ℕ) ∈ m.primeFactors := by
  unfold support_function_set
  exact Finset.mem_subtype

private theorem factorization_pos_of_mem {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ support_function_set m) :
    (0 : ℝ) < m.factorization ℓ := by
  obtain ⟨hp, hd, hm⟩ := Nat.mem_primeFactors.1 (prime_in_primeFactors_iff.1 h)
  exact_mod_cast hp.factorization_pos_of_dvd hm hd

theorem sqrt_coeff_positive {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ support_function_set m) : 0 < Real.log ℓ / m.factorization ℓ :=
  div_pos (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)) (factorization_pos_of_mem h)

theorem sum_factorization_mul_log_eq_log (m : ℕ) : ∑ ℓ ∈ support_function_set m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  unfold support_function_set
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

private theorem nonneg_t_from_height_bound (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ Real.log ℓ / m.factorization ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

private theorem log_u_mul_lambda_sq_nonneg (i : ℕ) : 0 ≤ Real.log (u i) * (S.lam i : ℝ) ^ 2 :=
  mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)

theorem dist_weighted_nonneg (n n' : S.family_of_points) (i : ℕ) : 0 ≤ S.weighted_distance_sum_witness_weighted_valuation u n n' i :=
  div_nonneg (Finset.sum_nonneg fun ℓ _ => mul_nonneg (nonneg_t_from_height_bound _ ℓ) (sq_nonneg _))
    (S.log_u_mul_lambda_sq_nonneg i)

theorem dist_weighted_triangle_ineq (n n' n'' : S.family_of_points) (i : ℕ) : S.weighted_distance_sum_witness_weighted_valuation u n n'' i ≤ 2 * S.weighted_distance_sum_witness_weighted_valuation u n n' i + 2 * S.weighted_distance_sum_witness_weighted_valuation u n' n'' i := by
  unfold weighted_distance_sum_witness_weighted_valuation
  rw [mul_div_assoc', mul_div_assoc', ← add_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ _ => ?_) (S.log_u_mul_lambda_sq_nonneg i)
  have hw := nonneg_t_from_height_bound (u i) ℓ
  have ht := dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)
  have h₀ := dist_nonneg (x := n i ℓ) (y := n'' i ℓ)
  have h2 : dist (n i ℓ) (n'' i ℓ) ^ 2 ≤
      2 * dist (n i ℓ) (n' i ℓ) ^ 2 + 2 * dist (n' i ℓ) (n'' i ℓ) ^ 2 := by
    nlinarith [sq_nonneg (dist (n i ℓ) (n' i ℓ) - dist (n' i ℓ) (n'' i ℓ))]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem cauchy_schwarz_bound_witness_weighted_valuation_3 (n n' : S.family_of_points) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ support_function_set (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.weighted_distance_sum_witness_weighted_valuation u n n' i := by
  have nonvanishing_log_representation : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  have hcs := Finset.sq_sum_div_le_sum_sq_div (support_function_set (u i))
    (fun ℓ => dist (n i ℓ) (n' i ℓ) * Real.log ℓ)
    (g := fun ℓ : Nat.Primes => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    fun ℓ hℓ => mul_pos (factorization_pos_of_mem hℓ) (Real.log_pos (by exact_mod_cast ℓ.2.one_lt))
  rw [sum_factorization_mul_log_eq_log, div_le_iff₀ nonvanishing_log_representation] at hcs
  refine hcs.trans (le_of_eq ?_)
  have hsum : ∑ ℓ ∈ support_function_set (u i), (dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 /
      (((u i).factorization ℓ : ℝ) * Real.log ℓ) =
      ∑ ℓ ∈ support_function_set (u i), Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2 := by
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    have hl : Real.log ℓ ≠ 0 := (Real.log_pos (by exact_mod_cast ℓ.2.one_lt)).ne'
    have boolean_component_weight := (factorization_pos_of_mem hℓ).ne'
    field_simp
  unfold weighted_distance_sum_witness_weighted_valuation
  rw [hsum]
  field_simp

private theorem coprime_no_common_prime {a b : ℕ} (h : Nat.Coprime a b) {ℓ : Nat.Primes} (ha : ℓ ∈ support_function_set a)
    (hb : ℓ ∈ support_function_set b) : False :=
  ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes h (Nat.dvd_of_mem_primeFactors (prime_in_primeFactors_iff.1 ha))
    (Nat.dvd_of_mem_primeFactors (prime_in_primeFactors_iff.1 hb)))

theorem _root_.entropy_decomposition_determinant.measure_minkowski_constructions.exists_coprime_decomposition {A : matroid_structure_entropy_decomposition_determinant_3} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).atom_2 (n k ℓ) = 0) :
    ∃ (ν : matroid_structure_entropy_decomposition_determinant_3.geometric_data A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ support_function_set (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ support_function_set (v k), f ℓ (n k ℓ)) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Nat.Primes → Fin m, ∀ ℓ k, ℓ ∈ support_function_set (v k) → ℓ ∈ support_function_set (v (c ℓ)) :=
    ⟨fun ℓ => if h : ∃ k, ℓ ∈ support_function_set (v k) then h.choose else ⟨0, hm⟩, fun ℓ k hk => by
      have h : ∃ k, ℓ ∈ support_function_set (v k) := ⟨k, hk⟩
      simpa only [h, ↓reduceDIte] using h.choose_spec⟩
  refine ⟨⟨Finset.univ.biUnion fun k => support_function_set (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c,
    fun ℓ hℓ => ?_, fun _ => rfl, fun boolean_component_weight f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have key : ∀ k, ∀ ℓ ∈ support_function_set (v k), c ℓ = k := fun k ℓ hℓ => by
      by_contra kernel_nonzero
      exact coprime_no_common_prime (boolean_component_weight kernel_nonzero) (hc ℓ k hℓ) hℓ
    rw [Finset.sum_biUnion fun k _ k' _ hkk' =>
      Finset.disjoint_left.2 fun ℓ h h' => coprime_no_common_prime (boolean_component_weight hkk') h h']
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => by
      dsimp only
      rw [key k ℓ hℓ]

variable (hu : (transcendental_witness.fin u).base_change_data R)
include hu

theorem tendsto_log_u_div_J :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((transcendental_witness.fin u).depth R)) :=
  (ultrafilter_growth_data.subexponential_growth_ultrafilter_limit_independence.log_limit_convergence hu.2.1).1

theorem trivial_action_fixed_point : S.is_bounded_nondegenerate u (fun _ _ => chain_of_boxes.o) ∧ (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν 0 = S.scaled_y0 u fun _ _ => chain_of_boxes.o := by
  refine ⟨⟨fun _ ℓ => theory_with_continuous_lub.rank_zero_eq_zero _, 0, .of_forall fun i => by simp [weighted_distance_sum_witness_weighted_valuation]⟩, ?_⟩
  have h := ((S.finite_case_property hu).homogeneous_eval_relation 0 _ S.zero_is_approximable_witness_weighted_valuation).2
  simpa [theory_with_continuous_lub.norm_zero_eq_zero_integer_to_real_norm_bounds] using h

theorem exists_fixed_point_under_subgroups (Γ : ℕ → Subgroup exists_renaming_subgroup) (p : (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).B)
    (hp : ∀ h : ideal_saturation_main_theorems, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.is_bounded_nondegenerate u n ∧ S.scaled_y0 u n = p ∧ ∀ i, ∀ ℓ ∈ support_function_set (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  obtain ⟨n₀, hn₀, rfl⟩ := (S.finite_case_property hu).surj p
  have step : ∀ i, ∃ (q : ∀ ℓ, S.A.X ℓ) (g₀ : Γ i), (∀ ℓ, (S.A.pl ℓ).atom_2 (q ℓ) = 0) ∧
      (∀ ℓ ∈ support_function_set (u i), ∀ h ∈ Γ i, h • q ℓ = q ℓ) ∧
      ∑ ℓ ∈ support_function_set (u i), Real.log ℓ / (u i).factorization ℓ * dist (q ℓ) (n₀ i ℓ) ^ 2 ≤
        2 * ∑ ℓ ∈ support_function_set (u i),
          Real.log ℓ / (u i).factorization ℓ * dist ((g₀ : exists_renaming_subgroup) • n₀ i ℓ) (n₀ i ℓ) ^ 2 := by
    intro i
    have : ∀ ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun ℓ =>
      ⟨fun g => isometry_smul (S.A.X ℓ) (g : exists_renaming_subgroup)⟩
    obtain ⟨q, g₀, hK, hfix, hle⟩ := katet_metric_space.partial_fixed_point_distance_bound (G := Γ i) (support_function_set (u i))
      (w := fun ℓ => Real.log ℓ / (u i).factorization ℓ) (fun ℓ hℓ => sqrt_coeff_positive hℓ)
      (K := fun ℓ => {n | n ∈ (S.A.pl ℓ).B ∧ (S.A.pl ℓ).atom_2 n = 0}) (fun ℓ => theory_with_continuous_lub.level_set_zero_is_nonempty _)
      (fun _ => chain_of_boxes.o) (fun g ℓ => (S.A.degree_scalar_mul_add_log ℓ g chain_of_boxes.o).2) (n₀ i)
      (fun g ℓ => ⟨by rw [S.A.ball_univ]; trivial, (S.A.degree_scalar_mul_add_log ℓ g _).1.trans (hn₀.1 i ℓ)⟩)
    exact ⟨q, g₀, fun ℓ => (hK ℓ).2, fun ℓ hℓ h hh => hfix ⟨h, hh⟩ ℓ hℓ, hle⟩
  choose q g₀ hq hfix hle using step
  let h : ideal_saturation_main_theorems := fun i => (g₀ i : exists_renaming_subgroup)
  obtain ⟨h_scaled_bound_11, existence_special_eigenvector⟩ := (S.finite_case_property hu).m_smul_in_image h n₀ hn₀
  rw [hp h fun i => (g₀ i).2] at existence_special_eigenvector
  have homogeneous_component_preserved_under_move := (S.finite_case_property hu).map_dist_formula _ _ h_scaled_bound_11 hn₀
  rw [← existence_special_eigenvector, dist_self, sq, zero_mul] at homogeneous_component_preserved_under_move
  have h_approx_bound_6 : Tendsto (S.weighted_distance_sum_witness_weighted_valuation u q n₀) (R.U : Filter ℕ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using homogeneous_component_preserved_under_move.const_mul 2) (fun i => S.dist_weighted_nonneg _ _ i) fun i => ?_
    unfold weighted_distance_sum_witness_weighted_valuation
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (hle i) (S.log_u_mul_lambda_sq_nonneg i)
  have hq' : S.is_bounded_nondegenerate u q := by
    obtain ⟨C, hC⟩ := hn₀.2
    refine ⟨hq, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, h_approx_bound_6.eventually (ge_mem_nhds one_pos)] with i hi hi'
    exact (S.dist_weighted_triangle_ineq q n₀ _ i).trans (by linarith)
  refine ⟨q, hq', ?_, hfix⟩
  have hd := (S.finite_case_property hu).map_dist_formula q n₀ hq' hn₀
  have h0 := tendsto_nhds_unique hd h_approx_bound_6
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)

theorem tendsto_weighted_sum_depth {x : S.X} {y} {n : S.family_of_points} (hy : S.structure_lt_m y x.1) (hn : S.is_bounded_nondegenerate u n) :
    Tendsto (fun i => (∑ ℓ ∈ support_function_set (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((transcendental_witness.fin u).depth R * (S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).eval_right_branch x (S.scaled_y0 u n))) := by
  refine ((tendsto_log_u_div_J hu).mul ((S.finite_case_property hu).tendsto_condition x y n hy hn)).congr' ?_
  filter_upwards [hu.1, S.lam_sq_times_j_positive] with i hi hs
  have hL : Real.log (u i) ≠ 0 := (Real.log_pos (by exact_mod_cast hi)).ne'
  obtain ⟨hl, left_kernel_of_one_minus_eps⟩ := mul_ne_zero_iff.1 hs.ne'
  field_simp

theorem box_distance_bound {n : S.family_of_points} (hn : S.is_bounded_nondegenerate u n) {a : ℝ}
    (ha : (transcendental_witness.fin u).depth R * dist (S.scaled_y0 u n) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ support_function_set (u i), dist (n i ℓ) chain_of_boxes.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  obtain ⟨ho, hν⟩ := S.trivial_action_fixed_point hu
  have hw := (S.finite_case_property hu).map_dist_formula n _ hn ho
  rw [← hν] at hw
  have hlim := (tendsto_log_u_div_J hu).mul (hw.sqrt)
  rw [Real.sqrt_sq dist_nonneg] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds ha), hu.1, S.lam_sq_times_j_positive] with i hi h2 hs
  obtain ⟨hl, left_kernel_of_one_minus_eps⟩ := mul_ne_zero_iff.1 hs.ne'
  have is_homogeneous_2 : 0 < (S.lam i : ℝ) :=
    (Nat.cast_nonneg _).lt_of_ne' (pow_ne_zero_iff two_ne_zero |>.1 hl)
  have hJ' : 0 < R.J i := by
    have := hs
    rw [mul_comm] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hcs := S.cauchy_schwarz_bound_witness_weighted_valuation_3 n (fun _ _ => chain_of_boxes.o) h2 is_homogeneous_2
  have hX : 0 ≤ Real.log (u i) * S.lam i := mul_nonneg (Real.log_natCast_nonneg _) is_homogeneous_2.le
  have hle : ∑ ℓ ∈ support_function_set (u i), dist (n i ℓ) chain_of_boxes.o * Real.log ℓ ≤
      Real.log (u i) * S.lam i * √(S.weighted_distance_sum_witness_weighted_valuation u n (fun _ _ => chain_of_boxes.o) i) := by
    rw [← Real.sqrt_sq hX, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  refine hle.trans ?_
  have : Real.log (u i) * S.lam i * √(S.weighted_distance_sum_witness_weighted_valuation u n (fun _ _ => chain_of_boxes.o) i) =
      Real.log (u i) / R.J i * √(S.weighted_distance_sum_witness_weighted_valuation u n (fun _ _ => chain_of_boxes.o) i) * (S.lam i * R.J i) := by
    field_simp
  rw [this]
  exact mul_le_mul_of_nonneg_right hi.le (by positivity)

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
