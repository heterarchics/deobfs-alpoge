module

public import Proofs.lam_growth_bounds
import Proofs.convex_fixed_point_bound

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R) {u : ℕ → ℕ}

theorem mem_prime_factors_iff {m : ℕ} {ℓ : Nat.Primes} : ℓ ∈ support_function_set m ↔ (ℓ : ℕ) ∈ m.primeFactors := Finset.mem_subtype

theorem sqrt_coeff_positive {m : ℕ} {ℓ : Nat.Primes} (h : ℓ ∈ support_function_set m) : 0 < Real.log ℓ / m.factorization ℓ := by
  obtain ⟨hp, hd, h0⟩ := Nat.mem_primeFactors.1 (mem_prime_factors_iff.1 h)
  exact div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) (by exact_mod_cast hp.factorization_pos_of_dvd h0 hd)

theorem sum_factorization_log_eq_log (m : ℕ) : ∑ ℓ ∈ support_function_set m, (m.factorization ℓ : ℝ) * Real.log ℓ = Real.log m := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  exact Finset.sum_subtype_of_mem (fun p : ℕ => (m.factorization p : ℝ) * Real.log p)
    fun p hp => Nat.prime_of_mem_primeFactors hp

theorem distance_nonneg_witness_weighted_valuation (n n' : S.family_of_points) (i : ℕ) : 0 ≤ S.weighted_distance_sum_witness_weighted_valuation u n n' i :=
  div_nonneg (Finset.sum_nonneg fun _ h => mul_nonneg (sqrt_coeff_positive h).le (sq_nonneg _))
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))

theorem distance_triangle_inequality_witness_weighted_valuation_3 (n n' n'' : S.family_of_points) (i : ℕ) : S.weighted_distance_sum_witness_weighted_valuation u n n'' i ≤ 2 * S.weighted_distance_sum_witness_weighted_valuation u n n' i + 2 * S.weighted_distance_sum_witness_weighted_valuation u n' n'' i := by
  simp only [weighted_distance_sum_witness_weighted_valuation, ← mul_div_assoc, ← add_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ℓ h => ?_)
    (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have triangular_map := pow_le_pow_left₀ dist_nonneg (dist_triangle (n i ℓ) (n' i ℓ) (n'' i ℓ)) 2
  have sq := triangular_map.trans (add_sq_le (a := dist (n i ℓ) (n' i ℓ)) (b := dist (n' i ℓ) (n'' i ℓ)))
  linarith [mul_le_mul_of_nonneg_left sq (sqrt_coeff_positive h).le]

theorem cauchy_schwarz_bound_witness_weighted_valuation_2 (n n' : S.family_of_points) {i : ℕ} (hu : 2 ≤ u i) (hl : 0 < (S.lam i : ℝ)) :
    (∑ ℓ ∈ support_function_set (u i), dist (n i ℓ) (n' i ℓ) * Real.log ℓ) ^ 2 ≤
      (Real.log (u i) * S.lam i) ^ 2 * S.weighted_distance_sum_witness_weighted_valuation u n n' i := by
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hu)
  refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (support_function_set (u i))
    (f := fun ℓ => ((u i).factorization ℓ : ℝ) * Real.log ℓ)
    (g := fun ℓ => Real.log ℓ / (u i).factorization ℓ * dist (n i ℓ) (n' i ℓ) ^ 2)
    (fun ℓ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
    (fun ℓ h => mul_nonneg (sqrt_coeff_positive h).le (sq_nonneg _)) fun ℓ h => le_of_eq ?_).trans_eq ?_
  · have : ((u i).factorization ℓ : ℝ) ≠ 0 := fun e => by simpa [e] using sqrt_coeff_positive h
    field_simp
  · rw [sum_factorization_log_eq_log, weighted_distance_sum_witness_weighted_valuation]
    field_simp

theorem _root_.entropy_decomposition_determinant.measure_minkowski_constructions.coprime_decomposition_sum {A : adelic_structure} {m : ℕ} (hm : 0 < m) (v : Fin m → ℕ)
    (n : Fin m → ∀ ℓ, A.X ℓ) (hn : ∀ k ℓ, (A.pl ℓ).atom_2 (n k ℓ) = 0) :
    ∃ (ν : adelic_structure.geometric_data A) (c : Nat.Primes → Fin m), (∀ ℓ ∈ ν.supp, ℓ ∈ support_function_set (v (c ℓ))) ∧
      (∀ ℓ, ν.n ℓ = n (c ℓ) ℓ) ∧ ((Pairwise fun k k' => Nat.Coprime (v k) (v k')) → ∀ f : ∀ ℓ, A.X ℓ → ℝ,
        ∑ ℓ ∈ ν.supp, f ℓ (ν.n ℓ) = ∑ k, ∑ ℓ ∈ support_function_set (v k), f ℓ (n k ℓ)) := by
  classical
  have block : ∀ ℓ : Nat.Primes, ∃ k, ∀ k', ℓ ∈ support_function_set (v k') → ℓ ∈ support_function_set (v k) := fun ℓ => by
    by_cases h : ∃ k, ℓ ∈ support_function_set (v k)
    exacts [h.imp fun _ hk _ _ => hk, ⟨⟨0, hm⟩, fun k hk => absurd ⟨k, hk⟩ h⟩]
  choose c hc using block
  refine ⟨⟨Finset.univ.biUnion fun k => support_function_set (v k), fun ℓ => n (c ℓ) ℓ, fun ℓ => hn _ ℓ⟩, c, fun ℓ hℓ => ?_,
    fun _ => rfl, fun frobenius_composition f => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 hℓ
    exact hc ℓ k hk
  · have disjoint_spans_preserved : Pairwise fun k k' => Disjoint (support_function_set (v k)) (support_function_set (v k')) := fun k k' h =>
      Finset.disjoint_left.2 fun ℓ h₁ h₂ =>
        Finset.disjoint_left.1 (frobenius_composition h).disjoint_primeFactors (mem_prime_factors_iff.1 h₁) (mem_prime_factors_iff.1 h₂)
    rw [Finset.sum_biUnion fun k _ k' _ h => disjoint_spans_preserved h]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ℓ hℓ => ?_
    have e : c ℓ = k := by_contra fun h => Finset.disjoint_left.1 (disjoint_spans_preserved h) (hc ℓ k hℓ) hℓ
    rw [← e]

variable (hu : (place_type_measure_minkowski_constructions.fin u).valid_encoding_structure_conditional_midpoint_protocol R)
include hu

theorem depth_tendsto_nonneg :
    Tendsto (fun i => Real.log (u i) / R.J i) (R.U : Filter ℕ) (𝓝 ((place_type_measure_minkowski_constructions.fin u).depth R)) :=
  hu.2.1.tendsto_log_approximation.1

theorem trivial_section_properties : S.admissible_sequence u (fun _ _ => shift_admissible_point.o) ∧ (S.choose_witness (.fin u)).ν 0 = S.scaled_base_point u fun _ _ => shift_admissible_point.o := by
  simpa only [normed_smul_metric_space.norm_smul_zero, theory_with_continuous_lub.zero_is_origin] using (S.finite_case_property hu).homogeneous_eval_relation 0 _ zero_converges_to_zero

theorem fixed_point_lift (Γ : ℕ → Subgroup exists_renaming_subgroup) (p : (S.choose_witness (.fin u)).B)
    (hp : ∀ h : ideal_saturation_main_theorems, (∀ i, h i ∈ Γ i) → h • p = p) :
    ∃ n, S.admissible_sequence u n ∧ S.scaled_base_point u n = p ∧ ∀ i, ∀ ℓ ∈ support_function_set (u i), ∀ h ∈ Γ i, h • n i ℓ = n i ℓ := by
  have link := S.finite_case_property hu
  obtain ⟨n, build_step_result, rfl⟩ := link.surj p
  have : ∀ i ℓ, IsIsometricSMul (Γ i) (S.A.X ℓ) := fun i ℓ => ⟨fun g => isometry_smul (S.A.X ℓ) g.1⟩
  have one := fun i => katet_metric_space.partial_fixed_point_bound (G := Γ i) (X := S.A.X) (support_function_set (u i)) (fun _ => sqrt_coeff_positive)
    (fun ℓ => (S.A.pl ℓ).level_set_is_closed) (fun _ => shift_admissible_point.o) (fun g ℓ => (S.A.degree_scalar_mult ℓ g.1 shift_admissible_point.o).2) (n i)
    fun g ℓ => ⟨S.A.ball_univ ℓ ▸ Set.mem_univ _, (S.A.degree_scalar_mult ℓ g.1 _).1.trans (build_step_result.1 i ℓ)⟩
  choose n' h mem fix of_target using one
  obtain ⟨uniform_integer_eigenvalue_bound, algebra_extension_property_valuation_approximation_main⟩ := link.m_smul_in_image (fun i => h i) n build_step_result
  have indicator_weighted_sum_circuit_complexity_encoding := link.embed_pair_l2_distance _ _ uniform_integer_eigenvalue_bound build_step_result
  rw [← algebra_extension_property_valuation_approximation_main, hp _ fun i => (h i).2, dist_self, zero_pow two_ne_zero] at indicator_weighted_sum_circuit_complexity_encoding
  have close : Tendsto (S.weighted_distance_sum_witness_weighted_valuation u n' n) (R.U : Filter ℕ) (𝓝 0) := by
    refine squeeze_zero (S.distance_nonneg_witness_weighted_valuation _ _) (fun i => ?_) (by simpa using indicator_weighted_sum_circuit_complexity_encoding.const_mul 2)
    rw [weighted_distance_sum_witness_weighted_valuation, weighted_distance_sum_witness_weighted_valuation, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (of_target i) (mul_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _))
  have compact_uniform_bound_adjoint_nilpotent_bilinear : S.admissible_sequence u n' := by
    obtain ⟨C, hC⟩ := build_step_result.2
    refine ⟨fun i ℓ => (mem i ℓ).2, 2 * 1 + 2 * C, ?_⟩
    filter_upwards [hC, close.eventually_le_const one_pos] with i h₁ h₂
    linarith [S.distance_triangle_inequality_witness_weighted_valuation_3 (u := u) n' n (fun _ _ => shift_admissible_point.o) i]
  refine ⟨n', compact_uniform_bound_adjoint_nilpotent_bilinear, ?_, fun i ℓ hℓ g hg => fix i ⟨g, hg⟩ ℓ hℓ⟩
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (tendsto_nhds_unique (link.embed_pair_l2_distance _ _ compact_uniform_bound_adjoint_nilpotent_bilinear build_step_result) close))

theorem normalized_sum_tends_to_depth_times_dist {x : S.X} {y} {n : S.family_of_points} (hy : S.homogeneous_eval_membership_relation y x.1) (hn : S.admissible_sequence u n) :
    Tendsto (fun i => (∑ ℓ ∈ support_function_set (u i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n i ℓ)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 ((place_type_measure_minkowski_constructions.fin u).depth R * (S.choose_witness (.fin u)).eval_right_branch x (S.scaled_base_point u n))) := by
  refine ((depth_tendsto_nonneg hu).mul ((S.finite_case_property hu).tendsto_condition x y n hy hn)).congr' ?_
  filter_upwards [hu.1] with i hi
  have log : 0 < Real.log (u i) := Real.log_pos (by exact_mod_cast hi)
  field_simp

theorem sum_le_dist {n : S.family_of_points} (hn : S.admissible_sequence u n) {a : ℝ}
    (ha : (place_type_measure_minkowski_constructions.fin u).depth R * dist (S.scaled_base_point u n) ((S.choose_witness (.fin u)).ν 0) < a) : ∀ᶠ i in (R.U : Filter ℕ),
    ∑ ℓ ∈ support_function_set (u i), dist (n i ℓ) shift_admissible_point.o * Real.log ℓ ≤ a * (S.lam i * R.J i) := by
  have h0 : 0 ≤ (place_type_measure_minkowski_constructions.fin u).depth R * dist (S.scaled_base_point u n) ((S.choose_witness (.fin u)).ν 0) :=
    mul_nonneg hu.2.1.tendsto_log_approximation.2 dist_nonneg
  have lim := ((depth_tendsto_nonneg hu).pow 2).mul ((S.finite_case_property hu).embed_pair_l2_distance _ _ hn (S.trivial_section_properties hu).1)
  rw [← (S.trivial_section_properties hu).2, ← mul_pow] at lim
  filter_upwards [lim.eventually_le_const (pow_lt_pow_left₀ ha h0 two_ne_zero), hu.1, S.lam_and_J_eventual_bounds]
    with i hi h2 ⟨hl, left_kernel_of_one_minus_eps, _⟩
  have a0 : 0 ≤ a := h0.trans ha.le
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun ℓ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _))
    (by positivity) two_ne_zero).1 ((S.cauchy_schwarz_bound_witness_weighted_valuation_2 (u := u) n (fun _ _ => shift_admissible_point.o) h2 (by positivity)).trans ?_)
  refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right hi (sq_nonneg (S.lam i * R.J i))).trans_eq (by ring))
  field_simp

end mirror_pair_structure
end entropy_decomposition_determinant.measure_minkowski_constructions
