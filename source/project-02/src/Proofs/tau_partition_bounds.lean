module

public import Proofs.triple_limit_lipschitz
import Proofs.prime_factorization_distance
import Proofs.minkowski_height_approximation
import Proofs.pi_submodule_lattice

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace ramification_data_hahn_series_order_ramification
variable {R : ultrafilter_growth_data} (S : ramification_data_hahn_series_order_ramification R)
private theorem tau_a_nonneg (τ : S.local_form_existence.geometric_data) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (τ.ok ⟨0, hm⟩).2.1.tendsto_log_approximation.2 dist_nonneg).trans (τ.depth_dist_bound ⟨0, hm⟩)

private theorem tau_bound_nonneg (τ : S.local_form_existence.geometric_data) : 0 ≤ τ.bound := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  · simp [cone_framework.geometric_data.bound, hm]
  · exact mul_nonneg (by positivity) (S.tau_a_nonneg τ hm)

private theorem tau_partition_existence (τ : S.local_form_existence.geometric_data) :
    ∃ (g : ideal_saturation_main_theorems) (I : Fin τ.m → ℕ → Finset pair_index_type_entropy_decomposition_determinant) (n : Fin τ.m → S.complex_points_of_subalgebra),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.admissible_sequence (τ.u k) (n k) ∧
        S.scaled_y0 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ support_function_set (τ.u k i), ∀ h ∈ stab_u (submodule_family_from_aux (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  have one := fun k => S.fixed_point_lift (τ.ok k)
    (fun i => (stab_u (submodule_family_from_aux (I k i))).comap (MulAut.conj (g i)).symm.toMonoidHom) (τ.pt k) fun h hh =>
      fix k h (hH k ▸ fun i ω m hm => congrFun (hh i ω) ⟨m, hm⟩)
  choose n build_step_result e fixed using one
  refine ⟨g, I, n, hI, fun k => ⟨build_step_result k, e k, fun i ℓ hℓ h hh => fixed k i ℓ hℓ _ ?_⟩⟩
  simpa [Subgroup.mem_comap, mul_assoc] using hh

theorem main_limit_bound_theorem (τ : S.local_form_existence.geometric_data) : ∃ ν : ℕ → adelic_structure.geometric_data S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.homogeneous_eval_membership_relation y x.1 → Tendsto (fun i => S.d.deficiency_minus_weighted_log (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.modified_energy_functional x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧
      matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ normed_smul_metric_space.norm_from_origin (y i).shift_by_neg_mean ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.deficiency_minus_weighted_log (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  rcases τ.m.eq_zero_or_pos with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstanceAs (IsEmpty (Fin 0))
    refine ⟨fun _ => .triv S.A, fun i ℓ h => absurd h (Finset.notMem_empty ℓ), fun x y hy => ?_,
      fun y ρ c ε hε hy => ?_⟩
    · simpa [entropy_structure.trivial_defect_eq_D, cone_framework.geometric_data.modified_energy_functional] using (ext_is_good.ht_well_defined_and_nonneg hy.1).1
    · filter_upwards [hy, S.eventually_pos_lambda_times_J] with i hi pos
      simp only [entropy_structure.trivial_defect_eq_D, cone_framework.geometric_data.bound, hm]
      have := S.d.depth_nonnegative hi.1
      have := mul_pos hε pos
      norm_num
      linarith
  obtain ⟨g, I, n, hI, hn⟩ := S.tau_partition_existence τ
  choose ν component_eval_map mem adjoin_element_of_sequence sum using fun i =>
    coprime_decomposition_sum hm (fun k => τ.u k i) (fun k => n k i) fun k => (hn k).1.1 i
  refine ⟨ν, fun i ℓ h => ⟨_, Nat.dvd_of_mem_primeFactors (mem_prime_factors_iff.1 (mem i ℓ h))⟩, fun x y hy => ?_,
    fun y ρ c ε hε hy => ?_⟩
  · have frobenius_composition : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
      simp only [Pairwise, eventually_all]
      exact fun k k' h => τ.disjoint_spans_preserved h
    have lim := (ext_is_good.ht_well_defined_and_nonneg hy.1).1.sub
      (tendsto_finsetSum Finset.univ fun k _ => S.normalized_sum_tends_to_depth_times_dist (τ.ok k) hy (hn k).1)
    simp only [fun k => (hn k).2.1] at lim
    refine lim.congr' ?_
    filter_upwards [frobenius_composition] with i hi
    rw [entropy_structure.deficiency_minus_weighted_log, sum i hi fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p, sub_div, Finset.sum_div]
  ·
    obtain ⟨a, close, ha⟩ : ∃ a, 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c < τ.bound * c + ε / 2 ∧ τ.𝔞 < a := by
      have cont : ContinuousAt (fun a => 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * a * c) τ.𝔞 := by fun_prop
      exact (((cont.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi τ.𝔞))).exists
    have a0 : 0 ≤ a := (S.tau_a_nonneg τ hm).trans ha.le
    have size := eventually_all.2 fun k => S.sum_le_dist (τ.ok k) (hn k).1 (a := a)
      ((hn k).2.1 ▸ (τ.depth_dist_bound k).trans_lt ha)
    filter_upwards [hy, size, S.lam_and_J_eventual_bounds, S.log_times_rho_dominated_by_lam_sq_J (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m)
      (mul_nonneg S.hA.nonneg (by positivity)) (Nat.cast_nonneg _) a0 (half_pos hε)]
      with i ⟨fin, int, hρ, hc⟩ size ⟨hl, left_kernel_of_one_minus_eps, _⟩ err
    have d_tau_bound_inequality := S.hA.partitioned_height τ.m (fun k => I k i) (g i) (ν i) (component_eval_map i) (a * (S.lam i * R.J i)) (hI i)
      (fun ℓ hℓ h hh => adjoin_element_of_sequence i ℓ ▸ (hn _).2.2 i ℓ (mem i ℓ hℓ) h hh) (fun k => le_trans ?_ (size k)) _ _ fin int
    · have main := mul_le_mul_of_nonneg_left hc
        (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * (a * (S.lam i * R.J i)) by positivity)
      have := mul_le_mul_of_nonneg_right close.le (show 0 ≤ (S.lam i : ℝ) ^ 2 * R.J i by positivity)
      linarith [err _ (Nat.cast_nonneg _) hρ]
    · rw [Finset.sum_congr rfl fun ℓ hℓ => by rw [adjoin_element_of_sequence i ℓ, (Finset.mem_filter.1 hℓ).2]]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun ℓ hℓ => ?_) fun ℓ _ _ =>
        mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
      exact (Finset.mem_filter.1 hℓ).2 ▸ mem i ℓ (Finset.mem_filter.1 hℓ).1

theorem d_tau_bound_inequality (τ : S.local_form_existence.geometric_data) (x : S.X) : -S.D x + τ.modified_energy_functional x ≤ τ.bound * norm_from_origin x := by
  obtain ⟨ν, -, lim, bound⟩ := S.main_limit_bound_theorem τ
  obtain ⟨y, hy, least⟩ := S.depth_achieved_by_height x
  obtain ⟨ρ, int, hρ⟩ := hy.1.range
  obtain ⟨K, hK⟩ := hρ.bound
  have range : ∀ᶠ i in (R.U : Filter ℕ), (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) := by
    filter_upwards [hK, R.power_ratio_dominated_by_J K (s := 1 / 10) (t := 1 / 2) (by norm_num) one_pos, S.lam_and_J_eventual_bounds] with i h₁ h₂ h
    rw [Real.norm_natCast, Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans h.2.1) _)] at h₁
    linarith
  have le : ∀ ε > 0, -(S.ht y - τ.modified_energy_functional x) ≤ τ.bound * (norm_from_origin x + ε) + ε := fun ε hε => by
    have norm := S.sublinear_bound_from_tendsto_ratio hy.tendsto_evaluation_at_limit.2.1 (lt_add_of_pos_right _ hε)
    refine le_of_tendsto (lim x y hy).neg ?_
    filter_upwards [bound y ρ (norm_from_origin x + ε) ε hε ((range.and norm).mono fun i h => ⟨hy.1.fin i, int i, h⟩),
      S.eventually_pos_lambda_times_J] with i hi pos
    rwa [← neg_div, div_le_iff₀ pos]
  have cont : ContinuousAt (fun ε => τ.bound * (norm_from_origin x + ε) + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds) 
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  rw [least] at this
  linarith

private theorem coprimality_preserved_under_domination {a c : ℕ → ℕ} (hc : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self c)) (h : ∀ i, a i ≤ c i) : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self a) := by
  obtain ⟨C, hC⟩ := hc
  refine ⟨C, hC.mono fun i hi => le_trans ?_ hi⟩
  simpa using h i

theorem main_inequality_with_coprime_decomposition_witness_weighted_valuation_2 {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.subexponential_growth_ultrafilter_limit_independence (card_le_pow_self c)) : ∀ (τ : S.local_form_existence.geometric_data) (A₀ A₁ : ℝ≥0) (z₀ z₁ gamma_in_level3_implies y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.bounded_function_subalgebra A₀ → z₁ ∈ S.bounded_function_subalgebra A₀ → gamma_in_level3_implies ∈ S.bounded_function_subalgebra A₀ → y ∈ S.bounded_function_subalgebra A₁ →
    -S.D y + τ.modified_energy_functional y + S.pair_interaction_sum a y z₀ + S.pair_interaction_sum b y z₁ + S.pair_interaction_sum c y gamma_in_level3_implies + S.valuation_weight_function_infinite_case a c y z₀ ≤
      (place_type_measure_minkowski_constructions.fin c).depth R * (norm_from_origin y * (S.box_kernel_intersection z₀ z₁ gamma_in_level3_implies + norm_from_origin y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.modified_energy_functional z₀) + (S.D z₁ - τ.modified_energy_functional z₁) + (S.D gamma_in_level3_implies - τ.modified_energy_functional gamma_in_level3_implies)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ gamma_in_level3_implies y frobenius_composition b₀ b₁ bi h_b_le_y
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have hbc : ∀ i, b i ≤ c i := fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  obtain ⟨ν, supp, lim, bound⟩ := S.main_limit_bound_theorem τ
  obtain ⟨x₀, r₀, e₀, i₀⟩ := S.depth_witness_with_bound b₀
  obtain ⟨x₁, r₁, e₁, i₁⟩ := S.depth_witness_with_bound b₁
  obtain ⟨frobenius_twist_def, reflection_fixes_v, block_index_injection, ii⟩ := S.depth_witness_with_bound bi
  obtain ⟨w, rw, embed_torsion, cons_none_inr_embedding⟩ := S.depth_witness_with_bound h_b_le_y
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  have l₀ : Tendsto (fun i => (ρ₀ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₀) := S.ceiling_ratio_tends_to_a_witness_weighted_valuation_2 A₀
  have l₁ : Tendsto (fun i => (ρ₁ i : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 A₁) := S.ceiling_ratio_tends_to_a_witness_weighted_valuation_2 A₁
  have int : ∀ i v, matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (![x₀ i, x₁ i, frobenius_twist_def i, w i] v) (![ρ₀ i, ρ₀ i, ρ₀ i, ρ₁ i] v) := fun i v => by
    fin_cases v
    exacts [(i₀ i).mono (le_max_right _ _), (i₁ i).mono (le_max_right _ _), (ii i).mono (le_max_right _ _),
      (cons_none_inr_embedding i).mono (le_max_right _ _)]
  have fin : ∀ i v, S.A.finite_step_range_condition (![x₀ i, x₁ i, frobenius_twist_def i, w i] v) := fun i v => by
    fin_cases v
    exacts [r₀.1.fin i, r₁.1.fin i, reflection_fixes_v.1.fin i, rw.1.fin i]
  choose h' iterate_set_finite pair_snd_has_int_bound h_norm_sq_3 cauchy_schwarz_inequality_bilinear_form_inequalities using fun i =>
    main_inequality_four_elements S.hA.descent_inequality_2 (h i) (le_max_left _ _) (le_max_left _ _) (fin i) (int i) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp, ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [eventually_all.2 frobenius_composition] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := supp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.eq_one_of_dvd_coprimes (hi k) hk hd)
  have real := S.tendsto_discrepancy_limit hac hc (ρ := ρ₁) (ρ' := ρ₀) (e := A₀ + A₁ + 1) rw r₀ (by
    filter_upwards [S.sublinear_bound_from_tendsto_ratio l₁ (c' := A₀ + A₁ + 1) (by linarith [A₀.coe_nonneg]),
      S.sublinear_bound_from_tendsto_ratio l₀ (c' := A₀ + A₁ + 1) (by linarith [A₁.coe_nonneg])] with i h₁ h₀
    exact ⟨int i 3, int i 0, h₁, h₀⟩)
  have left := ((((lim y w rw).neg.add (S.tendsto_limit_equals_pairing (coprimality_preserved_under_domination hc fun i => (hac i).2) rw r₀)).add
    (S.tendsto_limit_equals_pairing (coprimality_preserved_under_domination hc hbc) rw r₁)).add (S.tendsto_limit_equals_pairing hc rw reflection_fixes_v)).add real
  have right := (hc.tendsto_log_approximation.1.mul ((rw.tendsto_evaluation_at_limit.2.1.mul ((S.tendsto_to_defined_limit r₀ r₁ reflection_fixes_v).add rw.tendsto_evaluation_at_limit.1)).add
    ((l₁.pow 2).const_mul 9))).add (((lim z₀ x₀ r₀).add (lim z₁ x₁ r₁)).add (lim gamma_in_level3_implies frobenius_twist_def reflection_fixes_v))
  rw [e₀, e₁, block_index_injection] at right
  rw [embed_torsion] at left
  have total : Tendsto (fun i => ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) / S.lam i) (R.U : Filter ℕ) (𝓝 (3 * A₀ + A₁)) :=
    ((l₀.const_mul 3).add l₁).congr fun i => by push_cast; ring
  have le := fun ε (hε : 0 < ε) => le_of_tendsto (b := τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) (left.sub right) (by
    have range := S.sublinear_bound_from_tendsto_ratio total (lt_add_of_pos_right _ hε)
    have d_tau_bound_inequality := bound h' (fun i => 3 * ρ₀ i + ρ₁ i) (3 * A₀ + A₁ + ε) ε hε (by
      filter_upwards [range, S.lam_and_J_eventual_bounds,
        R.power_ratio_dominated_by_J (3 * A₀ + A₁ + ε) (s := 1 / 20) (t := 1 / 2) (by norm_num) one_pos] with i hi ⟨_, _, hl⟩ left_kernel_of_one_minus_eps
      have := mul_le_mul_of_nonneg_left hl (show 0 ≤ 3 * (A₀ : ℝ) + A₁ + ε by positivity)
      exact ⟨iterate_set_finite i, pair_snd_has_int_bound i, by linarith, (h_norm_sq_3 i).trans hi⟩)
    filter_upwards [d_tau_bound_inequality, off, range, S.cubic_log_dominated_by_lam_sq_J (e := 3 * A₀ + A₁ + ε) S.hA.nonneg hε, S.lam_and_J_eventual_bounds]
      with i d_tau_bound_inequality off range err ⟨hl, left_kernel_of_one_minus_eps, _⟩
    have := cauchy_schwarz_inequality_bilinear_form_inequalities i off
    have := err _ (Nat.cast_nonneg _) range
    rw [← mul_le_mul_iff_left₀ (show 0 < (S.lam i : ℝ) ^ 2 * R.J i by positivity)]
    simp only [triangular_map]
    field_simp
    linarith)
  have cont : ContinuousAt (fun ε => τ.bound * (3 * A₀ + A₁ + ε) + ε + ε) 0 := by fun_prop
  have := ge_of_tendsto (cont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall (s := Set.Ioi 0) le)
  have := mul_nonneg (S.tau_bound_nonneg τ) (show 0 ≤ 3 * (A₀ : ℝ) + A₁ by positivity)
  change _ ≤ R.weight_function_sieve_bilinear_intersection_axioms (fun i => Real.log (c i)) * (normed_smul_metric_space.norm_from_origin y.1 * (_ + normed_smul_metric_space.norm_from_origin y.1) + _) + _ + _
  linarith

end ramification_data_hahn_series_order_ramification

end entropy_decomposition_determinant.measure_minkowski_constructions
