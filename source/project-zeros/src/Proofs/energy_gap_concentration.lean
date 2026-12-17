module
public import Proofs.modular_filter_zeta
public import Proofs.automorphic_form_exist
public import Proofs.probabilistic_independence_bounds
import Proofs.dense_approx_truncation
import Proofs.zmod_nontrivial_element
import Proofs.zmod_reduction_lift
import Proofs.tower_norm_interpolation
import Proofs.probabilistic_independence_3
import Proofs.inductive_approximation_transfer
import all Proofs.dense_subset_construction
import all Proofs.probabilistic_independence_bounds_2
@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds

def energy_sum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hi_expand η l ^ 2 - lo η l ^ 2) / 2
def gap_sum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hi_expand η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def good_combinatorial_property (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, shift_join η l ⊆ open_interval_one_to_p p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, hi_expand η l ≤ lam) →
    ∃ ζ : measure_minkowski_constructions.greedy_basis_inductive W n,
    measure_minkowski_constructions.minkowski_functional_axioms ζ (energy_sum η Λ) (gap_sum η Λ) lam ∧ global_zeta_properties ζ (energy_sum η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n))
      (a : σ × Fin n → ℝ≥0),
      uniform_random_variable (fun ω α => E α ω) →
      dist (ζ E a) (measure_minkowski_constructions.pairing_map 𝒥 E a) ^ 2 ≤
        n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * log_ratio_expr η))

theorem lift_truncated_sequence [W.IsDense] {D : dense_data_structure W} {l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l)
    (L : step_finite_decomposition D η l) (n : ℕ) :
    ∃ T : bounded_lattice_hom_structure D n η l, ∀ j, T.G j = (L.G j).up n :=
  canonical_submodule_pair.exists_b_join h L n

private def prod_eval_apply (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, shift_join η l

private theorem set_is_open_module_map_teichmuller : IsOpen (prod_eval_apply η Λ) :=
  isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem variance_gap_positive {l : ℝ} (h : probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l) :
    0 < (hi_expand η l ^ 2 - lo η l ^ 2) / 2 := by
  have relative_measure_of_cell_submodule : (0 : ℝ) < l := by linarith [h.sum_le_sqrt_bound]
  rw [hi_expand, lo]; nlinarith [mul_pos (mul_pos relative_measure_of_cell_submodule relative_measure_of_cell_submodule) h.eta_pos, sq_nonneg (l * η)]

omit [NeZero p] in
private theorem measure_concentration_bound_module_map_teichmuller (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero_2 : Λ.Nonempty)
    (hI : ∀ l ∈ Λ, shift_join η l ⊆ open_interval_one_to_p p) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, hi_expand η l ≤ lam) :
    valid_encoding_structure_conditional_midpoint_protocol p (combined_subspace (prod_eval_apply η Λ)) lam := by
  refine ⟨integrable_indicator_set set_is_open_module_map_teichmuller.measurableSet (Set.iUnion₂_subset hI), fun μ => ?_, ?_⟩
  · by_cases hμ : μ ∈ prod_eval_apply η Λ
    · obtain ⟨l, hl', h_mu_property⟩ := Set.mem_iUnion₂.1 hμ
      rw [combined_subspace, Set.indicator_of_mem hμ, Real.toNNReal_le_iff_le_coe]
      exact h_mu_property.2.le.trans (hl l hl')
    · rw [combined_subspace, Set.indicator_of_notMem hμ]; exact zero_le
  · have k : inner_product_module_map_teichmuller p (combined_subspace (prod_eval_apply η Λ)) (combined_subspace (prod_eval_apply η Λ)) = _ := (partition_integral_and_bound h hl).1
    rw [k]
    exact Finset.sum_pos (fun l hl' => variance_gap_positive (h.par l hl')) kernel_nonzero_2

open Classical in
private theorem good_property_from_combinatorial_data [W.IsDense] {D : dense_data_structure W} (S : zeta_measure_structure D)
    (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (L : ∀ l : Λ, step_finite_decomposition D η l) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ)
    (e : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        ((L l).G (j + 1)).up n E) :
    good_combinatorial_property 𝒥 := by
  intro kernel_nonzero_2 hI lam hl
  have ok := measure_concentration_bound_module_map_teichmuller h kernel_nonzero_2 hI hl
  obtain ⟨k, k₁, determinant_nat_abs⟩ := partition_integral_and_bound h hl
  refine ⟨S.truncation_defect (combined_subspace (prod_eval_apply η Λ)) n, by rw [energy_sum, gap_sum, ← k, ← k₁]; exact S.property_row_ops_weighted_comb ok.pf ok.le,
    by rw [energy_sum, ← k]; exact S.exact set_is_open_module_map_teichmuller (Set.iUnion₂_subset hI) ok n, fun E a hE => ?_⟩
  rw [S.comb_equals hI 𝒥 (fun l j E hE => (e l j E hE).trans (S.link η l (h.par l l.2) (hI l l.2)
    (L l) (j + 1) _ (lift_reduction_interpolation.zmod_reduction_preserves_property (Nat.succ_le_of_lt j.2) hE)).symm) hE a]
  exact (S.distance_bound_weighted_sum_generators ok.pf (approximation_transfer_3.marginalize fun l hl => (property_of_transformed_function (hI l hl)).smul _) hE a).trans
    (mul_le_mul_of_nonneg_left determinant_nat_abs (by positivity))

private theorem good_combinatorial_property.core_morphism_map (c : Core W) {𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 c.W' n η Λ} (h : good_combinatorial_property 𝒥)
    {h_j_3 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) a,
      h_j_3.comb E a = c.core_morphism_map (𝒥.comb E a)) :
    good_combinatorial_property h_j_3 := by
  intro kernel_nonzero_2 hI lam hl
  obtain ⟨ζ, hz, hx, hd⟩ := h kernel_nonzero_2 hI lam hl
  refine ⟨restrict_coeval c ζ, lifted_weighted_structure_preserves_bound c hz, global_zeta_properties.core_morphism_map c hx, fun E a hE => ?_⟩
  rw [measure_minkowski_constructions.pairing_map, e]
  exact (c.core_map_is_isometry.dist_eq _ _).symm ▸ hd E a hE

open Classical in
theorem existence_good_combinatorial_object (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η)
    (h4 : η < 1 / 4) (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p)
    (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_expand η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : combinatorial_structure_probabilistic_independence_bounds_3 W n η Λ, (𝒥.variance_bound_property ∧ good_combinatorial_property 𝒥) ∧ ∀ l : Λ, ∃ S : dense_embedding_data W n l η,
      ∀ (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) =
        S.core_morphism_map (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_3 (exists_nontrivial_element_zmod_p p) W
  obtain ⟨D⟩ := exp_double_exp_bound (W := c.W')
  obtain ⟨S⟩ := zeta_measure_existence D hp
  have par : ∀ l ∈ Λ, probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds p η l := fun l hl' =>
    probabilistic_independence_bounds.valid_params_probabilistic_independence_bounds.valid_params_intro hp h0 h4 (hl l hl').1 (hl l hl').2
  let L : ∀ l : Λ, step_finite_decomposition D η l := fun l => (isometric_Lp_embedding (par l l.2)).some
  choose T hT using fun l : Λ => lift_truncated_sequence (par l l.2) (L l) n
  obtain ⟨𝒥, main_estimate_2, unit⟩ := existence_of_indicator_sieve par hd T hp ⟨h0, h4⟩
  obtain ⟨h_j_3, h_lift_property_2, he⟩ := c.lift_junction_with 𝒥 main_estimate_2
  refine ⟨h_j_3, ⟨h_lift_property_2, good_combinatorial_property.core_morphism_map c (good_property_from_combinatorial_data S ⟨par, hd⟩ L 𝒥
    fun l j E hE => (unit l j E hE).trans (by rw [hT l])) he⟩, fun l => ?_⟩
  let site : dense_embedding_data W n l η :=
    { W := c.W'
      φ := c.φ
      is_pow_of_succ := c.is_pow_of_succ Unit
      map_preserves_group_smul := c.g
      cone_maps_eq := c.F
      T := sub_fin_succ (T l) (par l l.2) }
  refine ⟨site, fun j E hE => ?_⟩
  rw [he]
  exact congrArg c.core_morphism_map (unit l j E hE)

end Prime

theorem good_property_is_diagonalizable {A : matroid_structure_entropy_decomposition_determinant_3} (d : entropy_structure A) {C} (h : d.good_curve_structure C) :
    main_automorphic_form_construction d fun p _ _ _ 𝒥 => good_combinatorial_property (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := rational_shadowing_eventually_exists (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventually_implies_log_interval_property (hc.and ((eventually_bounded_quantities n (by omega : 1 ≤ C₀)).and (J_dominates_const_times_lam_pow 2 1)))
  refine ⟨max b₀ 2, fun b hb' => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b (le_of_max_le_left hb'), eventually_ge_atTop 7,
    Real.tendsto_log_atTop.eventually_ge_atTop 3] with J left_kernel_of_one_minus_eps h_j_power_bound log_three_n_bounds Λ hΛ hdisj
  set η := (Real.log J)⁻¹ ^ 2 with hη
  have choice_a_n1_bound : 2 ≤ b := le_of_max_le_right hb'
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have inv_pow_bound : 9 ≤ Real.log J ^ b := le_trans (by nlinarith) (pow_le_pow_right₀ (by linarith) choice_a_n1_bound)
  have eta_lt_quarter : η < 1 / 4 := by
    rw [hη, inv_pow]; exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; nlinarith)
  have linear_le_tower : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ J := fun l hl => by
    have := (left_kernel_of_one_minus_eps l (hΛ l hl).1 (hΛ l hl).2).2.2
    rw [pow_one] at this
    exact ⟨by linarith [(hΛ l hl).1], this⟩
  have ex := fun (p : Nat.Primes) (hp : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    existence_good_combinatorial_object (A.res p) n η Λ (by positivity) eta_lt_quarter
      (fun l hl => ⟨(linear_le_tower l hl).1, (linear_le_tower l hl).2.trans (hJC.trans hp)⟩) hdisj
      (by exact_mod_cast (show (7 : ℝ) ≤ (p : ℕ) by linarith))
  choose 𝒥 jacket_instance site h_valuation_bound_15 using ex
  refine ⟨𝒥, fun p h h' => jacket_instance p h h', fun l j z L hz hz' hL => ?_⟩
  have P := left_kernel_of_one_minus_eps l (hΛ l l.2).1 (hΛ l l.2).2
  let 𝒮 : approximation_data_field_sieve_construction A n C₀ ⟨J, l⟩ := fun q => site q.1 q.2.1 q.2.2 l
  have padic_lie_hyp : 10 * Sc.sc_log_nat_ceil_bound ⟨J, l⟩ n C₀ ≤ z := by
    have h4 : Sc.sc_log_nat_ceil_bound ⟨J, l⟩ n C₀ ≤ ((n + 4) * C₀ + 21) * Real.log J := P.2.1.2.1
    have := mul_le_mul_of_nonneg_right (show (10 * ((n + 4) * C₀ + 21) : ℝ) ≤
      (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) by exact_mod_cast le_max_right _ _)
      (show 0 ≤ Real.log J by linarith)
    linarith
  obtain ⟨y, hy, hlift⟩ := P.1 j 𝒮 z padic_lie_hyp hz' L hL
  obtain ⟨option_condition, hcard, cone_satisfaction⟩ := hlift
  have h_last_bound_3 : 0 ≤ (l : ℝ) := by linarith [(hΛ l l.2).1]
  refine ⟨y, option_condition, hy.fin, hy.mean, ?_, ?_, ?_, hcard, fun p h h' hp E I hE aux_hypothesis_2 h_l_exists hpr => ?_⟩
  · exact hy.range.2 _ (by simp only [Sc.t]; linarith)
  · exact (hy.range.mono (show (⟨J, l⟩ : Sc).t + 1 ≤ Real.log J + 2 by
      simp only [Sc.t]; linarith)).1
  · refine hy.ht.trans ?_
    have e : Sc.sc_bound_coefficient ⟨J, l⟩ * (((j : ℕ) + 1 : ℕ) : ℝ) * z =
        (1 + 3 / √(Real.log J)) * (j + 1) * lo η l * log_ratio_expr η * z := by
      simp only [Sc.sc_bound_coefficient, Sc.t, Sc.sc_v_eq_inv_log_j_sq]; push_cast; ring
    rw [e]
    gcongr
    calc (l : ℝ) ^ c ≤ (Real.log J ^ b) ^ c := pow_le_pow_left₀ h_last_bound_3 (hΛ l l.2).2 c
      _ = Real.log J ^ (b * c) := (pow_mul _ _ _).symm
      _ ≤ Real.log J ^ _ := pow_le_pow_right₀ (by linarith) (by exact_mod_cast le_max_left _ _)
  · have dep : DependsOn (fun ω => E ω ≠ (L ω : ZMod ((p : ℕ) ^ n))) (I : Set pair_index_type_entropy_decomposition_determinant) :=
      fun ω ω' e => by simp only [depends_on_iff_ker_partition.2 aux_hypothesis_2 e, depends_on_iff_ker_partition.2 h_l_exists e]
    have hat : zmod_equidistribution_main ⟨J, l⟩ E L := ⟨hE, by
      simpa [slice_by_fixed_q, prob_eq_finite_sum dep] using hpr⟩
    rw [h_valuation_bound_15 p h h' l j E hE]
    refine (cone_satisfaction ⟨p, h, h'⟩ hp E hat).trans ?_
    simp only [Sc.sc_inv_t_pow_a, Sc.t]
    linarith [show (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 by positivity]

end entropy_decomposition_determinant.module_map_teichmuller
