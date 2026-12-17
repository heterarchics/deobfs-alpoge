module
public import Proofs.sweep_map_exactness
public import Proofs.automorphic_form_exist
public import Proofs.probabilistic_independence_bounds_2
import Proofs.dense_truncation_refinement
import Proofs.zmod_alg_closure_element
import Proofs.zmod_gauss_sum_reduction
import Proofs.convex_comb_norm_bounds
import Proofs.probabilistic_independence_2
import Proofs.probabilistic_approx_bounds
import all Proofs.dense_lattice_construction
import all Proofs.probabilistic_independence_bounds_5

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller
open normed_smul_metric_space probabilistic_independence_bounds

def energy_sum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hi_embedding η l ^ 2 - lo η l ^ 2) / 2
def gap_sum (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hi_embedding η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def approximation_bound_property_module_map_teichmuller (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, shift_join η l ⊆ support_interval p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, hi_embedding η l ≤ lam) → ∃ ζ : measure_minkowski_constructions.greedy_basis_inductive W n,
    measure_minkowski_constructions.minkowski_functional_axioms ζ (energy_sum η Λ) (gap_sum η Λ) lam ∧ global_zeta_properties ζ (energy_sum η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → product_finite_type → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      uniform_random_variable (fun ω α => E α ω) →
      dist (ζ E a) (measure_minkowski_constructions.pairing_map 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * eval_option_pl_u η))

set_option linter.unusedSectionVars false in
theorem dense_truncation_existence [W.IsDense] {D : dense_data_structure W} {l : ℝ} (h : probabilistic_independence_bounds.sieve_parameter_conditions p η l) (L : step_finite_decomposition D η l) (n : ℕ) :
    ∃ T : algebraic_cocycle_data D n η l, ∀ j, T.G j = (L.G j).up n :=
  canonical_submodule_pair.exists_sup_shift h L n

private def prod_eval_apply (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, shift_join η l

private theorem union_of_sets_is_open : IsOpen (prod_eval_apply η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem union_of_sets_subset_ball (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) : prod_eval_apply η Λ ⊆ support_interval p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem positive_measure_of_nonempty (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero_3 : Λ.Nonempty) : 0 < energy_sum η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) kernel_nonzero_3
  obtain ⟨-, eta_pos, eta_lt_quarter, height_2_decomposition, -⟩ := h.par l hl
  have lo_positive_row_ops_weighted_comb : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have h_lo_lt_hi : lo η l < hi_embedding η l := by rw [lo, hi_embedding]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem bound_on_union_of_sets (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ) (kernel_nonzero_3 : Λ.Nonempty) (hI : ∀ l ∈ Λ, shift_join η l ⊆ support_interval p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi_embedding η l ≤ lam) : valid_encoding_structure_conditional_midpoint_protocol p (weight_function_sum_of_ratios (prod_eval_apply η Λ)) lam where
  pf := integrable_indicator_set union_of_sets_is_open.measurableSet (union_of_sets_subset_ball hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, h_witness_15, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l h_witness_15))
  pos := (partition_sum_bounds h hl).1 ▸ positive_measure_of_nonempty h kernel_nonzero_3

open Classical in
private theorem good_covering_exists [W.IsDense] {D : dense_data_structure W} (S : zeta_function_structure D) (h : cone_pairing_decomposition.valid_partition_condition_cone_pairing_decomposition p η Λ)
    (L : ∀ l : Λ, step_finite_decomposition D η l) (𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    approximation_bound_property_module_map_teichmuller 𝒥 := by
  intro kernel_nonzero_3 hI lam hl
  have ok := bound_on_union_of_sets h kernel_nonzero_3 hI hl
  obtain ⟨node_ceil_bound, sum_lo_times_log_ratio_endpoints, of_target⟩ := partition_sum_bounds h hl
  have zeta := S.weighted_sum_is_homomorphism (n := n) ok.pf ok.le
  have exact := S.exact union_of_sets_is_open (union_of_sets_subset_ball hI) ok n
  rw [prod_eval_apply, node_ceil_bound] at zeta exact
  rw [sum_lo_times_log_ratio_endpoints] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, uniform_random_variable E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (interval_indicator_probabilistic_independence_bounds_2 η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (lift_reduction_interpolation.exponential_sum_preserved_under_reduction j.2 hE)).symm
  have steps : approximation_transfer_3 p (∑ l ∈ Λ, (lo η l).toNNReal • interval_indicator_probabilistic_independence_bounds_2 η l) := approximation_transfer_3.derivation_finite_sum_bound fun l hl => (integrable_charfunc (hI l hl)).smul _
  rw [S.comb_equals_ideal_map_of_weighted_sum hI 𝒥 link hE a]
  exact (S.squared_distance_bound_for_ideal_maps ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left of_target (by positivity))

private theorem approximation_bound_property_module_map_teichmuller.map_2 (c : Core W) {𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 c.W' n η Λ} (h : approximation_bound_property_module_map_teichmuller 𝒥) {h_j : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → product_finite_type → ZMod (p ^ n)) a, h_j.comb E a = c.map_2 (𝒥.comb E a)) :
    approximation_bound_property_module_map_teichmuller h_j := by
  intro kernel_nonzero_3 hI lam hl
  obtain ⟨ζ, zeta, exact, of_target⟩ := h kernel_nonzero_3 hI lam hl
  refine ⟨restrict_coeval c ζ, restrict_preserves_module_map_teichmuller_2 c zeta, exact.map_2 c, fun E a hE => ?_⟩
  have pairing_map : measure_minkowski_constructions.pairing_map h_j E a = c.map_2 (measure_minkowski_constructions.pairing_map 𝒥 E a) := e _ _
  rw [pairing_map]
  exact (congrArg (· ^ 2) (c.core_map_is_isometry.dist_eq _ _)).trans_le (of_target E a hE)

open Classical in
theorem main_covering_existence_module_map_teichmuller (W : alg_closure_zmod_p_probabilistic_independence_bounds p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi_embedding η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : combinatorial_structure_probabilistic_independence_bounds_2 W n η Λ, (𝒥.variance_and_distance_property ∧ approximation_bound_property_module_map_teichmuller 𝒥) ∧ ∀ l : Λ, ∃ S : dense_embedding_data W n l η, ∀ (j : Fin n) E, uniform_random_variable E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.map_2 (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := core_nonempty_probabilistic_independence_bounds_2 (exists_nontrivial_element_zmod_alg_closure p) W
  obtain ⟨D⟩ := exp_tower_bound (W := c.W')
  obtain ⟨S⟩ := zeta_function_exists D hp
  have h : ∀ l ∈ Λ, probabilistic_independence_bounds.sieve_parameter_conditions p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, step_finite_decomposition D η l := fun l => (sorted_enumeration_exists (h l l.2)).some
  choose T hT using fun l : Λ => dense_truncation_existence (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := jacket_existence_for_large_prime h hd T hp ⟨h0, h4⟩
  obtain ⟨h_j, hK', e'⟩ := c.lift_jungle_with_property 𝒥 hK
  have ex : approximation_bound_property_module_map_teichmuller 𝒥 := good_covering_exists S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨h_j, ⟨hK', ex.map_2 c e'⟩, fun l => ⟨⟨c.W', c.φ, c.log_cubed_bound Unit, c.g, c.F, sub_fin_succ (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.map_2 (e l j E hE))⟩⟩
end Prime

theorem good_covering_is_property {A : adelic_structure} (d : entropy_structure A) {C} (h : d.good_curve_structure C) :
    main_automorphic_form_construction d fun p _ _ _ 𝒥 => approximation_bound_property_module_map_teichmuller (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := eventual_bound (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := eventual_implies_log_bound (hc.and ((eventually_triple_bound_on n (C₀ := C₀) (by omega)).and (eventually_t_le_lam_le_J.and (J_dominates_poly_in_lam 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H left_kernel_of_one_minus_eps ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have eta_bound : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    main_covering_existence_module_map_teichmuller (p := p) (A.res p) n _ Λ hη eta_bound (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (left_kernel_of_one_minus_eps.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.sc_log_nat_ceil_bound ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, option_condition, ht_result, cone_satisfaction⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, option_condition, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, ht_result, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.ratio_mod_p, Sc.t, Sc.inverse_log_squared]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have not_indep_x : DependsOn (fun ω => E ω ≠ int_to_zmod_reduction _ L ω) (I : Set pair_index_type_entropy_decomposition_determinant) := fun ω ω' hω => by
      simp only [int_to_zmod_reduction, depends_on_iff_ker_containment.2 hI hω, depends_on_iff_ker_containment.2 hI' hω]
    have := cone_satisfaction ⟨p, h₁, h₂⟩ hp E ⟨hE, (depends_on_measure_eq_finite_sum not_indep_x).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.scaled_lambda, Sc.t]; linarith)

end entropy_decomposition_determinant.module_map_teichmuller
