module
public import Proofs.triple_limit_lipschitz
import Proofs.factorization_log_distances
import Proofs.matrix_valuation_height
import Proofs.pi_map_submodule_rank

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions

open normed_smul_metric_space
namespace mirror_pair_structure
variable {R : ultrafilter_growth_data} (S : mirror_pair_structure R)

private theorem nonneg_of_positive_m (τ : S.choose_bounded_ideal_data.geometric_data) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (ultrafilter_growth_data.subexponential_growth_ultrafilter_limit_independence.log_limit_convergence (τ.ok ⟨0, hm⟩).2.1).2 dist_nonneg).trans (τ.depth_dist_bound ⟨0, hm⟩)

private theorem bound_nonneg_witness_weighted_valuation (τ : S.choose_bounded_ideal_data.geometric_data) : 0 ≤ τ.bound := by
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  · simp [cone_framework.geometric_data.bound, hm]
  · exact mul_nonneg (by positivity) (nonneg_of_positive_m S τ hm)

private theorem exists_pairwise_disjoint_partition (τ : S.choose_bounded_ideal_data.geometric_data) :
    ∃ (g : ideal_saturation_main_theorems) (I : Fin τ.m → ℕ → Finset pair_index_type_entropy_decomposition_determinant) (n : Fin τ.m → S.family_of_points),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.is_bounded_nondegenerate (τ.u k) (n k) ∧
        S.scaled_y0 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ support_function_set (τ.u k i), ∀ h ∈ lift_matrix_invariance (submodule_family_from_aux (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  let Γ : Fin τ.m → ℕ → Subgroup exists_renaming_subgroup := fun k i =>
    (lift_matrix_invariance (submodule_family_from_aux (I k i))).map (MulAut.conj (g i)).toMonoidHom
  choose n extract_witness_from_existential_bounded_field_degree_framework existence_special_eigenvector hn using fun k => S.exists_fixed_point_under_subgroups (τ.ok k) (Γ k) (τ.pt k) fun h hh => by
    refine fix k h ?_
    rw [hH k]
    intro i ω m hm
    obtain ⟨x, hx, e⟩ := Subgroup.mem_map.1 (hh i)
    have : (g i)⁻¹ * h i * g i = x := by
      rw [← e]
      simp [mul_assoc]
    rw [this]
    exact nonzero_eval_subtype.agree_on_set_iff.1 (hx ω) m hm
  exact ⟨g, I, n, hI, fun k => ⟨extract_witness_from_existential_bounded_field_degree_framework k, existence_special_eigenvector k,
    fun i ℓ hℓ h hh => hn k i ℓ hℓ _ (Subgroup.mem_map.2 ⟨h, hh, rfl⟩)⟩⟩

private theorem dominated_sequence_preserves_property {a c : ℕ → ℕ} (hc : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements c)) (h : ∀ i, a i ≤ c i) :
    R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements a) := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, hC.mono fun i hi => le_trans (by simpa using h i) hi⟩

private theorem eventually_bounded_by_sqrt_j (e : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, r ≤ e * S.lam i → r ≤ R.J i ^ (1 / 2 : ℝ) := by
  filter_upwards [S.lam_and_j_bounds_eventually, R.power_dominated_by_higher_power (|e| + 1) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) one_pos]
    with i hs hr r h
  have left_kernel_of_one_minus_eps : 0 ≤ R.J i ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by linarith [hs.2.1]) _
  have := mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg e)
  nlinarith [le_abs_self e, hs.1]

theorem main_existence_and_upper_bound (τ : S.choose_bounded_ideal_data.geometric_data) : ∃ ν : ℕ → matroid_structure_entropy_decomposition_determinant_3.geometric_data S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.structure_lt_m y x.1 → Tendsto (fun i => S.d.corrected_integral_def (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.power_param x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.finite_step_range_condition (y i) ∧
      matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ normed_smul_metric_space.p_adic_norm_formula (y i).is_rat_of ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.corrected_integral_def (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  classical
  obtain ⟨g, I, n, hI, hn⟩ := exists_pairwise_disjoint_partition S τ
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstance
    have e : ∀ y, S.d.corrected_integral_def (matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv S.A) y = S.d.D y := fun y => by
      simp [entropy_structure.corrected_integral_def, matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv]
    have defect_term_zero : ∀ x, τ.power_param x = 0 := fun x => by simp [cone_framework.geometric_data.power_param]
    have tau_bound_zero : τ.bound = 0 := by simp [cone_framework.geometric_data.bound, hm]
    refine ⟨fun _ => matroid_structure_entropy_decomposition_determinant_3.geometric_data.triv S.A, fun i ℓ hℓ => absurd hℓ (Finset.notMem_empty _),
      fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
    · simpa [e, defect_term_zero] using (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg rep.1).1
    · filter_upwards [S.lam_sq_times_j_positive, h] with i hs hi
      rw [e, tau_bound_zero, zero_mul, zero_add]
      nlinarith [S.d.D_nonneg_witness_weighted_valuation hi.1]
  choose ν tuple_x hsupp h_support_prop hsum using fun i =>
    exists_coprime_decomposition hm (fun k => τ.u k i) (fun k => n k i) fun k ℓ => (hn k).1.1 i ℓ
  have distance_bound_for_approximants_probabilistic_independence_bounds : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
    have reindex_valuation : ∀ k k' : Fin τ.m, ∀ᶠ i in (R.U : Filter ℕ), k ≠ k' →
        Nat.Coprime (τ.u k i) (τ.u k' i) := fun k k' => by
        by_cases e : k = k'
        · exact .of_forall fun _ h' => absurd e h'
        · exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (τ.u k' i) from τ.disjoint_spans_preserved e).mono
            fun _ hi _ => hi
    filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (reindex_valuation k)]
      with i hi k k' e
    exact hi k k' e
  refine ⟨ν, fun i ℓ hℓ => ⟨tuple_x i ℓ, Nat.dvd_of_mem_primeFactors (prime_in_primeFactors_iff.1 (hsupp i ℓ hℓ))⟩,
    fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
  ·
    have reindex_valuation : ∀ k, Tendsto
        (fun i => (∑ ℓ ∈ support_function_set (τ.u k i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n k i ℓ)) /
          ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
        (𝓝 ((transcendental_witness.fin (τ.u k)).depth R * S.choose_bounded_ideal_data.eval_right_branch _ x (τ.pt k))) := fun k => by
      rw [← (hn k).2.1]
      exact S.tendsto_weighted_sum_depth (τ.ok k) rep (hn k).1
    have lim := (good_sequence_properties.diameter_over_lambda_sq_J_tendsto_and_nonneg rep.1).1.sub (tendsto_finsetSum Finset.univ fun k _ => reindex_valuation k)
    unfold cone_framework.geometric_data.power_param
    refine lim.congr' (distance_bound_for_approximants_probabilistic_independence_bounds.mono fun i hi => ?_)
    have split := hsum i hi (fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p)
    dsimp only
    unfold entropy_structure.corrected_integral_def
    rw [split, sub_div, Finset.sum_div]
  ·
    have depth_dist_bound := nonneg_of_positive_m S τ hm
    have hK : 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| := by positivity
    obtain ⟨η, hη, h_eta_7⟩ : ∃ η : ℝ, 0 < η ∧ η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c|) ≤ ε / 2 := by
      refine ⟨ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1), by positivity, ?_⟩
      have := div_mul_cancel₀ (ε / 2) (show 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1 ≠ 0 by linarith)
      nlinarith [show 0 < ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1) by positivity]
    have sizes : ∀ᶠ i in (R.U : Filter ℕ), ∀ k,
        ∑ ℓ ∈ support_function_set (τ.u k i), dist (n k i ℓ) chain_of_boxes.o * Real.log ℓ ≤
          (τ.𝔞 + η) * (S.lam i * R.J i) :=
      Filter.eventually_all.2 fun k => S.box_distance_bound (τ.ok k) (hn k).1
        (by rw [(hn k).2.1]; exact lt_of_le_of_lt (τ.depth_dist_bound k) (by linarith))
    filter_upwards [sizes, h, S.lam_and_j_bounds_eventually, S.lam_sq_times_j_positive,
      S.log_times_rho_dominated_by_lam_sq_j (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m) (a := τ.𝔞 + η) (ε := ε / 2)
        (mul_nonneg S.hA.nonneg (by positivity)) (by positivity) (by linarith) (by linarith)]
      with i log_height_upper_bound_height_bounds_and_monotonicity hi eval2_homogeneous_scaling_compatible_embedding_lifting hs h_sum_bound_4
    have fix : ∀ ℓ ∈ (ν i).supp, ∀ h ∈ lift_matrix_invariance (submodule_family_from_aux (I (tuple_x i ℓ) i)),
        (g i * h * (g i)⁻¹) • (ν i).n ℓ = (ν i).n ℓ := fun ℓ hℓ h hh => by
      rw [h_support_prop i ℓ]
      exact (hn _).2.2 i ℓ (hsupp i ℓ hℓ) h hh
    have size : ∀ k, ∑ ℓ ∈ (ν i).supp with tuple_x i ℓ = k, dist ((ν i).n ℓ) chain_of_boxes.o * Real.log ℓ ≤
        (τ.𝔞 + η) * (S.lam i * R.J i) := fun k => by
      calc _ = ∑ ℓ ∈ (ν i).supp with tuple_x i ℓ = k, dist (n k i ℓ) chain_of_boxes.o * Real.log ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by rw [h_support_prop i ℓ, (Finset.mem_filter.1 hℓ).2]
        _ ≤ ∑ ℓ ∈ support_function_set (τ.u k i), dist (n k i ℓ) chain_of_boxes.o * Real.log ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2 ▸ hsupp i ℓ (Finset.mem_filter.1 hℓ).1)
              fun ℓ _ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
        _ ≤ _ := log_height_upper_bound_height_bounds_and_monotonicity k
    have law := S.hA.partitioned_height τ.m (fun k => I k i) (g i) (ν i) (tuple_x i)
      ((τ.𝔞 + η) * (S.lam i * R.J i)) (hI i) fix size (y i) (ρ i) hi.1 hi.2.1
    have err := h_sum_bound_4 (ρ i) (Nat.cast_nonneg _) hi.2.2.1
    have h_compat_2 : 0 ≤ (S.lam i : ℝ) * R.J i := mul_nonneg (Nat.cast_nonneg _) (by linarith [eval2_homogeneous_scaling_compatible_embedding_lifting.2.1])
    have t1 := mul_le_mul_of_nonneg_left hi.2.2.2
      (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) by positivity)
    have t2 : η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hη.le) h_eta_7
    have sum_bounded_by_next_growth := mul_le_mul_of_nonneg_right t2 hs.le
    have opaque_implication_3 : 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) * (c * S.lam i) =
        τ.bound * c * ((S.lam i : ℝ) ^ 2 * R.J i) +
          η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
      simp only [cone_framework.geometric_data.bound]
      ring
    nlinarith

theorem at_5 (τ : S.choose_bounded_ideal_data.geometric_data) (x : S.X) : -S.D x + τ.power_param x ≤ τ.bound * p_adic_norm_formula x := by
  obtain ⟨ν, -, lim, le⟩ := S.main_existence_and_upper_bound τ
  have hb := bound_nonneg_witness_weighted_valuation S τ
  have bdd : ∀ (A : ℝ≥0) (x : S.X), x ∈ S.bounded_on A → -S.D x + τ.power_param x ≤ τ.bound * p_adic_norm_formula x := by
    intro A x hx
    obtain ⟨y, rep, ht, scaled_ker_projection⟩ := S.witness_bounded_by_ceiling hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (τ.bound + 1) := by positivity
    have hc : p_adic_norm_formula x < p_adic_norm_formula x + η / (τ.bound + 1) := lt_add_of_pos_right _ hδ
    have ev := le y (fun i => ⌈(A : ℝ) * S.lam i⌉₊) (p_adic_norm_formula x + η / (τ.bound + 1))
      (η / (τ.bound + 1)) hδ (by
      filter_upwards [S.eventually_bounded_by_sqrt_j (A + 1), S.eventually_bounded_by_lam (structure_lt_m.tendsto_norm_smul_seq rep).2.1 hc, S.lam_and_j_bounds_eventually]
        with i hr hn hs
      refine ⟨rep.1.fin i, scaled_ker_projection i, hr _ ?_, hn⟩
      have := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * S.lam i by positivity)
      nlinarith [hs.1])
    have lim' := le_of_tendsto (lim x y rep).neg (by
      filter_upwards [ev, S.lam_sq_times_j_positive] with i hi hs
      rw [← neg_div, div_le_iff₀ hs]
      exact hi)
    have e : τ.bound * (η / (τ.bound + 1)) + η / (τ.bound + 1) = η := by
      field_simp
    rw [ht] at lim'
    nlinarith
  have cont : Continuous τ.power_param := by
    unfold cone_framework.geometric_data.power_param
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have L := S.f_prime_additive (τ.ok a)
    refine (LipschitzWith.of_dist_le' (K := dist (τ.pt a) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).ν 0))
      fun x z => ?_).continuous
    have h1 := L.bilinear_lipschitz_bound x z (τ.pt a) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).ν 0)
    have h2 := L.bilinear_lipschitz_bound z x (τ.pt a) ((S.valuation_subring_from_prime_ideal_valuation_galois_descent _).ν 0)
    rw [L.bilinear_form_vanishes_at_origin, L.bilinear_form_vanishes_at_origin] at h1 h2
    change dist ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (transcendental_witness.fin (τ.u a))).eval_right_branch x (τ.pt a))
      ((S.valuation_subring_from_prime_ideal_valuation_galois_descent (transcendental_witness.fin (τ.u a))).eval_right_branch z (τ.pt a)) ≤ _
    rw [Real.dist_eq, abs_le]
    rw [dist_comm z x] at h2
    constructor <;> linarith
  have key : ∀ a : ℝ≥0, -S.D x + τ.power_param x ≤
      τ.bound * p_adic_norm_formula x + (τ.power_param x - τ.power_param (S.is_rat_trunc a x)) := fun a => by
    have := bdd _ _ (show S.is_rat_trunc a x ∈ S.bounded_on (2 * a) from S.scaled_action_maps_to_scaled_set a x.1 x.2)
    nlinarith [S.trunc_D_le a x, mul_le_mul_of_nonneg_left (S.truncation_op_monotone a x) hb]
  have padic_matrix_limit_exists : Tendsto (fun a : ℝ≥0 => τ.bound * p_adic_norm_formula x + (τ.power_param x - τ.power_param (S.is_rat_trunc a x))) atTop
      (𝓝 (τ.bound * p_adic_norm_formula x)) := by
    have := (tendsto_const_nhds (x := τ.bound * p_adic_norm_formula x)).add
      ((tendsto_const_nhds (x := τ.power_param x)).sub ((cont.tendsto x).comp (S.trunc_tendsto x)))
    rw [sub_self, add_zero] at this
    exact this
  exact ge_of_tendsto padic_matrix_limit_exists (.of_forall key)

theorem bottom_le_lie_ideal {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements c)) : ∀ (τ : S.choose_bounded_ideal_data.geometric_data) (A₀ A₁ : ℝ≥0) (z₀ z₁ gamma_in_level3_implies y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.bounded_on A₀ → z₁ ∈ S.bounded_on A₀ → gamma_in_level3_implies ∈ S.bounded_on A₀ → y ∈ S.bounded_on A₁ →
    -S.D y + τ.power_param y + S.pair_interaction_sum a y z₀ + S.pair_interaction_sum b y z₁ + S.pair_interaction_sum c y gamma_in_level3_implies + S.valuation_weight_function_infinite_case a c y z₀ ≤
      (transcendental_witness.fin c).depth R * (p_adic_norm_formula y * (S.separable_element z₀ z₁ gamma_in_level3_implies + p_adic_norm_formula y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.power_param z₀) + (S.D z₁ - τ.power_param z₁) + (S.D gamma_in_level3_implies - τ.power_param gamma_in_level3_implies)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ gamma_in_level3_implies y hcop h₀ h₁ hi hy
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have ha : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements a) := dominated_sequence_preserves_property hc fun i => (hac i).2
  have hb : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements b) := dominated_sequence_preserves_property hc fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure := bound_nonneg_witness_weighted_valuation S τ
  obtain ⟨ν, hsupp, lim, le⟩ := S.main_existence_and_upper_bound τ
  obtain ⟨w₀, r₀, e₀, l₀⟩ := S.witness_bounded_by_ceiling h₀
  obtain ⟨w₁, r₁, e₁, l₁⟩ := S.witness_bounded_by_ceiling h₁
  obtain ⟨wi, reflection_fixes_v, block_index_injection, li⟩ := S.witness_bounded_by_ceiling hi
  obtain ⟨v, int_to_real_add_hom, ev, lv⟩ := S.witness_bounded_by_ceiling hy
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  choose h' iterate_set_finite option_extension h_norm_sq_2 bound using fun i =>
    main_inequality_with_coprime S.hA.descent_inequality_2 (h i) (le_max_left 1 _) (le_max_left 1 _)
      (z₀ := w₀ i) (z₁ := w₁ i) (gamma_in_level3_implies := wi i) (y := v i) (ρ₀ := ρ₀ i) (ρ₁ := ρ₁ i)
      (fun k => by fin_cases k; exacts [r₀.1.fin i, r₁.1.fin i, reflection_fixes_v.1.fin i, int_to_real_add_hom.1.fin i])
      (fun k => by
        fin_cases k
        exacts [matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono (l₀ i) (le_max_right _ _),
          matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono (l₁ i) (le_max_right _ _),
          matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono (li i) (le_max_right _ _), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono (lv i) (le_max_right _ _)]) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp,
      ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [Filter.eventually_all.2 hcop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := hsupp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hk (hi k)) hd)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (v i) (ρ₁ i) ∧ matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations (w₀ i) (ρ₀ i) ∧
      (ρ₁ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i ∧ (ρ₀ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i := by
    filter_upwards [S.eventually_bounded_by_lam (S.ceiling_ratio_tends_to_a_witness_weighted_valuation_3 A₁)
        (show (A₁ : ℝ) < A₀ + A₁ + 1 by linarith [A₀.coe_nonneg]),
      S.eventually_bounded_by_lam (S.ceiling_ratio_tends_to_a_witness_weighted_valuation_3 A₀) (show (A₀ : ℝ) < A₀ + A₁ + 1 by linarith [A₁.coe_nonneg])]
      with i h1 h2
    exact ⟨matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono (lv i) (le_max_right _ _), matrix_step_filtration_foundations.is_step_function_matrix_step_filtration_foundations.mono (l₀ i) (le_max_right _ _),
      h1, h2⟩
  have sF : Tendsto (fun i => (-S.d.corrected_integral_def (ν i) (v i) + S.A.power_param (a i) (v i) (w₀ i) +
      S.A.power_param (b i) (v i) (w₁ i) + S.A.power_param (c i) (v i) (wi i) +
      S.d.cross_entropy_sum (v i) (w₀ i) (ρ₁ i) (ρ₀ i) (c i / a i)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (-(S.ht v - τ.power_param y) + S.pair_interaction_sum a y z₀ + S.pair_interaction_sum b y z₁ +
        S.pair_interaction_sum c y gamma_in_level3_implies + S.valuation_weight_function_infinite_case a c y z₀)) :=
    (((((lim y v int_to_real_add_hom).neg.add (S.normalized_sum_converges_to ha int_to_real_add_hom r₀)).add (S.normalized_sum_converges_to hb int_to_real_add_hom r₁)).add
      (S.normalized_sum_converges_to hc int_to_real_add_hom reflection_fixes_v)).add (S.tendsto_normalized_distance hac hc int_to_real_add_hom r₀ hρ)).congr fun i => by ring
  have inner : Tendsto (fun i => normed_smul_metric_space.p_adic_norm_formula (v i).is_rat_of / S.lam i *
      (normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum (w₀ i) (w₁ i) (wi i)) / S.lam i + normed_smul_metric_space.p_adic_norm_formula (v i) / S.lam i) +
      9 * ((ρ₁ i : ℝ) / S.lam i) ^ 2) (R.U : Filter ℕ)
      (𝓝 (p_adic_norm_formula y * (S.separable_element z₀ z₁ gamma_in_level3_implies + p_adic_norm_formula y) + 9 * (A₁ : ℝ) ^ 2)) :=
    ((structure_lt_m.tendsto_norm_smul_seq int_to_real_add_hom).2.1.mul ((S.triple_limit_convergence r₀ r₁ reflection_fixes_v).add (structure_lt_m.tendsto_norm_smul_seq int_to_real_add_hom).1)).add
      (((S.ceiling_ratio_tends_to_a_witness_weighted_valuation_3 A₁).pow 2).const_mul 9)
  have sc_from_growth : Tendsto (fun i => (Real.log (c i) * (normed_smul_metric_space.p_adic_norm_formula (v i).is_rat_of *
      (normed_smul_metric_space.p_adic_norm_formula (S.three_way_shifted_sum (w₀ i) (w₁ i) (wi i)) + normed_smul_metric_space.p_adic_norm_formula (v i)) + 9 * (ρ₁ i : ℝ) ^ 2) +
      (S.d.corrected_integral_def (ν i) (w₀ i) + S.d.corrected_integral_def (ν i) (w₁ i) + S.d.corrected_integral_def (ν i) (wi i))) /
      ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((transcendental_witness.fin c).depth R * (p_adic_norm_formula y * (S.separable_element z₀ z₁ gamma_in_level3_implies + p_adic_norm_formula y) + 9 * (A₁ : ℝ) ^ 2) +
        ((S.ht w₀ - τ.power_param z₀) + (S.ht w₁ - τ.power_param z₁) + (S.ht wi - τ.power_param gamma_in_level3_implies)))) := by
    refine (((ultrafilter_growth_data.subexponential_growth_ultrafilter_limit_independence.log_limit_convergence hc).1.mul inner).add
      (((lim z₀ w₀ r₀).add (lim z₁ w₁ r₁)).add (lim gamma_in_level3_implies wi reflection_fixes_v))).congr' ?_
    filter_upwards [S.lam_and_j_bounds_eventually] with i hs
    have : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have : R.J i ≠ 0 := by linarith [hs.2.1]
    field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := 3 * (A₀ : ℝ) + A₁
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, b_diff_ne_zero⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.bound * δ ≤ η / 4 := by
    refine ⟨η / 4 / (τ.bound + 1), by positivity, ?_⟩
    have := div_mul_cancel₀ (η / 4) (show τ.bound + 1 ≠ 0 by linarith)
    nlinarith [show 0 < η / 4 / (τ.bound + 1) by positivity]
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) ≤ (K + δ) * S.lam i :=
    S.eventually_bounded_by_lam ((((S.ceiling_ratio_tends_to_a_witness_weighted_valuation_3 A₀).const_mul 3).add (S.ceiling_ratio_tends_to_a_witness_weighted_valuation_3 A₁)).congr fun i => by
      simp only [ρ₀, ρ₁]
      push_cast
      ring) (by linarith)
  have poly_map_2 := le h' (fun i => 3 * ρ₀ i + ρ₁ i) (K + δ) (η / 4) (by positivity) (by
    filter_upwards [range, S.eventually_bounded_by_sqrt_j (K + δ)] with i hr left_kernel_of_one_minus_eps
    exact ⟨iterate_set_finite i, option_extension i, left_kernel_of_one_minus_eps _ hr, (h_norm_sq_2 i).trans hr⟩)
  have lim' := le_of_tendsto_of_tendsto sF
      ((sc_from_growth.add_const (τ.bound * (K + δ) + η / 4)).add_const (η / 4)) (by
    filter_upwards [off, poly_map_2, S.cubic_log_dominated_by_lam_sq_j (C := S.c₀) (e := K + δ) S.hA.nonneg
        (show 0 < η / 4 by positivity), range, S.lam_sq_times_j_positive]
      with i ho he hE hr hs
    have key := bound i ho
    have err := hE _ (Nat.cast_nonneg _) hr
    rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    refine le_trans key ?_
    unfold mirror_pair_structure.three_way_shifted_sum
    linarith)
  rw [ev, e₀, e₁, block_index_injection] at lim'
  nlinarith [mul_nonneg homogeneous_poly_eval_bound_galois_valuation_analytic_structure hK0]

end mirror_pair_structure

end entropy_decomposition_determinant.measure_minkowski_constructions
