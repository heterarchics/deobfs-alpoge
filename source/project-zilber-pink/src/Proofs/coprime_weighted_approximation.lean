module
public import Proofs.log_growth_coprime_approx

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
variable {R : ultrafilter_growth_data} {a b c : ℕ → ℕ}

noncomputable def alternating_bilinear_form_siegel_parabolic_covering (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.theta_structure_torus_fourier_theta_series R) (k : d.ι) : W.X :=
  W.K (fun α : {α // d.fromBlocks_2 α = k} => d.Z α) fun p => top R.n 1 p.2

def sequence_selector_def (d : main_structure_measure_minkowski_constructions.theta_structure_torus_fourier_theta_series R) : Set (ℕ → ℝ) :=
  Set.range fun p : d.σ × ℕ => fun i => d.z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)

theorem exists_small_generators (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.theta_structure_torus_fourier_theta_series R) {N : ℕ → ℕ} (hN : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements N))
    (valuation_bound_submodule_2 : ∀ i, 0 < N i) {m : ℕ} (l : Fin m → d.ι) {w : ℝ} (hw : 0 < w) {r : ℕ} (hr : 0 < r)
    (ht : ∀ k, ∑ β with l β = k, r * w < d.t k) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (transcendental_witness.fin (u β)).base_change_data R ∧ (transcendental_witness.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∀ β i, Nat.Coprime (u β i) (N i)) ∧
      (∃ H : Fin m → Set ideal_saturation_main_theorems, ultrafilter_growth_data.simultaneously_diagonalizable H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • alternating_bilinear_form_siegel_parabolic_covering W d (l β))) ≤ scaled_sqrt_expression R.n r * r * √W.tocone_framework.total_scale := by
  classical
  obtain ⟨𝒢, h𝒢, h_ae_nonsingular, cone_satisfaction⟩ := W.good (sequence_selector_def d) (Set.countable_range _)
  obtain ⟨Ps, hsub, hdisj, hN', h_error_bound_eq⟩ := R.monotone_partition_existence 𝒢 h𝒢 h_ae_nonsingular N hN valuation_bound_submodule_2 m hw
  have h_ball_bound_2 : ∀ β i, Ps β i ⊆ R.holds_for_small_eta i := fun β i => (hsub β i).trans (h𝒢 i)
  have hprime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (h_ball_bound_2 β i hP)).2
  set u : Fin m → ℕ → ℕ := fun β i => ∏ P ∈ Ps β i, P
  have eigenspace_decomposition_ad_eigenspace_trichotomy : ∀ β i, 0 < u β i := fun β i => Finset.prod_pos fun P hP => (hprime β i P hP).pos
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i) := fun i β β' kernel_nonzero =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun Q hQ =>
      (Nat.coprime_primes (hprime β i P hP) (hprime β' i Q hQ)).2 fun hPQ =>
        Finset.disjoint_left.1 (hdisj i kernel_nonzero) hP (hPQ ▸ hQ)
  obtain ⟨H, hH, h_weyl_norm⟩ := bounded_fiber_partition d l eigenspace_decomposition_ad_eigenspace_trichotomy hw h_error_bound_eq hcop hr ht
  have existence_special_eigenvector : ∀ β, ∃ p : W.B (.fin (u β)), (∀ g ∈ H β, g • p = p) ∧
      dist p (W.ν _ ((r : ℝ≥0) • alternating_bilinear_form_siegel_parabolic_covering W d (l β))) ≤ scaled_sqrt_expression R.n r * r * √W.tocone_framework.total_scale := by
    intro β
    obtain ⟨K, hK⟩ := hH.indexed_set_is_subgroup β
    have h_uniform_zero_bound : ∀ g, g ∈ K ↔ g ∈ H β := fun g => by rw [← SetLike.mem_coe, hK]
    obtain ⟨p, fix, Z_satisfies_relation⟩ := maximal_ideal_quotient W.tocone_framework (Ps := Ps β) (h_ball_bound_2 β)
      (fun P hP => cone_satisfaction P (hP.mono fun i hi => hsub β i hi)) (log_growth_implies_divisibility hw (h_error_bound_eq β))
      (σ := {α // d.fromBlocks_2 α = l β}) (by rw [Fintype.card_subtype]; exact d.card _)
      (fun α => ⟨fun k => ⟨(α.1, k), rfl⟩, d.divisor_valuation_pos α⟩) (d.indexed_family_indep (l β)) hr K
      fun g hg α => h_weyl_norm β g ((h_uniform_zero_bound g).1 hg) α α.2
    exact ⟨p, fun g hg => fix g ((h_uniform_zero_bound g).2 hg), Z_satisfies_relation⟩
  choose pt hfix box_extension_bound using existence_special_eigenvector
  refine ⟨u, pt, fun β => ⟨log_growth_implies_divisibility hw (h_error_bound_eq β), ultrafilter_growth_data.ultralimit_unique (h_error_bound_eq β)⟩, hcop, fun β i => ?_,
    fun β i => Nat.Coprime.prod_left fun P hP =>
      (Nat.Prime.coprime_iff_not_dvd (hprime β i P hP)).2 (hN' β i P hP),
    ⟨H, hH, hfix⟩, box_extension_bound⟩
  exact Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP Q hQ kernel_nonzero =>
    Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (hprime β i P hP) (hprime β i Q hQ)).2 kernel_nonzero))
    fun P hP => (hprime β i P hP).squarefree

theorem lower_bound_weighted_distance (W : cone_framework R) {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (x ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (Z_satisfies_relation : dist p (W.ν 𝔭 (r • ω)) ≤ e) : r * fin_sum_inclusion x ω - p_adic_norm_formula x * e ≤ W.eval_right_branch 𝔭 x p := by
  have hb := W.inner_product_inequality_bound 𝔭 x (r • ω) h
  have hl := W.lipschitz_busemann_bundle_construction h x (W.ν 𝔭 (r • ω)) p
  rw [normed_lattice_class.inner_smul_right_inner_product_identities_2_3] at hb
  rw [dist_comm] at hl
  nlinarith [mul_le_mul_of_nonneg_left Z_satisfies_relation (show 0 ≤ p_adic_norm_formula x from dist_nonneg)]

theorem triangle_inequality_distance_bound_log_growth_and_coprime_approximation (W : cone_framework R) {𝔭 : transcendental_witness} (h : 𝔭.base_change_data R) (ω : W.X) (r : ℝ≥0) {p : W.B 𝔭} {e : ℝ}
    (Z_satisfies_relation : dist p (W.ν 𝔭 (r • ω)) ≤ e) : dist p (W.ν 𝔭 0) ≤ r * p_adic_norm_formula ω + e := by
  have ht := dist_triangle p (W.ν 𝔭 (r • ω)) (W.ν 𝔭 0)
  rw [W.dist_eq_norm_origin 𝔭 (r • ω) h, normed_lattice_class.norm_smul_nnreal] at ht
  linarith

theorem perturbed_weighted_sum_inequality (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.theta_structure_torus_fourier_theta_series R) {s : d.ι → ℝ} {v : ℝ}
    (hs : ∀ k, |d.t k - s k| ≤ v) (x : W.X) :
    W.transfer_structure_linear_algebra_transfer d x - v * (∑ k, p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d k)) * p_adic_norm_formula x ≤ ∑ k, s k * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d k) := by
  have key : ∀ k, d.t k * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d k) - v * p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d k) * p_adic_norm_formula x ≤ s k * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d k) := fun k => by
    have h1 := (le_abs_self ((d.t k - s k) * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d k))).trans_eq (abs_mul _ _)
    have h2 := mul_le_mul (hs k) ((normed_lattice_class.inner_le_norm_mul_norm_normed_cone_structure_3 x (alternating_bilinear_form_siegel_parabolic_covering W d k)).trans_eq (mul_comm _ _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hs k))
    nlinarith
  have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => key k
  rw [Finset.sum_sub_distrib] at this
  simpa [main_structure_measure_minkowski_constructions.transfer_structure_linear_algebra_transfer, alternating_bilinear_form_siegel_parabolic_covering, Finset.sum_mul, Finset.mul_sum, mul_assoc] using this

theorem tower_cover_bound (W : main_structure_measure_minkowski_constructions R a b c) (d : main_structure_measure_minkowski_constructions.theta_structure_torus_fourier_theta_series R) {N : ℕ → ℕ} (hN : R.subexponential_growth_ultrafilter_limit_independence (ring_hom_agreement_on_vanishing_elements N))
    (valuation_bound_submodule_2 : ∀ i, 0 < N i) {r : ℕ} (hr : 0 < r) {v : ℝ} (boolean_component_weight : 0 < v) :
    ∃ τ : W.tocone_framework.geometric_data, (∀ k i, Nat.Coprime (τ.u k i) (N i)) ∧ τ.m * v ≤ ∑ k, d.t k ∧
      τ.𝔞 = v * (∑ k, p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d k) + scaled_sqrt_expression R.n r * √W.tocone_framework.total_scale) ∧
      ∀ x, W.transfer_structure_linear_algebra_transfer d x - (v * ∑ k, p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d k) + (∑ k, d.t k) * (scaled_sqrt_expression R.n r * √W.tocone_framework.total_scale)) * p_adic_norm_formula x ≤
        τ.power_param x := by
  classical
  choose B hB using fun k => floor_division_existence (d.good_state_pos k) boolean_component_weight
  obtain ⟨m, l, hl⟩ := exists_pow_two_bound B
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set e := scaled_sqrt_expression R.n r * √W.tocone_framework.total_scale with e_def
  have he : 0 ≤ e := by rw [e_def, scaled_sqrt_expression]; positivity
  have ht : ∀ k, ∑ β with l β = k, (r : ℝ) * (v / r) < d.t k := fun k => by
    have := hl fun k' => if k' = k then (r : ℝ) * (v / r) else 0
    rw [Finset.sum_filter, this, mul_div_cancel₀ _ hr'.ne']
    simpa using (hB k).1
  obtain ⟨u, pt, h_theta_param, hcop, h_quotient_norm_sq, hN', hfix, box_extension_bound⟩ := exists_small_generators W d hN valuation_bound_submodule_2 l (div_pos boolean_component_weight hr') hr ht
  have hm : (m : ℝ) * v ≤ ∑ k, d.t k := by
    have := hl fun _ => v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [this]
    exact Finset.sum_le_sum fun k _ => (hB k).1.le
  have hω : ∀ β, p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d (l β)) ≤ ∑ k, p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d k) := fun β =>
    Finset.single_le_sum (f := fun k => p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d k)) (fun k _ => dist_nonneg) (Finset.mem_univ _)
  refine ⟨⟨m, u, pt, fun β => (h_theta_param β).1, fun β β' kernel_nonzero => Eventually.of_forall fun i => hcop i kernel_nonzero, h_quotient_norm_sq, hfix,
      v * (∑ k, p_adic_norm_formula (alternating_bilinear_form_siegel_parabolic_covering W d k) + e), fun β => ?_⟩, hN', hm, rfl, fun x => ?_⟩
  ·
    have h1 := triangle_inequality_distance_bound_log_growth_and_coprime_approximation W.tocone_framework (h_theta_param β).1 (alternating_bilinear_form_siegel_parabolic_covering W d (l β)) (r : ℝ≥0) (box_extension_bound β)
    push_cast at h1
    rw [(h_theta_param β).2, div_mul_eq_mul_div, div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_left h1 boolean_component_weight.le, mul_le_mul_of_nonneg_left (hω β) (mul_nonneg boolean_component_weight.le hr'.le)]
  ·
    have hx : 0 ≤ p_adic_norm_formula x := dist_nonneg
    have log_height_bound_2 : ∀ β, v * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d (l β)) - v * e * p_adic_norm_formula x ≤ (transcendental_witness.fin (u β)).depth R * W.eval_right_branch _ x (pt β) := by
      intro β
      have h := lower_bound_weighted_distance W.tocone_framework (h_theta_param β).1 x (alternating_bilinear_form_siegel_parabolic_covering W d (l β)) (r : ℝ≥0) (box_extension_bound β)
      push_cast at h
      rw [(h_theta_param β).2, div_mul_eq_mul_div, le_div_iff₀ hr', e_def]
      nlinarith [mul_le_mul_of_nonneg_left h boolean_component_weight.le]
    have hsum := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => log_height_bound_2 β
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have last_component_5 : ∑ β, v * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d (l β)) = ∑ k, (B k * v) * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d k) := by
      rw [hl fun k => v * fin_sum_inclusion x (alternating_bilinear_form_siegel_parabolic_covering W d k)]
      exact Finset.sum_congr rfl fun k _ => by ring
    have is_homogeneous_2 := perturbed_weighted_sum_inequality W d (s := fun k => B k * v) (v := v)
      (fun k => abs_le.2 ⟨by linarith [(hB k).1], by linarith [(hB k).2]⟩) x
    have hmul := mul_le_mul_of_nonneg_right hm (mul_nonneg he hx)
    change _ ≤ ∑ β, (transcendental_witness.fin (u β)).depth R * W.eval_right_branch _ x (pt β)
    nlinarith [hsum, last_component_5, is_homogeneous_2, hmul]

end entropy_decomposition_determinant.measure_minkowski_constructions.log_growth_and_coprime_approximation
