import Proofs.hahn_series_convergence
import Proofs.laurent_series_deriv
import Proofs.removable_singularities
import Proofs.hahn_series_power
import Proofs.analytic_nonvanishing_ball

noncomputable section

open scoped LaurentSeries
open Metric Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.smooth_approximation_tools_2.valuation_hahn_evaluation.valuation_ring_integral_elements

open bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main.smooth_approximation_tools_2.laurent_series_analysis hahn_series_convergence
open bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.smooth_approximation_tools_2.valuation_hahn_evaluation.hensel_lifting_filtration
open bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.smooth_approximation_tools_2.valuation_hahn_evaluation.analytic_evaluation_properties

private lemma complex_root_norm_bound {d : ℕ} {a : ℕ → ℂ} {x : ℂ}
    (h : x ^ d + ∑ i ∈ Finset.range d, a i * x ^ i = 0) :
    ‖x‖ ≤ 1 + ∑ i ∈ Finset.range d, ‖a i‖ := by
  have hS : 0 ≤ ∑ i ∈ Finset.range d, ‖a i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  by_cases hx : ‖x‖ ≤ 1
  · linarith
  push Not at hx
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp at h
  have hxd : x ^ d = -∑ i ∈ Finset.range d, a i * x ^ i := eq_neg_of_add_eq_zero_left h
  have hle : ‖x‖ ^ d ≤ (∑ i ∈ Finset.range d, ‖a i‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, hxd, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul, norm_pow]
    have hi' : i ≤ d - 1 := by
      have := Finset.mem_range.mp hi
      omega
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx.le hi') (norm_nonneg _)
  have hpos : 0 < ‖x‖ ^ (d - 1) := pow_pos (by linarith) _
  have hsplit : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hsplit] at hle
  have := le_of_mul_le_mul_right hle hpos
  linarith

private lemma single_in_valuation_ring (n : ℤ) (a : ℂ) : HahnSeries.single n a ∈ convergent_hahn_series_subalgebra := by
  intro s _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [Finset.mem_singleton] at hm
  simp [HahnSeries.coeff_single_of_ne hm]

private lemma evaluation_single_times_series {y : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra) (n : ℤ) {s : ℂ} (hs : s ≠ 0)
    (hs1 : ‖s‖ < 1) : ring_hom_from_pq (HahnSeries.single n 1 * y) s = s ^ n * ring_hom_from_pq y s := by
  have h := map_mul (eval_sum_hom_to_A s hs hs1) ⟨_, single_in_valuation_ring n 1⟩ ⟨y, hy⟩
  simp only [hahn_series_eval_alg_hom_apply] at h
  rw [show HahnSeries.single n (1 : ℂ) * y = ((⟨_, single_in_valuation_ring n 1⟩ * ⟨y, hy⟩ : convergent_hahn_series_subalgebra) : ℂ⸨X⸩)
    from rfl, h]
  congr 1
  unfold ring_hom_from_pq
  rw [tsum_eq_single n fun m hm => by simp [HahnSeries.coeff_single_of_ne hm]]
  simp

private lemma ratio_bounded_near_zero {y c : ℂ⸨X⸩} (hy : y ∈ convergent_hahn_series_subalgebra) (hc : c ∈ convergent_hahn_series_subalgebra) (hc0 : c ≠ 0)
    (hyc : ∀ n < c.order, y.coeff n = 0) :
    ∃ ε > 0, ∃ C, ∀ t ∈ ball (0 : ℂ) ε, t ≠ 0 → ‖ring_hom_from_pq y t / ring_hom_from_pq c t‖ ≤ C := by
  set k := c.order
  have hY := laurent_series_differentiation.laurent_series_tendsto_coeff hy k hyc
  have hC := laurent_series_differentiation.laurent_series_tendsto_coeff hc k fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  have h_pair_elim : c.coeff k ≠ 0 := by
    rw [← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hc0
  have hlim := (hY.div hC h_pair_elim).norm
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ‖y.coeff k / c.coeff k‖ + 1 > ‖ring_hom_from_pq y t / ring_hom_from_pq c t‖ := by
    filter_upwards [hlim.eventually (gt_mem_nhds (lt_add_one _)), self_mem_nhdsWithin] with t ht height_of_finite_family_nonneg
    have t_ne_zero_3 : t ≠ 0 := height_of_finite_family_nonneg
    have hu : t ^ (-k) ≠ 0 := zpow_ne_zero _ t_ne_zero_3
    simp only [Pi.div_apply] at ht
    rw [mul_div_mul_right _ _ hu] at ht
    exact ht
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp homogeneous_form_eval_diophantine_approximation_main_2)
  exact ⟨ε, hε, _, fun t ht height_of_finite_family_nonneg => (hball (by simpa using ht) height_of_finite_family_nonneg).le⟩

theorem integral_element_in_valuation_ring_valuation_ring_integral_elements_3 {f : ℂ⸨X⸩} (hf : IsIntegral convergent_hahn_series_subalgebra f) {c : ℂ⸨X⸩}
    (hc : c ∈ convergent_hahn_series_subalgebra) (hc0 : c ≠ 0) (hcf : c * f ∈ convergent_hahn_series_subalgebra) : f ∈ convergent_hahn_series_subalgebra := by
  classical
  by_cases rational_in_zmultiples_implies_zero : f = 0
  · rw [rational_in_zmultiples_implies_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨p, pm_intertwining, hp⟩ := hf
  set d := p.natDegree
  set N : ℕ := (-f.order).toNat
  set y : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) 1 * (c * f)
  have hy : y ∈ convergent_hahn_series_subalgebra := Subalgebra.mul_mem _ (single_in_valuation_ring _ _) hcf
  have hyc : ∀ n < c.order, y.coeff n = 0 := by
    intro n hn
    apply HahnSeries.coeff_eq_zero_of_lt_order
    have h1 : y.order = N + (c.order + f.order) := by
      rw [HahnSeries.order_mul (HahnSeries.single_ne_zero one_ne_zero) (mul_ne_zero hc0 rational_in_zmultiples_implies_zero),
        HahnSeries.order_single one_ne_zero, HahnSeries.order_mul hc0 rational_in_zmultiples_implies_zero]
    have h2 : (0 : ℤ) ≤ N + f.order := by
      have := Int.self_le_toNat (-f.order)
      omega
    rw [h1]
    omega
  set G : ℂ → ℝ := fun t => 1 + ∑ i ∈ Finset.range d, ‖ring_hom_from_pq (p.coeff i : ℂ⸨X⸩) t‖
  have h_min_spec : ∀ t, 0 ≤ G t := fun t => by positivity
  have hbound : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → ‖ring_hom_from_pq y t / ring_hom_from_pq c t‖ ≤ G t := by
    intro t height_of_finite_family_nonneg height_eq_one_when_in_ring
    have h_eval_factorization_2 : ring_hom_from_pq y t = t ^ (N : ℤ) * ring_hom_from_pq (c * f) t := evaluation_single_times_series hcf N height_of_finite_family_nonneg height_eq_one_when_in_ring
    by_cases hct : ring_hom_from_pq c t = 0
    · rw [hct, div_zero, norm_zero]
      exact h_min_spec t
    set φ := ring_hom_from_pq (c * f) t / ring_hom_from_pq c t with phi_def
    have hrel : (∑ i ∈ Finset.range (d + 1),
        p.coeff i * (⟨c, hc⟩ : convergent_hahn_series_subalgebra) ^ (d - i) * (⟨c * f, hcf⟩ : convergent_hahn_series_subalgebra) ^ i) = 0 := by
      apply Subtype.ext
      push_cast
      have hp' : ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range] at hp
        exact hp
      calc ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * c ^ (d - i) * (c * f) ^ i
          = c ^ d * ∑ i ∈ Finset.range (d + 1), (p.coeff i : ℂ⸨X⸩) * f ^ i := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hi => ?_
            have fiber_product_construction : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [← pow_sub_mul_pow c fiber_product_construction]
            ring
        _ = 0 := by rw [hp', mul_zero]
    have hE := congrArg (eval_sum_hom_to_A t height_of_finite_family_nonneg height_eq_one_when_in_ring) hrel
    simp only [map_sum, map_zero, map_mul, map_pow, hahn_series_eval_alg_hom_apply] at hE
    have house_one_le_one_house_function_and_theta_polynomials : ring_hom_from_pq (1 : ℂ⸨X⸩) t = 1 := by
      have := map_one (eval_sum_hom_to_A t height_of_finite_family_nonneg height_eq_one_when_in_ring)
      simpa [hahn_series_eval_alg_hom_apply] using this
    have hlead : p.coeff d = 1 := pm_intertwining.coeff_natDegree
    have bounded_integral_power_and_root : φ ^ d + ∑ i ∈ Finset.range d, ring_hom_from_pq (p.coeff i : ℂ⸨X⸩) t * φ ^ i = 0 := by
      have hmul : ring_hom_from_pq c t ^ d *
          (∑ i ∈ Finset.range (d + 1), ring_hom_from_pq (p.coeff i : ℂ⸨X⸩) t * φ ^ i) = 0 := by
        rw [← hE, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have fiber_product_construction : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [phi_def, div_pow, ← pow_sub_mul_pow (ring_hom_from_pq c t) fiber_product_construction]
        field_simp
      have hsum := (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ hct)
      rw [Finset.sum_range_succ, hlead, Subalgebra.coe_one, house_one_le_one_house_function_and_theta_polynomials, one_mul] at hsum
      linear_combination hsum
    have hφ := complex_root_norm_bound bounded_integral_power_and_root
    rw [h_eval_factorization_2, mul_div_assoc, norm_mul, zpow_natCast, norm_pow]
    calc ‖t‖ ^ N * ‖φ‖ ≤ 1 * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) height_eq_one_when_in_ring.le) (norm_nonneg _)
      _ ≤ G t := by rw [one_mul]; exact hφ
  obtain ⟨ε₀, hε₀, kernel_nonzero⟩ := nonvanishing_near_zero_analytic_evaluation_properties hc hc0
  have hiso := removable_singularities_2.nonvanishing_near_origin one_pos (differentiable_on_punctured_ball hc)
    ⟨ε₀, hε₀, kernel_nonzero⟩
  set S : Set ℂ := {t | t = 0 ∨ ring_hom_from_pq c t = 0}
  have hS : ∀ s ∈ ball (0 : ℂ) 1, ∃ ε > 0, ∀ t ∈ ball s ε, t ≠ s → t ∉ S := by
    intro s hs
    obtain ⟨ε, hε, h⟩ := hiso s hs
    by_cases hs0 : s = 0
    · refine ⟨ε, hε, fun t ht height_one_spectrum_of_maximal => ?_⟩
      rintro (h0 | h0)
      · exact height_one_spectrum_of_maximal (h0.trans hs0.symm)
      · exact h t ht height_one_spectrum_of_maximal h0
    · refine ⟨min ε ‖s‖, lt_min hε (norm_pos_iff.mpr hs0), fun t ht height_one_spectrum_of_maximal => ?_⟩
      have height_eq_one_when_in_ring : t ∈ ball s ε := ball_subset_ball (min_le_left _ _) ht
      have height_of_pair_u_one : dist t s < ‖s‖ := lt_of_lt_of_le ht (min_le_right _ _)
      rintro (h0 | h0)
      · rw [h0, dist_zero_left] at height_of_pair_u_one
        exact lt_irrefl _ height_of_pair_u_one
      · exact h t height_eq_one_when_in_ring height_one_spectrum_of_maximal h0
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hsub : ball (0 : ℂ) 1 \ S ⊆ ball 0 1 \ {0} := fun t ht => ⟨ht.1, fun h0 => ht.2 (Or.inl h0)⟩
  have hψ : DifferentiableOn ℂ (fun t => ring_hom_from_pq y t / ring_hom_from_pq c t) (ball 0 1 \ S) :=
    ((differentiable_on_punctured_ball hy).mono hsub).div ((differentiable_on_punctured_ball hc).mono hsub)
      fun t ht h0 => ht.2 (Or.inr h0)
  have hb : ∀ s ∈ ball (0 : ℂ) 1 ∩ S, ∃ ε > 0, ∃ C, ∀ t ∈ ball s ε, t ≠ s →
      ‖ring_hom_from_pq y t / ring_hom_from_pq c t‖ ≤ C := by
    rintro s ⟨hs, -⟩
    by_cases hs0 : s = 0
    · subst hs0
      exact ratio_bounded_near_zero hy hc hc0 hyc
    have h_pow : s ∈ ball (0 : ℂ) 1 \ {0} := ⟨hs, hs0⟩
    have h_continuous_on_4 : ContinuousAt G s := by
      refine continuousAt_const.add (tendsto_finsetSum _ fun i _ => ?_)
      exact (((differentiable_on_punctured_ball (p.coeff i).2).differentiableAt
        (hopen.mem_nhds h_pow)).continuousAt).norm
    obtain ⟨δ, hδ, hGδ⟩ := Metric.eventually_nhds_iff.mp
      (h_continuous_on_4.eventually (gt_mem_nhds (lt_add_one (G s))))
    have hs1 : ‖s‖ < 1 := mem_ball_zero_iff.mp hs
    refine ⟨min δ (min ‖s‖ (1 - ‖s‖)), lt_min hδ (lt_min (norm_pos_iff.mpr hs0) (by linarith)),
      G s + 1, fun t ht _ => ?_⟩
    have h_delta_le_t_2 : dist t s < δ := lt_of_lt_of_le ht (min_le_left _ _)
    have height_one_spectrum_of_maximal : dist t s < min ‖s‖ (1 - ‖s‖) := lt_of_lt_of_le ht (min_le_right _ _)
    have h_dist_lt_norm : dist t s < ‖s‖ := lt_of_lt_of_le height_one_spectrum_of_maximal (min_le_left _ _)
    have construction_algebraic_structure_lift : dist t s < 1 - ‖s‖ := lt_of_lt_of_le height_one_spectrum_of_maximal (min_le_right _ _)
    have height_of_finite_family_nonneg : t ≠ 0 := by
      rintro rfl
      rw [dist_zero_left] at h_dist_lt_norm
      exact lt_irrefl _ h_dist_lt_norm
    have height_eq_one_when_in_ring : ‖t‖ < 1 := by
      have := norm_le_norm_add_norm_sub' t s
      rw [dist_eq_norm] at construction_algebraic_structure_lift
      linarith [norm_sub_rev t s]
    exact (hbound t height_of_finite_family_nonneg height_eq_one_when_in_ring).trans (hGδ h_delta_le_t_2).le
  obtain ⟨g, hg, h_measurable_rep⟩ := removable_singularities_2.removable_singularities_extension_removable_singularities_2 hS hψ hb
  obtain ⟨P, hP, -, h_deg_le⟩ := hahn_series_represents_differentiable_function hg
  have hD : c * P - y = 0 := by
    refine identically_zero_implies_zero (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ hc hP) hy)
      (lt_min hε₀ one_pos) fun t height_of_finite_family_nonneg ht => ?_
    have h_mem_ioo : ‖t‖ < ε₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have height_eq_one_when_in_ring : ‖t‖ < 1 := lt_of_lt_of_le ht (min_le_right _ _)
    have hct := kernel_nonzero t height_of_finite_family_nonneg h_mem_ioo
    have htS : t ∈ ball (0 : ℂ) 1 \ S := ⟨mem_ball_zero_iff.mpr height_eq_one_when_in_ring, by
      rintro (h | h)
      exacts [height_of_finite_family_nonneg h, hct h]⟩
    have hE := map_sub (eval_sum_hom_to_A t height_of_finite_family_nonneg height_eq_one_when_in_ring) ((⟨c, hc⟩ : convergent_hahn_series_subalgebra) * ⟨P, hP⟩) ⟨y, hy⟩
    rw [map_mul] at hE
    simp only [hahn_series_eval_alg_hom_apply] at hE
    rw [show c * P - y = (((⟨c, hc⟩ : convergent_hahn_series_subalgebra) * ⟨P, hP⟩ - ⟨y, hy⟩ : convergent_hahn_series_subalgebra) : ℂ⸨X⸩) from rfl,
      hE, h_deg_le t height_of_finite_family_nonneg height_eq_one_when_in_ring, h_measurable_rep t htS, mul_div_cancel₀ _ hct, sub_self]
  have hPf : P = HahnSeries.single (N : ℤ) 1 * f := by
    apply mul_left_cancel₀ hc0
    rw [sub_eq_zero.mp hD]
    ring
  have hfP : f = HahnSeries.single (-(N : ℤ)) 1 * P := by
    rw [hPf, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, one_mul,
      HahnSeries.single_zero_one, one_mul]
  rw [hfP]
  exact Subalgebra.mul_mem _ (single_in_valuation_ring _ _) hP

end bounded_height_framework.height_bound_conjectures_2.differential_operator_structure.smooth_approximation_tools_2.valuation_hahn_evaluation.valuation_ring_integral_elements
