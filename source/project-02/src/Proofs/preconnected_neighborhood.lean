import Proofs.multiplicity_chart_invariance
import Proofs.differentiable_mth_root
import Proofs.covering_map_fiber_constancy
import Proofs.braid_monodromy_covering

noncomputable section

open Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
open main_multivariable_approximation (lifting_data_valuation_ring_axioms squared_norm_sum_main_multivariable_approximation)
open smooth_approximation_tools_2.covering_map_topology.differentiable_mth_root smooth_approximation_tools_2.covering_map_topology.connected_component_topology smooth_approximation_tools_2.covering_map_topology.root_difference_covering_map

private theorem structure_with_polynomial_data.preconnected_neighborhood_existence (hS : covering_basic_properties) {X : Type} [TopologicalSpace X] {n : ℕ} (U : structure_with_polynomial_data X n)
    (hU : U.valid_branch_chart) (sym_implies : IsOpen U.Ω) {x : X} (hx : x ∈ U.Ω) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x := by
  obtain ⟨hpc, -, h_approx_cond_2, homogeneous_form_eval_diophantine_approximation_main_2, -⟩ := hS n X U hU
  have hΔ : MvPolynomial.eval (U.p x) U.Δ ≠ 0 := hU.2.1 x hx
  have hopen : IsOpen {ζ : main_multivariable_approximation.lifting_data_valuation_ring_axioms n | MvPolynomial.eval ζ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const
  obtain ⟨r, hr, computable_bound_existence_established⟩ := Metric.isOpen_iff.mp hopen (U.p x) hΔ
  obtain ⟨σ, hσ, hbij⟩ := h_approx_cond_2 (Metric.ball (U.p x) r) Metric.isOpen_ball (convex_ball _ r) fun ζ hζ => computable_bound_existence_established hζ
  obtain ⟨i, -, hi⟩ := (hbij (U.p x) (Metric.mem_ball_self hr)).surjOn (show x ∈ U.fiber_of_p (U.p x) from ⟨hx, rfl⟩)
  replace hi : σ i (U.p x) = x := hi
  have h_derivation_in : ContinuousAt (σ i) (U.p x) :=
    (hσ i).2.1.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  have hN' : σ i ⁻¹' N ∈ 𝓝 (U.p x) := h_derivation_in.preimage_mem_nhds (by rwa [hi])
  obtain ⟨s, hs, hsN⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hN' (Metric.ball_mem_nhds (U.p x) hr))
  have hsr : Metric.ball (U.p x) s ⊆ Metric.ball (U.p x) r := fun ζ hζ => (hsN hζ).2
  have bounded_dependence_14 : U.local_section (Metric.ball (U.p x) s) (σ i) :=
    ⟨Metric.isOpen_ball, (hσ i).2.1.mono hsr, fun ζ hζ => (hσ i).2.2 ζ (hsr hζ)⟩
  refine ⟨σ i '' Metric.ball (U.p x) s, ?_, (convex_ball _ s).isPreconnected.image _ bounded_dependence_14.2.1, ?_⟩
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact (hsN hζ).1
  · have h1 := homogeneous_form_eval_diophantine_approximation_main_2 _ _ bounded_dependence_14 (U.p x) (Metric.mem_ball_self hs)
    rw [hi, nhdsWithin_eq_nhds.mpr (sym_implies.mem_nhds hx)] at h1
    have h2 : ∀ᶠ x' in 𝓝 x, U.p x' ∈ Metric.ball (U.p x) s :=
      (hpc.continuousAt (sym_implies.mem_nhds hx)).eventually (Metric.ball_mem_nhds _ hs)
    filter_upwards [h1, h2] with x' h_coeff_eq_15 h2'
    exact ⟨U.p x', h2', h_coeff_eq_15⟩

theorem main_result_71 : prop_a_root_existence_implication := by
  intro hL hC n d m X _ U y hU sym_implies hy hm
  obtain ⟨homogeneous_submodule_as_span, hconn⟩ := hU
  set E := covering_map_instance (d + 2) m hm with h_e_def_2
  obtain ⟨-, -, -, -, hE, -⟩ := hC n d X U y homogeneous_submodule_as_span hy
  obtain ⟨h_special_derivation, h_exists_23⟩ := hE E
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  obtain ⟨z₀, hz₀⟩ : ((E.proj y) ⁻¹' {x₀}).Nonempty := by
    rw [← Set.encard_pos, h_exists_23.2 x₀ hx₀]
    exact_mod_cast E.deg_pos
  have proj_in_domain : E.proj y z₀ ∈ U.Ω := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz₀
    rw [hz₀]; exact hx₀
  obtain ⟨e, he, hcov, hcard⟩ := covering_map_constant_fiber (E.proj y) U.Ω E.deg sym_implies hconn
    (fun x hx N hN => structure_with_polynomial_data.preconnected_neighborhood_existence hL.lintegral_tsum_ite_eq_change_of_vars U homogeneous_submodule_as_span sym_implies hx hN) h_exists_23.1 h_exists_23.2 z₀
    proj_in_domain
  set C := connectedComponentIn (E.proj y ⁻¹' U.Ω) z₀ with h_c_def_3
  set π : C → X := E.proj y ∘ Subtype.val with pi_def_eq
  have h_quotient_eq_4 : Continuous π := h_special_derivation.comp continuous_subtype_val
  have h_intro_22 : U.degree_d_covering π e := ⟨hcov, hcard⟩
  have hsub : ∀ w : C, π w ∈ U.Ω := fun w => (connectedComponentIn_subset (E.proj y ⁻¹' U.Ω) z₀ w.2 : _)
  have hyi : ∀ i, U.monodromy_around_circle fun x => y x i := fun i => (hy.2.2 i).1
  refine ⟨C, inferInstance, π, e, he, h_intro_22, h_quotient_eq_4, ⟨(hL.cover n X C U π e homogeneous_submodule_as_span h_intro_22).1, ?_⟩, ?_, ?_⟩
  · have : (U.pull π).Ω = Set.univ := Set.eq_univ_of_forall hsub
    rw [this]
    have : ConnectedSpace C := isConnected_iff_connectedSpace.mp
      (isConnected_connectedComponentIn_iff.mpr proj_in_domain)
    exact isConnected_univ
  · refine ⟨E, fun w => w.1.1.2, by fun_prop, fun w => w.1.2.symm, fun w w' hw => ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext (congrArg Prod.fst hw) (congrArg Prod.snd hw)))
  · intro i j hij
    have bounded_integral_power_and_root : ∀ w : C, (w.1.1.2 : braid_monodromy_data (d + 2) m).1.2 ⟨(i, j), hij⟩ ^ m = y (π w) i - y (π w) j := by
      intro w
      have h1 := (w.1.1.2 : braid_monodromy_data (d + 2) m).2 ⟨(i, j), hij⟩
      have h2 : y w.1.1.1 = E.q w.1.1.2 := w.1.2
      rw [h1]
      exact congrArg₂ (· - ·) (congrFun h2 i).symm (congrFun h2 j).symm
    have hrc : Continuous fun w : C => (w.1.1.2 : braid_monodromy_data (d + 2) m).1.2 ⟨(i, j), hij⟩ :=
      (continuous_apply _).comp (continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp ((continuous_subtype_val : Continuous (Subtype.val : E.Over y → X × E.E)).comp
          continuous_subtype_val))))
    have kernel_nonzero : ∀ x, y x i - y x j ≠ 0 := fun x h => hij ((hy.2.1 x).1 (sub_eq_zero.mp h))
    refine ⟨fun w => (w.1.1.2 : braid_monodromy_data (d + 2) m).1.2 ⟨(i, j), hij⟩, ⟨?_, ?_⟩, fun w _ => bounded_integral_power_and_root w⟩
    · intro O σ hσ
      have hs : U.local_section O (π ∘ σ) := ⟨hσ.1, h_quotient_eq_4.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact differentiable_mth_root_2 hm hσ.1 (hrc.comp_continuousOn hσ.2.1)
        ((hyi i O _ hs).sub (hyi j O _ hs)) (fun ξ _ => bounded_integral_power_and_root (σ ξ)) (fun ξ _ => kernel_nonzero _)
    · obtain ⟨coefficients_realizable_as_mvpolynomials, mv_poly_bounded, heq, -⟩ := hL.weakly_differentiable_of_norm_bounded n X U homogeneous_submodule_as_span
      have hneg : U.polynomial_growth_holomorphic fun _ => -1 := by simpa using coefficients_realizable_as_mvpolynomials (MvPolynomial.C (-1))
      have hg : U.polynomial_growth_holomorphic fun x => y x i - y x j :=
        heq _ _ (mv_poly_bounded _ _ (hy.2.2 i) (mv_poly_bounded _ _ hneg (hy.2.2 j)).2).1 (fun x _ => by
          simp only [Pi.add_apply, Pi.mul_apply]; ring)
      obtain ⟨b, K', hK'⟩ := (coefficients_realizable_as_mvpolynomials U.Δ).2
      obtain ⟨a, K, hK⟩ := hg.2
      refine ⟨a, max 1 K' ^ a + K, fun w hw => ?_⟩
      have hw' : π w ∈ U.Ω := hw
      change ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ ^ a * ‖_‖ ≤ _ * (1 + squared_norm_sum_main_multivariable_approximation (U.p (π w))) ^ (a * (U.Δ.totalDegree + 1))
      set t := ‖MvPolynomial.eval (U.p (π w)) U.Δ‖ with ht
      set P := 1 + squared_norm_sum_main_multivariable_approximation (U.p (π w)) with hP
      set D := U.Δ.totalDegree
      have hP1 : 1 ≤ P := by
        have : 0 ≤ squared_norm_sum_main_multivariable_approximation (U.p (π w)) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have h_q_plus_one_bound : 1 ≤ P ^ (D + 1) := one_le_pow₀ hP1
      have height_of_finite_family_nonneg : 0 ≤ t := norm_nonneg _
      have product_valuation_bound_relation_valuation_construction : t ^ b * t ≤ K' * P ^ (b * (D + 1)) := hK' _ hw'
      have h_subalgebra_incl : t ≤ max 1 K' * P ^ (D + 1) := by
        rcases le_or_gt t (P ^ (D + 1)) with h | h
        · exact h.trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
        · have hQb : P ^ (b * (D + 1)) ≤ t ^ b := by
            rw [mul_comm, pow_mul]; exact pow_le_pow_left₀ (by positivity) h.le b
          have h_pow_pos_6 : 0 < t ^ b := pow_pos (lt_of_le_of_lt (by positivity) h) b
          have k_prime_nonneg : 0 ≤ K' := by
            by_contra h_not_ge
            replace h_not_ge := not_le.mp h_not_ge
            have : K' * P ^ (b * (D + 1)) < 0 := mul_neg_of_neg_of_pos h_not_ge (by positivity)
            nlinarith [mul_nonneg h_pow_pos_6.le height_of_finite_family_nonneg]
          have : t ≤ K' := by
            by_contra hlt
            replace hlt := not_le.mp hlt
            have := mul_lt_mul_of_pos_left hlt h_pow_pos_6
            nlinarith [mul_le_mul_of_nonneg_left hQb k_prime_nonneg]
          exact this.trans ((le_max_right 1 K').trans (le_mul_of_one_le_right (by positivity) h_q_plus_one_bound))
      have hr : ‖(w.1.1.2 : braid_monodromy_data (d + 2) m).1.2 ⟨(i, j), hij⟩‖ ≤ 1 + ‖y (π w) i - y (π w) j‖ := by
        rcases le_or_gt ‖(w.1.1.2 : braid_monodromy_data (d + 2) m).1.2 ⟨(i, j), hij⟩‖ 1 with h | h
        · linarith [norm_nonneg (y (π w) i - y (π w) j)]
        · have := le_self_pow₀ h.le hm.ne'
          rw [← norm_pow, bounded_integral_power_and_root w] at this
          linarith
      have h_approx_bound_14 : t ^ a * ‖y (π w) i - y (π w) j‖ ≤ K * P ^ (a * (D + 1)) := hK _ hw'
      have hypotheses_imply_all_satisfying : t ^ a ≤ max 1 K' ^ a * P ^ (a * (D + 1)) := by
        rw [mul_comm a, pow_mul, ← mul_pow]; exact pow_le_pow_left₀ height_of_finite_family_nonneg h_subalgebra_incl a
      calc t ^ a * ‖(w.1.1.2 : braid_monodromy_data (d + 2) m).1.2 ⟨(i, j), hij⟩‖
          ≤ t ^ a * (1 + ‖y (π w) i - y (π w) j‖) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = t ^ a + t ^ a * ‖y (π w) i - y (π w) j‖ := by ring
        _ ≤ max 1 K' ^ a * P ^ (a * (D + 1)) + K * P ^ (a * (D + 1)) := add_le_add hypotheses_imply_all_satisfying h_approx_bound_14
        _ = (max 1 K' ^ a + K) * P ^ (a * (D + 1)) := by ring

end bounded_height_framework.height_bound_conjectures_2.valuation_dimension_and_covering_bounds
