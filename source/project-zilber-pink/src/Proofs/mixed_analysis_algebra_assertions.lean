import Mathlib
import Proofs.uniformization_height_bound
import Proofs.subfield_eval_algebraic_closure
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.good_uniformization_hypotheses
open Matrix Complex Filter Topology Metric matrix_quadratic_form_bounds matrix_quadratic_form_bounds.good_uniformization_hypotheses
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open MvPolynomial
theorem prime_ideal_zero_locus_existence_assertion : prime_ideal_zero_locus_existence := by
  intro A κ _ is_bounded_element_bounded_integer_matrix_constructions θ 𝒰 c₀ hc
  have hπ : (∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous 𝒰.card := by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i
  set D : MvPolynomial κ ℂ := X c₀ * ∏ k ∈ 𝒰, X k with hD
  have h_derivative_extension : D.IsHomogeneous (1 + 𝒰.card) := (isHomogeneous_X ℂ c₀).mul hπ
  have kernel_nonzero : ∀ T ∈ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰, θ T c₀ ≠ 0 := fun T h => Finset.prod_ne_zero_iff.1 h.2 _ hc
  have h_sigma_eval_sub : ∀ T, eval (θ T) D = θ T c₀ * ∏ k ∈ 𝒰, θ T k := fun T => by simp [hD]
  have h_homogeneous : ∀ j, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + 𝒰.card) ∧
      ∀ T ∈ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰, eval (θ T) Q = eval (θ T) D * dx_ratio_eq_co_ratio θ c₀ 𝒰 T j := by
    rintro (_ | k)
    · refine ⟨X c₀ ^ (1 + 𝒰.card), isHomogeneous_X_pow _ _, fun T h => ?_⟩
      rw [h_sigma_eval_sub, mul_assoc, show dx_ratio_eq_co_ratio θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl,
        mul_div_cancel₀ _ h.2, map_pow, eval_X, pow_add, pow_one]
    · refine ⟨X k * ∏ k ∈ 𝒰, X k, (isHomogeneous_X ℂ k).mul hπ, fun T h => ?_⟩
      rw [h_sigma_eval_sub, mul_right_comm, show dx_ratio_eq_co_ratio θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, mul_div_cancel₀ _ (kernel_nonzero T h)]
      simp
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation : ∀ f : MvPolynomial (Option κ) ℂ, ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous ((1 + 𝒰.card) * n) ∧
      ∀ T ∈ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰, eval (θ T) Q = eval (θ T) D ^ n * eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ _, fun T _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨n', Q, h3, h4⟩ := hq
      refine ⟨n + n', P * D ^ n' + D ^ n * Q, by
        rw [mul_add]; exact (h1.mul (h_derivative_extension.pow n')).add ((h_derivative_extension.pow n).mul h3), fun T h => ?_⟩
      simp only [map_add, map_mul, map_pow, h2 T h, h4 T h]
      ring
    | mul_X p j hp =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨Q, h3, h4⟩ := h_homogeneous j
      refine ⟨n + 1, P * Q, by rw [mul_add, mul_one]; exact h1.mul h3, fun T h => ?_⟩
      simp only [map_mul, h2 T h, h4 T h, eval_X]
      ring
  have gen_frame_properties : ∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.theta_specialization θ, ∀ T ∈ is_bounded_element_bounded_integer_matrix_constructions,
      (Φ T ≠ 0 ↔ T ∈ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰 ∧ eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) f ≠ 0) := fun f => by
    obtain ⟨n, Q, h1, h2⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugation f
    refine ⟨fun T => eval (θ T) (D * Q), ⟨_, _, h_derivative_extension.mul h1, fun _ => trivial, rfl⟩, fun T hT => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [map_mul (eval (θ T)) D, mul_ne_zero_iff] at h
      have hO : T ∈ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰 := ⟨hT, right_ne_zero_of_mul (h_sigma_eval_sub T ▸ h.1)⟩
      exact ⟨hO, right_ne_zero_of_mul (h2 T hO ▸ h.2)⟩
    · have h3 : eval (θ T) D ≠ 0 := h_sigma_eval_sub T ▸ mul_ne_zero (kernel_nonzero T h.1) h.1.2
      simp only [map_mul (eval (θ T)) D, h2 T h.1]
      exact mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ h3) h.2)
  refine ⟨gen_frame_properties, fun h_zero_locus_prop W hW ⟨spec_condition_a, valuation_subring_integral⟩ => ?_⟩
  have eval_option_to_var : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → ∀ T ∈ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰,
      (eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) (rename some P) = 0 ↔ eval (θ T) P = 0) := fun k P hP T h => by
    rw [eval_rename, show dx_ratio_eq_co_ratio θ c₀ 𝒰 T ∘ some = (θ T c₀)⁻¹ • θ T from funext fun k => div_eq_inv_mul _ _, hom_preserves_smul hP,
      mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero (kernel_nonzero T h)))]
  have hmem : ∀ f, f ∈ vanishingIdeal ℂ (dx_ratio_eq_co_ratio θ c₀ 𝒰 '' (W ∩ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰)) ↔
      ∀ T ∈ W ∩ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰, eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) f = 0 := fun f =>
    ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, by rintro h _ ⟨T, hT, rfl⟩; exact h T hT⟩
  obtain ⟨𝒯, h_tower_exists, term_ayfonu⟩ := hW.1
  have w_subset_x : ∀ T ∈ W, T ∈ is_bounded_element_bounded_integer_matrix_constructions := fun T h => (term_ayfonu ▸ h : T ∈ {τ ∈ is_bounded_element_bounded_integer_matrix_constructions | ∀ f ∈ 𝒯, f τ = 0}).1
  refine ⟨vanishingIdeal ℂ (dx_ratio_eq_co_ratio θ c₀ 𝒰 '' (W ∩ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰)), ⟨fun h => ?_, fun {f f'} h => ?_⟩, fun z hz => ?_,
    fun T hT => ⟨fun h => ?_, fun h f hf => (hmem f).1 hf T ⟨h, hT⟩⟩⟩
  · simpa using (hmem 1).1 (h ▸ Submodule.mem_top) spec_condition_a valuation_subring_integral
  · obtain ⟨Φ, h1, h2⟩ := gen_frame_properties f
    obtain ⟨Φ', h3, h4⟩ := gen_frame_properties f'
    refine (hW.2.2 _ _ ⟨{Φ}, Set.singleton_subset_iff.2 h1, rfl⟩ ⟨{Φ'}, Set.singleton_subset_iff.2 h3, rfl⟩
      fun T hT => ?_).imp (fun h5 => (hmem f).2 fun T hT => by_contra fun reduction_coordinate_height_dichotomy =>
        (h2 T hT.2.1).2 ⟨hT.2, reduction_coordinate_height_dichotomy⟩ ((h5 hT.1).2 Φ rfl)) fun h5 => (hmem f').2 fun T hT => by_contra fun reduction_coordinate_height_dichotomy =>
        (h4 T hT.2.1).2 ⟨hT.2, reduction_coordinate_height_dichotomy⟩ ((h5 hT.1).2 Φ' rfl)
    by_cases h5 : Φ T = 0
    · exact Or.inl ⟨w_subset_x T hT, fun _ h => h ▸ h5⟩
    · refine Or.inr ⟨w_subset_x T hT, fun _ h' => h' ▸ by_contra fun reduction_coordinate_height_dichotomy => ?_⟩
      obtain ⟨h7, z_sub_x_ne_zero⟩ := (h2 T (w_subset_x T hT)).1 h5
      exact mul_ne_zero z_sub_x_ne_zero ((h4 T (w_subset_x T hT)).1 reduction_coordinate_height_dichotomy).2 (map_mul (eval _) f f' ▸ (hmem _).1 h T ⟨hT, h7⟩)
  · have hz' : ∀ f, (∀ T ∈ nonvanishing_product_set is_bounded_element_bounded_integer_matrix_constructions θ 𝒰, eval (dx_ratio_eq_co_ratio θ c₀ 𝒰 T) f = 0) → eval z f = 0 := fun f h =>
      hz f ((hmem f).2 fun T hT => h T hT.2)
    have integer_matrix_one : z (some c₀) = 1 := by
      have := hz' (X (some c₀) - 1) fun T h => by simp [dx_ratio_eq_co_ratio, F.proportional_entries_from, kernel_nonzero T h]
      rwa [(eval z).map_sub, eval_X, (eval z).map_one, sub_eq_zero] at this
    have total_scale : z none * ∏ k ∈ 𝒰, z (some k) = 1 := by
      have := hz' (X none * ∏ k ∈ 𝒰, X (some k) - 1) fun T h => by
        have h1 := kernel_nonzero T h
        have h2 := h.2
        simp only [map_sub, map_mul, map_prod, map_one, eval_X, dx_ratio_eq_co_ratio, Option.elim, F.proportional_entries_from, Finset.prod_div_distrib,
          Finset.prod_const]
        field_simp
        ring
      rw [(eval z).map_sub, (eval z).map_mul, eval_prod, (eval z).map_one, sub_eq_zero] at this
      simpa only [eval_X] using this
    obtain ⟨T, hT, s, -, h⟩ := h_zero_locus_prop (z ∘ some) (right_ne_zero_of_mul_eq_one total_scale) fun k P hP h0 => by
      rw [← eval_rename]
      exact hz' _ fun T hT => (eval_option_to_var k P hP T hT).2 (h0 T hT.1)
    have h1 : ∀ k, z (some k) = s * θ T k := congrFun h
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const] at integer_matrix_one total_scale
    have h2 : ∏ k ∈ 𝒰, θ T k ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one total_scale)
    have h3 : s ^ 𝒰.card * θ T c₀ ^ 𝒰.card = 1 := by rw [← mul_pow, integer_matrix_one, one_pow]
    refine ⟨T, ⟨hT, h2⟩, funext ?_⟩
    rintro (_ | k)
    · refine (div_eq_iff h2).2 ?_
      linear_combination (-θ T c₀ ^ 𝒰.card) * total_scale + (z none * ∏ k ∈ 𝒰, θ T k) * h3
    · refine (div_eq_iff (right_ne_zero_of_mul_eq_one integer_matrix_one)).2 ?_
      rw [h1]
      linear_combination (-θ T k) * integer_matrix_one
  · rw [term_ayfonu]
    refine ⟨hT.1, fun Φ hΦ => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := h_tower_exists hΦ
    exact (eval_option_to_var k P hP T hT).1 (h _ ((hmem _).2 fun T' hT' => (eval_option_to_var k P hP T' hT'.2).2
      ((term_ayfonu ▸ hT'.1 : T' ∈ {τ ∈ is_bounded_element_bounded_integer_matrix_constructions | ∀ f ∈ 𝒯, f τ = 0}).2 _ hΦ)))
end

open Module in
theorem finite_subset_dual_separating {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have h_deformation : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, h_deformation])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ


theorem growth_bound_implies_exponential_bound_class {F : ℂ → ℂ} (C C' : ℝ) (n : ℕ) (hC' : 0 ≤ C')
    (h : ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * (C' * Real.exp (C' * u.im)) ^ n) : has_exponential_bound F := by
  refine ⟨|C| * C' ^ n + n * C', fun u h1 h2 => (h u h1 h2).trans ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by linarith))) (Real.exp_pos _).le (by positivity)

theorem product_closure_good_uniformization_hypotheses {F F' H : ℂ → ℂ} (h : has_exponential_bound F) (h' : has_exponential_bound F') (hH : ∀ u ∈ bounded_coefficient_condition_bounded_growth_radical, ‖H u‖ ≤ ‖F u‖ * ‖F' u‖) : has_exponential_bound H := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  have k : ∀ (A : ℝ) (u : ℂ), A ≤ |C| + |C'| → 1 ≤ u.im →
      A * Real.exp (A * u.im) ≤ (|C| + |C'|) * Real.exp ((|C| + |C'|) * u.im) := fun A u h1 h2 =>
    mul_le_mul h1 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (by linarith))) (Real.exp_pos _).le (by positivity)
  refine growth_bound_implies_exponential_bound_class 1 (|C| + |C'|) 2 (by positivity) fun u h1 h2 => (hH u (lt_of_lt_of_le one_pos h2)).trans ?_
  rw [one_mul, sq]
  exact mul_le_mul ((h u h1 h2).trans (k C u (by linarith [le_abs_self C, abs_nonneg C']) h2))
    ((h' u h1 h2).trans (k C' u (by linarith [le_abs_self C', abs_nonneg C]) h2)) (norm_nonneg _) (by positivity)

theorem inverse_subalgebra_from_hypotheses_assertion : inverse_subalgebra_from_hypotheses := by
  intro _ analytic_composition_basic_property max_bound_bounded_arithmetic_instances_3_2 h_prim_root_2 primitive_root_conjugacy is_algebraic_transfer g r M c 𝒯 hG 𝒰 h_det_norm_lower_bound c₀ hc₀ U ⟨hΓ, sym_implies, hx⟩ hU
  classical
  obtain ⟨base_result_concludes_main_package, h_s_c_ne_zero, 𝓗, hH, co_intertwining, homogeneous_poly_deriv_at_zero, h_log_height_bound_2, -⟩ := max_bound_bounded_arithmetic_instances_3_2 g r
  set θ : upper_triangle_function (g + r) → ℂ := fun v => ∏ k ∈ 𝒰, co M (sym v) k with hθ
  have hmem : ∀ v, v ∈ U.Ω ↔ v ∈ evaluation_structure_derivation_wronskian_galois_invariance g r ∧ θ v ≠ 0 := fun v => by rw [sym_implies]; rfl
  have epsilon_bound_2 : θ ∈ 𝓗 := finset_prod_meromorphic _ fun k => h_log_height_bound_2 M k
  have h_submodule_pow_le : ∀ k, θ ^ k ∈ 𝓗 := fun k => 𝓗.pow_mem epsilon_bound_2 k
  let 𝓜 : Subalgebra ℂ (upper_triangle_function (g + r) → ℂ) :=
    { carrier := {φ | ∃ (k : ℕ) (F : upper_triangle_function (g + r) → ℂ), F ∈ 𝓗 ∧ ∀ v ∈ U.Ω, φ v * θ v ^ k = F v}
      mul_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * F', 𝓗.mul_mem hF hF', fun v boolean_component_weight => ?_⟩
        simp only [Pi.mul_apply, ← h v boolean_component_weight, ← h' v boolean_component_weight]
        ring
      add_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * θ ^ k' + F' * θ ^ k, 𝓗.add_mem (𝓗.mul_mem hF (h_submodule_pow_le _)) (𝓗.mul_mem hF' (h_submodule_pow_le _)),
          fun v boolean_component_weight => ?_⟩
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← h v boolean_component_weight, ← h' v boolean_component_weight]
        ring
      algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ => by simp⟩ }
  have analytic_on_domain_3 : ∀ F ∈ 𝓗, ∀ v ∈ U.Ω, AnalyticAt ℂ F v := fun F hF v boolean_component_weight => ((hH F).1 hF).1 v ((hmem v).1 boolean_component_weight).1
  have han : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω := by
    rintro φ ⟨k, F, hF, h⟩ v boolean_component_weight
    refine ((analytic_on_domain_3 F hF v boolean_component_weight).div (analytic_on_domain_3 _ (h_submodule_pow_le k) v boolean_component_weight) (pow_ne_zero k ((hmem v).1 boolean_component_weight).2)).congr ?_
    filter_upwards [U.isOpen.mem_nhds boolean_component_weight] with y hy
    rw [Pi.div_apply, ← h y hy, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero k ((hmem y).1 hy).2)]
  have kernel_nonzero : ∀ v ∈ U.Ω, ∀ k ∈ 𝒰, co M (sym v) k ≠ 0 := fun v boolean_component_weight => Finset.prod_ne_zero_iff.1 ((hmem v).1 boolean_component_weight).2
  have hsub : ∀ F ∈ 𝓗, F ∈ 𝓜 := fun F hF => ⟨0, F, hF, fun v _ => by simp⟩
  have hinv : ∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜 := fun k hk =>
    ⟨1, _, finset_prod_meromorphic (𝒰.erase k) fun j => h_log_height_bound_2 M j, fun v boolean_component_weight => by
      simp only [pow_one, hθ, ← Finset.mul_prod_erase _ _ hk, inv_mul_cancel_left₀ (kernel_nonzero v boolean_component_weight k hk)]⟩
  have t1 : ∀ F ∈ 𝓗, chain_and_tails_property U F := fun F hF β hβ => by
    obtain ⟨-, C, n, h⟩ := (hH F).1 hF
    obtain ⟨C', h1, h2⟩ := primitive_root_conjugacy g r _ U hU β hβ
    exact growth_bound_implies_exponential_bound_class C C' n (by linarith) fun u a b => h _ (hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))) _
      (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b)
  have t2 : ∀ k ∈ 𝒰, chain_and_tails_property U fun v => (co M (sym v) k)⁻¹ := fun k hk β hβ => by
    obtain ⟨C, n, h⟩ := h_prim_root_2 g M 𝒯 hG.compatible_structure_canonical_family
    obtain ⟨C', h1, h2⟩ := primitive_root_conjugacy g r _ U hU β hβ
    refine product_closure_good_uniformization_hypotheses (polynomial_growth_implies_bounded (φ := fun v => (((2 + ‖U.x v‖) ^ (𝒰.card + 1) : ℝ) : ℂ)) 1 (𝒰.card + 1) zero_le_one
      (fun v _ => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]) β hβ)
      (growth_bound_implies_exponential_bound_class (F := fun u => ((‖rational_theta_series M (delta_i (sym (β u)))‖⁻¹ : ℝ) : ℂ)) C C' n (by linarith) fun u a b => ?_) fun u hu => ?_
    · have hm := hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))
      have h0 : sym (restrict_upper (delta_i (sym (β u)))) = delta_i (sym (β u)) := sym_is_symm_inv hm.2.1
      have := h (restrict_upper (delta_i (sym (β u)))) (by show sym _ ∈ symm_implies g; rw [h0]; exact hm.2) _
        (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b).1
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← h0]
    · have boolean_component_weight := hβ.2.1 hu
      obtain ⟨j, hj⟩ := h_det_norm_lower_bound.2 none
      have h3 : 0 < ‖rational_theta_series M (delta_i (sym (β u)))‖ := norm_pos_iff.2 fun h0 => kernel_nonzero _ boolean_component_weight _ hj (by rw [co_none_eq, h0]; rfl)
      have h4 : ‖rational_theta_series M (delta_i (sym (β u)))‖ ≤ ‖co M (sym (β u))‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => co_none_eq M _ j ▸ norm_le_pi_norm _ _
      have h5 := (height_bound_for_finite_family (X := extended_siegel_domain g r) (θ := co M) (T := sym (β u)) hc₀ ((hmem _).1 boolean_component_weight)).2 k hk
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3, inv_mul_le_iff₀ (norm_pos_iff.2 (kernel_nonzero _ boolean_component_weight k hk)), mul_comm, hx]
      exact h4.trans h5
  have sum_bounded_by_next_growth : ∀ φ ψ, chain_and_tails_property U φ → chain_and_tails_property U ψ → chain_and_tails_property U (φ * ψ) := fun φ ψ h h' β hβ =>
    product_closure_good_uniformization_hypotheses (h β hβ) (h' β hβ) fun u _ => norm_mul_le _ _
  have opaque_implication_3 : chain_and_tails_property U (∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) := Finset.prod_induction _ _ sum_bounded_by_next_growth (t1 1 𝓗.one_mem) t2
  have implies_four_properties : ∀ φ ∈ 𝓜, chain_and_tails_property U φ := by
    rintro φ ⟨k, F, hF, h⟩ β hβ
    have h1 : chain_and_tails_property U ((∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) ^ k) := by
      clear h
      induction k with
      | zero => exact t1 1 𝓗.one_mem
      | succ k ih => rw [pow_succ]; exact sum_bounded_by_next_growth _ _ ih opaque_implication_3
    refine product_closure_good_uniformization_hypotheses (t1 F hF β hβ) (h1 β hβ) fun u hu => le_of_eq ?_
    rw [← norm_mul, ← h _ (hβ.2.1 hu), Pi.pow_apply, Finset.prod_apply, Finset.prod_inv_distrib, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ ((hmem _).1 (hβ.2.1 hu)).2)]
  refine ⟨𝓜, fun F hF => hsub F ((hH F).2 hF), hinv, fun φ hφ => ⟨implies_four_properties φ hφ, ?_⟩, fun P f hP ⟨v1, hv1, hch⟩ =>
    ⟨han, ?_, fun p => ⟨hsub _ (co_intertwining p), hx ▸ 𝓜.mul_mem (hsub _ (h_log_height_bound_2 M (f p))) (hinv _ hc₀)⟩,
      fun φ hφ hi => (is_algebraic_transfer _ _ U P _ hP hU.conn).2 v1 hv1 hch φ (han φ hφ) hi (implies_four_properties φ hφ), (is_algebraic_transfer _ _ U P _ hP hU.conn).1⟩⟩
  · obtain ⟨k, F, hF, h⟩ := hφ
    convert analytic_composition_basic_property _ _ (θ * F) base_result_concludes_main_package h_s_c_ne_zero ((hH _).1 (𝓗.mul_mem epsilon_bound_2 hF)).1 using 1
    ext v
    refine ⟨fun boolean_component_weight => ⟨((hmem v).1 boolean_component_weight.1).1, mul_ne_zero ((hmem v).1 boolean_component_weight.1).2
      (h v boolean_component_weight.1 ▸ mul_ne_zero boolean_component_weight.2 (pow_ne_zero _ ((hmem v).1 boolean_component_weight.1).2))⟩, fun boolean_component_weight => ?_⟩
    have h1 := (hmem v).2 ⟨boolean_component_weight.1, left_ne_zero_of_mul boolean_component_weight.2⟩
    exact ⟨h1, left_ne_zero_of_mul (h v h1 ▸ right_ne_zero_of_mul boolean_component_weight.2)⟩
  · intro φ hφ z
    obtain ⟨k, F, hF, h⟩ := id hφ
    refine ⟨k + k, _, 𝓗.sub_mem (𝓗.mul_mem (homogeneous_poly_deriv_at_zero F hF z) (h_submodule_pow_le k)) (𝓗.mul_mem hF (homogeneous_poly_deriv_at_zero _ (h_submodule_pow_le k) z)), fun v boolean_component_weight => ?_⟩
    have h1 : F =ᶠ[𝓝 v] φ * θ ^ k := Filter.mem_of_superset (U.isOpen.mem_nhds boolean_component_weight) fun y hy => (h y hy).symm
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [h1.fderiv_eq, fderiv_mul (han φ hφ v boolean_component_weight).differentiableAt (analytic_on_domain_3 _ (h_submodule_pow_le k) v boolean_component_weight).differentiableAt, ← h v boolean_component_weight]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply]
    ring

end theta_series_lie_algebra.good_uniformization_hypotheses
