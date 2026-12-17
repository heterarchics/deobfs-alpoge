import Proofs.davenport_germ_derivatives
import Proofs.derivation_determinant_bounds
set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
open Real (posLog)
open MvPolynomial (aeval)
variable {g r M : ℕ} {X : Type} [Fintype X]

def omega_d_existence_definition (c₀ : separating_model_data g M) (T : triplet_structure (g + r)) (k : vector_field_and_frame_conditions) (o : optional_ordered_pair r) (ω : separating_model_data g M → k) (d : separating_model_data g M → separating_model_data g M → k) : Prop :=
  ∃ w, (∀ b, (ω b : ℂ) = coercion_difference M (delta_i T) c₀ 0 w b) ∧ ∀ c c', theta_series_lie_algebra.co M T (o, c) ≠ 0 → (d c c' : ℂ) = coercion_difference M (delta_i T) c (cross_block_apply T o) w c'
theorem posLog_bounded_by_log {x E : ℝ} (hE : 1 ≤ E) (h0 : 0 ≤ x) (h : x ≤ E) : posLog x ≤ Real.log E := by
  rw [Real.posLog_eq_log_max_one h0]
  exact Real.log_le_log (by positivity) (max_le hE h)
theorem aeval_in_subfield {ι G : Type} [Field G] [CharZero G] (K : Subfield G) {x : ι → G} (h : ∀ i, x i ∈ K)
    (P : MvPolynomial ι ℚ) : aeval x P ∈ K := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X]; exact mul_mem hp (h i)
theorem is_unit_mod_p_adic {k : vector_field_and_frame_conditions} (v : AbsoluteValue k ℝ) (V : ValuationSubring ℂ) (h : ∀ p : k, (p : ℂ) ∈ V ↔ v p ≤ 1) {z : k}
    (e : V.valuation (z : ℂ) = 1) : v z = 1 := by
  have z0 : z ≠ 0 := by
    rintro rfl
    simp at e
  have a := (h z⁻¹).1 ((V.valuation_le_one_iff _).1 (by
    rw [show ((z⁻¹ : k) : ℂ) = (z : ℂ)⁻¹ from rfl, map_inv₀, e, inv_one]))
  rw [map_inv₀] at a
  exact le_antisymm ((h z).1 ((V.valuation_le_one_iff _).1 e.le)) ((inv_le_one₀ (v.pos z0)).1 a)

variable {S : number_field_growth_data} {D : quaternion_structure S (optional_ordered_pair r) (separating_model_data g M) X} {T : ℕ → triplet_structure (g + r)} {𝒟 : separating_model_data g M → separating_model_data g M → separating_model_data g M → bounded_by_power_of_scheme g M}
theorem germ_data_structure.cluster_set_def (L : germ_data_structure D T 𝒟) (χ m) {c : optional_ordered_pair r → separating_model_data g M} (h : theta_series_lie_algebra.co M (T m) (none, c none) ≠ 0) : (D.cluster_set_def χ c m : ℂ) =
    ∏ μ, (theta_series_lie_algebra.co M (T m) (some μ, c (some μ)) / theta_series_lie_algebra.co M (T m) (none, c none)) ^ D.e χ (some μ) := by
  have e := prod_div_pow_eq_prod_pow_when_exponents_sum_zero (fun o => theta_series_lie_algebra.co M (T m) (o, c o)) _ (L.sum χ) h
  rw [Fintype.prod_option, div_self h, _root_.one_zpow, one_mul] at e
  rw [e]
  change algebraMap (S.k m) ℂ (D.l χ m * (∏ o, D.x o (c o) ^ D.e χ o) m) = _
  rw [Finset.prod_apply, map_mul, map_prod]
  refine (congrArg (· * _) (L.l χ m)).trans (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun o _ => ?_))
  rw [Pi.pow_apply, map_zpow₀, ← mul_zpow]
  exact congrArg (· ^ _) ((congrArg (_ * ·) (L.x o _ m)).trans (mul_div_cancel₀ _ (L.ne m o)))

theorem germ_data_structure.integral_at_top (L : germ_data_structure D T 𝒟) (tan : coefficient_differentiability_property g M) (matrix_factorization_bound_theta_galois_valuation_bounds : matrix_factorization_bound_height_bounds_and_theta_series_approximation) (h4 : 4 ∣ M) (hM : 0 < M) {𝔲 : Sub r} (ho : ↑D.k₀ = S.o)
    (alg : ∀ x, IsAlgebraic D.k₀ (germ_eval_ring_hom S x) → germ_eval_ring_hom S x ∈ D.k₀) (tower_one_lower_bound : ∀ a ∈ D.K, a ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2) (pos : ∃ j, D.gen j ∉ D.k₀)
    (wt : (∀ m, @p_adic_condition (S.k m) (S.product_sum_eval m) (D.option_condition m) (D.w m)) ∧ Tendsto (fun m => D.w m / S.h m) S.𝒰 (𝓝 0))
    (nz : ∀ j m m', theta_series_lie_algebra.co M (T m) j ≠ 0 → theta_series_lie_algebra.co M (T m') j ≠ 0) (rel : ∀ m, D.Rel m = omega_d_existence_definition (D.c₀ none) (T m) (S.k m))
    (option_condition : ∀ m, D.option_condition m = toroidal_decomposition_data M 𝔲 (T m)) (pp : ∀ χ, eigenvector_equation 𝔲 (D.e χ)) : D.base_change_data where
  o := ho
  alg := alg
  tower_one_lower_bound := tower_one_lower_bound
  pos := pos
  one := L.one_2
  nz o c m m' h := L.dx_nonzero_iff_co_nonzero.2 (nz _ _ _ (L.dx_nonzero_iff_co_nonzero.1 h))
  bounded_witness_exists χ m h := Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (L.ne m o)) ((L.l χ m).symm.trans (congrArg _ h))
  ring_hom_agreement_on_vanishing_elements := L.ring_hom_agreement_on_vanishing_elements
  wt := wt
  delta_x_expansion_sum := ⟨_, fun o c b => aeval_in_subfield D.K.toSubfield (option_eval_selector_preserves_property (· ∈ D.K) (D.K.algebraMap_mem ⟨_, L.ring_hom_agreement_on_vanishing_elements.1⟩)
    (fun e => ⟨D.K.algebraMap_mem ⟨_, L.ring_hom_agreement_on_vanishing_elements.2 e⟩, D.K.algebraMap_mem ⟨_, inv_mem (L.ring_hom_agreement_on_vanishing_elements.2 e)⟩⟩) (fun _ => zero_mem _)
    fun e => quaternion_structure.generator_in_K (.inl (o, e))) _, fun δ => (L.perm_from_sum_elim tan δ).elim fun _ G => L.delta_x_expansion_sum G⟩
  delta_eq_difference δ h o c hc := (L.perm_from_sum_elim tan δ).elim fun _ G => L.delta_eq_difference G h o fun m => nz _ _ _ (L.dx_nonzero_iff_co_nonzero.1 hc)
  product_finite_type_cond δ o ω d h1 h2 := by
    obtain ⟨Δ, G⟩ := L.perm_from_sum_elim tan δ
    have a1 := eventually_all.2 fun b => Germ.coe_eq.1 ((h1 b).trans (L.alternating_bilinear_form_siegel_parabolic_covering G o b))
    have a2 := eventually_all.2 fun c => eventually_all.2 fun c' => eventually_imp_distrib_left.2
      fun h : ∀ m, theta_series_lie_algebra.co M (T m) (o, c) ≠ 0 => Germ.coe_eq.1 ((h2 c c').trans (L.col_diag_commute G o h c'))
    filter_upwards [a1, a2] with m a1 a2
    rw [rel]
    exact ⟨_, a1, fun c c' h => a2 c c' fun m' => nz _ _ _ h⟩
  encoding_bound := by
    obtain ⟨n, hn⟩ := matrix_factorization_bound_theta_galois_valuation_bounds g M h4 hM
    refine ⟨n * (2 + Fintype.card (separating_model_data g M) * 2), fun m v E o c hE h2 hu hc hb => ?_⟩
    have mu_prime_at_base : 0 < E := zero_lt_one.trans_le hE.1
    obtain ⟨A, a1, a2⟩ := hn (delta_i (T m)) (L.mem m).2 (S.k m) (D.c₀ none) c (cross_block_apply (T m) o) (D.u · m)
      (fun c' => D.x o c' m / D.x o c m) v (Real.log E) (L.ζ m ▸ (D.ζ m).2) (co_none_eq (M := M) (L.mem m).1 _ ▸ L.ne m none)
      (L.nonzero_iff_co_nonzero.2 (L.dx_nonzero_iff_co_nonzero.1 hc)) (fun c' => ⟨L.u c' m, L.dx_ratio_eq_ratio o c c' m, hb c'⟩) (Real.log_nonneg hE.1)
      (by rw [Real.exp_log mu_prime_at_base]; exact hE.2)
    refine ⟨A, fun b c' => (a1 b c').trans ?_, fun ω d h b => ?_⟩
    · have bound_iterated := posLog_bounded_by_log hE.1 (v.nonneg _) h2
      have k_leq_R_bound := Finset.sum_le_card_nsmul Finset.univ _ _ fun e _ =>
        add_le_add (posLog_bounded_by_log hE.1 (v.nonneg _) (hu e).1) (posLog_bounded_by_log hE.1 (v.nonneg _) (hu e).2)
      rw [nsmul_eq_mul, Finset.card_univ] at k_leq_R_bound
      rw [← Real.le_log_iff_exp_le (pow_pos mu_prime_at_base _), Real.log_pow, Nat.cast_mul, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((add_le_add (add_le_add le_rfl bound_iterated) k_leq_R_bound).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      push_cast
      ring
    · rw [rel] at h
      obtain ⟨w, r1, r2⟩ := h
      refine Subtype.ext ((r1 b).trans ((a2 w b).trans ((map_sum (algebraMap (S.k m) ℂ) _ _).trans
        (Finset.sum_congr rfl fun c' _ => ?_)).symm))
      rw [← r2 c c' (L.dx_nonzero_iff_co_nonzero.1 hc)]
      rfl
  tor m v c χ V hb hV h := by
    refine is_unit_mod_p_adic v V hV ?_
    by_contra hn
    rw [L.cluster_set_def χ m (L.dx_nonzero_iff_co_nonzero.1 (hb none).1)] at hn
    refine h (option_condition m ▸ ⟨_, c, fun Z one_point_weighted_sum_probabilistic_independence_bounds => ?_, fun o c' => ?_, hn⟩)
    · have := (pp χ).2 Z one_point_weighted_sum_probabilistic_independence_bounds
      rwa [Fintype.sum_option, Option.elim_none, mul_zero, zero_add] at this
    · have := (V.valuation_le_one_iff _).2 ((hV _).2 ((hb o).2 c'))
      rwa [L.dx_ratio_eq_co_ratio, map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 (L.dx_nonzero_iff_co_nonzero.1 (hb o).1)))] at this

theorem germ_data_structure.fin (L : germ_data_structure D T 𝒟) (hD : D.base_change_data) [Nonempty (separating_model_data g M)] (h0 : quotient_ker_one_minus_sigma_mod_range) (intro_hypothesis_12 : schanuel_type_inequality_height_bounds_and_theta_series_approximation) (exists_valuation : rank_factorization_dichotomy) (flow : analytic_ideal_preservation)
    (tan : coefficient_differentiability_property g M) (K : Subfield ℂ) (hK : ∀ a ∈ K, degree_sequence S.𝒰 (fun _ => a) ∈ D.k₀)
    (h : ∀ m (Δ : triplet_structure (g + r)) (Z : triplet_structure r), Δ.IsSymm → delta_i Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (coefficient_sum_type g r M ⊕ X) K,
      (∀ m, aeval (combined_gauge_map D.c₀ D.e (T m)) f = 0) → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) Δ Z s)) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), combined_gauge_map D.c₀ D.e (perturbed_matrix (T m) Δ Z s) j = combined_gauge_map D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.index_type_constructor h0 intro_hypothesis_12 exists_valuation
  obtain ⟨Δ, G⟩ := L.perm_from_sum_elim tan δ
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds, tr, ev⟩ := L.aeval_is_ad_invariant G flow K hK h1 h2
  have := subring_membership_gives_germ_deriv (d := 0) (tr j) (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq
    (h m _ _ (G.1 m).1 (G.1 m).2 (one_point_weighted_sum_probabilistic_independence_bounds m) hm j))
  simp only [perturbed_at_zero_s, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (E_g_eq_algebraMap (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (E_g_eq_algebraMap (L.l χ))).trans this)

end theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport
