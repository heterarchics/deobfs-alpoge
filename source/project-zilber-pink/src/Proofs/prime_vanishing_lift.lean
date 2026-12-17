import Proofs.local_chart_trivialization
import Proofs.quotient_subalgebra_analytic

set_option autoImplicit false
noncomputable section
namespace diophantine_approximation_bounds_7.direct_sum_decomposition
open Matrix Complex MvPolynomial almost_complex_lattice_automorphic automorphic_transfer_framework automorphic_transfer_framework.analytic_coordinate_subalgebra augmented_filter_structure
open theta_series_lie_algebra.good_uniformization_hypotheses (nonvanishing_product_set dx_ratio_eq_co_ratio)

theorem multivariate_polynomial_composition_lift {σ τ : Type} {h : MvPolynomial σ ℂ} {ψ : (σ → ℂ) → τ → ℂ}
    (H : ∀ o, ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * ψ z o) (P : MvPolynomial τ ℂ) :
    ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * eval (ψ z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun _ _ => by simp⟩
  | add p q a b =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a b
    exact ⟨N + N', R * h ^ N' + R' * h ^ N, fun z n => by simp only [map_add, map_mul, map_pow, a z n, b z n]; ring⟩
  | mul_X p o a =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a (H o)
    exact ⟨N + N', R * R', fun z n => by simp only [map_mul, eval_X, a z n, b z n]; ring⟩
theorem theta_pair_proportional_vectors (product_at_index_definition : evaluation_range_property) {g r M k : ℕ} {B : augmented_filter_structure g} {κ : Type} [Fintype κ] {Θ : B.P r → κ → ℂ} {W G Φ π c₀ 𝒰 p} {U : group_action_analytic_solution.proper_analytic_action_data G (Option κ)}
    (gl_int_to_matrix_R : isomorphism_data_affine_map_intertwining M W G Φ π) (c0 : c₀ ∈ 𝒰) (m : p ∈ W) (proj_omega_action : p ∈ nonvanishing_product_set (B.X r) Θ 𝒰) (one_le_I_one : U.Ω = G.X ∩ Φ ⁻¹' nonvanishing_product_set (B.X r) Θ 𝒰)
    (one_le_two_pow_nat : U.x = fun v => dx_ratio_eq_co_ratio Θ c₀ 𝒰 (Φ v)) (positive_definite_preserved_by : U.Ω.Nonempty → ∃ P, group_action_analytic_solution.ideal_is_prime_zero_locus U P) (k_times_Co_le : IsPreconnected U.Ω)
    (h_analytic_theta : ∀ c, AnalyticOnNhd ℂ (fun v => Θ (Φ v) c) G.X) {u : B.P r → ℂ} (analytic : AnalyticOnNhd ℂ (fun v => u (Φ v)) G.X)
    (h1 : ∀ x ∈ W, ∀ x' ∈ W, ∀ s : ℂ, Θ x' = s • Θ x → u x' = s ^ k * u x) (h2 : ∃ C : ℝ, ∀ x ∈ W, ‖u x‖ ≤ C * ‖Θ x‖ ^ k)
    {𝒢 : Set (κ ⊕ Unit → ℂ)} (hG : ∀ {z}, z ∈ 𝒢 ↔ ∃ s : ℂ, s ≠ 0 ∧ ∃ x ∈ W, z = Sum.elim (s • Θ x) fun _ => s ^ k * u x) :
    (vanishingIdeal ℂ 𝒢).IsPrime ∧ ∀ z ∈ zeroLocus ℂ (vanishingIdeal ℂ 𝒢), eval (z ∘ Sum.inl) (∏ c ∈ 𝒰, X c) ≠ 0 → z ∈ 𝒢 := by
  classical
  have i : ∀ v ∈ G.X, Φ v ∈ W := fun v m => gl_int_to_matrix_R.im.1.le ⟨v, m, rfl⟩
  refine ⟨⟨(Ideal.ne_top_iff_one _).2 fun z => one_ne_zero ((map_one _).symm.trans (z _ (hG.2 ⟨1, one_ne_zero, p, m, rfl⟩))),
    fun {P Q} z => by_contra fun n => ?_⟩, fun z integer_matrix_one total_scale => ?_⟩
  · let j := fun w : ℂ × group_action_analytic_solution.upper_triangle_function G => Sum.elim (exp w.1 • Θ (Φ w.2)) fun _ : Unit => exp w.1 ^ k * u (Φ w.2)
    have delta_x_expansion_sum : ∀ P, AnalyticOnNhd ℂ (fun w => eval (j w) P) (Set.univ ×ˢ G.X) := fun P w m => theta_series_lie_algebra.good_uniformization_hypotheses.P.analyticAt_eval_mvPolynomial (analyticAt_pi_iff.2 (Sum.rec
      (fun c => analyticAt_fst.cexp.mul ((h_analytic_theta c _ m.2).comp analyticAt_snd)) fun _ =>
        (analyticAt_fst.cexp.pow k).mul ((analytic _ m.2).comp analyticAt_snd))) P
    have delta_eq_difference : ∀ P ∉ vanishingIdeal ℂ 𝒢, ∃ w ∈ Set.univ ×ˢ G.X, eval (j w) P ≠ 0 := fun P n => by_contra fun c => n fun z i₀ => by
      obtain ⟨s, s0, x, i₁, rfl⟩ := hG.1 i₀
      obtain ⟨v, i, rfl⟩ := gl_int_to_matrix_R.im.1.ge i₁
      exact not_not.1 fun e => c ⟨(log s, v), ⟨trivial, i⟩, by simp only [j, exp_log s0]; exact e⟩
    obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := Sc.iterate_R_ge_two (isOpen_univ.prod G.op) (convex_univ.prod gl_int_to_matrix_R.cocycle_image_convex).isPreconnected (delta_x_expansion_sum P) (delta_x_expansion_sum Q)
      (delta_eq_difference P (not_or.1 n).1) (delta_eq_difference Q (not_or.1 n).2)
    exact w_of_WEx_identity ((map_mul _ _ _).symm.trans (z _ (hG.2 ⟨_, exp_ne_zero _, _, i _ w_of_EE_identity.2, rfl⟩)))
  have n := fun v (m : v ∈ U.Ω) => Finset.prod_ne_zero_iff.1 (one_le_I_one.le m).2.2 _ c0
  let ψ := fun (z : _ ⊕ Unit → ℂ) (o : Option (Option _)) => o.elim (z (.inr ()) / z (.inl c₀) ^ k) (dx_ratio_eq_co_ratio (· ∘ Sum.inl) c₀ 𝒰 z)
  have p1 : ∀ v ∈ U.Ω, ∀ s : ℂ, s ≠ 0 → ψ (Sum.elim (s • Θ (Φ v)) fun _ => s ^ k * u (Φ v)) =
      fun o => o.elim (u (Φ v) / Θ (Φ v) c₀ ^ k) (U.x v) := fun v m s s0 => funext fun o => by
    rcases o with _ | _ | c <;> simp [ψ, one_le_two_pow_nat, dx_ratio_eq_co_ratio, matrix_quadratic_form_bounds.F.proportional_entries_from, mul_pow, Finset.prod_mul_distrib, mul_div_mul_left, s0]
  have p2 : ∀ v ∈ U.Ω, ∀ w : _ → ℂ, w c₀ ≠ 0 → (∀ c, U.x v (some c) = w c / w c₀) → w = (w c₀ / Θ (Φ v) c₀) • Θ (Φ v) :=
    fun v m w w_is_grade_zero e => funext fun c => by
      have := e c
      simp only [one_le_two_pow_nat, dx_ratio_eq_co_ratio, Option.elim, matrix_quadratic_form_bounds.F.proportional_entries_from, eq_div_iff w_is_grade_zero] at this
      rw [← this, Pi.smul_apply, smul_eq_mul]
      ring
  obtain ⟨P, zc⟩ := positive_definite_preserved_by (let ⟨v, i, e⟩ := gl_int_to_matrix_R.im.1.ge m; ⟨v, one_le_I_one.ge ⟨i, e.symm.subst (motive := (· ∈ _)) proj_omega_action⟩⟩)
  obtain ⟨U', -, u1, double_submodule_via_product, P', -, triple_product_of_t_minus_one_is_zero⟩ := product_at_index_definition G _ U P U.Γ (fun v => u (Φ v) / Θ (Φ v) c₀ ^ k) zc k_times_Co_le le_rfl
    (by rw [Subgroup.subgroupOf_self]; infer_instance) (fun v m => (analytic v (one_le_I_one.le m).1).div ((h_analytic_theta _ v (one_le_I_one.le m).1).pow k) (pow_ne_zero _ (n v m)))
    (fun γ j v m => by
      obtain ⟨m', e⟩ := U.u_range_countable γ j v m
      simp only [h1 _ (i _ (one_le_I_one.le m).1) _ (i _ (one_le_I_one.le m').1) _ (p2 v m _ (n _ m') fun c => by rw [← e, one_le_two_pow_nat]; rfl), div_pow]
      field_simp [n v m, n _ m']) fun β ⟨_, bound_iterated, C, k_leq_R_bound⟩ => by
      obtain ⟨K, hK⟩ := h2
      refine extremal_iff_property.1 (ex_plus_one_le_2n_plus_51 ((ex approx_star).smul_mem (pow_mem (extend_scalars_mem (F := fun s => (‖U.x (β s)‖ : ℂ)) fun s _ j => by
        simpa using k_leq_R_bound s j) k) (K : ℂ)) fun s _ j => ?_)
      have m := bound_iterated j
      have n1 := norm_pos_iff.2 (n _ m)
      rw [norm_div, norm_pow, div_le_iff₀ (by positivity), Pi.smul_apply, norm_smul, Pi.pow_apply, norm_pow, norm_real, norm_real, norm_norm,
        mul_assoc, ← mul_pow]
      refine (hK _ (i _ (one_le_I_one.le m).1)).trans (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (norm_nonneg _)
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_) k) (by positivity) (norm_nonneg _))
      rw [← div_le_iff₀ n1, ← norm_div]
      exact one_le_two_pow_nat ▸ norm_le_pi_norm (dx_ratio_eq_co_ratio Θ c₀ 𝒰 (Φ (β s))) (some c)
  rw [u1, double_submodule_via_product] at triple_product_of_t_minus_one_is_zero
  have ev : ∀ z : _ ⊕ Unit → ℂ, eval z (rename Sum.inl (∏ c ∈ 𝒰, X c)) = ∏ c ∈ 𝒰, z (.inl c) := fun z => by simp
  replace total_scale : ∏ c ∈ 𝒰, z (.inl c) ≠ 0 := by simpa only [map_prod, eval_X, Function.comp] using total_scale
  have z0 := Finset.prod_ne_zero_iff.1 total_scale _ c0
  obtain ⟨v, m, e⟩ := (Set.ext_iff.1 triple_product_of_t_minus_one_is_zero (ψ z)).1 fun R j => by
    obtain ⟨N, R', e⟩ := multivariate_polynomial_composition_lift (h := rename Sum.inl (∏ c ∈ 𝒰, X c)) (ψ := ψ) (fun o => by
      simp only [ev]
      have n0 := fun (z : κ ⊕ Unit → ℂ) (n : ∏ c ∈ 𝒰, z (.inl c) ≠ 0) => Finset.prod_ne_zero_iff.1 n _ c0
      rcases o with _ | _ | c
      · exact ⟨k, X (.inr ()) * (∏ c ∈ 𝒰.erase c₀, X (.inl c)) ^ k, fun z n => by
          simp only [map_mul, map_pow, map_prod, eval_X, ← Finset.mul_prod_erase _ _ c0, ψ, Option.elim, mul_pow]
          field_simp [n0 z n]⟩
      · exact ⟨1, X (.inl c₀) ^ 𝒰.card, fun z n => by rw [pow_one, map_pow, eval_X]; exact (mul_div_cancel₀ _ n).symm⟩
      · exact ⟨1, X (.inl c) * ∏ c ∈ 𝒰.erase c₀, X (.inl c), fun z n => by
          change _ = _ * (z (.inl c) / z (.inl c₀))
          simp only [map_mul, map_prod, eval_X, ← Finset.mul_prod_erase _ _ c0]
          field_simp [n0 z n]⟩) R
    have : eval z (rename Sum.inl (∏ c ∈ 𝒰, X c) * R') = 0 := integer_matrix_one _ fun w i₀ => (map_mul _ _ _).trans (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      obtain ⟨s, s0, x, i, rfl⟩ := hG.1 i₀
      obtain ⟨v, i', rfl⟩ := gl_int_to_matrix_R.im.1.ge i
      have m := one_le_I_one.ge ⟨i', gl_int_to_matrix_R.im.2 i, fun z => n ((ev _).trans (by simp [Finset.prod_mul_distrib, z]))⟩
      exact (e _ n).trans (mul_eq_zero_of_right _ ((Set.ext_iff.1 triple_product_of_t_minus_one_is_zero _).2 ⟨v, m, (p1 v m s s0).symm⟩ R j))))
    rw [map_mul, e z ((ev z).trans_ne total_scale), ev] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left total_scale)).resolve_left (pow_ne_zero _ total_scale)
  refine hG.2 ⟨_, div_ne_zero z0 (n v m), _, i v (one_le_I_one.le m).1, funext (Sum.rec
    (congrFun (p2 v m (z ∘ Sum.inl) z0 fun c => congrFun e (some (some c)))) fun _ => ?_)⟩
  have := (eq_div_iff (pow_ne_zero k z0)).1 (congrFun e none)
  exact this.symm.trans (by simp only [Option.elim, Sum.elim_inr]; ring)
end diophantine_approximation_bounds_7.direct_sum_decomposition
