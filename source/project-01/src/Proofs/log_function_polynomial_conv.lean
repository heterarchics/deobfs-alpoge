import Proofs.matrix_gramian_commutator
set_option autoImplicit false

noncomputable section

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic
namespace valuation_subring_integrality_5

def L (u : ℝ) : ℝ := Real.log ((1 + u) / (1 - u))

theorem L_lower_bound_tangent {u v : ℝ} (u0 : 0 ≤ u) (matrix_of_pair_index : u ≤ v) (v1 : v < 1) : L u + (v - u) / (1 - u ^ 2) ≤ L v := by
  have a : 0 < 1 - u := by linarith
  have b : 0 < 1 - v := by linarith
  have h1 : Real.log (1 + u) ≤ Real.log (1 + v) := Real.log_le_log (by linarith) (by linarith)
  have h2 := Real.log_le_sub_one_of_pos (div_pos b a)
  rw [Real.log_div b.ne' a.ne'] at h2
  have h3 : (1 - v) / (1 - u) - 1 = -((v - u) / (1 - u)) := by field_simp; ring
  have h4 : (v - u) / (1 - u ^ 2) ≤ (v - u) / (1 - u) := div_le_div_of_nonneg_left (by linarith) a (by nlinarith)
  unfold L
  rw [Real.log_div (by linarith) a.ne', Real.log_div (by linarith) b.ne']
  linarith

theorem L_monotone {u v : ℝ} (u0 : 0 ≤ u) (matrix_of_pair_index : u ≤ v) (v1 : v < 1) : L u ≤ L v := by
  have := L_lower_bound_tangent u0 matrix_of_pair_index v1
  have : 0 ≤ (v - u) / (1 - u ^ 2) := div_nonneg (by linarith) (by nlinarith)
  linarith

theorem L_continuous_at {u : ℝ} (u0 : 0 ≤ u) (u1 : u < 1) : ContinuousAt L u :=
  ContinuousAt.log (f := fun u : ℝ => (1 + u) / (1 - u))
    ((continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) (by linarith : 0 < 1 - u).ne')
    (div_pos (by linarith) (by linarith)).ne'

variable {n d : ℕ}

theorem triangular_map (sl : coefficient_height_control) (F G H : hermitian_complex_structure n) : size (F - H) ≤ size (G - F) + size (G - H) := by
  have a := ((sl n 0).1 ((-1 : ℂ) • (G - F)) (G - H) 0 0).2.1
  rw [((sl n 0).1 (G - F) 0 (-1) 0).2.2, norm_neg, norm_one, one_mul, neg_one_smul, neg_sub, sub_add_sub_cancel] at a
  exact a

theorem bounded_homogeneous_subsequence_converges (sl : coefficient_height_control) (G : ℕ → hermitian_complex_structure n) (hG : ∀ k, (G k).IsHomogeneous d) (B : ℝ) (hB : ∀ k, size (G k) ≤ B) :
    ∃ (G₀ : hermitian_complex_structure n) (φ : ℕ → ℕ), StrictMono φ ∧ limit_of_homogeneous_family d atTop (fun k => G (φ k)) G₀ := by
  obtain ⟨s, s1, s2⟩ := (sl n d).2.1
  obtain ⟨w, -, φ, m, h⟩ := (isCompact_univ_pi fun _ : Fin n →₀ ℕ => isCompact_closedBall (0 : ℂ) B).tendsto_subseq
    (x := fun k α => (G k).coeff α) fun k α _ => mem_closedBall_zero_iff.2 (((sl n d).1 (G k) 0 0 α).1.trans (hB k))
  refine ⟨∑ α ∈ s, w α • monomial α (1 : ℂ), φ, m,
    (homogeneousSubmodule (Fin n) ℂ d).sum_mem fun α a => Submodule.smul_mem _ _ (s1 α a), .of_forall fun k => hG _, fun β => ?_⟩
  have e : ∀ v : (Fin n →₀ ℕ) → ℂ, (∑ α ∈ s, v α • monomial α (1 : ℂ) : hermitian_complex_structure n).coeff β =
      ∑ α ∈ s, v α * (monomial α (1 : ℂ) : hermitian_complex_structure n).coeff β := fun v => by
    rw [coeff_sum]
    exact Finset.sum_congr rfl fun α _ => coeff_smul _ _ _
  rw [e]
  refine (tendsto_finsetSum s fun α _ => (tendsto_pi_nhds.1 h α).mul_const _).congr fun k => ?_
  exact (e _).symm.trans (congrArg (fun P : hermitian_complex_structure n => P.coeff β) (s2 _ (hG _)).1.symm)

theorem flat_exists_with_properties {Φ : ℂ → hermitian_complex_structure n} (h1 : ∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball 0 1))
    (h2 : ∀ s ∈ Metric.ball (0 : ℂ) 1, periodicity_data d (Φ s)) {t : ℂ} (ht : t ∈ Metric.ball (0 : ℂ) 1) : derivation_frame_structure d Φ t :=
  ⟨fun α => (h1 α).analyticAt (Metric.isOpen_ball.mem_nhds ht), mem_of_superset (Metric.isOpen_ball.mem_nhds ht) fun s hs => (h2 s hs).1⟩

theorem move (sl : coefficient_height_control) (pointwise_subset_of_family_eq : subst_properties) (sf : subst_analytic_limit_properties) {Φ : ℂ → hermitian_complex_structure n} {η : hermitian_complex_structure n} {t₀ : ℂ} (g : GL (Fin n) ℂ)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hΦ : derivation_frame_structure d Φ t₀) (v : coefficientwise_derivative Φ η t₀) (F : hermitian_complex_structure n) :
    ∀ᶠ t in 𝓝 t₀, ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ t) - F) ≤ size (subst g.val (Φ t₀) - F) +
      ‖t - t₀‖ * (size (subst g.val η + ∑ i, ∑ j, Y i j • (X j * pderiv i (subst g.val (Φ t₀)))) + 1) := by
  obtain ⟨f1, -, pair_three_eq_not⟩ := sf n d
  have g1 : derivation_frame_structure d (fun t => subst g.val (Φ t)) t₀ := f1 (fun _ => g.val) Φ t₀ (fun _ _ => analyticAt_const) hΦ
  have g2 := f1 (fun t => 1 + (t - t₀) • Y) _ t₀ (fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add ((analyticAt_id.sub analyticAt_const).mul analyticAt_const)) g1
  obtain ⟨C, hC⟩ := (((sl n d).2.2.2 _ t₀ g2).2.2 _ (pair_three_eq_not 1 Y _ _ t₀ g1 (pair_three_eq_not g.val Y Φ η t₀ hΦ v).1).2).2
  have c1 : Continuous fun t : ℂ => (1 + (t - t₀) • Y).det :=
    (continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)).matrix_det
  have e1 : ∀ᶠ t in 𝓝 t₀, (1 + (t - t₀) • Y).det ≠ 0 := c1.continuousAt.eventually_ne (by simp)
  have c2 : Continuous fun t : ℂ => C * ‖t - t₀‖ := continuous_const.mul (continuous_id.sub continuous_const).norm
  have e2 : ∀ᶠ t in 𝓝 t₀, C * ‖t - t₀‖ < 1 := c2.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [hC, e1, e2] with t a b c
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 b)
  refine ⟨g * u, ?_⟩
  rw [Units.val_mul, hu, ← (pointwise_subset_of_family_eq ℂ n d _ _ _).2.1]
  simp only [sub_self, zero_smul, add_zero, (pointwise_subset_of_family_eq ℂ n d 1 1 _).1] at a
  set ζ := subst g.val η + ∑ i, ∑ j, Y i j • (X j * pderiv i (subst g.val (Φ t₀)))
  set G := subst g.val (Φ t₀)
  set H := subst (1 + (t - t₀) • Y) (subst g.val (Φ t))
  have p1 := ((sl n d).1 (H - G - (t - t₀) • ζ) ((t - t₀) • ζ) 0 0).2.1
  have p2 := ((sl n d).1 (H - G) (G - F) 0 0).2.1
  rw [sub_add_cancel, ((sl n d).1 ζ 0 (t - t₀) 0).2.2] at p1
  rw [sub_add_sub_cancel] at p2
  nlinarith [norm_nonneg (t - t₀)]

theorem from_avg (sl : coefficient_height_control) (predicate_pullback_morphism : perturbation_derivative_bound) (pointwise_subset_of_family_eq : subst_properties) (sf : subst_analytic_limit_properties) (F : hermitian_complex_structure n) (hd : 3 ≤ d) (hF : periodicity_data d F)
    (pr : ∀ (Φ : ℕ → hermitian_complex_structure n) (g : ℕ → GL (Fin n) ℂ) (F G : hermitian_complex_structure n), nondegenerate_polynomial F → nondegenerate_polynomial G → limit_of_homogeneous_family d atTop Φ F →
      limit_of_homogeneous_family d atTop (fun k => subst (g k).val (Φ k)) G → ∃ g₀ : GL (Fin n) ℂ, G = subst g₀.val F)
    {r : ℕ} {c : ℝ} {θ : hermitian_complex_structure n → hermitian_complex_structure n →ₗ[ℂ] EuclideanSpace ℂ (Fin r × Fin r)} (hm : theta_structure_extended d r c θ) {δ₁ C₁ : ℝ} (δ0 : 0 < δ₁) (C0 : 0 ≤ C₁)
    (li : ∀ G ξ : hermitian_complex_structure n, G.IsHomogeneous d → size (G - F) < δ₁ → ξ.IsHomogeneous d →
      ∃ Y : Matrix (Fin n) (Fin n) ℂ, size (ξ + ∑ i, ∑ j, Y i j • (X j * pderiv i G)) ≤ C₁ * ‖θ G ξ‖) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (Φ : ℂ → hermitian_complex_structure n) (a : ℂ) (ρ : ℝ) (g : GL (Fin n) ℂ),
      (∀ α, DifferentiableOn ℂ (fun s => (Φ s).coeff α) (Metric.ball 0 1)) → (∀ s ∈ Metric.ball (0 : ℂ) 1, periodicity_data d (Φ s)) → ‖a‖ < 1 →
      size (subst g.val (Φ 0) - F) ≤ ρ → ρ + C * L ‖a‖ < δ → ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ a) - F) ≤ ρ + C * L ‖a‖ := by
  obtain ⟨δ₂, extended_derivation_on, ε, -, op⟩ := predicate_pullback_morphism n d F (by omega) hF
  have K0 : 0 ≤ C₁ * √(2 / c) := mul_nonneg C0 (Real.sqrt_nonneg _)
  refine ⟨min δ₁ δ₂, lt_min δ0 extended_derivation_on, C₁ * √(2 / c) + 1, by linarith, fun Φ a ρ g h1 h2 a1 s0 lt => ?_⟩
  set C := C₁ * √(2 / c) + 1 with hC
  have a0 := norm_nonneg a
  have nm : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * a‖ = x * ‖a‖ := fun x h => by rw [norm_mul, Complex.norm_of_nonneg h]
  have le : ∀ x : ℝ, x ≤ 1 → x * ‖a‖ ≤ ‖a‖ := fun x h => mul_le_of_le_one_left a0 h
  have trace_ball : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → (x : ℂ) * a ∈ Metric.ball (0 : ℂ) 1 := fun x h k =>
    mem_ball_zero_iff.2 ((nm x h).trans_lt ((le x k).trans_lt a1))
  have sum_is_type_fn : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ρ + C * L (x * ‖a‖) ≤ ρ + C * L ‖a‖ := fun x h k =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (L_monotone (mul_nonneg h a0) (le x k) a1) (by linarith))
  have bound_card_product_function_space : Continuous fun x : ℝ => (x : ℂ) * a := Complex.continuous_ofReal.mul continuous_const
  have hs : ∀ (g' : GL (Fin n) ℂ) {P : hermitian_complex_structure n}, P.IsHomogeneous d → (subst g'.val P).IsHomogeneous d := fun g' P h => (pointwise_subset_of_family_eq ℂ n d _ 1 P).2.2.1 h
  have key : (1 : ℝ) ∈ {x : ℝ | ∃ g' : GL (Fin n) ℂ, size (subst g'.val (Φ (x * a)) - F) ≤ ρ + C * L (x * ‖a‖)} := by
    refine IsClosed.mem_of_ge_of_forall_exists_gt (a := 0) (IsSeqClosed.isClosed fun x y hx hy => ?_) ⟨g, by simpa [L] using s0⟩ zero_le_one ?_
    · have my : y ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hy (.of_forall fun k => (hx k).2)
      refine ⟨?_, my⟩
      choose γ hγ using fun k => (hx k).1
      have hh := fun k => hs (γ k) (h2 _ (trace_ball _ (hx k).2.1 (hx k).2.2)).1
      obtain ⟨G, φ, m, identity_germ⟩ := bounded_homogeneous_subsequence_converges sl (fun k => subst (γ k).val (Φ (x k * a))) hh (ρ + C * L ‖a‖ + size F) fun k => by
        have := ((sl n d).1 (subst (γ k).val (Φ (x k * a)) - F) F 0 0).2.1
        rw [sub_add_cancel] at this
        linarith [hγ k, sum_is_type_fn _ (hx k).2.1 (hx k).2.2]
      have hy' := hy.comp m.tendsto_atTop
      have z := ((sl n d).2.2.1 ℕ atTop _ G identity_germ.1 identity_germ.2.1).1 identity_germ
      have sum_type_cardinality_bound := (((L_continuous_at (mul_nonneg my.1 a0) ((le y my.2).trans_lt a1)).tendsto.comp (hy'.mul_const ‖a‖)).const_mul C).const_add ρ
      have sc_from_growth : size (G - F) ≤ ρ + C * L (y * ‖a‖) := by
        have := ge_of_tendsto' (z.add sum_type_cardinality_bound) fun k => (triangular_map sl G _ F).trans (add_le_add le_rfl (hγ (φ k)))
        rwa [zero_add] at this
      have constraint_function := (op (G - F) (identity_germ.1.sub hF.1) ((sc_from_growth.trans (sum_is_type_fn y my.1 my.2)).trans_lt (lt.trans_le (min_le_right _ _)))).1
      rw [add_sub_cancel] at constraint_function
      have h_approx_bound_5 := ((sl n d).2.2.2 Φ _ (flat_exists_with_properties h1 h2 (trace_ball y my.1 my.2))).1
      have ty := (bound_card_product_function_space.tendsto y).comp hy'
      obtain ⟨g₀, e⟩ := pr (fun k => Φ (x (φ k) * a)) (fun k => γ (φ k)) _ G (h2 _ (trace_ball y my.1 my.2)).2 constraint_function.2
        ⟨h_approx_bound_5.1, ty.eventually h_approx_bound_5.2.1, fun α => (h_approx_bound_5.2.2 α).comp ty⟩ identity_germ
      exact ⟨g₀, e ▸ sc_from_growth⟩
    · rintro x ⟨⟨γ, hγ⟩, x0, x1⟩
      have b := trace_ball x x0 x1.le
      have h_char_coeff_range_2 := flat_exists_with_properties h1 h2 b
      obtain ⟨-, ⟨η', -, v⟩, hη⟩ := (sl n d).2.2.2 Φ _ h_char_coeff_range_2
      have v := v.self_of_nhds
      set η := η' (x * a)
      have h3 := (hη η v).1
      obtain ⟨Y, hY⟩ := li _ _ (hs γ (h2 _ b).1) ((hγ.trans (sum_is_type_fn x x0 x1.le)).trans_lt (lt.trans_le (min_le_left _ _))) (hs γ h3)
      have term_inv : ‖θ (subst γ.val (Φ (x * a))) (subst γ.val η)‖ = ‖θ (Φ (x * a)) η‖ := by
        rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hm.invariant _ η η γ (h2 _ b) h3 h3, ← norm_eq_sqrt_re_inner]
      have u0 : 0 ≤ x * ‖a‖ := mul_nonneg x0 a0
      have u1 : x * ‖a‖ < 1 := (le x x1.le).trans_lt a1
      have kronecker_delta_index : 0 < 1 - (x * ‖a‖) ^ 2 := by nlinarith
      have sc : ‖θ (Φ (x * a)) η‖ ≤ √(2 / c) / (1 - (x * ‖a‖) ^ 2) := by
        have := hm.differentiable_function_lipschitz_bound Φ η 0 _ 1 h1 h2 b v
        rw [sub_zero, nm x x0, one_pow, mul_one, le_div_iff₀ (pow_pos kronecker_delta_index 2)] at this
        rw [le_div_iff₀ kronecker_delta_index]
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ hm.pos, mul_pow]
        linarith
      obtain ⟨y, ⟨γ', hy⟩, image_of_X_in_quotient, parameter_y_at_least_one⟩ := ((((bound_card_product_function_space.tendsto x).eventually (move sl pointwise_subset_of_family_eq sf γ Y h_char_coeff_range_2 v F)).filter_mono
        (nhdsWithin_le_nhds (s := Set.Ioi x))).and (Ioc_mem_nhdsGT x1)).exists
      refine ⟨y, ⟨γ', hy.trans ?_⟩, image_of_X_in_quotient, parameter_y_at_least_one⟩
      rw [← sub_mul, ← Complex.ofReal_sub, nm _ (by linarith), sub_mul]
      have matrix_of_pair_index : x * ‖a‖ ≤ y * ‖a‖ := mul_le_mul_of_nonneg_right image_of_X_in_quotient.le a0
      have field_extension_valuation_closure := mul_le_mul_of_nonneg_left (L_lower_bound_tangent u0 matrix_of_pair_index ((le y parameter_y_at_least_one).trans_lt a1)) (by linarith : 0 ≤ C)
      rw [term_inv] at hY
      have existence_of_t_and_pi : (1 : ℝ) ≤ 1 / (1 - (x * ‖a‖) ^ 2) := by rw [le_div_iff₀ kronecker_delta_index]; nlinarith
      have ev_negation_identity := mul_le_mul_of_nonneg_left (add_le_add (hY.trans (mul_le_mul_of_nonneg_left sc C0)) existence_of_t_and_pi) (sub_nonneg.2 matrix_of_pair_index)
      have existence_of_z_v_t_pi : (y * ‖a‖ - x * ‖a‖) * (C₁ * (√(2 / c) / (1 - (x * ‖a‖) ^ 2)) + 1 / (1 - (x * ‖a‖) ^ 2)) =
          C * ((y * ‖a‖ - x * ‖a‖) / (1 - (x * ‖a‖) ^ 2)) := by rw [hC]; ring
      rw [mul_add C] at field_extension_valuation_closure
      linarith
  simpa using key

end valuation_subring_integrality_5

theorem main_theorem_assembly_fock_space_operator_algebra : coefficient_height_control → perturbation_derivative_bound → subst_properties → subst_analytic_limit_properties → system_compactness_condition → Lift → height_bounds_and_homogenization → analytic_continuation_bound_fock_space_operator_algebra := by
  intro sl predicate_pullback_morphism pointwise_subset_of_family_eq sf pr li hm n d F hd hF
  obtain ⟨r, c, θ, h⟩ := hm n d (by omega)
  obtain ⟨δ₁, δ0, C₁, C0, l⟩ := li n d r c θ F (by omega) h.toadmissible_form_structure hF
  obtain ⟨δ, a, C, b, k⟩ := valuation_subring_integrality_5.from_avg sl predicate_pullback_morphism pointwise_subset_of_family_eq sf F hd hF (fun Φ g F G => pr n d Φ g F G hd) h δ0 C0 l
  exact ⟨δ, a, C, b, fun Φ a ρ g hΦ => k Φ a ρ g hΦ.1 hΦ.2⟩

end derivation_frame_existence.spectral_sl2_analytic
