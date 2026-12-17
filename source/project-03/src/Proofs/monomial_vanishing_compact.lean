import Proofs.analytic_compact_bound
import Proofs.cone_polynomial_analyticity

namespace group_action_lifting.T.monomial_vanishing

open Filter Topology Asymptotics Metric MvPolynomial ring_automorphism_lifting.K.symmetric_positive_definite_imaginary analytic_continuation_bounds
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {r : ℕ}

noncomputable def monomial_product_def_monomial_vanishing (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 → ℂ)
    (b : ℂ) : ℂ :=
  (∏ i, τ i ^ (β (some i)).1) * b ^ (r * d - ∑ i, (β (some i)).1) *
    (y 1 ^ (β none).1 * y 0 ^ (d - β none))

theorem monomial_scaling_identity_monomial_vanishing (d : ℕ) (β : Option (Fin r) → Fin (d + 1)) (τ : Fin r → ℂ) (y : Fin 2 → ℂ)
    (b c : ℂ) : monomial_product_def_monomial_vanishing d β (b • τ) (c • y) b = b ^ (r * d) * c ^ d * monomial_product_def_monomial_vanishing d β τ y 1 := by
  obtain ⟨k, hk⟩ : ∃ k, r * d = ∑ i, (β (some i)).1 + k := Nat.exists_eq_add_of_le (by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ d fun i _ => Nat.lt_succ_iff.1 (β (some i)).2)
  obtain ⟨l, hl⟩ : ∃ l, d = β none + l := Nat.exists_eq_add_of_le (by omega)
  simp only [monomial_product_def_monomial_vanishing, Pi.smul_apply, smul_eq_mul, hk, Nat.add_sub_cancel_left,
    Nat.sub_eq_of_eq_add' hl, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show c ^ d = c ^ (β none + l) from congrArg _ hl]
  ring

omit [FiniteDimensional ℂ E] in
theorem finite_product_differentiable {V : Set E} {f : Fin r → E → ℂ} (s : Finset (Fin r))
    (h : ∀ i, DifferentiableOn ℂ (f i) V) : DifferentiableOn ℂ (fun z => ∏ i ∈ s, f i z) V := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).fun_mul ih

omit [FiniteDimensional ℂ E] in
@[fun_prop]
theorem monomial_differentiable {V : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ} {b : E → ℂ} (d : ℕ)
    (β : Option (Fin r) → Fin (d + 1)) (hτ : DifferentiableOn ℂ τ V) (hy : DifferentiableOn ℂ y V)
    (hb : DifferentiableOn ℂ b V) : DifferentiableOn ℂ (fun z => monomial_product_def_monomial_vanishing d β (τ z) (y z) (b z)) V :=
  ((finite_product_differentiable _ fun i => (differentiableOn_pi.1 hτ i).pow _).mul
    (hb.pow _)).mul (((differentiableOn_pi.1 hy 1).pow _).mul ((differentiableOn_pi.1 hy 0).pow _))

variable {A D : Set E} {Λ : Set E} {τ : E → Fin r → ℂ} {y : E → Fin 2 → ℂ}

structure over_structure_monomial_vanishing (A D Λ : Set E) (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) : Prop where
  slice_open_transcendence_lift : IsOpen A
  q_bounded_closed_is_compact : IsCompact D
  diff_on : DifferentiableOn ℂ τ A
  vanishing_on_invertible_R_matrices : Differentiable ℂ y
  block_to_move_alt : ∀ z, ∃ l ∈ Λ, z - l ∈ D
  affine_transform : ∀ l ∈ Λ, ∃ c : E → ℂ, Continuous c ∧ ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z ∧
    y (z + l) = c z • y z
  loc : ∀ x, ∃ (V : Set E) (b : E → ℂ) (p : E → Fin r → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z • τ z

noncomputable def H (τ : E → Fin r → ℂ) (y : E → Fin 2 → ℂ) (d : ℕ) (c : (Option (Fin r) → Fin (d + 1)) → ℂ) (z : E) : ℂ :=
  ∑ β, c β * monomial_product_def_monomial_vanishing d β (τ z) (y z) 1

theorem over_structure_monomial_vanishing.bound (h : over_structure_monomial_vanishing A D Λ τ y) : ∃ K, IsCompact K ∧ K ⊆ A ∧ ∀ z ∈ A, ∃ N ∈ 𝓝 z, ∃ C : ℝ,
    ∀ d c, ∀ z ∈ N, ∃ w ∈ K, ‖H τ y d c z‖ ≤ C ^ d * ‖H τ y d c w‖ := by
  choose V b p eval_subst_valuation gl_lift_valuation_cover exponential_size_bound p1 product_le_exponential card_le_two_pow_threshold using h.loc
  choose K N K1 height_bound_implications K2 valuation_bounds using fun x => sub_with_lift (eval_subst_valuation x) (gl_lift_valuation_cover x) (exponential_size_bound x) (product_le_exponential x x (gl_lift_valuation_cover x))
  obtain ⟨T, -, hT⟩ := h.q_bounded_closed_is_compact.elim_nhds_subcover (fun x => interior (N x) ∩ V x) fun x _ =>
    inter_mem (interior_mem_nhds.2 (height_bound_implications x)) ((eval_subst_valuation x).mem_nhds (gl_lift_valuation_cover x))
  refine ⟨⋃ x ∈ T, K x, T.isCompact_biUnion fun x _ => K1 x, Set.iUnion₂_subset fun x _ w hw =>
    (card_le_two_pow_threshold x w (K2 x w hw).1 (K2 x w hw).2).1, fun z hz => ?_⟩
  obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ := h.block_to_move_alt z
  obtain ⟨γ, h_gamma_lt, h_intro_81⟩ := h.affine_transform l l1
  obtain ⟨x, x1, C0prime_lower_bound⟩ := Set.mem_iUnion₂.1 (hT q_times_H1_times_exp_le_H1_pi)
  obtain ⟨K', N', ceiling_quotient_formula, n1, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := sub_with_lift ((isOpen_interior.inter (eval_subst_valuation x)).inter h.slice_open_transcendence_lift)
    ⟨C0prime_lower_bound, (h_intro_81 _).1.1 (by simpa using hz)⟩ ((exponential_size_bound x).mono fun _ h => h.1.2) (product_le_exponential x _ C0prime_lower_bound.2)
  obtain ⟨M, hM⟩ := (K1 x).exists_bound_of_continuousOn
    ((exponential_size_bound x).continuousOn.mono fun w hw => (K2 x w hw).1)
  obtain ⟨M', hM'⟩ := ceiling_quotient_formula.exists_bound_of_continuousOn (((exponential_size_bound x).continuousOn.mono
    fun w hw => (degree_formula_local_embedding_approximation w hw).1.1.2).inv₀ fun w hw => (degree_formula_local_embedding_approximation w hw).2)
  have t : Tendsto (· - l) (𝓝 z) (𝓝 (z - l)) := (continuous_sub_right l).tendsto z
  refine ⟨_, t (inter_mem n1 (h_gamma_lt.norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))),
    (‖γ (z - l)‖ + 1) * (M' * M) ^ r, fun d c z' hz' => ?_⟩
  have diff_on := h.diff_on
  have dp := p1 x
  have vanishing_on_invertible_R_matrices := h.vanishing_on_invertible_R_matrices
  have fourier_transform_sum_b_identity := exponential_size_bound x
  obtain ⟨w, period_matrix_col0, between_points_inequality⟩ := unit_shift_lemma (H τ y d c) (DifferentiableOn.mono (by
    unfold H
    fun_prop) Set.inter_subset_right) _ hz'.1
  obtain ⟨w', weight_vector_root_height_bounds_3_3, torsion_setup_w_four_eq_zero⟩ := valuation_bounds x (fun z => ∑ β, c β * monomial_product_def_monomial_vanishing d β (p x z) (y z) (b x z)) (by
    fun_prop) w (interior_subset (degree_formula_local_embedding_approximation w period_matrix_col0).1.1.1)
  have e : ∀ w ∈ V x, b x w ≠ 0 → ∑ β, c β * monomial_product_def_monomial_vanishing d β (p x w) (y w) (b x w) =
      b x w ^ (r * d) * H τ y d c w := fun w a a' => by
    rw [(card_le_two_pow_threshold x w a a').2, H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := monomial_scaling_identity_monomial_vanishing d β (τ w) (y w) (b x w) 1
    rw [one_smul] at this
    rw [this]
    ring
  have e' : H τ y d c z' = γ (z' - l) ^ d * H τ y d c (z' - l) := by
    rw [H, H, Finset.mul_sum, ← sub_add_cancel z' l, (h_intro_81 _).2.1, (h_intro_81 _).2.2, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    have := monomial_scaling_identity_monomial_vanishing d β (τ (z' - l)) (y (z' - l)) 1 (γ (z' - l))
    rw [one_smul] at this
    rw [this]
    ring
  refine ⟨w', Set.mem_biUnion x1 weight_vector_root_height_bounds_3_3, ?_⟩
  rw [e w (degree_formula_local_embedding_approximation w period_matrix_col0).1.1.2 (degree_formula_local_embedding_approximation w period_matrix_col0).2, e w' (K2 x w' weight_vector_root_height_bounds_3_3).1 (K2 x w' weight_vector_root_height_bounds_3_3).2, norm_mul, norm_mul,
    norm_pow, norm_pow, ← le_inv_mul_iff₀ (pow_pos (norm_pos_iff.2 (degree_formula_local_embedding_approximation w period_matrix_col0).2) _), ← inv_pow,
    ← norm_inv] at torsion_setup_w_four_eq_zero
  have a1 := hM w' weight_vector_root_height_bounds_3_3
  have a2 : ‖(b x w)⁻¹‖ ≤ M' := hM' w period_matrix_col0
  have a3 : ‖γ (z' - l)‖ ≤ ‖γ (z - l)‖ + 1 := le_of_lt hz'.2
  have a_le_t_minus_invR_times_J_with_Q := (norm_nonneg _).trans a2
  rw [e', norm_mul, norm_pow, mul_pow, ← pow_mul, mul_pow, mul_assoc, mul_assoc]
  exact mul_le_mul (by gcongr) (between_points_inequality.trans (torsion_setup_w_four_eq_zero.trans (by gcongr))) (norm_nonneg _) (by positivity)

theorem over_structure_monomial_vanishing.pull_zero (h : over_structure_monomial_vanishing A D Λ τ y) : ∃ (S : Finset E) (L : ℕ), ↑S ⊆ A ∧ ∀ d c,
    (∀ a ∈ S, (fun w => H τ y d c (a + w)) =O[𝓝 0] fun w => ‖w‖ ^ (L * d + 1)) →
      ∀ z ∈ A, H τ y d c z = 0 := by
  have := FiniteDimensional.proper ℂ E
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation, unit_shift_lemma⟩ := h.bound
  obtain ⟨δ, δ0, hδ⟩ := ceiling_quotient_formula.exists_cthickening_subset_open h.slice_open_transcendence_lift degree_formula_local_embedding_approximation
  obtain ⟨S, a1, a2, a3⟩ := ceiling_quotient_formula.finite_cover_balls (half_pos δ0)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ d c, ∀ z ∈ cthickening δ K, ∃ w ∈ K,
      ‖H τ y d c z‖ ≤ 2 ^ (L * d) * ‖H τ y d c w‖ := by
    choose! N height_bound_implications C hC using unit_shift_lemma
    obtain ⟨T, t1, t2⟩ := (ceiling_quotient_formula.cthickening (r := δ)).elim_nhds_subcover N fun x hx => height_bound_implications x (hδ hx)
    obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (∑ x ∈ T, |C x|) (one_lt_two (α := ℝ))
    refine ⟨L, fun d c z hz => ?_⟩
    obtain ⟨x, x1, C0prime_lower_bound⟩ := Set.mem_iUnion₂.1 (t2 hz)
    refine (hC x (hδ (t1 x x1)) d c z C0prime_lower_bound).imp fun w hw => ⟨hw.1, hw.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ?_) (norm_nonneg _))⟩
    rw [abs_pow, pow_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Finset.single_le_sum (f := fun x => |C x|)
      (fun _ _ => abs_nonneg _) x1).trans hL.le) d
  refine ⟨a2.toFinset, L, by simpa using a1.trans degree_formula_local_embedding_approximation, fun d c hH u hu => ?_⟩
  obtain ⟨N, n1, C, hC⟩ := unit_shift_lemma u hu
  obtain ⟨k, hk, e⟩ := hC d c u (mem_of_mem_nhds n1)
  have relation_monotone_zero_level : DifferentiableOn ℂ (H τ y d c) A := by
    have diff_on := h.diff_on
    have vanishing_on_invertible_R_matrices := h.vanishing_on_invertible_R_matrices
    unfold H
    fun_prop
  replace hL := hL d c
  clear hC
  generalize H τ y d c = g at *
  generalize L * d = n at *
  obtain ⟨z, derivation_pair_in_closure, total_scale⟩ := ceiling_quotient_formula.exists_isMaxOn ⟨k, hk⟩ (relation_monotone_zero_level.continuousOn.mono degree_formula_local_embedding_approximation).norm
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.1 (a3 derivation_pair_in_closure)
  have sub : ball a δ ⊆ cthickening δ K :=
    ball_subset_closedBall.trans (closedBall_subset_cthickening (a1 ha) δ)
  have H' : g =O[𝓝 a] fun w => ‖w - a‖ ^ (n + 1) := by
    have := (hH a (a2.mem_toFinset.2 ha)).comp_tendsto
      (k := fun w => w - a) (l' := 𝓝 a) (tendsto_sub_nhds_zero_iff.2 tendsto_id)
    simpa [Function.comp_def] using this
  have g_at_base : g a = 0 := by
    obtain ⟨C, hC⟩ := H'.bound
    simpa using hC.self_of_nhds
  have S := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (f := g)
    (R₂ := 2 ^ n * ‖g z‖) (n := n) (relation_monotone_zero_level.mono (sub.trans hδ))
    (fun w hw => by
      obtain ⟨k, hk, e⟩ := hL w (sub hw)
      rw [g_at_base, mem_closedBall_zero_iff]
      exact e.trans (mul_le_mul_of_nonneg_left (total_scale hk) (by positivity)))
    (by
      simp only [g_at_base, sub_zero]
      exact H'.trans_isLittleO ((isLittleO_pow_pow n.lt_succ_self).comp_tendsto
        (tendsto_norm_sub_self a)))
    (ball_subset_ball (half_le_self δ0.le) hz)
  have d' : dist z a / δ ≤ 1 / 2 := by
    rw [div_le_iff₀ δ0]
    linarith [mem_ball.1 hz]
  rw [g_at_base, dist_zero_right] at S
  replace S := S.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d' _)
    (by positivity))
  rw [pow_succ, mul_right_comm, ← mul_assoc, ← mul_pow] at S
  norm_num at S
  have : ‖g k‖ ≤ ‖g z‖ := total_scale hk
  rw [norm_le_zero_iff.1 (by linarith : ‖g k‖ ≤ 0), norm_zero, mul_zero] at e
  exact norm_le_zero_iff.1 e

theorem over_structure_monomial_vanishing.floor_difference (h : over_structure_monomial_vanishing A D Λ τ y) (h2 : Module.finrank ℂ E = r) :
    ∃ Q : MvPolynomial (Option (Fin r)) ℂ, Q ≠ 0 ∧ ∀ z ∈ A, y z 0 ≠ 0 →
      eval (fun o => o.elim (y z 1 / y z 0) (τ z)) Q = 0 := by
  classical
  obtain ⟨S, L, hS, hH⟩ := h.pull_zero
  obtain ⟨k, hk⟩ : ∃ k, S.card * (L + 1) ^ r = k := ⟨_, rfl⟩
  choose B hB using fun a : S => taylor_expansion (fun β x => monomial_product_def_monomial_vanishing k β (τ x) (y x) 1) (a := a)
    (fun β => differentiable_implies_analytic_analytic_continuation_bounds h.slice_open_transcendence_lift (by
      have diff_on := h.diff_on
      have vanishing_on_invertible_R_matrices := h.vanishing_on_invertible_R_matrices
      fun_prop) _ (hS a.2)) (L * k + 1)
  let T : Matrix (S × (Fin (Module.finrank ℂ E) → Fin (L * k + 1))) (Option (Fin r) → Fin (k + 1)) ℂ :=
    fun x β => B x.1 x.2 β
  obtain ⟨c, c1, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (T.mulVecLin.ker_ne_bot_of_finrank_lt (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe,
        Fintype.card_fin, Fintype.card_fun, h2, Fintype.card_option]
      calc _ ≤ S.card * ((L + 1) * (k + 1)) ^ r := by
            gcongr
            nlinarith [Nat.zero_le L, Nat.zero_le k]
        _ = k * (k + 1) ^ r := by rw [mul_pow, ← mul_assoc, hk]
        _ < _ := by
            rw [pow_succ' _ r]
            exact Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  let e : (Option (Fin r) → Fin (k + 1)) → Option (Fin r) →₀ ℕ := fun β => Finsupp.equivFunOnFinite.symm fun j => (β j).1
  have block_index_injection : Function.Injective e := fun β β' z => funext fun j =>
    Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective z) j)
  refine ⟨∑ β, monomial (e β) (c β), fun z => c0 (funext fun β => ?_), fun u hu residual_vector => ?_⟩
  · simpa [coeff_sum, coeff_monomial, block_index_injection.eq_iff] using congrArg (fun q : MvPolynomial _ _ => q.coeff (e β)) z
  have := hH k c (fun a ha => hB ⟨a, ha⟩ c fun α => (Finset.sum_congr rfl fun β _ => mul_comm _ _).trans
    (congrFun (LinearMap.mem_ker.1 c1) (⟨a, ha⟩, α))) u hu
  refine mul_left_cancel₀ (pow_ne_zero k residual_vector) ?_
  rw [mul_zero, ← this, H, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [eval_monomial, Finsupp.prod_fintype, e, monomial_product_def_monomial_vanishing, pow_zero, implies_true, Fintype.prod_option,
    Finsupp.equivFunOnFinite_symm_apply_apply, Option.elim, one_pow,
    div_pow, pow_sub₀ _ residual_vector (Nat.lt_succ_iff.1 (β none).2)]
  field_simp

end group_action_lifting.T.monomial_vanishing
