import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace main_result_201

open scoped Topology

lemma eval_eval_expansion_bivariate_eval_implicit_function (p : ℂ[X][X]) {N : ℕ} (hN : p.natDegree < N) (x y : ℂ) :
    p.evalEval x y = ∑ i ∈ Finset.range N, (p.coeff i).eval x * y ^ i := by
  rw [Polynomial.evalEval, eval_eq_sum_range' hN, eval_finsetSum]
  simp

lemma evalEval_map_eval (p : ℂ[X][X]) (x y : ℂ) :
    p.evalEval x y = (p.map (evalRingHom x)).eval y := by
  rw [eval_map, eval₂_evalRingHom]

lemma eval_eval_smooth (p : ℂ[X][X]) (n : WithTop ℕ∞) :
    ContDiff ℂ n (fun v : ℂ × ℂ => p.evalEval v.1 v.2) := by
  have e : (fun v : ℂ × ℂ => p.evalEval v.1 v.2) =
      fun v => ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).eval v.1 * v.2 ^ i := by
    funext v
    exact eval_eval_expansion_bivariate_eval_implicit_function p (Nat.lt_succ_self _) v.1 v.2
  rw [e]
  refine ContDiff.sum fun i _ => ?_
  have hc : ContDiff ℂ n fun x : ℂ => (p.coeff i).eval x := by
    simpa [coe_aeval_eq_eval] using Polynomial.contDiff_aeval (𝕜 := ℂ) (p.coeff i) n
  exact (hc.comp contDiff_fst).mul (contDiff_snd.pow i)

lemma eval_eval_has_deriv_second_var (p : ℂ[X][X]) (x y : ℂ) :
    HasDerivAt (fun T => p.evalEval x T) ((derivative p).evalEval x y) y := by
  simp_rw [evalEval_map_eval, ← derivative_map]
  exact (p.map (evalRingHom x)).hasDerivAt y

lemma eval_eval_has_deriv_first_var (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (x y : ℂ) :
    HasDerivAt (fun z => Φ.evalEval z y) (Ψ.evalEval x y) x := by
  have h_size_comp : Φ.natDegree < Φ.natDegree + 1 := Nat.lt_succ_self _
  have h_degree_bound_4 : Ψ.natDegree < Φ.natDegree + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.2 fun m hm => ?_)
    rw [hΨ, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hm), derivative_zero]
  have key : eval (C y) Ψ = derivative (eval (C y) Φ) := by
    rw [eval_eq_sum_range' h_degree_bound_4, eval_eq_sum_range' h_size_comp, derivative_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hΨ, ← C_pow, derivative_mul, derivative_C, mul_zero, add_zero]
  show HasDerivAt (fun z => eval z (eval (C y) Φ)) (eval x (eval (C y) Ψ)) x
  rw [key]
  exact (eval (C y) Φ).hasDerivAt x

lemma fderiv_eval_eval_bivariate (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i))
    (z T a b : ℂ) :
    fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) (a, b) =
      a * Ψ.evalEval z T + b * (derivative Φ).evalEval z T := by
  set L := fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T)
  have hF : HasFDerivAt (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) L (z, T) :=
    ((eval_eval_smooth Φ 1).differentiable one_ne_zero _).hasFDerivAt
  have h1 : L (1, 0) = Ψ.evalEval z T := by
    have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk (hasDerivAt_const z T))
    exact this.unique (eval_eval_has_deriv_first_var Φ Ψ hΨ z T)
  have h2 : L (0, 1) = (derivative Φ).evalEval z T := by
    have := hF.comp_hasDerivAt T ((hasDerivAt_const T z).prodMk (hasDerivAt_id' T))
    exact this.unique (eval_eval_has_deriv_second_var Φ z T)
  have e : ((a, b) : ℂ × ℂ) = a • ((1 : ℂ), (0 : ℂ)) + b • ((0 : ℂ), (1 : ℂ)) := by simp
  rw [e, map_add, map_smul, map_smul, h1, h2, smul_eq_mul, smul_eq_mul]

lemma fderiv_inr_invertible (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z T : ℂ)
    (hb : (derivative Φ).evalEval z T ≠ 0) :
    (fderiv ℂ (fun v : ℂ × ℂ => Φ.evalEval v.1 v.2) (z, T) ∘L
      ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
  refine ⟨ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hb), ?_⟩
  refine ContinuousLinearMap.ext_ring ?_
  simp [fderiv_eval_eval_bivariate Φ Ψ hΨ]

def good_function_structure_probabilistic_independence_bounds (Φ Ψ : ℂ[X][X]) (V : Set ℂ) (g : ℂ → ℂ) (z : ℂ) : Prop :=
  g z ∈ V ∧ Φ.evalEval z (g z) = 0 ∧ (∀ T ∈ V, Φ.evalEval z T = 0 → T = g z) ∧
    (derivative Φ).evalEval z (g z) ≠ 0 ∧ Ψ.evalEval z (g z) ≠ 0 ∧
      HasDerivAt g (-(Ψ.evalEval z (g z)) / (derivative Φ).evalEval z (g z)) z

lemma implicit_function_local_existence (Φ Ψ : ℂ[X][X]) (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (z₀ T₀ : ℂ)
    (h0 : Φ.evalEval z₀ T₀ = 0) (ha : (derivative Φ).evalEval z₀ T₀ ≠ 0)
    (hb : Ψ.evalEval z₀ T₀ ≠ 0) :
    ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧ z₀ ∈ U ∧ T₀ ∈ V ∧
      U ⊆ Metric.ball z₀ 1 ∧ Measurable g ∧ ∀ z ∈ U, good_function_structure_probabilistic_independence_bounds Φ Ψ V g z := by
  classical
  set f : ℂ × ℂ → ℂ := fun v => Φ.evalEval v.1 v.2 with h_def_f
  have cdf : ContDiffAt ℂ 1 f (z₀, T₀) := (eval_eval_smooth Φ 1).contDiffAt
  have sum_of_coefficients : (1 : WithTop ℕ∞) ≠ 0 := one_ne_zero
  have if₂ := fderiv_inr_invertible Φ Ψ hΨ z₀ T₀ ha
  set ψ := cdf.implicitFunction sum_of_coefficients if₂ with def_psi
  have hfu : f (z₀, T₀) = 0 := h0
  have weighted_finsupp_sum_def : ∀ᶠ x in 𝓝 z₀, f (x, ψ x) = 0 := by
    have := cdf.eventually_apply_implicitFunction sum_of_coefficients if₂
    rw [hfu] at this
    exact this
  have E2 : ∀ᶠ v in 𝓝 (z₀, T₀), f v = 0 ↔ ψ v.1 = v.2 := by
    have := cdf.eventually_apply_eq_iff_implicitFunction sum_of_coefficients if₂
    rw [hfu] at this
    exact this
  have h_cont_diff_9 : ContDiffAt ℂ 1 ψ z₀ := cdf.contDiffAt_implicitFunction sum_of_coefficients if₂
  have lie_adjugation_intertwining : ∀ᶠ x in 𝓝 z₀, ContDiffAt ℂ 1 ψ x := h_cont_diff_9.eventually (by simp)
  have hcont : Continuous f := (eval_eval_smooth Φ 1).continuous
  have hcont' : Continuous fun v : ℂ × ℂ => (derivative Φ).evalEval v.1 v.2 :=
    (eval_eval_smooth _ 1).continuous
  have h_continuous_eval : Continuous fun v : ℂ × ℂ => Ψ.evalEval v.1 v.2 :=
    (eval_eval_smooth _ 1).continuous
  have weight_decomposition_proximity : ∀ᶠ v in 𝓝 (z₀, T₀),
      (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧ Ψ.evalEval v.1 v.2 ≠ 0 :=
    (hcont'.continuousAt.eventually_ne ha).and (h_continuous_eval.continuousAt.eventually_ne hb)
  have psi_zero_eq : ψ z₀ = T₀ := cdf.implicitFunction_apply_self sum_of_coefficients if₂
  obtain ⟨U₁, V, hU₁, h_weight_prox, hV, h_nhds_prod_mem, hUV⟩ := mem_nhds_prod_iff'.1 (E2.and weight_decomposition_proximity)
  have valuation_integrality_spectral : ∀ᶠ x in 𝓝 z₀, ψ x ∈ V :=
    h_cont_diff_9.continuousAt.preimage_mem_nhds (by rw [psi_zero_eq]; exact hV.mem_nhds h_nhds_prod_mem)
  obtain ⟨t, ht, t_in_o, h_nhds_witness⟩ := mem_nhds_iff.1 (weighted_finsupp_sum_def.and (lie_adjugation_intertwining.and valuation_integrality_spectral))
  set U := t ∩ U₁ ∩ Metric.ball z₀ 1 with h_set_def_2
  have hUo : IsOpen U := (t_in_o.inter hU₁).inter Metric.isOpen_ball
  have h_open_condition : z₀ ∈ U := ⟨⟨h_nhds_witness, h_weight_prox⟩, Metric.mem_ball_self one_pos⟩
  have h_extension_6 : ContinuousOn ψ U := fun z hz =>
    (ht hz.1.1).2.1.continuousAt.continuousWithinAt
  refine ⟨U, V, U.piecewise ψ 0, hUo, hV, h_open_condition, h_nhds_prod_mem, Set.inter_subset_right,
    ContinuousOn.measurable_piecewise h_extension_6 continuousOn_const hUo.measurableSet, ?_⟩
  intro z hz
  have heq : U.piecewise ψ 0 =ᶠ[𝓝 z] ψ := by
    filter_upwards [hUo.mem_nhds hz] with x hx
    exact Set.piecewise_eq_of_mem _ _ _ hx
  have h_cond : U.piecewise ψ 0 z = ψ z := Set.piecewise_eq_of_mem _ _ _ hz
  obtain ⟨rational_in_zmultiples_implies_zero, hcd, hV'⟩ := ht hz.1.1
  have h_lift_preserves_pair := hUV (Set.mk_mem_prod hz.1.2 hV')
  simp only [Set.mem_ofPred_eq] at h_lift_preserves_pair
  refine ⟨h_cond ▸ hV', h_cond ▸ rational_in_zmultiples_implies_zero, ?_, h_cond ▸ h_lift_preserves_pair.2.1, h_cond ▸ h_lift_preserves_pair.2.2, ?_⟩
  · intro T hT valuation_subring_integral_2
    rw [h_cond]
    exact ((hUV (Set.mk_mem_prod hz.1.2 hT)).1.1 valuation_subring_integral_2).symm
  · rw [h_cond, heq.hasDerivAt_iff]
    have hd : HasDerivAt ψ (deriv ψ z) z :=
      (hcd.differentiableAt (by simp)).hasDerivAt
    have hk : HasDerivAt (fun x => f (x, ψ x))
        (Ψ.evalEval z (ψ z) + deriv ψ z * (derivative Φ).evalEval z (ψ z)) z := by
      have hF : HasFDerivAt f (fderiv ℂ f (z, ψ z)) (z, ψ z) :=
        ((eval_eval_smooth Φ 1).differentiable one_ne_zero _).hasFDerivAt
      have := hF.comp_hasDerivAt z ((hasDerivAt_id' z).prodMk hd)
      rw [h_def_f, fderiv_eval_eval_bivariate Φ Ψ hΨ, one_mul] at this
      exact this
    have transition_matrix_existence : HasDerivAt (fun x => f (x, ψ x)) 0 z := by
      refine (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [t_in_o.mem_nhds hz.1.1] with x hx
      exact (ht hx).1
    have hsum := hk.unique transition_matrix_existence
    have kernel_nonzero := h_lift_preserves_pair.2.1
    have : deriv ψ z = -Ψ.evalEval z (ψ z) / (derivative Φ).evalEval z (ψ z) := by
      field_simp
      linear_combination hsum
    rw [← this]
    exact hd

lemma count_scaled (Φ : ℂ[X][X]) (z : ℂ) (S : Set ℕ) (r : ℕ → ℂ) (hr : Set.InjOn r S)
    (bounded_integral_power_and_root : ∀ n ∈ S, Φ.evalEval z (r n) = 0 ∧ (derivative Φ).evalEval z (r n) ≠ 0) :
    ∑' _ : S, (1 : ℝ≥0∞) ≤ Φ.natDegree := by
  set P := Φ.map (evalRingHom z) with h_p_def_4
  have hmem : ∀ n : S, r n ∈ P.roots.toFinset := by
    intro n
    obtain ⟨h0, h1⟩ := bounded_integral_power_and_root n n.2
    have hP : P ≠ 0 := by
      intro hP
      apply h1
      rw [evalEval_map_eval, ← derivative_map, ← h_p_def_4, hP]
      simp
    rw [Multiset.mem_toFinset, mem_roots hP]
    show eval (r n) P = 0
    rw [h_p_def_4, ← evalEval_map_eval]
    exact h0
  have hinj : Function.Injective (fun n : S => (⟨r n, hmem n⟩ : P.roots.toFinset)) := by
    intro a b hab
    exact Subtype.ext (hr a.2 b.2 (congrArg Subtype.val hab))
  calc ∑' _ : S, (1 : ℝ≥0∞) ≤ ∑' _ : P.roots.toFinset, (1 : ℝ≥0∞) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj (fun _ : P.roots.toFinset => (1 : ℝ≥0∞))
    _ = P.roots.toFinset.card := by
        rw [Finset.tsum_subtype (f := fun _ => (1 : ℝ≥0∞))]
        simp
    _ ≤ Φ.natDegree := by
        exact_mod_cast (Multiset.toFinset_card_le _).trans ((card_roots' P).trans natDegree_map_le)

lemma floor_real_part_near_three_n {w : ℂ} {n : ℕ} (hw : ‖w - 3 * n‖ < 1) : ⌊w.re / 3 + 1 / 2⌋₊ = n := by
  have h := (Complex.abs_re_le_norm (w - 3 * n)).trans_lt hw
  have e : (w - 3 * (n : ℂ)).re = w.re - 3 * n := by simp
  rw [e, abs_lt] at h
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ n := n.cast_nonneg
  rw [Nat.floor_eq_iff (by linarith)]
  constructor <;> linarith

lemma norm_ratio_inverse_product (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) : ‖a / b‖ₑ ^ 2 * ‖-b / a‖ₑ ^ 2 = 1 := by
  have e : a / b * (-b / a) = -1 := by field_simp
  rw [← mul_pow, ← enorm_mul, e]
  simp

theorem h_vanishes_on_U (change_of_variables_partition : holomorphic_polynomial_eval) (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞)
    (hΨ : ∀ i, Ψ.coeff i = derivative (Φ.coeff i)) (hh : Measurable h) :
    ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      Φ.natDegree * ∫⁻ z, h z := by
  classical
  set C : Set (ℂ × ℂ) := {v | Φ.evalEval v.1 v.2 = 0 ∧ (derivative Φ).evalEval v.1 v.2 ≠ 0 ∧
    Ψ.evalEval v.1 v.2 ≠ 0} with hC
  have loc : ∀ v : ℂ × ℂ, ∃ U V : Set ℂ, ∃ g : ℂ → ℂ, IsOpen U ∧ IsOpen V ∧
      (v ∈ C → v.1 ∈ U ∧ v.2 ∈ V) ∧ U ⊆ Metric.ball v.1 1 ∧ Measurable g ∧
      ∀ z ∈ U, good_function_structure_probabilistic_independence_bounds Φ Ψ V g z := by
    intro v
    by_cases frame_derivative_formula : v ∈ C
    · obtain ⟨U, V, g, hU, hV, h1, h2, hb, hg, cone_satisfaction⟩ :=
        implicit_function_local_existence Φ Ψ hΨ v.1 v.2 frame_derivative_formula.1 frame_derivative_formula.2.1 frame_derivative_formula.2.2
      exact ⟨U, V, g, hU, hV, fun _ => ⟨h1, h2⟩, hb, hg, cone_satisfaction⟩
    · exact ⟨∅, ∅, 0, isOpen_empty, isOpen_empty, fun h => absurd h frame_derivative_formula,
        Set.empty_subset _, measurable_const, fun z hz => absurd hz (Set.notMem_empty z)⟩
  choose U V g hU hV hmem hball hgm cone_satisfaction using loc
  obtain ⟨t, -, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun v => U v ×ˢ V v) (s := C) fun v frame_derivative_formula =>
      mem_nhdsWithin_of_mem_nhds (((hU v).prod (hV v)).mem_nhds
        (Set.mk_mem_prod (hmem v frame_derivative_formula).1 (hmem v frame_derivative_formula).2))
  obtain ⟨e, he⟩ := Set.countable_iff_exists_subset_range.1 htc
  set Q : ℕ → Set (ℂ × ℂ) := fun n => U (e n) ×ˢ V (e n) with hQ
  have ideal_le_lies_over : ∀ n, IsOpen (Q n) := fun n => (hU _).prod (hV _)
  have v_in_qn : ∀ v ∈ C, ∃ n, v ∈ Q n := by
    intro v frame_derivative_formula
    obtain ⟨x, hx, hvx⟩ := Set.mem_iUnion₂.1 (hcov frame_derivative_formula)
    obtain ⟨n, rfl⟩ := he hx
    exact ⟨n, hvx⟩
  set A : ℕ → Set (ℂ × ℂ) := fun n => Q n \ ⋃ m ∈ Finset.range n, Q m with hA
  have h_key_result : ∀ n, MeasurableSet (A n) := fun n =>
    (ideal_le_lies_over n).measurableSet.diff (Finset.measurableSet_biUnion _ fun m _ => (ideal_le_lies_over m).measurableSet)
  have h_aeval_eq_15 : ∀ n, A n ⊆ Q n := fun n => Set.sdiff_subset
  have a_disjoint : ∀ v n m, v ∈ A n → v ∈ A m → n = m := by
    intro v n m hn hm
    by_contra kernel_nonzero
    rcases lt_or_gt_of_ne kernel_nonzero with hlt | hlt
    · exact hm.2 (Set.mem_iUnion₂.2 ⟨n, Finset.mem_range.2 hlt, hn.1⟩)
    · exact hn.2 (Set.mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hlt, hm.1⟩)
  have h_cover_exists : ∀ v ∈ C, ∃ n, v ∈ A n := by
    intro v frame_derivative_formula
    have hex := v_in_qn v frame_derivative_formula
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    exact fun m hm => Nat.find_min hex hm
  set d : ℕ → ℂ := fun n => (e n).1 - 3 * n with hd
  set W : ℕ → Set ℂ := fun n => (fun w => w + d n) ⁻¹' U (e n) with hW
  have h_is_open_w : ∀ n, IsOpen (W n) := fun n => (hU _).preimage (continuous_id.add continuous_const)
  set k : ℂ → ℕ := fun w => ⌊w.re / 3 + 1 / 2⌋₊ with hk
  have local_witness : ∀ n, ∀ w ∈ W n, k w = n := by
    intro n w hw
    apply floor_real_part_near_three_n
    have := hball (e n) hw
    rw [Metric.mem_ball, dist_eq_norm] at this
    convert this using 2
    simp only [d]
    ring
  have h_pairwise_disjoint : Pairwise (Function.onFun Disjoint W) := by
    intro n m hnm
    refine Set.disjoint_left.2 fun w hn hm => hnm ?_
    rw [← local_witness n w hn, local_witness m w hm]
  set G : ℂ → ℂ := fun w => g (e (k w)) (w + d (k w)) with hG
  set discriminant_product_parametric_polynomial_construction_3 := ⋃ n, W n with h_w_prime_times_w
  have h_deriv_eq : ∀ n, ∀ w ∈ W n, G =ᶠ[𝓝 w] fun x => g (e n) (x + d n) := by
    intro n w hw
    filter_upwards [(h_is_open_w n).mem_nhds hw] with x hx
    simp only [G, local_witness n x hx]
  have has_deriv_at_g : ∀ n, ∀ w ∈ W n, HasDerivAt G
      (-(Ψ.evalEval (w + d n) (g (e n) (w + d n))) /
        (derivative Φ).evalEval (w + d n) (g (e n) (w + d n))) w := by
    intro n w hw
    rw [(h_deriv_eq n w hw).hasDerivAt_iff]
    exact ((cone_satisfaction (e n) _ hw).2.2.2.2.2).comp_add_const w (d n)
  set B : ℕ → Set ℂ := fun n => {z | z ∈ U (e n) ∧ (z, g (e n) z) ∈ A n} with hB
  have b_le_approximation : ∀ n, MeasurableSet (B n) := fun n =>
    (hU _).measurableSet.inter ((h_key_result n).preimage (measurable_id.prodMk (hgm _)))
  set ρ : ℂ → ℂ → ℝ≥0∞ := fun z T => ‖(derivative Φ).evalEval z T / Ψ.evalEval z T‖ₑ ^ 2
    with h_rho_def_3
  set F : ℂ × ℕ → ℝ≥0∞ := fun p =>
    (B p.2).indicator (fun z => h z * ρ z (g (e p.2) z)) (p.1 + d p.2) with hF
  set H : ℂ → ℝ≥0∞ := fun w => F (w, k w) with hH
  have h_measurable_k : Measurable k := ((Complex.measurable_re.div_const 3).add_const _).nat_floor
  have hρ : Measurable fun p : ℂ × ℂ => ρ p.1 p.2 := by
    have c1 := (eval_eval_smooth (derivative Φ) 0).continuous.measurable
    have c2 := (eval_eval_smooth Ψ 0).continuous.measurable
    exact ((c1.div c2).enorm).pow_const 2
  have h_measurable_2 : Measurable F := by
    refine measurable_from_prod_countable_left fun n => ?_
    have h1 : Measurable ((B n).indicator (fun z => h z * ρ z (g (e n) z))) :=
      (hh.mul (hρ.comp (measurable_id.prodMk (hgm _)))).indicator (b_le_approximation n)
    have h2 := h1.comp (measurable_add_const (d n))
    exact h2
  have h_log_height_bound_9 : Measurable H := h_measurable_2.comp (measurable_id.prodMk h_measurable_k)
  have h_discriminant_open : IsOpen discriminant_product_parametric_polynomial_construction_3 := isOpen_iUnion h_is_open_w
  have h_diff_on_2 : DifferentiableOn ℂ G discriminant_product_parametric_polynomial_construction_3 := by
    intro w hw
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hw
    exact (has_deriv_at_g n w hn).differentiableAt.differentiableWithinAt
  have key := change_of_variables_partition discriminant_product_parametric_polynomial_construction_3 G H h_discriminant_open h_diff_on_2 h_log_height_bound_9
  have hleft : ∀ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
      Ψ.evalEval z T ≠ 0}, h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤
      ∑' w : {w | w ∈ discriminant_product_parametric_polynomial_construction_3 ∧ G w = T ∧ deriv G w ≠ 0}, H w := by
    intro T
    have generic_point_eq_2 : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, ∃ n, ((z : ℂ), T) ∈ A n := fun z => h_cover_exists _ z.2
    choose N hN using generic_point_eq_2
    have h_log_factorial_bound : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ W (N z) ∧ g (e (N z)) z = T ∧
          (z : ℂ) ∈ B (N z) := by
      intro z
      have hQ' := h_aeval_eq_15 _ (hN z)
      have hT : g (e (N z)) z = T := ((cone_satisfaction (e (N z)) z hQ'.1).2.2.1 T hQ'.2 z.2.1).symm
      refine ⟨by simpa [W] using hQ'.1, hT, hQ'.1, ?_⟩
      rw [hT]
      exact hN z
    have h_all_roots : ∀ z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0}, (z : ℂ) - d (N z) ∈ {w | w ∈ discriminant_product_parametric_polynomial_construction_3 ∧ G w = T ∧ deriv G w ≠ 0} := by
      intro z
      obtain ⟨hw, hT, -⟩ := h_log_factorial_bound z
      have hk' := local_witness _ _ hw
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      refine ⟨Set.mem_iUnion.2 ⟨_, hw⟩, ?_, ?_⟩
      · simp only [G, hk', hz', hT]
      · rw [(has_deriv_at_g _ _ hw).deriv, hz', hT]
        exact div_ne_zero (neg_ne_zero.2 z.2.2.2) z.2.2.1
    let ι : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧
        Ψ.evalEval z T ≠ 0} → {w | w ∈ discriminant_product_parametric_polynomial_construction_3 ∧ G w = T ∧ deriv G w ≠ 0} :=
      fun z => ⟨(z : ℂ) - d (N z), h_all_roots z⟩
    have hinj : Function.Injective ι := by
      intro derivation_pair_in_closure total_scale h12
      have hw : (derivation_pair_in_closure : ℂ) - d (N derivation_pair_in_closure) = (total_scale : ℂ) - d (N total_scale) := congrArg Subtype.val h12
      have hn : N derivation_pair_in_closure = N total_scale := by
        rw [← local_witness _ _ (h_log_factorial_bound derivation_pair_in_closure).1, ← local_witness _ _ (h_log_factorial_bound total_scale).1, hw]
      apply Subtype.ext
      rw [hn] at hw
      exact sub_left_injective hw
    have complex_sign_to_zmod2 : ∀ z, H (ι z) = h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 := by
      intro z
      obtain ⟨hw, hT, h_fiber_eq⟩ := h_log_factorial_bound z
      have hz' : (z : ℂ) - d (N z) + d (N z) = z := sub_add_cancel _ _
      simp only [ι, H, F, local_witness _ _ hw, hz']
      rw [Set.indicator_of_mem h_fiber_eq, hT]
    calc _ = ∑' z, H (ι z) := tsum_congr fun z => (complex_sign_to_zmod2 z).symm
      _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hinj (fun w => H w)
  have h_factorization_11 : ∀ z, ∑' n, (B n).indicator h z ≤ Φ.natDegree * h z := by
    intro z
    have e1 : ∀ n, (B n).indicator h z = {n | z ∈ B n}.indicator 1 n * h z := by
      intro n
      by_cases hz : z ∈ B n
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show n ∈ {n | z ∈ B n} from hz)]
        simp
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (show n ∉ {n | z ∈ B n} from hz), zero_mul]
    simp_rw [e1]
    rw [ENNReal.tsum_mul_right, ← tsum_subtype]
    gcongr
    refine count_scaled Φ z {n | z ∈ B n} (fun n => g (e n) z) ?_ ?_
    · intro n hn m hm hnm
      have hA' : (z, g (e m) z) ∈ A n := by
        have := hn.2
        simp only at hnm
        rwa [hnm] at this
      exact a_disjoint _ n m hA' hm.2
    · intro n hn
      obtain ⟨-, h0, -, ha, -, -⟩ := cone_satisfaction (e n) z hn.1
      exact ⟨h0, ha⟩
  have hright : ∫⁻ w in discriminant_product_parametric_polynomial_construction_3, H w * ‖deriv G w‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z := by
    rw [h_w_prime_times_w, lintegral_iUnion (fun n => (h_is_open_w n).measurableSet) h_pairwise_disjoint]
    have h_finite_set_3 : ∀ n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∫⁻ z, (B n).indicator h z := by
      intro n
      calc ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2
          = ∫⁻ w in W n, (B n).indicator h (w + d n) := by
            refine setLIntegral_congr_fun (h_is_open_w n).measurableSet fun w hw => ?_
            have hz : w + d n ∈ U (e n) := hw
            obtain ⟨-, -, -, ha, hb, -⟩ := cone_satisfaction (e n) _ hz
            simp only [H, F, local_witness n w hw, (has_deriv_at_g n w hw).deriv]
            by_cases hB' : w + d n ∈ B n
            · rw [Set.indicator_of_mem hB', Set.indicator_of_mem hB', mul_assoc, h_rho_def_3]
              simp only
              rw [norm_ratio_inverse_product _ _ ha hb, mul_one]
            · rw [Set.indicator_of_notMem hB', Set.indicator_of_notMem hB', zero_mul]
        _ ≤ ∫⁻ w, (B n).indicator h (w + d n) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ z, (B n).indicator h z := lintegral_add_right_eq_self _ _
    calc ∑' n, ∫⁻ w in W n, H w * ‖deriv G w‖ₑ ^ 2 ≤ ∑' n, ∫⁻ z, (B n).indicator h z :=
          ENNReal.tsum_le_tsum h_finite_set_3
      _ = ∫⁻ z, ∑' n, (B n).indicator h z :=
          (lintegral_tsum fun n => (hh.indicator (b_le_approximation n)).aemeasurable).symm
      _ ≤ ∫⁻ z, Φ.natDegree * h z := lintegral_mono fun z => h_factorization_11 z
      _ = Φ.natDegree * ∫⁻ z, h z := lintegral_const_mul _ hh
  calc _ ≤ ∫⁻ T, ∑' w : {w | w ∈ discriminant_product_parametric_polynomial_construction_3 ∧ G w = T ∧ deriv G w ≠ 0}, H w := lintegral_mono hleft
    _ ≤ ∫⁻ w in discriminant_product_parametric_polynomial_construction_3, H w * ‖deriv G w‖ₑ ^ 2 := key
    _ ≤ _ := hright

end main_result_201

theorem main_result_201 : master_implies_mordell_heights_and_laurent_derivatives_6 := by
  intro b Φ Ψ h hΨ hh
  exact main_result_201.h_vanishes_on_U b.change_of_variables_partition Φ Ψ h hΨ hh

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
