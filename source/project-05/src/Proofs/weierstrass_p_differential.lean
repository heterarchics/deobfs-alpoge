module
public import Proofs.faltings_height_weierstrass

@[expose] public section

namespace valuation_height_bounds_4

open Filter Topology

variable (L : PeriodPair)

private lemma lattice_countable_valuation_height_bounds_5_2 : (L.lattice : Set ℂ).Countable :=
  Set.countable_coe_iff.mp L.latticeEquivProd.injective.countable

private lemma complement_of_countable_preconnected_valuation_height_bounds_5 {s : Set ℂ} (hs : s.Countable) :
    IsPreconnected sᶜ :=
  (hs.isConnected_compl_of_one_lt_rank (by
    rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat)).isPreconnected

private lemma lattice_shift_countable_valuation_height_bounds_5 (z : ℂ) :
    {u : ℂ | z + u ∈ L.lattice}.Countable :=
  ((lattice_countable_valuation_height_bounds_5_2 L).preimage_of_injOn (add_right_injective z).injOn :)

private lemma lattice_complement_open_valuation_height_bounds_5 : IsOpen ((L.lattice : Set ℂ)ᶜ) :=
  L.isClosed_lattice.isOpen_compl

private lemma weierstrassP_has_derivative_valuation_height_bounds_5 {v : ℂ} (boolean_component_weight : v ∉ L.lattice) :
    HasDerivAt L.weierstrassP (L.derivWeierstrassP v) v := by
  have := ((L.differentiableOn_weierstrassP v boolean_component_weight).differentiableAt
    ((lattice_complement_open_valuation_height_bounds_5 L).mem_nhds boolean_component_weight)).hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at this

private lemma derivWeierstrassP_differentiable {v : ℂ} (boolean_component_weight : v ∉ L.lattice) :
    DifferentiableAt ℂ L.derivWeierstrassP v :=
  (L.differentiableOn_derivWeierstrassP v boolean_component_weight).differentiableAt
    ((lattice_complement_open_valuation_height_bounds_5 L).mem_nhds boolean_component_weight)

private lemma weierstrass_p_differential_equation {v : ℂ} (boolean_component_weight : v ∉ L.lattice) :
    L.derivWeierstrassP v * (deriv L.derivWeierstrassP v - (6 * L.weierstrassP v ^ 2 - L.g₂ / 2))
      = 0 := by
  have h1 : HasDerivAt (fun u => L.derivWeierstrassP u ^ 2)
      (((2 : ℕ) : ℂ) * L.derivWeierstrassP v ^ (2 - 1) * deriv L.derivWeierstrassP v) v :=
    ((derivWeierstrassP_differentiable L) boolean_component_weight).hasDerivAt.pow 2
  have hP := (weierstrassP_has_derivative_valuation_height_bounds_5 L) boolean_component_weight
  have h2 : HasDerivAt (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃)
      (4 * (((3 : ℕ) : ℂ) * L.weierstrassP v ^ (3 - 1) * L.derivWeierstrassP v)
        - L.g₂ * L.derivWeierstrassP v) v :=
    (((hP.pow 3).const_mul 4).sub (hP.const_mul L.g₂)).sub_const L.g₃
  have heq : (fun u => L.derivWeierstrassP u ^ 2) =ᶠ[𝓝 v]
      (fun u => 4 * L.weierstrassP u ^ 3 - L.g₂ * L.weierstrassP u - L.g₃) := by
    filter_upwards [(lattice_complement_open_valuation_height_bounds_5 L).mem_nhds boolean_component_weight] with u hu
    exact L.derivWeierstrassP_sq u hu
  have := h1.unique (h2.congr_of_eventuallyEq heq)
  push_cast at this
  linear_combination (1 / 2 : ℂ) * this

private lemma weierstrass_p_not_constant_valuation_height_bounds_5 (a : ℂ) :
    ¬ ∀ x ∉ L.lattice, L.weierstrassP x = a := by
  intro h
  have jacobian_eq : L.weierstrassP =ᶠ[𝓝[≠] 0] fun _ => a := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0)] with u hu hu'
    exact h u (fun hl => hu' ⟨hl, hu⟩)
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr jacobian_eq] at h2
  have h3 := (analyticAt_const (v := a) (x := (0 : ℂ))).meromorphicOrderAt_nonneg
  rw [h2] at h3
  exact absurd h3 (by decide)

private lemma deriv_weierstrass_p_nonvanishing {v : ℂ} (boolean_component_weight : v ∉ L.lattice) :
    ¬ L.derivWeierstrassP =ᶠ[𝓝 v] 0 := by
  intro h
  have hz := L.analyticOnNhd_derivWeierstrassP.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (complement_of_countable_preconnected_valuation_height_bounds_5 (lattice_countable_valuation_height_bounds_5_2 L)) boolean_component_weight h
  obtain ⟨a, ha⟩ := (lattice_complement_open_valuation_height_bounds_5 L).exists_is_const_of_deriv_eq_zero
    (complement_of_countable_preconnected_valuation_height_bounds_5 (lattice_countable_valuation_height_bounds_5_2 L)) L.differentiableOn_weierstrassP
    (by rw [PeriodPair.deriv_weierstrassP]; exact hz)
  exact (weierstrass_p_not_constant_valuation_height_bounds_5 L) a ha

private lemma deriv_weierstrass_p_formula_valuation_height_bounds_5_2 {v : ℂ} (boolean_component_weight : v ∉ L.lattice) :
    deriv L.derivWeierstrassP v = 6 * L.weierstrassP v ^ 2 - L.g₂ / 2 := by
  set E : ℂ → ℂ := fun u => deriv L.derivWeierstrassP u - (6 * L.weierstrassP u ^ 2 - L.g₂ / 2)
  have hE : AnalyticAt ℂ E v := by
    have h1 : AnalyticAt ℂ (deriv L.derivWeierstrassP) v :=
      (L.analyticOnNhd_derivWeierstrassP v boolean_component_weight).deriv
    have h2 := L.analyticOnNhd_weierstrassP v boolean_component_weight
    fun_prop
  have hD := L.analyticOnNhd_derivWeierstrassP v boolean_component_weight
  have htop : analyticOrderAt (L.derivWeierstrassP * E) v = ⊤ := by
    rw [analyticOrderAt_eq_top]
    filter_upwards [(lattice_complement_open_valuation_height_bounds_5 L).mem_nhds boolean_component_weight] with u hu
    exact (weierstrass_p_differential_equation L) hu
  rw [analyticOrderAt_mul hD hE, ENat.add_eq_top] at htop
  rcases htop with h | h
  · exact absurd (analyticOrderAt_eq_top.mp h) ((deriv_weierstrass_p_nonvanishing L) boolean_component_weight)
  · exact sub_eq_zero.mp (analyticOrderAt_eq_top.mp h).self_of_nhds

private lemma weierstrass_p_analytic_at {z u : ℂ} (hu : z + u ∉ L.lattice) :
    AnalyticAt ℂ (fun v => L.weierstrassP (z + v)) u :=
  (L.analyticOnNhd_weierstrassP (z + u) hu).comp (by fun_prop : AnalyticAt ℂ (fun v => z + v) u)

private lemma deriv_weierstrass_p_analytic_at {z u : ℂ} (hu : z + u ∉ L.lattice) :
    AnalyticAt ℂ (fun v => L.derivWeierstrassP (z + v)) u :=
  (L.analyticOnNhd_derivWeierstrassP (z + u) hu).comp
    (by fun_prop : AnalyticAt ℂ (fun v => z + v) u)

private lemma deriv_difference_weierstrass_p {z w u : ℂ} (hz : z + u ∉ L.lattice)
    (hw : w + u ∉ L.lattice) :
    deriv (fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v)) u =
      L.derivWeierstrassP (z + u) - L.derivWeierstrassP (w + u) := by
  rw [deriv_fun_sub (weierstrass_p_analytic_at L hz).differentiableAt
    (weierstrass_p_analytic_at L hw).differentiableAt, deriv_comp_const_add,
    deriv_comp_const_add, PeriodPair.deriv_weierstrassP]

private lemma equal_p_and_p_prime_implies_local_equality {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w)
    (hD : L.derivWeierstrassP z = L.derivWeierstrassP w) :
    (fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v)) =ᶠ[𝓝 0] 0 := by
  set d : ℂ → ℂ := fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v) with hd
  set s : ℂ → ℂ := fun v => 6 * (L.weierstrassP (z + v) + L.weierstrassP (w + v))
  have hU : ∀ᶠ u in 𝓝 (0 : ℂ), z + u ∉ L.lattice ∧ w + u ∉ L.lattice := by
    have h1 : ∀ᶠ u in 𝓝 (0 : ℂ), z + u ∉ L.lattice :=
      ((lattice_complement_open_valuation_height_bounds_5 L).preimage (by fun_prop : Continuous fun u : ℂ => z + u)).mem_nhds
        (by simpa using hz)
    have h2 : ∀ᶠ u in 𝓝 (0 : ℂ), w + u ∉ L.lattice :=
      ((lattice_complement_open_valuation_height_bounds_5 L).preimage (by fun_prop : Continuous fun u : ℂ => w + u)).mem_nhds
        (by simpa using hw)
    exact h1.and h2
  have norm_nonneg_z : z + 0 ∉ L.lattice := by simpa using hz
  have hw0 : w + 0 ∉ L.lattice := by simpa using hw
  have h_val_nonneg : AnalyticAt ℂ d 0 :=
    (weierstrass_p_analytic_at L norm_nonneg_z).sub (weierstrass_p_analytic_at L hw0)
  have hsA : AnalyticAt ℂ s 0 := by
    have := weierstrass_p_analytic_at L norm_nonneg_z
    have := weierstrass_p_analytic_at L hw0
    fun_prop
  have h_deriv_deriv_eq : deriv (deriv d) =ᶠ[𝓝 0] s * d := by
    filter_upwards [hU.eventually_nhds] with u hu
    obtain ⟨hzu, hwu⟩ := hu.self_of_nhds
    have hloc : deriv d =ᶠ[𝓝 u]
        fun v => L.derivWeierstrassP (z + v) - L.derivWeierstrassP (w + v) := by
      filter_upwards [hu] with v boolean_component_weight
      exact deriv_difference_weierstrass_p L boolean_component_weight.1 boolean_component_weight.2
    rw [hloc.deriv_eq, deriv_fun_sub (deriv_weierstrass_p_analytic_at L hzu).differentiableAt
      (deriv_weierstrass_p_analytic_at L hwu).differentiableAt, deriv_comp_const_add,
      deriv_comp_const_add, deriv_weierstrass_p_formula_valuation_height_bounds_5_2 L hzu, deriv_weierstrass_p_formula_valuation_height_bounds_5_2 L hwu]
    simp only [Pi.mul_apply, s, hd]
    ring
  have cubic_diophantine_bound_for_helper_fn : ∀ n : ℕ, iteratedDeriv n d 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      match n, ih with
      | 0, _ => simp [hd, hP]
      | 1, _ =>
        rw [iteratedDeriv_one, hd, deriv_difference_weierstrass_p L norm_nonneg_z hw0]
        simp [hD]
      | m + 2, ih =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', h_deriv_deriv_eq.iteratedDeriv_eq]
        have hle : ((m + 2 : ℕ) : ℕ∞) ≤ analyticOrderAt d 0 :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h_val_nonneg).mpr ih
        have hle' : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (s * d) 0 := by
          rw [analyticOrderAt_mul hsA h_val_nonneg]
          exact le_trans (by exact_mod_cast (by omega : m + 1 ≤ m + 2)) (hle.trans le_add_self)
        exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hsA.mul h_val_nonneg)).mp hle' m
          (by omega)
  have htop : analyticOrderAt d 0 = ⊤ := by
    rw [ENat.eq_top_iff_forall_ge]
    intro m
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h_val_nonneg).mpr fun i _ => cubic_diophantine_bound_for_helper_fn i
  exact analyticOrderAt_eq_top.mp htop

private lemma equal_p_and_p_prime_implies_lattice_diff {z w : ℂ} (hz : z ∉ L.lattice) (hw : w ∉ L.lattice)
    (hP : L.weierstrassP z = L.weierstrassP w)
    (hD : L.derivWeierstrassP z = L.derivWeierstrassP w) : z - w ∈ L.lattice := by
  by_contra hzw
  set d : ℂ → ℂ := fun v => L.weierstrassP (z + v) - L.weierstrassP (w + v) with hd
  set U : Set ℂ := ({u : ℂ | z + u ∈ L.lattice} ∪ {u : ℂ | w + u ∈ L.lattice})ᶜ with submatrix_def
  have hUc : IsPreconnected U :=
    complement_of_countable_preconnected_valuation_height_bounds_5 ((lattice_shift_countable_valuation_height_bounds_5 L z).union (lattice_shift_countable_valuation_height_bounds_5 L w))
  have h_zero_in_u : (0 : ℂ) ∈ U := by simp [submatrix_def, hz, hw]
  have h_val_nonneg : AnalyticOnNhd ℂ d U := by
    intro u hu
    simp only [submatrix_def, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at hu
    exact (weierstrass_p_analytic_at L hu.1).sub (weierstrass_p_analytic_at L hu.2)
  have q_exists := h_val_nonneg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h_zero_in_u
    (equal_p_and_p_prime_implies_local_equality L hz hw hP hD)
  have hwz : w - z + 0 ∉ L.lattice := by
    rw [add_zero]
    intro h
    exact hzw (by simpa using neg_mem h)
  have jacobian_eq : L.weierstrassP =ᶠ[𝓝[≠] 0] fun v => L.weierstrassP (w - z + v) := by
    have box_extension_bound : ∀ᶠ v in 𝓝 (0 : ℂ), w - z + v ∉ L.lattice :=
      ((lattice_complement_open_valuation_height_bounds_5 L).preimage
        (by fun_prop : Continuous fun v : ℂ => w - z + v)).mem_nhds hwz
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      mem_nhdsWithin_of_mem_nhds box_extension_bound] with v boolean_component_weight hv' hv''
    have h_minimal_norm_2 : v ∉ L.lattice := fun hl => hv' ⟨hl, boolean_component_weight⟩
    have hmem : v - z ∈ U := by
      simp only [submatrix_def, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or]
      refine ⟨by simpa using h_minimal_norm_2, ?_⟩
      have : w + (v - z) = w - z + v := by ring
      rw [this]; exact hv''
    have := q_exists hmem
    simp only [hd, Pi.zero_apply, sub_eq_zero] at this
    have e1 : z + (v - z) = v := by ring
    have e2 : w + (v - z) = w - z + v := by ring
    rwa [e1, e2] at this
  have h2 := L.order_weierstrassP 0 (zero_mem _)
  rw [meromorphicOrderAt_congr jacobian_eq] at h2
  have h3 := (weierstrass_p_analytic_at L hwz).meromorphicOrderAt_nonneg
  rw [h2] at h3
  exact absurd h3 (by decide)

private lemma weierstrass_p_surjective_valuation_height_bounds_5 (x : ℂ) : ∃ z ∉ L.lattice, L.weierstrassP z = x := by
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  set g : ℂ → ℂ := (L.weierstrassP + fun _ => -x)⁻¹ with hg
  set F : ℂ → ℂ := ((L.lattice : Set ℂ)ᶜ).indicator g with hF
  have coeff_eval_eq : ∀ v, g v = (L.weierstrassP v - x)⁻¹ := fun v => by
    simp [hg, sub_eq_add_neg]
  have hA : ∀ u, AnalyticAt ℂ F u := by
    intro u
    by_cases hu : u ∈ L.lattice
    · refine AnalyticAt.of_meromorphicOrderAt_pos ?_ (by simp [hF, hu])
      have jacobian_eq : F =ᶠ[𝓝[≠] u] g := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds u)] with v boolean_component_weight hv'
        exact Set.indicator_of_mem
          (show v ∈ (L.lattice : Set ℂ)ᶜ from fun hl => hv' ⟨hl, boolean_component_weight⟩) g
      rw [meromorphicOrderAt_congr jacobian_eq, hg, meromorphicOrderAt_inv,
        meromorphicOrderAt_add_eq_left_of_lt (by fun_prop), L.order_weierstrassP u hu]
      · decide
      · rw [L.order_weierstrassP u hu]
        classical
        rw [meromorphicOrderAt_const]
        split_ifs <;> decide
    · have hne' : L.weierstrassP u - x ≠ 0 := sub_ne_zero.mpr (kernel_nonzero u hu)
      have g_analytic_at : AnalyticAt ℂ g u := by
        have h1 := (L.analyticOnNhd_weierstrassP u hu).sub (analyticAt_const (v := x))
        exact (h1.inv hne').congr (Eventually.of_forall fun v => (coeff_eval_eq v).symm)
      refine g_analytic_at.congr ?_
      filter_upwards [(lattice_complement_open_valuation_height_bounds_5 L).mem_nhds hu] with v boolean_component_weight
      exact (Set.indicator_of_mem boolean_component_weight g).symm
  have hdiff : Differentiable ℂ F := fun u => (hA u).differentiableAt
  have hper : ∀ z w, w ∈ L.lattice → F (z + w) = F z := by
    intro z w hw
    have hiff : z + w ∈ L.lattice ↔ z ∈ L.lattice :=
      L.lattice.toAddSubgroup.add_mem_cancel_right hw
    by_cases hz : z ∈ L.lattice
    · simp [hF, hz, hiff.mpr hz]
    · have hzw : z + w ∉ L.lattice := fun h => hz (hiff.mp h)
      rw [hF, Set.indicator_of_mem hzw, Set.indicator_of_mem hz, coeff_eval_eq, coeff_eval_eq,
        show z + w = z + ((⟨w, hw⟩ : L.lattice) : ℂ) from rfl, L.weierstrassP_add_coe]
  have hbdd := (IsZLattice.isCompact_range_of_periodic L.lattice F hdiff.continuous hper).isBounded
  have hconst := hdiff.apply_eq_apply_of_bounded hbdd (L.ω₁ / 2) 0
  have h0 : F 0 = 0 := by simp [hF, zero_mem]
  have half_r_s_eq := L.ω₁_div_two_notMem_lattice
  rw [h0, hF, Set.indicator_of_mem half_r_s_eq, coeff_eval_eq] at hconst
  exact inv_ne_zero (sub_ne_zero.mpr (kernel_nonzero _ half_r_s_eq)) hconst

theorem weierstrass_p_main_result : weierstrass_p_surjectivity_and_fiber_structure := by
  intro L
  refine ⟨weierstrass_p_surjective_valuation_height_bounds_5 L, fun z hz w hw hP => ?_⟩
  have hsq : L.derivWeierstrassP z ^ 2 = L.derivWeierstrassP w ^ 2 := by
    rw [L.derivWeierstrassP_sq z hz, L.derivWeierstrassP_sq w hw, hP]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hD | hD
  · exact Or.inl (equal_p_and_p_prime_implies_lattice_diff L hz hw hP hD)
  · right
    have hw' : -w ∉ L.lattice := fun h => hw (by simpa using neg_mem h)
    have := equal_p_and_p_prime_implies_lattice_diff L hz hw' (by rw [hP, PeriodPair.weierstrassP_neg])
      (by rw [hD, PeriodPair.derivWeierstrassP_neg])
    simpa using this

end valuation_height_bounds_4
