import Mathlib
import Proofs.weierstrass_elliptic_functions
import Proofs.weierstrass_lambert_series

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z Filter Topology

noncomputable section

theorem period_lattice_countable (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem complex_rank_over_reals_gt_one : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem lattice_complement_is_preconnected (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((period_lattice_countable L).isConnected_compl_of_one_lt_rank complex_rank_over_reals_gt_one).isPreconnected

theorem lattice_complement_is_open (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem weierstrass_p_has_derivative (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((lattice_complement_is_open L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem weierstrass_p_not_constant_weierstrass_p_lattice_differentiation (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have add_order_eq_n_2 := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun h_witness_22 => hw ⟨h_witness_22, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at add_order_eq_n_2
  revert add_order_eq_n_2
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem deriv_weierstrass_p_has_derivative (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := lattice_complement_is_open L
  have iterated_deriv_eq : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have v_le_bound_expr : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (iterated_deriv_eq u hu).pow 2
      have h2 := weierstrass_p_has_derivative L hu
      have h3 := ((h2.pow 3).const_mul 4).sub (h2.const_mul L.g₂) |>.sub_const L.g₃
      exact (h1.sub h3).congr_deriv (by ring)
    have hF0 : (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hu] with x hx
      rw [PeriodPair.derivWeierstrassP_sq L x hx]
      ring
    have := hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hF0)
    simp only [h]
    linear_combination this / 2
  have han : AnalyticOnNhd ℂ (PeriodPair.derivWeierstrassP L) U :=
    L.analyticOnNhd_derivWeierstrassP
  have term_dirryq : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (weierstrass_p_has_derivative L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have height_bound_with_discriminant_height_and_lattice_definitions : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra kernel_nonzero
    have homogeneous_form_eval_diophantine_approximation_main_2 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(term_dirryq u hu).eventually_ne kernel_nonzero, hUo.mem_nhds hu] with x hx hxU
      have := v_le_bound_expr x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (lattice_complement_is_preconnected L) hu homogeneous_form_eval_diophantine_approximation_main_2
    apply weierstrass_p_not_constant_weierstrass_p_lattice_differentiation L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (lattice_complement_is_preconnected L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := iterated_deriv_eq w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (height_bound_with_discriminant_height_and_lattice_definitions w hw)
  rwa [e] at this

theorem cubic_polynomial_derivative_eval_weierstrass_p_lattice_differentiation (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (trace_nilpotency_bound L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [trace_nilpotency_bound, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem coordinate_aeval_has_derivative {l : ℂ} (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : nonlattice_tuple Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.min_gap_nnreal (z + s • v) k)
      (MvPolynomial.aeval (Λ.min_gap_nnreal (z + t • v)) (Λ.dvd_map v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.fromBlocks_2 i).lattice := by simpa using ht i
    have opaque_X_property_from_group_data : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((weierstrass_p_has_derivative _ hi).comp t opaque_X_property_from_group_data).sub_const   (a_le_t_minus_invR_times_J_t_eq_one l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = a2_2 i := rfl
    rw [e, linear_map_eval_at_omega_i, show (fun s : ℂ => Λ.min_gap_nnreal (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.x_inl_ratio_formula i (z i + s * v i) from funext fun s => by rw [lambert_series_cast_add_eval]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, x_var_high, MvPolynomial.aeval_X, lambert_series_nat_add_eval, lattice_relation_data.half_derivative_weierstrass_p, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.fromBlocks_2 i).lattice := by simpa using ht i
    have opaque_X_property_from_group_data : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((deriv_weierstrass_p_has_derivative _ hi).comp t opaque_X_property_from_group_data).div_const   2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = x_var_high i := rfl
    rw [e, linear_map_eval_at_derivative, show (fun s : ℂ => Λ.min_gap_nnreal (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.half_derivative_weierstrass_p i (z i + s * v i) from funext fun s => by rw [lambert_series_nat_add_eval]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply,  a2_2, MvPolynomial.aeval_X, lambert_series_cast_add_eval,
      lattice_relation_data.x_inl_ratio_formula, lattice_relation_data.A_factorial_bound, Polynomial.coe_aeval_eq_eval, cubic_polynomial_derivative_eval_weierstrass_p_lattice_differentiation, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem deriv_eval_mvPoly_zero {l : ℂ} (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : nonlattice_tuple Λ (z + t • v))
    (b : hermitian_complex_structure) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.min_gap_nnreal (z + s • v)) b)
      (MvPolynomial.aeval (Λ.min_gap_nnreal (z + t • v)) (Λ.dvd_map v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.dvd_map v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := coordinate_aeval_has_derivative Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def poly_eval_along_line {l : ℂ} (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) (b : hermitian_complex_structure) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.min_gap_nnreal (z + s • v)) b

theorem nonvanishing_locus_is_open_weierstrass_p_lattice_differentiation {l : ℂ} (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | nonlattice_tuple Λ (z + s • v)} := by
  have e : {s : ℂ | nonlattice_tuple Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.fromBlocks_2 i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [nonlattice_tuple]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (lattice_complement_is_open (Λ.fromBlocks_2 i)).preimage (by fun_prop)

theorem nonvanishing_locus_is_preconnected {l : ℂ} (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) (hz : nonlattice_tuple Λ z) :
    IsPreconnected {s : ℂ | nonlattice_tuple Λ (z + s • v)} := by
  have hs : {s : ℂ | nonlattice_tuple Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.fromBlocks_2 i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ nonlattice_tuple Λ (z + s • v) := hs
    simp only [nonlattice_tuple, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases tendsto_v : v i = 0
    · exact absurd (by simpa [tendsto_v] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self tendsto_v, mul_one]
  have hc := (Set.countable_iUnion fun i => (period_lattice_countable (Λ.fromBlocks_2 i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank complex_rank_over_reals_gt_one).isPreconnected

theorem poly_eval_line_has_deriv {l : ℂ} (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) (b : hermitian_complex_structure) (s : ℂ)
    (hs : s ∈ {s : ℂ | nonlattice_tuple Λ (z + s • v)}) :
    HasDerivAt (poly_eval_along_line Λ z v b) (poly_eval_along_line Λ z v (Λ.dvd_map v b) s) s :=
  deriv_eval_mvPoly_zero Λ z v s hs b

theorem iterated_deriv_poly_eval_line {l : ℂ} (Λ : lattice_relation_data l) (z v : Fin 4 → ℂ) (b : hermitian_complex_structure) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (poly_eval_along_line Λ z v b)) (poly_eval_along_line Λ z v ((Λ.dvd_map v)^[n] b))
      {s : ℂ | nonlattice_tuple Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have homogeneous_form_eval_diophantine_approximation_main_2 : iteratedDeriv n (poly_eval_along_line Λ z v b) =ᶠ[𝓝 s] poly_eval_along_line Λ z v ((Λ.dvd_map v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((nonvanishing_locus_is_open_weierstrass_p_lattice_differentiation Λ z v).mem_nhds hs) ih
    rw [homogeneous_form_eval_diophantine_approximation_main_2.deriv_eq]
    exact (poly_eval_line_has_deriv Λ z v _ s hs).deriv

theorem stab_preserves_ideal_under_directional_deriv {l : ℂ} (Λ : lattice_relation_data l) (p : Ideal hermitian_complex_structure) (v : Fin 4 → ℂ) (boolean_component_weight : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.dvd_map v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact boolean_component_weight _ (ih b hb)

theorem coordinate_image_of_lattice_complement_is_infinite {l : ℂ} (Λ : lattice_relation_data l) (i : Fin 4) :
    (Λ.x_inl_ratio_formula i '' ((Λ.fromBlocks_2 i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.x_inl_ratio_formula i) ((Λ.fromBlocks_2 i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((weierstrass_p_has_derivative (Λ.fromBlocks_2 i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (lattice_complement_is_preconnected (Λ.fromBlocks_2 i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply weierstrass_p_not_constant_weierstrass_p_lattice_differentiation (Λ.fromBlocks_2 i) (PeriodPair.weierstrassP (Λ.fromBlocks_2 i) ((Λ.fromBlocks_2 i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.fromBlocks_2 i).ω₁ / 2, (Λ.fromBlocks_2 i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [lattice_relation_data.x_inl_ratio_formula] using h

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.weierstrass_p_lattice_differentiation elliptic_torsion_conjecture.weierstrass_period_bounds.Z Filter Topology

theorem main_result_part_one_weierstrass_period_bounds : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.directional_derivative_formula_taylor_shift_ideal_variety := by
  intro l Λ z v t b ht
  exact deriv_eval_mvPoly_zero Λ z v t ht b

theorem main_result_part_two_weierstrass_period_bounds : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.stability_closure := by
  intro l Λ p z v hz boolean_component_weight evaluation_degree_bound_weighted_homogeneity_evaluation_integrality
  refine ⟨evaluation_degree_bound_weighted_homogeneity_evaluation_integrality, fun b hb => ?_⟩
  have hUo := nonvanishing_locus_is_open_weierstrass_p_lattice_differentiation Λ z v
  have hUc := nonvanishing_locus_is_preconnected Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | nonlattice_tuple Λ (z + s • v)} := by
    show nonlattice_tuple Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | nonlattice_tuple Λ (z + s • v)} := by
    show nonlattice_tuple Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact evaluation_degree_bound_weighted_homogeneity_evaluation_integrality
  have han : AnalyticOnNhd ℂ (poly_eval_along_line Λ z v b) {s : ℂ | nonlattice_tuple Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (poly_eval_line_has_deriv Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have homogeneous_form_eval_diophantine_approximation_main_2 : poly_eval_along_line Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (poly_eval_along_line Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [iterated_deriv_poly_eval_line Λ z v b i h0]
      have := hz.2 _ (stab_preserves_ideal_under_directional_deriv Λ p v boolean_component_weight i b hb)
      simpa [poly_eval_along_line] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 homogeneous_form_eval_diophantine_approximation_main_2 h1
  simpa [poly_eval_along_line] using h

theorem field_z_integral_over_stabilizer : elliptic_torsion_conjecture.weierstrass_period_bounds.Z.nontrivial_stabilizer := by
  intro l Λ p F hF h_point_map_additive kernel_nonzero htop
  obtain ⟨z0, norm_nonneg_z⟩ := kernel_nonzero
  have cubic_diophantine_bound_for_helper_fn : ∀ w : Fin 4 → ℂ, nonlattice_tuple Λ w → MvPolynomial.eval (fun i => Λ.x_inl_ratio_formula i (w i)) F = 0 := by
    intro w hw
    have boolean_component_weight : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := main_result_part_two_weierstrass_period_bounds l Λ p z0 (w - z0) norm_nonneg_z boolean_component_weight (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ h_point_map_additive
    rw [rename_low_vars, MvPolynomial.aeval_rename,
      show (Λ.min_gap_nnreal w ∘ Fin.castAdd 4) = fun i => Λ.x_inl_ratio_formula i (w i) from funext fun i => lambert_series_cast_add_eval Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (coordinate_image_of_lattice_complement_is_infinite Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.x_inl_ratio_formula i (w i) from funext fun i => (hwx i).symm]
  exact cubic_diophantine_bound_for_helper_fn w hw

end elliptic_torsion_conjecture.weierstrass_period_bounds
