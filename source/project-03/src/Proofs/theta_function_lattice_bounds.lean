import Proofs.theta_function_lattice_4

namespace group_action_lifting.T

open CategoryTheory AlgebraicGeometry Matrix galois_stabilizer_arithmetic ring_automorphism_lifting.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : intermediate_field_Q_galois_stabilizer_arithmetic} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {B : proper_integral_group_object_galois_stabilizer_arithmetic M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ kz_exponential_property.tree_truncation_data B (e.comp (algebraMap M algebraic_closure_Q_galois_stabilizer_arithmetic))} {σ : RingAut ℂ}

theorem lattice_bounded_in_ball (k : is_lattice Λ) : ∃ r : ℝ, ∀ z, ∃ l ∈ Λ, z + l ∈ Metric.closedBall (0 : Fin g → ℂ) r := by
  obtain ⟨b, exponential_size_bound, product_le_exponential, card_le_two_pow_threshold⟩ := exists_linearIndependent ℝ (Λ : Set (Fin g → ℂ))
  have := card_le_two_pow_threshold.setFinite.fintype
  refine ⟨∑ x : b, ‖x.1‖, fun z => ?_⟩
  have : z ∈ Submodule.span ℝ (Set.range ((↑) : b → _)) := by
    rw [Subtype.range_coe, product_le_exponential, k.2]; trivial
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  refine ⟨∑ x : b, -⌊t x⌋ • x.1, sum_mem fun x _ => zsmul_mem (exponential_size_bound x.2) _, ?_⟩
  rw [mem_closedBall_zero_iff, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, norm_smul, Int.cast_neg, ← sub_eq_add_neg,
    Int.self_sub_floor, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

theorem lattice_ball_finite (k : is_lattice Λ) (r : ℝ) : {l : Λ | ‖l.1‖ ≤ r}.Finite := by
  have := (Λ.tendsto_coe_cofinite_of_discrete (isDiscrete_iff_discreteTopology.2 k.1)).eventually
    (isCompact_closedBall (0 : Fin g → ℂ) r).compl_mem_cocompact
  simpa [Filter.eventually_cofinite] using this

theorem transition_function_nonzero_theta_function_analytic_lattice (h : theta_character_structure Λ R) {W W' q q'} (a : R W q) (b : R W' q') {c : (Fin g → ℂ) → ℂ}
    (c1 : DifferentiableOn ℂ c (W ∩ W')) (c2 : ∀ z ∈ W ∩ W', q' z = c z • q z) {z}
    (hz : z ∈ W ∩ W') : c z ≠ 0 := fun c0 => by
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := ((h.gaussians_is_gaussian _ _ a).1.inter (h.gaussians_is_gaussian _ _ b).1).mem_nhds hz
  have norm_ratio_bound_special := (d1.continuousOn.continuousAt o).mul (c1.continuousOn.continuousAt o)
  obtain ⟨y, parameter_y_at_least_one, y2, h_zero_set_cover⟩ := (((h.gaussians_is_gaussian _ _ a).2.2 z hz.1).and_eventually
    ((norm_ratio_bound_special.eventually_ne (y := 1) (by simp [c0])).and o)).exists
  have := d2 y h_zero_set_cover
  rw [c2 y h_zero_set_cover, smul_smul] at this
  exact y2 (smul_left_injective ℂ parameter_y_at_least_one (this.symm.trans (one_smul _ _).symm))

theorem theta_character_structure.lattice_admits_trivialization (h : theta_character_structure Λ R) (k : is_lattice Λ) : ∃ φ, automorphy_factor_structure Λ R φ := by
  classical
  choose W₀ q₀ period_matrix_col0 between_points_inequality using h.ex
  choose ρ product_triple_homomorphism hρ using fun x => Metric.nhds_basis_closedBall.mem_iff.1
    ((h.gaussians_is_gaussian _ _ (between_points_inequality x)).1.mem_nhds (period_matrix_col0 x))
  obtain ⟨r, hr⟩ := lattice_bounded_in_ball k
  obtain ⟨T, -, hT⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).elim_nhds_subcover
    (fun x => Metric.ball x (ρ x)) fun x _ => Metric.ball_mem_nhds x (product_triple_homomorphism x)
  choose! c c1 c2 using fun (i : T × Λ) W q (a : R W q) =>
    h.rel _ _ _ _ (h.affine_transform i.2.1 i.2.2 _ _ (between_points_inequality i.1.1)) a
  let χ : T × Λ → (Fin g → ℂ) → ℝ := fun i z => max 0 (ρ i.1.1 - dist (z + i.2.1) i.1.1)
  have h_chi_prop_3 : ∀ i, Continuous (χ i) := fun i => by fun_prop
  have h_chi_prop : ∀ i z, χ i z ≠ 0 → z + i.2.1 ∈ Metric.ball i.1.1 (ρ i.1.1) := fun i z n =>
    by_contra fun m => n (max_eq_left (sub_nonpos.2 (not_lt.1 m)))
  have restrict_to_left_component : LocallyFinite fun i => Function.support (χ i) := fun z => by
    refine ⟨_, Metric.ball_mem_nhds z one_pos, (Set.finite_iUnion fun x : T =>
      (lattice_ball_finite k (ρ x + ‖x.1‖ + ‖z‖ + 1)).image fun l => (x, l)).subset ?_⟩
    rintro ⟨x, l⟩ ⟨y, parameter_y_at_least_one, y2⟩
    refine Set.mem_iUnion.2 ⟨x, l, ?_, rfl⟩
    have a1 := h_chi_prop _ _ parameter_y_at_least_one
    rw [mem_ball_iff_norm] at a1 y2
    have : l.1 = (y + l.1 - x.1) + x.1 - (y - z) - z := by abel
    change ‖l.1‖ ≤ _
    rw [this]
    linarith [norm_sub_le (y + l.1 - x.1 + x.1 - (y - z)) z,
      norm_sub_le (y + l.1 - x.1 + x.1) (y - z), norm_add_le (y + l.1 - x.1) x.1]
  let F : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → T × Λ → (Fin g → ℂ) → ℝ :=
    fun W q i z => χ i z * ‖c i W q z‖
  have sub : ∀ W q i, Function.support (F W q i) ⊆ Function.support (χ i) :=
    fun W q i z => left_ne_zero_of_mul
  have pos : ∀ W q, R W q → ∀ z ∈ W, 0 < ∑ᶠ i, F W q i z := fun W q a z hz => by
    refine finsum_pos (fun i => mul_nonneg (le_max_left _ _) (norm_nonneg _)) ?_
      ((restrict_to_left_component.subset (sub W q)).point_finite z)
    obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ := hr z
    obtain ⟨x, x1, C0prime_lower_bound⟩ := Set.mem_iUnion₂.1 (hT q_times_H1_times_exp_le_H1_pi)
    refine ⟨(⟨x, x1⟩, ⟨l, l1⟩), mul_pos (lt_max_of_lt_right (sub_pos.2 C0prime_lower_bound)) (norm_pos_iff.2 ?_)⟩
    exact transition_function_nonzero_theta_function_analytic_lattice h (h.affine_transform l l1 _ _ (between_points_inequality x)) a (c1 (⟨x, x1⟩, ⟨l, l1⟩) W q a) (c2 (⟨x, x1⟩, ⟨l, l1⟩) W q a)
      ⟨hρ x (Metric.ball_subset_closedBall C0prime_lower_bound), hz⟩
  refine ⟨fun W q z => Real.log (∑ᶠ i, F W q i z), fun W q a => ?_, fun W q W' q' a b l hl z hz hz' => ?_⟩
  · refine ContinuousOn.log ?_ fun z hz => (pos W q a z hz).ne'
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_finsum (f := fun i (z : W) => F W q i z) (fun i => ?_)
      (((restrict_to_left_component.subset (sub W q)).preimage_continuous continuous_subtype_val).subset fun _ => subset_rfl)
    refine (continuousOn_iff_continuous_restrict (f := F W q i) (s := W)).1 fun z hz =>
      ContinuousAt.continuousWithinAt ?_
    by_cases m : z + i.2.1 ∈ Metric.closedBall i.1.1 (ρ i.1.1)
    · exact (h_chi_prop_3 i).continuousAt.mul ((c1 i W q a).continuousOn.continuousAt
        (((h.gaussians_is_gaussian _ _ (h.affine_transform i.2.1 i.2.2 _ _ (between_points_inequality i.1.1))).1.inter (h.gaussians_is_gaussian _ _ a).1).mem_nhds
          ⟨hρ _ m, hz⟩)).norm
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(continuous_add_const i.2.1).continuousAt.eventually
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds m)] with y hy
      exact (mul_eq_zero_of_left (by_contra fun n =>
        hy (Metric.ball_subset_closedBall (h_chi_prop i y n))) _).symm
  · rw [Real.exp_log (pos W q a z hz), Real.exp_log (pos W' q' b _ hz'), finsum_mul, finsum_mul,
      ← finsum_comp_equiv ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)))]
    refine finsum_congr fun i => ?_
    have e : χ ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) z = χ i (z + l) := by
      simp [χ, add_assoc]
    simp only [F, e]
    by_cases n : χ i (z + l) = 0
    · simp [n]
    have m := hρ _ (Metric.ball_subset_closedBall (h_chi_prop _ _ n))
    rw [c2 i W' q' b _ ⟨m, hz'⟩, c2 ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) W q a z
      ⟨by simpa [add_assoc] using m, hz⟩, norm_smul, norm_smul]
    simp [add_assoc, mul_left_comm, mul_assoc]

theorem hermitian_form_conjugate_symmetry_theta_function_analytic_lattice (h : H.IsHermitian) (z y : Fin g → ℂ) : hermitian_form_bilinear H y z = star (hermitian_form_bilinear H z y) := by
  simp only [hermitian_form_bilinear]
  rw [← star_dotProduct_star, star_star, star_mulVec, h.eq, dotProduct_mulVec]

theorem hermitian_form_additive_first_arg_theta_function_analytic_lattice (z y x : Fin g → ℂ) : hermitian_form_bilinear H (z + y) x = hermitian_form_bilinear H z x + hermitian_form_bilinear H y x := by
  simp only [hermitian_form_bilinear, mulVec_add, dotProduct_add]

theorem hermitian_form_expansion (h : H.IsHermitian) (z y : Fin g → ℂ) :
    (hermitian_form_bilinear H (z + y) (z + y)).re = (hermitian_form_bilinear H z z).re + 2 * (hermitian_form_bilinear H y z).re + (hermitian_form_bilinear H y y).re := by
  have : (hermitian_form_bilinear H z y).re = (hermitian_form_bilinear H y z).re := by rw [hermitian_form_conjugate_symmetry_theta_function_analytic_lattice h z y]; simp
  simp only [hermitian_form_bilinear, mulVec_add, dotProduct_add, star_add, add_dotProduct, Complex.add_re] at this ⊢
  linarith

theorem theta_function_growth_bound_theta_function_analytic_lattice {ϑ : (Fin g → ℂ) → I → ℂ} (h : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (k : is_lattice Λ) :
    ∃ C, ∀ z, ‖ϑ z‖ ≤ C * Real.exp (Real.pi / 2 * (hermitian_form_bilinear H z z).re) := by
  obtain ⟨r, hr⟩ := lattice_bounded_in_ball k
  have norm_ratio_bound_special : Continuous fun z => ‖ϑ z‖ * Real.exp (-(Real.pi / 2 * (hermitian_form_bilinear H z z).re)) := by
    have := h.diff.continuous
    simp only [hermitian_form_bilinear]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).bddAbove_image norm_ratio_bound_special.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨l, l1, q_times_H1_times_exp_le_H1_pi⟩ := hr z
  obtain ⟨χ, c1, c2⟩ := h.affine_transform l l1
  have := hC ⟨_, q_times_H1_times_exp_le_H1_pi, rfl⟩
  simp only [c2, norm_smul, norm_mul, c1, one_mul, Complex.norm_exp, hermitian_form_expansion h.is_K] at this
  rw [mul_right_comm, ← Real.exp_add] at this
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  convert this using 3
  rw [hermitian_form_conjugate_symmetry_theta_function_analytic_lattice h.is_K z l]
  simp
  ring

theorem theta_function_shifted_growth_bound_theta_function_analytic_lattice {ϑ : (Fin g → ℂ) → I → ℂ} (h : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (k : is_lattice Λ) (z v : Fin g → ℂ) :
    ∃ C, ∀ t : ℂ, ‖Complex.exp (-(Real.pi * (t * hermitian_form_bilinear H v z))) • ϑ (z + t • v)‖ ≤
      C * Real.exp (Real.pi / 2 * (‖t‖ ^ 2 * (hermitian_form_bilinear H v v).re)) := by
  obtain ⟨C, hC⟩ := theta_function_growth_bound_theta_function_analytic_lattice h k
  refine ⟨C * Real.exp (Real.pi / 2 * (hermitian_form_bilinear H z z).re), fun t => ?_⟩
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le).trans_eq ?_
  have e1 : hermitian_form_bilinear H (t • v) z = t * hermitian_form_bilinear H v z := by simp [hermitian_form_bilinear, mulVec_smul]
  have e2 : hermitian_form_bilinear H (t • v) (t • v) = ((‖t‖ ^ 2 : ℝ) : ℂ) * hermitian_form_bilinear H v v := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp [hermitian_form_bilinear, mulVec_smul, mul_assoc]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add, hermitian_form_expansion h.is_K, e1, e2,
    Complex.re_ofReal_mul, Complex.neg_re, Complex.re_ofReal_mul]
  congr 2
  ring

theorem theta_periodicity_under_exponential_shift {ϑ : (Fin g → ℂ) → I → ℂ} (h : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (k : is_lattice Λ) (z : Fin g → ℂ)
    {v : Fin g → ℂ} (boolean_component_weight : (hermitian_form_bilinear H v v).re ≤ 0) (t : ℂ) :
    Complex.exp (-(Real.pi * (t * hermitian_form_bilinear H v z))) • ϑ (z + t • v) = ϑ z := by
  obtain ⟨C, hC⟩ := theta_function_shifted_growth_bound_theta_function_analytic_lattice h k z v
  have d : Differentiable ℂ fun t : ℂ =>
      Complex.exp (-(Real.pi * (t * hermitian_form_bilinear H v z))) • ϑ (z + t • v) :=
    Differentiable.fun_smul (by fun_prop) (h.diff.comp (by fun_prop))
  have := d.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨|C|, by
    rintro _ ⟨s, rfl⟩
    refine (hC s).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) boolean_component_weight)⟩) t 0
  simpa using this

theorem theta_function_transformation_theta_function_analytic_lattice.to_nat_primrec {ϑ : (Fin g → ℂ) → I → ℂ} (h : theta_function_transformation_theta_function_analytic_lattice Λ H ϑ) (k : is_lattice Λ) (h₀ : ϑ ≠ 0) : H.PosSemidef ∧
    (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (hermitian_form_bilinear H l l').im = n) ∧ ∀ v, H *ᵥ v = 0 → ∀ z, ϑ (z + v) = ϑ z := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₀
  refine ⟨.of_dotProduct_mulVec_nonneg h.is_K fun v => Complex.nonneg_iff.2 ⟨?_, ?_⟩,
    fun l hl l' hl' => ?_, fun v boolean_component_weight y => ?_⟩
  · by_contra n
    have n' : (hermitian_form_bilinear H v v).re < 0 := not_le.1 n
    obtain ⟨C, hC⟩ := theta_function_shifted_growth_bound_theta_function_analytic_lattice h k z v
    simp only [theta_periodicity_under_exponential_shift h k z n'.le] at hC
    have t : Tendsto (fun s : ℝ => C * Real.exp (Real.pi / 2 * (s ^ 2 * (hermitian_form_bilinear H v v).re))) atTop
        (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp (((tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg
          n').const_mul_atBot (by positivity))).const_mul C
    rw [mul_zero] at t
    exact hz (norm_le_zero_iff.1 (ge_of_tendsto' t fun s => by simpa using hC s))
  · have := congrArg Complex.im (hermitian_form_conjugate_symmetry_theta_function_analytic_lattice h.is_K v v)
    simp only [Complex.star_def, Complex.conj_im] at this
    change 0 = (hermitian_form_bilinear H v v).im
    linarith
  · obtain ⟨χ, c1, c2⟩ := h.affine_transform l hl
    obtain ⟨χ', d1, d2⟩ := h.affine_transform l' hl'
    have e := c2 (z + l')
    rw [add_right_comm, d2, d2, c2, smul_smul, smul_smul, hermitian_form_additive_first_arg_theta_function_analytic_lattice, hermitian_form_additive_first_arg_theta_function_analytic_lattice] at e
    have e' := smul_left_injective ℂ hz e
    have n : χ * χ' ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (by simp [c1]))
      (norm_ne_zero_iff.1 (by simp [d1]))
    rw [mul_mul_mul_comm, mul_mul_mul_comm χ, mul_comm χ', ← Complex.exp_add,
      ← Complex.exp_add] at e'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ n e')
    refine ⟨m, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    have a1 : (Real.pi : ℂ) * (hermitian_form_bilinear H l l' - star (hermitian_form_bilinear H l l')) = m * (2 * Real.pi * Complex.I) := by
      rw [← hermitian_form_conjugate_symmetry_theta_function_analytic_lattice h.is_K]
      linear_combination hm
    have := congrArg Complex.im a1
    simp at this
    linarith
  · simpa [hermitian_form_bilinear, boolean_component_weight] using theta_periodicity_under_exponential_shift h k y (v := v) (by simp [hermitian_form_bilinear, boolean_component_weight]) 1

end group_action_lifting.T
