import Proofs.analytic_inverse_quadratic
import Proofs.log_height_product_bound
import Proofs.bounded_height_integer

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem membership_iff_shifted_lattice {z : Fin g → ℂ} :
    z ∈ lattice_from_matrix_cols Ω ↔ ∃ l, shifted_momentum Ω (cast_integer_to_real_pair l) = z := by
  have e : ∀ v : Fin g ⊕ Fin g → ℤ, fromCols Ω (1 : Matrix (Fin g) (Fin g) ℂ) *ᵥ (fun i =>
    (v i : ℂ)) =
      shifted_momentum Ω (cast_integer_to_real_pair (v ∘ Sum.inl, v ∘ Sum.inr)) := fun v => by
    funext i
    simp [shifted_momentum, cast_integer_to_real_pair, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct, one_apply]
  exact ⟨fun ⟨v, boolean_component_weight⟩ => ⟨_, (e v).symm.trans boolean_component_weight⟩, fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e _).trans hl⟩⟩

private theorem two_differentiable (h : valid_kahler_potential Ω) :
    Differentiable ℂ (gauss_sum_full_term 2 Ω) :=
  differentiableOn_univ.1 (analytic_on_power_hermitian (E := Fin g →
    ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => h) 2).differentiableOn

theorem two_2 (h : valid_kahler_potential Ω) :
    theta_structure_matrix_quadratic_forms (gauss_sum_full_term 2 Ω) (lattice_from_matrix_cols Ω) := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  have e : ∀ a,
    gauss_sum_full_term 2 Ω (P a) = complex_exponential_factor
    (-((2 : ℕ) ^ 2 * (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a))) • gauss_sum_eval_scaled 2 Ω a := fun a => by
    rw [h.gaussian_expansion, smul_smul, ← is_additive_to_multiplicative, neg_add_cancel,
      complex_exp_zero, one_smul, hP]
  refine ⟨two_differentiable h, fun z => ?_, fun _ _ _ =>
    h.fderiv_proportionality_implies_zero_direction, fun z w => ?_,
    P '' Metric.closedBall 0 1, (isCompact_closedBall 0 1).image P.continuous, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [e]
    exact smul_ne_zero (complex_exp_never_zero _) (h.even_degree_nonvanishing even_two two_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨a', rfl⟩ := P.surjective w
    rw [membership_iff_shifted_lattice, e, e]
    constructor
    · rintro ⟨c, hc⟩
      rw [← eq_inv_smul_iff₀ (complex_exp_never_zero _), smul_smul, smul_smul] at hc
      obtain ⟨l, rfl⟩ := h.scalar_eq_implies_lattice_shift hc
      exact ⟨l, by rw [map_add, add_sub_cancel_left, hP]⟩
    · rintro ⟨l, hl⟩
      rw [← hP, ← map_sub, P.injective.eq_iff, eq_sub_iff_add_eq'] at hl
      rw [← hl, h.gaussian_shift_even even_two, smul_smul]
      exact ⟨_, by rw [smul_smul, div_mul_cancel₀ _ (complex_exp_never_zero _)]⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    refine ⟨P (fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ⟨_, ?_, rfl⟩,
      membership_iff_shifted_lattice.2 ⟨(fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), ?_⟩⟩
    · have hx : ∀ x : Fin g → ℝ, ‖fun i => Int.fract (x i)‖ ≤ 1 := fun x =>
        (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by
          rw [Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact (Int.fract_lt_one _).le
      exact mem_closedBall_zero_iff.2 (max_le (hx _) (hx _))
    · rw [← hP, ← map_sub]
      congr 1
      ext i <;> simp [cast_integer_to_real_pair]

theorem scalar_multiple_proportionality_matrix_quadratic_forms (h : valid_kahler_potential Ω) (a : phase_space_pair (Fin g)) :
    ∃ c : ℂ, c ≠ 0 ∧ lift_to_away_den 2 Ω ((2 : ℝ) • a) = c • gauss_sum_full_term 2 Ω (shifted_momentum Ω a) := by
  refine ⟨_, complex_exp_never_zero _, Eq.trans (funext fun b =>
    ?_) (h.gaussian_expansion 2 a)⟩
  rw [equals_matrix_quadratic_forms h, gauss_sum_eval_scaled, Nat.cast_ofNat]

private theorem all_submatrix_dets_zero_implies_nontrivial_kernel {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    {A : Matrix α β ℂ}
    (h : ∀ I : β → α, (A.submatrix I id).det = 0) : ∃ v ≠ 0, A *ᵥ v = 0 := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨L, hL⟩ := A.toLin'.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v boolean_component_weight => by_contra fun v0 => hn v v0 boolean_component_weight)
  have e : LinearMap.toMatrix' L * A = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A, ← LinearMap.toMatrix'_comp, hL, LinearMap.toMatrix'_id]
  have e' : (LinearMap.toMatrix' L * A).det =
      detRowAlternating.toMultilinearMap fun k => ∑ b, LinearMap.toMatrix' L k b • A b := by
    refine congrArg det ?_
    ext k j
    simp [mul_apply]
  rw [e, det_one, MultilinearMap.map_sum] at e'
  refine one_ne_zero (e'.trans (Finset.sum_eq_zero fun I _ => ?_))
  rw [MultilinearMap.map_smul_univ]
  exact smul_eq_zero_of_right _ (h I)

private theorem derivative_expansion_formula_matrix_quadratic_forms (h : valid_kahler_potential Ω) (a : phase_space_pair (Fin g))
    (b : pair_of_fin_functions (Fin g) 2) (i : Fin g) :
    2 * Real.pi * Complex.I * param_matrix 2 Ω a b (some i) = complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)
      *
      (2 * Real.pi * Complex.I * a.1 i * gauss_sum_full_term 2 Ω ((2 : ℂ)⁻¹ • shifted_momentum Ω a) b +
        fderiv ℂ (gauss_sum_full_term 2 Ω) ((2 : ℂ)⁻¹ • shifted_momentum Ω a)
          (Pi.single i 2⁻¹) b) := by
  have d₁ := (has_deriv_at_theta_series h (a + scale_lattice_point b) i).const_mul
    (complex_exponential_factor (symplectic_form_gaussian_sum_identities (scale_lattice_point b) a))
  have d₂ := (has_deriv_at_theta_composition
    ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * (a.1 i : ℂ))).const_add
    (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a)))).fun_mul
      (hasDerivAt_pi.1 (has_deriv_at_complex_shift_gaussian_sum_identities (two_differentiable h)
        ((2 : ℂ)⁻¹ • shifted_momentum Ω a) 0 (Pi.single i 2⁻¹)) b)
  have e := HasDerivAt.unique (d₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)) d₂
  · simp only [id, mul_zero, add_zero, zero_smul, mul_one] at e
    simp only [param_matrix, of_apply]
    linear_combination e
  · have e₁ : ((2 : ℕ) : ℂ) • ((2 : ℂ)⁻¹ • shifted_momentum Ω a + s • (Pi.single i 2⁻¹ : Fin g →
      ℂ) + 0) =
        shifted_momentum Ω a + Pi.single i s := by
      funext j
      simp only [Pi.smul_apply, Pi.add_apply, Pi.zero_apply, Pi.single_apply, smul_eq_mul]
      split_ifs <;> push_cast <;> ring
    have e₂ := symmetric_bilinear_form_product_rule h.1 a (scale_lattice_point b)
    simp only [gauss_sum_full_term, gauss_sum_theta, id, mul_smul, e₁, ← tsum_mul_left, ← is_additive_to_multiplicative]
    refine tsum_congr fun l => congrArg complex_exponential_factor ?_
    rw [arithmetic_identity h.1 (a + scale_lattice_point b) fun i => l i,
      symplectic_form_antisymm a (scale_lattice_point b)]
    simp only [bilinear_form_additive_gaussian_sum_identities, Prod.fst_add, complex_map_additive, two_smul, dotProduct_add,
      add_dotProduct, dotProduct_single,
      Pi.add_apply, e₂, embed_real_to_complex_gaussian_sum_identities]
    push_cast
    ring

theorem holds_for_two (g : ℕ) : nonvanishing_submatrix_det g 2 := by
  intro Ω h a h0
  obtain ⟨v, v0, boolean_component_weight⟩ := all_submatrix_dets_zero_implies_nontrivial_kernel (A := param_matrix 2 Ω a) (congrFun h0)
  set z : Fin g → ℂ := (2 : ℂ)⁻¹ • shifted_momentum Ω a with hz
  set E : ℂ := complex_exponential_factor (embed_real_to_complex_gaussian_sum_identities a.1 ⬝ᵥ shifted_momentum Ω a) with hE
  have schwarz_lemma_monotonicity : E ≠ 0 := complex_exp_never_zero _
  have hn : ∀ b, param_matrix 2 Ω a b none = E * gauss_sum_full_term 2 Ω z b := fun b => by
    have e := congrFun (h.gaussian_expansion 2 ((2 : ℝ)⁻¹ • a)) b
    rw [gauss_sum_eval_scaled, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero, ← equals_matrix_quadratic_forms h,
      bilinear_form_smul_gaussian_sum_identities, Prod.smul_fst,
      complex_map_smul] at e
    rw [hz, hE]
    refine e.trans ?_
    push_cast
    rw [Pi.smul_apply, smul_eq_mul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 2
    ring
  have hb : ∀ b, v none * (E * gauss_sum_full_term 2 Ω z b) + ∑ i,
    param_matrix 2 Ω a b (some i) * v (some i) = 0 := fun b => by
    have e := congrFun boolean_component_weight b
    rwa [mulVec, dotProduct, Fintype.sum_option, hn, mul_comm] at e
  have ht : (fun i => v (some i) * 2⁻¹) = ∑ i, v (some i) • (Pi.single i 2⁻¹ : Fin g → ℂ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : (fun i => v (some i) * 2⁻¹) = 0 := by
    refine h.fderiv_proportionality_implies_zero_direction (z := z)
      (c := -(2 * Real.pi * Complex.I * (v none + ∑ i, v (some i) * a.1 i))) ?_
    funext b
    refine mul_left_cancel₀ schwarz_lemma_monotonicity ?_
    have e : E * ∑ i, v (some i) * fderiv ℂ (gauss_sum_full_term 2 Ω) z (Pi.single i 2⁻¹) b =
        2 * Real.pi * Complex.I * ∑ i, param_matrix 2 Ω a b (some i) * v (some i) -
          2 * Real.pi * Complex.I * (E * gauss_sum_full_term 2 Ω z b) * ∑ i,
            v (some i) * a.1 i := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination -v (some i) * derivative_expansion_formula_matrix_quadratic_forms h a b i
    rw [ht, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination e + 2 * Real.pi * Complex.I * hb b
  have h2 : ∀ i, v (some i) = 0 := fun i => by simpa using congrFun h1 i
  obtain ⟨b, index_three⟩ := Function.ne_iff.1 ((two_2 h).ne_zero z)
  refine v0 (funext fun j => ?_)
  obtain _ | i := j
  · simpa [h2, schwarz_lemma_monotonicity, show gauss_sum_full_term 2 Ω z b ≠ 0 from index_three] using hb b
  · exact h2 i

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix MvPolynomial Filter Topology

variable {g M : ℕ} {ι : Type} [Fintype ι] {f f' : (Fin g → ℂ) → ι → ℂ} {Λ Λ' : AddSubgroup (Fin g →
    ℂ)}
  {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private theorem scalar_compat_eval {N : ℕ} (h : valid_kahler_potential Ω) (h' : valid_kahler_potential Ω')
    (M₀ : M ≠ 0) (hN : N ∣ M) {κ : ℂ}
    (k : eval_quadratic_form_on_lattice M Ω = κ • eval_quadratic_form_on_lattice M Ω') (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l) = κ • lift_to_away_den N Ω' (scaled_lattice_vector_matrix_quadratic_forms_3 M l) := by
  have e (W : Matrix (Fin g) (Fin g) ℂ) : gauss_sum_eval_scaled M W 0 = eval_quadratic_form_on_lattice M W :=
    funext fun b => by simp [gauss_sum_eval_scaled, gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exp_zero, eval_quadratic_form_on_lattice]
  have key := (h.zero_mode_proportionality_iff h' M₀ κ).1 (by rwa [e, e])
  obtain ⟨j, hj⟩ := hN
  have N₀ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul (hj ▸ M₀))
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
  funext b
  obtain ⟨u, hu⟩ : ∃ u, scale_lattice_point b = (M : ℝ)⁻¹ • cast_integer_to_real_pair u :=
    ⟨(j : ℤ) • pair_nat_to_int_cast b, by
    rw [canonical_rep_formula, lattice_map_smul_gaussian_sum_identities, smul_smul, hj]
    congr 1
    push_cast
    field_simp⟩
  have sum : scaled_lattice_vector_matrix_quadratic_forms_3 M l + scale_lattice_point b = (M : ℝ)⁻¹ • cast_integer_to_real_pair (l + u) := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, hu, ← smul_add, ← lattice_map_additive_gaussian_sum_identities]
  rw [Pi.smul_apply, equals_matrix_quadratic_forms h, equals_matrix_quadratic_forms h', gauss_kernel_twist,
    gauss_kernel_twist, sum, key, smul_eq_mul, mul_left_comm]

omit [Fintype ι] in
private theorem nonzero_at_lattice_point_divisibility {N n : ℕ} (h : valid_kahler_potential Ω) (hN : Even N) (M₀ : M ≠ 0)
    (T : Finset ι)
    (hM : N * (T.card * n).factorial ∣ M) {P : ι → MvPolynomial (pair_of_fin_functions (Fin g) N) ℂ}
    (hP : ∀ b ∈ T, (P b).IsHomogeneous n ∧ ∃ a, eval (lift_to_away_den N Ω a) (P b) ≠ 0) :
    ∃ l, ∀ b ∈ T, eval (lift_to_away_den N Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l)) (P b) ≠ 0 := by
  classical
  obtain ⟨l, hl⟩ :=
    weighted_homogeneous_nonvanishing_instance g N M (T.card * n) 1 Ω (T.image fun b => rename (Prod.mk 0) (P b)) h hN M₀ hM
    ((Finset.sum_image_le_of_nonneg fun _ _ =>
      Nat.zero_le _).trans ((Finset.sum_le_card_nsmul _ _ n fun b hb =>
      (hP b hb).1.rename_isHomogeneous.totalDegree_le).trans_eq (smul_eq_mul ..)))
    fun H hH => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hH
      obtain ⟨hom, a, ha⟩ := hP b hb
      refine ⟨⟨fun _ => n, fun d hd => funext fun j => ?_⟩, fun _ => a, by rwa [eval_rename]⟩
      rw [← hom.rename_isHomogeneous hd]
      simp [Finsupp.weight_apply, Finsupp.sum, Pi.single_apply, eq_iff_true_of_subsingleton]
  refine ⟨l 0, fun b hb => ?_⟩
  have := hl _ (Finset.mem_image_of_mem _ hb)
  rwa [eval_rename] at this

private theorem homogeneous_vanishing_extends (h : valid_kahler_potential Ω) {n : ℕ}
    {Q : MvPolynomial (pair_of_fin_functions (Fin g) 2) ℂ} (hQ : Q.IsHomogeneous n)
    (k : ∀ a, eval (lift_to_away_den 2 Ω a) Q = 0) (w : Fin g → ℂ) :
      eval (gauss_sum_full_term 2 Ω w) Q = 0 := by
  obtain ⟨P, hP⟩ := h.hermitian_positive_definite_diagonalization
  obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
  obtain ⟨c, c₀, hc⟩ := scalar_multiple_proportionality_matrix_quadratic_forms h a
  simpa [hc, eval_homogeneous_smul_matrix_quadratic_forms hQ, c₀] using k ((2 : ℝ) • a)

theorem linear_equiv_preserves_lattice {L : Type} [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L) (M₀ : M ≠ 0)
    (hM : bounding_constant_definition g ∣ M)
    (h : valid_kahler_potential Ω') {κ : ℂ} (k : eval_quadratic_form_on_lattice M z.Ω = κ • eval_quadratic_form_on_lattice M Ω') :
    ∃ T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ), (∀ v, T v ∈ lattice_from_matrix_cols Ω' ↔ v ∈ lattice_from_matrix_cols z.Ω) ∧
      ∀ w, ∃ a : ℂ, gauss_sum_full_term 2 z.Ω w = a • gauss_sum_full_term 2 Ω' (T w) := by
  have sym_implies := z.symmetric_implies
  have level {n : ℕ} (hn : n ≤ (4 ^ g + 1) * auxiliary_bound_g_N g 2) : 2 * n.factorial ∣ M :=
    (mul_dvd_mul_left 2 (Nat.factorial_dvd_factorial hn)).trans hM
  have T_r_determine_point := scalar_compat_eval sym_implies h M₀ ((dvd_mul_right _ _).trans hM : 2 ∣ M) k
  have infinite_place_coefficient_data : κ ≠ 0 := fun q => nonzero_matrix_quadratic_forms_3 sym_implies even_two two_ne_zero _ (by rw [T_r_determine_point 0, q, zero_smul])
  have pair_to_index (l) :
    ∃ a, (2 : ℝ) • a = scaled_lattice_vector_matrix_quadratic_forms_3 M l ∧ ∃ c : ℂ,
    gauss_sum_full_term 2 z.Ω (shifted_momentum z.Ω a) = c • gauss_sum_full_term 2 Ω'
    (shifted_momentum Ω' a) ∧
      (l = 0 → a = 0) := by
    obtain ⟨c, c₀, hc⟩ := scalar_multiple_proportionality_matrix_quadratic_forms sym_implies ((2 : ℝ)⁻¹ • scaled_lattice_vector_matrix_quadratic_forms_3 M l)
    obtain ⟨c', -, hc'⟩ := scalar_multiple_proportionality_matrix_quadratic_forms h ((2 : ℝ)⁻¹ • scaled_lattice_vector_matrix_quadratic_forms_3 M l)
    rw [smul_inv_smul₀ two_ne_zero] at hc hc'
    refine ⟨_, smul_inv_smul₀ two_ne_zero _, c⁻¹ * (κ * c'), ?_, fun q => by
      simp [q, scaled_lattice_vector_matrix_quadratic_forms_3, embedding_of_zero_is_zero]⟩
    rw [mul_smul, mul_smul, ← hc', ← T_r_determine_point, hc, inv_smul_smul₀ c₀]
  obtain ⟨e, d, ρ, hd, free, -, hρ⟩ :=
    main_result_matrix_quadratic_forms_7 symmetric_matrix_vanishing_condition_holds height_preserving_approximation_holds weighted_homogeneous_nonvanishing_instance g 2 M L z even_two
    (holds_for_two g) M₀ (level (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have he : Function.Injective e := fun s t q => X_injective (R := ℂ) (sub_eq_zero.1
    (free _ 1 ((isHomogeneous_X ℂ s).sub (isHomogeneous_X ℂ t)) fun a => by simp [q]))
  let Q (b : pair_of_fin_functions (Fin g) 2) : MvPolynomial (pair_of_fin_functions (Fin g) 2) ℂ :=
    ∑ m, C (z.i (ρ b m)) * ∏ j, X ((m j).elim b e)
  have hom (b) : (Q b).IsHomogeneous d := IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
      isHomogeneous_X ℂ ((m j).elim b e)) _
  classical
  obtain ⟨l, hl⟩ := nonzero_at_lattice_point_divisibility (n := d - 1) sym_implies even_two M₀ {b | b ∉ Set.range e}
    (level (Nat.mul_le_mul ((Finset.card_le_univ _).trans (by
      simp [← mul_pow])) (d.sub_le 1 |>.trans hd)))
    (P := fun b => pderiv b (Q b)) fun b hb => ⟨(hom b).pderiv, (hρ b (Finset.mem_filter.1 hb).2).2⟩
  obtain ⟨a, ha, c, hc, -⟩ := pair_to_index l
  obtain ⟨a₀, -, c₀, hc₀, zero⟩ := pair_to_index 0
  have of_target := (two_2 sym_implies).local_proportionality_of_solutions
    (two_2 h) he (d := d) (Q := Q) hc fun b hb => by
    refine ⟨hom b, fun i hi => ?_, homogeneous_vanishing_extends sym_implies (hom b) (hρ b hb).1,
      homogeneous_vanishing_extends h (hom b) fun a => ?_, ?_⟩
    · rw [show Q b = rename (·.elim b e) (∑ m, C (z.i (ρ b m)) * ∏ j, X (m j)) by simp [Q]] at hi
      obtain ⟨_ | o, -, rfl⟩ := mem_vars_rename _ _ hi
      exacts [Or.inl rfl, Or.inr ⟨o, rfl⟩]
    · have := homogeneous_vanishing_height.linear_dependence_extension weighted_homogeneous_nonvanishing_instance h even_two M₀
        (level (hd.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))) (fun o =>
          o.elim b e) (fun m => z.i (ρ b m))
        (fun l => by
          have q : eval _ (Q b) = 0 := (hρ b hb).1 (scaled_lattice_vector_matrix_quadratic_forms_3 M l)
          rw [T_r_determine_point, eval_homogeneous_smul_matrix_quadratic_forms (hom b),
            mul_eq_zero_iff_left (pow_ne_zero _ infinite_place_coefficient_data)] at q
          simpa [Q] using q) a
      simpa [Q] using this
    · obtain ⟨t, -, ht⟩ := scalar_multiple_proportionality_matrix_quadratic_forms sym_implies a
      have := hl b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)
      rw [← ha, ht, eval_homogeneous_smul_matrix_quadratic_forms (hom b).pderiv] at this
      exact right_ne_zero_of_mul this
  exact (two_2 sym_implies).lattice_isomorphism_from_equivalence (two_2 h)
    ((two_2 sym_implies).span_source_in_set (two_2 h) of_target) ⟨c₀, by
      have origin (W : Matrix (Fin g) (Fin g) ℂ) : shifted_momentum W 0 = 0 := by
        funext i
        simp [shifted_momentum, embed_real_to_complex_gaussian_sum_identities, mulVec, dotProduct]
      rwa [zero rfl, origin, origin] at hc₀⟩

theorem lattice_relation_from_proportional {L : Type} [Field L] [NumberField L] (z : height_data_structure_matrix_quadratic_forms g M L) (M₀ : M ≠ 0)
    (hM : bounding_constant_definition g ∣ M)
    (h : valid_kahler_potential Ω') {κ : ℂ} (k : eval_quadratic_form_on_lattice M z.Ω = κ • eval_quadratic_form_on_lattice M Ω') :
      isomorphic_lattices (lattice_from_matrix_cols z.Ω) (lattice_from_matrix_cols Ω') :=
  (linear_equiv_preserves_lattice z M₀ hM h k).imp fun _ hT => hT.1

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module Height

variable {g M H k : ℕ} {Λ Λ' h_14 : AddSubgroup (Fin g → ℂ)} {Ω : Matrix (Fin g) (Fin g) ℂ}

open Polynomial in
theorem finite_zero_set_of_polynomials (R : List (List ℤ)) : ∃ Z : Finset ℂ, Z.card ≤ (R.map List.length).sum ∧
    ∀ x : ℂ, ∀ l ∈ R, (∃ a ∈ l, a ≠ 0) → l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0 → x ∈ Z := by
  classical
  have one (l : List ℤ) : ∃ P : ℂ[X], P.natDegree ≤ l.length ∧ (P = 0 → ∀ a ∈ l, a = 0) ∧
      ∀ x, P.eval x = l.foldr (fun (a : ℤ) s => a + x * s) 0 := by
    induction l with
    | nil => exact ⟨0, le_rfl, by simp, by simp⟩
    | cons a l ih =>
      obtain ⟨P, d, z, e⟩ := ih
      refine ⟨C (a : ℂ) + X * P, ?_, fun o => ?_, fun x => by simp [e]⟩
      · rw [natDegree_C_add, List.length_cons, add_comm]
        exact natDegree_mul_le.trans (add_le_add natDegree_X_le d)
      · obtain rfl : a = 0 := by simpa using congrArg (eval 0) o
        exact List.forall_mem_cons.2 ⟨rfl, z (by simpa using o)⟩
  induction R with
  | nil => exact ⟨∅, le_rfl, by simp⟩
  | cons l R ih =>
    obtain ⟨Z, c, m⟩ := ih
    obtain ⟨P, d, z, e⟩ := one l
    refine ⟨P.roots.toFinset ∪ Z, (Finset.card_union_le _ _).trans (add_le_add
      ((Multiset.toFinset_card_le _).trans ((card_roots' P).trans d)) c), fun x =>
        List.forall_mem_cons.2
        ⟨fun ⟨a, h, o⟩ r => ?_, fun l h o r => Finset.mem_union_right _ (m x l h o r)⟩⟩
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.2 ((mem_roots fun q =>
      o (z q a h)).2 ((e x).trans r)))

theorem finite_set_of_lattice_relations (M₀ : M ≠ 0) (z_sub_x_ne_zero : 8 ∣ M) (level : bounding_constant_definition g ∣ M) (H : ℕ) :
    ∃ S : Finset (Matrix (Fin g) (Fin g) ℂ),
      S.card ≤ ((iterate_prefix_expansion ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map
      List.length).sum ^ (M ^ g * M ^ g * (M ^ g * M ^ g)) ∧ ∀ (L : Type) [Field L] [NumberField L]
      (z : height_data_structure_matrix_quadratic_forms g M L), finrank ℚ L ≤ H → mulHeight z.y ≤ H → ∃ Ω ∈ S,
        isomorphic_lattices (lattice_from_matrix_cols z.Ω) (lattice_from_matrix_cols Ω) := by
  classical
  obtain ⟨Z, c, m⟩ := finite_zero_set_of_polynomials (iterate_prefix_expansion ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  let code (Ω : {Ω : Matrix (Fin g) (Fin g) ℂ // valid_kahler_potential Ω})
    (b : pair_of_fin_functions (Fin g) M × pair_of_fin_functions (Fin g) M) :=
    eval_quadratic_form_on_lattice M Ω.1 b.1 / eval_quadratic_form_on_lattice M Ω.1 b.2
  refine ⟨(Fintype.piFinset fun _ => Z).image fun x => if h : ∃ Ω,
    code Ω = x then h.choose.1 else 0,
    Finset.card_image_le.trans ?_, fun L _ _ z hd hy => ?_⟩
  · simpa using Nat.pow_le_pow_left c _
  have h : ∃ Ω, code Ω = code ⟨_, z.symmetric_implies⟩ := ⟨_, rfl⟩
  refine ⟨h.choose.1, Finset.mem_image.2 ⟨_, Fintype.mem_piFinset.2 fun b => ?_, dite_eq_left h⟩,
    ?_⟩
  · obtain ⟨κ, infinite_place_coefficient_data, e⟩ := z.polarization_condition_dual_rational_subgroup
    obtain ⟨l, a, o, r⟩ := exists_integer_relation_bounded z.i hd ((ratio_mulHeight_bound z.y b.1 b.2).trans hy)
    refine m _ l a o ?_
    simpa only [code, e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ infinite_place_coefficient_data,
      Function.comp_apply] using r
  obtain ⟨b, hb⟩ :=
    Function.ne_iff.1 (nonzero_matrix_quadratic_forms_3 z.symmetric_implies (even_iff_two_dvd.2 (.trans (by decide) z_sub_x_ne_zero)) M₀ 0)
  replace hb : eval_quadratic_form_on_lattice M z.Ω b ≠ 0 := fun q => hb (by
    rw [equals_matrix_quadratic_forms z.symmetric_implies, gauss_kernel_twist, zero_add, show gauss_sum_shifted _ _ = 0 from q,
      mul_zero, Pi.zero_apply])
  refine lattice_relation_from_proportional z M₀ level h.choose.2 (κ := eval_quadratic_form_on_lattice M z.Ω b / eval_quadratic_form_on_lattice M h.choose.1 b) (funext fun a =>
    ?_)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun h.choose_spec (a,
    b),
    div_mul_cancel₀ _ hb]

end matrix_quadratic_forms

end
