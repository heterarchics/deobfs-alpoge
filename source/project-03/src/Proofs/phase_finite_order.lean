import Proofs.frame_exponential_decay
import Proofs.matrix_quadratic_forms_3

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K Matrix Complex bounded_height_framework.gaussian_theta_transformations multivariable_power_series_bounds

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem finite_card_bound (hM : M ≠ 0) (p : phase_map_structure_matrix_quadratic_forms_2 g M → Prop) :
    Finite {s // p s} ∧ Nat.card {s // p s} ≤ (M ^ (2 * g) * (4 * M ^ 2)) ^ M ^ (2 * g) := by
  have h : 0 < 4 * M ^ 2 := by positivity
  let f : {s // p s} → connected_decomposition_group_action (Fin g) M → connected_decomposition_group_action (Fin g) M × Polynomial.nthRootsFinset (4 * M ^ 2) (1 : ℂ) :=
    fun s b => (s.1.map b, ⟨s.1.phase b, (Polynomial.mem_nthRootsFinset h 1).2 (s.1.root_of_unity_inner_product b)⟩)
  have inj : Function.Injective f := fun s t e => Subtype.ext <| phase_map_structure_matrix_quadratic_forms_2.ext
    (funext fun b => congrArg Prod.fst (congrFun e b)) (funext fun b => congrArg (·.2.1) (congrFun e b))
  refine ⟨.of_injective f inj, (Nat.card_le_card_of_injective f inj).trans ?_⟩
  have e : Nat.card (connected_decomposition_group_action (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  rw [Nat.card_fun, Nat.card_prod, e, Nat.card_eq_finsetCard]
  gcongr
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

private theorem phase_and_c_unit_norm (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b c : connected_decomposition_group_action (Fin g) M) :
    ‖s.phase b‖ = 1 ∧ ‖bilinear_form_evaluation_matrix_quadratic_forms c‖ = 1 :=
  ⟨norm_eq_one_of_pow_eq_one (s.root_of_unity_inner_product b) (by positivity), norm_eq_one_of_pow_eq_one (root_of_unity_order_bound_matrix_quadratic_forms c) (by positivity)⟩

private theorem null_norm_identity_matrix_quadratic_forms (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (h : symmetric_positive_definite_imaginary Ω) (b : connected_decomposition_group_action (Fin g) M) :
    ‖s.null Ω b‖ = ‖gaussian_lattice_product Ω (scaled_base_point (s.map b))‖ := by
  rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case h.1, norm_mul, norm_mul, (phase_and_c_unit_norm hM s b b).1,
    (phase_and_c_unit_norm hM s b _).2, one_mul, one_mul]

private theorem frame_norm_fourth_power (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (h : symmetric_positive_definite_imaginary Ω) (f : Frame g M) :
    ‖s.eval_2 Ω f‖ = ‖determinant_of_option_matrix Ω fun i => scaled_base_point (s.map (f i))‖ ^ 4 := by
  rw [phase_map_structure_matrix_quadratic_forms_2.eval_2, frame_measure_product_factorization h, norm_pow, norm_mul, norm_mul, norm_prod, norm_prod,
    Finset.prod_eq_one fun i _ => (phase_and_c_unit_norm hM s (f i) (f i)).1,
    Finset.prod_eq_one fun i _ => (phase_and_c_unit_norm hM s (f i) _).2, one_mul, one_mul]
  rfl

private theorem null_proportional_under_equiv_matrix_quadratic_forms_3 {s t : phase_map_structure_matrix_quadratic_forms_2 g M} {W Z : Matrix (Fin g) (Fin g) ℂ} (hs : s.perm_preserves_agreement_sets Ω W)
    (ht : t.perm_preserves_agreement_sets Ω Z) (n : ℂ) : ∃ c : ℂ, c ≠ 0 ∧ s.null W = c • t.null Z ∧
      n • s.eval_2 W = c ^ (4 * dimension_formula_g g) • n • t.eval_2 Z := by
  obtain ⟨c, hc, h₁, h₂⟩ := hs
  obtain ⟨d, hd, k₁, k₂⟩ := ht
  refine ⟨c⁻¹ * d, mul_ne_zero (inv_ne_zero hc) hd, ?_, ?_⟩
  · rw [mul_smul, ← k₁, h₁, inv_smul_smul₀ hc]
  · rw [smul_comm, mul_pow, mul_smul, ← k₂, h₂, inv_pow, inv_smul_smul₀ (pow_ne_zero _ hc)]

private theorem bounded_search_property_matrix_quadratic_forms_3 (b : connected_decomposition_group_action (Fin g) M) (t : Option (upper_triangle_indices g)) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (M ^ 2 + 2 + 2 * g) fun ξ =>
      M ^ 2 * matrix_entry_with_option (scaled_symmetric_matrix M ξ) (scaled_base_point b) t := by
  have key := summability_with_growth_bound (A := M ^ 2 + 2) b (p := fun v => t.elim (M ^ 2) fun q => v q.1.1 * v q.1.2)
    (w := fun l => M ^ 2 * t.elim 1 fun q => prepend_relation (scaled_base_point b) l q.1.1 * prepend_relation (scaled_base_point b) l q.1.2) (fun v n h => ?_)
    (fun v l h => ?_) fun Ω h => ?_
  · exact key.congr fun ξ _ => by simp only [theta_series_expansion_matrix_quadratic_forms_2, mul_assoc, tsum_mul_left]
  · cases t with
    | none =>
      rw [Option.elim_none, Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.le_add_right _ 2).trans (Nat.lt_pow_self (by omega)).le
    | some q =>
      rw [Option.elim_some, Int.natAbs_mul]
      refine (Nat.mul_le_mul (h _) (h _)).trans (le_trans ?_ (Nat.pow_le_pow_right (by omega) (Nat.le_add_left 2 _)))
      nlinarith
  · cases t with
    | none => simp
    | some q =>
      simp only [Option.elim_some, Int.cast_mul, ← h]
      ring
  · simp only [mul_assoc]
    refine Summable.mul_left _ ?_
    cases t with
    | none => simpa using (summable_product_times_theta h.2 (scaled_base_point b) []).of_norm
    | some q => simpa using (summable_product_times_theta h.2 (scaled_base_point b) [q.1.1, q.1.2]).of_norm

private theorem is_of_fin_order_when_M_nonzero (hM : M ≠ 0) (b : connected_decomposition_group_action (Fin g) M) : IsOfFinOrder (bilinear_form_evaluation_matrix_quadratic_forms b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, root_of_unity_order_bound_matrix_quadratic_forms b⟩

private theorem phase_has_finite_order (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b : connected_decomposition_group_action (Fin g) M) :
    IsOfFinOrder (s.phase b) :=
  isOfFinOrder_iff_pow_eq_one.2 ⟨_, by positivity, s.root_of_unity_inner_product b⟩

private theorem option_card_eq_succ_matrix_quadratic_forms (g : ℕ) : Fintype.card (Option (upper_triangle_indices g)) = triangular_number_plus_one g := by
  rw [Fintype.card_option, card_symm_pairs, triangular_number_plus_one]

private theorem sym2_card_le_succ_sq (g : ℕ) : Fintype.card (Sym2 (Fin g)) ≤ (g + 1) ^ 2 := by
  rw [Sym2.card, Fintype.card_fin]
  exact Nat.choose_le_pow _ _

private theorem null_bound_property (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (b : connected_decomposition_group_action (Fin g) M) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (tower_bound_b g M) fun ξ => s.null (scaled_symmetric_matrix M ξ) b := by
  refine ((((tangent_approximation_property_main g M (s.map b) none).bounded_mul_const (is_of_fin_order_when_M_nonzero hM (s.map b))).bounded_mul_const
    (phase_has_finite_order hM s b)).congr fun ξ hξ => ?_).mono (le_trans ?_
      (show (triangular_number_plus_one g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold tower_bound_b; omega))
  · rw [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case hξ.1, theta_at_none_equals_base hξ.1, Option.elim_none, one_mul]
  · exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem scaled_bounded (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) (f : Frame g M) :
    bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} (tower_bound_b g M) fun ξ =>
      (M ^ (8 * triangular_number_plus_one g) : ℕ) * s.eval_2 (scaled_symmetric_matrix M ξ) f := by
  have det_bound_divisibility := bounded_order_power_series_expansion.det (F := fun ξ => of fun i j => M ^ 2 * matrix_entry_with_option (scaled_symmetric_matrix M ξ) (scaled_base_point (s.map (f i))) j)
    fun i j => bounded_search_property_matrix_quadratic_forms_3 (s.map (f i)) j
  have h1 : IsOfFinOrder (∏ i, s.phase (f i)) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => phase_has_finite_order hM s _
  have h2 : IsOfFinOrder (∏ i, bilinear_form_evaluation_matrix_quadratic_forms (s.map (f i))) :=
    Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => is_of_fin_order_when_M_nonzero hM _
  refine ((((det_bound_divisibility.bounded_mul_const h2).bounded_mul_const h1).pow 4).congr fun ξ hξ => ?_).mono (le_trans ?_
    (show 4 * ((triangular_number_plus_one g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) + (triangular_number_plus_one g).factorial) ≤ _ by
      unfold tower_bound_b; omega))
  · have e : (of fun i j => (M : ℂ) ^ 2 * matrix_entry_with_option (scaled_symmetric_matrix M ξ) (scaled_base_point (s.map (f i))) j) =
        (M : ℂ) ^ 2 • of fun i j => matrix_entry_with_option (scaled_symmetric_matrix M ξ) (scaled_base_point (s.map (f i))) j := rfl
    rw [e, det_smul, phase_map_structure_matrix_quadratic_forms_2.eval_2, frame_measure_product_factorization hξ, determinant_of_option_matrix, option_card_eq_succ_matrix_quadratic_forms]
    simp only [Function.comp]
    push_cast
    ring
  · rw [option_card_eq_succ_matrix_quadratic_forms]
    nlinarith [sym2_card_le_succ_sq g, Nat.mul_le_mul_left (triangular_number_plus_one g) (sym2_card_le_succ_sq g), Nat.zero_le (M ^ 2)]

private theorem norm_bounds_under_smallness (hM : M ≠ 0) (s : phase_map_structure_matrix_quadratic_forms_2 g M) {ξ : Sym2 (Fin g) → ℂ}
    (h : imaginary_part_lower_bound_matrix_quadratic_forms (1 / (4 * (g + 1).factorial : ℕ)) (scaled_symmetric_matrix M ξ)) :
    (∀ b, ‖s.null (scaled_symmetric_matrix M ξ) b‖ ≤ tower_bound_b g M) ∧
      ∀ f, ‖(((M ^ (8 * triangular_number_plus_one g) : ℕ) : ℂ) • s.eval_2 (scaled_symmetric_matrix M ξ)) f‖ ≤ tower_bound_b g M := by
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have k := h.sign_of_bool (by positivity)
  generalize scaled_symmetric_matrix M ξ = Ω at h k ⊢
  have mollified_bound : ∀ a t, ‖matrix_entry_with_option Ω a t‖ ≤ (12 ^ (4 * (g + 1).factorial * g) : ℕ) := fun a t =>
    (theta_series_norm_bound_matrix_quadratic_forms mv_poly_ring_weighted_homogeneity_frobenius_approximation h a t).trans_eq (by rw [Nat.cast_pow, Nat.cast_ofNat])
  have le : M ^ (8 * triangular_number_plus_one g) * ((triangular_number_plus_one g).factorial *
      (12 ^ (4 * (g + 1).factorial * g)) ^ triangular_number_plus_one g) ^ 4 ≤ tower_bound_b g M := by
    unfold tower_bound_b
    omega
  have poly_f : triangular_number_plus_one g ≠ 0 := Nat.succ_ne_zero _
  generalize 12 ^ (4 * (g + 1).factorial * g) = C at mollified_bound le
  generalize tower_bound_b g M = A at le ⊢
  refine ⟨fun b => ?_, fun f => le_trans ?_ (Nat.cast_le.2 le)⟩
  · rw [null_norm_identity_matrix_quadratic_forms hM _ k, ← theta_series_none_equals_base k.1]
    exact (mollified_bound _ _).trans (Nat.cast_le.2 (le_trans ((((Nat.le_self_pow poly_f C).trans
      (Nat.le_mul_of_pos_left _ (triangular_number_plus_one g).factorial_pos)).trans (Nat.le_self_pow four_ne_zero _)).trans
        (Nat.le_mul_of_pos_left _ (pow_pos hM.bot_lt _))) le))
  · rw [Pi.smul_apply, norm_smul, frame_norm_fourth_power hM _ k, Complex.norm_natCast]
    have d : ‖determinant_of_option_matrix Ω fun i => scaled_base_point (s.map (f i))‖ ≤ ((triangular_number_plus_one g).factorial * C ^ triangular_number_plus_one g : ℕ) :=
      (det_le (abv := NormedField.toAbsoluteValue ℂ) fun i j => mollified_bound _ _).trans_eq (by
        rw [option_card_eq_succ_matrix_quadratic_forms, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow])
    rw [Nat.cast_mul, Nat.cast_pow _ 4]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d 4) (Nat.cast_nonneg _)

theorem existence_of_fibration (hL : complexity_bound_a g ≤ M) (h₂ : Even M) : ∃ (S : Type) (_ : Fintype S)
    (X : analytic_family_structure_multivariable_power_series_bounds (Sym2 (Fin g)) (connected_decomposition_group_action (Fin g) M) Unit (Frame g M) S (4 * dimension_formula_g g) 0),
      X.conditions (tower_bound_b g M) ∧ (∀ χ, covering_condition_matrix_quadratic_forms_2 χ → X.coeff_bounded_by_q_pow χ (Real.pi / (32 * (g + 1).factorial))) ∧
      X.tree_data_validity (16 * Real.pi * triangular_number_plus_one g * g ^ 2 / M ^ 2) ∧ ∃ (s : S) (n : ℂ), ∀ Ω, symmetric_positive_definite_imaginary Ω → ∃ ξ ∈ X.domain,
        X.base s ξ = theta_series_zero_linear_term M Ω ∧ X.fibre s ξ = 1 ∧ X.form s ξ = fun f => n * extended_frame_determinant M Ω f ^ 4 := by
  have low := fun Ω => frame_existence_bound_matrix_quadratic_forms hL (Ω := Ω)
  replace hL : def_factorial_power_bound g ≤ M := le_trans (Nat.le_add_right _ _) hL
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold def_factorial_power_bound; positivity) hL).ne'
  obtain ⟨fin, card⟩ := finite_card_bound (g := g) hM phase_map_structure_matrix_quadratic_forms_2.twist_surjectivity
  let := Fintype.ofFinite {s : phase_map_structure_matrix_quadratic_forms_2 g M // s.twist_surjectivity}
  have mv_poly_ring_weighted_homogeneity_frobenius_approximation : 4 * (g + 1).factorial ≠ 0 := by positivity
  have im : ∀ Ω : Matrix (Fin g) (Fin g) ℂ, witt_polynomial_data Ω → imaginary_part_lower_bound_matrix_quadratic_forms (2 / (4 * (g + 1).factorial : ℕ)) Ω :=
    (matrix_set_nonempty g).imaginary_part_bound
  have two : (g + 1) ^ 2 ≤ tower_bound_b g M :=
    le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
      (show (triangular_number_plus_one g + 1) * (M ^ 2 + 2 + 2 * g + (g + 1) ^ 2) ≤ _ by unfold tower_bound_b; omega)
  have one : (1 : ℝ) ≤ tower_bound_b g M := Nat.one_le_cast.2 (le_trans (Nat.one_le_pow _ _ g.succ_pos) two)
  have unit : ∀ B, bounded_order_power_series_expansion {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)} B fun ξ => prod_units_pow (0 : Sym2 (Fin g) →₀ ℕ) ξ * 1 := fun B =>
    ((bounded_order_power_series_expansion.const IsOfFinOrder.one).congr fun ξ _ => by simp [prod_units_pow]).mono B.zero_le
  let X : analytic_family_structure_multivariable_power_series_bounds (Sym2 (Fin g)) (connected_decomposition_group_action (Fin g) M) Unit (Frame g M) {s : phase_map_structure_matrix_quadratic_forms_2 g M // s.twist_surjectivity}
      (4 * dimension_formula_g g) 0 :=
    { domain := {ξ | symmetric_positive_definite_imaginary (scaled_symmetric_matrix M ξ)}
      reduced := {ξ | witt_polynomial_data (scaled_symmetric_matrix M ξ)}
      base := fun s ξ => s.1.null (scaled_symmetric_matrix M ξ)
      fibre := fun _ _ => 1
      form := fun s ξ => ((M ^ (8 * triangular_number_plus_one g) : ℕ) : ℂ) • s.1.eval_2 (scaled_symmetric_matrix M ξ)
      denominator := 0
      size := fun ξ => trace_imaginary (scaled_symmetric_matrix M ξ)
      isOpen := positive_def_set_is_open
      isPreconnected := positive_def_set_is_preconnected
      h_reduced_subset := fun ξ hξ => witt_polynomial_data.symm_implies hξ
      floor_scaled_value_in_interval := fun ξ hξ t ht => positive_def_preserved_under_imag_shift hξ ht
      bounded_expansion_exists := fun s b => ⟨_, null_bound_property hM s.1 b⟩
      h_bounded_order_expansion := fun _ _ => ⟨0, unit 0⟩
      scaled_bounded := fun s f => ⟨_, (scaled_bounded hM s.1 f).congr fun _ _ => (one_mul _).symm⟩
      conjugate := fun s s' ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₃⟩ := s'.2.1 Ω h₁
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.1
        obtain ⟨c, hc, e₁, e₂⟩ := null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₃ (M ^ (8 * triangular_number_plus_one g) : ℕ)
        exact ⟨index_map_x, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      reduce := fun s ξ hξ => by
        obtain ⟨Ω, h₁, h₃⟩ := s.2.2 _ hξ
        obtain ⟨W, k₁, k₂⟩ := exists_scaling_with_height_bound h₁
        obtain ⟨t, k₃, k₄⟩ := refl_trans_gen_implies hM h₂ h₁ k₂
        obtain ⟨index_map_x, rfl⟩ := sym2_to_matrix_surjective hM k₁.symm
        obtain ⟨c, hc, e₁, e₂⟩ := null_proportional_under_equiv_matrix_quadratic_forms_3 h₃ k₄ (M ^ (8 * triangular_number_plus_one g) : ℕ)
        exact ⟨⟨t, k₃⟩, index_map_x, k₁, c, 1, hc, one_ne_zero, e₁, (one_smul _ _).symm, by rw [e₂, pow_zero, mul_one]⟩
      upper := ⟨M ^ 2 * (2 * g + 2) * (4 * (g + 1).factorial), tower_bound_b g M,
        {ξ | imaginary_part_lower_bound_matrix_quadratic_forms (1 / (4 * (g + 1).factorial : ℕ)) (scaled_symmetric_matrix M ξ)},
        fun ξ hξ x => le_trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num)
          (Finset.sum_nonneg fun i _ => mul_self_nonneg _)) (im _ hξ x),
        fun ξ hξ => imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) hξ, fun ξ hξ B hB t ht => (im _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation hB ht,
        fun s ξ hξ => ⟨(norm_bounds_under_smallness hM s.1 hξ).1, fun _ => norm_one.trans_le one,
          (norm_bounds_under_smallness hM s.1 hξ).2⟩⟩
      lower := fun s ξ hξ => by
        obtain ⟨b, hb⟩ := witt_polynomial_data.exists_bounded_evaluation hξ hL
        obtain ⟨a, rfl⟩ := s.1.surjective b
        exact ⟨⟨a, hb.trans_eq (null_norm_identity_matrix_quadratic_forms hM _ (witt_polynomial_data.symm_implies hξ) a).symm⟩, (), by norm_num⟩
      compact := fun t => ⟨_, preimage_of_compact_is_compact_matrix_quadratic_forms_3 hM (symm_matrix_set_isCompact g t), fun ξ hξ => hξ.1.symm_implies,
        fun ξ hξ k => ⟨hξ, k⟩⟩
      reduced_bound := fun s ξ hξ u _ v hd _ => by
        refine sym2_to_matrix_injective hM (witt_polynomial_data.symmetric_perturbation_is_zero hξ hL (operator_symmetry v) (c := u) fun b => ?_)
        obtain ⟨a, rfl⟩ := s.1.surjective b
        have p := phase_and_c_unit_norm hM s.1 a (s.1.map a)
        have p0 : s.1.phase a * bilinear_form_evaluation_matrix_quadratic_forms (s.1.map a) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_mul, p.1, p.2]
          norm_num
        have k := (hd a).const_mul (s.1.phase a * bilinear_form_evaluation_matrix_quadratic_forms (s.1.map a))⁻¹
        simp only [phase_map_structure_matrix_quadratic_forms_2.null, twisted_eval_symmetric_case (operator_symmetry _), ← mul_assoc (s.1.phase a),
          mul_left_comm u, inv_mul_cancel_left₀ p0] at k
        simpa only [operator_linearity_matrix_quadratic_forms] using k }
  have c₂ : Fintype.card (connected_decomposition_group_action (Fin g) M) = M ^ (2 * g) := by simp [two_mul, pow_add]
  have c₃ : M ^ (2 * g) ≤ M ^ (2 * g * triangular_number_plus_one g) :=
    Nat.pow_le_pow_right hM.bot_lt (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have sized : X.conditions (tower_bound_b g M) :=
    { card := ⟨(sym2_card_le_succ_sq g).trans two, by unfold tower_bound_b; omega, Nat.one_le_cast.1 one, by
        rw [Fintype.card_fun, option_card_eq_succ_matrix_quadratic_forms, show Fintype.card (derivation_rank_kernel_structure g M) = _ from c₂, ← pow_mul, tower_bound_b]
        omega, by rw [← Nat.card_eq_fintype_card, tower_bound_b]; omega⟩
      degree := by simp [X]
      base := fun s a => null_bound_property hM s.1 a
      fibre := fun _ _ => unit _
      form := fun s f => (scaled_bounded hM s.1 f).congr fun _ _ => (one_mul _).symm
      upper := fun ξ hξ B hB t ht => by
        have k := (im _ hξ).shift mv_poly_ring_weighted_homogeneity_frobenius_approximation (le_trans (by unfold tower_bound_b; omega) hB) ht
        exact ⟨imaginary_part_lower_bound_matrix_quadratic_forms.sign_of_bool (by positivity) k, fun s => ⟨(norm_bounds_under_smallness hM s.1 k).1,
          fun _ => norm_one.trans_le one, (norm_bounds_under_smallness hM s.1 k).2⟩⟩ }
  obtain ⟨s, s₁, s₂⟩ := phase_map_structure_matrix_quadratic_forms_2.exists_special (g := g) (M := M)
  refine ⟨_, _, X, sized, fun χ hχ => ⟨12 ^ (2 * (g + 1).factorial * g), fun t ξ hξ => ?_⟩,
    ⟨(1 / 2 * (1 / M ^ 2) ^ triangular_number_plus_one g) ^ 4, by positivity, fun t ξ hξ => ?_⟩,
    ⟨s, s₁⟩, (M ^ (8 * triangular_number_plus_one g) : ℕ), fun Ω sym_implies => ?_⟩
  · obtain ⟨a, ha⟩ := t.1.symmetric_approximation_existence χ hχ (scaled_lattice_vector_matrix_quadratic_forms_2 4 (1, 0)) ⟨_, sub_zero _⟩
    exact ⟨a, (null_norm_identity_matrix_quadratic_forms hM _ (witt_polynomial_data.symm_implies hξ) _).trans_le (witt_polynomial_data.norm_bound_exponential_decay hξ ha)⟩
  · obtain ⟨f, hf⟩ := low _ hξ
    obtain ⟨f, rfl⟩ := t.1.surjective.comp_left f
    refine ⟨f, ?_⟩
    change _ * Real.exp (-(_ * trace_imaginary (scaled_symmetric_matrix M ξ))) ≤ ‖((M ^ (8 * triangular_number_plus_one g) : ℕ) : ℂ) • t.1.eval_2 (scaled_symmetric_matrix M ξ) f‖
    rw [norm_smul, frame_norm_fourth_power hM _ (witt_polynomial_data.symm_implies hξ), Complex.norm_natCast]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (pow_pos hM.bot_lt _)))
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (by positivity) hf 4)
    rw [mul_pow _ (Real.exp _), ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  · obtain ⟨ξ, rfl⟩ := sym2_to_matrix_surjective hM sym_implies.1
    exact ⟨ξ, sym_implies, (s₂ _).1, rfl, congrArg (((M ^ (8 * triangular_number_plus_one g) : ℕ) : ℂ) • ·) (s₂ _).2⟩

end matrix_quadratic_forms
