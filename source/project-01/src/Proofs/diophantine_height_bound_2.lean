import Proofs.elliptic_torsion_degree_four
import Proofs.canonical_height_bound

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace diophantine_height_inequalities
open height_comparison_framework height_comparison_framework.valuation_compatible_data Polynomial NumberField Finset Module Height
open scoped Classical

def small_values_implies_degree_bound (de : ℕ) (B D η : ℝ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de),
  (∃ T : Finset (Option K), B < (T.card : ℝ) ∧ ∀ x ∈ T, dynamical_height f x ≤ η * size f) →
    size f ≤ D * (finrank ℚ K : ℝ) * (1 + Real.log |((discr K : ℤ) : ℝ)|)

def small_value_count_bound (de c : ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
  (∀ x ∈ T, dynamical_height f x ≤ size f / (c * finrank ℚ K ^ 1080 : ℕ)) → T.card ≤ c * finrank ℚ K ^ 1080

theorem injective_fderiv_existence_diophantine_height_inequalities : limit_height_properties := instance_m0.implication_chain_14 instance_m0.m0 (instance_m0.rho_inv_mul_eq_one anonymous_instance_construction.four_element_fin_vector instance_m0.m0)

theorem divisibility_condition_holds : valuation_integral_closure_convergence := instance_m0.galois_division_valuation instance_m0.m0 injective_fderiv_existence_diophantine_height_inequalities

theorem size_preserving_reduction_exists : size_preserving_reduction := instance_m0.injective_derivative_and_divisibility_imply_size_preserving_reduction injective_fderiv_existence_diophantine_height_inequalities divisibility_condition_holds

private theorem parametric_inequality_bound_diophantine_height_inequalities {s d w p C B : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s) (hC : 1 ≤ C) (hB : 0 < B) (hw : 1024 * d ≤ w)
    (hw' : 4 * C * B ≤ w) (hp : 1 ≤ p) (h : s ≤ B * d * (1 + d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5) + 2 * p))) :
    120 * (2 * C * s) ≤ w ^ 7 * p := by
  have period_matrix_col0 : 1024 ≤ w := by linarith
  have downward_map : d ≤ w := by linarith
  have a : B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) ≤ s / 2 := by
    rw [show B * d * (d ^ 2 * (d ^ 2 * (2 * C * s / d / w ^ 5))) = 4 * C * B * d ^ 4 / w ^ 5 * (s / 2) by
      field_simp; ring]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 ?_)
    calc 4 * C * B * d ^ 4 ≤ w * w ^ 4 := by gcongr
      _ = _ := by ring
  have b : d * (1 + d ^ 2 * (2 * p)) ≤ w * (w ^ 2 * p + w ^ 2 * (2 * p)) := by
    gcongr
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hp
  have c : s ≤ 6 * B * (w ^ 3 * p) := by nlinarith [mul_le_mul_of_nonneg_left b hB.le]
  calc 120 * (2 * C * s) ≤ 120 * (2 * C * (6 * B * (w ^ 3 * p))) := by gcongr
    _ = 360 * 1 * (4 * C * B) * (w ^ 3 * p) := by ring
    _ ≤ w * w ^ 2 * w * (w ^ 3 * p) := by
        gcongr
        · linarith
        · exact one_le_pow₀ (by linarith)
    _ = _ := by ring

theorem filter_by_relation {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : diophantine_approximation_property_main_implication_chains de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (sigma_tendsto_at_top : small_values_implies_degree_bound de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) (K : Type) [Field K] [NumberField K]
    (f : coprime_homogeneous_pair K de) (T : Finset (Option K)) (i W : ℕ) (hW : W = de ^ i) (h₀ : (c₀ + 1024) * finrank ℚ K ≤ W)
    (log_height_upper_bound_height_bounds_and_monotonicity : weight_function_sieve_bilinear_intersection_axioms f ≤ 2 * size f) (sum_is_type_fn : ∀ x ∈ T, dynamical_height f x ≤ size f / W ^ 1000)
    (coefficient_true_branch : ∀ σ σ' : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic, σ ≠ σ' → ¬ section_data σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)) :
    T.card ≤ W ^ 1041 := by
  obtain ⟨power_eight_le_two_pow, hypotheses_implication_chain, -⟩ := anonymous_instance_construction.master_hypotheses_conclusion
  have injective_derivative_and_divisibility_imply_size_preserving_reduction := size_preserving_reduction_exists
  have d0 : 0 < finrank ℚ K := finrank_pos
  have d1 : (1 : ℝ) ≤ finrank ℚ K := by exact_mod_cast d0
  have hs := (injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K f ∅).1
  have n₁ : c₀ + 1024 ≤ W := (Nat.le_mul_of_pos_right _ d0).trans h₀
  have n₂ : 1024 * finrank ℚ K ≤ W := (Nat.mul_le_mul_right _ (by omega)).trans h₀
  have w₁ : B + 4 * C * D + η⁻¹ ≤ W := hc₀.trans (Nat.cast_le.2 (by omega))
  have period_matrix_col0 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have p₁ : 0 < 4 * C * D := by positivity
  have p₂ : 0 < η⁻¹ := inv_pos.2 hη
  by_cases hc : B < T.card
  swap
  · have : T.card ≤ W := by exact_mod_cast (not_lt.1 hc).trans (show B ≤ (W : ℝ) by linarith)
    exact this.trans (Nat.le_self_pow (by norm_num) _)
  have b := sigma_tendsto_at_top K f ⟨T, hc, fun x hx => (sum_is_type_fn x hx).trans (by
    rw [div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hη ?_) (by linarith)
    exact le_trans (by linarith) (le_self_pow₀ period_matrix_col0 (by norm_num)))⟩
  have l := power_eight_le_two_pow K (W ^ 513) _ (by have : 0 ≤ size f := by linarith
                                                     positivity) coefficient_true_branch
  have k := parametric_inequality_bound_diophantine_height_inequalities (p := (W : ℝ) ^ 513) (w := W) d1 (by linarith : 0 ≤ size f) hC hD (by exact_mod_cast n₂) (by linarith)
    (one_le_pow₀ period_matrix_col0) (b.trans (by
      rw [Nat.cast_pow] at l
      gcongr))
  have nat_equiv_unit_finsupp : 2 * C * size f / finrank ℚ K * finrank ℚ K = 2 * C * size f := div_mul_cancel₀ _ (by linarith)
  have i0 : 1 ≤ i := Nat.pos_of_ne_zero fun h => by rw [h, pow_zero] at hW; omega
  obtain ⟨g, hg, m_theorem⟩ := (sup K f (2 * C * size f / finrank ℚ K) (by rw [nat_equiv_unit_finsupp]; nlinarith)).1 (i * 520) (by omega)
  have h_finset_exists : de ^ (i * 520) = W ^ 520 := by rw [pow_mul, ← hW]
  have := hypotheses_implication_chain K _ (de ^ (i * 520)) T.eraseNone (by rw [nat_equiv_unit_finsupp]; nlinarith)
    (by rw [nat_equiv_unit_finsupp, h_finset_exists, Nat.cast_pow]; exact k.trans (le_of_eq (by rw [← pow_add]))) ⟨g, hg, fun x hx => m_theorem x (by
      have a : ratio_le_sum_cross f ![x, 1] ≤ size f / W ^ 1000 := sum_is_type_fn (some x) (mem_eraseNone.1 hx)
      have a' : size f / (W : ℝ) ^ 1000 ≤ size f / W ^ 520 :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (pow_le_pow_right₀ period_matrix_col0 (by norm_num))
      rw [Set.mem_ofPred_eq, nat_equiv_unit_finsupp, h_finset_exists, Nat.cast_pow]
      have a'' := (le_div_iff₀' (by positivity)).1 (a.trans a')
      nlinarith)⟩
  rw [h_finset_exists, ← pow_mul, card_eraseNone_eq_card_erase] at this
  have e := pred_card_le_card_erase (s := T) (a := none)
  have : 65 * W ^ (520 * 2) ≤ W ^ 1041 := by
    rw [pow_succ' W 1040]; exact Nat.mul_le_mul_right _ (by omega)
  omega

theorem exists_for_large_bound {de c₀ : ℕ} {C B D η : ℝ} (hde : 2 ≤ de) (hC : 1 ≤ C) (sup : diophantine_approximation_property_main_implication_chains de C) (hB : 0 < B) (hD : 0 < D)
    (hη : 0 < η) (sigma_tendsto_at_top : small_values_implies_degree_bound de B D η) (hc₀ : B + 4 * C * D + η⁻¹ ≤ c₀) :
    small_value_count_bound de (2 * (de * (c₀ + 1024)) ^ 1080) := by
  have t := instance_m0
  have injective_derivative_and_divisibility_imply_size_preserving_reduction := size_preserving_reduction_exists
  have ha := filter_by_relation hde hC sup hB hD hη sigma_tendsto_at_top hc₀
  have hb := t.main_descent_theorem_main_implication_chains anonymous_instance_construction.master_hypotheses_conclusion.2.2 t.m0 injective_fderiv_existence_diophantine_height_inequalities divisibility_condition_holds t.transfer_integral_closure (t.base_change_height_relations t.m0 t.m1 injective_fderiv_existence_diophantine_height_inequalities) (t.pair_descent t.m0)
    (t.analytic_range_cont t.m0) t.f1 t.f2 injective_derivative_and_divisibility_imply_size_preserving_reduction de C hde hC sup
  set c₁ := c₀ + 1024 with hc₁
  obtain ⟨A, hA⟩ : ∃ A, A = (de * c₁) ^ 1080 := ⟨_, rfl⟩
  have e_two_arg_function : 0 < A := by rw [hA]; exact pow_pos (Nat.mul_pos (by omega) (by omega)) _
  rw [← hA]
  suffices h : ∀ (d : ℕ) (K : Type) [Field K] [NumberField K] (f : coprime_homogeneous_pair K de) (T : Finset (Option K)),
      finrank ℚ K = d → (∀ x ∈ T, dynamical_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ)) → T.card ≤ 2 * A * d ^ 1080 from
    fun K _ _ f T hT => h _ K f T rfl hT
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro K _ _ f₀ T₀ hd hT₀
  obtain ⟨hs, f, T, e₁, e₂, e₃, e₄⟩ := injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K f₀ T₀
  have d0 : 0 < d := hd ▸ finrank_pos
  have hT : ∀ x ∈ T, dynamical_height f x ≤ size f / (2 * A * d ^ 1080 : ℕ) := fun x hx => by
    obtain ⟨y, hy, e⟩ := e₄ x hx
    rw [e, e₁]; exact hT₀ y hy
  have s0 : 0 ≤ size f := by rw [e₁]; exact (Nat.cast_nonneg _).trans hs
  rw [← e₃]
  obtain ⟨W, hW⟩ : ∃ W, W = de ^ (Nat.log de (c₁ * d) + 1) := ⟨_, rfl⟩
  have W₁ : c₁ * d ≤ W := by rw [hW]; exact (Nat.lt_pow_succ_log_self (by omega) _).le
  have W₂ : W ≤ de * c₁ * d := by
    rw [hW, pow_succ', mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (Nat.mul_pos (by omega) d0).ne')
  have trivial_type_class : 0 < W := lt_of_lt_of_le (Nat.mul_pos (by omega) d0) W₁
  have W₃ : ∀ j ≤ 1080, W ^ j ≤ A * d ^ 1080 := fun j hj =>
    (Nat.pow_le_pow_right trivial_type_class hj).trans (by rw [hA, ← mul_pow]; exact Nat.pow_le_pow_left W₂ _)
  have sum_is_type_fn : ∀ x ∈ T, dynamical_height f x ≤ size f / W ^ 1000 := fun x hx => (hT x hx).trans (by
    refine div_le_div_of_nonneg_left s0 (pow_pos (Nat.cast_pos.2 trivial_type_class) _) ?_
    rw [← Nat.cast_pow, Nat.cast_le, mul_assoc]
    have := W₃ 1000 (by norm_num)
    omega)
  rw [mul_assoc]
  by_cases coefficient_true_branch : ∀ σ σ' : K →+* algebraic_closure_Q_galois_stabilizer_arithmetic, σ ≠ σ' → ¬ section_data σ σ' (W ^ 513) (2 * C * size f / finrank ℚ K / W ^ 5)
  · have a := ha K f T _ W hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ sum_is_type_fn coefficient_true_branch
    have b := W₃ 1041 (by norm_num)
    omega
  push Not at coefficient_true_branch
  obtain ⟨σ, σ', hσ, coefficient_true_branch⟩ := coefficient_true_branch
  rcases hb K f T _ W σ σ' hW (by rw [hd]; exact (Nat.mul_le_mul_right _ (by omega)).trans W₁) e₂ sum_is_type_fn hσ coefficient_true_branch with
    a | ⟨K', _, _, f', T', k₁, k₂, k₃⟩
  · have b := W₃ 673 (by norm_num)
    omega
  have h_finrank_pos_8 : 0 < finrank ℚ K' := finrank_pos
  have p : 2 * finrank ℚ K' ^ 1080 ≤ d ^ 1080 := by
    rw [pow_succ' _ 1079, pow_succ' d 1079, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
  have p' : 2 * A * finrank ℚ K' ^ 1080 ≤ A * d ^ 1080 := by
    rw [mul_comm 2 A, mul_assoc]; exact Nat.mul_le_mul_left _ p
  have q := ih _ (by omega) K' f' T' rfl fun x hx => by
    refine (k₃ ((2 * A * d ^ 1080 : ℕ) : ℝ)⁻¹ (inv_nonneg.2 (Nat.cast_nonneg _))
      (fun x hx => by rw [← div_eq_inv_mul]; exact hT x hx) x hx).trans ?_
    rw [← div_eq_inv_mul]
    refine div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K' f' ∅).1)
      (Nat.cast_pos.2 (Nat.mul_pos (by omega) (pow_pos h_finrank_pos_8 _))) (Nat.cast_le.2 (p'.trans ?_))
    rw [mul_assoc]; omega
  have b := W₃ 672 (by norm_num)
  omega

theorem small_value_count_bound.mono {de c c' : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (hc' : c ≤ c') (h : small_value_count_bound de c) :
    small_value_count_bound de c' := fun K _ _ f T hT =>
  (h K f T fun x hx => (hT x hx).trans (div_le_div_of_nonneg_left
    ((Nat.cast_nonneg _).trans (size_preserving_reduction_exists de hde K f ∅).1)
    (Nat.cast_pos.2 (Nat.mul_pos hc (pow_pos finrank_pos _))) (Nat.cast_le.2 (Nat.mul_le_mul_right _ hc')))).trans
      (Nat.mul_le_mul_right _ hc')

theorem small_value_count_bound.card_bound_diophantine_height_inequalities {de c : ℕ} (hde : 2 ≤ de) (h : small_value_count_bound de c) (K : Type) [Field K] [NumberField K]
    (f : coprime_homogeneous_pair K de) (T : Finset (Option K)) (hT : ∀ x ∈ T, is_periodic_point_height_comparison_framework f x) : T.card ≤ c * finrank ℚ K ^ 1080 := by
  have m0 := instance_m0.m0
  have injective_derivative_and_divisibility_imply_size_preserving_reduction := size_preserving_reduction_exists
  have implication_chain_14 := f_is_additive hde
  refine h K f T fun x hx => ?_
  obtain ⟨m, n, hmn, a, ha, e⟩ := hT x hx
  have it : ∀ n, f.H_det_one^[n] (option_to_vector x) ≠ 0 ∧ ratio_le_sum_cross f (f.H_det_one^[n] (option_to_vector x)) = (de : ℝ) ^ n * ratio_le_sum_cross f (option_to_vector x) := by
    intro n
    induction n with
    | zero => exact ⟨valuation_ring_structure.vector_x_one_ne_zero x, by simp⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(m0 K de f).2.2.2.2.2.2.2.1 _ ih.1, by rw [(implication_chain_14 K f _ ih.1).2.2.2.1, ih.2, pow_succ']; ring⟩
  have k := (it n).2
  rw [e, (implication_chain_14 K f _ (it m).1).2.2.2.2.1 a ha, (it m).2] at k
  have lt : (de : ℝ) ^ m < (de : ℝ) ^ n := pow_lt_pow_right₀ (by exact_mod_cast hde) hmn
  have z : ratio_le_sum_cross f (option_to_vector x) = 0 := (mul_eq_mul_right_iff.1 k).resolve_left lt.ne
  rw [map_eval_eq_eval_map, z]
  exact div_nonneg ((Nat.cast_nonneg _).trans (injective_derivative_and_divisibility_imply_size_preserving_reduction de hde K f ∅).1) (Nat.cast_nonneg _)

open forward_invariant_set_structure in
theorem small_value_count_bound.nonmember_lower_bound {de c : ℕ} (hde : 2 ≤ de) (hc : 0 < c) (h : small_value_count_bound de c) (K : Type) [Field K]
    [NumberField K] (f : coprime_homogeneous_pair K de) (x : Option K) (hx : ¬ is_periodic_point_height_comparison_framework f x) :
    size f / (de : ℝ) ^ (2 * c * finrank ℚ K ^ 1080) ≤ dynamical_height f x := by
  have t := instance_m0
  have implication_chain_14 := f_is_additive hde
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (size_preserving_reduction_exists de hde K f ∅).1
  have h := h K f
  have theta_nonvanishing_bound : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h theta_nonvanishing_bound ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, dynamical_height f ((mapped_sub f)^[n] x) = (de : ℝ) ^ n * dynamical_height f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', map_eval_eq_eval_map, mapped_sub.eq_1 f ((mapped_sub f)^[n] x),
        (implication_chain_14 K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (valuation_ring_structure.vector_x_one_ne_zero _))).2.2.2.2.2, (implication_chain_14 K f _ (valuation_ring_structure.vector_x_one_ne_zero _)).2.2.2.1,
        ← map_eval_eq_eval_map, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (mapped_sub f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (implication_chain_14 K f _ (valuation_ring_structure.vector_x_one_ne_zero x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 theta_nonvanishing_bound)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (periodicity_of_doubling_map f x hmn e), card_range] at this
  omega

open forward_invariant_set_structure in
theorem small_value_count_bound.main_result_degree_four {c : ℕ} (h : small_value_count_bound 4 c) (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic] (T : Finset W.toAffine.Point) (hT : ∀ P ∈ T, IsOfFinAddOrder P) :
    T.card ≤ 2 * c * finrank ℚ K ^ 1080 := by
  have h := h.card_bound_diophantine_height_inequalities (by norm_num)
  have it : ∀ (P : W.toAffine.Point) n, (mapped_sub (duplication_map_weierstrass W))^[n] (to_additive_character P.xRep) = to_additive_character (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, duplication_map_is_point_addition, pow_succ', mul_smul, two_smul]
  have a := h K (duplication_map_weierstrass W) (T.image fun P => to_additive_character P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact periodicity_of_doubling_map _ _ hmn (by rw [it, it, e])
  have back : ∀ P : W.toAffine.Point, option_to_vector (to_additive_character P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg option_to_vector (valuation_ring_structure.option_to_value_roundtrip none)
    | some x y h => exact congrArg option_to_vector (valuation_ring_structure.option_to_value_roundtrip (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => to_additive_character P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg option_to_vector (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)


end diophantine_height_inequalities
