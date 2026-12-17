import Mathlib
import Proofs.weierstrass_elliptic_functions
import Proofs.lambda_derivation_vanishing

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

open elliptic_torsion_conjecture.weierstrass_period_bounds elliptic_torsion_conjecture.weierstrass_period_bounds.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem lambda_action_commutes (v w : Fin 4 → ℂ) (b : hermitian_complex_structure) : Λ.adjugate_times_eval v (Λ.adjugate_times_eval w b) = Λ.adjugate_times_eval w (Λ.adjugate_times_eval v b) := by
  have h := congrArg (fun D : Derivation ℂ hermitian_complex_structure hermitian_complex_structure => D b) (lambda_operator_degree_bounds.lambda_v_w_bracket_vanishes Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem det_divisible_sub (v w : Fin 4 → ℂ) : Λ.adjugate_times_eval (v - w) = Λ.adjugate_times_eval v - Λ.adjugate_times_eval w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.det_divisible_add, Z.row_det_smul_homogeneity, neg_one_smul, sub_eq_add_neg]

theorem on_equals_double (i : Fin 4) : Λ.derivation_i i (a2_2 i) = 2 * x_var_high i := by
  have h := lambda_operator_degree_bounds.lambda_i_X_k_formula Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (lambda_operator_degree_bounds.fin_cast_nat_add_inequality i i)] at h
  simpa [a2_2] using h

theorem on_equals_derivative_eval (i : Fin 4) :
    Λ.derivation_i i (x_var_high i) = Polynomial.aeval (a2_2 i) (Polynomial.derivative (Λ.fourier_coefficient i)) := by
  have h := lambda_operator_degree_bounds.lambda_i_X_k_formula Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => lambda_operator_degree_bounds.fin_cast_nat_add_inequality i i e.symm)] at h
  simpa [x_var_high] using h

theorem vanishes_on_discriminant_expression (k i : Fin 4) :
    Λ.derivation_i k (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.fourier_coefficient i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [on_equals_double, on_equals_derivative_eval]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [lambda_operator_degree_bounds.lambda_i_vanishes_on_x_j Λ h, lambda_operator_degree_bounds.lambda_i_vanishes_on_w_j Λ h]
    simp

theorem weierstrass_p_equation (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.adjugate_times_eval v (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.fourier_coefficient i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.derivation_i k) (x_var_high i ^ 2 - Polynomial.aeval (a2_2 i) (Λ.fourier_coefficient i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, vanishes_on_discriminant_expression]
      simp
  exact key Finset.univ

theorem proj_decomposition {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (recurrence_seq J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ recurrence_seq J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (recurrence_seq J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem periodic_mod_lattice (x la : Fin 4 → ℂ) (hla : la ∈ Λ.relation_module) : Λ.teichmuller_product (x + la) = Λ.teichmuller_product x := by
  have hl : ∀ i, la i ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold lattice_relation_data.teichmuller_product
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, lattice_relation_data.shifted_weierstrass_p_weierstrass_height_lattice, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.main_existence_theorem_homogeneous_approximation_4 i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, lattice_relation_data.half_derivative_weierstrass_p, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.main_existence_theorem_homogeneous_approximation_4 i) (x i) ⟨la i, hl i⟩]

theorem aeval_vanishes_on_ideal_after_shift (h_stability_2 : stability_closure) (p : Ideal hermitian_complex_structure) {J : Finset (Fin 4)}
    (h : IsCompl (recurrence_seq J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.relation_module) (hz : z ∈ variety_of_ideal Λ p)
    (hf : nonlattice_tuple Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.teichmuller_product (z + proj h la)) b = 0 := by
  obtain ⟨_, ratio_le_sum_cross⟩ := proj_decomposition h la
  set v := la - proj h la with v_def_2
  have hl : ∀ i, la i ∈ (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [v_def_2]
    abel
  have hfin : nonlattice_tuple Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.main_existence_theorem_homogeneous_approximation_4 i).lattice.add_mem hi (hl i)
  have hmem := h_stability_2 l Λ p z (-v) hz (Submodule.neg_mem _ ratio_le_sum_cross) hfin
  intro b hb
  rw [e, periodic_mod_lattice Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section evaluation_continuity_factorization

variable {l : ℂ} (Λ : lattice_relation_data l)

def primrec_fst_of_tuple (ws : List (Bool × (Fin 4 → ℂ))) (b : hermitian_complex_structure) : hermitian_complex_structure :=
  ws.foldl (fun acc x => Λ.adjugate_times_eval x.2 acc) b

def homogeneous_independent_count_bound (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def good_hypotheses (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem list_append_stream_cons (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : hermitian_complex_structure) :
    primrec_fst_of_tuple Λ (x :: ws) b = primrec_fst_of_tuple Λ ws (Λ.adjugate_times_eval x.2 b) := rfl

theorem list_append_stream_empty_list (b : hermitian_complex_structure) : primrec_fst_of_tuple Λ [] b = b := rfl

theorem count_true_cons_step (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    homogeneous_independent_count_bound (x :: ws) = homogeneous_independent_count_bound ws + if x.1 then 1 else 0 := by
  unfold homogeneous_independent_count_bound
  rw [List.countP_cons]

theorem list_append_stream_beyond_length (ws : List (Bool × (Fin 4 → ℂ))) (a b : hermitian_complex_structure) :
    primrec_fst_of_tuple Λ ws (a + b) = primrec_fst_of_tuple Λ ws a + primrec_fst_of_tuple Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [list_append_stream_cons, list_append_stream_cons, list_append_stream_cons, map_add, ih]

theorem lin_map_smul (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : hermitian_complex_structure) :
    primrec_fst_of_tuple Λ ws (c • b) = c • primrec_fst_of_tuple Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [list_append_stream_cons, list_append_stream_cons, Derivation.map_smul, ih]

theorem lin_map_zero (ws : List (Bool × (Fin 4 → ℂ))) : primrec_fst_of_tuple Λ ws 0 = 0 := by
  simpa using lin_map_smul Λ ws 0 0

theorem apply_list_commutes_with_single_map (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : hermitian_complex_structure) :
    primrec_fst_of_tuple Λ ws (Λ.adjugate_times_eval v b) = Λ.adjugate_times_eval v (primrec_fst_of_tuple Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [list_append_stream_cons, list_append_stream_cons, lambda_action_commutes, ih]

variable (p : Ideal hermitian_complex_structure) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem lin_map_mul_composition (ws : List (Bool × (Fin 4 → ℂ))) (hws : good_hypotheses V W ws) :
    ∀ (t : ℕ) (c b : hermitian_complex_structure), (∀ ws', good_hypotheses V W ws' → homogeneous_independent_count_bound ws' ≤ t → primrec_fst_of_tuple Λ ws' b ∈ p) →
      homogeneous_independent_count_bound ws ≤ t → primrec_fst_of_tuple Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have h_coset_eq : good_hypotheses V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [count_true_cons_step] at hc
    rw [list_append_stream_cons, Derivation.leibniz, smul_eq_mul, smul_eq_mul, list_append_stream_beyond_length]
    refine p.add_mem ?_ ?_
    · refine ih h_coset_eq (t - if x.1 then 1 else 0) c (Λ.adjugate_times_eval x.2 b) (fun ws' ratio_le_sum_cross derivation_valuation_transfer_from_hypotheses => ?_) (by omega)
      rw [← list_append_stream_cons]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact ratio_le_sum_cross y hy
      · rw [count_true_cons_step]
        omega
    · rw [mul_comm]
      exact ih h_coset_eq t (Λ.adjugate_times_eval x.2 c) b hb (by omega)

def bounded_ideal (t : ℕ) : Ideal hermitian_complex_structure where
  carrier := {b | ∀ ws, good_hypotheses V W ws → homogeneous_independent_count_bound ws ≤ t → primrec_fst_of_tuple Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws ratio_le_sum_cross hc
    rw [list_append_stream_beyond_length]
    exact p.add_mem (ha ws ratio_le_sum_cross hc) (hb ws ratio_le_sum_cross hc)
  zero_mem' := by
    intro ws _ _
    rw [lin_map_zero]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws ratio_le_sum_cross hc
    exact lin_map_mul_composition Λ p V W ws ratio_le_sum_cross _ c b hb hc

theorem bounded_ideal_mem_iff {t : ℕ} {b : hermitian_complex_structure} :
    b ∈ bounded_ideal Λ p V W t ↔ ∀ ws, good_hypotheses V W ws → homogeneous_independent_count_bound ws ≤ t → primrec_fst_of_tuple Λ ws b ∈ p := Iff.rfl

theorem bounded_ideal_subset_p {t : ℕ} {b : hermitian_complex_structure} (hb : b ∈ bounded_ideal Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem bounded_ideal_antitone {t t' : ℕ} (h_norm_sq_nonneg : t' ≤ t) {b : hermitian_complex_structure} (hb : b ∈ bounded_ideal Λ p V W t) :
    b ∈ bounded_ideal Λ p V W t' :=
  fun ws ratio_le_sum_cross hc => hb ws ratio_le_sum_cross (hc.trans h_norm_sq_nonneg)

theorem bounded_ideal_mul_by_V {t : ℕ} {v : Fin 4 → ℂ} (ratio_le_sum_cross : v ∈ V) {b : hermitian_complex_structure} (hb : b ∈ bounded_ideal Λ p V W t) :
    Λ.adjugate_times_eval v b ∈ bounded_ideal Λ p V W t := by
  intro ws hws hc
  rw [← list_append_stream_cons Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [count_true_cons_step]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => ratio_le_sum_cross⟩
  · exact hws y hy

theorem filter_step_decreases_level {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : hermitian_complex_structure} (hb : b ∈ bounded_ideal Λ p V W (t + 1)) :
    Λ.adjugate_times_eval w b ∈ bounded_ideal Λ p V W t := by
  intro ws hws hc
  rw [← list_append_stream_cons Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [count_true_cons_step]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end evaluation_continuity_factorization

section section_log_bound

variable {l : ℂ} (Λ : lattice_relation_data l)

theorem filter_step_decreases_level_compl (p : Ideal hermitian_complex_structure) {J : Finset (Fin 4)} (h : IsCompl (recurrence_seq J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.period_range_submodule.map (proj h)) {b : hermitian_complex_structure}
    (hb : b ∈ bounded_ideal Λ p (Stab Λ p) Λ.period_range_submodule (t + 1)) : Λ.adjugate_times_eval x b ∈ bounded_ideal Λ p (Stab Λ p) Λ.period_range_submodule t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, det_divisible_sub, Derivation.sub_apply]
  exact Submodule.sub_mem _ (filter_step_decreases_level Λ p _ _ hw hb)
    (bounded_ideal_antitone Λ p _ _ (Nat.le_succ t) (bounded_ideal_mul_by_V Λ p _ _ (proj_decomposition h w).2 hb))

def multiplicative_submultiplicative (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ hermitian_complex_structure :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.iterated_shift_composition κ (rename_low_vars F)}

theorem spanned_by_two_vectors {w : Fin 4 → ℂ} (hw : w ∈ Λ.period_range_submodule) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.period_matrix_col0 + c1 • Λ.period_matrix_col1 := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, lattice_relation_data.period_matrix_col0, lattice_relation_data.period_matrix_col1,
    mul_comm]

theorem operator_increases_first_exponent (κ : Fin 2 → ℕ) (b : hermitian_complex_structure) :
    Λ.adjugate_times_eval Λ.period_matrix_col0 (Λ.iterated_shift_composition κ b) = Λ.iterated_shift_composition ![κ 0 + 1, κ 1] b := by
  simp only [lattice_relation_data.iterated_shift_composition, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem operator_increases_second_exponent (κ : Fin 2 → ℕ) (b : hermitian_complex_structure) :
    Λ.adjugate_times_eval Λ.period_matrix_col1 (Λ.iterated_shift_composition κ b) = Λ.iterated_shift_composition ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.adjugate_times_eval Λ.period_matrix_col1) (Λ.adjugate_times_eval Λ.period_matrix_col0) := fun x => lambda_action_commutes Λ _ _ x
  simp only [lattice_relation_data.iterated_shift_composition, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem filtered_submodule_step_up (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.period_range_submodule) {b : hermitian_complex_structure}
    (hb : b ∈ multiplicative_submultiplicative Λ F s) : Λ.adjugate_times_eval w b ∈ multiplicative_submultiplicative Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := spanned_by_two_vectors Λ hw
  have hle : multiplicative_submultiplicative Λ F s ≤ (multiplicative_submultiplicative Λ F (s + 1)).comap (Λ.adjugate_times_eval (c0 • Λ.period_matrix_col0 + c1 • Λ.period_matrix_col1)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.adjugate_times_eval (c0 • Λ.period_matrix_col0 + c1 • Λ.period_matrix_col1) (Λ.iterated_shift_composition κ (rename_low_vars F)) ∈ multiplicative_submultiplicative Λ F (s + 1)
    rw [Z.det_divisible_add, Z.row_det_smul_homogeneity, Z.row_det_smul_homogeneity, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, operator_increases_first_exponent, operator_increases_second_exponent]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem filtered_submodule_in_ideal (F : MvPolynomial (Fin 4) ℂ) (p : Ideal hermitian_complex_structure) {s N : ℕ} (hsN : s ≤ N)
    (hp : extended_ideal_taylor_shift_ideal_variety Λ F N ≤ p) {b : hermitian_complex_structure} (hb : b ∈ multiplicative_submultiplicative Λ F s) : b ∈ p := by
  have : multiplicative_submultiplicative Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem iterated_operator_in_ideal (F : MvPolynomial (Fin 4) ℂ) (p : Ideal hermitian_complex_structure) (N : ℕ) (hp : extended_ideal_taylor_shift_ideal_variety Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : good_hypotheses (Stab Λ p) Λ.period_range_submodule ws) :
    ∀ (t s : ℕ) (b : hermitian_complex_structure), homogeneous_independent_count_bound ws ≤ t → b ∈ multiplicative_submultiplicative Λ F s → s + t + 1 ≤ N → primrec_fst_of_tuple Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact filtered_submodule_in_ideal Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have h_coset_eq : good_hypotheses (Stab Λ p) Λ.period_range_submodule ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [count_true_cons_step] at hc
    rw [list_append_stream_cons]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih h_coset_eq (t - 1) (s + 1) _ (by omega) (filtered_submodule_step_up Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [apply_list_commutes_with_single_map]
      exact (hx.2 hx1) _ (ih h_coset_eq t s b (by simpa using hc) hb hst)

theorem filtration_bound_from_ideal (F : MvPolynomial (Fin 4) ℂ) (p : Ideal hermitian_complex_structure) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : extended_ideal_taylor_shift_ideal_variety Λ F ((r + 1) * T') ≤ p) : extended_ideal_taylor_shift_ideal_variety Λ F (r * T') ≤ bounded_ideal Λ p (Stab Λ p) Λ.period_range_submodule (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [list_append_stream_cons, weierstrass_p_equation, lin_map_zero]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine iterated_operator_in_ideal Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem iterated_operator_decreases_filtration (p : Ideal hermitian_complex_structure) {J : Finset (Fin 4)} (h : IsCompl (recurrence_seq J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.period_range_submodule.map (proj h)) :
    ∀ (t : ℕ) (b : hermitian_complex_structure), k ≤ t → b ∈ bounded_ideal Λ p (Stab Λ p) Λ.period_range_submodule t →
      (⇑(Λ.adjugate_times_eval x))^[k] b ∈ bounded_ideal Λ p (Stab Λ p) Λ.period_range_submodule (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun transition_matrix_existence => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact filter_step_decreases_level_compl Λ p h (hx (Nat.succ_pos k)) h1

theorem composite_operator_decreases_filtration (p : Ideal hermitian_complex_structure) {J : Finset (Fin 4)} (h : IsCompl (recurrence_seq J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.period_range_submodule.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : hermitian_complex_structure), (L.map μ).sum ≤ t → b ∈ bounded_ideal Λ p (Stab Λ p) Λ.period_range_submodule t →
      (L.foldr (fun j g => (⇑(Λ.adjugate_times_eval (u j)))^[μ j] ∘ g) id) b ∈
        bounded_ideal Λ p (Stab Λ p) Λ.period_range_submodule (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := iterated_operator_decreases_filtration Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def vanishing_ideal_mvpower_series {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end section_log_bound

end

end elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

namespace elliptic_torsion_conjecture.weierstrass_period_bounds

open elliptic_torsion_conjecture.weierstrass_period_bounds.Z elliptic_torsion_conjecture.weierstrass_period_bounds.lambda_action_and_filtration

theorem weighted_order_lower_bound_from_stability (h_stability_2 : stability_closure) : weighted_order_lower_bound := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : ideal_from_taylor_shifts Λ F (r * T') p J Γ p1 u γ ≤ vanishing_ideal_mvpower_series (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, h_gamma_2⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have h_b_ne_zero_2 := filtration_bound_from_ideal Λ F p T' r hT hp hb
    have h_intro_93 := composite_operator_decreases_filtration Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum h_b_ne_zero_2
    have house_zero_eq_zero_house_function_and_theta_polynomials := aeval_vanishes_on_ideal_after_shift Λ h_stability_2 p h z la hla hz.1 (by rw [h_gamma_2]; exact (hz.2.2 γ hγ).1)
      _ (bounded_ideal_subset_p Λ p _ _ h_intro_93)
    rw [h_gamma_2] at house_zero_eq_zero_house_function_and_theta_polynomials
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.teichmuller_product (z + γ))).toRingHom (iterated_derivation_apply_taylor_shift_ideal_variety (fun j => Λ.adjugate_times_eval (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, iterated_derivation_apply_taylor_shift_ideal_variety]
    rw [house_zero_eq_zero_house_function_and_theta_polynomials, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end elliptic_torsion_conjecture.weierstrass_period_bounds

