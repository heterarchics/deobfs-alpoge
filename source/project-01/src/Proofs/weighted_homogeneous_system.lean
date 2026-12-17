import Proofs.height_bound_conjectures
import Proofs.polynomial_coefficient_bounds

noncomputable section
namespace bounded_height_framework_2.additive_point_functor
open NumberField Height MvPolynomial Module bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure bounded_height_framework_2.V.primcodable_structure.height_bound_implication_chain
open bounded_height_framework_2.V.height_bound_system elimination_height_bounds
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller
open System
open bounded_height_framework_2.V.four_distinct_indices.polynomial_coefficient_bounds_4
open Fintype (card)

private def fin2_decompose {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem injective_outside_range {n : ℕ} : Function.Injective (fin2_decompose (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [fin2_decompose]

private def extend_option_to_sum {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem compose_elim_rename_id {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    extend_option_to_sum y ∘ fin2_decompose = y := by
  funext o
  cases o <;> rfl

private theorem logHeight_preserved_under_elim {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (extend_option_to_sum y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : extend_option_to_sum y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← compose_elim_rename_id y]
    exact logHeight_comp_le _ _

private theorem weighted_homogeneous_iff_homogeneous_single {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def build_system_from_homogeneous_poly {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename fin2_decompose Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (weighted_homogeneous_iff_homogeneous_single _ _).mpr hΦ.rename_isHomogeneous⟩

private def indicator_or_value_vector {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3 {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem det_equals_elim {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => indicator_or_value_vector w s (option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3 o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => indicator_or_value_vector w s (option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3 none t)) = 1 := by
      ext s t; simp [indicator_or_value_vector, option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => indicator_or_value_vector w s' (option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3 (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [indicator_or_value_vector, option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [indicator_or_value_vector, option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem system_solution_from_partial_derivatives {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (build_system_from_homogeneous_poly Φ hΦ).valid_induction_hypothesis (extend_option_to_sum y)
      (indicator_or_value_vector fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have fderiv_of_smooth_map_differentiable : ∀ o, aeval (extend_option_to_sum y) (pderiv (fin2_decompose o) (rename fin2_decompose Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename injective_outside_range, aeval_rename, compose_elim_rename_id]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (extend_option_to_sum y) (rename fin2_decompose Φ) = 0
    rw [aeval_rename, compose_elim_rename_id, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (extend_option_to_sum y) (pderiv (Sum.inr ()) (rename fin2_decompose Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (fderiv_of_smooth_map_differentiable none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, indicator_or_value_vector _ s l *
      aeval (extend_option_to_sum y) (pderiv l (rename fin2_decompose Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [indicator_or_value_vector, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = fin2_decompose (some s) from rfl, fderiv_of_smooth_map_differentiable,
      show (Sum.inr default : Fin n ⊕ Unit) = fin2_decompose none from rfl, fderiv_of_smooth_map_differentiable]
    field_simp
    ring

private theorem logHeight_neg_one_is_zero {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem aeval_smul_homogeneous_height_bound_conjectures_and_lattice_reduction {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem nonneg_tower_growth_height_inequalities (f_is_additive : degree_function_properties) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ auxiliary_bound_gaussian_theta_transformations B F := by
  obtain ⟨h1, h2, -⟩ := (f_is_additive F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem subadditive_bound (f_is_additive : degree_function_properties) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : auxiliary_bound_gaussian_theta_transformations A F + B ≤ auxiliary_bound_gaussian_theta_transformations (A + B + 1) F := by
  obtain ⟨hA1, hA, h_key_result⟩ := (f_is_additive F).2 A
  obtain ⟨spectrum_map_comp_4, hC, -⟩ := (f_is_additive F).2 (A + B + 1)
  have hmono := h_key_result (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * height_bound_threshold A F ≤ A * height_bound_threshold (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * height_bound_threshold (A + B + 1) F :=
    mul_le_mul_of_nonneg_left spectrum_map_comp_4 (by positivity)
  nlinarith

theorem conjecture_B_height_bound : conjecture_B := by
  intro f_is_additive E G hG option_eval_helper quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      bounded_height_number_field_conditions (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have height_bound_with_discriminant_height_and_lattice_definitions := logHeight_nonneg x
  have valuation_compat_3 : (0 : ℝ) ≤ finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (nonneg_tower_growth_height_inequalities f_is_additive _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at valuation_compat_3 ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, coeff_bound_variable_coefficient_bound_shift (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have height_of_finite_family_nonneg : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, aeval_smul_homogeneous_height_bound_conjectures_and_lattice_reduction hΦ, hx, mul_zero]
  have h_aeval_pderiv_eq : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    aeval_smul_homogeneous_height_bound_conjectures_and_lattice_reduction hΦ.pderiv t x
  have pderiv_ne_zero : aeval y (pderiv none Φ) ≠ 0 := by
    rw [h_aeval_pderiv_eq]
    exact mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero height_of_finite_family_nonneg (hz s)
  have log_height_eq_2 : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [h_aeval_pderiv_eq, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ height_of_finite_family_nonneg)]
  have log_height_eq : logHeight y = logHeight x := logHeight_smul_eq_logHeight x height_of_finite_family_nonneg
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := build_system_from_homogeneous_poly Φ hΦ with hS
  set x' := extend_option_to_sum y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.lead_is_section lead := fun _ => rfl
  have hyp : S.valid_induction_hypothesis x' (indicator_or_value_vector w) := system_solution_from_partial_derivatives hΦ y hyΦ pderiv_ne_zero
  have hN : S.is_normalized_x lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have h_card_sum_3 : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', intertwining_structured_decomposition_partition_3⟩ := option_eval_helper S lead hl F x' (indicator_or_value_vector w) hyp hN
  have homogeneous_poly_norm_bound_variety_ideal_tools : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.tangent_determinant (indicator_or_value_vector w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => indicator_or_value_vector w s (option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3 o t)).det) := by
      funext o
      cases o with
      | none => simp [det_equals_elim, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, det_equals_elim, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ pderiv_ne_zero]
    refine (logHeight_mul_le _ _).trans ?_
    rw [logHeight_neg_one_is_zero, zero_add]
    exact logHeight_comp_le (fun o => (⟨option_to_sum_injection_height_bound_conjectures_and_lattice_reduction_3 o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.tangent_determinant (indicator_or_value_vector w))
  have h_claim : ∀ β', log_height_by_label S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have house_one_le_one_house_function_and_theta_polynomials : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have h_log_height_eq_3 : logHeight x' = logHeight x := (logHeight_preserved_under_elim y).trans log_height_eq
  set e := variable_reindex_equiv S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.independent_pair_structure lead ⊕ (non_lead_vars S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, h_card_sum_3]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, bounded_height_number_field_conditions (2 ^ 2 ^ g') (rho_polynomial_image S lead i) := by
    rintro (s | i)
    · exact variable_minus_one_bounded_polynomial_coefficient_bounds_3 Nat.one_le_two_pow _
    · exact height_rename_height_degree_bounds_2 e.injective (height_rename_height_degree_bounds_2 injective_outside_range (poly_degree_monotone_algebraic_independence_bounding hb hgg))
  rcases quot g' (S.independent_pair_structure lead) (non_lead_vars S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (rho_polynomial_image S lead) (edge_linear_poly e x') (edge_indicator_poly e x') hcard hρ (valuation_bound_on_pair hg2 e x') F
    (x' ∘ e.symm) (fun s => indicator_or_value_vector w s.1 ∘ e.symm) (edge_ratio_value x')
    (cross_ratio_coefficient x' fun s => indicator_or_value_vector w s.1)
    (reindexed_system_satisfies S lead x' (indicator_or_value_vector w) hyp hN) (nonvanishing_and_ratio_identity e x')
    (fun s => derivative_expansion_formula_polynomial_coefficient_bounds_3 e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, h_alg_indep_apply, h_second_component_25, h_remaining_23⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have h_nonvanishing_9 := homogenize_is_homogeneous_height_bound_specialization s₀ P
    refine ⟨homogenize_height_bound_specialization s₀ P, P.totalDegree,
      homogenize_rename_nonzero s₀ (fun s hs h => hs h.symm) h_alg_indep_apply, h_nonvanishing_9, ?_, ?_⟩
    · refine ⟨h_nonvanishing_9.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (h_second_component_25.1.trans hE)), ?_⟩
      exact (homogenize_coeff_sum_bound_polynomial_coefficient_bounds_3 s₀ P).trans
        ((injective_rename_preserves_coeff_nat_abs_sum Subtype.val_injective H').le.trans
          (h_second_component_25.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (homogenize_height_bound_specialization s₀ P) = 0 := by
        rw [homogenize_eval_preserved s₀ P _ hy1, hP, aeval_rename]
        have h_generic : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (variable_reindex_symm_inl_lead S lead s)).symm
        rw [h_generic]
        exact h_remaining_23
      have aeval_homogeneous_scalar_mul_polynomial_kernel_quotient := aeval_smul_homogeneous_height_bound_conjectures_and_lattice_reduction h_nonvanishing_9 t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at aeval_homogeneous_scalar_mul_polynomial_kernel_quotient
      exact (mul_eq_zero.mp aeval_homogeneous_scalar_mul_polynomial_kernel_quotient.symm).resolve_left (pow_ne_zero _ height_of_finite_family_nonneg)
  · right
    let idx : S.Frame → S.independent_pair_structure lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have bilinear_form_sub_left : height_sum_diophantine_approximation_framework_2_2 (S.frame_determinant_system_frame lead x' (indicator_or_value_vector w)) (S.frame_ratio lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => house_one_le_one_house_function_and_theta_polynomials l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, h_card_sum_3, nsmul_eq_mul]
            push_cast
            ring
    have h_log_height_nonneg : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ h_log_height_nonneg
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h_reindex_equiv : ∑ s, log_height_by_label S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [h_claim, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have wronskian_valuation_bounds : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [h_card_sum_3]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have h_height_error_eq : (finrank ℚ F : ℝ) * auxiliary_bound_gaussian_theta_transformations (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * auxiliary_bound_gaussian_theta_transformations (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (subadditive_bound f_is_additive (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [log_height_eq_2]
    rw [h_reindex_equiv, h_log_height_eq_3] at intertwining_structured_decomposition_partition_3
    rw [h_log_height_eq_3] at hε
    linarith

end bounded_height_framework_2.additive_point_functor
