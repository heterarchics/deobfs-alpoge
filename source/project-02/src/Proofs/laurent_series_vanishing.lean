import Proofs.seminorm_closure_implications

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds

open coefficient_bundle
open HahnSeries (single)

section Exponential

private theorem square_le_ex_succ_hahn_series_coefficients_and_embeddings (y : ℕ) : (y + 2) ^ 2 ≤ ex y :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem ex_lower_bound_linear_8 (y : ℕ) : 8 * y ≤ ex y := by
  have := square_le_ex_succ_hahn_series_coefficients_and_embeddings y
  zify at this ⊢
  nlinarith [sq_nonneg ((y : ℤ) - 2)]

private theorem tower_exponent_is_monotone : Monotone ex := fun x y h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem ex_iterate_monotone_hahn_series_coefficient_bounds (s : ℕ) {m n : ℕ} (h : m ≤ n) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have := ex_lower_bound_linear_8 (ex^[n] s)
    omega

end Exponential

variable {R : Type} [CommRing R] {g : ℕ}

section valuation_height_bounds_2

private def has_vanishing_negative_coefficients (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem has_vanishing_negative_coefficients.coeff_zero_below_vanishing_bound {N : ℕ} {y : R⸨X⸩} (h : has_vanishing_negative_coefficients N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem iso_preserves_vanishing_negative_coefficients {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : has_vanishing_negative_coefficients N y) : has_vanishing_negative_coefficients N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.coeff_zero_below_vanishing_bound m (by omega)).1 _ (by omega)

private theorem count_nonmembers_equals_g {G : Finset ℕ} (hG : schwarz_condition g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem nth_complement_not_in_set (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite G.finite_toSet.infinite_compl n

private theorem nth_complement_bounded {G : Finset ℕ} (hG : schwarz_condition g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_nonmembers_equals_g hG]; exact a.2)

private theorem nth_complement_injective (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective G.finite_toSet.infinite_compl).eq_iff.trans Fin.val_inj

private theorem nth_complement_surjective_below_bound {G : Finset ℕ} (hG : schwarz_condition g G) {k : ℕ} (hk : k ∉ G)
    (transfer_prop_a : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, count_nonmembers_equals_g hG ▸ Nat.count_strict_mono hk transfer_prop_a⟩, Nat.nth_count hk⟩

private theorem config_cardinality_condition {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) : schwarz_condition g C.cardinality_delta_norm_bounds :=
  ⟨hC.card, hC.range⟩

private theorem config_element_in_ring (C : step_function_structure_matrix_step_filtration_foundations R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem canonical_basis_is_truncated {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {j N : ℕ} (hj : j ∉ C.cardinality_delta_norm_bounds)
    (h_power_eq_3 : j < N) (hN : 2 * g ≤ N) : has_vanishing_negative_coefficients N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.valuation_subring_span_decomposition j hj k hk', hjk]

private theorem vanishing_on_complement_implies_zero_jacobian_chart_compatibility_lifting {C : step_function_structure_matrix_step_filtration_foundations R g} (hB : ring_span_characterization) (hC : C.good_hypotheses) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.cardinality_delta_norm_bounds, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.cardinality_delta_norm_bounds
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem laurent_basis_coeff_neg {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) (l : ℕ) {k : ℕ} (hk : k ∉ C.cardinality_delta_norm_bounds) :
    (C.f l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
  by_cases hl : l ∈ C.cardinality_delta_norm_bounds
  · rw [hC.zero l hl, HahnSeries.coeff_zero]
    split_ifs with h
    · subst h
      exact absurd hl hk
    · rfl
  · exact hC.valuation_subring_span_decomposition l hl k hk

end valuation_height_bounds_2

section l_function_analytic

private theorem laurent_mul_vanishing {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ n < a, x.coeff n = 0)
    (hy : ∀ n < b, y.coeff n = 0) : ∀ n < a + b, (x * y).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun nat_log_eval hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : nat_log_eval.1 < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem laurent_derivative_vanishing {y : R⸨X⸩} {a : ℤ} (hy : ∀ n < a, y.coeff n = 0) :
    ∀ n < a - 1, (LaurentSeries.derivative R y).coeff n = 0 := by
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by push_cast; omega), smul_zero]

end l_function_analytic

section Identities

variable {C C' : step_function_structure_matrix_step_filtration_foundations R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private def transition_matrix_def_jacobian_chart_compatibility_lifting (C : step_function_structure_matrix_step_filtration_foundations R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem iso_maps_basis_to_target_ring {μ : Rˣ} (hiso : C.matroid_isomorphism C' μ Φ) (l : ℕ) : Φ (C.f l) ∈ C'.ring := by
  rw [← hiso.2]
  exact Subalgebra.mem_map.2 ⟨_, config_element_in_ring C l, rfl⟩

private theorem target_basis_via_adjugate (hB : ring_span_characterization) (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) (hiso : C.matroid_isomorphism C' 1 Φ)
    {t : R} (ht : C.unnamed_integral_covering_and_lifting Φ C'.cardinality_delta_norm_bounds * t = 1) (b : Fin g) :
    C'.f (Nat.nth (· ∉ C'.cardinality_delta_norm_bounds) b) = ∑ a : Fin g,
      (t * (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds).adjugate b a) • Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a)) := by
  rw [← sub_eq_zero]
  refine vanishing_on_complement_implies_zero_jacobian_chart_compatibility_lifting hB hC' (sub_mem (config_element_in_ring C' _) (sum_mem fun a _ =>
    integral_covering_and_lifting.subalgebra_closed_under_smul_from_base _ _ (iso_maps_basis_to_target_ring hiso _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases transfer_prop_a : k < 2 * g
  · obtain ⟨b', rfl⟩ := nth_complement_surjective_below_bound (config_cardinality_condition hC') hk transfer_prop_a
    have hM : ∑ a : Fin g, t * (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds).adjugate b a *
        (Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a))).coeff (-(Nat.nth (· ∉ C'.cardinality_delta_norm_bounds) b' : ℤ)) =
        t * ((transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds).adjugate * transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds) b b' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [transition_matrix_def_jacobian_chart_compatibility_lifting, Matrix.of_apply, mul_assoc]
    rw [hM, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc,
      mul_comm t, show (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds).det = C.unnamed_integral_covering_and_lifting Φ C'.cardinality_delta_norm_bounds from rfl, ht, one_mul,
      laurent_basis_coeff_neg hC' _ (nth_complement_not_in_set _ _), sub_eq_zero]
    exact if_congr ((nth_complement_injective _).trans eq_comm) rfl rfl
  · rw [not_lt] at transfer_prop_a
    rw [canonical_basis_is_truncated hC' (nth_complement_not_in_set _ _) (nth_complement_bounded (config_cardinality_condition hC') b) le_rfl k transfer_prop_a,
      Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [iso_preserves_vanishing_negative_coefficients hiso.1 (canonical_basis_is_truncated hC (nth_complement_not_in_set _ _)
      (nth_complement_bounded (config_cardinality_condition hC) a) le_rfl) k transfer_prop_a, mul_zero]

private theorem target_basis_recursive_formula (hB : ring_span_characterization) (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) (hiso : C.matroid_isomorphism C' 1 Φ)
    {j : ℕ} (hj : 2 * g ≤ j) :
    C'.f j = Φ (C.f j) - ∑ l ∈ Finset.range j, (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l := by
  have upper_half_eq : j ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range j h).2; omega
  have j_lt_boundary_2 : j ∉ C'.cardinality_delta_norm_bounds := fun h => by have := (hC'.range j h).2; omega
  have h_filter_cond := canonical_basis_is_truncated hC upper_half_eq (Nat.lt_succ_self j) (by omega)
  have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = 1 := by
    rw [(hiso.1 (-(j : ℤ)) (C.f j) fun m hm => h_filter_cond.coeff_zero_below_vanishing_bound m (by push_cast; omega)).2,
      laurent_basis_coeff_neg hC j upper_half_eq]
    simp
  rw [← sub_eq_zero]
  refine vanishing_on_complement_implies_zero_jacobian_chart_compatibility_lifting hB hC' (sub_mem (config_element_in_ring C' _) (sub_mem (iso_maps_basis_to_target_ring hiso _)
    (sum_mem fun l _ => integral_covering_and_lifting.subalgebra_closed_under_smul_from_base _ _ (config_element_in_ring C' _)))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, laurent_basis_coeff_neg hC' _ hk, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.ne]
  · simp [hlead]
  · simp [h.ne', show ¬k < j by omega, iso_preserves_vanishing_negative_coefficients hiso.1 h_filter_cond k h]

end Identities

section Bounds

variable {ν : RingSeminorm R} {C C' : step_function_structure_matrix_step_filtration_foundations R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {s : ℕ} {t : R}

private theorem seminorm_bound_trivial (ν : RingSeminorm R) (s : ℕ) : bounded_by_m ν s 0 :=
  ⟨fun _ _ => HahnSeries.coeff_zero, fun w => by rw [HahnSeries.coeff_zero, map_zero]; positivity⟩

private theorem leq_two_pow {n m : ℕ} (h : n ≤ m) : n ≤ 2 ^ m :=
  h.trans (Nat.lt_two_pow_self).le

private theorem seminorm_bound_target_basis (hB : ring_span_characterization) (hL : seminorm_closure_properties) (h_one_le_nu : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) (hiso : C.matroid_isomorphism C' 1 Φ) (ht : C.unnamed_integral_covering_and_lifting Φ C'.cardinality_delta_norm_bounds * t = 1)
    (h_nu_pos : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, bounded_by_m ν s (Φ (C.f j))) (b : Fin g) :
    bounded_by_m ν (ex^[3] s) (C'.f (Nat.nth (· ∉ C'.cardinality_delta_norm_bounds) b)) := by
  obtain ⟨-, hy, hsum, -, det_bound_divisibility⟩ := hL R ν h_one_le_nu
  set σ := 2 * ex (ex s) with hσ
  have hs1 : s ≤ ex s := by have := ex_lower_bound_linear_8 s; omega
  have pfaffian_as_determinant_of_submatrix : ex s ≤ ex (ex s) := by have := ex_lower_bound_linear_8 (ex s); omega
  have h_house_bound : ∀ a : Fin g, bounded_by_m ν s (Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a))) := fun a =>
    hΦ _ (by have := nth_complement_bounded (config_cardinality_condition hC) a; omega)
  have hM : ∀ a b', ν (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds a b') ≤ 2 ^ ex s := fun a b' =>
    (hy s _ (h_house_bound a)).2.2.2.2.2 _ (by omega)
  have hadj := (det_bound_divisibility (Fin g) (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds) (ex s) (by simp; omega) hM).2
  have h_deg : ∀ a, ν (t * (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ C'.cardinality_delta_norm_bounds).adjugate b a) ≤ 2 ^ σ := fun a => by
    calc ν (t * _) ≤ ν t * ν _ := map_mul_le_mul ν _ _
      _ ≤ 2 ^ s * 2 ^ ex (ex s) := mul_le_mul h_nu_pos (hadj b a) (apply_nonneg ν _) (by positivity)
      _ = 2 ^ (s + ex (ex s)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ σ := pow_le_pow_right₀ one_le_two (by omega)
  rw [target_basis_via_adjugate hB hC hC' hiso ht b]
  have h4 := hsum (Fin g) Finset.univ _ (2 * σ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact leq_two_pow (by omega)) fun a _ =>
    (hy σ _ ((hy s _ (h_house_bound a)).1 σ (by omega))).2.2.2.1 _ (h_deg a)
  refine (hy _ _ h4).1 _ ?_
  show 2 * (2 * σ) ≤ ex (ex (ex s))
  have := ex_lower_bound_linear_8 (ex (ex s))
  omega

private theorem seminorm_bound_all_target_coeffs (hB : ring_span_characterization) (hL : seminorm_closure_properties) (h_one_le_nu : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.good_hypotheses) (hC' : C'.good_hypotheses) (hiso : C.matroid_isomorphism C' 1 Φ) (ht : C.unnamed_integral_covering_and_lifting Φ C'.cardinality_delta_norm_bounds * t = 1)
    (h_nu_pos : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, bounded_by_m ν s (Φ (C.f j))) :
    ∀ j ≤ 4 * g + 1, bounded_by_m ν (ex^[j + 3] s) (C'.f j) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hL R ν h_one_le_nu
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases h_mem_filter_10 : j ∈ C'.cardinality_delta_norm_bounds
  · rw [hC'.zero j h_mem_filter_10]
    exact seminorm_bound_trivial ν _
  by_cases hj2 : j < 2 * g
  · obtain ⟨b, rfl⟩ := nth_complement_surjective_below_bound (config_cardinality_condition hC') h_mem_filter_10 hj2
    exact (hy _ _ (seminorm_bound_target_basis hB hL h_one_le_nu hs hC hC' hiso ht h_nu_pos hΦ b)).1 _
      (ex_iterate_monotone_hahn_series_coefficient_bounds s (by omega))
  rw [not_lt] at hj2
  set σ := ex^[j + 2] s with hσ
  have h_tendsto_zero_2 : s ≤ σ := ex_iterate_monotone_hahn_series_coefficient_bounds s (m := 0) (by omega)
  have iterate_monotone_bound : ex s ≤ σ := ex_iterate_monotone_hahn_series_coefficient_bounds s (m := 1) (by omega)
  have ideal_restriction_norm_bound : ∀ l ∈ Finset.range j, bounded_by_m ν (2 * σ) ((Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hy σ _ ((hy _ _ (ih l hl (by omega))).1 σ (ex_iterate_monotone_hahn_series_coefficient_bounds s (by omega)))).2.2.2.1 _
      (((hy s _ (hΦ j hj)).2.2.2.2.2 _ (by omega)).trans (pow_le_pow_right₀ one_le_two iterate_monotone_bound))
  have h_psi_sub_deriv := hsum ℕ (Finset.range j) _ (2 * σ)
    (by rw [Finset.card_range]; exact leq_two_pow (by omega)) ideal_restriction_norm_bound
  have first_map_eq : bounded_by_m ν (2 * (2 * σ)) (Φ (C.f j)) := (hy s _ (hΦ j hj)).1 _ (by omega)
  have htwo := hsum (Fin 2) Finset.univ ![Φ (C.f j), -∑ l ∈ Finset.range j,
    (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l] (2 * (2 * σ))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact leq_two_pow (by omega)) fun i _ => by
      fin_cases i
      · simpa using first_map_eq
      · simpa using (hy _ _ h_psi_sub_deriv).2.1
  rw [Fin.sum_univ_two] at htwo
  rw [target_basis_recursive_formula hB hC hC' hiso hj2, sub_eq_add_neg]
  refine (hy _ _ (by simpa using htwo)).1 _ ?_
  rw [show j + 3 = (j + 2) + 1 from rfl, Function.iterate_succ_apply', ← hσ]
  have := ex_lower_bound_linear_8 σ
  omega

private theorem seminorm_bound_resultant (hL : seminorm_closure_properties) (h_one_le_nu : ν 1 ≤ 1) (hC' : C'.good_hypotheses) {L : ℕ} (h_indicator_sum : 4 * g + 2 ≤ L)
    (hf : ∀ j ≤ 4 * g + 1, bounded_by_m ν L (C'.f j)) : ν C'.derivative_product ≤ 2 ^ ex (3 * ex (4 * L + 3)) := by
  obtain ⟨sieve_exists, hy, -, -, det_bound_divisibility⟩ := hL R ν h_one_le_nu
  set E := ex (4 * L + 3) with hE
  have h_reg_cond : L ≤ ex L := by have := ex_lower_bound_linear_8 L; omega
  have hLE : ex L ≤ E := tower_exponent_is_monotone (by omega)
  unfold step_function_structure_matrix_step_filtration_foundations.derivative_product
  refine (det_bound_divisibility _ _ (3 * E) ((Fintype.card_subtype_le _).trans (by simp; omega)) ?_).1
  intro h h'
  rw [Matrix.of_apply]
  have hg : 2 * g ≠ 0 := fun h0 => by have := h.1.2; omega
  have htop : C'.top < 2 * g :=
    (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun i hi => (hC'.range i hi).2
  have exp_inv_level_two : C'.top + 2 * g - (h.1 : ℕ) < 4 * g := by omega
  set m := C'.top + 2 * g - (h.1 : ℕ) with hm
  set y := single (2 * g + 1 : ℤ) (1 : R) * C'.f (h'.1 : ℕ) * LaurentSeries.derivative R (C'.f m) with h_y_def_2
  have h_choose_7 : bounded_by_m ν (4 * L + 3) y := by
    have h1 := sieve_exists L (2 * g + 1) 1 (by omega) (h_one_le_nu.trans (one_le_pow₀ one_le_two))
    have h2 := (hy _ _ h1).2.2.2.2.1 _ (hf (h'.1 : ℕ) (by omega))
    have h3 := (hy _ _ h2).2.2.2.2.1 _ ((hy _ _ (hf m (by omega))).2.2.1)
    exact (hy _ _ h3).1 _ (by omega)
  have h_homogeneous_in_set : ∀ l : ℕ, 4 * g ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    have hA : ∀ n < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hB : ∀ n < (1 - 2 * g : ℤ), (C'.f (h'.1 : ℕ)).coeff n = 0 := fun n hn =>
      (canonical_basis_is_truncated hC' h'.2 h'.1.2 le_rfl).coeff_zero_below_vanishing_bound n (by omega)
    have hD : ∀ n < (1 - 4 * g : ℤ), (C'.f m).coeff n = 0 := by
      by_cases h_mem_filter_5 : m ∈ C'.cardinality_delta_norm_bounds
      · intro n _
        rw [hC'.zero m h_mem_filter_5, HahnSeries.coeff_zero]
      · exact fun n hn => (canonical_basis_is_truncated hC' h_mem_filter_5 exp_inv_level_two (by omega)).coeff_zero_below_vanishing_bound n (by push_cast; omega)
    exact laurent_mul_vanishing (laurent_mul_vanishing hA hB) (laurent_derivative_vanishing hD) _ (by omega)
  have h_lift_preserves_pair : C'.swap_properties C'.top y = y.coeff (-(C'.top : ℤ)) -
      ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)) := by
    unfold step_function_structure_matrix_step_filtration_foundations.swap_properties
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (4 * g)) ?_]
    intro l hl
    rw [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hl'
    exact hl (by rw [h_homogeneous_in_set l (by omega), zero_mul])
  rw [h_lift_preserves_pair]
  have h_smul_eq_2 : ∀ n ≤ ((4 * L + 3 : ℕ) : ℤ), ν (y.coeff n) ≤ 2 ^ E := (hy _ _ h_choose_7).2.2.2.2.2
  have hcf : ∀ l ∈ Finset.range (4 * g), ν ((C'.f l).coeff (-(C'.top : ℤ))) ≤ 2 ^ E := fun l hl =>
    ((hy _ _ (hf l (by rw [Finset.mem_range] at hl; omega))).2.2.2.2.2 _ (by omega)).trans
      (pow_le_pow_right₀ one_le_two hLE)
  have hB1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  have h_witt_in_filter : ((4 * g + 1 : ℕ) : ℝ) ≤ 2 ^ E := by exact_mod_cast leq_two_pow (by omega)
  push_cast at h_witt_in_filter
  calc ν (y.coeff (-(C'.top : ℤ)) - ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)))
      ≤ ν (y.coeff (-(C'.top : ℤ))) + ν (∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ))) :=
        map_sub_le_add ν _ _
    _ ≤ 2 ^ E + ∑ l ∈ Finset.range (4 * g), 2 ^ E * 2 ^ E :=
        add_le_add (h_smul_eq_2 _ (by omega)) ((Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun l hl =>
          (map_mul_le_mul ν _ _).trans (mul_le_mul (h_smul_eq_2 _ (by omega)) (hcf l hl) (apply_nonneg ν _) (by positivity))))
    _ = 2 ^ E + (4 * g : ℕ) * (2 ^ E * 2 ^ E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (3 * E) := by
        rw [pow_mul', show (2 : ℝ) ^ E * 2 ^ E = (2 ^ E) ^ 2 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h_witt_in_filter (sq_nonneg ((2 : ℝ) ^ E)), hB1]

end Bounds

theorem main_theorem_hahn_series_coefficient_bounds : compound_implication_four := by
  intro hS hL R _ ν g s t C C' Φ h_one_le_nu hs hC hC' hiso ht h_nu_pos hΦ
  have hf := seminorm_bound_all_target_coeffs hS.ring_span_char hL h_one_le_nu hs hC hC' hiso ht h_nu_pos hΦ
  have hmono := (hL R ν h_one_le_nu).2.1
  have h_diff_det_2 : ∀ j ≤ 4 * g + 1, bounded_by_m ν (ex^[4 * g + 4] s) (C'.f j) := fun j hj =>
    (hmono _ _ (hf j hj)).1 _ (ex_iterate_monotone_hahn_series_coefficient_bounds s (by omega))
  refine ⟨fun j hj => (hmono _ _ (h_diff_det_2 j hj)).1 _ (ex_iterate_monotone_hahn_series_coefficient_bounds s (by omega)), ?_⟩
  refine (seminorm_bound_resultant hL h_one_le_nu hC' ((ex_iterate_monotone_hahn_series_coefficient_bounds s (m := 0) (by omega)).trans' hs) h_diff_det_2).trans
    (pow_le_pow_right₀ one_le_two ?_)
  set L := ex^[4 * g + 4] s with hessian_def
  have h1 : 4 * L + 3 ≤ ex L := by
    have := square_le_ex_succ_hahn_series_coefficients_and_embeddings L
    nlinarith
  have h3 : 3 * ex (ex L) ≤ ex (ex (ex L)) := by
    have := ex_lower_bound_linear_8 (ex (ex L))
    omega
  have h4 : ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) :=
    tower_exponent_is_monotone ((Nat.mul_le_mul_left 3 (tower_exponent_is_monotone h1)).trans h3)
  calc ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) := h4
    _ = ex^[4 + (4 * g + 4)] s := by rw [Function.iterate_add_apply, hessian_def]; rfl
    _ ≤ ex^[9 * (g + 2)] s := ex_iterate_monotone_hahn_series_coefficient_bounds s (by omega)

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.hahn_series_coefficient_bounds
