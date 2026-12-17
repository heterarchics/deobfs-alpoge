import Proofs.jacobian_chart_compatibility

noncomputable section

open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle

open HahnSeries (single)

variable {R : Type} [CommRing R]

private def has_vanishing_negative_coefficients (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem has_vanishing_negative_coefficients.mono {N N' : ℕ} {y : R⸨X⸩} (h : has_vanishing_negative_coefficients N y) (hN : N ≤ N') :
    has_vanishing_negative_coefficients N' y := fun k hk => h k (hN.trans hk)

private theorem has_vanishing_negative_coefficients.coeff_zero_below_vanishing_bound {N : ℕ} {y : R⸨X⸩} (h : has_vanishing_negative_coefficients N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem exists_vanishing_negative_coefficients (y : R⸨X⸩) : ∃ N, has_vanishing_negative_coefficients N y := by
  refine ⟨(-y.order).toNat + 1, fun k hk => HahnSeries.coeff_eq_zero_of_lt_order ?_⟩
  omega

private theorem iso_preserves_vanishing_negative_coefficients {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : has_vanishing_negative_coefficients N y) : has_vanishing_negative_coefficients N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.coeff_zero_below_vanishing_bound m (by omega)).1 _ (by omega)

private theorem iso_reflects_vanishing_negative_coefficients {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : graded_automorphism μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : has_vanishing_negative_coefficients N (Φ y)) : has_vanishing_negative_coefficients N y := by
  intro k hk
  by_contra kernel_nonzero
  have hy0 : y ≠ 0 := fun h => kernel_nonzero (by simp [h])
  have hle := HahnSeries.order_le_of_coeff_ne_zero kernel_nonzero
  have h1 := (hΦ y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
  have h2 := hy.coeff_zero_below_vanishing_bound y.order (by omega)
  rw [h2, eq_comm, Units.mul_right_eq_zero, HahnSeries.coeff_order_eq_zero] at h1
  exact hy0 h1

private theorem count_nonmembers_equals_g {g : ℕ} {G : Finset ℕ} (hG : schwarz_condition g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem complement_of_finset_is_infinite (G : Finset ℕ) : (Set.ofPred (· ∉ G)).Infinite :=
  G.finite_toSet.infinite_compl

private theorem nth_complement_not_in_set (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite (complement_of_finset_is_infinite G) n

private theorem nth_complement_bounded {g : ℕ} {G : Finset ℕ} (hG : schwarz_condition g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_nonmembers_equals_g hG]; exact a.2)

private theorem nth_complement_injective {g : ℕ} (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective (complement_of_finset_is_infinite G)).eq_iff.trans Fin.val_inj

private theorem nth_complement_surjective_below_bound {g : ℕ} {G : Finset ℕ} (hG : schwarz_condition g G) {k : ℕ} (hk : k ∉ G)
    (transfer_prop_a : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, count_nonmembers_equals_g hG ▸ Nat.count_strict_mono hk transfer_prop_a⟩, Nat.nth_count hk⟩

variable {g : ℕ}

private theorem config_cardinality_condition {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) : schwarz_condition g C.cardinality_delta_norm_bounds :=
  ⟨hC.card, hC.range⟩

private theorem config_element_in_ring (C : step_function_structure_matrix_step_filtration_foundations R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem coeff_neg_j_of_canonical_basis {C : step_function_structure_matrix_step_filtration_foundations R g} (hC : C.good_hypotheses) {j : ℕ} (hj : j ∉ C.cardinality_delta_norm_bounds) :
    (C.f j).coeff (-(j : ℤ)) = 1 := by
  simp [hC.valuation_subring_span_decomposition j hj j hj]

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

private theorem ring_element_expansion {C : step_function_structure_matrix_step_filtration_foundations R g} (hB : ring_span_characterization) (hC : C.good_hypotheses) {x : R⸨X⸩}
    (hx : x ∈ C.ring) (hxl : has_vanishing_negative_coefficients (2 * g) x) :
    x = ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a : ℤ)) • C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a) := by
  rw [← sub_eq_zero]
  refine vanishing_on_complement_implies_zero_jacobian_chart_compatibility_lifting hB hC (sub_mem hx (sum_mem fun a _ =>
    integral_covering_and_lifting.subalgebra_closed_under_smul_from_base _ _ (config_element_in_ring C _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases transfer_prop_a : k < 2 * g
  · obtain ⟨b, rfl⟩ := nth_complement_surjective_below_bound (config_cardinality_condition hC) hk transfer_prop_a
    rw [Finset.sum_eq_single b, coeff_neg_j_of_canonical_basis hC (nth_complement_not_in_set _ _), mul_one, sub_self]
    · intro a _ hab
      rw [hC.valuation_subring_span_decomposition _ (nth_complement_not_in_set _ _) _ (nth_complement_not_in_set _ _), ite_eq_right, mul_zero]
      exact fun h => hab ((nth_complement_injective _).1 h).symm
    · exact fun h => absurd (Finset.mem_univ b) h
  · rw [not_lt] at transfer_prop_a
    rw [hxl k transfer_prop_a, Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [canonical_basis_is_truncated hC (nth_complement_not_in_set _ _) (nth_complement_bounded (config_cardinality_condition hC) a) le_rfl k transfer_prop_a, mul_zero]

section phase_map_structure_matrix_quadratic_forms_3

variable {C : step_function_structure_matrix_step_filtration_foundations R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {S : Finset ℕ}

private def transition_matrix_def_jacobian_chart_compatibility_lifting (C : step_function_structure_matrix_step_filtration_foundations R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem discriminant_eq_det_transition : C.unnamed_integral_covering_and_lifting Φ S = (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S).det := rfl

private theorem coeff_image_via_matrix (hB : ring_span_characterization) (hC : C.good_hypotheses) {x : R⸨X⸩} (hx : x ∈ C.ring)
    (hxl : has_vanishing_negative_coefficients (2 * g) x) (b : Fin g) :
    (Φ x).coeff (-(Nat.nth (· ∉ S) b : ℤ)) =
      ∑ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a : ℤ)) * transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S a b := by
  conv_lhs => rw [ring_element_expansion hB hC hx hxl]
  rw [map_sum, HahnSeries.coeff_sum]
  simp only [integral_covering_and_lifting.alg_equiv_smul, HahnSeries.coeff_smul, smul_eq_mul, transition_matrix_def_jacobian_chart_compatibility_lifting, Matrix.of_apply]

private theorem mem_sym2_map_iff {y : R⸨X⸩} :
    y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) ↔ ∃ x ∈ C.ring, Φ x = y := by
  simp [Subalgebra.mem_map]

private theorem vanishing_under_isomorphism (hB : ring_span_characterization) (hC : C.good_hypotheses) (hΦ : graded_automorphism μ Φ)
    (hS : schwarz_condition g S) (det_bound_divisibility : IsUnit (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S).det) {y : R⸨X⸩}
    (hy : y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩)) (h : ∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  obtain ⟨x, hx, rfl⟩ := mem_sym2_map_iff.1 hy
  have opaque_theorem_in_namespace_Y : has_vanishing_negative_coefficients (2 * g) (Φ x) := fun k hk =>
    h k fun h_local_property => by have := (hS.2 k h_local_property).2; omega
  have hxl := iso_reflects_vanishing_negative_coefficients hΦ opaque_theorem_in_namespace_Y
  set c : Fin g → R := fun a => x.coeff (-(Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a : ℤ)) with hc
  have hcM : Matrix.vecMul c (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S) = 0 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, hc]
    rw [← coeff_image_via_matrix hB hC hx hxl b]
    exact h _ (nth_complement_not_in_set _ _)
  have hc0 : c = 0 := by
    have := congrArg (fun v => Matrix.vecMul v (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S)⁻¹) hcM
    simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ det_bound_divisibility] using this
  have hca : ∀ a : Fin g, x.coeff (-(Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a : ℤ)) = 0 := fun a => congrFun hc0 a
  rw [ring_element_expansion hB hC hx hxl]
  simp [hca]

private theorem approximation_by_mapped_ring (hC : C.good_hypotheses) (hΦ : graded_automorphism μ Φ)
    (hS : schwarz_condition g S) (det_bound_divisibility : IsUnit (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S).det) (z : R⸨X⸩) :
    ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) := by
  suffices key : ∀ d : ℕ, ∀ z : R⸨X⸩, has_vanishing_negative_coefficients (2 * g + d) z →
      ∃ y ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩), ∀ k ∉ S, y.coeff (-(k : ℤ)) = z.coeff (-(k : ℤ)) by
    obtain ⟨N, hN⟩ := exists_vanishing_negative_coefficients z
    exact key N z (hN.mono (by omega))
  intro d
  induction d with
  | zero =>
    intro z hz
    set M := transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S
    set c : Fin g → R := Matrix.vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ with hc
    refine ⟨∑ a, c a • Φ (C.f (Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a)), sum_mem fun a _ =>
      integral_covering_and_lifting.subalgebra_closed_under_smul_from_base _ _ (mem_sym2_map_iff.2 ⟨_, config_element_in_ring C _, rfl⟩), fun k hk => ?_⟩
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases transfer_prop_a : k < 2 * g
    · obtain ⟨b, rfl⟩ := nth_complement_surjective_below_bound hS hk transfer_prop_a
      have := congrFun (Matrix.vecMul_vecMul (fun b : Fin g => z.coeff (-(Nat.nth (· ∉ S) b : ℤ))) M⁻¹ M) b
      rw [Matrix.nonsing_inv_mul _ det_bound_divisibility, Matrix.vecMul_one] at this
      rw [← this, ← hc]
      rfl
    · rw [not_lt] at transfer_prop_a
      rw [hz k (by omega), Finset.sum_eq_zero]
      intro a _
      rw [iso_preserves_vanishing_negative_coefficients hΦ (canonical_basis_is_truncated hC (nth_complement_not_in_set _ _) (nth_complement_bounded (config_cardinality_condition hC) a) le_rfl) k transfer_prop_a,
        mul_zero]
  | succ d ih =>
    intro z hz
    set j := 2 * g + d with h_j_def_2
    have hj : j ∉ C.cardinality_delta_norm_bounds := fun h => by have := (hC.range j h).2; omega
    have h_filter_cond := canonical_basis_is_truncated hC hj (Nat.lt_succ_self j) (by omega)
    have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = ((μ ^ (-(j : ℤ)) : Rˣ) : R) := by
      rw [(hΦ (-(j : ℤ)) (C.f j) fun m hm => h_filter_cond.coeff_zero_below_vanishing_bound m (by push_cast; omega)).2,
        coeff_neg_j_of_canonical_basis hC hj, mul_one]
    set u := (z.coeff (-(j : ℤ)) * ((μ ^ (j : ℤ) : Rˣ) : R)) • Φ (C.f j) with hu
    have hw : has_vanishing_negative_coefficients (2 * g + d) (z - u) := by
      intro k hk
      rw [HahnSeries.coeff_sub, hu, HahnSeries.coeff_smul, smul_eq_mul]
      rcases hk.eq_or_lt with h | h
      · rw [← h, hlead, mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Units.val_one, mul_one, sub_self]
      · rw [hz k (by omega), iso_preserves_vanishing_negative_coefficients hΦ h_filter_cond k (by omega), mul_zero, sub_zero]
    obtain ⟨y, hy, hyz⟩ := ih (z - u) hw
    refine ⟨y + u, add_mem hy (integral_covering_and_lifting.subalgebra_closed_under_smul_from_base _ _
      (mem_sym2_map_iff.2 ⟨_, config_element_in_ring C _, rfl⟩)), fun k hk => ?_⟩
    rw [HahnSeries.coeff_add, hyz k hk, HahnSeries.coeff_sub, sub_add_cancel]

private theorem existence_of_isomorphic_canonical_basis (hB : ring_span_characterization) (hC : C.good_hypotheses) (hΦ : graded_automorphism μ Φ)
    (hS : schwarz_condition g S) (det_bound_divisibility : IsUnit (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S).det) :
    ∃ C' : step_function_structure_matrix_step_filtration_foundations R g, C'.good_hypotheses ∧ C'.cardinality_delta_norm_bounds = S ∧ C.matroid_isomorphism C' μ Φ := by
  set B := C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) with b_def
  have hex := approximation_by_mapped_ring hC hΦ hS det_bound_divisibility
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ y ∈ B, (∀ k ∉ S, y.coeff (-(k : ℤ)) = 0) → y = 0 :=
    fun y hy h => vanishing_under_isomorphism hB hC hΦ hS det_bound_divisibility hy h
  set f' : ℕ → R⸨X⸩ := fun l => if l ∈ S then 0 else Classical.choose (hex (single (-(l : ℤ)) 1))
    with hf'
  have hmem : ∀ l, f' l ∈ B := by
    intro l
    simp only [hf']
    split_ifs
    · exact zero_mem _
    · exact (Classical.choose_spec (hex (single (-(l : ℤ)) 1))).1
  have hS0 : ∀ l ∈ S, f' l = 0 := fun l hl => by simp [hf', hl]
  have hcoeff : ∀ l ∉ S, ∀ k ∉ S, (f' l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
    intro l hl k hk
    simp only [hf', ite_eq_right hl]
    rw [(Classical.choose_spec (hex (single (-(l : ℤ)) 1))).2 k hk, HahnSeries.coeff_single]
    by_cases exists_compatible_beta : k = l
    · subst exists_compatible_beta; simp
    · rw [ite_eq_right exists_compatible_beta, ite_eq_right (by omega)]
  have wronskian_recurrence : ∀ y ∈ B, ∀ N, has_vanishing_negative_coefficients N y →
      y = ∑ k ∈ Finset.range N, y.coeff (-(k : ℤ)) • f' k := by
    intro y hy N hN
    rw [← sub_eq_zero]
    refine house_zero_eq_zero_house_function_and_theta_polynomials _ (sub_mem hy (sum_mem fun k _ => integral_covering_and_lifting.subalgebra_closed_under_smul_from_base _ _ (hmem k)))
      fun k hk => ?_
    have log_height_bound : ∀ l : ℕ, y.coeff (-(l : ℤ)) * (f' l).coeff (-(k : ℤ)) =
        if k = l then y.coeff (-(k : ℤ)) else 0 := by
      intro l
      by_cases hl : l ∈ S
      · rw [hS0 l hl, HahnSeries.coeff_zero, mul_zero, ite_eq_right]
        rintro rfl
        exact hk hl
      · rw [hcoeff l hl k hk]
        split_ifs with h
        · rw [h, mul_one]
        · rw [mul_zero]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul, log_height_bound, Finset.sum_ite_eq, Finset.mem_range]
    split_ifs with h
    · exact sub_self _
    · rw [hN k (by omega), sub_zero]
  have mv_poly_bounded : B = Algebra.adjoin R (Set.range f') := by
    refine le_antisymm (fun y hy => ?_) (Algebra.adjoin_le (Set.range_subset_iff.2 hmem))
    obtain ⟨N, hN⟩ := exists_vanishing_negative_coefficients y
    rw [wronskian_recurrence y hy N hN]
    exact sum_mem fun k _ => integral_covering_and_lifting.subalgebra_closed_under_smul_from_base _ _ (Algebra.subset_adjoin (Set.mem_range_self k))
  have h0 : (0 : ℕ) ∉ S := fun h => by have := (hS.2 0 h).1; omega
  refine ⟨⟨S, f'⟩, ⟨hS.1, hS.2, ?_, hS0, hcoeff, fun i j => ?_⟩, rfl, hΦ, mv_poly_bounded⟩
  · rw [← sub_eq_zero]
    refine house_zero_eq_zero_house_function_and_theta_polynomials _ (sub_mem (hmem 0) (one_mem _)) fun k hk => ?_
    rw [HahnSeries.coeff_sub, hcoeff 0 h0 k hk, HahnSeries.coeff_one]
    by_cases transition_matrix_existence : k = 0
    · subst transition_matrix_existence; simp
    · rw [ite_eq_right transition_matrix_existence, ite_eq_right (by omega), sub_zero]
  · obtain ⟨N, hN⟩ := exists_vanishing_negative_coefficients (f' i * f' j)
    rw [wronskian_recurrence _ (mul_mem (hmem i) (hmem j)) N hN]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self k))

private theorem isomorphism_implies_unit_determinant (hB : ring_span_characterization) (hC : C.good_hypotheses) (hΦ : graded_automorphism μ Φ)
    (hS : schwarz_condition g S) {C' : step_function_structure_matrix_step_filtration_foundations R g} (hC' : C'.good_hypotheses) (hr_intro : C'.cardinality_delta_norm_bounds = S)
    (hiso : C.matroid_isomorphism C' μ Φ) : IsUnit (transition_matrix_def_jacobian_chart_compatibility_lifting C Φ S).det := by
  have hex : ∀ b : Fin g, ∃ x ∈ C.ring, Φ x = C'.f (Nat.nth (· ∉ S) b) := fun b =>
    mem_sym2_map_iff.1 (hiso.2 ▸ config_element_in_ring C' _)
  choose x hx h_x_choice using hex
  have hnot : ∀ b : Fin g, Nat.nth (· ∉ S) b ∉ C'.cardinality_delta_norm_bounds := fun b => hr_intro ▸ nth_complement_not_in_set S b
  have hxl : ∀ b, has_vanishing_negative_coefficients (2 * g) (x b) := fun b => iso_reflects_vanishing_negative_coefficients hΦ
    (h_x_choice b ▸ canonical_basis_is_truncated hC' (hnot b) (nth_complement_bounded hS b) le_rfl)
  refine Matrix.isUnit_det_of_left_inverse
    (B := Matrix.of fun b a => (x b).coeff (-(Nat.nth (· ∉ C.cardinality_delta_norm_bounds) a : ℤ))) ?_
  ext b b'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← coeff_image_via_matrix hB hC (hx b) (hxl b) b', h_x_choice b, hC'.valuation_subring_span_decomposition _ (hnot b) _ (hnot b'),
    Matrix.one_apply]
  by_cases h_place_height_2 : b = b'
  · subst h_place_height_2
    simp
  · have kernel_nonzero : Nat.nth (· ∉ S) b' ≠ Nat.nth (· ∉ S) b := fun h => h_place_height_2 ((nth_complement_injective S).1 h).symm
    simp [h_place_height_2, kernel_nonzero]

end phase_map_structure_matrix_quadratic_forms_3

theorem two_conditions_main_implication : implication_from_to := by
  intro _ hB R _ g C μ Φ S hC hΦ hS
  rw [discriminant_eq_det_transition]
  exact ⟨existence_of_isomorphic_canonical_basis hB hC hΦ hS, fun ⟨C', hC', hr_intro, hiso⟩ =>
    isomorphism_implies_unit_determinant hB hC hΦ hS hC' hr_intro hiso⟩

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.coefficient_bundle
