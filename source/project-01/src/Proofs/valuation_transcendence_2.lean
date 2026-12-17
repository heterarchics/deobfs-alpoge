import Proofs.polynomial_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open Polynomial

theorem root_norm_bound_transcendence_composite_result {x : ℂ} {c : ℕ → ℂ} {n : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hR : 1 ≤ R)
    (h : ∑ k ∈ Finset.range n, c k * x ^ k + x ^ n = 0) (hc : ∀ k < n, ‖c k‖ ≤ B * R ^ (n - k)) : ‖x‖ ≤ n * B * R := by
  by_contra hn
  rw [not_le] at hn
  obtain rfl | ⟨m, rfl⟩ := n.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ m, n = m + 1)
  · simp at h
  have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) * B := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos m) hB
  have h2 : R ≤ ‖x‖ := (le_mul_of_one_le_left (by linarith) h1).trans hn.le
  have h3 : ‖x‖ ^ (m + 1) ≤ (m + 1 : ℕ) * (B * R * ‖x‖ ^ m) := by
    rw [← norm_pow, ← neg_eq_of_add_eq_zero_right h, norm_neg, ← nsmul_eq_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [Finset.card_range]))
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    have := hc k (by omega)
    rw [show k + j + 1 - k = j + 1 by omega] at this
    rw [norm_mul, norm_pow]
    calc _ ≤ B * R ^ (j + 1) * ‖x‖ ^ k := by gcongr
      _ = B * R * (R ^ j * ‖x‖ ^ k) := by ring
      _ ≤ B * R * (‖x‖ ^ j * ‖x‖ ^ k) := by gcongr
      _ = _ := by ring
  have h4 : 0 < ‖x‖ ^ m := pow_pos (by linarith) m
  rw [pow_succ] at h3
  nlinarith

variable {σ L : Type} [Field L] {T : σ → L}

theorem lattice_reindexing_linear_maps.zero_2 {D : ℕ} {B : ℝ} (h : 0 ≤ B) : lattice_reindexing_linear_maps T 0 D B :=
  ⟨zero_mem _, fun φ ρ h1 _ => by rw [val_zero_eq_zero_cost_monotonicity_and_valuation_properties, norm_zero]; positivity⟩

theorem valuation_product_coefficient (t : L) {D : ℕ} {B : ℝ} (hB : 1 ≤ B) (s : Multiset L) (h : ∀ r ∈ s, lattice_reindexing_linear_maps T (t * r) D B) (k : ℕ) :
    lattice_reindexing_linear_maps T (t ^ (s.card - k) * (s.map fun r => X - C r).prod.coeff k) ((s.card - k) * D) ((2 * B) ^ s.card) := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simpa using lattice_reindexing_linear_maps.one_2
    | succ k => simpa [coeff_one] using lattice_reindexing_linear_maps.zero_2 (T := T) (D := 0) zero_le_one
  | cons r s ih =>
    have ih := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have hr := h r (Multiset.mem_cons_self _ _)
    have p0 : 0 < (2 * B) ^ s.card := by positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, mul_comm (X - C r), pow_succ (2 * B)]
    cases k with
    | zero =>
      have := ((ih 0).mul hr).int_neg_primrec.mono (D' := (s.card + 1 - 0) * D) (B' := (2 * B) ^ s.card * (2 * B))
        (le_of_eq (by simp [Nat.succ_mul])) (by nlinarith)
      convert this using 1
      simp; ring
    | succ k =>
      rw [coeff_mul_X_sub_C, Nat.add_sub_add_right]
      by_cases hk : k + 1 ≤ s.card
      · have e : s.card - k = s.card - (k + 1) + 1 := by omega
        have := ((ih k).sub_2 (((ih (k + 1)).mul hr).mono (le_of_eq (by rw [e, Nat.succ_mul])) le_rfl)).mono le_rfl
          (B' := (2 * B) ^ s.card * (2 * B)) (by nlinarith)
        convert this using 1
        rw [e]; ring
      · rw [coeff_eq_zero_of_natDegree_lt (n := k + 1) (by rw [natDegree_multiset_prod_X_sub_C_eq_card]; omega),
          zero_mul, sub_zero]
        exact (ih k).mono le_rfl (by nlinarith)

theorem valuation_of_algebraic_element_transcendence_valuation_bounds {a : L} {D : ℕ} {B : ℝ} (hB : 1 ≤ B) {p : L[X]} (hp : p.Monic) (h0 : p.eval a = 0)
    (h : ∀ k < p.natDegree, lattice_reindexing_linear_maps T (p.coeff k) ((p.natDegree - k) * D) B) : lattice_reindexing_linear_maps T a D (p.natDegree * B) := by
  have ha : a ∈ over_element_in_subring T := monic_poly_root_in_integral_closure hp (fun k => by
    rcases lt_trichotomy k p.natDegree with l | rfl | l
    · exact (h k l).1
    · rw [hp.coeff_natDegree]; exact one_mem _
    · rw [coeff_eq_zero_of_natDegree_lt l]; exact zero_mem _) h0
  refine ⟨ha, fun φ ρ h1 h2 => root_norm_bound_transcendence_composite_result (c := fun k => val φ (p.coeff k)) hB (one_le_pow₀ h1) ?_ fun k hk => ?_⟩
  · have m : ∀ k ∈ Finset.range p.natDegree, p.coeff k * a ^ k ∈ integral_closure_with_rationals T := fun k hk =>
      mul_mem (h k (Finset.mem_range.1 hk)).val_in_ring_of_int (pow_mem (subset_transcendence_valuation_bounds ha) k)
    have := congrArg (val φ) h0
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, val_zero_eq_zero_cost_monotonicity_and_valuation_properties,
      valuation_additive_height_bound_algebraic_independence φ (sum_mem m) (pow_mem (subset_transcendence_valuation_bounds ha) _), val_phi_finset_sum φ _ m, val_map_pow φ (subset_transcendence_valuation_bounds ha)] at this
    rw [← this]
    congr 1
    exact Finset.sum_congr rfl fun k hk => by
      rw [valuation_val_mul φ (h k (Finset.mem_range.1 hk)).val_in_ring_of_int (pow_mem (subset_transcendence_valuation_bounds ha) k), val_map_pow φ (subset_transcendence_valuation_bounds ha)]
  · rw [← pow_mul, mul_comm D]; exact (h k hk).2 φ ρ h1 h2

variable [Fintype σ] [CharZero L] [IsAlgClosed L]

theorem valuation_transfer_to_coefficients (h0 : bottom_hereditary_and) (hT : IsTranscendenceBasis ℚ T) {f : MvPolynomial σ ℤ} {D : ℕ} {B : ℝ}
    (h : lattice_reindexing_linear_maps T (eval_ring_hom_transcendence_valuation_bounds_3 T f) D B) : T_structure f D B := fun t ρ h1 h2 => by
  obtain ⟨φ, hφ⟩ := (h0 σ L T hT ℂ).1 t
  have := h.2 φ ρ h1 fun i => hφ i ▸ h2 i
  rw [adjoin_aeval_eq, val_phi_aeval φ (mem_adjoin_of_mem_transcendence_valuation_bounds T)] at this
  simpa only [hφ] using this

theorem conjugates_as_galois_orbit {K : Type} [Field K] [Algebra K L] [Algebra.IsAlgebraic K L] (a : L) : ∃ s : Multiset L,
    s.card = (minpoly K a).natDegree ∧ (minpoly K a).map (algebraMap K L) = (s.map fun r => X - C r).prod ∧
      ∀ r ∈ s, ∃ g : L ≃ₐ[K] L, g a = r := by
  have := extension_is_normal (K := K) (L := L)
  have hi : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have hm := (minpoly.monic hi).map (algebraMap K L)
  refine ⟨_, by rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, natDegree_map],
    (IsAlgClosed.splits _).eq_prod_roots_of_monic hm, fun r hr => minpoly.exists_algEquiv_of_root' hi.isAlgebraic ?_⟩
  rw [← eval_map_algebraMap]; exact (mem_roots hm.ne_zero).1 hr

theorem log_height_bound_by_conjugates (h0 : bottom_hereditary_and) (hT : IsTranscendenceBasis ℚ T) {a : L} (ha : a ∈ over_element_in_subring T) :
    ∃ p : (MvPolynomial σ ℤ)[X], p.Monic ∧ p.natDegree = degree_2 T a ∧
    p.map (eval_ring_hom_transcendence_valuation_bounds_3 T) = (minpoly (kernel_sub T) a).map (algebraMap (kernel_sub T) L) ∧ ∀ (t : MvPolynomial σ ℤ) (D : ℕ) (B : ℝ), 1 ≤ B →
      lattice_reindexing_linear_maps T (eval_ring_hom_transcendence_valuation_bounds_3 T t * a) D B → ∀ k, T_structure (t ^ (degree_2 T a - k) * p.coeff k) ((degree_2 T a - k) * D) ((2 * B) ^ degree_2 T a) := by
  have := hT.isAlgebraic_field
  have hF := algebraic_independence_implies_property hT.1
  obtain ⟨p, e, hd, hm⟩ := lifts_and_natDegree_eq_and_monic (f := eval_ring_hom_transcendence_valuation_bounds_3 T) ((lifts_iff_coeff_lifts _).2 fun k => by
    rw [coeff_map]
    exact hF.integral_element_in_image_transcendence_valuation_bounds (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 (taylor_coeff_in_submodule (over_element_in_subring T) (fun g => ringHom_maps_adjoin (g : L →+* L) (alg_equiv_fixes_T g) ha) k)))
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := kernel_sub T) a)).map (algebraMap (kernel_sub T) L))
  refine ⟨p, hm, by rw [hd, natDegree_map]; rfl, e, fun t D B hB h k => valuation_transfer_to_coefficients h0 hT ?_⟩
  obtain ⟨s, s1, s2, main_theorem_chain_2_main_implication_chains⟩ := conjugates_as_galois_orbit (K := kernel_sub T) a
  rw [map_mul, map_pow, ← coeff_map, e, s2, degree_2, ← s1]
  refine valuation_product_coefficient _ hB s (fun r hr => ?_) k
  obtain ⟨g, rfl⟩ := main_theorem_chain_2_main_implication_chains r hr
  have := h.equiv_of_same_kernel g
  rwa [map_mul, hF.equiv_of_same_kernel] at this

theorem main_valuation_theorem_transcendence_valuation_bounds (h0 : bottom_hereditary_and) : ideal_generation_bounds := by
  intro σ L _ _ _ _ T hT a ha
  obtain ⟨p, h1, h2, h3, h4⟩ := log_height_bound_by_conjugates h0 hT ha
  exact ⟨p, h1, h2, h3, fun D B hB h k => by simpa using h4 1 D B hB (by simpa using h) k⟩

theorem coordinate_height_comparison_under_height_axioms (h0 : bottom_hereditary_and) (main_composite_result_height_bounds : matrix_bound_from_data) : bounded_degree_and_evaluation_matrix := by
  intro σ L _ _ _ _ T hT a D B hB
  refine ⟨fun hK h => ?_, fun p hp e h => valuation_of_algebraic_element_transcendence_valuation_bounds hB hp e h, fun i m ha h => ?_⟩
  · obtain ⟨f, hf⟩ := (algebraic_independence_implies_property hT.1).integral_element_in_image_transcendence_valuation_bounds (b := ⟨a, hK⟩) (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.1 h.1)
    exact ⟨f, hf, valuation_transfer_to_coefficients h0 hT (hf ▸ h)⟩
  · obtain ⟨p, h1, h2, h3, h4⟩ := log_height_bound_by_conjugates h0 hT ha
    have hd : (p.map (eval_ring_hom_transcendence_valuation_bounds_3 T)).natDegree = degree_2 T a := (h1.natDegree_map _).trans h2
    have := valuation_of_algebraic_element_transcendence_valuation_bounds (T := T) (a := a) (D := D) (B := (2 * B) ^ degree_2 T a) (one_le_pow₀ (by linarith)) (h1.map (eval_ring_hom_transcendence_valuation_bounds_3 T))
      (by rw [h3, eval_map_algebraMap, minpoly.aeval]) fun k _ => by
        have := h4 (MvPolynomial.X i ^ m) D B hB (by simpa using h) k
        rw [← pow_mul] at this
        rw [hd, coeff_map]
        exact lattice_reindexing_linear_maps.height_aeval_T ((main_composite_result_height_bounds σ _ _ _ i).2.1 _ this)
    rwa [hd] at this

end matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
