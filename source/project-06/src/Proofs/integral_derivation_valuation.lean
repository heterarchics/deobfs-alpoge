module
public import Proofs.iterated_growth_bound
public import Proofs.integral_adjoin_derivation
public import Proofs.wronskian_transcendence_independence

@[expose] public section

noncomputable section
namespace bounded_height_framework.derivation_valuation_main
open diophantine_approximation_height_bounds NumberField Height MvPolynomial Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds
open bounded_height_framework.height_bound_counting_lift

namespace integral_valuation_subring

variable {K : Type} [Field K] [CharZero K]

theorem integral_element_in_valuation_subring_valuation_subring_closure_2 (O : ValuationSubring K) (R : Subalgebra ℚ K) (h_o_exists : ∀ r ∈ R, r ∈ O) {x : K}
    (hx : IsIntegral R x) : x ∈ O := by
  let φ : R →+* O := (algebraMap R K).codRestrict O fun r => h_o_exists r r.2
  have h : IsIntegral O x := by
    simpa using hx.map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2

theorem is_integral_of_le {R S : Subalgebra ℚ K} (hRS : R ≤ S) {x : K} (hx : IsIntegral R x) : IsIntegral S x := by
  simpa using hx.map_of_comp_eq (Subalgebra.inclusion hRS) (RingHom.id K) (by ext; rfl)

theorem element_in_subalgebra_is_integral {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem derivation_quotient_identity_integral_valuation_subring_2 (F : Derivation ℚ K K) {u s s' P : K} (hu : u ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hP : P ≠ 0) : P ^ 2 * (F u / u) = F (s * (P * u)) * (s' * (P * u⁻¹)) * s⁻¹ * s'⁻¹ -
      P ^ 2 * (F s * s⁻¹) - P * F P := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem valuation_of_ratio_in_valuation_ring (h_int_closure : integral_closure_under_division fun _ _ _ _ => True) (O : ValuationSubring K) (R : Subalgebra ℚ K)
    (h_witness_41 : R.FG) (h_o_exists : ∀ r ∈ R, r ∈ O) (F : Derivation ℚ K K) (hF : ∀ r ∈ R, IsIntegral R (F r)) {h u s s' : K}
    (N : ℕ) (hh : h ≠ 0) (h_valuation_subring : h ∈ R) (h_f_prop : IsIntegral R (F h / h)) (hs : O.valuation s = 1)
    (hs' : O.valuation s' = 1) (h_rs_bound : s ∈ R) (h_inv_in_ring : s' ∈ R) (ha : s * (h ^ N * u) ∈ R)
    (ha' : s' * (h ^ N * u⁻¹) ∈ R) : F u / u ∈ O := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have place_pos : s' ≠ 0 := fun h0 => by simp [h0] at hs'
  have hP : h ^ N ≠ 0 := pow_ne_zero _ hh
  set R' : Subalgebra ℚ K := R ⊔ Algebra.adjoin ℚ {s⁻¹, s'⁻¹} with hR'
  have bound_applied : R ≤ R' := le_sup_left
  have hinv : s⁻¹ ∈ R' ∧ s'⁻¹ ∈ R' :=
    ⟨le_sup_right (a := R) (Algebra.subset_adjoin (by simp)),
      le_sup_right (a := R) (Algebra.subset_adjoin (by simp))⟩
  let subalg_def : Subalgebra ℚ K :=
    { O.toSubring with algebraMap_mem' := fun q => h_o_exists _ (R.algebraMap_mem q) }
  have h_mem_o_2 : ∀ r ∈ R', r ∈ O := by
    intro r hr
    have hle : R' ≤ subalg_def := by
      refine sup_le (fun x hx => h_o_exists x hx) (Algebra.adjoin_le ?_)
      intro x hx
      rcases hx with rfl | rfl
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs])
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs'])
    exact hle hr
  have h_fg_property : R'.FG := by
    refine h_witness_41.sup ?_
    simpa using Subalgebra.fg_adjoin_finset (R := ℚ) ({s⁻¹, s'⁻¹} : Finset K)
  have h_prime_ring_exists : ∀ r ∈ R', IsIntegral R' (F r) := by
    have hS : ∀ x ∈ (R : Set K) ∪ {s⁻¹, s'⁻¹}, IsIntegral R' x ∧ IsIntegral R' (F x) := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨element_in_subalgebra_is_integral (bound_applied hx), is_integral_of_le bound_applied (hF x hx)⟩
      · have key : ∀ t ∈ R, t⁻¹ ∈ R' → t ≠ 0 → IsIntegral R' (F t⁻¹) := by
          intro t ht hti height_of_finite_family_nonneg
          have e : F t⁻¹ = -(F t * (t⁻¹ * t⁻¹)) := by
            rw [Derivation.leibniz_inv, smul_eq_mul]
            ring
          rw [e]
          exact ((is_integral_of_le bound_applied (hF t ht)).mul
            ((element_in_subalgebra_is_integral hti).mul (element_in_subalgebra_is_integral hti))).neg
        rcases hx with rfl | rfl
        · exact ⟨element_in_subalgebra_is_integral hinv.1, key _ h_rs_bound hinv.1 hs0⟩
        · exact ⟨element_in_subalgebra_is_integral hinv.2, key _ h_inv_in_ring hinv.2 place_pos⟩
    intro r hr
    have hr' : r ∈ Algebra.adjoin ℚ ((R : Set K) ∪ {s⁻¹, s'⁻¹}) := by
      rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (is_integral_closed_under_adjoin_with_derivation R' F _ hS r hr').2
  have halg : IsAlgebraic R' u := by
    have hc : s * h ^ N ∈ R' := bound_applied (R.mul_mem h_rs_bound (R.pow_mem h_valuation_subring N))
    have hc0 : s * h ^ N ≠ 0 := mul_ne_zero hs0 hP
    refine ⟨Polynomial.C (⟨s * h ^ N, hc⟩ : R') * Polynomial.X - Polynomial.C ⟨s * (h ^ N * u), bound_applied ha⟩,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at this
      apply hc0
      simpa using congrArg Subtype.val this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_assoc]
  have degree_bound_eq_2 : IsIntegral R' (h ^ (2 * N) * (F u / u)) := by
    rw [pow_mul', derivation_quotient_identity_integral_valuation_subring_2 F hu hs0 place_pos hP]
    have hPR : h ^ N ∈ R := R.pow_mem h_valuation_subring N
    refine IsIntegral.sub (IsIntegral.sub ?_ ?_) ?_
    · exact (((is_integral_of_le bound_applied (hF _ ha)).mul (element_in_subalgebra_is_integral (bound_applied ha'))).mul
        (element_in_subalgebra_is_integral hinv.1)).mul (element_in_subalgebra_is_integral hinv.2)
    · exact (element_in_subalgebra_is_integral (bound_applied (R.pow_mem hPR 2))).mul
        ((is_integral_of_le bound_applied (hF _ h_rs_bound)).mul (element_in_subalgebra_is_integral hinv.1))
    · exact (element_in_subalgebra_is_integral (bound_applied hPR)).mul (is_integral_of_le bound_applied (hF _ hPR))
  have := h_int_closure K R' F h u (2 * N) trivial h_fg_property h_prime_ring_exists (bound_applied h_valuation_subring) hh (is_integral_of_le bound_applied h_f_prop) halg degree_bound_eq_2
  exact integral_element_in_valuation_subring_valuation_subring_closure_2 O R' h_mem_o_2 this

end integral_valuation_subring

open bounded_height_framework.derivation_valuation_main.integral_valuation_subring in
theorem derivation_valuation_from_transcendence_basis : derivation_valuation_from_basis := by
  classical
  intro dual ext h_int_closure G h_intro_g E _ O g A h u s s' N D h_rationals_in_o hy hcard hA hh hs hs' hadj hD
  obtain ⟨ι, hfin, ξ, R, hξ, h_sized_2, h_witness_41, h_o_exists, h_aux_result_2, h_last_component_8⟩ := h_intro_g E O g h_rationals_in_o hy hcard
  have := Fintype.ofFinite ι
  obtain ⟨diophantine_approx_class, -, h_norm_bound_4⟩ := dual E.K ⊥ ι ξ ((derivation_logarithmic_matrix.wronskian_transcendence_independence.transcendence_basis_bot_iff ξ).2 hξ)
  have xi_ne_zero : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ E.K E.K := fun j => ξ j • diophantine_approx_class j
  have f_eval_ortho : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * diophantine_approx_class j (ξ k) = _
    rw [h_norm_bound_4]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  have eigenvalue_lower_bound : ∀ j k, ∃ c : ℚ, F j (ξ k) = c • ξ k := fun j k =>
    ⟨if j = k then 1 else 0, by rw [f_eval_ortho]; split_ifs <;> simp⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext E.K ⊥ E.K ι ξ ((derivation_logarithmic_matrix.wronskian_transcendence_independence.transcendence_basis_bot_iff ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, derivation_logarithmic_matrix.wronskian_transcendence_independence.smul_sum_pointwise, sub_eq_zero]
      simp_rw [f_eval_ortho]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h), div_mul_cancel₀ _ (xi_ne_zero k)]
  have h_coeff_bounded_2 : Algebra.adjoin ℚ A ≤ R :=
    Algebra.adjoin_le fun a ha => h_aux_result_2 a trivial (hA a (Set.mem_insert_of_mem _ ha)).1
      (hA a (Set.mem_insert_of_mem _ ha)).2
  have hmem : ∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ R := fun a ha => h_coeff_bounded_2 (hadj a ha)
  have x_minus_base := hA h (Set.mem_insert _ _)
  have log_height_bound_2 : ∀ j, F j u / u ∈ O := fun j =>
    valuation_of_ratio_in_valuation_ring h_int_closure O R h_witness_41 h_o_exists (F j) (h_last_component_8 (F j) (eigenvalue_lower_bound j)).1 N hh (h_aux_result_2 h trivial x_minus_base.1 x_minus_base.2)
      ((h_last_component_8 (F j) (eigenvalue_lower_bound j)).2 h trivial x_minus_base.1) hs hs' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp))
  have h_deg : ∀ j, D (ξ j) / ξ j ∈ O := fun j =>
    (O.valuation_le_one_iff _).1 (hD (ξ j) trivial (h_sized_2 j)).1
  have h_dual_deriv_2 : D u = ∑ j, D (ξ j) / ξ j * F j u := by
    rw [← derivation_logarithmic_matrix.wronskian_transcendence_independence.smul_sum_pointwise, ← hsum]
  rw [h_dual_deriv_2, Finset.sum_div]
  exact sum_mem fun j _ => by rw [mul_div_assoc]; exact O.mul_mem _ _ (h_deg j) (log_height_bound_2 j)

end bounded_height_framework.derivation_valuation_main
