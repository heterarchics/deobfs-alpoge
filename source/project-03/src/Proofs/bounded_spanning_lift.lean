module
public import Proofs.iterated_derivation_integrality
import Proofs.valuation_height_properties
import Proofs.height_bound_estimates_2
import Proofs.integrality_coefficient_criterion

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_3.matrix_filtration_data
open valuation_height_bounds_3.heights_valuations_kahler.height_iterate_bounds

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

set_option maxHeartbeats 1600000 in
private theorem bounded_finite_set_spanning {P : F[X][X]} {t y : K} {e g : ℕ} {H : ℝ} {ι : Type} [Fintype ι]
    {f : ι → K} (hM : entropy_axioms_full P t y) (p_eq_maximal_ideal : P.Monic) (h_deg_le : bounded_bivariate_polynomial P g)
    (h_height_bound_22 : bounded_level_bound P ≤ H) (hι : Fintype.card ι ≤ g)
    (hw : IsIntegral (Algebra.adjoin F {t⁻¹}) (y / t ^ e))
    (hinf : ∀ x : K, IsIntegral (Algebra.adjoin F {t⁻¹}) x → ∃ (q : F[X]) (c : ℕ → F[X]),
      q.eval 0 ≠ 0 ∧
      aeval t⁻¹ q * x = ∑ j ∈ Finset.range P.natDegree, aeval t⁻¹ (c j) * (y / t ^ e) ^ j)
    (hf : ∀ i, IsIntegral (Algebra.adjoin F {t}) (f i) ∧ homogeneous_eval_membership_relation F t y g H (f i))
    (h_deformation : ∀ x : K, IsIntegral (Algebra.adjoin F {t}) x → ∃ (A : F[X][X]) (c : ι → F),
      x = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y + ∑ i, algebraMap F K (c i) * f i)
    (d : ℕ) :
    ∃ s : Finset K, s.card ≤ g * (d + (g * g + (g + 1) ^ 2) + 1) + g ∧
      (∀ b ∈ s, b ∈ integral_pair_set F t d ∧
        homogeneous_eval_membership_relation F t y (d + g * g + 2 * (g * g + (g + 1) ^ 2) + 1 + g)
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
            (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) +
              (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
                ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g : ℕ) *
                  (4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) *
            (1 + H)) b) ∧
      ∀ x ∈ integral_pair_set F t d, x ∈ Submodule.span F (s : Set K) := by
  classical
  set congruence_lift_existence := g * g + (g + 1) ^ 2 with hDN
  set frobenius_element := g * (d + congruence_lift_existence + 1) + g with h_sc_reaches
  set C0 : ℝ := 4 * ((g : ℝ) + 2) ^ 2 * ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) with valuation_compat_3
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ht_nonneg_valuation_height_bounds_5 _) h_height_bound_22
  set n := P.natDegree with hn
  have quadratic_form_real_part_nonnegativity : 0 < n := hM.natDegree_pos
  have hng : n ≤ g := h_deg_le.1
  have h_deriv_approx : P.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y = 0 := hM.root
  have h_r_bound_le_qy : (1 : ℝ) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) := one_le_pow₀ (by linarith)
  have h_residual : ((g : ℝ) + 2) ^ (g + 1) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) :=
    pow_le_pow_right₀ (by linarith) (by nlinarith)
  have c0_nonneg : 0 ≤ C0 := by positivity
  choose A B hB0 auxiliary_result h_choice_5 h_height_bound_36 choose_extra hAB using fun i => (hf i).2
  choose Q R house_choice h_integrally_closed h_sign_order_bounds h_approx_prop_2 using fun i => solution_degree_decomposition p_eq_maximal_ideal h_deg_le h_height_bound_22 (auxiliary_result i) (h_height_bound_36 i) hH hH
  set centralizer_extension : F[X] := ∏ i, B i with hBc
  have h_weight_nonneg : centralizer_extension ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hB0 i
  obtain ⟨h_degree_bound_28, product_degree_bound⟩ := polynomial_product_degree_height_bound Finset.univ B hH h_choice_5 choose_extra
  have h_nat_degree_bound_6 : centralizer_extension.natDegree ≤ g * g := h_degree_bound_28.trans (Nat.mul_le_mul_right _ hι)
  have h_coeff_bound_10 : ∀ m, ht (centralizer_extension.coeff m) ≤ C0 * (1 + H) := by
    intro m
    refine (product_degree_bound m).trans ?_
    have : ((g : ℝ) + 2) ^ (Finset.univ.card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
      pow_le_pow_right₀ (by linarith) (by simpa using Nat.succ_le_succ hι)
    have h4 : (1 : ℝ) ≤ 4 * ((g : ℝ) + 2) ^ 2 := by
      have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
      nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
          mul_le_mul_of_nonneg_right (this.trans h_residual) (by linarith)
      _ = 1 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) := by ring
      _ ≤ 4 * ((g : ℝ) + 2) ^ 2 * (((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H)) :=
          mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by rw [valuation_compat_3]; ring
  set top_element_construction_elements_and_measures : ι → F[X] := fun i => ∏ k ∈ Finset.univ.erase i, B k with h_ball_open
  have hsplit : ∀ i, centralizer_extension = B i * top_element_construction_elements_and_measures i := fun i =>
    (Finset.mul_prod_erase Finset.univ B (Finset.mem_univ i)).symm
  set set_top_elem_coeffs : ι → Fin n → F[X] := fun i j => top_element_construction_elements_and_measures i * (R i).coeff j with witness_top_elements
  have hBf : ∀ i, aeval t centralizer_extension * f i = ∑ j : Fin n, aeval t (set_top_elem_coeffs i j) * y ^ (j : ℕ) := by
    intro i
    have hr : (A i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        (R i).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [house_choice i, eval₂_add, eval₂_mul, h_deriv_approx, zero_mul, zero_add]
    rw [hsplit i, map_mul, mul_comm (aeval t (B i)), mul_assoc, hAB i, hr,
      eval₂_eq_sum quadratic_form_real_part_nonnegativity (h_integrally_closed i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [witness_top_elements, map_mul]
    ring
  have h_exists_n : ∀ i j, (set_top_elem_coeffs i j).natDegree ≤ congruence_lift_existence := by
    intro i j
    obtain ⟨hd, -⟩ := polynomial_product_degree_height_bound (Finset.univ.erase i) B hH h_choice_5 choose_extra
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    calc _ ≤ (top_element_construction_elements_and_measures i).natDegree + ((R i).coeff j).natDegree := natDegree_mul_le
      _ ≤ g * g + (g + 1) ^ 2 := add_le_add (hd.trans (Nat.mul_le_mul_right _ hc)) (h_sign_order_bounds i j)
  have h_coeff_bound_2 : ∀ i j m, ht ((set_top_elem_coeffs i j).coeff m) ≤ C0 * (1 + H) := by
    intro i j m
    obtain ⟨hd, hh⟩ := polynomial_product_degree_height_bound (Finset.univ.erase i) B hH h_choice_5 choose_extra
    have hc : (Finset.univ.erase i).card ≤ g :=
      (Finset.card_le_univ _).trans hι
    have h_coeff_bound_15 : ∀ k, ht ((top_element_construction_elements_and_measures i).coeff k) ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (1 + H) := by
      intro k
      refine (hh k).trans ?_
      have : ((g : ℝ) + 2) ^ ((Finset.univ.erase i).card + 1) ≤ ((g : ℝ) + 2) ^ (g + 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc _ ≤ ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2) * (H + 1) :=
            mul_le_mul_of_nonneg_right (this.trans h_residual) (by linarith)
        _ = _ := by ring
    have h1 := polynomial_product_coeff_height_bound (D := g * g) (hd.trans (Nat.mul_le_mul_right _ hc)) h_coeff_bound_15
      (fun k => h_approx_prop_2 i j k) (by positivity) m
    refine h1.trans ?_
    have hgg : ((g * g : ℕ) : ℝ) + 1 ≤ ((g : ℝ) + 2) ^ 2 := by push_cast; nlinarith
    set Y := ((g : ℝ) + 2) ^ (4 * (g + 2) ^ 2)
    have hS : Y * (1 + H) + Y * (1 + H + H) + 1 ≤ 4 * Y * (1 + H) := by nlinarith
    calc _ ≤ ((g : ℝ) + 2) ^ 2 * (4 * Y * (1 + H)) :=
          mul_le_mul hgg hS (by positivity) (by positivity)
      _ = _ := by rw [valuation_compat_3]; ring
  set lie_algebra_matrix_realization := d + congruence_lift_existence with algebra_map_prod
  let E : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → K := Sum.elim (fun p => t ^ (p.2 : ℕ) * y ^ (p.1 : ℕ)) f
  let inductive_step_bounded_approximation_arrays : (((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F) → Fin n → F[X] := fun v j =>
    (∑ p : Fin n × Fin (lie_algebra_matrix_realization + 1),
      if p.1 = j then C (v (Sum.inl p)) * (centralizer_extension * X ^ (p.2 : ℕ)) else 0) +
      ∑ i, C (v (Sum.inr i)) * set_top_elem_coeffs i j
  let entry : Fin n → ℕ → ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F := fun j m => Sum.elim
    (fun p => if p.1 = j then (centralizer_extension * X ^ (p.2 : ℕ)).coeff m else 0) (fun i => (set_top_elem_coeffs i j).coeff m)
  have hcoeff : ∀ v j m, (inductive_step_bounded_approximation_arrays v j).coeff m = ∑ c, entry j m c * v c := by
    intro v j m
    simp only [inductive_step_bounded_approximation_arrays, entry, coeff_add, finsetSum_coeff, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun p _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · split_ifs
      · rw [coeff_C_mul, mul_comm]
      · simp
    · rw [coeff_C_mul, mul_comm]
  have h_aeval_transfer : ∀ i, aeval t centralizer_extension * f i = ∑ j : Fin n, aeval t (set_top_elem_coeffs i j) * y ^ (j : ℕ) := hBf
  have hident : ∀ v : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F, aeval t centralizer_extension * ∑ c, v c • E c =
      ∑ j : Fin n, aeval t (inductive_step_bounded_approximation_arrays v j) * y ^ (j : ℕ) := by
    intro v
    have h1 : ∑ j : Fin n, ∑ p : Fin n × Fin (lie_algebra_matrix_realization + 1),
        aeval t (if p.1 = j then C (v (Sum.inl p)) * (centralizer_extension * X ^ (p.2 : ℕ)) else 0) * y ^ (j : ℕ) =
        ∑ p : Fin n × Fin (lie_algebra_matrix_realization + 1), aeval t centralizer_extension * (v (Sum.inl p) • E (Sum.inl p)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1 (fun j _ hj => by
        rw [ite_eq_right (fun h => hj h.symm), map_zero,
        zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte, map_mul, aeval_C, map_pow, aeval_X, Algebra.smul_def, E,
        Sum.elim_inl]
      ring
    have h2 : ∑ j : Fin n, ∑ i, aeval t (C (v (Sum.inr i)) * set_top_elem_coeffs i j) * y ^ (j : ℕ) =
        ∑ i, aeval t centralizer_extension * (v (Sum.inr i) • E (Sum.inr i)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [E, Sum.elim_inr]
      rw [Algebra.smul_def, mul_left_comm, h_aeval_transfer i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, aeval_C]
      ring
    rw [Fintype.sum_sum_type, mul_add, Finset.mul_sum, Finset.mul_sum, ← h1, ← h2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [inductive_step_bounded_approximation_arrays, map_add, add_mul, map_sum, Finset.sum_mul]
  set n_degree_sum := lie_algebra_matrix_realization + g * g + congruence_lift_existence + 1 with h_comap_ideal
  have h_degree_bound_49 : ∀ v j, (inductive_step_bounded_approximation_arrays v j).natDegree ≤ lie_algebra_matrix_realization + g * g + congruence_lift_existence := by
    intro v j
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_sum_le_of_forall_le _ _ fun p _ => ?_
      split_ifs
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        have h1 := p.2.isLt
        have h2 := natDegree_X_pow_le (R := F) (p.2 : ℕ)
        linarith
      · simp
    · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      refine (natDegree_C_mul_le _ _).trans ((h_exists_n i j).trans ?_)
      linarith
  have h_p_divides : ∀ j m c, ht (entry j m c) ≤ C0 * (1 + H) := by
    intro j m c
    cases c with
    | inl p =>
      simp only [entry, Sum.elim_inl]
      split_ifs
      · rw [coeff_mul_X_pow']
        split_ifs
        · exact h_coeff_bound_10 _
        · rw [ht_zero_valuation_height_bounds_5]; positivity
      · rw [ht_zero_valuation_height_bounds_5]; positivity
    | inr i => exact h_coeff_bound_2 i j m
  have existence_of_differentiable_determinant_function : ∀ v : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F,
      Matrix.mulVec (fun (r : {r : Fin n × Fin n_degree_sum //
        d + centralizer_extension.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c => entry r.1.1 r.1.2 c) v = 0 ↔
      ∀ j : Fin n, ∀ m, d + centralizer_extension.natDegree < m + e * (j : ℕ) → (inductive_step_bounded_approximation_arrays v j).coeff m = 0 := by
    intro v
    constructor
    · intro h j m hm
      by_cases hmM : m < n_degree_sum
      · have := congrFun h ⟨(j, ⟨m, hmM⟩), hm⟩
        simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
        rw [hcoeff]
        exact this
      · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h_degree_bound_49 v j) (by omega))
    · intro h
      funext r
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← hcoeff]
      exact h _ _ r.2
  obtain ⟨w, hw0, valuation_bound_10, kernel_height_bound⟩ := kernel_basis_height_bound
    (fun (r : {r : Fin n × Fin n_degree_sum // d + centralizer_extension.natDegree < (r.2 : ℕ) + e * (r.1 : ℕ)}) c =>
      entry r.1.1 r.1.2 c) (C0 * (1 + H)) (by positivity) (fun r c => h_p_divides _ _ _)
  have h_integral_2 : IsIntegral (Algebra.adjoin F {t}) t := by
    have : t = algebraMap (Algebra.adjoin F {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
    rw [this]
    exact isIntegral_algebraMap
  have h_decomp_2 := monic_minpoly_implies_integral hM p_eq_maximal_ideal
  have h_alg_hom : ∀ v : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F,
      IsIntegral (Algebra.adjoin F {t}) (∑ c, v c • E c) := by
    intro v
    refine Subalgebra.sum_mem (integralClosure (Algebra.adjoin F {t}) K) fun c _ => ?_
    change IsIntegral _ _
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F (Algebra.adjoin F {t}) K]
    refine isIntegral_algebraMap.mul ?_
    cases c with
    | inl p => exact (h_integral_2.pow _).mul (h_decomp_2.pow _)
    | inr i => exact (hf i).1
  have fiber_product_construction : ∀ v : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F, aeval t centralizer_extension * ∑ c, v c • E c =
      ∑ j ∈ Finset.range n, aeval t (if h : j < n then inductive_step_bounded_approximation_arrays v ⟨j, h⟩ else 0) * y ^ j := by
    intro v
    rw [hident, ← Fin.sum_univ_eq_sum_range
      (fun j => aeval t (if h : j < n then inductive_step_bounded_approximation_arrays v ⟨j, h⟩ else 0) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dite_eq_left j.isLt]
  have hmem : ∀ v : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F,
      (∀ j : Fin n, ∀ m, d + centralizer_extension.natDegree < m + e * (j : ℕ) → (inductive_step_bounded_approximation_arrays v j).coeff m = 0) →
      ∑ c, v c • E c ∈ integral_pair_set F t d := by
    intro v boolean_component_weight
    refine ⟨h_alg_hom v, (integrality_coefficient_criterion hM e d hw hinf centralizer_extension h_weight_nonneg _ _ (h_alg_hom v) (fiber_product_construction v)).mpr ?_⟩
    intro j hj m hm
    rw [dite_eq_left hj]
    exact boolean_component_weight ⟨j, hj⟩ m hm
  have hcard : Fintype.card ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) ≤ frobenius_element := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [h_sc_reaches]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hng) hι
  have h_proj_coeff_bound : ∀ k j m, ht ((inductive_step_bounded_approximation_arrays (w k) j).coeff m) ≤
      (frobenius_element : ℝ) * (C0 + frobenius_element.factorial * (frobenius_element * C0 + 1) + 1) * (1 + H) := by
    intro k j m
    rw [hcoeff]
    refine (ht_sum_le_sum_ht_plus_log2 _ _).trans ?_
    set N := Fintype.card ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι)
    have log_height_bound_2 : ∀ c, ht (entry j m c * w k c) ≤
        C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1) :=
      fun c => (ht_mul_le_valuation_height_bounds_5 _ _).trans (add_le_add (h_p_divides j m c) (kernel_height_bound k c))
    calc _ ≤ ∑ c : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι),
          (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) +
            ((Finset.univ : Finset ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι)).card : ℝ) :=
          add_le_add (Finset.sum_le_sum fun c _ => log_height_bound_2 c) le_rfl
      _ = N * (C0 * (1 + H) + N.factorial * (N * (C0 * (1 + H)) + 1)) + N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := numeric_inequality_for_height_estimates hcard c0_nonneg hH
  have sc_reaches_one_le : 1 ≤ frobenius_element := by rw [h_sc_reaches]; nlinarith
  refine ⟨Finset.univ.image (fun k => ∑ c, w k c • E c), ?_, ?_, ?_⟩
  · exact Finset.card_image_le.trans (by simpa using hcard)
  · intro b hb
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hb
    have hk := (existence_of_differentiable_determinant_function (w k)).mp (hw0 k)
    refine ⟨hmem _ hk, ?_⟩
    have h_chart_def : ∀ i, (∑ j : Fin n, C (inductive_step_bounded_approximation_arrays (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = 0 ∨
        ∃ j, (∑ j : Fin n, C (inductive_step_bounded_approximation_arrays (w k) j) * (X : F[X][X]) ^ (j : ℕ)).coeff i = inductive_step_bounded_approximation_arrays (w k) j := by
      intro i
      simp only [finsetSum_coeff, coeff_C_mul_X_pow]
      by_cases hi : i < n
      · right
        refine ⟨⟨i, hi⟩, ?_⟩
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => ite_eq_right fun h => hb (Fin.ext h.symm))
          (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      · left
        exact Finset.sum_eq_zero fun j _ => ite_eq_right fun (h : i = (j : ℕ)) => hi (h ▸ j.isLt)
    have h_det_norm_lower_bound : C0 * (1 + H) ≤ (frobenius_element : ℝ) * (C0 + frobenius_element.factorial * (frobenius_element * C0 + 1) + 1) * (1 + H) := by
      have h1 : (1 : ℝ) ≤ frobenius_element := by exact_mod_cast sc_reaches_one_le
      have h2 : C0 ≤ (frobenius_element : ℝ) * (C0 + frobenius_element.factorial * (frobenius_element * C0 + 1) + 1) := by
        have : C0 ≤ C0 + frobenius_element.factorial * (frobenius_element * C0 + 1) + 1 := by
          have : (0 : ℝ) ≤ frobenius_element.factorial * (frobenius_element * C0 + 1) := by positivity
          linarith
        nlinarith
      exact mul_le_mul_of_nonneg_right h2 (by linarith)
    refine ⟨∑ j : Fin n, C (inductive_step_bounded_approximation_arrays (w k) j) * (X : F[X][X]) ^ (j : ℕ), centralizer_extension, h_weight_nonneg, ⟨?_, fun i => ?_⟩,
      ?_, fun i m => ?_, fun m => (h_coeff_bound_10 m).trans h_det_norm_lower_bound, ?_⟩
    · refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans ?_
      have := j.isLt
      linarith
    · rcases h_chart_def i with h | ⟨j, h⟩
      · rw [h]; simp
      · rw [h]; refine (h_degree_bound_49 _ _).trans ?_; linarith
    · linarith
    · rcases h_chart_def i with h | ⟨j, h⟩
      · rw [h, coeff_zero, ht_zero_valuation_height_bounds_5]; positivity
      · rw [h]; exact h_proj_coeff_bound k j m
    · rw [hident]
      simp only [eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_X_pow]
      rfl
  · intro x hx
    obtain ⟨e_two_arg_function, c, hx0⟩ := h_deformation x hx.1
    set mv_poly_ring_weighted_homogeneity_frobenius_approximation := e_two_arg_function %ₘ P with r_nonneg
    have h_coeff_zero_3 : ∀ j, n ≤ j → mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j = 0 := by
      intro j hj
      apply coeff_eq_zero_of_degree_lt
      calc mv_poly_ring_weighted_homogeneity_frobenius_approximation.degree < P.degree := degree_modByMonic_lt _ p_eq_maximal_ideal
        _ = n := degree_eq_natDegree p_eq_maximal_ideal.ne_zero
        _ ≤ j := by exact_mod_cast hj
    have h_poly_coeff_nonneg : e_two_arg_function.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y =
        mv_poly_ring_weighted_homogeneity_frobenius_approximation.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      conv_lhs => rw [← modByMonic_add_div e_two_arg_function P]
      rw [eval₂_add, eval₂_mul, h_deriv_approx, zero_mul, add_zero]
    let M' : Fin n → F[X] := fun j => centralizer_extension * mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j + ∑ i, C (c i) * set_top_elem_coeffs i j
    have aeval_transfer_eq_sum : aeval t centralizer_extension * x = ∑ j : Fin n, aeval t (M' j) * y ^ (j : ℕ) := by
      have h2 : ∑ i, aeval t centralizer_extension * (algebraMap F K (c i) * f i) =
          ∑ j : Fin n, ∑ i, aeval t (C (c i) * set_top_elem_coeffs i j) * y ^ (j : ℕ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_left_comm, h_aeval_transfer i, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, aeval_C]
        ring
      rw [hx0, h_poly_coeff_nonneg, eval₂_eq_sum quadratic_form_real_part_nonnegativity h_coeff_zero_3, mul_add, Finset.mul_sum, Finset.mul_sum, h2,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [M', map_add, map_mul, map_sum, add_mul, Finset.sum_mul]
      ring
    have h_extra_42 : aeval t centralizer_extension * x = ∑ j ∈ Finset.range n,
        aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j := by
      rw [aeval_transfer_eq_sum, ← Fin.sum_univ_eq_sum_range
        (fun j => aeval t (if h : j < n then M' ⟨j, h⟩ else 0) * y ^ j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dite_eq_left j.isLt]
    have h_nilpotent_5 := (integrality_coefficient_criterion hM e d hw hinf centralizer_extension h_weight_nonneg _ x hx.1 h_extra_42).mp hx.2
    have term_egrzjr : ∀ j : Fin n, ∀ m, d + centralizer_extension.natDegree < m + e * (j : ℕ) → (M' j).coeff m = 0 := by
      intro j m hm
      have := h_nilpotent_5 j j.isLt m hm
      rwa [dite_eq_left j.isLt] at this
    have h_coeff_degree_lt : ∀ j : Fin n, (mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j).natDegree < lie_algebra_matrix_realization + 1 := by
      intro j
      have h_nat_degree_9 : (M' j).natDegree ≤ d + centralizer_extension.natDegree :=
        natDegree_le_iff_coeff_eq_zero.mpr fun m hm => term_egrzjr j m (by
          have : d + centralizer_extension.natDegree < m := by exact_mod_cast hm
          omega)
      have hS : (∑ i, C (c i) * set_top_elem_coeffs i j).natDegree ≤ congruence_lift_existence :=
        natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (h_exists_n i j)
      by_cases h0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j = 0
      · rw [h0, natDegree_zero]; omega
      have heq : centralizer_extension * mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j = M' j - ∑ i, C (c i) * set_top_elem_coeffs i j := by
        simp only [M', add_sub_cancel_right]
      have h1 : (centralizer_extension * mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j).natDegree = centralizer_extension.natDegree + (mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j).natDegree :=
        natDegree_mul h_weight_nonneg h0
      have h2 : (centralizer_extension * mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j).natDegree ≤ d + centralizer_extension.natDegree + congruence_lift_existence := by
        rw [heq]
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · exact h_nat_degree_9.trans (Nat.le_add_right _ _)
        · exact hS.trans (Nat.le_add_left _ _)
      rw [h1] at h2
      linarith only [h2, algebra_map_prod]
    obtain ⟨v, v_def_x⟩ : ∃ v : ((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F,
        v = Sum.elim (fun p => (mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff p.1).coeff p.2) c := ⟨_, rfl⟩
    have hsum : ∀ a : F[X], a.natDegree < lie_algebra_matrix_realization + 1 →
        ∑ k : Fin (lie_algebra_matrix_realization + 1), C (a.coeff k) * X ^ (k : ℕ) = a := by
      intro a ha
      rw [Fin.sum_univ_eq_sum_range (fun k => C (a.coeff k) * X ^ k)]
      conv_rhs => rw [as_sum_range' a (lie_algebra_matrix_realization + 1) ha]
      simp only [C_mul_X_pow_eq_monomial]
    have h_eval_property : ∀ j, inductive_step_bounded_approximation_arrays v j = M' j := by
      intro j
      simp only [inductive_step_bounded_approximation_arrays, M', v_def_x, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j
        (fun b _ hb => Finset.sum_eq_zero fun k _ => ite_eq_right hb)
        (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]
      conv_rhs => rw [← hsum (mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j) (h_coeff_degree_lt j)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h_diff_det := (existence_of_differentiable_determinant_function v).mpr fun j m hm => by rw [h_eval_property]; exact term_egrzjr j m hm
    have h_span_range_3 := valuation_bound_10 v h_diff_det
    have h_phi_eq_sum : ∑ c', v c' • E c' = x := by
      rw [Fintype.sum_sum_type, hx0, h_poly_coeff_nonneg, eval₂_eq_sum quadratic_form_real_part_nonnegativity h_coeff_zero_3]
      congr 1
      · rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [aeval_eq_sum_range' (h_coeff_degree_lt j), Finset.sum_mul,
          ← Fin.sum_univ_eq_sum_range (fun k => (mv_poly_ring_weighted_homogeneity_frobenius_approximation.coeff j).coeff k • t ^ k * y ^ (j : ℕ))]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [v_def_x, E, Sum.elim_inl, smul_mul_assoc]
      · refine Finset.sum_congr rfl fun i _ => ?_
        simp only [v_def_x, E, Sum.elim_inr, Algebra.smul_def]
    let L : (((Fin n × Fin (lie_algebra_matrix_realization + 1)) ⊕ ι) → F) →ₗ[F] K :=
      { toFun := fun u => ∑ c', u c' • E c'
        map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun r a => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have := Submodule.apply_mem_span_image_of_mem_span L h_span_range_3
    rw [← h_phi_eq_sum]
    refine Submodule.span_mono ?_ this
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)

theorem lift_preserves_spanning_holds : lift_preserves_spanning := by
  intro G G' hGG' F K _ _ _ _ P t y e g H ι _ f _ hM p_eq_maximal_ideal h_deg_le h_height_bound_22 _ hι hw hinf hf h_deformation d
  obtain ⟨s, hs, aeval_homogeneous_scaling_span_integrality_transcendence, homogeneous_submodule_as_span⟩ := bounded_finite_set_spanning hM p_eq_maximal_ideal h_deg_le h_height_bound_22 hι hw hinf hf h_deformation d
  have hH : 0 ≤ H := le_trans (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => ht_nonneg_valuation_height_bounds_5 _) h_height_bound_22
  have hg : 1 ≤ g := hM.natDegree_pos.trans_le h_deg_le.1
  obtain ⟨h1, h2, h3⟩ := six_iterate_lower_bounds hGG'.1 (d := d) hg
  have gram_det_to_integrality : G^[6] (g + d) ≤ G' (g + d) :=
    (iterate_mono_le hGG'.1 (by norm_num : 6 ≤ 99) le_rfl).trans (hGG'.2 _)
  refine ⟨s, hs.trans (h1.trans gram_det_to_integrality), fun b hb => ⟨(aeval_homogeneous_scaling_span_integrality_transcendence b hb).1, condition_monotone_in_parameters (aeval_homogeneous_scaling_span_integrality_transcendence b hb).2
    (h2.trans gram_det_to_integrality) ?_⟩, homogeneous_submodule_as_span⟩
  refine mul_le_mul_of_nonneg_right ?_ (by linarith)
  have h_g3_fixed := h3.trans gram_det_to_integrality
  have : (((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
      (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2) +
        (g * (d + (g * g + (g + 1) ^ 2) + 1) + g).factorial *
          ((g * (d + (g * g + (g + 1) ^ 2) + 1) + g) *
            (4 * (g + 2) ^ 2 * (g + 2) ^ (4 * (g + 2) ^ 2)) + 1) + 1) : ℕ) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast h_g3_fixed
  refine le_trans (le_of_eq ?_) this
  push_cast
  ring

end valuation_height_bounds_3.heights_valuations_kahler
