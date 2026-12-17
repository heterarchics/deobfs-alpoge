import Mathlib
import Proofs.normalized_log_height_2
import Proofs.height_field_extension_3
import Proofs.hilbert_irreducibility_height_bounds
import Proofs.sl2_matrix_divisibility
import Proofs.hecke_finiteness_tangent
import Proofs.zero_set_factorization
import Proofs.hecke_algebraic_condition
import Proofs.algebraic_number_log_height
import Proofs.prime_ideal_trdeg_factor
import Proofs.sl2z_congruence_cusp
import Proofs.height_bound_elliptic_curve

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open IntermediateField Polynomial Height

noncomputable section

theorem logHeight_le_sum_logHeight_one_schwarz_lemma_height_resultants {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*}
    [Fintype ι] (r : ι → K) : logHeight r ≤ ∑ i, logHeight₁ (r i) := by
  classical
  let e := Fintype.equivFin ι
  have h1 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_sum_bound_auxiliary_vanishing_and_main_results (r ∘ e.symm)
  rw [logHeight_comp_equiv] at h1
  have h2 : ∑ i : Fin (Fintype.card ι), logHeight₁ ((r ∘ e.symm) i) = ∑ i, logHeight₁ (r i) :=
    Equiv.sum_comp e.symm (fun i => logHeight₁ (r i))
  linarith

theorem logHeight_powers_bound {K : Type*} [Field K] [AdmissibleAbsValues K] (δ : ℕ) (φ : K) :
    logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) ≤ δ * logHeight₁ φ := by
  classical
  let x : Fin δ → Fin 2 → K := fun _ => ![φ, 1]
  have hx : ∀ a, x a ≠ 0 := fun a h0 =>
    (one_ne_zero : (1 : K) ≠ 0) (by simpa [x] using congrFun h0 1)
  let f : Fin (δ + 1) → (Fin δ → Fin 2) := fun j a => if (a : ℕ) < j then 0 else 1
  have hT : (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a)) ∘ f =
      fun j : Fin (δ + 1) => φ ^ (j : ℕ) := by
    ext j
    have hj := j.isLt
    have e1 : ∀ a : Fin δ, x a (f j a) = if (a : ℕ) < j then φ else 1 := by
      intro a
      simp only [x, f]
      split_ifs <;> rfl
    simp only [Function.comp_apply, e1]
    rw [Fin.prod_univ_eq_prod_range (fun a => if a < (j : ℕ) then φ else 1) δ, Finset.prod_ite,
      Finset.prod_const, Finset.prod_const_one, mul_one]
    have hf : (Finset.range δ).filter (fun a => a < (j : ℕ)) = Finset.range j := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.card_range]
  have h1 := logHeight_comp_le f (fun I : Fin δ → Fin 2 ↦ ∏ a, x a (I a))
  rw [hT, logHeight_fun_prod_eq hx] at h1
  simpa [x, logHeight₁_eq_logHeight] using h1

theorem schwarz_lemma_height_bound {K : Type*} [Field K] [AdmissibleAbsValues K] (d δ : ℕ)
    (hd : 1 ≤ d) (A : Fin (d + 1) × Fin (δ + 1) → K) (φ y : K)
    (hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ ^ (j : ℕ) ≠ 0)
    (h : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)) * y ^ (i : ℕ) = 0) :
    logHeight₁ y ≤ (totalWeight K : ℝ) * Real.log d + (totalWeight K : ℝ) * Real.log (δ + 1) +
      ∑ nat_log_eval, logHeight₁ (A nat_log_eval) + δ * logHeight₁ φ := by
  let r : Fin (d + 1) → K := fun i => ∑ j : Fin (δ + 1), A (i, j) * φ ^ (j : ℕ)
  have h_house_bound_m := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.mul_height_one_root_bound d hd r hr y h
  have finrank_pos_5 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  have h1 : logHeight₁ y ≤ Real.log ((d : ℝ) ^ totalWeight K * mulHeight r) :=
    Real.log_le_log (mulHeight₁_pos _) h_house_bound_m
  rw [Real.log_mul (pow_ne_zero _ finrank_pos_5) (mulHeight_ne_zero r), Real.log_pow,
    ← logHeight_eq_log_mulHeight] at h1
  have h2 : logHeight r ≤ totalWeight K * Real.log (Nat.card (Fin (δ + 1))) + logHeight A +
      logHeight (fun j : Fin (δ + 1) => φ ^ (j : ℕ)) :=
    logHeight_linearMap_apply_le A (fun j : Fin (δ + 1) => φ ^ (j : ℕ))
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at h2
  have h3 := logHeight_le_sum_logHeight_one_schwarz_lemma_height_resultants A
  have h4 := logHeight_powers_bound δ φ
  linarith

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open IntermediateField Polynomial Height

noncomputable section

theorem eval_eval_map_eq (φ y : ℂ) (G : Polynomial (Polynomial ℂ)) :
    Polynomial.evalEval φ y G = (G.map (Polynomial.evalRingHom φ)).eval y := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => rw [Polynomial.evalEval_add, hp, hq, Polynomial.map_add, Polynomial.eval_add]
  | monomial n a => simp [Polynomial.evalEval]

theorem smooth_approximation_existence_holds_schwarz_lemma_height_resultants : ideal_geometry_conjectures.height_diophantine_ideal_bounds.minimal_prime_bounds := by
  intro G δ halg total_coeff_degree
  classical
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + Real.log ((δ : ℝ) + 1) +
    ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff i).coeff j), ?_⟩
  intro φ y hφ bounded_integral_power_and_root kernel_nonzero
  set f := G.map (Polynomial.evalRingHom φ) with hf
  have h_deg : ∀ i, f.coeff i = ∑ j ∈ Finset.range (δ + 1), (G.coeff i).coeff j * φ ^ j := by
    intro i
    rw [hf, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (total_coeff_degree i))]
  have hfy : f.eval y = 0 := by rw [← eval_eval_map_eq]; exact bounded_integral_power_and_root
  have h_eq_aeval : f.natDegree ≤ G.natDegree := Polynomial.natDegree_map_le
  have hd : 1 ≤ f.natDegree := by
    by_contra h0
    have h_val_bound_12 : f.natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h_val_bound_12
    rw [hC, Polynomial.eval_C] at hfy
    apply kernel_nonzero
    rw [hC, hfy, map_zero]
  have h_phi_in_intermediate_field : ∀ L : IntermediateField ℚ ℂ, φ ∈ L →
      (∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L) → ∀ n, f.coeff n ∈ L := by
    intro L h_phi_eq_i g_in_closure n
    by_cases hn : n ≤ G.natDegree
    · rw [h_deg]
      exact sum_mem fun j hj => mul_mem (g_in_closure n hn j (by
        have := Finset.mem_range.mp hj; omega)) (pow_mem h_phi_eq_i _)
    · rw [hf, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      exact zero_mem _
  let T : Finset ℂ := insert φ ((Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1)).image
    (fun nat_log_eval : ℕ × ℕ => (G.coeff nat_log_eval.1).coeff nat_log_eval.2))
  have h_all_algebraic_2 : ∀ z ∈ T, IsAlgebraic ℚ z := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hφ
    · obtain ⟨nat_log_eval, _, rfl⟩ := Finset.mem_image.mp hz
      exact halg _ _
  have h_primes_iff : ∀ L : IntermediateField ℚ ℂ, (∀ z ∈ T, z ∈ L) →
      ∀ i, i ≤ G.natDegree → ∀ j, j ≤ δ → (G.coeff i).coeff j ∈ L := by
    intro L hL i hi j hj
    have hij : ((i, j) : ℕ × ℕ) ∈ Finset.range (G.natDegree + 1) ×ˢ Finset.range (δ + 1) :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    exact hL _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun nat_log_eval : ℕ × ℕ => (G.coeff nat_log_eval.1).coeff nat_log_eval.2) hij))
  obtain ⟨ackermann_13, hF0, hm0⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.finite_dim_intermediate_field_exists T h_all_algebraic_2
  have h_yh : IsAlgebraic ℚ y := by
    have : Algebra.IsAlgebraic ℚ ackermann_13 := Algebra.IsAlgebraic.of_finite ℚ ackermann_13
    have hlift : f ∈ Polynomial.lifts (algebraMap ackermann_13 ℂ) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      exact ⟨⟨f.coeff n, h_phi_in_intermediate_field ackermann_13 (hm0 φ (Finset.mem_insert_self _ _)) (h_primes_iff ackermann_13 hm0) n⟩, rfl⟩
    obtain ⟨g, hg⟩ := (Polynomial.mem_lifts f).mp hlift
    have hg0 : g ≠ 0 := by
      rintro rfl
      apply kernel_nonzero
      rw [← hg, Polynomial.map_zero]
    have h_algebraic_independence : IsAlgebraic ackermann_13 y :=
      ⟨g, hg0, by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hg, hfy]⟩
    exact IsAlgebraic.restrictScalars ℚ h_algebraic_independence
  obtain ⟨F, hF, hm⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.finite_dim_intermediate_field_exists (insert y T) (by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h_yh
    · exact h_all_algebraic_2 z hz)
  have : NumberField F := {}
  have h_applied_15 : ∀ z ∈ T, z ∈ F := fun z hz => hm z (Finset.mem_insert_of_mem hz)
  have squared_polynomial_bound := h_primes_iff F h_applied_15
  set d := f.natDegree with iterated_deriv_eq
  have hA1 : ∀ i : Fin (d + 1), (i : ℕ) ≤ G.natDegree := fun i => by
    have := i.isLt
    omega
  have hA2 : ∀ j : Fin (δ + 1), (j : ℕ) ≤ δ := fun j => Nat.lt_succ_iff.mp j.isLt
  let A : Fin (d + 1) × Fin (δ + 1) → F := fun nat_log_eval =>
    ⟨(G.coeff nat_log_eval.1).coeff nat_log_eval.2, squared_polynomial_bound _ (hA1 nat_log_eval.1) _ (hA2 nat_log_eval.2)⟩
  let φ' : F := ⟨φ, h_applied_15 φ (Finset.mem_insert_self _ _)⟩
  let y' : F := ⟨y, hm y (Finset.mem_insert_self _ _)⟩
  have height_bound_bilinear : ∀ i : Fin (d + 1),
      algebraMap F ℂ (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) = f.coeff i := by
    intro i
    rw [map_sum, h_deg, ← Fin.sum_univ_eq_sum_range (fun j => (G.coeff i).coeff j * φ ^ j)]
    simp only [map_mul, map_pow]
    rfl
  have hr : ∑ j : Fin (δ + 1), A (Fin.last d, j) * φ' ^ (j : ℕ) ≠ 0 := by
    intro h0
    have h1 := height_bound_bilinear (Fin.last d)
    rw [h0, map_zero, Fin.val_last] at h1
    exact kernel_nonzero (Polynomial.leadingCoeff_eq_zero.mp h1.symm)
  have hsum : ∑ i : Fin (d + 1), (∑ j : Fin (δ + 1), A (i, j) * φ' ^ (j : ℕ)) * y' ^ (i : ℕ) = 0 := by
    apply (algebraMap F ℂ).injective
    rw [map_sum, map_zero]
    simp only [map_mul, map_pow, height_bound_bilinear]
    rw [Polynomial.eval_eq_sum_range, ← Fin.sum_univ_eq_sum_range] at hfy
    exact hfy
  have hL := schwarz_lemma_height_bound d δ hd A φ' y' hr hsum
  rw [ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.total_weight_equals_degree_algebraic_number_height_bounds F] at hL
  have hn := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.finrank_positive_valuation_height_bounds_5_2 F
  set n : ℝ := (Module.finrank ℚ F : ℝ) with h_degree_eq_7
  have hy : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y = logHeight₁ y' / n := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.norm_dominated_by_generator F y'
  have h_phi_nonzero : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation φ = logHeight₁ φ' / n := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.norm_dominated_by_generator F φ'
  have h_remaining_12 : ∀ nat_log_eval, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff nat_log_eval.1).coeff nat_log_eval.2) = logHeight₁ (A nat_log_eval) / n :=
    fun nat_log_eval => ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.norm_dominated_by_generator F (A nat_log_eval)
  have key : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y ≤ Real.log d + Real.log (δ + 1) +
      ∑ nat_log_eval : Fin (d + 1) × Fin (δ + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff nat_log_eval.1).coeff nat_log_eval.2) + δ * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation φ := by
    rw [hy, h_phi_nonzero, Finset.sum_congr rfl (fun nat_log_eval _ => h_remaining_12 nat_log_eval), ← Finset.sum_div]
    have e1 := div_le_div_of_nonneg_right hL hn.le
    have e2 : (n * Real.log d + n * Real.log (δ + 1) + ∑ nat_log_eval, logHeight₁ (A nat_log_eval) +
        δ * logHeight₁ φ') / n = Real.log d + Real.log (δ + 1) + (∑ nat_log_eval, logHeight₁ (A nat_log_eval)) / n +
        δ * (logHeight₁ φ' / n) := by
      rw [add_div, add_div, add_div, mul_div_cancel_left₀ _ hn.ne',
        mul_div_cancel_left₀ _ hn.ne', mul_div_assoc]
    linarith
  have log_le_id : Real.log d ≤ Real.log ((G.natDegree : ℝ) + 1) := by
    apply Real.log_le_log (by exact_mod_cast (by omega : 0 < d))
    have : (d : ℝ) ≤ G.natDegree := by exact_mod_cast h_eq_aeval
    linarith
  have h_sum_bound_11 : ∑ nat_log_eval : Fin (d + 1) × Fin (δ + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff nat_log_eval.1).coeff nat_log_eval.2) ≤
      ∑ i ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff i).coeff j) := by
    have inner : ∀ i : ℕ, ∑ j : Fin (δ + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff i).coeff j) =
        ∑ j ∈ Finset.range (δ + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff i).coeff j) :=
      fun i => Fin.sum_univ_eq_sum_range (fun j => elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff i).coeff j)) (δ + 1)
    rw [Fintype.sum_prod_type]
    dsimp only
    simp only [inner]
    rw [Fin.sum_univ_eq_sum_range
      (fun i => ∑ j ∈ Finset.range (δ + 1), elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff i).coeff j)) (d + 1)]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      simp only [Finset.mem_range] at hi ⊢
      omega
    · intro i _ _
      exact Finset.sum_nonneg fun j _ => ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ (halg _ _)
  linarith

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open ideal_geometry_conjectures

noncomputable section

theorem algebraic_closure_elements_are_algebraic (z : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) : IsAlgebraic ℚ (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ z) :=
  mem_algebraicClosure_iff.1 z.2

theorem membership_in_variant_set {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ ideal_zero_set_complex_points p) :
    P ∈ ideal_zero_set_ideal_geometry_conjectures p := by
  obtain ⟨Q, hQ, -, rfl⟩ := hP
  intro F hF
  have h1 : MvPolynomial.aeval (fun v => algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (Q v)) F =
      algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (MvPolynomial.eval Q F) := by
    rw [MvPolynomial.aeval_def]
    show _ = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ (MvPolynomial.eval₂ (RingHom.id _) Q F)
    rw [MvPolynomial.eval₂_comp_left]
    rfl
  rw [h1, hQ F hF, map_zero]

theorem ideal_element_values_algebraic {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (P : Fin n ⊕ Fin k → ℂ) (hP : P ∈ ideal_zero_set_complex_points p)
    (w : Fin n ⊕ Fin k) : IsAlgebraic ℚ (P w) := by
  obtain ⟨Q, -, -, rfl⟩ := hP
  exact algebraic_closure_elements_are_algebraic (Q w)

theorem aeval_X_not_in_prime_ideal {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (hp : p.IsPrime) (v : Fin n ⊕ Fin k)
    (ratio_le_sum_cross : v ∈ height_difference p) (w : Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (hw : w ≠ 0) :
    Polynomial.aeval (MvPolynomial.X v : mv_polynomial_sum_type_ring n k) w ∉ p := by
  have hv' : ∀ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X v - MvPolynomial.C a : mv_polynomial_sum_type_ring n k) ∉ p := ratio_le_sum_cross
  intro aeval_x_in_q
  rw [(IsAlgClosed.splits w).eq_prod_roots, map_mul, map_multiset_prod, Multiset.map_map] at aeval_x_in_q
  rcases hp.mem_or_mem aeval_x_in_q with h | h
  · apply hp.ne_top
    refine p.eq_top_of_isUnit_mem h ?_
    rw [Polynomial.aeval_C]
    exact (isUnit_iff_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hw)).map _
  · obtain ⟨q, hq, h_mem_3⟩ := (hp.multiset_prod_mem_iff_exists_mem _).1 h
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
    exact hv' r (by simpa using h_mem_3)

def poly_c_minus_x_mul (kronecker_delta_index : Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (germ_at_zero : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) :
    Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) :=
  Polynomial.C kronecker_delta_index - Polynomial.X * germ_at_zero

theorem height_ratio_bound_outside_finite_set (twisted_period_cond : rank_preserving_extension) (h_kernel_bound_5 : algebraic_zeros_property) (h5 : minimal_prime_bounds) {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (hp : is_admissible_prime p)
    (v : Fin n ⊕ Fin k) (ratio_le_sum_cross : v ∈ height_difference p) (w : Fin n ⊕ Fin k) :
    ∃ (δ : ℕ) (C : ℝ) (E : Set (Fin n ⊕ Fin k → ℂ)), E.Finite ∧
      ∀ P ∈ ideal_zero_set_complex_points p, P ∉ E → elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P w) ≤ δ * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P v) + C := by
  classical
  by_cases hw : (MvPolynomial.X w : mv_polynomial_sum_type_ring n k) ∈ p
  · refine ⟨0, elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (0 : ℂ), ∅, Set.finite_empty, fun P hP _ => ?_⟩
    have h0 : P w = 0 := by
      have := membership_in_variant_set p P hP _ hw
      simpa using this
    rw [h0]
    simp
  · obtain ⟨kronecker_delta_index, germ_at_zero, hw0, hG⟩ := twisted_period_cond n k p hp v ratio_le_sum_cross (MvPolynomial.X w) hw
    let H : Polynomial (Polynomial ℂ) :=
      (poly_c_minus_x_mul kronecker_delta_index germ_at_zero).map (Polynomial.mapRingHom (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ))
    let δ := H.support.sup fun i => (H.coeff i).natDegree
    have halg : ∀ i j : ℕ, IsAlgebraic ℚ ((H.coeff i).coeff j) := by
      intro i j
      simp only [H, Polynomial.coeff_map, Polynomial.coe_mapRingHom]
      exact algebraic_closure_elements_are_algebraic _
    have total_coeff_degree : ∀ i : ℕ, (H.coeff i).natDegree ≤ δ := by
      intro i
      by_cases hi : i ∈ H.support
      · exact Finset.le_sup (f := fun i => (H.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp
    obtain ⟨C, hC⟩ := h5 H δ halg total_coeff_degree
    have hF := aeval_X_not_in_prime_ideal p hp.1 v ratio_le_sum_cross kronecker_delta_index hw0
    refine ⟨δ, C, {P | P ∈ ideal_zero_set_ideal_geometry_conjectures p ∧ MvPolynomial.aeval P
      (Polynomial.aeval (MvPolynomial.X v : mv_polynomial_sum_type_ring n k) kronecker_delta_index) = 0}, (h_kernel_bound_5 n k p hp _ hF).1, ?_⟩
    intro P hP h_one_le_prod
    have hPG := membership_in_variant_set p P hP
    have hwv : Polynomial.aeval (P v) kronecker_delta_index ≠ 0 := by
      intro h0
      apply h_one_le_prod
      refine ⟨hPG, ?_⟩
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact h0
    have hrel := hPG _ hG
    rw [ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness.aeval_sub_mul_eval_factorization, MvPolynomial.aeval_X] at hrel
    have bounded_integral_power_and_root : Polynomial.evalEval (P v) (P w) H = 0 := by
      simp only [H]
      rw [ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness.eval_eval_map_commute_prime_ideal_factorization_finiteness]
      simp only [poly_c_minus_x_mul, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul,
        Polynomial.eval₂_X, Polynomial.coe_eval₂RingHom]
      rw [← Polynomial.aeval_def]
      exact hrel
    have kernel_nonzero : H.map (Polynomial.evalRingHom (P v)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff 0) h0
      simp only [H, poly_c_minus_x_mul, Polynomial.coeff_map, Polynomial.coeff_zero, Polynomial.coe_mapRingHom,
        Polynomial.coe_evalRingHom, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
        Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.eval_map] at h1
      apply hwv
      rw [Polynomial.aeval_def]
      exact h1
    exact hC (P v) (P w) (ideal_element_values_algebraic p P hP v) bounded_integral_power_and_root kernel_nonzero

theorem main_result_132 (twisted_period_cond : rank_preserving_extension) (h_kernel_bound_5 : algebraic_zeros_property) (h5 : minimal_prime_bounds) : ideal_geometry_conjectures.height_diophantine_ideal_bounds.bounded_degree_and_evaluation_matrix := by
  intro n k p hp v ratio_le_sum_cross
  classical
  choose δ C E hE hb using fun w => height_ratio_bound_outside_finite_set twisted_period_cond h_kernel_bound_5 h5 p hp v ratio_le_sum_cross w
  have hS : 0 ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.sum_nonneg fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
  refine ⟨∑ w, ((δ w : ℝ) + |C w|) + 1, ⋃ w, E w, by linarith, Set.finite_iUnion hE, ?_⟩
  intro P hP h_one_le_prod w
  have sup_tangent_det_pos : P ∉ E w := fun h => h_one_le_prod (Set.mem_iUnion.mpr ⟨w, h⟩)
  have h1 := hb w P hP sup_tangent_det_pos
  have h0 : 0 ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P v) := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ (ideal_element_values_algebraic p P hP v)
  have hle : (δ w : ℝ) + |C w| ≤ ∑ w, ((δ w : ℝ) + |C w|) :=
    Finset.single_le_sum (f := fun w => (δ w : ℝ) + |C w|)
      (fun w _ => add_nonneg (Nat.cast_nonneg _) (abs_nonneg _)) (Finset.mem_univ w)
  have solution_bundle_eq := le_abs_self (C w)
  have e1 := mul_nonneg (sub_nonneg.mpr hle) (by linarith : (0 : ℝ) ≤ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P v) + 1)
  have e2 := mul_nonneg (abs_nonneg (C w)) h0
  have phi_preserves_sum_condition : (0 : ℝ) ≤ δ w := Nat.cast_nonneg _
  nlinarith

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

theorem multivariate_polynomial_vanishing_result : ideal_geometry_conjectures.height_diophantine_ideal_bounds.bounded_degree_and_evaluation_matrix := main_result_132 ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness.rank_preserving_extension_main_result ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness.algebraic_zeros_property_derived smooth_approximation_existence_holds_schwarz_lemma_height_resultants

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open Polynomial

noncomputable section

theorem mem_iff_algebraMap_mem (z : ℂ) : IsAlgebraic ℚ z ↔ z ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.symm

theorem height_one_is_zero_schwarz_lemma_height_resultants : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (1 : ℂ) = 0 := by
  have h := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_pow (1 : ℂ) 0 isAlgebraic_one
  simpa using h

theorem height_power_le_mul_degree (u : ℂ) (j : ℕ) (hu : IsAlgebraic ℚ u) : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (u ^ j) ≤ j * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation u := by
  have h := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_pow u (j : ℤ) hu
  rw [zpow_natCast] at h
  rw [h]
  simp

theorem height_product_le_sum_heights (s : Multiset ℂ) (hs : ∀ z ∈ s, IsAlgebraic ℚ z) :
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation s.prod ≤ (s.map elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [height_one_is_zero_schwarz_lemma_height_resultants]
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, IsAlgebraic ℚ z := fun z hz => hs z (Multiset.mem_cons_of_mem hz)
    have hp : IsAlgebraic ℚ s.prod := by
      rw [mem_iff_algebraMap_mem]
      exact multiset_prod_mem s fun z hz => (mem_iff_algebraMap_mem z).1 (hs' z hz)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    have := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.valuation_mul_pair_le a s.prod ha hp
    linarith [ih hs']

theorem height_nat_le_real_plus_one (a : ℕ) : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (a : ℂ) ≤ (a : ℝ) + 1 := by
  have h1 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.rational_cast_height_eq_log_height_one (a : ℚ)
  have h2 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.logHeight_integer_bound_gaussian_theta_transformations (a : ℤ) (a + 1) (by simp) (by omega)
  have e1 : (((a : ℚ)) : ℂ) = (a : ℂ) := Rat.cast_natCast a
  have e2 : ((a : ℤ) : ℚ) = (a : ℚ) := Int.cast_natCast a
  rw [e1] at h1
  rw [e2] at h2
  rw [h1]
  have h3 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ))
  push_cast at h2 h3
  linarith

theorem matrix_det_nat_degree_bound_schwarz_lemma_height_resultants {m : ℕ} (M : Matrix (Fin m) (Fin m) (Polynomial ℂ)) (D : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ D) : M.det.natDegree ≤ m * D := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : Fin m, D := Finset.sum_le_sum fun i _ => h _ _
    _ = m * D := by simp

theorem resultant_nat_degree_bound (f g : Polynomial (Polynomial ℂ)) (D : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ D) (hg : ∀ i, (g.coeff i).natDegree ≤ D) :
    (Polynomial.resultant f g).natDegree ≤ (f.natDegree + g.natDegree) * D := by
  unfold Polynomial.resultant
  apply matrix_det_nat_degree_bound_schwarz_lemma_height_resultants
  intro i j
  simp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hg _
    · simp
  | right j₁ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf _
    · simp

theorem resultant_eval_as_product_over_roots (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a : ℂ) :
    (Polynomial.resultant Φ G).eval a =
      ((Φ.map (evalRingHom a)).roots.map fun y => evalEval a y G).prod := by
  have hm : (Φ.map (evalRingHom a)).natDegree = Φ.natDegree := hΦ.natDegree_map _
  have h1 : (evalRingHom a) (Polynomial.resultant Φ G Φ.natDegree G.natDegree) =
      Polynomial.resultant (Φ.map (evalRingHom a)) (G.map (evalRingHom a)) Φ.natDegree
        G.natDegree := (Polynomial.resultant_map_map Φ G Φ.natDegree G.natDegree _).symm
  rw [← coe_evalRingHom, h1]
  conv_lhs => rw [← hm]
  rw [Polynomial.resultant_eq_prod_eval _ _ _ natDegree_map_le (IsAlgClosed.splits _),
    (hΦ.map _).leadingCoeff, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro y _
  exact (eval_eval_map_eq a y G).symm

theorem root_iff_eval_eval_zero (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (a y : ℂ) :
    y ∈ (Φ.map (evalRingHom a)).roots ↔ evalEval a y Φ = 0 := by
  rw [Polynomial.mem_roots (hΦ.map _).ne_zero, Polynomial.IsRoot.def, eval_eval_map_eq]

theorem common_root_implies_resultant_vanishes (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic) (x y : ℂ)
    (h1 : evalEval x y Φ = 0) (h2 : evalEval x y G = 0) :
    (Polynomial.resultant Φ G).eval x = 0 := by
  rw [resultant_eval_as_product_over_roots Φ G hΦ]
  apply Multiset.prod_eq_zero
  exact Multiset.mem_map.mpr ⟨y, (root_iff_eval_eval_zero Φ hΦ x y).mpr h1, h2⟩

theorem resultant_zero_implies_common_root (Φ G : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (h0 : Polynomial.resultant Φ G = 0) (a : ℂ) :
    ∃ y : ℂ, evalEval a y Φ = 0 ∧ evalEval a y G = 0 := by
  have h := resultant_eval_as_product_over_roots Φ G hΦ a
  rw [h0, eval_zero] at h
  obtain ⟨y, hy, hy0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h.symm)
  exact ⟨y, (root_iff_eval_eval_zero Φ hΦ a y).mp hy, hy0⟩

theorem resultant_nonzero_for_fermat_type (N : ℕ) (hN : 2 ≤ N) (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ abc_analytic_foundation.j_related_by_hecke N x y) :
    Polynomial.resultant Φ (Polynomial.X - Polynomial.C Polynomial.X) ≠ 0 := by
  intro h0
  have cubic_diophantine_bound_for_helper_fn : ∀ a : ℂ, abc_analytic_foundation.j_related_by_hecke N a a := by
    intro a
    obtain ⟨y, h1, h2⟩ := resultant_zero_implies_common_root Φ _ hΦ h0 a
    have hy : y = a := by
      simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X] at h2
      exact sub_eq_zero.mp h2
    rw [hy] at h1
    exact (hiff a a).mp h1
  have hfin := abc_analytic_foundation.C.hecke_solution_sets_finite N hN
  have : {x : ℂ | abc_analytic_foundation.j_related_by_hecke N x x} = Set.univ := Set.eq_univ_of_forall cubic_diophantine_bound_for_helper_fn
  rw [this] at hfin
  exact Set.infinite_univ hfin

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open Polynomial

noncomputable section

theorem height_eval_eval_bound (G : Polynomial (Polynomial ℂ)) (δ : ℕ)
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) (total_coeff_degree : ∀ i, (G.coeff i).natDegree ≤ δ)
    (a y : ℂ) (ha : IsAlgebraic ℚ a) (hy : IsAlgebraic ℚ y) :
    IsAlgebraic ℚ (evalEval a y G) ∧
    elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (evalEval a y G) ≤ Real.log ((G.natDegree : ℝ) + 1) +
      ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * (δ * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a + G.natDegree * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y) := by
  classical
  set n := G.natDegree with hn
  have h_term_is_alg : ∀ l j : ℕ, IsAlgebraic ℚ ((G.coeff l).coeff j * a ^ j * y ^ l) := fun l j =>
    (mem_iff_algebraMap_mem _).2 (mul_mem (mul_mem ((mem_iff_algebraMap_mem _).1 (halg l j)) (pow_mem ((mem_iff_algebraMap_mem _).1 ha) _))
      (pow_mem ((mem_iff_algebraMap_mem _).1 hy) _))
  have h_is_algebraic_14 : ∀ l : ℕ, IsAlgebraic ℚ
      (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) := fun l =>
    (mem_iff_algebraMap_mem _).2 (sum_mem fun j _ => (mem_iff_algebraMap_mem _).1 (h_term_is_alg l j))
  have heq : evalEval a y G = ∑ l ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (δ + 1),
      (G.coeff l).coeff j * a ^ j * y ^ l := by
    rw [eval_eval_map_eq, eval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range' (Nat.lt_succ_of_le (total_coeff_degree l)),
      Finset.sum_mul]
  have ha0 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg a ha
  have hy0 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg y hy
  refine ⟨heq ▸ (mem_iff_algebraMap_mem _).2 (sum_mem fun l _ => (mem_iff_algebraMap_mem _).1 (h_is_algebraic_14 l)), ?_⟩
  rw [heq]
  have h1 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_sum_ineq (Finset.range (n + 1)) _ (fun l _ => h_is_algebraic_14 l)
  have h2 : ∀ l ∈ Finset.range (n + 1),
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (∑ j ∈ Finset.range (δ + 1), (G.coeff l).coeff j * a ^ j * y ^ l) ≤
        Real.log ((δ : ℝ) + 1) + ∑ j ∈ Finset.range (δ + 1),
          (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff l).coeff j) + (δ * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a + n * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y)) := by
    intro l hl
    have h3 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.log_height_sum_ineq (Finset.range (δ + 1)) _ (fun j _ => h_term_is_alg l j)
    rw [Finset.card_range] at h3
    push_cast at h3
    refine h3.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_))
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hj' : j ≤ δ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.valuation_mul_pair_le ((G.coeff l).coeff j * a ^ j) (y ^ l)
      ((mem_iff_algebraMap_mem _).2 (mul_mem ((mem_iff_algebraMap_mem _).1 (halg l j)) (pow_mem ((mem_iff_algebraMap_mem _).1 ha) j)))
      ((mem_iff_algebraMap_mem _).2 (pow_mem ((mem_iff_algebraMap_mem _).1 hy) l))
    have e2 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.valuation_mul_pair_le ((G.coeff l).coeff j) (a ^ j) (halg l j)
      ((mem_iff_algebraMap_mem _).2 (pow_mem ((mem_iff_algebraMap_mem _).1 ha) j))
    have phi_preserves_sum_condition := height_power_le_mul_degree a j ha
    have bounded_rational_projection_from_linear_map := height_power_le_mul_degree y l hy
    have bounded_height_and_index_main_implication : (j : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a ≤ δ * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hj') ha0
    have nonzero_weight_existence_main_implication_chains_2 : (l : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y ≤ n * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl') hy0
    linarith
  rw [Finset.card_range] at h1
  push_cast at h1
  have h4 := Finset.sum_le_sum h2
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  nlinarith [h1, h4]

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open Polynomial

noncomputable section

theorem height_eval_eval_linear_bound (G : Polynomial (Polynomial ℂ))
    (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a z : ℂ, IsAlgebraic ℚ a → IsAlgebraic ℚ z →
      IsAlgebraic ℚ (evalEval a z G) ∧ elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (evalEval a z G) ≤ K * (1 + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation z) := by
  classical
  obtain ⟨δ, total_coeff_degree⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  have h_sum_nonneg_6 : 0 ≤ ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff l).coeff j) :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun j _ =>
      ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ (halg l j)
  have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
  have h_delta_nonneg_2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  have l_ne_one : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) := Real.log_nonneg (by linarith)
  have path_extension_with_constraints : 0 ≤ Real.log ((δ : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hP : (0 : ℝ) ≤ ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) := by positivity
  have hX : 0 ≤ Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      ∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff l).coeff j) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ (G.natDegree : ℝ) + 1) path_extension_with_constraints
    linarith
  refine ⟨Real.log ((G.natDegree : ℝ) + 1) + ((G.natDegree : ℝ) + 1) * Real.log ((δ : ℝ) + 1) +
      (∑ l ∈ Finset.range (G.natDegree + 1), ∑ j ∈ Finset.range (δ + 1),
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((G.coeff l).coeff j)) +
      ((G.natDegree : ℝ) + 1) * ((δ : ℝ) + 1) * ((δ : ℝ) + G.natDegree),
    add_nonneg hX (mul_nonneg hP (by linarith)), ?_⟩
  intro a z ha hz
  obtain ⟨h1, h2⟩ := height_eval_eval_bound G δ halg total_coeff_degree a z ha hz
  refine ⟨h1, h2.trans ?_⟩
  have ha0 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg a ha
  have norm_nonneg_z := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg z hz
  have s1 := le_mul_of_one_le_right hX (by linarith : (1 : ℝ) ≤ 1 + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation z)
  have s2 : (δ : ℝ) * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a + G.natDegree * elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation z ≤
      ((δ : ℝ) + G.natDegree) * (1 + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation a + elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation z) := by
    linarith [mul_nonneg h_delta_nonneg_2 norm_nonneg_z, mul_nonneg quadratic_form_real_part_nonnegativity ha0]
  have main_theorem_chain_2_main_implication_chains := mul_le_mul_of_nonneg_left s2 hP
  linarith [s1, main_theorem_chain_2_main_implication_chains]

theorem height_bound_via_resultant_schwarz_lemma_height_resultants (main_rank_bound : ℝ) (implication_chain_17 : 0 < main_rank_bound)
    (h_coeff_vanishes_3 : ∀ (N : ℕ) (x y : ℂ), abc_analytic_foundation.j_related_by_hecke N x y → IsAlgebraic ℚ x →
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation y ≤ main_rank_bound * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x + Real.log (N : ℝ) + 1))
    (G : Polynomial (Polynomial ℂ)) (halg : ∀ i j : ℕ, IsAlgebraic ℚ ((G.coeff i).coeff j)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (Φ : Polynomial (Polynomial ℂ)), 1 ≤ N → Φ.Monic →
      Φ.natDegree ≤ N ^ 4 → (∀ i : ℕ, (Φ.coeff i).natDegree ≤ N ^ 4) →
      (∀ x y : ℂ, evalEval x y Φ = 0 ↔ abc_analytic_foundation.j_related_by_hecke N x y) → Polynomial.resultant Φ G ≠ 0 →
      ∀ x y : ℂ, abc_analytic_foundation.j_related_by_hecke N x y → evalEval x y G = 0 → elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨approx_def, h_span_ideal, height_bound_5⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.coefficient_height_interpolation_bound_holds
  obtain ⟨δ, total_coeff_degree⟩ : ∃ δ : ℕ, ∀ i, (G.coeff i).natDegree ≤ δ :=
    ⟨G.support.sup fun i => (G.coeff i).natDegree, fun i => by
      by_cases hi : i ∈ G.support
      · exact Finset.le_sup (f := fun i => (G.coeff i).natDegree) hi
      · rw [Polynomial.notMem_support_iff.mp hi]
        simp⟩
  obtain ⟨K, hK0, log_approx_bound⟩ := height_eval_eval_linear_bound G halg
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) := ⟨_, rfl⟩
  have c0_nonneg : 0 ≤ c0 := by rw [hc0]; positivity
  obtain ⟨e_two_arg_function, h_poly_coeff_nonneg⟩ : ∃ e_two_arg_function : ℝ, e_two_arg_function = K * (2 + 3 * main_rank_bound) + 1 := ⟨_, rfl⟩
  have h_pos_coeff : 0 < e_two_arg_function := by
    have := mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 + 3 * main_rank_bound)
    linarith
  refine ⟨approx_def * e_two_arg_function * (c0 + 1) ^ 5 + (c0 + 1), by positivity, ?_⟩
  intro N Φ hN hΦ h_nat_degree_le forall_degree_cond hiff hR x y hxy hG
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have extension_defect : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = (Φ.natDegree + G.natDegree) * max (N ^ 4) δ := ⟨_, rfl⟩
  have h_sign_order_bounds : (Polynomial.resultant Φ G).natDegree ≤ e := by
    rw [he]
    exact resultant_nat_degree_bound Φ G _ (fun i => (forall_degree_cond i).trans (le_max_left _ _))
      (fun i => (total_coeff_degree i).trans (le_max_right _ _))
  have hm : (Φ.natDegree : ℝ) ≤ (N : ℝ) ^ 4 := by exact_mod_cast h_nat_degree_le
  have hE : (e : ℝ) ≤ c0 * ((N : ℝ) ^ 4) ^ 2 := by
    have hD : max (N ^ 4) δ ≤ N ^ 4 + δ := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    have hD' : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (N : ℝ) ^ 4 + δ := by exact_mod_cast hD
    have h1 : (e : ℝ) = ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ) := by
      rw [he]
      push_cast
      ring
    have quadratic_form_real_part_nonnegativity : (0 : ℝ) ≤ G.natDegree := Nat.cast_nonneg _
    have h_delta_nonneg_2 : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
    have a1 : (Φ.natDegree : ℝ) + G.natDegree ≤ (1 + G.natDegree) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left extension_defect quadratic_form_real_part_nonnegativity
      linarith
    have a2 : ((max (N ^ 4) δ : ℕ) : ℝ) ≤ (1 + δ) * (N : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left extension_defect h_delta_nonneg_2
      linarith
    rw [h1, hc0]
    calc ((Φ.natDegree : ℝ) + G.natDegree) * ((max (N ^ 4) δ : ℕ) : ℝ)
        ≤ ((1 + G.natDegree) * (N : ℝ) ^ 4) * ((1 + δ) * (N : ℝ) ^ 4) :=
          mul_le_mul a1 a2 (Nat.cast_nonneg _) (by positivity)
      _ = (1 + (G.natDegree : ℝ)) * (1 + (δ : ℝ)) * ((N : ℝ) ^ 4) ^ 2 := by ring
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (N : ℝ) ^ 4 *
      (K * (1 + ((e : ℝ) + 1) + main_rank_bound * (((e : ℝ) + 1) + N + 1))) := ⟨_, rfl⟩
  have corollary_Q : 0 ≤ K * (1 + ((e : ℝ) + 1) + main_rank_bound * (((e : ℝ) + 1) + N + 1)) := by
    apply mul_nonneg hK0
    have : 0 ≤ main_rank_bound * (((e : ℝ) + 1) + N + 1) := mul_nonneg implication_chain_17.le (by positivity)
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (by positivity) corollary_Q
  have complex_sign_to_zmod2 : ∀ a : ℕ, a ≤ e → IsAlgebraic ℚ ((Polynomial.resultant Φ G).eval (a : ℂ)) ∧
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((Polynomial.resultant Φ G).eval (a : ℂ)) ≤ B := by
    intro a hae
    have ha : IsAlgebraic ℚ (a : ℂ) := (mem_iff_algebraMap_mem _).2 (natCast_mem _ a)
    have imaginary_part_inequality : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (a : ℂ) ≤ (e : ℝ) + 1 := by
      have h1 := height_nat_le_real_plus_one a
      have : (a : ℝ) ≤ e := by exact_mod_cast hae
      linarith
    have log_bound_3 : Real.log (N : ℝ) ≤ N := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
      linarith
    have bounded_integral_power_and_root : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, abc_analytic_foundation.j_related_by_hecke N a z :=
      fun z hz => (hiff _ _).mp ((root_iff_eval_eval_zero Φ hΦ _ _).mp hz)
    have h_roots_algebraic : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ z :=
      fun z hz => abc_analytic_foundation.C.zero_set_implies_algebraic_abc_hecke_algebraicity_2 N _ _ (bounded_integral_power_and_root z hz) ha
    have hfac : ∀ z ∈ (Φ.map (evalRingHom (a : ℂ))).roots, IsAlgebraic ℚ (evalEval (a : ℂ) z G) ∧
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (evalEval (a : ℂ) z G) ≤
          K * (1 + ((e : ℝ) + 1) + main_rank_bound * (((e : ℝ) + 1) + N + 1)) := by
      intro z hz
      obtain ⟨h1, h2⟩ := log_approx_bound _ _ ha (h_roots_algebraic z hz)
      refine ⟨h1, h2.trans (mul_le_mul_of_nonneg_left ?_ hK0)⟩
      have hz' := h_coeff_vanishes_3 N _ _ (bounded_integral_power_and_root z hz) ha
      have box_scalar_multiple : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation z ≤ main_rank_bound * (((e : ℝ) + 1) + N + 1) :=
        hz'.trans (mul_le_mul_of_nonneg_left (by linarith) implication_chain_17.le)
      linarith
    rw [resultant_eval_as_product_over_roots Φ G hΦ]
    have h_roots_eval : ∀ w ∈ (Φ.map (evalRingHom (a : ℂ))).roots.map (fun z => evalEval (a : ℂ) z G),
        IsAlgebraic ℚ w := by
      intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).1
    refine ⟨(mem_iff_algebraMap_mem _).2 (multiset_prod_mem _ fun w hw => (mem_iff_algebraMap_mem w).1 (h_roots_eval w hw)), ?_⟩
    refine (height_product_le_sum_heights _ h_roots_eval).trans ?_
    rw [Multiset.map_map]
    refine (Multiset.sum_le_card_nsmul _
      (K * (1 + ((e : ℝ) + 1) + main_rank_bound * (((e : ℝ) + 1) + N + 1))) ?_).trans ?_
    · intro w hw
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hw
      exact (hfac z hz).2
    · rw [Multiset.card_map, nsmul_eq_mul, hB]
      apply mul_le_mul_of_nonneg_right _ corollary_Q
      have h1 := Polynomial.card_roots' (Φ.map (evalRingHom (a : ℂ)))
      rw [hΦ.natDegree_map] at h1
      have h2 : (Multiset.card (Φ.map (evalRingHom (a : ℂ))).roots : ℝ) ≤ Φ.natDegree := by
        exact_mod_cast h1
      linarith
  have h_deg := height_bound_5 e (Polynomial.resultant Φ G) B h_sign_order_bounds complex_sign_to_zmod2
  have hx0 : (Polynomial.resultant Φ G).eval x = 0 :=
    common_root_implies_resultant_vanishes Φ G hΦ x y ((hiff x y).mpr hxy) hG
  have hx := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.algebraic_number_height_bound _ hR (fun i => (h_deg i).1) x hx0
  obtain ⟨span_2, hbc⟩ : ∃ span_2 : ℝ, span_2 = approx_def * ((e : ℝ) + 1) ^ 2 * (B + Real.log ((e : ℝ) + 2)) :=
    ⟨_, rfl⟩
  have h_log_nonneg_19 : 0 ≤ Real.log ((e : ℝ) + 2) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith)
  have h_quarter_nonneg : 0 ≤ span_2 := by
    rw [hbc]
    exact mul_nonneg (mul_nonneg h_span_ideal.le (by positivity)) (add_nonneg hB0 h_log_nonneg_19)
  have hsum : ∑ i ∈ Finset.range ((Polynomial.resultant Φ G).natDegree + 1),
      elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation ((Polynomial.resultant Φ G).coeff i) ≤ ((e : ℝ) + 1) * span_2 := by
    refine (Finset.sum_le_card_nsmul _ _ span_2 fun i _ => ?_).trans ?_
    · rw [hbc]; exact (h_deg i).2
    · rw [Finset.card_range, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ h_quarter_nonneg
      have : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_sign_order_bounds
      push_cast
      linarith
  have log_le_id : Real.log ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by
    have h1 : ((Polynomial.resultant Φ G).natDegree : ℝ) ≤ e := by exact_mod_cast h_sign_order_bounds
    rcases Nat.eq_zero_or_pos (Polynomial.resultant Φ G).natDegree with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact Nat.cast_nonneg _
    · have := Real.log_le_sub_one_of_pos (by exact_mod_cast hpos :
        (0 : ℝ) < (Polynomial.resultant Φ G).natDegree)
      linarith
  have hxb : elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation x ≤ ((e : ℝ) + 1) * span_2 + e := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 := ⟨_, rfl⟩
  have threshold_bound_indexing_construction : (1 : ℝ) ≤ ((N : ℝ) ^ 4) ^ 2 := one_le_pow₀ extension_defect
  have h_pow_le_2 : ((N : ℝ) ^ 4) ^ 2 ≤ Q := by
    rw [hQ]
    exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h_q_ge_one : 1 ≤ Q := threshold_bound_indexing_construction.trans h_pow_le_2
  have fourier_parity : (e : ℝ) + 1 ≤ Q := by
    rw [hQ]
    have : (c0 + 1) * ((N : ℝ) ^ 4) ^ 2 = c0 * ((N : ℝ) ^ 4) ^ 2 + ((N : ℝ) ^ 4) ^ 2 := by ring
    linarith
  have h_n_pow_four_le_q : (N : ℝ) ^ 4 ≤ Q := by
    have : (N : ℝ) ^ 4 ≤ ((N : ℝ) ^ 4) ^ 2 := le_self_pow₀ extension_defect (by norm_num)
    linarith
  have h_val_integrality : (N : ℝ) ≤ Q := by
    have : (N : ℝ) ≤ (N : ℝ) ^ 4 := by
      calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    linarith
  have h_transpose_mul_inv : Q ≤ Q ^ 2 := le_self_pow₀ h_q_ge_one (by norm_num)
  have h_common_denom_2 : B ≤ K * (2 + 3 * main_rank_bound) * Q ^ 2 := by
    rw [hB]
    have choice_I2_lower_bound : 1 + ((e : ℝ) + 1) + main_rank_bound * (((e : ℝ) + 1) + N + 1) ≤ (2 + 3 * main_rank_bound) * Q := by
      have : main_rank_bound * (((e : ℝ) + 1) + N + 1) ≤ main_rank_bound * (3 * Q) :=
        mul_le_mul_of_nonneg_left (by linarith) implication_chain_17.le
      have : (2 + 3 * main_rank_bound) * Q = 2 * Q + main_rank_bound * (3 * Q) := by ring
      linarith
    have choice_alpha_exponential_bound : K * (1 + ((e : ℝ) + 1) + main_rank_bound * (((e : ℝ) + 1) + N + 1)) ≤ K * ((2 + 3 * main_rank_bound) * Q) :=
      mul_le_mul_of_nonneg_left choice_I2_lower_bound hK0
    calc (N : ℝ) ^ 4 * (K * (1 + ((e : ℝ) + 1) + main_rank_bound * (((e : ℝ) + 1) + N + 1)))
        ≤ Q * (K * ((2 + 3 * main_rank_bound) * Q)) := mul_le_mul h_n_pow_four_le_q choice_alpha_exponential_bound corollary_Q (by linarith)
      _ = K * (2 + 3 * main_rank_bound) * Q ^ 2 := by ring
  have h_log_eq : Real.log ((e : ℝ) + 2) ≤ Q := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (e : ℝ) + 2)
    linarith
  have t1 : ((e : ℝ) + 1) ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ (by positivity) fourier_parity 2
  have t2 : B + Real.log ((e : ℝ) + 2) ≤ e_two_arg_function * Q ^ 2 := by
    rw [h_poly_coeff_nonneg]
    have : (K * (2 + 3 * main_rank_bound) + 1) * Q ^ 2 = K * (2 + 3 * main_rank_bound) * Q ^ 2 + Q ^ 2 := by ring
    linarith
  have h_quarter_bound : span_2 ≤ approx_def * (Q ^ 2 * (e_two_arg_function * Q ^ 2)) := by
    rw [hbc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul t1 t2 (by positivity) (by positivity)) h_span_ideal.le
  have hfin : ((e : ℝ) + 1) * span_2 + e ≤ Q * (approx_def * (Q ^ 2 * (e_two_arg_function * Q ^ 2))) + Q := by
    have := mul_le_mul fourier_parity h_quarter_bound h_quarter_nonneg (by linarith)
    linarith
  have h_pow_ineq : Q * (approx_def * (Q ^ 2 * (e_two_arg_function * Q ^ 2))) = approx_def * e_two_arg_function * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 := by
    rw [hQ]
    ring
  have q_upper_bound : Q ≤ (c0 + 1) * (N : ℝ) ^ 40 := by
    rw [hQ]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    calc ((N : ℝ) ^ 4) ^ 2 = (N : ℝ) ^ 8 := by ring
      _ ≤ (N : ℝ) ^ 40 := pow_le_pow_right₀ hN1 (by norm_num)
  rw [h_pow_ineq] at hfin
  have : (approx_def * e_two_arg_function * (c0 + 1) ^ 5 + (c0 + 1)) * (N : ℝ) ^ 40 =
      approx_def * e_two_arg_function * (c0 + 1) ^ 5 * (N : ℝ) ^ 40 + (c0 + 1) * (N : ℝ) ^ 40 := by ring
  linarith

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open Polynomial ideal_geometry_conjectures

noncomputable section

def eval_eval_ring_hom {n k : ℕ} (a b : Fin n ⊕ Fin k) : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) →+* mv_polynomial_sum_type_ring n k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (mv_polynomial_sum_type_ring n k)) (MvPolynomial.X a)) (MvPolynomial.X b)

theorem aeval_eval_eval_commutes {n k : ℕ} (a b : Fin n ⊕ Fin k) (P : Fin n ⊕ Fin k → ℂ)
    (Ψ : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) :
    MvPolynomial.aeval P (eval_eval_ring_hom a b Ψ) = evalEval (P a) (P b) (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic Ψ) := by
  simp only [abc_analytic_foundation.C.double_polynomial_map, Polynomial.coe_mapRingHom]
  rw [ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness.eval_eval_map_commute_prime_ideal_factorization_finiteness]
  have h := Polynomial.hom_eval₂ Ψ
    (Polynomial.eval₂RingHom (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (mv_polynomial_sum_type_ring n k)) (MvPolynomial.X a))
    ((MvPolynomial.aeval P : mv_polynomial_sum_type_ring n k →ₐ[abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic] ℂ) : mv_polynomial_sum_type_ring n k →+* ℂ) (MvPolynomial.X b)
  simp only [RingHom.coe_coe] at h
  simp only [eval_eval_ring_hom, Polynomial.coe_eval₂RingHom]
  rw [h, MvPolynomial.aeval_X]
  congr 1
  apply Polynomial.ringHom_ext
  · intro c
    simp
  · simp

theorem coeffs_algebraic_of_algebraic_base (G : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) (i j : ℕ) :
    IsAlgebraic ℚ (((abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic G).coeff i).coeff j) := by
  simp only [abc_analytic_foundation.C.double_polynomial_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  exact algebraic_closure_elements_are_algebraic _

theorem ideal_eval_constant_on_variety {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (v : Fin n ⊕ Fin k) (ratio_le_sum_cross : v ∉ height_difference p) :
    ∃ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ P ∈ ideal_zero_set_complex_points p, P v = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a := by
  have hv' : ∃ a : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X v - MvPolynomial.C a : mv_polynomial_sum_type_ring n k) ∈ p := by
    by_contra hc
    push_neg at hc
    exact ratio_le_sum_cross hc
  obtain ⟨a, ha⟩ := hv'
  refine ⟨a, fun P hP => ?_⟩
  have h := membership_in_variant_set p P hP _ ha
  simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at h
  exact sub_eq_zero.mp h

theorem existence_irreducible_in_prime_ideal {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (hp : is_admissible_prime p)
    (a b : Fin n ⊕ Fin k) (ha : a ∈ height_difference p) (hb : b ∈ height_difference p) :
    ∃ G : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic), Irreducible G ∧ G.natDegree ≠ 0 ∧ eval_eval_ring_hom a b G ∈ p := by
  classical
  have hpr : p.IsPrime := hp.1
  have hI : (Ideal.comap (eval_eval_ring_hom a b) p).IsPrime := Ideal.comap_isPrime _ _
  have h_witness_94 : (MvPolynomial.X b : mv_polynomial_sum_type_ring n k) ∉ p := by
    have hb' : ∀ c : abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic, (MvPolynomial.X b - MvPolynomial.C c : mv_polynomial_sum_type_ring n k) ∉ p := hb
    simpa using hb' 0
  obtain ⟨kronecker_delta_index, germ_at_zero, hw0, hG⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness.rank_preserving_extension_main_result n k p hp a ha (MvPolynomial.X b) h_witness_94
  have aeval_homogeneous_scaling_independence_valuation : eval_eval_ring_hom a b (poly_c_minus_x_mul kronecker_delta_index germ_at_zero) = Polynomial.aeval (MvPolynomial.X a : mv_polynomial_sum_type_ring n k) kronecker_delta_index -
      MvPolynomial.X b * evalEval (MvPolynomial.X a) (MvPolynomial.X b)
        (germ_at_zero.map (Polynomial.mapRingHom (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (mv_polynomial_sum_type_ring n k)))) := by
    rw [ideal_geometry_conjectures.height_diophantine_ideal_bounds.prime_ideal_factorization_finiteness.eval_eval_map_commute_prime_ideal_factorization_finiteness]
    simp [eval_eval_ring_hom, poly_c_minus_x_mul, Polynomial.aeval_def]
  have hrel : poly_c_minus_x_mul kronecker_delta_index germ_at_zero ∈ Ideal.comap (eval_eval_ring_hom a b) p := by
    rw [Ideal.mem_comap, aeval_homogeneous_scaling_independence_valuation]
    exact hG
  have kernel_nonzero : poly_c_minus_x_mul kronecker_delta_index germ_at_zero ≠ 0 := by
    intro h0
    have h1 := congrArg (fun q => q.coeff 0) h0
    simp only [poly_c_minus_x_mul, Polynomial.coeff_sub, Polynomial.coeff_C_zero,
      Polynomial.coeff_X_mul_zero, sub_zero, Polynomial.coeff_zero] at h1
    exact hw0 h1
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod kernel_nonzero
  have H_product_rule : (UniqueFactorizationMonoid.factors (poly_c_minus_x_mul kronecker_delta_index germ_at_zero)).prod ∈
      Ideal.comap (eval_eval_ring_hom a b) p := by
    have e : (UniqueFactorizationMonoid.factors (poly_c_minus_x_mul kronecker_delta_index germ_at_zero)).prod =
        poly_c_minus_x_mul kronecker_delta_index germ_at_zero * ↑u⁻¹ := (Units.eq_mul_inv_iff_mul_eq u).mpr hu
    rw [e]
    exact Ideal.mul_mem_right _ _ hrel
  obtain ⟨q, hq, h_q_bound_4⟩ := (hI.multiset_prod_mem_iff_exists_mem _).1 H_product_rule
  have irreducible_of_factor_2 := UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨q, irreducible_of_factor_2, ?_, h_q_bound_4⟩
  intro hd
  have hC := Polynomial.eq_C_of_natDegree_eq_zero hd
  have hc0 : q.coeff 0 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hC
    exact irreducible_of_factor_2.ne_zero hC
  have hmem : eval_eval_ring_hom a b (Polynomial.C (q.coeff 0)) ∈ p := by
    rw [← hC]
    exact h_q_bound_4
  have : eval_eval_ring_hom a b (Polynomial.C (q.coeff 0)) = Polynomial.aeval (MvPolynomial.X a : mv_polynomial_sum_type_ring n k) (q.coeff 0) := by
    simp [eval_eval_ring_hom, Polynomial.aeval_def]
  rw [this] at hmem
  exact aeval_X_not_in_prime_ideal p hpr a ha _ hc0 hmem

theorem bezout_identity_bivariate_schwarz_lemma_height_resultants (G Ψ : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) (hG : Irreducible G)
    (hd : G.natDegree ≠ 0) (hnd : ¬ G ∣ Ψ) :
    ∃ (u v : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) (w : Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic), w ≠ 0 ∧
      G * u + Ψ * v = Polynomial.C w := by
  obtain ⟨u, v, -, -, huv⟩ :=
    Polynomial.exists_mul_add_mul_eq_C_resultant G Ψ le_rfl le_rfl (Or.inl hd)
  refine ⟨u, v, _, ?_, huv⟩
  intro h0
  have hinj := IsFractionRing.injective (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (FractionRing (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic))
  have hprim := hG.isPrimitive hd
  have h_irreducible_9 : Irreducible (G.map (algebraMap (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)
      (FractionRing (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)))) :=
    (hprim.irreducible_iff_irreducible_map_fraction_map
      (K := FractionRing (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic))).1 hG
  have poly_not_divisible : ¬ (G.map (algebraMap (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (FractionRing (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)))) ∣
      (Ψ.map (algebraMap (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic) (FractionRing (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)))) :=
    fun h => hnd (hprim.dvd_of_fraction_map_dvd_fraction_map h)
  have hcop := (h_irreducible_9.coprime_iff_not_dvd).2 poly_not_divisible
  have hres := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map, h0, map_zero] at hres
  exact hres rfl

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

open Polynomial ideal_geometry_conjectures

noncomputable section

theorem resultant_nonzero_for_ideal_element {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (h_separating : is_separating_ideal p) (i i' : Fin n)
    (hii : i ≠ i') (G : Polynomial (Polynomial abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic)) (hG : Irreducible G) (hd : G.natDegree ≠ 0)
    (point_map_eval : eval_eval_ring_hom (Sum.inl i) (Sum.inl i') G ∈ p) (N : ℕ) (hN : 1 ≤ N)
    (Φ : Polynomial (Polynomial ℂ)) (hΦ : Φ.Monic)
    (hiff : ∀ x y : ℂ, evalEval x y Φ = 0 ↔ abc_analytic_foundation.j_related_by_hecke N x y) :
    Polynomial.resultant Φ (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic G) ≠ 0 := by
  intro h0
  obtain ⟨q, Ψ, hΨ⟩ := abc_analytic_foundation.C.C_holds N hN
  obtain ⟨Q, hQ, h_intro_61⟩ := h_separating.2.1 i i' N hii
  have hj : ∃ j, evalEval (Q (Sum.inl i)) (Q (Sum.inl i')) (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (Ψ j)) ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact h_intro_61 ((hΨ _ _).2 hc)
  obtain ⟨j, hj⟩ := hj
  have hnd : ¬ G ∣ Ψ j := by
    rintro ⟨c, hc⟩
    apply hj
    rw [← aeval_eval_eval_commutes, hc, map_mul, map_mul, membership_in_variant_set p Q hQ _ point_map_eval, zero_mul]
  obtain ⟨u, v, w, hw, huv⟩ := bezout_identity_bivariate_schwarz_lemma_height_resultants G (Ψ j) hG hd hnd
  have cubic_diophantine_bound_for_helper_fn : ∀ a : ℂ, (w.map (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ)).eval a = 0 := by
    intro a
    obtain ⟨y, h1, h2⟩ := resultant_zero_implies_common_root Φ _ hΦ h0 a
    have hψ := (hΨ a y).mp ((hiff a y).mp h1) j
    have h3 : evalEval a y (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (G * u + Ψ j * v)) =
        evalEval a y (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (Polynomial.C w)) := by rw [huv]
    rw [map_add, map_mul, map_mul, evalEval_add, evalEval_mul, evalEval_mul, h2, hψ, zero_mul,
      zero_mul, add_zero] at h3
    have h4 : evalEval a y (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (Polynomial.C w)) =
        (w.map (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ)).eval a := by
      simp [abc_analytic_foundation.C.double_polynomial_map, Polynomial.evalEval_C]
    rw [← h4, ← h3]
  have hw0 : w.map (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ) = 0 :=
    Polynomial.funext (fun a => by rw [cubic_diophantine_bound_for_helper_fn a, eval_zero])
  exact hw ((Polynomial.map_eq_zero_iff (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ).injective).mp hw0)

theorem relation_implies_N_ge_1 {N : ℕ} {x y : ℂ} (h : abc_analytic_foundation.j_related_by_hecke N x y) : 1 ≤ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · subst h0
    exact absurd h (abc_analytic_foundation.no_hecke_zero x y)
  · exact h0

theorem log_bound_by_polynomial_schwarz_lemma_height_resultants (N : ℕ) (hN : 1 ≤ N) (h0 : ℝ) (height_bound_with_discriminant_height_and_lattice_definitions : 0 ≤ h0) :
    h0 + Real.log (N : ℝ) + 1 ≤ (h0 + 2) * (N : ℝ) ^ 40 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have nonvanishing_log_representation : Real.log (N : ℝ) ≤ N := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < N)
    linarith
  have hNN : (N : ℝ) ≤ (N : ℝ) ^ 40 := le_self_pow₀ hN1 (by norm_num)
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 40 := one_le_pow₀ hN1
  have := le_mul_of_one_le_right height_bound_with_discriminant_height_and_lattice_definitions h1
  linarith

theorem uniform_height_bound_on_ideal (h2 : finrank_bound_by) {n k : ℕ} (p : Ideal (mv_polynomial_sum_type_ring n k)) (hp : is_admissible_prime p) (h_separating : is_separating_ideal p)
    (i i' : Fin n) :
    ∃ C : ℝ, 0 < C ∧ ∀ P ∈ ideal_zero_set_complex_points p, ∀ N : ℕ, abc_analytic_foundation.root_coefficient_relations N (restrict_to_inl P) i i' →
      ∃ v : Fin n, (v = i ∨ v = i') ∧ Sum.inl v ∈ height_difference p ∧
        elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inl v)) ≤ C * (N : ℝ) ^ 40 := by
  classical
  obtain ⟨main_rank_bound, implication_chain_17, h_coeff_vanishes_3⟩ := h2
  by_cases hii : i = i'
  · subst hii
    by_cases hi : Sum.inl i ∈ height_difference p
    · have h_log_height_bound_17 : (Polynomial.X - Polynomial.C Polynomial.X : Polynomial (Polynomial ℂ)) =
          abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic (Polynomial.X - Polynomial.C Polynomial.X) := by
        simp [abc_analytic_foundation.C.double_polynomial_map]
      obtain ⟨C, hC, v_le_bound_expr⟩ := height_bound_via_resultant_schwarz_lemma_height_resultants main_rank_bound implication_chain_17 h_coeff_vanishes_3
        (Polynomial.X - Polynomial.C Polynomial.X) (by rw [h_log_height_bound_17]; exact coeffs_algebraic_of_algebraic_base _)
      refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
      obtain ⟨infimum_related_value, hN2⟩ := hrel
      have h_n2_applied := hN2 rfl
      obtain ⟨m, Φ, hm, h_nat_degree_bound_3, total_coeff_degree, h_deg, hiff⟩ :=
        ideal_geometry_conjectures.height_diophantine_ideal_bounds.sl2z_congruence_cusp_polynomials.exists_bounded_monic_defining_polynomial_holds N (by omega)
      exact v_le_bound_expr N Φ (by omega) h_nat_degree_bound_3 (total_coeff_degree.trans hm) (fun j => (h_deg j).trans hm) hiff
        (resultant_nonzero_for_fermat_type N h_n2_applied Φ h_nat_degree_bound_3 hiff) _ _ infimum_related_value
        (by simp only [evalEval_sub, evalEval_X, evalEval_C, eval_X, restrict_to_inl, sub_self])
    · obtain ⟨a, ha⟩ := ideal_eval_constant_on_variety p _ hi
      refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
      exfalso
      obtain ⟨infimum_related_value, hN2⟩ := hrel
      have hx : restrict_to_inl P i = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a := ha P hP
      rw [hx] at infimum_related_value
      have homogeneous_component_mul_of_homogeneous : abc_analytic_foundation.is_algebraic_conjugate (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a) := (abc_analytic_foundation.J.lattice_pair_existence_for_algebraic_conjugates _).2 ⟨N, hN2 rfl, infimum_related_value⟩
      obtain ⟨P', hP', kernel_nonzero⟩ := h_separating.1 i _ homogeneous_component_mul_of_homogeneous
      exact kernel_nonzero (ha P' hP')
  · by_cases hi : Sum.inl i ∈ height_difference p
    · by_cases hi' : Sum.inl i' ∈ height_difference p
      · obtain ⟨G, hG, hd, point_map_eval⟩ := existence_irreducible_in_prime_ideal p hp _ _ hi hi'
        obtain ⟨C, hC, v_le_bound_expr⟩ := height_bound_via_resultant_schwarz_lemma_height_resultants main_rank_bound implication_chain_17 h_coeff_vanishes_3 (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic G) (coeffs_algebraic_of_algebraic_base G)
        refine ⟨C, hC, fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨infimum_related_value, -⟩ := hrel
        have hN := relation_implies_N_ge_1 infimum_related_value
        obtain ⟨m, Φ, hm, h_nat_degree_bound_3, total_coeff_degree, h_deg, hiff⟩ := ideal_geometry_conjectures.height_diophantine_ideal_bounds.sl2z_congruence_cusp_polynomials.exists_bounded_monic_defining_polynomial_holds N hN
        have h_last_component_7 : evalEval (P (Sum.inl i)) (P (Sum.inl i')) (abc_analytic_foundation.C.double_polynomial_map abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic G) = 0 := by
          rw [← aeval_eval_eval_commutes]
          exact membership_in_variant_set p P hP _ point_map_eval
        exact v_le_bound_expr N Φ hN h_nat_degree_bound_3 (total_coeff_degree.trans hm) (fun j => (h_deg j).trans hm) hiff
          (resultant_nonzero_for_ideal_element p h_separating i i' hii G hG hd point_map_eval N hN Φ h_nat_degree_bound_3 hiff) _ _ infimum_related_value h_last_component_7
      · obtain ⟨a', ha'⟩ := ideal_eval_constant_on_variety p _ hi'
        have h0 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ (algebraic_closure_elements_are_algebraic a')
        refine ⟨main_rank_bound * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a') + 2), mul_pos implication_chain_17 (by linarith),
          fun P hP N hrel => ⟨i, Or.inl rfl, hi, ?_⟩⟩
        obtain ⟨infimum_related_value, -⟩ := hrel
        have hN := relation_implies_N_ge_1 infimum_related_value
        have hsym := abc_analytic_foundation.J.smith_normal_form_main_result_e N _ _ infimum_related_value
        have hx : restrict_to_inl P i' = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a' := ha' P hP
        rw [hx] at hsym
        have hb := h_coeff_vanishes_3 N _ _ hsym (algebraic_closure_elements_are_algebraic a')
        have hl := log_bound_by_polynomial_schwarz_lemma_height_resultants N hN _ h0
        calc elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inl i)) ≤
            main_rank_bound * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a') + Real.log (N : ℝ) + 1) := hb
          _ ≤ main_rank_bound * ((elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a') + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl implication_chain_17.le
          _ = main_rank_bound * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a') + 2) * (N : ℝ) ^ 40 := by ring
    · obtain ⟨a, ha⟩ := ideal_eval_constant_on_variety p _ hi
      by_cases hi' : Sum.inl i' ∈ height_difference p
      · have h0 := ideal_geometry_conjectures.height_diophantine_ideal_bounds.algebraic_number_height_bounds.abs_log_height_nonneg _ (algebraic_closure_elements_are_algebraic a)
        refine ⟨main_rank_bound * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a) + 2), mul_pos implication_chain_17 (by linarith),
          fun P hP N hrel => ⟨i', Or.inr rfl, hi', ?_⟩⟩
        obtain ⟨infimum_related_value, -⟩ := hrel
        have hN := relation_implies_N_ge_1 infimum_related_value
        have hx : restrict_to_inl P i = algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a := ha P hP
        rw [hx] at infimum_related_value
        have hb := h_coeff_vanishes_3 N _ _ infimum_related_value (algebraic_closure_elements_are_algebraic a)
        have hl := log_bound_by_polynomial_schwarz_lemma_height_resultants N hN _ h0
        calc elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (P (Sum.inl i')) ≤
            main_rank_bound * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a) + Real.log (N : ℝ) + 1) := hb
          _ ≤ main_rank_bound * ((elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a) + 2) * (N : ℝ) ^ 40) :=
            mul_le_mul_of_nonneg_left hl implication_chain_17.le
          _ = main_rank_bound * (elliptic_torsion_conjecture.weighted_sum_sieve_parameters_and_approximation (algebraMap abc_analytic_foundation.algebraic_closure_Q_galois_stabilizer_arithmetic ℂ a) + 2) * (N : ℝ) ^ 40 := by ring
      · obtain ⟨a', ha'⟩ := ideal_eval_constant_on_variety p _ hi'
        refine ⟨1, one_pos, fun P hP N hrel => ?_⟩
        exfalso
        obtain ⟨infimum_related_value, -⟩ := hrel
        obtain ⟨Q, hQ, h_intro_61⟩ := h_separating.2.1 i i' N hii
        apply h_intro_61
        have e1 : Q (Sum.inl i) = P (Sum.inl i) := (ha Q hQ).trans (ha P hP).symm
        have e2 : Q (Sum.inl i') = P (Sum.inl i') := (ha' Q hQ).trans (ha' P hP).symm
        rw [e1, e2]
        exact infimum_related_value

theorem main_theorem_conditional_schwarz_lemma_height_resultants (h2 : finrank_bound_by) : ideal_geometry_conjectures.height_diophantine_ideal_bounds.ideal_generation_bounds := by
  intro n k p hp h_separating
  classical
  choose C hC hb using fun ii : Fin n × Fin n => uniform_height_bound_on_ideal h2 p hp h_separating ii.1 ii.2
  have hS : 0 ≤ ∑ ii, C ii := Finset.sum_nonneg fun ii _ => (hC ii).le
  refine ⟨∑ ii, C ii + 1, by linarith, fun P hP i i' N hrel => ?_⟩
  obtain ⟨v, ratio_le_sum_cross, h_boolean_weight_2, hh⟩ := hb (i, i') P hP N hrel
  refine ⟨v, ratio_le_sum_cross, h_boolean_weight_2, hh.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  have := Finset.single_le_sum (f := C) (fun ii _ => (hC ii).le) (Finset.mem_univ (i, i'))
  linarith

end

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

namespace ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants

theorem main_theorem_unconditional : ideal_geometry_conjectures.height_diophantine_ideal_bounds.ideal_generation_bounds := main_theorem_conditional_schwarz_lemma_height_resultants ideal_geometry_conjectures.height_diophantine_ideal_bounds.main_result_78

end ideal_geometry_conjectures.height_diophantine_ideal_bounds.schwarz_lemma_height_resultants
