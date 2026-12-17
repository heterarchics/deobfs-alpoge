import Proofs.hensel_dvr_implications
import Proofs.polynomial_matrix_construction
import Proofs.homogeneous_euler_identity_2
import Proofs.homogeneous_poly_degree
import Proofs.nond_archimedean_valuation_bounds

noncomputable section

open MvPolynomial Matrix

namespace bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main

open smooth_approximation_tools_2.homogeneous_polynomials.sylvester_matrix_construction smooth_approximation_tools_2.homogeneous_polynomials.homogeneous_euler_identity_determinant
  smooth_approximation_tools_2.homogeneous_polynomials.homogeneous_polynomial_degree smooth_approximation_tools_2.homogeneous_polynomials.nond_archimedean_valuation_bounds


variable {R : Type*} [CommRing R]

private theorem degree_n_iff_mem {n : ℕ} {μ : Fin 3 →₀ ℕ} :
    μ ∈ antidiag_finsupp_fin3 n ↔ μ.degree = n := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem degree_n_sum_shift {δ : ℕ} (hδ : 2 ≤ δ) (α : antidiag_finsupp_fin3 (δ - 2)) :
    ∑ i, α.1 i + 1 = δ - 1 := by
  have : ∑ i, α.1 i = δ - 2 := (Finset.mem_finsuppAntidiag.1 α.2).1
  omega

private theorem homogeneous_decomposition_diophantine_approximation_main_7 {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : p.IsHomogeneous n) : p = ∑ γ ∈ antidiag_finsupp_fin3 n, monomial γ (p.coeff γ) := by
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact hp.coeff_eq_zero fun h' => h (degree_n_iff_mem.2 h')

private theorem map_commutes_with_derivative_diophantine_approximation_main_7 {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    map φ (homogeneous_iterated_pderiv n α F j) = homogeneous_iterated_pderiv n α (map φ F) j := by
  simp only [homogeneous_iterated_pderiv, map_sum, apply_ite, map_monomial, map_zero, coeff_map]

private theorem map_commutes_with_derived_poly {S : Type*} [CommRing S] (φ : R →+* S) (δ : ℕ)
    (G : MvPolynomial (Fin 3) R) (r : index_type_for_matrix_construction δ) :
    matrix_entry_from_polynomial_and_index δ (map φ G) r = map φ (matrix_entry_from_polynomial_and_index δ G r) := by
  rcases r with ⟨i, β⟩ | α
  · simp [matrix_entry_from_polynomial_and_index, pderiv_map]
  · simp only [matrix_entry_from_polynomial_and_index]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [matrix_from_polynomial_family, map_commutes_with_derivative_diophantine_approximation_main_7, pderiv_map]

private theorem homogeneous_poly_reconstruction {L : Type} [CommRing L] {δ : ℕ} {G : quotient_etale_pderiv_vanishing L}
    (hG : G.IsHomogeneous δ) :
    map (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
      (elementary_symmetric_poly δ) = G := by
  conv_rhs => rw [homogeneous_decomposition_diophantine_approximation_main_7 hG]
  simp [elementary_symmetric_poly, map_sum, map_monomial]

private theorem determinant_equals_matrix_form {L : Type} [CommRing L] {δ : ℕ} {G : quotient_etale_pderiv_vanishing L}
    (hG : G.IsHomogeneous δ) : gen_element_of_index_schanuel_main_existence (determinant_of_submatrix_sylvester δ) G = (submatrix_sylvester_on_doubled_antidiagonal δ G).det := by
  set ψ := (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
  have : gen_element_of_index_schanuel_main_existence (determinant_of_submatrix_sylvester δ) G = ψ (determinant_of_submatrix_sylvester δ) := rfl
  rw [this, determinant_of_submatrix_sylvester, RingHom.map_det]
  congr 1
  ext c γ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, submatrix_sylvester_on_doubled_antidiagonal, sylvester_matrix_from_polynomial,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  conv_rhs => rw [← homogeneous_poly_reconstruction hG]
  rw [map_commutes_with_derived_poly, coeff_map]

private theorem homogeneous_poly_eval_sum {L : Type} [CommRing L] {n : ℕ} {p : MvPolynomial (Fin 3) L}
    (hp : p.IsHomogeneous n) (x : Fin 3 → L) :
    ∑ γ : antidiag_finsupp_fin3 n, p.coeff γ.1 * eval x (monomial γ.1 1) = eval x p := by
  conv_rhs => rw [homogeneous_decomposition_diophantine_approximation_main_7 hp]
  rw [map_sum]
  simp only [Finset.sum_coe_sort (antidiag_finsupp_fin3 n) (fun γ => p.coeff γ * eval x (monomial γ 1))]
  exact Finset.sum_congr rfl fun γ _ => by simp [eval_monomial]

private theorem derived_poly_vanishes_on_zero_locus {L : Type} [Field L] {δ : ℕ} (hδ : 2 ≤ δ) {G : quotient_etale_pderiv_vanishing L}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → L} (hx : x ≠ 0) (log_height_eq_2 : braid_vector G x = 0)
    (r : index_type_for_matrix_construction δ) : eval x (matrix_entry_from_polynomial_and_index δ G r) = 0 := by
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ i, eval x (pderiv i G) = 0 := fun i => by
    simpa [braid_vector, coe_aeval_eq_eval] using congrFun log_height_eq_2 i
  rcases r with ⟨i, β⟩ | α
  · simp [matrix_entry_from_polynomial_and_index, house_zero_eq_zero_house_function_and_theta_polynomials]
  · exact determinant_vanishes_at_common_zero (fun i => hG.pderiv) (degree_n_sum_shift hδ α) hx house_zero_eq_zero_house_function_and_theta_polynomials

private theorem index_degree_is_delta_minus_three {δ : ℕ} {β : Fin 3 →₀ ℕ} (h : β ∈ shifted_antidiag_fin3 δ) :
    β.degree = δ - 3 := by
  unfold shifted_antidiag_fin3 at h
  split_ifs at h
  · exact degree_n_iff_mem.1 h
  · simp at h

private theorem derived_polys_linearly_independent {L : Type} [Field L] [IsAlgClosed L] (h_im_bound : bounded_integral_presentation)
    (hSo : determinant_ideal_condition) {δ : ℕ} (hδ : 2 ≤ δ) {G : quotient_etale_pderiv_vanishing L} (hG : G.IsHomogeneous δ)
    (house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x : Fin 3 → L, braid_vector G x = 0 → x = 0) (c : index_type_for_matrix_construction δ → L)
    (hc : ∑ r, c r • matrix_entry_from_polynomial_and_index δ G r = 0) : c = 0 := by
  set F : Fin 3 → quotient_etale_pderiv_vanishing L := fun i => pderiv i G with h_theta_zero_linear
  have hF : ∀ i, (F i).IsHomogeneous (δ - 1) := fun i => hG.pderiv
  have hzero' : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0 := fun x hx =>
    house_zero_eq_zero_house_function_and_theta_polynomials x (funext fun i => by simpa [braid_vector, coe_aeval_eq_eval] using hx i)
  have h_second_in_k0 : ∀ α : antidiag_finsupp_fin3 (δ - 2), c (.inr α) = 0 := by
    intro α
    by_contra kernel_nonzero
    set I := Ideal.span (Set.range F)
    have hmem : ∀ r ≠ (.inr α : index_type_for_matrix_construction δ),
        c r • (monomial α.1 1 * matrix_entry_from_polynomial_and_index δ G r) ∈ I := by
      intro r hr
      rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      rcases r with ⟨i, β⟩ | α'
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · apply determinant_monomial_in_ideal hF (degree_n_sum_shift hδ α')
        · have := degree_n_sum_shift hδ α; have := degree_n_sum_shift hδ α'; omega
        · intro h
          exact hr (by rw [Subtype.ext h])
    have hsum : ∑ r, c r • (monomial α.1 1 * matrix_entry_from_polynomial_and_index δ G r) = 0 := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, hc, mul_zero]
    have hα_mem : c (.inr α) • (monomial α.1 1 * matrix_entry_from_polynomial_and_index δ G (.inr α)) ∈ I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr α))] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I.neg_mem (I.sum_mem fun r hr => hmem r (Finset.ne_of_mem_erase hr))
    apply monomial_determinant_not_in_ideal hSo hF (degree_n_sum_shift hδ α) hzero'
    have := I.mul_mem_left (C (c (.inr α))⁻¹) hα_mem
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ kernel_nonzero, C_1, one_mul] at this
    exact this
  have first_map_eq : ∀ i (β : shifted_antidiag_fin3 δ), c (.inl (i, β)) = 0 := by
    set q : Fin 3 → quotient_etale_pderiv_vanishing L := fun i => ∑ β : shifted_antidiag_fin3 δ, monomial β.1 (c (.inl (i, β)))
    have hq : q = 0 := by
      apply (h_im_bound L).2 (δ - 1) F q hF hzero'
      · intro i
        have hhom : (q i).IsHomogeneous (δ - 3) :=
          IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _
            (index_degree_is_delta_minus_three β.2)
        exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        simp only [h_second_in_k0, zero_smul, Finset.sum_const_zero, add_zero] at hc
        rw [← hc]
        simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [matrix_entry_from_polynomial_and_index]
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    intro i β
    have := congrArg (fun p => (p i).coeff β.1) hq
    simpa [q, coeff_sum, coeff_monomial] using this
  funext r
  rcases r with ⟨i, β⟩ | α
  · exact first_map_eq i β
  · exact h_second_in_k0 α

private theorem det_zero_iff_nontrivial_zero {L : Type} [Field L] [IsAlgClosed L] (h_im_bound : bounded_integral_presentation)
    (hSo : determinant_ideal_condition) {δ : ℕ} (hδ : 2 ≤ δ) {G : quotient_etale_pderiv_vanishing L} (hG : G.IsHomogeneous δ) :
    (submatrix_sylvester_on_doubled_antidiagonal δ G).det = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), braid_vector G x = 0 := by
  have height_bound_bilinear := homogeneous_polynomial_operation_degree hδ hG
  constructor
  · intro det_bound_divisibility
    by_contra hno
    push Not at hno
    have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ x, braid_vector G x = 0 → x = 0 := fun x hx => by_contra fun h => hno x h hx
    obtain ⟨v, frame_derivative_formula, norm_bound_4⟩ := Matrix.exists_vecMul_eq_zero_iff.2 det_bound_divisibility
    apply frame_derivative_formula
    have hc := derived_polys_linearly_independent h_im_bound hSo hδ hG house_zero_eq_zero_house_function_and_theta_polynomials (fun r => v ((index_type_bijection δ).symm r)) ?_
    · funext γ
      simpa using congrFun hc (index_type_bijection δ γ)
    · ext ν
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp only [coeff_smul, smul_eq_mul]
      by_cases hν : ν ∈ antidiag_finsupp_fin3 (2 * δ - 4)
      · have := congrFun norm_bound_4 ⟨ν, hν⟩
        simp only [vecMul, dotProduct, submatrix_sylvester_on_doubled_antidiagonal, sylvester_matrix_from_polynomial, submatrix_apply, of_apply, id,
          Pi.zero_apply] at this
        rw [← Equiv.sum_comp (index_type_bijection δ)]
        simpa using this
      · exact Finset.sum_eq_zero fun r _ => by
          rw [(height_bound_bilinear r).coeff_eq_zero fun h => hν (degree_n_iff_mem.2 h), mul_zero]
  · rintro ⟨x, hx, log_height_eq_2⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun γ => eval x (monomial γ.1 1), ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      intro h0
      have hmem : Finsupp.single k (2 * δ - 4) ∈ antidiag_finsupp_fin3 (2 * δ - 4) := by
        generalize 2 * δ - 4 = n
        rw [degree_n_iff_mem, Finsupp.degree_eq_sum]
        simp [Finsupp.single_apply]
      have := congrFun h0 ⟨_, hmem⟩
      simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul, Pi.zero_apply] at this
      exact pow_ne_zero _ hk this
    · funext γ
      simp only [mulVec, dotProduct, submatrix_sylvester_on_doubled_antidiagonal, sylvester_matrix_from_polynomial, submatrix_apply, of_apply, id,
        Pi.zero_apply]
      rw [homogeneous_poly_eval_sum (height_bound_bilinear _) x]
      exact derived_poly_vanishes_on_zero_locus hδ hG hx log_height_eq_2 _

theorem discriminant_bound_from_common_zero_and_determinant : log_height_nat_bounds := by
  intro h_im_bound hSo δ hδ
  refine ⟨determinant_of_submatrix_sylvester δ, is_homogeneous_homogeneous_polynomial_degree hδ,
    determinant_coefficient_sum_exponential_bound hδ, fun L _ _ G hG => ?_⟩
  rw [determinant_equals_matrix_form hG]
  exact det_zero_iff_nontrivial_zero h_im_bound hSo hδ hG

end bounded_height_framework.height_bound_conjectures_2.diophantine_approximation_main
