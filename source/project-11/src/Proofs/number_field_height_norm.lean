import Proofs.homogeneous_poly_univariate
import Proofs.bivariate_coeff_extraction
import Proofs.poly_valuation_division
import Proofs.root_height_homogenization_2

noncomputable section

namespace multivariate_polynomial_homogeneous.heights_valuations_kahler

open NumberField Polynomial Module entropy_decomposition_determinant bounded_height_framework bounded_height_framework.D entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section

def height_bound_constant_root_height_bound_homogenization {F : Type} [Field F] [NumberField F] (G : (analytic_growth_bounds F)[X]) (α β : F) (lam : analytic_growth_bounds F) : ℝ :=
  1 + height_of_poly_over_poly G + diophantine_approximation_height_bounds.ht α + diophantine_approximation_height_bounds.ht β + height_of_mv_polynomial lam + Real.log |(discr F : ℝ)|

abbrev map_poly_to_base_field {F : Type} [Field F] [NumberField F] (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    (analytic_growth_bounds F)[X] :=
  index_type_b_index_type_construction.map (MvPolynomial.map (algebraMap (𝓞 F) F))

abbrev map_poly_via_witt_vectors {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]) : (analytic_growth_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p))[X] :=
  (index_type_b_index_type_construction.map (MvPolynomial.map σ)).map (MvPolynomial.map witt_constant_coeff_ring_hom)

theorem witt_vector_map_composition_root_height_bound_homogenization {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    map_poly_via_witt_vectors σ G = G.map (MvPolynomial.map (witt_constant_coeff_ring_hom.comp σ)) := by
  rw [map_poly_via_witt_vectors, Polynomial.map_map]
  congr 1
  ext <;> simp

def bivariate_norm {R : Type} [CommRing R] (G H : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial (Fin 2) R :=
  Algebra.norm (MvPolynomial (Fin 2) R) (AdjoinRoot.mk G H)

end

theorem norm_commutes_with_ring_map :
    ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) (G H : (MvPolynomial (Fin 2) R)[X]),
      G.Monic →
      MvPolynomial.map φ (bivariate_norm G H) =
        bivariate_norm (G.map (MvPolynomial.map φ)) (H.map (MvPolynomial.map φ)) :=
  fun _ _ _ _ φ _ H hG => multivariate_polynomial_homogeneous.norm_commutes_with_ring_hom_multivariate_polynomial_homogeneous (MvPolynomial.map φ) hG H

section
variable {F : Type} [Field F] [NumberField F]

theorem normalized_log_height_nonneg_number_field_log_height_bounds (x : F) : 0 ≤ diophantine_approximation_height_bounds.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem height_zero_height_bound_transcendence : diophantine_approximation_height_bounds.ht (0 : F) = 0 := by
  simp [diophantine_approximation_height_bounds.ht]

theorem valuation_nonneg_on_polynomials {σ : Type} (P : MvPolynomial σ F) : 0 ≤ height_of_mv_polynomial P :=
  Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _

theorem valuation_nonneg_on_univariate (G : (analytic_growth_bounds F)[X]) : 0 ≤ height_of_poly_over_poly G :=
  Finset.sum_nonneg fun _ _ => valuation_nonneg_on_polynomials _

theorem valuation_nonneg_on_f_poly (f : F[X]) : 0 ≤ height_of_univariate_polynomial f :=
  Finset.sum_nonneg fun _ _ => normalized_log_height_nonneg_number_field_log_height_bounds _

end

theorem log_abs_discr_nonneg_height_bound_existence (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))

section
variable {R : Type} [CommRing R]

def partial_deriv_poly (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def linear_pde_operator (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) : (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * partial_deriv_poly 0 G + C (MvPolynomial.C β) * partial_deriv_poly 1 G +
    C lam * derivative G

private theorem partial_deriv_poly_coeff (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (partial_deriv_poly i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  simp only [partial_deriv_poly, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

private theorem coeff_vanishes_above_degree_root_height_bound_homogenization {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_coeff_structure a N G) (hi : N < i) : G.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt (hG.natDegree_eq ▸ hi)

private theorem nat_cast_plus_one_eq_C (j : ℕ) :
    ((j : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((j : R) + 1) := by
  simp

theorem linear_pde_operator_coeff (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (linear_pde_operator G α β lam).coeff j =
      MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
        MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) +
        lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [linear_pde_operator, coeff_add, coeff_C_mul, partial_deriv_poly_coeff, coeff_derivative]

theorem linear_pde_operator_map_compat {S : Type} [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (linear_pde_operator G α β lam).map (MvPolynomial.map f) =
      linear_pde_operator (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [coeff_map, linear_pde_operator_coeff, map_add, map_mul, MvPolynomial.map_C,
    MvPolynomial.pderiv_map, map_natCast, map_one]

theorem pde_operator_coeff_vanishes {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_coeff_structure a N G) {α β : R} {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) :
    (linear_pde_operator G α β lam).coeff i = 0 := by
  have hp (k : Fin 2) : MvPolynomial.pderiv k (G.coeff i) = 0 := by
    rcases hi.eq_or_lt with rfl | h
    · rw [← hG.natDegree_eq, hG.monic.coeff_natDegree, Derivation.map_one_eq_zero]
    · rw [coeff_vanishes_above_degree_root_height_bound_homogenization hG h, map_zero]
  simp [linear_pde_operator_coeff, hp, coeff_vanishes_above_degree_root_height_bound_homogenization hG (Nat.lt_succ_of_le hi)]

theorem pde_operator_coeff_homogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_coeff_structure a N G) (ha : 1 ≤ a) {lam : MvPolynomial (Fin 2) R}
    (is_homogeneous_2 : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((linear_pde_operator G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rcases lt_or_ge i N with hi | hi
  · have h1 : a * (N - i) = a * N - a * i := Nat.mul_sub a N i
    have h2 : a * (N - (i + 1)) = a * N - a * i - a := by rw [Nat.mul_sub, Nat.mul_succ]; omega
    have h3 : a * i + a ≤ a * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left a hi
    have coeff_zero_ne := hG.coeff_homogeneous i hi.le
    have hd := (is_homogeneous_2.mul ((hG.coeff_homogeneous (i + 1) hi).mul (MvPolynomial.isHomogeneous_C _
        ((i : R) + 1))))
    rw [linear_pde_operator_coeff, nat_cast_plus_one_eq_C]
    rw [h1] at coeff_zero_ne
    rw [h2] at hd
    generalize a * N = y at *
    generalize a * i = x at *
    have hx (c : R) (k : Fin 2) :
        (MvPolynomial.C c * MvPolynomial.pderiv k (G.coeff i)).IsHomogeneous (y - 1 - x) := by
      convert (MvPolynomial.isHomogeneous_C _ c).mul (partial_derivative_homogeneous_degree_minus_one coeff_zero_ne k) using 1
      omega
    refine ((hx α 0).add (hx β 1)).add ?_
    convert hd using 1
    omega
  · rw [pde_operator_coeff_vanishes hG hi]
    exact MvPolynomial.isHomogeneous_zero _ _ _

end

section

theorem condition_aN_implies_monic_after_map {R K : Type} [CommRing R] [Field K] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_coeff_structure a N G) (φ : R →+* K) :
    monic_homogeneous_degree_condition a N (G.map (MvPolynomial.map φ)) where
  monic := hG.monic.map _
  deg := by rw [hG.monic.natDegree_map, hG.natDegree_eq]
  hom i hi := by
    rw [coeff_map]
    exact (hG.coeff_homogeneous i hi).map φ

theorem monic_condition_map_field_hom {K L : Type} [Field K] [Field L] (f : K →+* L) {a N : ℕ} {G : (analytic_growth_bounds K)[X]}
    (hG : monic_homogeneous_degree_condition a N G) : monic_homogeneous_degree_condition a N (G.map (MvPolynomial.map f)) :=
  condition_aN_implies_monic_after_map ⟨hG.monic, hG.deg, hG.hom⟩ f

end

section
variable {F : Type} [Field F] [NumberField F]

theorem monic_condition_via_reduction {a N : ℕ} {index_type_b_index_type_construction : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : monic_homogeneous_coeff_structure
    a N index_type_b_index_type_construction) :
    monic_homogeneous_degree_condition a N (map_poly_to_base_field index_type_b_index_type_construction) :=
  condition_aN_implies_monic_after_map hG _

end

section

theorem condition_aN_reflects_injective {R S : Type} [CommRing R] [CommRing S] [Nontrivial S]
    {f : R →+* S} (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : monic_homogeneous_coeff_structure a N (G.map (MvPolynomial.map f))) : monic_homogeneous_coeff_structure a N G := by
  have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
  refine ⟨?_, ?_, fun i hi => homogeneous_reflects_injective_map hf ?_⟩
  · have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  · rw [← natDegree_map_eq_of_injective hinj, h.natDegree_eq]
  · rw [← coeff_map]
    exact h.coeff_homogeneous i hi

theorem coeff_total_degree_bound_root_height_bound_homogenization {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_coeff_structure a N G) (i : ℕ) :
    (G.coeff i).totalDegree ≤ a * N := by
  rcases le_or_gt i N with hi | hi
  · exact (hG.coeff_homogeneous i hi).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N
      i))
  · simp [coeff_vanishes_above_degree_root_height_bound_homogenization hG hi]

end

section
variable {R : Type} [CommRing R]

theorem support_degree_constraint_root_height_bound_homogenization {a N i : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_coeff_structure
    a N G)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : i ≤ N ∧ m 0 + m 1 = a * (N - i) := by
  rcases le_or_gt i N with hi | hi
  · exact ⟨hi, homogeneous_degree_sum_multivariate_polynomial_homogeneous (hG.coeff_homogeneous i hi) hm⟩
  · simp [coeff_vanishes_above_degree_root_height_bound_homogenization hG hi] at hm

theorem support_degree_bound_two_vars {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_coeff_structure a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) :
    m 0 + m 1 ≤ a * N :=
  (support_degree_constraint_root_height_bound_homogenization hG hm).2 ▸ Nat.mul_le_mul_left a (Nat.sub_le N i)

end

section
variable {K : Type} [Field K]

theorem derivative_coeff_formula_root_height_bound_homogenization {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X])
    (i : ℕ) : (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm, nat_cast_plus_one_eq_C]

theorem derivative_coeff_is_homogeneous_root_height_bound_homogenization {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_coeff_structure a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [derivative_coeff_formula_root_height_bound_homogenization]
  rcases lt_or_ge i N with hi | hi
  · convert (MvPolynomial.isHomogeneous_C _ _).mul (hG.coeff_homogeneous (i + 1) hi) using 1
    rw [zero_add, ← Nat.mul_sub, Nat.sub_sub, Nat.add_comm 1]
  · rw [coeff_vanishes_above_degree_root_height_bound_homogenization hG (Nat.lt_succ_of_le hi), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem derivative_coeff_vanishes_beyond_degree_root_height_bound_homogenization {R : Type} [CommRing R] {a N : ℕ}
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_coeff_structure a N G) (i : ℕ) (hi : N ≤ i) :
    (derivative G).coeff i = 0 := by
  rw [derivative_coeff_formula_root_height_bound_homogenization, coeff_vanishes_above_degree_root_height_bound_homogenization hG (Nat.lt_succ_of_le hi), mul_zero]

theorem partial_deriv_coeff (i : Fin 2) (G : (analytic_growth_bounds K)[X]) (n : ℕ) :
    (monomial_weight i G).coeff n = MvPolynomial.pderiv i (G.coeff n) :=
  partial_deriv_poly_coeff i G n

private theorem implies_root_height_bound_homogenization {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) : monic_homogeneous_coeff_structure a N
    G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem resultant_is_homogeneous_root_height_bound_homogenization {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    (project_x G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  resultant_homogeneous hG (derivative_coeff_is_homogeneous_root_height_bound_homogenization (implies_root_height_bound_homogenization hG)) fun i hi =>
    derivative_coeff_vanishes_beyond_degree_root_height_bound_homogenization (implies_root_height_bound_homogenization hG) i
        (by have := Nat.lt_of_mul_lt_mul_left hi; omega)

end

section

theorem resultant_with_twist_is_homogeneous {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G)
    (ha : 1 ≤ a) {lam : analytic_growth_bounds K} (is_homogeneous_2 : lam.IsHomogeneous (a - 1)) (α β : K) :
    (project_x G (linear_combination_derivatives_root_height_bounds_3 G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  refine resultant_homogeneous hG
    (pde_operator_coeff_homogeneous (implies_root_height_bound_homogenization hG) ha is_homogeneous_2 α β) fun i hi => ?_
  refine pde_operator_coeff_vanishes (implies_root_height_bound_homogenization hG) (not_lt.1 fun h => ?_)
  have := Nat.mul_le_mul_left a (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at this
  omega

end

section
variable {K : Type} [Field K]

theorem resultant_with_derivative_nonzero {a N : ℕ} {G : (analytic_growth_bounds K)[X]} {α β : K} {lam : analytic_growth_bounds K}
    (hD : matrix_step_function_data_structure a N G α β lam) : project_x G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have h_factorial_bound : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N (Nat.mul_pos (by omega) (by omega))
  have e1 : a * N * (N - 1) = N * (a * N) - a * N := by rw [Nat.mul_sub_one, mul_comm N]
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  by_cases phi_zero : project_x G (linear_combination_derivatives_root_height_bounds_3 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [phi_zero]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow, e1, mul_comm (a * N) N] at h
    omega
  · have h := hD.R _ (by rw [h0]; exact dvd_zero _) dvd_rfl
    rw [(resultant_with_twist_is_homogeneous hD.form ha hD.is_homogeneous_2 α β).totalDegree phi_zero] at h
    omega

theorem eval_scaling_homogeneous {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have epsilon_bound_v2 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [homogeneous_eval_scaling_homogeneous_height_bounds (hG.hom i epsilon_bound_v2), mul_pow, ← pow_mul,
    show a * N = a * (N - i) + a * i by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2], pow_add]
  ring

end

section
variable {R : Type} [CommRing R]

def reindex_to_univariate (G : (MvPolynomial (Fin 2) R)[X]) : R[X][X] :=
  G.map (MvPolynomial.aeval ![(1 : R[X]), (Polynomial.X : R[X])]).toRingHom

end

theorem reindex_commutes_with_ring_map {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    reindex_to_univariate (G.map (MvPolynomial.map φ)) = (reindex_to_univariate G).map (mapRingHom
        φ) := by
  rw [reindex_to_univariate, reindex_to_univariate, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

section
variable {R : Type} [CommRing R]

theorem reindex_coeff_formula (G : (MvPolynomial (Fin 2) R)[X]) (i j : ℕ) :
    coeff_pair_root_height_bounds_3 (reindex_to_univariate G) (i, j) =
      ∑ m ∈ (G.coeff i).support, if j = m 1 then (G.coeff i).coeff m else 0 := by
  simp only [coeff_pair_root_height_bounds_3, reindex_to_univariate, coeff_map]
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two, algebraMap_eq]

private theorem reindex_coeff_natDegree_bound {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_coeff_structure a N G) (i : ℕ) : ((reindex_to_univariate G).coeff i).natDegree ≤ a * (N
        - i) := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
  have h := reindex_coeff_formula G i j
  rw [coeff_pair_root_height_bounds_3] at h
  rw [h]
  refine Finset.sum_eq_zero fun m hm => ite_eq_right_iff.2 fun hjm => absurd hjm ?_
  have := (support_degree_constraint_root_height_bound_homogenization hG hm).2
  have : (a * (N - i) : ℕ) < j := by exact_mod_cast hj
  omega

theorem reindex_is_bihomogeneous {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : monic_homogeneous_coeff_structure a N G) : bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N) (reindex_to_univariate G) :=
  ⟨natDegree_map_le.trans hG.natDegree_eq.le, fun i =>
    (reindex_coeff_natDegree_bound hG i).trans (Nat.mul_le_mul_left a (Nat.sub_le N i))⟩

end

section

theorem monic_polynomial_properties {K : Type} [Field K] {a N : ℕ} {G : (analytic_growth_bounds K)[X]} (hG : monic_homogeneous_degree_condition a N G) :
    (heights_valuations_kahler.alg_hom_option_elim G).Monic ∧ (heights_valuations_kahler.alg_hom_option_elim G).natDegree = N ∧ bivariate_degree_bound_multivariate_polynomial_homogeneous N (a * N)
        (heights_valuations_kahler.alg_hom_option_elim G) ∧
      weighted_degree_bound_root_height_bound_homogenization_3 a (a * N : ℕ) (heights_valuations_kahler.alg_hom_option_elim G) := by
  have total_coeff_degree : (heights_valuations_kahler.alg_hom_option_elim G).natDegree = N :=
      by rw [heights_valuations_kahler.alg_hom_option_elim, hG.monic.natDegree_map, hG.deg]
  refine ⟨hG.monic.map _, total_coeff_degree, reindex_is_bihomogeneous (implies_root_height_bound_homogenization hG),
    fun i hi => ?_⟩
  have epsilon_bound_v2 : i ≤ N := not_lt.1 fun h => hi (coeff_eq_zero_of_natDegree_lt (total_coeff_degree ▸ h))
  have h1 := reindex_coeff_natDegree_bound (implies_root_height_bound_homogenization hG) i
  have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel epsilon_bound_v2]
  have h3 : ((heights_valuations_kahler.alg_hom_option_elim G).coeff i).natDegree + a * i ≤ a * N := by
    rw [← h2]
    exact Nat.add_le_add_right h1 _
  exact_mod_cast h3

theorem eval_formula_root_height_bound_homogenization {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (z : Fin 5 → R) :
    MvPolynomial.eval z (eval_rename_substitute_root_height_bound_homogenization G) = G.eval₂ (MvPolynomial.eval ![z 0, z 2]) (z 1) := by
  rw [eval_rename_substitute_root_height_bound_homogenization, hom_eval₂, MvPolynomial.eval_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => by simp) fun i => ?_
  fin_cases i <;> simp

theorem total_degree_bound_of_condition {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} (ha : 1 ≤ a)
    {G : (MvPolynomial (Fin 2) R)[X]} (hG : monic_homogeneous_coeff_structure a N G) : (eval_rename_substitute_root_height_bound_homogenization
        G).totalDegree ≤ a * N := by
  rw [eval_rename_substitute_root_height_bound_homogenization, eval₂_eq_sum_range, hG.natDegree_eq]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have epsilon_bound_v2 : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 : (MvPolynomial.rename ![(0 : Fin 5), 2] (G.coeff i)).totalDegree ≤ a * (N - i) :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.coeff_homogeneous i epsilon_bound_v2).totalDegree_le
  have h2 : ((MvPolynomial.X 1 : MvPolynomial (Fin 5) R) ^ i).totalDegree ≤ i :=
    (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
  have h3 : a * (N - i) + i ≤ a * N := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le epsilon_bound_v2
    rw [Nat.add_sub_cancel_left]
    nlinarith
  exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add h1 h2).trans h3)

end

end multivariate_polynomial_homogeneous.heights_valuations_kahler
