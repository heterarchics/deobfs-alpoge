import Proofs.root_height_complexity_bound

noncomputable section
namespace bounded_height_framework.D
open NumberField Polynomial entropy_decomposition_determinant
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

section section_norm_bound
variable {R : Type} [CommRing R]

def section_variable_assignment : MvPolynomial (Fin 2) R →+* R[X] := MvPolynomial.eval₂Hom Polynomial.C ![1, Polynomial.X]

private theorem finsupp_weight_fin2_eq_sum_root_height_bounds_3_2 (m : Fin 2 →₀ ℕ) : Finsupp.weight 1 m = m 0 + m 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem homogeneous_degree_sum_root_height_bounds_3 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ P.support) : m 0 + m 1 = n := by
  rw [← finsupp_weight_fin2_eq_sum_root_height_bounds_3_2]
  exact hP (MvPolynomial.mem_support_iff.1 hm)

theorem coeff_univariate_from_bivariate (P : MvPolynomial (Fin 2) R) (k : ℕ) :
    (section_variable_assignment P).coeff k = ∑ m ∈ P.support, if k = m 1 then P.coeff m else 0 := by
  rw [section_variable_assignment, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul]
  rw [Polynomial.coeff_C_mul_X_pow]

theorem homogeneous_coeff_extraction_root_height_bounds_3 {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (m : Fin 2 →₀ ℕ) (hm : m 0 + m 1 = n) : (section_variable_assignment P).coeff (m 1) = P.coeff m := by
  rw [coeff_univariate_from_bivariate]
  have key : ∀ b ∈ P.support, m 1 = b 1 → b = m := by
    intro b hb main_result_assembled_ultrametric_germ_davenport
    have := homogeneous_degree_sum_root_height_bounds_3 hP hb
    ext i
    fin_cases i <;> simp <;> omega
  by_cases hmem : m ∈ P.support
  · rw [Finset.sum_eq_single m (fun b hb main_result_assembled_ultrametric_germ_davenport => if_neg fun h => main_result_assembled_ultrametric_germ_davenport (key b hb h))
      (fun h => absurd hmem h), if_pos rfl]
  · have h0 : P.coeff m = 0 := by
      by_contra h
      exact hmem (MvPolynomial.mem_support_iff.2 h)
    rw [h0]
    refine Finset.sum_eq_zero fun b hb => ?_
    split_ifs with h
    · rw [key b hb h] at hb
      exact absurd hb hmem
    · rfl

theorem coeff_exists_monomial_homogeneous {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) (k : ℕ) :
    ∃ m, (section_variable_assignment P).coeff k = P.coeff m := by
  refine ⟨Finsupp.single 0 (n - k) + Finsupp.single 1 k, ?_⟩
  by_cases hk : k ≤ n
  · have := homogeneous_coeff_extraction_root_height_bounds_3 hP (Finsupp.single 0 (n - k) + Finsupp.single 1 k)
      (by simp; omega)
    simpa using this
  · rw [coeff_univariate_from_bivariate]
    have h1 : P.coeff (Finsupp.single 0 (n - k) + Finsupp.single 1 k) = 0 := by
      by_contra h
      have := homogeneous_degree_sum_root_height_bounds_3 hP (MvPolynomial.mem_support_iff.2 h)
      simp at this
      omega
    rw [h1]
    refine Finset.sum_eq_zero fun b hb => if_neg fun h => ?_
    have := homogeneous_degree_sum_root_height_bounds_3 hP hb
    omega

theorem homogeneous_injective_univariate_map {P Q : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n)
    (hQ : Q.IsHomogeneous n) (h : section_variable_assignment P = section_variable_assignment Q) : P = Q := by
  ext m
  by_cases hm : m 0 + m 1 = n
  · rw [← homogeneous_coeff_extraction_root_height_bounds_3 hP m hm, ← homogeneous_coeff_extraction_root_height_bounds_3 hQ m hm, h]
  · have h1 : P.coeff m = 0 := by
      by_contra h'
      exact hm (homogeneous_degree_sum_root_height_bounds_3 hP (MvPolynomial.mem_support_iff.2 h'))
    have h2 : Q.coeff m = 0 := by
      by_contra h'
      exact hm (homogeneous_degree_sum_root_height_bounds_3 hQ (MvPolynomial.mem_support_iff.2 h'))
    rw [h1, h2]

theorem eval_at_zero_one_gives_top_coeff {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    MvPolynomial.eval ![0, 1] P = (section_variable_assignment P).coeff n := by
  rw [MvPolynomial.eval_eq', coeff_univariate_from_bivariate]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := homogeneous_degree_sum_root_height_bounds_3 hP hm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  by_cases h0 : m 0 = 0
  · rw [h0, pow_zero, mul_one, if_pos (by omega)]
  · rw [zero_pow h0, mul_zero, if_neg (by omega)]

theorem nat_degree_of_dehomogenization_bounded (P : MvPolynomial (Fin 2) R) :
    (section_variable_assignment P).natDegree ≤ P.totalDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_univariate_from_bivariate]
  refine Finset.sum_eq_zero fun m hm => if_neg fun h => ?_
  have h1 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h1
  omega

theorem map_commutes_with_univariate_hom {S : Type} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 2) R) :
    (section_variable_assignment P).map f = section_variable_assignment (MvPolynomial.map f P) := by
  have h : (Polynomial.mapRingHom f).comp section_variable_assignment = section_variable_assignment.comp (MvPolynomial.map f) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [section_variable_assignment]
    · intro i
      fin_cases i <;> simp [section_variable_assignment]
  exact RingHom.congr_fun h P

end section_norm_bound

section Homogenize
variable {K : Type} [Field K]

theorem factor_degree_bound_homogeneous {Δ h : analytic_growth_bounds K} {n : ℕ} (hΔ : Δ.IsHomogeneous n)
    (height_zero_one_bound : MvPolynomial.eval ![0, 1] Δ ≠ 0) (hh : h ∣ Δ) : h.totalDegree ≤ (section_variable_assignment h).natDegree := by
  obtain ⟨q, rfl⟩ := hh
  have kernel_nonzero : h * q ≠ 0 := fun h0 => height_zero_one_bound (by rw [h0, map_zero])
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := left_ne_zero_of_mul kernel_nonzero
  have zero_character_bounded_denominator : q ≠ 0 := right_ne_zero_of_mul kernel_nonzero
  have hc : (section_variable_assignment (h * q)).coeff n ≠ 0 := by rwa [← eval_at_zero_one_gives_top_coeff hΔ]
  have total_coeff_degree : (section_variable_assignment (h * q)).natDegree = n :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((nat_degree_of_dehomogenization_bounded _).trans hΔ.totalDegree_le) hc
  have h_sum_bound_8 : (h * q).totalDegree = n := hΔ.totalDegree kernel_nonzero
  rw [MvPolynomial.totalDegree_mul_of_isDomain height_bound_with_discriminant_height_and_lattice_definitions zero_character_bounded_denominator] at h_sum_bound_8
  have hne' : section_variable_assignment (h * q) ≠ 0 := fun h0 => hc (by rw [h0, Polynomial.coeff_zero])
  rw [map_mul] at total_coeff_degree hne'
  rw [Polynomial.natDegree_mul (left_ne_zero_of_mul hne') (right_ne_zero_of_mul hne')] at total_coeff_degree
  have := nat_degree_of_dehomogenization_bounded h
  have := nat_degree_of_dehomogenization_bounded q
  omega

def homogenize_witt_vector_ghost_component_ball_bounds (k : ℕ) (g : K[X]) : analytic_growth_bounds K :=
  ∑ i ∈ Finset.range (k + 1), MvPolynomial.C (g.coeff i) * MvPolynomial.X 0 ^ (k - i) * MvPolynomial.X 1 ^ i

theorem homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds (k : ℕ) (g : K[X]) : (homogenize_witt_vector_ghost_component_ball_bounds k g).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have := ((MvPolynomial.isHomogeneous_C (Fin 2) (g.coeff i)).mul
    (MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (k - i))).mul (MvPolynomial.isHomogeneous_X_pow (1 : Fin 2) i)
  convert this using 1
  omega

theorem eval_poly_recover {k : ℕ} {g : K[X]} (hg : g.natDegree ≤ k) :
    section_variable_assignment (homogenize_witt_vector_ghost_component_ball_bounds k g) = g := by
  rw [homogenize_witt_vector_ghost_component_ball_bounds, map_sum]
  conv_rhs => rw [g.as_sum_range' (k + 1) (Nat.lt_succ_of_le hg)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [section_variable_assignment, Polynomial.C_mul_X_pow_eq_monomial]

theorem divisor_lifts_to_homogeneous_root_height_bounds_3 {P : analytic_growth_bounds K} {n : ℕ} (hP : P.IsHomogeneous n) {g : K[X]} (hg : g ∣ section_variable_assignment P) :
    homogenize_witt_vector_ghost_component_ball_bounds g.natDegree g ∣ P := by
  obtain ⟨r, hr⟩ := hg
  by_cases h0 : section_variable_assignment P = 0
  · have : P = 0 := homogeneous_injective_univariate_map hP (MvPolynomial.isHomogeneous_zero _ _ n) (by rw [h0, map_zero])
    rw [this]
    exact dvd_zero _
  have hg0 : g ≠ 0 := fun h => h0 (by rw [hr, h, zero_mul])
  have hr0 : r ≠ 0 := fun h => h0 (by rw [hr, h, mul_zero])
  have total_coeff_degree : g.natDegree + r.natDegree ≤ n := by
    rw [← Polynomial.natDegree_mul hg0 hr0, ← hr]
    exact (nat_degree_of_dehomogenization_bounded P).trans hP.totalDegree_le
  refine ⟨MvPolynomial.X 0 ^ (n - g.natDegree - r.natDegree) * homogenize_witt_vector_ghost_component_ball_bounds r.natDegree r, ?_⟩
  refine homogeneous_injective_univariate_map hP ?_ ?_
  · have := (homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds g.natDegree g).mul
      ((MvPolynomial.isHomogeneous_X_pow (0 : Fin 2) (n - g.natDegree - r.natDegree)).mul
        (homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds r.natDegree r))
    convert this using 1
    omega
  · rw [map_mul, map_mul, map_pow, eval_poly_recover le_rfl, eval_poly_recover le_rfl, hr]
    simp [section_variable_assignment]

theorem gcd_degree_bound [DecidableEq K] {Δ Φ : analytic_growth_bounds K} {D e c μ : ℕ} (hΔ : Δ.IsHomogeneous D) (hΦ : Φ.IsHomogeneous e)
    (hR : ∀ h : analytic_growth_bounds K, h ∣ Δ → h ∣ Φ → h.totalDegree + c < μ) (kernel_nonzero : section_variable_assignment Δ ≠ 0) :
    (gcd (section_variable_assignment Φ) (section_variable_assignment Δ)).natDegree + c < μ := by
  set g := gcd (section_variable_assignment Φ) (section_variable_assignment Δ) with g_def
  have hg0 : g ≠ 0 := fun h => kernel_nonzero (by rw [g_def, gcd_eq_zero_iff] at h; exact h.2)
  have hne' : homogenize_witt_vector_ghost_component_ball_bounds g.natDegree g ≠ 0 := by
    intro h
    apply hg0
    rw [← eval_poly_recover (le_refl g.natDegree), h, map_zero]
  have := hR _ (divisor_lifts_to_homogeneous_root_height_bounds_3 hΔ (gcd_dvd_right _ _)) (divisor_lifts_to_homogeneous_root_height_bounds_3 hΦ (gcd_dvd_left _ _))
  rwa [(homogenize_is_homogeneous_witt_vector_ghost_component_ball_bounds g.natDegree g).totalDegree hne'] at this

end Homogenize

section rank_function_structure_entropy_decomposition_determinant_3
variable {R : Type} [CommRing R]

def coeffs_to_poly_root_height_bounds_3 {n : ℕ} (v : Fin n → R) : R[X] := ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem coeffs_to_poly_coeff_root_height_bounds_3 {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (coeffs_to_poly_root_height_bounds_3 v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  rw [coeffs_to_poly_root_height_bounds_3, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨i, h⟩ (fun b _ hb => if_neg fun e => hb (Fin.ext e)) (by simp), if_pos rfl]
  · exact Finset.sum_eq_zero fun b _ => if_neg fun (e : (b : ℕ) = i) => h (e ▸ b.2)

theorem poly_eq_coeffs_to_poly {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    coeffs_to_poly_root_height_bounds_3 (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [coeffs_to_poly_coeff_root_height_bounds_3]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem product_coeff_vanishing {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0) (hq : q.natDegree ≤ b)
    (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def shifted_monomial_family (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def sylvester_matrix_root_height_bounds_3 (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (shifted_monomial_family e D δ φ j).coeff i

theorem sylvester_matrix_map {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (sylvester_matrix_root_height_bounds_3 e D δ φ).map f = sylvester_matrix_root_height_bounds_3 e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases with
  | left j =>
    simp only [Matrix.map_apply, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_left]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
  | right j =>
    simp only [Matrix.map_apply, sylvester_matrix_root_height_bounds_3, Matrix.of_apply, shifted_monomial_family, Fin.addCases_right]
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

theorem sylvester_linear_combination (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • shifted_monomial_family e D δ φ j = coeffs_to_poly_root_height_bounds_3 (fun j : Fin e => c (Fin.castAdd D j)) * δ +
      coeffs_to_poly_root_height_bounds_3 (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  rw [Fin.sum_univ_add]
  simp only [shifted_monomial_family, Fin.addCases_left, Fin.addCases_right, coeffs_to_poly_root_height_bounds_3, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_ <;>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul] <;> ring

theorem sylvester_mulvec_coeff (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVec c i = (∑ j, c j • shifted_monomial_family e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, sylvester_matrix_root_height_bounds_3, Polynomial.finsetSum_coeff, mul_comm]

theorem shifted_monomial_high_coeff_zero {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e)
    (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) : (shifted_monomial_family e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases with
  | left j =>
    have := j.2
    rw [shifted_monomial_family, Fin.addCases_left, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl
  | right j =>
    have := j.2
    rw [shifted_monomial_family, Fin.addCases_right, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · rfl

end rank_function_structure_entropy_decomposition_determinant_3

section h_section_18
variable {K : Type} [Field K]

theorem common_divisor_degree_rank_bound {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (h_delta_nonneg : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (sylvester_matrix_root_height_bounds_3 e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := left_ne_zero_of_mul h_delta_nonneg
  have delta_nonneg : δ' ≠ 0 := right_ne_zero_of_mul h_delta_nonneg
  set k := h.natDegree with hk
  have nat_degree_le_delta : k + δ'.natDegree ≤ D := by rw [← Polynomial.natDegree_mul height_bound_with_discriminant_height_and_lattice_definitions delta_nonneg]; exact hδ
  have hw : ∀ w : degreeLT K k, ∀ i, k ≤ i → (w : K[X]).coeff i = 0 := fun w i hi =>
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 w.2) (by exact_mod_cast hi))
  have hu : ∀ w : degreeLT K k, ∀ i, e ≤ i → ((w : K[X]) * φ').coeff i = 0 := by
    intro w i hi
    by_cases h0 : φ' = 0
    · rw [h0, mul_zero, Polynomial.coeff_zero]
    · have : k + φ'.natDegree ≤ e := by rw [← Polynomial.natDegree_mul height_bound_with_discriminant_height_and_lattice_definitions h0]; exact hφ
      exact product_coeff_vanishing (hw w)               le_rfl i (by omega)
  have boolean_component_weight : ∀ w : degreeLT K k, ∀ i, D ≤ i → ((w : K[X]) * -δ').coeff i = 0 := by
    intro w i hi
    rw [mul_neg, Polynomial.coeff_neg, product_coeff_vanishing (hw w) le_rfl i (by omega), neg_zero]
  let Ψ : degreeLT K k →ₗ[K] (Fin (e + D) → K) :=
    { toFun := fun w => Fin.addCases (fun j : Fin e => ((w : K[X]) * φ').coeff j)
        (fun j : Fin D => ((w : K[X]) * -δ').coeff j)
      map_add' := by
        intro w w'
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_add, add_mul, Polynomial.coeff_add,
          Fin.addCases_left, Fin.addCases_right, Pi.add_apply]
      map_smul' := by
        intro a w
        funext j
        induction j using Fin.addCases <;> simp only [Submodule.coe_smul, smul_mul_assoc, Polynomial.coeff_smul,
          Fin.addCases_left, Fin.addCases_right, Pi.smul_apply, RingHom.id_apply] }
  have h_psi_in_ker : ∀ w, Ψ w ∈ LinearMap.ker (sylvester_matrix_root_height_bounds_3 e D (h * δ') (h * φ')).mulVecLin := by
    intro w
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    rw [sylvester_mulvec_coeff, sylvester_linear_combination]
    simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_left, Fin.addCases_right]
    rw [poly_eq_coeffs_to_poly (hu w), poly_eq_coeffs_to_poly (boolean_component_weight w)]
    have : (w : K[X]) * φ' * (h * δ') + (w : K[X]) * -δ' * (h * φ') = 0 := by ring
    rw [this, Polynomial.coeff_zero, Pi.zero_apply]
  have h_injective_2 : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw0
    have hz : (w : K[X]) * -δ' = 0 := by
      ext i
      rw [Polynomial.coeff_zero]
      by_cases hi : i < D
      · have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Fin.addCases_right, Pi.zero_apply] at this
        exact this
      · exact boolean_component_weight w i (not_lt.1 hi)
    have : (w : K[X]) = 0 := by
      rcases mul_eq_zero.1 hz with h' | h'
      · exact h'
      · exact absurd (neg_eq_zero.1 h') delta_nonneg
    exact Subtype.ext this
  have hle : Module.finrank K (degreeLT K k) ≤
      Module.finrank K (LinearMap.ker (sylvester_matrix_root_height_bounds_3 e D (h * δ') (h * φ')).mulVecLin) :=
    LinearMap.finrank_le_finrank_of_injective (f := Ψ.codRestrict _ h_psi_in_ker)
      (fun a b hab => h_injective_2 (congrArg Subtype.val hab))
  rw [(Polynomial.degreeLTEquiv K k).finrank_eq, Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvester_matrix_root_height_bounds_3 e D (h * δ') (h * φ')).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

theorem gcd_degree_rank_lower_bound [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D) (h_delta_nonneg : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) : e + D ≤ (gcd φ δ).natDegree + (sylvester_matrix_root_height_bounds_3 e D δ φ).rank := by
  set g := gcd φ δ with hg
  have hg0 : g ≠ 0 := fun h => h_delta_nonneg (((gcd_eq_zero_iff _ _).1 h).2)
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd h_delta_nonneg
  have h_delta_g_le : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have delta_over_g_ne_zero : δ / g ≠ 0 := fun h => h_delta_nonneg (by rw [← h_delta_g_le, h, mul_zero])
  have total_coeff_degree : g.natDegree + (δ / g).natDegree = D := by rw [← Polynomial.natDegree_mul hg0 delta_over_g_ne_zero, h_delta_g_le, hδ]
  set s := (δ / g).natDegree with hs
  have existence_of_differentiable_determinant_function : ∀ c ∈ LinearMap.ker (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVecLin,
      coeffs_to_poly_root_height_bounds_3 (fun j : Fin e => c (Fin.castAdd D j)) * δ + coeffs_to_poly_root_height_bounds_3 (fun j : Fin D => c (Fin.natAdd e j)) * φ
        = 0 := by
    intro c hc
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hc
    rw [← sylvester_linear_combination]
    ext i
    rw [Polynomial.coeff_zero]
    by_cases hi : i < e + D
    · have := congrFun hc ⟨i, hi⟩
      rwa [sylvester_mulvec_coeff] at this
    · rw [Polynomial.finsetSum_coeff]
      exact Finset.sum_eq_zero fun j _ => by
        rw [Polynomial.coeff_smul, shifted_monomial_high_coeff_zero hδ.le hφ j (not_lt.1 hi), smul_zero]
  let Θ : LinearMap.ker (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVecLin × degreeLT K s →ₗ[K] (Fin D → K) :=
    { toFun := fun x j => (x.1 : Fin (e + D) → K) (Fin.natAdd e j) + (x.2 : K[X]).coeff j
      map_add' := by
        intro x y
        funext j
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, Pi.add_apply, Polynomial.coeff_add]
        ring
      map_smul' := by
        intro a x
        funext j
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, Pi.smul_apply, Polynomial.coeff_smul,
          smul_eq_mul, RingHom.id_apply]
        ring }
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have hr' : ∀ i, s ≤ i → r.coeff i = 0 := fun i hi =>
      Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le (Polynomial.mem_degreeLT.1 hr) (by exact_mod_cast hi))
    have hV : coeffs_to_poly_root_height_bounds_3 (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      have h_sum_elim_eq : (fun j : Fin D => c (Fin.natAdd e j)) = fun j : Fin D => (-r).coeff j := by
        funext j
        have := congrFun hx j
        simp only [Θ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
        rw [Polynomial.coeff_neg]
        exact eq_neg_of_add_eq_zero_left this
      rw [h_sum_elim_eq, poly_eq_coeffs_to_poly (fun i hi => by rw [Polynomial.coeff_neg, hr' i (by omega), neg_zero])]
    have hU := existence_of_differentiable_determinant_function c hc
    rw [hV] at hU
    have h1 : δ / g ∣ r * (φ / g) := by
      refine ⟨coeffs_to_poly_root_height_bounds_3 (fun j : Fin e => c (Fin.castAdd D j)), ?_⟩
      apply mul_left_cancel₀ hg0
      calc g * (r * (φ / g)) = r * (g * (φ / g)) := by ring
        _ = r * φ := by rw [hφg]
        _ = coeffs_to_poly_root_height_bounds_3 (fun j : Fin e => c (Fin.castAdd D  j)) * δ := by linear_combination (-1 : K[X]) * hU
        _ = g * (δ / g * coeffs_to_poly_root_height_bounds_3 (fun j : Fin e => c (Fin.castAdd D j))) := by nth_rw 1 [← h_delta_g_le]; ring
    have h2 : δ / g ∣ r := hcop.symm.dvd_of_dvd_mul_right h1
    have hr0 : r = 0 := by
      by_contra kernel_nonzero
      have h3 := Polynomial.natDegree_le_of_dvd h2 kernel_nonzero
      have h4 : r.natDegree < s := by
        rw [Polynomial.natDegree_lt_iff_degree_lt kernel_nonzero]
        exact Polynomial.mem_degreeLT.1 hr
      omega
    rw [hr0, neg_zero] at hV
    rw [hr0, neg_zero, zero_mul, add_zero] at hU
    have h_bound_29 : coeffs_to_poly_root_height_bounds_3 (fun j : Fin e => c (Fin.castAdd D j)) = 0 := by
      rcases mul_eq_zero.1 hU with h' | h'
      · exact h'
      · exact absurd h' h_delta_nonneg
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j =>
        have := congrArg (fun p => p.coeff j) h_bound_29
        simpa [coeffs_to_poly_coeff_root_height_bounds_3] using this
      | right j =>
        have := congrArg (fun p => p.coeff j) hV
        simpa [coeffs_to_poly_coeff_root_height_bounds_3] using this
    subst hc0 hr0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  rw [Module.finrank_prod, Module.finrank_fin_fun, (Polynomial.degreeLTEquiv K s).finrank_eq,
    Module.finrank_fin_fun] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  unfold Matrix.rank
  omega

end h_section_18

end bounded_height_framework.D
