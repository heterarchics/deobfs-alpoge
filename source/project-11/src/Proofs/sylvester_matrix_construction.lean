import Mathlib

noncomputable section

namespace multivariate_polynomial_homogeneous

open Polynomial Module

section
variable {R : Type} [CommRing R]

def poly_from_vector {n : ℕ} (v : Fin n → R) : R[X] :=
  ∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)

theorem poly_from_vector_coeff {n : ℕ} (v : Fin n → R) (i : ℕ) :
    (poly_from_vector v).coeff i = if h : i < n then v ⟨i, h⟩ else 0 := by
  simp only [poly_from_vector, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · simpa [Fin.ext_iff, eq_comm] using Finset.sum_ite_eq Finset.univ (⟨i, h⟩ : Fin n) v
  · exact Finset.sum_eq_zero fun j _ ↦ by simp only [ite_eq_right_iff]; omega

theorem poly_from_vector_roundtrip {n : ℕ} {p : R[X]} (hp : ∀ i, n ≤ i → p.coeff i = 0) :
    poly_from_vector (fun j : Fin n => p.coeff j) = p := by
  ext i
  rw [poly_from_vector_coeff]
  split_ifs with h
  · rfl
  · exact (hp i (not_lt.1 h)).symm

theorem product_degree_bound_multivariate_polynomial_homogeneous {p q : R[X]} {a b : ℕ} (hp : ∀ i, a ≤ i → p.coeff i = 0)
    (hq : q.natDegree ≤ b) (i : ℕ) (hi : a + b ≤ i) : (p * q).coeff i = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases h : a ≤ x.1
  · rw [hp _ h, zero_mul]
  · rw [coeff_eq_zero_of_natDegree_lt (p := q) (n := x.2) (by omega), mul_zero]

def shifted_monomial_family (e D : ℕ) (δ φ : R[X]) : Fin (e + D) → R[X] :=
  Fin.addCases (fun j : Fin e => X ^ (j : ℕ) * δ) (fun j : Fin D => X ^ (j : ℕ) * φ)

def sylvester_matrix_root_height_bounds_3 (e D : ℕ) (δ φ : R[X]) : Matrix (Fin (e + D)) (Fin (e + D)) R :=
  Matrix.of fun i j => (shifted_monomial_family e D δ φ j).coeff i

theorem sylvester_matrix_construction_commutes_with_ring_map {S : Type} [CommRing S] (f : R →+* S) (e D : ℕ) (δ φ : R[X]) :
    (sylvester_matrix_root_height_bounds_3 e D δ φ).map f = sylvester_matrix_root_height_bounds_3 e D (δ.map f) (φ.map f) := by
  ext i j
  induction j using Fin.addCases <;>
    simp [sylvester_matrix_root_height_bounds_3, shifted_monomial_family, ← coeff_map, Polynomial.map_mul]

theorem linear_combination_of_shifted_monomials_splits (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) :
    ∑ j, c j • shifted_monomial_family e D δ φ j =
      poly_from_vector (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        poly_from_vector (fun j : Fin D => c (Fin.natAdd e j)) * φ := by
  simp only [Fin.sum_univ_add, shifted_monomial_family, Fin.addCases_left, Fin.addCases_right,
    poly_from_vector, Finset.sum_mul, ← C_mul_X_pow_eq_monomial, smul_eq_C_mul, mul_assoc]

theorem mulVec_eq_linear_combination_coeff (e D : ℕ) (δ φ : R[X]) (c : Fin (e + D) → R) (i : Fin (e + D)) :
    (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVec c i = (∑ j, c j • shifted_monomial_family e D δ φ j).coeff i := by
  simp [Matrix.mulVec, dotProduct, sylvester_matrix_root_height_bounds_3, finsetSum_coeff, mul_comm]

theorem column_coeff_vanishes_beyond_degree {e D : ℕ} {δ φ : R[X]} (hδ : δ.natDegree ≤ D)
    (hφ : φ.natDegree ≤ e) (j : Fin (e + D)) {i : ℕ} (hi : e + D ≤ i) :
    (shifted_monomial_family e D δ φ j).coeff i = 0 := by
  induction j using Fin.addCases <;>
  · simp only [shifted_monomial_family, Fin.addCases_left, Fin.addCases_right, coeff_X_pow_mul']
    split_ifs
    exacts [coeff_eq_zero_of_natDegree_lt (by omega), rfl]

private theorem mulVec_eq_zero_iff_linear_combination {e D : ℕ} {δ φ : R[X]}
    (hδ : δ.natDegree ≤ D) (hφ : φ.natDegree ≤ e) (c : Fin (e + D) → R) :
    (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVec c = 0 ↔
      poly_from_vector (fun j : Fin e => c (Fin.castAdd D j)) * δ +
        poly_from_vector (fun j : Fin D => c (Fin.natAdd e j)) * φ = 0 := by
  rw [← linear_combination_of_shifted_monomials_splits]
  refine ⟨fun hc ↦ ?_, fun hc ↦ funext fun i ↦ by simp [mulVec_eq_linear_combination_coeff, hc]⟩
  ext i
  rw [coeff_zero]
  by_cases hi : i < e + D
  · simpa [mulVec_eq_linear_combination_coeff] using congrFun hc ⟨i, hi⟩
  · simp [finsetSum_coeff, column_coeff_vanishes_beyond_degree hδ hφ _ (not_lt.1 hi)]

private theorem coeff_eq_zero_of_degree_lt_multivariate_polynomial_homogeneous {k i : ℕ} {p : R[X]} (hp : p ∈ degreeLT R k)
    (hi : k ≤ i) : p.coeff i = 0 :=
  coeff_eq_zero_of_degree_lt ((mem_degreeLT.1 hp).trans_le (by exact_mod_cast hi))

private def coeff_linear_map_multivariate_polynomial_homogeneous (n : ℕ) : R[X] →ₗ[R] Fin n → R :=
  LinearMap.pi fun j ↦ lcoeff R j

end

section
variable {K : Type} [Field K]

theorem rank_bound_with_common_divisor {e D : ℕ} {δ φ h : K[X]} (hδ : δ.natDegree ≤ D) (h_delta_nonneg : δ ≠ 0)
    (hφ : φ.natDegree ≤ e) (h1 : h ∣ δ) (h2 : h ∣ φ) :
    h.natDegree + (sylvester_matrix_root_height_bounds_3 e D δ φ).rank ≤ e + D := by
  obtain ⟨δ', rfl⟩ := h1
  obtain ⟨φ', rfl⟩ := h2
  have height_bound_with_discriminant_height_and_lattice_definitions : h ≠ 0 := left_ne_zero_of_mul h_delta_nonneg
  have delta_nonneg : δ' ≠ 0 := right_ne_zero_of_mul h_delta_nonneg
  set k := h.natDegree
  have h_degree_eq : k + δ'.natDegree ≤ D := (natDegree_mul height_bound_with_discriminant_height_and_lattice_definitions delta_nonneg).symm.le.trans hδ
  have hu : ∀ w ∈ degreeLT K k, ∀ i, e ≤ i → (w * φ').coeff i = 0 := by
    intro w hw i hi
    rcases eq_or_ne φ' 0 with rfl | h_nat_degree_mul
    · simp
    · have := (natDegree_mul height_bound_with_discriminant_height_and_lattice_definitions h_nat_degree_mul).symm.le.trans hφ
      exact product_degree_bound_multivariate_polynomial_homogeneous (fun _ ↦ coeff_eq_zero_of_degree_lt_multivariate_polynomial_homogeneous hw) le_rfl i (by omega)
  have boolean_component_weight : ∀ w ∈ degreeLT K k, ∀ i, D ≤ i → (w * -δ').coeff i = 0 := fun w hw i hi ↦
    product_degree_bound_multivariate_polynomial_homogeneous (fun _ ↦ coeff_eq_zero_of_degree_lt_multivariate_polynomial_homogeneous hw) (natDegree_neg δ').le i
      (by omega)
  let Ψ : degreeLT K k →ₗ[K] Fin (e + D) → K :=
    LinearMap.pi (Fin.addCases
      (fun j : Fin e ↦ lcoeff K j ∘ₗ LinearMap.mulRight K φ' ∘ₗ (degreeLT K k).subtype)
      (fun j : Fin D ↦ lcoeff K j ∘ₗ LinearMap.mulRight K (-δ') ∘ₗ (degreeLT K k).subtype))
  have existence_of_differentiable_determinant_function :
      LinearMap.range Ψ ≤ LinearMap.ker (sylvester_matrix_root_height_bounds_3 e D (h * δ') (h * φ')).mulVecLin := by
    rintro _ ⟨⟨w, hw⟩, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, mulVec_eq_zero_iff_linear_combination hδ hφ]
    simp only [Ψ, LinearMap.pi_apply, Fin.addCases_left, Fin.addCases_right, LinearMap.comp_apply,
      lcoeff_apply, LinearMap.mulRight_apply, Submodule.subtype_apply]
    rw [poly_from_vector_roundtrip (hu w hw), poly_from_vector_roundtrip (boolean_component_weight w hw)]
    ring
  have hinj : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨w, hw⟩ hw0
    have : w * -δ' = 0 := by
      ext i
      rcases lt_or_ge i D with hi | hi
      · rw [coeff_zero]
        have := congrFun hw0 (Fin.natAdd e ⟨i, hi⟩)
        simpa only [Ψ, LinearMap.pi_apply, Fin.addCases_right, LinearMap.comp_apply, lcoeff_apply,
          LinearMap.mulRight_apply, Submodule.subtype_apply, Pi.zero_apply, mul_neg, coeff_neg,
          neg_eq_zero] using this
      · exact boolean_component_weight w hw i hi
    simpa [delta_nonneg, Subtype.ext_iff] using this
  have hle := (LinearMap.finrank_range_of_inj hinj).symm.trans_le (Submodule.finrank_mono existence_of_differentiable_determinant_function)
  have hrn :=
    LinearMap.finrank_range_add_finrank_ker (sylvester_matrix_root_height_bounds_3 e D (h * δ') (h * φ')).mulVecLin
  rw [(degreeLTEquiv K k).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

theorem rank_lower_bound_with_gcd [DecidableEq K] {e D : ℕ} {δ φ : K[X]} (hδ : δ.natDegree = D)
    (h_delta_nonneg : δ ≠ 0) (hφ : φ.natDegree ≤ e) :
    e + D ≤ (gcd φ δ).natDegree + (sylvester_matrix_root_height_bounds_3 e D δ φ).rank := by
  set g := gcd φ δ
  have hg0 : g ≠ 0 := fun h ↦ h_delta_nonneg ((gcd_eq_zero_iff _ _).1 h).2
  have hcop : IsCoprime (φ / g) (δ / g) := isCoprime_div_gcd_div_gcd h_delta_nonneg
  have h_delta_g_le : g * (δ / g) = δ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right φ δ)
  have hφg : g * (φ / g) = φ := EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left φ δ)
  have delta_nonneg : δ / g ≠ 0 := fun h ↦ h_delta_nonneg (by rw [← h_delta_g_le, h, mul_zero])
  set s := (δ / g).natDegree
  have hgs : g.natDegree + s = D := by rw [← natDegree_mul hg0 delta_nonneg, h_delta_g_le, hδ]
  let Θ :
      LinearMap.ker (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVecLin × degreeLT K s →ₗ[K] Fin D → K :=
    (LinearMap.funLeft K K (Fin.natAdd e) ∘ₗ Submodule.subtype _).coprod
      (coeff_linear_map_multivariate_polynomial_homogeneous D ∘ₗ (degreeLT K s).subtype)
  have hΘ : Function.Injective Θ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨⟨c, hc⟩, ⟨r, hr⟩⟩ hx
    have boolean_component_weight : poly_from_vector (fun j : Fin D => c (Fin.natAdd e j)) = -r := by
      rw [← poly_from_vector_roundtrip (n := D) (p := -r) fun i hi ↦ by
        rw [coeff_neg, coeff_eq_zero_of_degree_lt_multivariate_polynomial_homogeneous hr (by omega), neg_zero]]
      refine congrArg poly_from_vector (funext fun j ↦ ?_)
      simpa [Θ, coeff_linear_map_multivariate_polynomial_homogeneous, eq_neg_iff_add_eq_zero] using congrFun hx j
    have hu := (mulVec_eq_zero_iff_linear_combination hδ.le hφ c).1 hc
    rw [boolean_component_weight] at hu
    set u := poly_from_vector (fun j : Fin e => c (Fin.castAdd D j))
    have hr0 : r = 0 := by
      have hdvd : δ / g ∣ r * (φ / g) := ⟨u, mul_left_cancel₀ hg0 <| by
        linear_combination r * hφg - u * h_delta_g_le - hu⟩
      by_contra kernel_nonzero
      have := natDegree_le_of_dvd (hcop.symm.dvd_of_dvd_mul_right hdvd) kernel_nonzero
      have := (natDegree_lt_iff_degree_lt kernel_nonzero).2 (mem_degreeLT.1 hr)
      omega
    subst hr0
    have hu0 : u = 0 := by simpa [h_delta_nonneg] using hu
    have hc0 : c = 0 := by
      funext j
      induction j using Fin.addCases with
      | left j => simpa [u, poly_from_vector_coeff] using congrArg (coeff · j) hu0
      | right j => simpa [poly_from_vector_coeff] using congrArg (coeff · j) boolean_component_weight
    subst hc0
    rfl
  have hle := LinearMap.finrank_le_finrank_of_injective hΘ
  have hrn := LinearMap.finrank_range_add_finrank_ker (sylvester_matrix_root_height_bounds_3 e D δ φ).mulVecLin
  rw [finrank_prod, finrank_fin_fun, (degreeLTEquiv K s).finrank_eq, finrank_fin_fun] at hle
  rw [finrank_fin_fun] at hrn
  rw [Matrix.rank]
  omega

end

end multivariate_polynomial_homogeneous
