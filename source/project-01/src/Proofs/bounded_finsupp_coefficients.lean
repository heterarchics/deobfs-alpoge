module
public import Proofs.bounded_kernel_lift_degree
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.bounded_integral_presentation.bounded_coefficient_extraction
open MvPolynomial bounded_height_framework_2.V.primcodable_structure Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def bounded_finsupp_set (σ : Type) [Fintype σ] [DecidableEq σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (k + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_bounded_finsupp_iff {k : ℕ} {s : σ →₀ ℕ} : s ∈ bounded_finsupp_set σ k ↔ ∀ i, s i ≤ k := by
  rw [bounded_finsupp_set, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

theorem card_bounded_finsupp_set (k : ℕ) : (bounded_finsupp_set σ k).card = (k + 1) ^ Fintype.card σ := by
  simp [bounded_finsupp_set]

theorem support_in_bounded_finsupp {R : Type} [CommSemiring R] {p : MvPolynomial σ R} {k : ℕ}
    (hp : p.totalDegree ≤ k) {s : σ →₀ ℕ} (hs : s ∈ p.support) : s ∈ bounded_finsupp_set σ k :=
  mem_bounded_finsupp_iff.mpr fun i => ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p
      i)).trans hp

def mv_polynomial_matrix_coefficient_extraction {μ ι : Type} (A : Matrix μ ι (MvPolynomial σ ℤ)) (k k' : ℕ) :
    Matrix (μ × bounded_finsupp_set σ k') (ι × bounded_finsupp_set σ k) ℤ :=
  fun p q => (A p.1 q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff p.2

def mv_to_poly_equiv {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × bounded_finsupp_set σ k → Λ) : ι → MvPolynomial σ Λ :=
  fun i => ∑ s : bounded_finsupp_set σ k, monomial (s : σ →₀ ℕ) (c (i, s))

def coeff_matrix_extract {Λ ι : Type} [CommRing Λ] (k : ℕ) (x : ι → MvPolynomial σ Λ) : ι × bounded_finsupp_set σ k → Λ
    :=
  fun p => (x p.1).coeff p.2

theorem reconstruct_from_extracted_coeffs {Λ ι : Type} [CommRing Λ] {k : ℕ} {x : ι → MvPolynomial σ Λ}
    (hx : ∀ i, (x i).totalDegree ≤ k) : mv_to_poly_equiv k (coeff_matrix_extract k x) = x := by
  funext i
  calc mv_to_poly_equiv k (coeff_matrix_extract k x) i = ∑ s ∈ bounded_finsupp_set σ k, monomial s ((x i).coeff s) :=
        Finset.sum_coe_sort (bounded_finsupp_set σ k) fun s => monomial s ((x i).coeff s)
    _ = ∑ s ∈ (x i).support, monomial s ((x i).coeff s) :=
        (Finset.sum_subset (fun s hs => support_in_bounded_finsupp (hx i) hs)
          fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = x i := (as_sum (x i)).symm

theorem reconstruct_is_linear {Λ ι κ : Type} [CommRing Λ] [Fintype κ] (k : ℕ) (a : κ → Λ)
    (w : κ → ι × bounded_finsupp_set σ k → Λ) :
    mv_to_poly_equiv k (∑ j, a j • w j) = ∑ j, (C (a j) : MvPolynomial σ Λ) • mv_to_poly_equiv k (w j) := by
  funext i
  simp only [mv_to_poly_equiv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum,
      C_mul_monomial]
  exact Finset.sum_comm

theorem reconstruct_commutes_with_ring_map {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × bounded_finsupp_set σ k → ℤ) (i : ι) :
    int_to_ring_map Λ (mv_to_poly_equiv k c i) = mv_to_poly_equiv k (fun q => (c q : Λ)) i := by
  simp [mv_to_poly_equiv, int_to_ring_map, map_monomial]

theorem coeff_of_matrix_vector_product {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k : ℕ) (c : ι × bounded_finsupp_set σ k → Λ) (m : μ) (t : σ →₀ ℕ) :
    ((A.map (int_to_ring_map Λ) *ᵥ mv_to_poly_equiv k c) m).coeff t =
      ∑ q : ι × bounded_finsupp_set σ k, ((A m q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff t : Λ) * c q := by
  simp only [mulVec, dotProduct, Matrix.map_apply, mv_to_poly_equiv, Finset.mul_sum, coeff_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_monomial', coeff_mul_monomial']
  split_ifs <;> simp [int_to_ring_map, coeff_map]

theorem coeff_matrix_vector_product_equals_int_matrix {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k k' : ℕ) (c : ι × bounded_finsupp_set σ k → Λ) (m : μ) (t : bounded_finsupp_set σ k') :
    ((mv_polynomial_matrix_coefficient_extraction A k k').map (Int.cast : ℤ → Λ) *ᵥ c) (m, t) = ((A.map (int_to_ring_map Λ) *ᵥ mv_to_poly_equiv k c)
        m).coeff t := by
  rw [coeff_of_matrix_vector_product]
  rfl

theorem product_coeff_vanishes_beyond_degree {p : MvPolynomial σ ℤ} {g k : ℕ} (hp : p.totalDegree ≤ g) {s : σ →₀
    ℕ}
    (hs : s ∈ bounded_finsupp_set σ k) {t : σ →₀ ℕ} (ht : t ∉ bounded_finsupp_set σ (k + g)) : (p * monomial s
        1).coeff t = 0 := by
  rw [coeff_mul_monomial']
  split_ifs with hst
  · rw [mul_one]
    by_contra h
    apply ht
    rw [mem_bounded_finsupp_iff]
    intro i
    have h1 := mem_bounded_finsupp_iff.mp (support_in_bounded_finsupp hp (mem_support_iff.mpr h)) i
    have h2 := mem_bounded_finsupp_iff.mp hs i
    have h3 := Finsupp.le_def.1 hst i
    rw [Finsupp.tsub_apply] at h1
    omega
  · rfl

theorem int_matrix_zero_implies_poly_matrix_zero {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι (MvPolynomial
    σ ℤ)}
    {g k : ℕ} (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × bounded_finsupp_set σ k → Λ}
    (hc : (mv_polynomial_matrix_coefficient_extraction A k (k + g)).map (Int.cast : ℤ → Λ) *ᵥ c = 0) : A.map (int_to_ring_map Λ) *ᵥ mv_to_poly_equiv k
        c = 0 := by
  funext m
  refine MvPolynomial.ext _ _ fun t => ?_
  rw [Pi.zero_apply]
  by_cases ht : t ∈ bounded_finsupp_set σ (k + g)
  · have := congrFun hc (m, ⟨t, ht⟩)
    rw [coeff_matrix_vector_product_equals_int_matrix] at this
    simpa using this
  · rw [coeff_of_matrix_vector_product, Finset.sum_eq_zero fun q _ => by
      rw [product_coeff_vanishes_beyond_degree (hA m q.1) q.2.2 ht, Int.cast_zero, zero_mul]]
    simp

omit [Fintype σ] [DecidableEq σ] in
theorem eval_hom_int_is_id (p : MvPolynomial σ ℤ) : int_to_ring_map ℤ p = p := by
  simp [int_to_ring_map, MvPolynomial.map_id]

theorem matrix_vector_kernel_transfer {μ ι : Type} [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k
    : ℕ}
    (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × bounded_finsupp_set σ k → ℤ} (hc : mv_polynomial_matrix_coefficient_extraction A k (k +
        g) *ᵥ c = 0) :
    A *ᵥ mv_to_poly_equiv k c = 0 := by
  have hT : (mv_polynomial_matrix_coefficient_extraction A k (k + g)).map (Int.cast : ℤ → ℤ) = mv_polynomial_matrix_coefficient_extraction A k (k + g) :=
    Matrix.ext fun _ _ => Int.cast_id
  have h := int_matrix_zero_implies_poly_matrix_zero (Λ := ℤ) hA (c := c) (by rw [hT]; exact hc)
  have hA' : A.map (int_to_ring_map ℤ) = A := Matrix.ext fun m i => eval_hom_int_is_id (A m i)
  rwa [hA'] at h

theorem matrix_kernel_ring_map {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι
    (MvPolynomial σ ℤ)}
    {k : ℕ} {x : ι → MvPolynomial σ Λ} (hx : ∀ i, (x i).totalDegree ≤ k) (hAx : A.map (int_to_ring_map Λ) *ᵥ
        x = 0)
    (k' : ℕ) : (mv_polynomial_matrix_coefficient_extraction A k k').map (Int.cast : ℤ → Λ) *ᵥ coeff_matrix_extract k x = 0 := by
  funext p
  obtain ⟨m, t⟩ := p
  rw [coeff_matrix_vector_product_equals_int_matrix, reconstruct_from_extracted_coeffs hx, hAx]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem coeff_natAbs_bounded {g : ℕ} {p : MvPolynomial σ ℤ} (hp : bounded_height_number_field_conditions g p) (u : σ →₀ ℕ) :
    (p.coeff u).natAbs ≤ 2 ^ g := by
  by_cases hu : u ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun a _ => Nat.zero_le _)
      hu).trans hp.2
  · rw [notMem_support_iff.mp hu]; simp

theorem matrix_entry_abs_bounded {μ ι : Type} {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k k' : ℕ}
    (hA : ∀ m i, bounded_height_number_field_conditions g (A m i)) (p : μ × bounded_finsupp_set σ k') (q : ι × bounded_finsupp_set σ k) :
    |mv_polynomial_matrix_coefficient_extraction A k k' p q| ≤ 2 ^ g := by
  simp only [mv_polynomial_matrix_coefficient_extraction, coeff_mul_monomial']
  split_ifs
  · rw [mul_one, Int.abs_eq_natAbs]
    exact_mod_cast coeff_natAbs_bounded (hA _ _) _
  · simp

theorem lifted_poly_height_bound_bounded_coefficient_extraction {ι : Type} {k K : ℕ} (c : ι × bounded_finsupp_set σ k → ℤ) (hc : ∀ q, (c q).natAbs ≤
    2 ^ K) (i : ι) :
    bounded_height_number_field_conditions (K + Fintype.card σ * k + (k + 1) ^ Fintype.card σ) (mv_to_poly_equiv k c i) := by
  have h_nat_degree_bound_3 : ∀ s : bounded_finsupp_set σ k, bounded_height_number_field_conditions (K + Fintype.card σ * k) (monomial (s : σ →₀ ℕ) (c (i,
      s))) := by
    intro s
    rw [monomial_eq, Finsupp.prod]
    have hC : bounded_height_number_field_conditions K (C (c (i, s)) : MvPolynomial σ ℤ) := (bounded_poly_closure_properties_holds σ σ K K 0 0).2.2.2.1 _
        (hc _)
    have hX : ∀ j ∈ (s : σ →₀ ℕ).support, bounded_height_number_field_conditions k ((X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) :=
        by
      intro j _
      have h1 := (bounded_poly_closure_properties_holds σ σ 1 1 (X j) 0).2.2.2.2.2.2.2.1 ((bounded_poly_closure_properties_holds σ σ 1 1 0 0).2.2.1 j)
        ((s : σ →₀ ℕ) j)
      rw [mul_one] at h1
      exact (bounded_poly_closure_properties_holds σ σ _ _ _ 0).1 (mem_bounded_finsupp_iff.mp s.2 j) h1
    have hP := ((bounded_poly_closure_properties_holds σ σ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (s : σ →₀ ℕ).support
      (fun j => (X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) hX).2
    have hP' : bounded_height_number_field_conditions (Fintype.card σ * k) (∏ j ∈ (s : σ →₀ ℕ).support, (X j : MvPolynomial σ ℤ) ^
        (s : σ →₀ ℕ) j) :=
      (bounded_poly_closure_properties_holds σ σ _ _ _ 0).1 (Nat.mul_le_mul_right k (Finset.card_le_univ _)) hP
    exact (bounded_poly_closure_properties_holds σ σ K _ _ _).2.2.2.2.2.2.1 hC hP'
  have hsum := ((bounded_poly_closure_properties_holds σ (bounded_finsupp_set σ k) (K + Fintype.card σ * k) 0 0
      0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ (fun s : bounded_finsupp_set σ k => monomial (s : σ →₀ ℕ) (c (i, s))) fun s _ => h_nat_degree_bound_3 s).1
  rw [Finset.card_univ, Fintype.card_coe, card_bounded_finsupp_set] at hsum
  exact hsum

end bounded_height_framework_2.bounded_integral_presentation.bounded_coefficient_extraction
