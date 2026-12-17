module
public import Proofs.adjoin_integral_degree
public import Proofs.transcendence_adjoin_rank

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

section section_name_54

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

private def bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds (N n : ℕ) (a : Fin N × Fin n → R) : R[X][Y] :=
  ∑ j : Fin n, C (∑ i : Fin N, C (a (i, j)) * X ^ (i : ℕ)) * Y ^ (j : ℕ)

private theorem aeval_bivariate_poly_linear_recurrence_and_polynomial_bounds (x y : A) (N n : ℕ) (a : Fin N × Fin n → R) :
    aevalAeval x y (bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds N n a) =
      ∑ p, algebraMap R A (a p) * (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  simp [bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc]

private theorem bivariate_poly_map_ring_hom (f : R →+* S) (N n : ℕ) (a : Fin N × Fin n → R) :
    (bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds N n a).map (mapRingHom f) = bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds N n (f ∘ a) := by
  simp [bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds, Polynomial.map_sum]

private theorem bivariate_poly_degree_bound_linear_recurrence_and_polynomial_bounds (N n : ℕ) (a : Fin N × Fin n → R) :
    (bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds N n a).degree < n :=
  degree_sum_fin_lt _

private theorem poly_reconstruction_from_coeffs {T : Type} [CommRing T] {r : T[X]} {m : ℕ}
    (h : r.degree < m) :
    ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
  (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)

private theorem bivariate_poly_decomposition_linear_recurrence_and_polynomial_bounds_3 (q : R[X][Y]) {n : ℕ} (hq : q.degree < n) :
    ∃ N, q = bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds N n fun p => (q.coeff p.2).coeff p.1 := by
  refine ⟨q.support.sup (fun j => (q.coeff j).natDegree) + 1, ?_⟩
  have hN (j : ℕ) :
      (q.coeff j).degree < ((q.support.sup fun j => (q.coeff j).natDegree) + 1 : ℕ) := by
    by_cases hj : q.coeff j = 0
    · simp [hj]
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le ?_))
      exact Finset.le_sup (f := fun j => (q.coeff j).natDegree) (mem_support_iff.2 hj)
  calc q = ∑ j : Fin n, C (q.coeff j) * Y ^ (j : ℕ) := (poly_reconstruction_from_coeffs hq).symm
    _ = _ := by simp only [bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds, poly_reconstruction_from_coeffs (hN _)]

end section_name_54

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] {x y : K} {G : k[X][Y]}

theorem transcendental_pair_structure.coeffs_in_range_implies_lift
    (h : transcendental_pair_structure (algebraMap K L x) (algebraMap K L y) G) {q : k[X][Y]}
    (hq : q.degree < G.natDegree) {w : K}
    (hw : aevalAeval (algebraMap K L x) (algebraMap K L y) q = algebraMap K L w) :
    ∃ q₀ : F[X][Y], q₀.map (mapRingHom (algebraMap F k)) = q ∧ aevalAeval x y q₀ = w := by
  obtain ⟨N, h_rat_between⟩ := bivariate_poly_decomposition_linear_recurrence_and_polynomial_bounds_3 q hq
  let m : Fin N × Fin G.natDegree → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  let u : Option (Fin N × Fin G.natDegree) → K := fun o => o.elim w m
  let c : Option (Fin N × Fin G.natDegree) → k :=
    fun o => o.elim (-1) fun p => (q.coeff p.2).coeff p.1
  have boolean_component_weight : aevalAeval (algebraMap K L x) (algebraMap K L y) q =
      ∑ p : Fin N × Fin G.natDegree, algebraMap k L ((q.coeff p.2).coeff p.1) *
        (algebraMap K L x ^ (p.1 : ℕ) * algebraMap K L y ^ (p.2 : ℕ)) := by
    conv_lhs => rw [h_rat_between]
    rw [aeval_bivariate_poly_linear_recurrence_and_polynomial_bounds]
  have hc : ∑ i, c i • algebraMap K L (u i) = 0 := by
    rw [Fintype.sum_option]
    simp only [c, u, m, Option.elim, map_mul, map_pow, Algebra.smul_def]
    rw [← boolean_component_weight, hw, map_neg, map_one, neg_one_mul, neg_add_cancel]
  have hmem := coeff_in_span_of_linear_relation (F := F) (k := k) (L := L) u hc
  obtain ⟨a, ha, ha0⟩ :
      ∃ a : Option (Fin N × Fin G.natDegree) → F, ∑ i, a i • u i = 0 ∧ a none ≠ 0 := by
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    have hle : Submodule.span k
        ((fun (a : Option (Fin N × Fin G.natDegree) → F) i => algebraMap F k (a i)) ''
          {a | ∑ i, a i • u i = 0}) ≤
        LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k) none) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp [kernel_nonzero a ha]
    simpa [c] using hle hmem
  set b : Fin N × Fin G.natDegree → F := fun p => -(a none)⁻¹ * a (some p)
  have hw₀ : aevalAeval x y (bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds N G.natDegree b) = w := by
    rw [Fintype.sum_option] at ha
    have hA : algebraMap F K (a none) ≠ 0 := by simpa using ha0
    simp only [u, m, Option.elim, Algebra.smul_def] at ha
    simp only [aeval_bivariate_poly_linear_recurrence_and_polynomial_bounds, b, map_mul, map_neg, map_inv₀, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right ha]
    field_simp
  refine ⟨bivariate_poly_from_matrix_linear_recurrence_and_polynomial_bounds N G.natDegree b, sub_eq_zero.1 (h.power_basis_linear_independence ?_ ?_), hw₀⟩
  · rw [bivariate_poly_map_ring_hom]
    exact (degree_sub_le _ _).trans_lt (max_lt (bivariate_poly_degree_bound_linear_recurrence_and_polynomial_bounds _ _ _) hq)
  · rw [map_sub, bivariate_poly_map_ring_hom, aeval_bivariate_poly_linear_recurrence_and_polynomial_bounds, hw, ← hw₀, aeval_bivariate_poly_linear_recurrence_and_polynomial_bounds]
    simp [map_sum, ← IsScalarTower.algebraMap_apply]

theorem transcendental_pair_structure.reduce_to_single_pivot [Algebra.IsAlgebraic F k]
    (h : transcendental_pair_structure (algebraMap K L x) (algebraMap K L y) G) :
    ∃ G₀ : F[X][Y], G₀.map (mapRingHom (algebraMap F k)) = G ∧ transcendental_pair_structure x y G₀ := by
  have total_coeff_degree : (G - Y ^ G.natDegree).degree < (G.natDegree : WithBot ℕ) := by
    have hG := h.monic
    rw [← degree_eq_natDegree hG.ne_zero]
    exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]) hG.ne_zero
      (by rw [hG.leadingCoeff, leadingCoeff_X_pow])
  obtain ⟨q₀, is_unit_preserved_under_ring_map, hq₀⟩ :=
    h.coeffs_in_range_implies_lift (F := F) (q := G - Y ^ G.natDegree) total_coeff_degree (w := -y ^ G.natDegree)
    (by rw [map_sub, h.aeval_eq_zero]; simp)
  have hinj : Function.Injective (mapRingHom (algebraMap F k)) :=
    Polynomial.map_injective _ (algebraMap F k).injective
  have hG₀ : (q₀ + Y ^ G.natDegree).map (mapRingHom (algebraMap F k)) = G := by
    simp [Polynomial.map_add, is_unit_preserved_under_ring_map]
  have hx := (transcendental_algebraMap_iff_2 (F := F) k L).1 h.transcendental
  refine ⟨_, hG₀, ⟨hx, ?_, ?_, ?_, ?_⟩⟩
  · apply hinj
    rw [← leadingCoeff_map_of_injective hinj, hG₀, h.monic.leadingCoeff, map_one]
  · rw [map_add, hq₀]
    simp
  · apply adjoin_top_of_adjoin_image_top (k := k) (L := L)
    rw [Set.image_pair]
    exact h.adjoin_conjugate_ranges_is_top
  · rw [← natDegree_map_eq_of_injective hinj, hG₀, h.natDegree_eq,
      finrank_adjoin_transcendental_eq k L hx]

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
