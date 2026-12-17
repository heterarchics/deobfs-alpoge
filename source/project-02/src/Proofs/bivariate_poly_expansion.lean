module
public import Proofs.valuation_approximation_lift_2
public import Proofs.localized_ring_evaluation
public import Proofs.poly_degree_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open NumberField diophantine_approximation_height_bounds Polynomial valuation_derivation_degree.V char_p_frobenius_coefficients
open scoped Polynomial.Bivariate

section Triangle

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

def monomial_pair_value (D n : ℕ) (u v : A) (t : Fin (D + 1) × Fin n) : A :=
  if (t.1 : ℕ) + t.2 ≤ D then u ^ (t.1 : ℕ) * v ^ (t.2 : ℕ) else 0

def bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : R[X][Y] :=
  ∑ t, if (t.1 : ℕ) + t.2 ≤ D then C (C (c t) * X ^ (t.1 : ℕ)) * Y ^ (t.2 : ℕ) else 0

theorem aeval_of_basis_expansion (u v : A) (D n : ℕ) (c : Fin (D + 1) × Fin n → R) :
    aevalAeval u v (bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds D n c) = ∑ t, c t • monomial_pair_value D n u v t := by
  simp only [bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds, monomial_pair_value, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  split_ifs <;> simp [Algebra.smul_def, mul_assoc]

theorem degree_bound_of (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : (bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds D n c).degree < n := by
  rw [← mem_degreeLT]
  refine Submodule.sum_mem _ fun t _ => ?_
  split_ifs
  · rw [mem_degreeLT]
    exact (degree_C_mul_X_pow_le _ _).trans_lt (by exact_mod_cast t.2.2)
  · exact Submodule.zero_mem _

theorem of_linear_recurrence_and_polynomial_bounds (D n : ℕ) (c : Fin (D + 1) × Fin n → R) : poly_degree_le D (bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds D n c) := by
  refine poly_degree_le.growth_bound_finset_sum _ fun t _ => ?_
  split_ifs with ht
  · refine ((C_degree_bound (natDegree_C_mul_X_pow_le _ _)).mul (Y_degree_one.pow _)).mono ?_
    omega
  · intro i j hij
    simp at hij

theorem coeff_decomposition_of {D n : ℕ} {q : R[X][Y]} (hq : q.degree < n) (hD : poly_degree_le D q) :
    q = bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds D n fun t => (q.coeff t.2).coeff t.1 := by
  have hsum {T : Type} [CommRing T] {r : T[X]} {m : ℕ} (h : r.degree < m) :
      ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
    (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)
  have hc (j : ℕ) : ((q.coeff j)).degree < (D + 1 : ℕ) :=
    degree_le_natDegree.trans_lt <| by
      have := hD.coeff_natDegree_bound_linear_recurrence_and_polynomial_bounds j
      exact_mod_cast (show (q.coeff j).natDegree < D + 1 by omega)
  conv_lhs => rw [← hsum hq]
  simp only [bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← hsum (hc j)]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h
  · rfl
  · have : (q.coeff j).coeff i = 0 := by
      by_contra h0
      exact h (hD _ _ h0)
    simp [this]

end Triangle

theorem span_mul_right_eq_map {F K : Type} [Field F] [Field K] [Algebra F K] {ι : Type} (w : ι → K) (c : K) :
    Submodule.span F (Set.range fun a => w a * c) =
      (Submodule.span F (Set.range w)).map (LinearMap.mulRight F c) := by
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

namespace geometric_setup_linear_recurrence_and_polynomial_bounds

variable {g d : ℕ} {X : geometric_setup_linear_recurrence_and_polynomial_bounds g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

abbrev index_type_g_k (g k : ℕ) : Type :=
  (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8)) ⊕ (Fin (k * (8 * g - 8) ^ 2 + 1) × Fin (8 * g - 8))

def elem_construction (e : α → X.K) (la la' : Fin 3 → α → Fin (c + 1)) (G G' : X.F[X][Y]) (k : ℕ) : index_type_g_k g k → X.K :=
  Sum.elim
    (fun t => monomial_pair_value _ _ (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) t /
      aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (derivative G) ^ (k * (8 * g - 8)))
    fun t => -(monomial_pair_value _ _ (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) t *
      (dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) / dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) ^ k /
      aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (derivative G') ^ (k * (8 * g - 8)))

theorem span_eq_2 (hg : 2 ≤ g) (h : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la G) (h' : X.good_polynomial_condition_diophantine_approximation_bounds_5 e la' G')
    (hcov : X.ratio_set_condition e la la' G G') {k : ℕ} (hk : 0 < k) {ι : Type}
    (z : ι → index_type_g_k g k → X.F)
    (hz : ∀ c, ∑ i, c i • elem_construction e la la' G G' k i = 0 ↔ c ∈ Submodule.span X.F (Set.range z)) :
    Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • elem_construction e la la' G G' k (Sum.inl t)) *
      dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ^ k) = X.core_K_indexed k := by
  obtain ⟨-, hY, hD⟩ := h.map_ne_zero_2
  obtain ⟨-, hY', hD'⟩ := h'.map_ne_zero_2
  let Φ : (index_type_g_k g k → X.F) →ₗ[X.F] X.K := ∑ t, (LinearMap.proj (R := X.F) (φ := fun _ => X.F)
    (Sum.inl t : index_type_g_k g k)).smulRight
    (elem_construction e la la' G G' k (Sum.inl t) * dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ^ k)
  have hΦ : ∀ c, Φ c = (∑ t, c (Sum.inl t) • elem_construction e la la' G G' k (Sum.inl t)) *
      dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ^ k := fun c => by
    simp [Φ, Finset.sum_mul]
  have hinr : ∀ c : index_type_g_k g k → X.F, ∑ t, c (Sum.inr t) • elem_construction e la la' G G' k (Sum.inr t) =
      -((∑ t, c (Sum.inr t) • monomial_pair_value _ _ (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) t) *
        (dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) / dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) ^ k /
        aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (derivative G') ^ (k * (8 * g - 8))) :=
    fun c => by
      simp only [elem_construction, Sum.elim_inr, smul_neg, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_mul,
        smul_div_assoc, smul_mul_assoc]
  have hrel : ∀ c : index_type_g_k g k → X.F, ∑ i, c i • elem_construction e la la' G G' k i = 0 ↔
      ∑ t, c (Sum.inl t) • elem_construction e la la' G G' k (Sum.inl t) =
      (∑ t, c (Sum.inr t) • monomial_pair_value _ _ (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) t) *
        (dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) / dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la))) ^ k /
        aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (derivative G') ^ (k * (8 * g - 8)) :=
    fun c => by rw [Fintype.sum_sum_type, hinr, ← sub_eq_add_neg, sub_eq_zero]
  have hinl : ∀ c : index_type_g_k g k → X.F, ∑ t, c (Sum.inl t) • elem_construction e la la' G G' k (Sum.inl t) =
      aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds _ _ fun t => c (Sum.inl t)) /
        aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (derivative G) ^ (k * (8 * g - 8)) :=
    fun c => by
      simp only [elem_construction, Sum.elim_inl, aeval_of_basis_expansion, Finset.sum_div, smul_div_assoc]
  have hA : ∀ c, X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) G k (Φ c)
      (bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds _ _ fun t => c (Sum.inl t)) := fun c =>
    ⟨degree_bound_of _ _ _, of_linear_recurrence_and_polynomial_bounds _ _ _, by rw [hΦ, hinl]; field_simp⟩
  have hB : ∀ c, ∑ i, c i • elem_construction e la la' G G' k i = 0 →
      X.auxiliary_polynomial_structure_diophantine_approximation_bounds_5 (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) G' k (Φ c)
        (bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds _ _ fun t => c (Sum.inr t)) := fun c hc =>
    ⟨degree_bound_of _ _ _, of_linear_recurrence_and_polynomial_bounds _ _ _, by
      rw [hΦ, (hrel c).1 hc, aeval_of_basis_expansion]
      simp only [div_pow]
      field_simp⟩
  have h_deformation : Submodule.span X.F (Set.range fun a => (∑ t, z a (Sum.inl t) • elem_construction e la la' G G' k (Sum.inl t)) *
      dual_derivation X.F X.x (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) ^ k) = (Submodule.span X.F (Set.range z)).map Φ := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext a
    exact (hΦ (z a)).symm
  rw [h_deformation]
  refine le_antisymm ?_ fun s hs => ?_
  · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    exact approximation_set_membership h h' hcov (hA (z a)) (hB (z a) ((hz _).2 (Submodule.subset_span ⟨a, rfl⟩)))
  obtain ⟨N, hN⟩ := h.existence_of_approximation_bound_diophantine_approximation_bounds_5 hg hk hs
  obtain ⟨N', hN'⟩ := h'.existence_of_approximation_bound_diophantine_approximation_bounds_5 hg hk hs
  let c : index_type_g_k g k → X.F := Sum.elim (fun t => (N.coeff t.2).coeff t.1) fun t => (N'.coeff t.2).coeff t.1
  have e1 : aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (bivariate_polynomial_from_coefficients_linear_recurrence_and_polynomial_bounds _ _ fun t => c (Sum.inl t)) =
      aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la)) N := by
    rw [coeff_decomposition_of (q := N) hN.degree_lt hN.good_polynomial_divisibility]
    rfl
  have e2 : ∑ t, c (Sum.inr t) • monomial_pair_value _ _ (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) t =
      aevalAeval (ratio_first_second (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) (ratio_first_third (triple_weighted_sum_linear_recurrence_and_polynomial_bounds e la')) N' := by
    rw [coeff_decomposition_of (q := N') hN'.degree_lt hN'.good_polynomial_divisibility, aeval_of_basis_expansion]
    rfl
  have n1 := eq_div_of_mul_eq (pow_ne_zero _ hD) hN.eq
  have shift_two_2 := eq_div_of_mul_eq (pow_ne_zero _ hD') hN'.eq
  refine ⟨c, (hz c).1 ((hrel c).2 ?_), ?_⟩
  · rw [hinl, e1, e2, n1, shift_two_2]
    simp only [div_pow]
    field_simp
  · rw [hΦ, hinl, e1, n1]
    field_simp

end geometric_setup_linear_recurrence_and_polynomial_bounds

namespace localized_ring_of_ratios

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}

theorem weighted_sum_in_module {ι : Type} [Fintype ι] (c : ι → bounded_subring_linear_recurrence_and_polynomial_bounds F H) {w : ι → ∀ o, K o}
    (hw : ∀ i, w i ∈ localized_ring_of_ratios F H x y) :
    (fun o => ∑ i, (c i).1 o • w i o) ∈ localized_ring_of_ratios F H x y := by
  convert sum_mem fun i (_ : i ∈ Finset.univ) => scalar_closure_of_R (c i) (hw i) using 1
  funext o
  simp [Finset.sum_apply]

end localized_ring_of_ratios

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
