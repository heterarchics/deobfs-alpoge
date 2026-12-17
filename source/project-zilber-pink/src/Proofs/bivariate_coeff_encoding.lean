import Proofs.bivariate_wronskian_bounds

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section Ring
variable {R : Type} [CommRing R]

lemma coeff_add_root_height_bounds_3 (P Q : R[X][X]) (e : ℕ × ℕ) : coeff_pair_root_height_bounds_3 (P + Q) e = coeff_pair_root_height_bounds_3 P e + coeff_pair_root_height_bounds_3 Q e := by
  simp [coeff_pair_root_height_bounds_3]

lemma coeff_neg_root_height_bounds_3 (P : R[X][X]) (e : ℕ × ℕ) : coeff_pair_root_height_bounds_3 (-P) e = -coeff_pair_root_height_bounds_3 P e := by
  simp [coeff_pair_root_height_bounds_3]

lemma coeff_zero_root_height_bounds_3 (e : ℕ × ℕ) : coeff_pair_root_height_bounds_3 (0 : R[X][X]) e = 0 := by
  simp [coeff_pair_root_height_bounds_3]

lemma coeff_finset_sum_root_height_bounds_3 {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (∑ i ∈ s, f i) e = ∑ i ∈ s, coeff_pair_root_height_bounds_3 (f i) e := by
  simp [coeff_pair_root_height_bounds_3]

lemma coeff_const_mul (c : R) (P : R[X][X]) (e : ℕ × ℕ) : coeff_pair_root_height_bounds_3 (C (C c) * P) e = c * coeff_pair_root_height_bounds_3 P e := by
  simp [coeff_pair_root_height_bounds_3, coeff_C_mul]

lemma coeff_monomial_2 (e f : ℕ × ℕ) : coeff_pair_root_height_bounds_3 (monomial_pair_root_height_bounds_3 e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e1, e2⟩ := e
  obtain ⟨f1, f2⟩ := f
  simp only [coeff_pair_root_height_bounds_3, monomial_pair_root_height_bounds_3, coeff_monomial, Prod.mk.injEq]
  by_cases h1 : e1 = f1 <;> by_cases h2 : e2 = f2 <;> simp [h1, h2, coeff_monomial]

lemma pair_encoding_injective_root_height_bounds_3 (A T : ℕ) : Function.Injective (index_pair_decode A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [index_pair_decode, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

private lemma components_bounded (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : (index_pair_decode A T k).1 ≤ A ∧ (index_pair_decode A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2, Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

lemma pair_encoding_surjective {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) : ∃ k, index_pair_decode A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩), by simp [index_pair_decode]⟩

def interp_bounded_poly (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * monomial_pair_root_height_bounds_3 (index_pair_decode A T k)

lemma interp_bounded_poly_coeff (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (interp_bounded_poly A T v) e = ∑ k, if index_pair_decode A T k = e then v k else 0 := by
  simp only [interp_bounded_poly, coeff_finset_sum_root_height_bounds_3, coeff_const_mul, coeff_monomial_2, mul_ite, mul_one, mul_zero]

lemma interp_bounded_poly_coeff_at (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (k : Fin ((A + 1) * (T + 1))) :
    coeff_pair_root_height_bounds_3 (interp_bounded_poly A T v) (index_pair_decode A T k) = v k := by
  rw [interp_bounded_poly_coeff, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(pair_encoding_injective_root_height_bounds_3 A T).ne hl]
  · simp

lemma interp_bounded_poly_out_of_range {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : coeff_pair_root_height_bounds_3 (interp_bounded_poly A T v) e = 0 := by
  rw [interp_bounded_poly_coeff]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  rw [← hk]
  exact components_bounded A T k

lemma degree_bound_iff_coeff_support {A T : ℕ} {P : R[X][X]} :
    degree_bound_root_height_bounds_3 A T P ↔ ∀ e : ℕ × ℕ, coeff_pair_root_height_bounds_3 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h1, h2⟩ e he
    refine ⟨?_, ?_⟩
    · by_contra h
      exact he (by simp [coeff_pair_root_height_bounds_3, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h1 (not_le.mp h))])
    · by_contra h
      exact he (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (h2 e.1) (not_le.mp h)))
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      rw [coeff_zero]
      by_contra hc
      exact absurd (h (i, j) hc).1 (not_le.mpr hi)
    · by_contra hc
      exact absurd (h (i, j) hc).2 (not_le.mpr hj)

lemma exists_coefficient_extraction (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : degree_bound_root_height_bounds_3 A T (interp_bounded_poly A T v) :=
  degree_bound_iff_coeff_support.mpr fun _ he => by_contra fun h => he (interp_bounded_poly_out_of_range v h)

lemma coeff_extraction_roundtrip {A T : ℕ} {P : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P) :
    interp_bounded_poly A T (fun k => coeff_pair_root_height_bounds_3 P (index_pair_decode A T k)) = P := by
  ext i j
  change coeff_pair_root_height_bounds_3 _ (i, j) = coeff_pair_root_height_bounds_3 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := pair_encoding_surjective (e := (i, j)) h.1 h.2
    rw [← hk, interp_bounded_poly_coeff_at]
  · rw [interp_bounded_poly_out_of_range _ h]
    by_contra hc
    exact h (degree_bound_iff_coeff_support.mp hP (i, j) (Ne.symm hc))

lemma coeff_extraction_injective_root_height_bounds_3 {A T : ℕ} {P : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P)
    (h : ∀ k, coeff_pair_root_height_bounds_3 P (index_pair_decode A T k) = 0) : P = 0 := by
  rw [← coeff_extraction_roundtrip hP]
  simp [h, interp_bounded_poly]

private lemma degree_bound_root_height_bounds_3.mono {A T A' T' : ℕ} {P : R[X][X]} (h : degree_bound_root_height_bounds_3 A T P) (hA : A ≤ A') (hT : T ≤ T') :
    degree_bound_root_height_bounds_3 A' T' P :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

lemma degree_bound_zero_root_height_bounds_3 {A T : ℕ} : degree_bound_root_height_bounds_3 A T (0 : R[X][X]) :=
  ⟨by simp, fun i => by simp⟩

lemma degree_bound_root_height_bounds_3.degree_bound_smul {A T : ℕ} {P : R[X][X]} (c : R) (hP : degree_bound_root_height_bounds_3 A T P) : degree_bound_root_height_bounds_3 A T (C (C c) * P) :=
  degree_bound_iff_coeff_support.mpr fun e he => degree_bound_iff_coeff_support.mp hP e (by rw [coeff_const_mul] at he; exact right_ne_zero_of_mul he)

private lemma degree_bound_root_height_bounds_3.add {A T : ℕ} {P Q : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P) (hQ : degree_bound_root_height_bounds_3 A T Q) : degree_bound_root_height_bounds_3 A T (P + Q) :=
  ⟨natDegree_add_le_of_degree_le hP.1 hQ.1, fun i => by
    rw [coeff_add]; exact natDegree_add_le_of_degree_le (hP.2 i) (hQ.2 i)⟩

private lemma degree_bound_root_height_bounds_3.neg_2 {A T : ℕ} {P : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P) : degree_bound_root_height_bounds_3 A T (-P) :=
  ⟨(natDegree_neg P).le.trans hP.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hP.2 i⟩

private lemma degree_bound_root_height_bounds_3.sub_2 {A T : ℕ} {P Q : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P) (hQ : degree_bound_root_height_bounds_3 A T Q) : degree_bound_root_height_bounds_3 A T (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.neg_2

private lemma degree_bound_root_height_bounds_3.mul {A T A' T' : ℕ} {P Q : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P) (hQ : degree_bound_root_height_bounds_3 A' T' Q) :
    degree_bound_root_height_bounds_3 (A + A') (T + T') (P * Q) :=
  ⟨natDegree_mul_le.trans (add_le_add hP.1 hQ.1), fun i => by
    rw [coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans (add_le_add (hP.2 _) (hQ.2 _))⟩

private lemma degree_bound_root_height_bounds_3.bounded_complexity_derivative {A T : ℕ} {P : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P) : degree_bound_root_height_bounds_3 (A - 1) T (derivative P) := by
  refine ⟨(natDegree_derivative_le P).trans (Nat.sub_le_sub_right hP.1 1), fun i => ?_⟩
  have hc : ((i : R[X]) + 1) = C ((i : R) + 1) := by simp
  rw [coeff_derivative, hc]
  exact (natDegree_mul_C_le _ _).trans (hP.2 _)

private lemma derivative_coeff_commute (u : R[X][X]) (j : ℕ) : (partial_derivative_x u).coeff j = derivative (u.coeff j) := by
  simp only [partial_derivative_x, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    simp [hb]
  · intro hj
    simp only [mem_support_iff, not_not] at hj
    simp [hj]

private lemma degree_bound_root_height_bounds_3.partial_derivative_x {A T : ℕ} {P : R[X][X]} (hP : degree_bound_root_height_bounds_3 A T P) : degree_bound_root_height_bounds_3 A T (partial_derivative_x P) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [derivative_coeff_commute, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP.1 hj), derivative_zero]
  · rw [derivative_coeff_commute]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (hP.2 i))

lemma derivative_add_root_height_bounds_3_2 (P Q : R[X][X]) : partial_derivative_x (P + Q) = partial_derivative_x P + partial_derivative_x Q := by
  ext1 j; simp [derivative_coeff_commute]

lemma derivative_smul_root_height_bounds_3 (c : R) (P : R[X][X]) : partial_derivative_x (C (C c) * P) = C (C c) * partial_derivative_x P := by
  ext1 j; simp [derivative_coeff_commute, coeff_C_mul]

lemma evaluation_add (G P Q : R[X][X]) : wronskian_outer G (P + Q) = wronskian_outer G P + wronskian_outer G Q := by
  simp only [wronskian_outer, wronskian_inner, derivative_add_root_height_bounds_3_2, derivative_add]; ring

lemma dihedral_homom_maps_scalar_mul (G : R[X][X]) (c : R) (P : R[X][X]) :
    wronskian_outer G (C (C c) * P) = C (C c) * wronskian_outer G P := by
  simp only [wronskian_outer, wronskian_inner, derivative_smul_root_height_bounds_3, derivative_C_mul]; ring

lemma dihedral_homom_maps_finite_sum (G : R[X][X]) {ι : Type} (s : Finset ι) (v : ι → R) (m : ι → R[X][X]) :
    wronskian_outer G (∑ k ∈ s, C (C (v k)) * m k) = ∑ k ∈ s, C (C (v k)) * wronskian_outer G (m k) := by
  classical
  refine Finset.induction_on s (by simp [wronskian_outer, wronskian_inner, partial_derivative_x]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha, evaluation_add, dihedral_homom_maps_scalar_mul, ih]

lemma dihedral_homom_maps_derivative_zero (G : R[X][X]) : wronskian_outer G (derivative G) = 0 := by
  simp [wronskian_outer]

lemma coeff_commutes_with_ring_map_root_height_bounds_3 {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (P.map (mapRingHom φ)) e = φ (coeff_pair_root_height_bounds_3 P e) := by
  simp [coeff_pair_root_height_bounds_3, coeff_map]

lemma reverse_commutes_with_ring_map {K : Type} [CommRing K] (φ : R →+* K) (u : R[X][X]) :
    (partial_derivative_x u).map (mapRingHom φ) = partial_derivative_x (u.map (mapRingHom φ)) := by
  ext1 j
  simp [derivative_coeff_commute, coeff_map, derivative_map]

lemma dihedral_homom_commutes_with_ring_map {K : Type} [CommRing K] (φ : R →+* K) (G u : R[X][X]) :
    (wronskian_outer G u).map (mapRingHom φ) = wronskian_outer (G.map (mapRingHom φ)) (u.map (mapRingHom φ)) := by
  simp only [wronskian_outer, wronskian_inner, Polynomial.map_sub, Polynomial.map_mul, reverse_commutes_with_ring_map, ← derivative_map]

lemma monomial_basis_map_is_identity {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (monomial_pair_root_height_bounds_3 e : R[X][X]).map (mapRingHom φ) = monomial_pair_root_height_bounds_3 e := by
  simp [monomial_pair_root_height_bounds_3]

lemma addCases_map_commutes {S : Type} [CommRing S] (ψ : R[X] →+* S[X]) {m n : ℕ} (f₁ : Fin m → R[X][X])
    (f₂ : Fin n → R[X][X]) (c : Fin (m + n)) :
    (Fin.addCases (motive := fun _ => R[X][X]) f₁ f₂ c).map ψ =
      Fin.addCases (motive := fun _ => S[X][X]) (fun i => (f₁ i).map ψ) (fun i => (f₂ i).map ψ) c := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) c <;> simp

lemma truncation_commutes_with_ring_map {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (big_matrix_root_height_bounds_3 a N G).map φ = big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, big_matrix_root_height_bounds_3]
  rw [← coeff_commutes_with_ring_map_root_height_bounds_3]
  erw [addCases_map_commutes]
  simp only [dihedral_homom_commutes_with_ring_map, monomial_basis_map_is_identity, Polynomial.map_neg, Polynomial.map_mul]

lemma second_truncation_commutes_with_ring_map {K : Type} [CommRing K] (φ : R →+* K) (a N : ℕ) (G : R[X][X]) :
    (small_matrix a N G).map φ = small_matrix a N (G.map (mapRingHom φ)) := by
  ext o c
  simp only [Matrix.map_apply, small_matrix]
  rw [← coeff_commutes_with_ring_map_root_height_bounds_3]
  erw [addCases_map_commutes]
  simp only [monomial_basis_map_is_identity, Polynomial.map_mul, derivative_map]

def pair_coefficients_root_height_bounds_3 (A T A' T' : ℕ) (u w : R[X][X]) : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => coeff_pair_root_height_bounds_3 u (index_pair_decode A T k)) (fun k => coeff_pair_root_height_bounds_3 w (index_pair_decode A' T' k))

def decode_first_component (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  interp_bounded_poly A T fun k => v (Fin.castAdd _ k)

def decode_second_component (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) : R[X][X] :=
  interp_bounded_poly A' T' fun k => v (Fin.natAdd _ k)

section Pair
variable {A T A' T' : ℕ}

lemma decode_first_is_left_inverse {u : R[X][X]} (w : R[X][X]) (hu : degree_bound_root_height_bounds_3 A T u) :
    decode_first_component A T A' T' (pair_coefficients_root_height_bounds_3 A T A' T' u w) = u := by
  simp only [decode_first_component, pair_coefficients_root_height_bounds_3, Fin.addCases_left]
  exact coeff_extraction_roundtrip hu

lemma decode_second_is_left_inverse (u : R[X][X]) {w : R[X][X]} (hw : degree_bound_root_height_bounds_3 A' T' w) :
    decode_second_component A T A' T' (pair_coefficients_root_height_bounds_3 A T A' T' u w) = w := by
  simp only [decode_second_component, pair_coefficients_root_height_bounds_3, Fin.addCases_right]
  exact coeff_extraction_roundtrip hw

lemma pair_decode_roundtrip (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    pair_coefficients_root_height_bounds_3 A T A' T' (decode_first_component A T A' T' v) (decode_second_component A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [pair_coefficients_root_height_bounds_3, decode_first_component, decode_second_component, interp_bounded_poly_coeff_at]

lemma pair_smul_left (c : R) (u w : R[X][X]) :
    c • pair_coefficients_root_height_bounds_3 A T A' T' u w = pair_coefficients_root_height_bounds_3 A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pair_coefficients_root_height_bounds_3, coeff_const_mul]

lemma pair_zero_root_height_bounds_3 : pair_coefficients_root_height_bounds_3 A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pair_coefficients_root_height_bounds_3, coeff_zero_root_height_bounds_3]

lemma pair_injective_on_degree_bounded {u w u' w' : R[X][X]} (hu : degree_bound_root_height_bounds_3 A T u) (hw : degree_bound_root_height_bounds_3 A' T' w) (hu' : degree_bound_root_height_bounds_3 A T u')
    (hw' : degree_bound_root_height_bounds_3 A' T' w') (h : pair_coefficients_root_height_bounds_3 A T A' T' u w = pair_coefficients_root_height_bounds_3 A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← decode_first_is_left_inverse w hu, h, decode_first_is_left_inverse w' hu'],
    by rw [← decode_second_is_left_inverse u hw, h, decode_second_is_left_inverse u' hw']⟩

lemma decode_left_degree_bound (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    degree_bound_root_height_bounds_3 A T (decode_first_component A T A' T' v) :=
  exists_coefficient_extraction _ _ _

lemma decode_right_degree_bound (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    degree_bound_root_height_bounds_3 A' T' (decode_second_component A T A' T' v) :=
  exists_coefficient_extraction _ _ _

end Pair

lemma mulvec_division_identity (a N : ℕ) (G : R[X][X]) (v : Fin (dimension_bound_upper a N) → R)
    (o : Fin ((3 * N + 1) * (3 * a * N + 1))) :
    (big_matrix_root_height_bounds_3 a N G).mulVec v o = coeff_pair_root_height_bounds_3 (wronskian_outer G (decode_first_component (N - 1) (a * N) (2 * N) (2 * a * N) v) -
      G * decode_second_component (N - 1) (a * N) (2 * N) (2 * a * N) v) (index_pair_decode (3 * N) (3 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (2 * N + 1) * (2 * a * N + 1)), big_matrix_root_height_bounds_3 a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [big_matrix_root_height_bounds_3, Fin.addCases_left, Fin.addCases_right, decode_first_component, decode_second_component, interp_bounded_poly, dihedral_homom_maps_finite_sum,
    Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib, coeff_add_root_height_bounds_3, coeff_finset_sum_root_height_bounds_3]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_
  · rw [coeff_const_mul, mul_comm]
  · rw [mul_left_comm G, coeff_neg_root_height_bounds_3, coeff_neg_root_height_bounds_3, coeff_const_mul]
    ring

lemma mulvec_taylor_identity (a N : ℕ) (G : R[X][X]) (v : Fin (dimension_bound_lower a N) → R)
    (o : Fin ((2 * N + 1) * (2 * a * N + 1))) :
    (small_matrix a N G).mulVec v o = coeff_pair_root_height_bounds_3 (decode_first_component (N - 1) (a * N) (N - 1) (a * N) v * G +
      decode_second_component (N - 1) (a * N) (N - 1) (a * N) v * derivative G) (index_pair_decode (2 * N) (2 * a * N) o) := by
  change ∑ c : Fin ((N - 1 + 1) * (a * N + 1) + (N - 1 + 1) * (a * N + 1)), small_matrix a N G o c * v c = _
  rw [Fin.sum_univ_add]
  simp only [small_matrix, Fin.addCases_left, Fin.addCases_right, decode_first_component, decode_second_component, interp_bounded_poly, Finset.sum_mul,
    mul_assoc, coeff_add_root_height_bounds_3, coeff_finset_sum_root_height_bounds_3]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ => ?_ <;> rw [coeff_const_mul, mul_comm]

end Ring

section Field
variable {K : Type} [Field K]

lemma div_mod_iff_eq_mul (G u w : K[X][X]) : wronskian_equation G u w ↔ wronskian_outer G u = G * w := Iff.rfl

variable {a N : ℕ} {G : K[X][X]}

lemma div_remainder_degree_bound (hG : degree_bound_root_height_bounds_3 N (a * N) G) {u w : K[X][X]} (hu : degree_bound_root_height_bounds_3 (N - 1) (a * N) u)
    (hw : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) w) : degree_bound_root_height_bounds_3 (3 * N) (3 * a * N) (wronskian_outer G u - G * w) := by
  have hg := hG.bounded_complexity_derivative
  have h_aeval_ne_zero := hG.partial_derivative_x
  have hgt := hg.partial_derivative_x
  have hdu : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) (wronskian_inner G u) :=
    ((hg.mul hu.partial_derivative_x).mono (by omega) (le_of_eq (by ring))).sub_2
      ((h_aeval_ne_zero.mul hu.bounded_complexity_derivative).mono (by omega) (le_of_eq (by ring)))
  have eigenvalue_equation_for_P_e : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) (wronskian_inner G (derivative G)) :=
    ((hg.mul hgt).mono (by omega) (le_of_eq (by ring))).sub_2
      ((h_aeval_ne_zero.mul hg.bounded_complexity_derivative).mono (by omega) (le_of_eq (by ring)))
  exact (((hg.mul hdu).mono (by omega) (le_of_eq (by ring))).sub_2
    ((hu.mul eigenvalue_equation_for_P_e).mono (by omega) (le_of_eq (by ring)))).sub_2 ((hG.mul hw).mono (by omega) (le_of_eq (by ring)))

lemma taylor_degree_bound (hG : degree_bound_root_height_bounds_3 N (a * N) G) {x y : K[X][X]} (hx : degree_bound_root_height_bounds_3 (N - 1) (a * N) x)
    (hy : degree_bound_root_height_bounds_3 (N - 1) (a * N) y) : degree_bound_root_height_bounds_3 (2 * N) (2 * a * N) (x * G + y * derivative G) :=
  ((hx.mul hG).mono (by omega) (le_of_eq (by ring))).add
    ((hy.mul hG.bounded_complexity_derivative).mono (by omega) (le_of_eq (by ring)))

lemma kernel_division_characterization (hG : degree_bound_root_height_bounds_3 N (a * N) G) (v : Fin (dimension_bound_upper a N) → K) :
    (big_matrix_root_height_bounds_3 a N G).mulVec v = 0 ↔ wronskian_equation G (decode_first_component (N - 1) (a * N) (2 * N) (2 * a * N) v)
      (decode_second_component (N - 1) (a * N) (2 * N) (2 * a * N) v) := by
  rw [div_mod_iff_eq_mul]
  constructor
  · intro h
    rw [← sub_eq_zero]
    have hu := decode_left_degree_bound (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hw := decode_right_degree_bound (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
    have hP := div_remainder_degree_bound hG hu hw
    refine coeff_extraction_injective_root_height_bounds_3 hP fun o => ?_
    rw [← mulvec_division_identity, h, Pi.zero_apply]
  · intro h
    funext o
    rw [mulvec_division_identity, sub_eq_zero.mpr h, coeff_zero_root_height_bounds_3, Pi.zero_apply]

lemma kernel_taylor_characterization (hG : degree_bound_root_height_bounds_3 N (a * N) G) (v : Fin (dimension_bound_lower a N) → K) :
    (small_matrix a N G).mulVec v = 0 ↔ decode_first_component (N - 1) (a * N) (N - 1) (a * N) v * G +
      decode_second_component (N - 1) (a * N) (N - 1) (a * N) v * derivative G = 0 := by
  constructor
  · intro h
    refine coeff_extraction_injective_root_height_bounds_3 (taylor_degree_bound hG (decode_left_degree_bound (A' := N - 1) (T' := a * N) v)
      (decode_right_degree_bound (A := N - 1) (T := a * N) v)) fun o => ?_
    rw [← mulvec_taylor_identity, h, Pi.zero_apply]
  · intro h
    funext o
    rw [mulvec_taylor_identity, h, coeff_zero_root_height_bounds_3, Pi.zero_apply]

lemma rank_nullity_root_height_bounds_3 {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) :
    M.rank + Module.finrank K (LinearMap.ker M.mulVecLin) = n := by
  rw [Matrix.rank, LinearMap.finrank_range_add_finrank_ker, Module.finrank_fin_fun]

lemma finrank_ge_two_for_two_independent {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x y : V} (hx : x ∈ p) (hy : y ∈ p) (hli : LinearIndependent K ![x, y]) : 2 ≤ Module.finrank K p := by
  have exists_integer_valued_element_sharing_kernel : Submodule.span K (Set.range ![x, y]) ≤ p := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := Submodule.finrank_mono exists_integer_valued_element_sharing_kernel
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

lemma finrank_ge_one_for_nonzero {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (p : Submodule K V)
    {x : V} (hx : x ∈ p) (h0 : x ≠ 0) : 1 ≤ Module.finrank K p := by
  have h := Submodule.finrank_mono ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rwa [finrank_span_singleton h0] at h

end Field

theorem main_rank_conjecture_holds : main_rank_conjecture := by
  intro a N R _ G K _ φ hN hG
  rw [truncation_commutes_with_ring_map, second_truncation_commutes_with_ring_map]
  have : FiniteDimensional K (Fin (dimension_bound_upper a N) → K) := inferInstance
  have : FiniteDimensional K (Fin (dimension_bound_lower a N) → K) := inferInstance
  have alpha_mul_x_zero_iff : ∀ v, v ∈ LinearMap.ker (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).mulVecLin ↔
      wronskian_equation (G.map (mapRingHom φ)) (decode_first_component (N - 1) (a * N) (2 * N) (2 * a * N) v)
        (decode_second_component (N - 1) (a * N) (2 * N) (2 * a * N) v) := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, kernel_division_characterization hG]
  have kernel_matrix_existence_matrix_norm_approximation : ∀ v, v ∈ LinearMap.ker (small_matrix a N (G.map (mapRingHom φ))).mulVecLin ↔
      decode_first_component (N - 1) (a * N) (N - 1) (a * N) v * G.map (mapRingHom φ) +
        decode_second_component (N - 1) (a * N) (N - 1) (a * N) v * derivative (G.map (mapRingHom φ)) = 0 := fun v => by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, kernel_taylor_characterization hG]
  have h_rank_bound_4 : (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).mulVecLin) = dimension_bound_upper a N :=
    rank_nullity_root_height_bounds_3 _
  have h_small_matrix_rank : (small_matrix a N (G.map (mapRingHom φ))).rank +
      Module.finrank K (LinearMap.ker (small_matrix a N (G.map (mapRingHom φ))).mulVecLin) = dimension_bound_lower a N :=
    rank_nullity_root_height_bounds_3 _
  have hg : degree_bound_root_height_bounds_3 (N - 1) (a * N) (derivative (G.map (mapRingHom φ))) := hG.bounded_complexity_derivative
  have hg0 : (pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
      Fin (dimension_bound_upper a N) → K) ∈ LinearMap.ker (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).mulVecLin := by
    refine (alpha_mul_x_zero_iff _).mpr ?_
    rw [decode_first_is_left_inverse _ hg, decode_second_is_left_inverse _ degree_bound_zero_root_height_bounds_3, div_mod_iff_eq_mul, dihedral_homom_maps_derivative_zero, mul_zero]
  refine ⟨fun H => ?_, fun hd u w hu hw hR kernel_nonzero => ?_, fun H => ?_, fun x y hx hy hxy kernel_nonzero => ?_⟩
  · have hle : LinearMap.ker (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).mulVecLin ≤
        Submodule.span K {(pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 :
          Fin (dimension_bound_upper a N) → K)} := by
      intro v boolean_component_weight
      rw [alpha_mul_x_zero_iff] at boolean_component_weight
      obtain ⟨hw0, c, hc⟩ := H _ _ (decode_left_degree_bound (A' := 2 * N) (T' := 2 * a * N) v)
        (decode_right_degree_bound (A := N - 1) (T := a * N) v) boolean_component_weight
      refine (Submodule.mem_span_singleton (R := K) (M := Fin (dimension_bound_upper a N) → K)).mpr ⟨c, ?_⟩
      have e := pair_decode_roundtrip (A := N - 1) (T := a * N) (A' := 2 * N) (T' := 2 * a * N) v
      rw [hc, hw0, ← mul_zero (C (C c)), ← pair_smul_left] at e
      exact e
    have hfin : Module.Finite K (Submodule.span K {(pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N)
        (derivative (G.map (mapRingHom φ))) 0 : Fin (dimension_bound_upper a N) → K)}) :=
      FiniteDimensional.finiteDimensional_submodule _
    have h1 := (@Submodule.finrank_mono _ _ _ _ _ _ _ _ hfin hle).trans (finrank_span_le_card _)
    rw [Set.toFinset_singleton, Finset.card_singleton] at h1
    have h_coeff_eq_15 : Module.finrank K (LinearMap.ker (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).mulVecLin) ≤ 1 := h1
    omega
  · have h1 : (pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (dimension_bound_upper a N) → K) ∈
        LinearMap.ker (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (alpha_mul_x_zero_iff _).mpr ?_
      rw [decode_first_is_left_inverse _ hu, decode_second_is_left_inverse _ hw]
      exact hR
    have hli : LinearIndependent K ![(pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N) u w : Fin (dimension_bound_upper a N) → K),
        pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0] := by
      refine linearIndependent_fin2.mpr ⟨?_, fun c hc => ?_⟩
      · intro h0
        exact hd (pair_injective_on_degree_bounded hg degree_bound_zero_root_height_bounds_3 degree_bound_zero_root_height_bounds_3 degree_bound_zero_root_height_bounds_3 (h0.trans pair_zero_root_height_bounds_3.symm)).1
      · change c • pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N) (derivative (G.map (mapRingHom φ))) 0 =
          pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (2 * N) (2 * a * N) u w at hc
        rw [pair_smul_left, mul_zero] at hc
        have huw := pair_injective_on_degree_bounded (hg.degree_bound_smul c) degree_bound_zero_root_height_bounds_3 hu hw hc
        rcases kernel_nonzero with h | h
        · exact h huw.2.symm
        · exact h c huw.1.symm
    have h2 := finrank_ge_two_for_two_independent (V := Fin (dimension_bound_upper a N) → K) _ h1 hg0 hli
    have h2' : 2 ≤ Module.finrank K (LinearMap.ker (big_matrix_root_height_bounds_3 a N (G.map (mapRingHom φ))).mulVecLin) := h2
    omega
  · have hbot : LinearMap.ker (small_matrix a N (G.map (mapRingHom φ))).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      intro v boolean_component_weight
      rw [kernel_matrix_existence_matrix_norm_approximation] at boolean_component_weight
      obtain ⟨hx0, hy0⟩ := H _ _ (decode_left_degree_bound (A' := N - 1) (T' := a * N) v)
        (decode_right_degree_bound (A := N - 1) (T := a * N) v) boolean_component_weight
      have hv' := pair_decode_roundtrip (A := N - 1) (T := a * N) (A' := N - 1) (T' := a * N) v
      rw [hx0, hy0, pair_zero_root_height_bounds_3] at hv'
      exact (Submodule.mem_bot K).mpr hv'.symm
    rw [hbot, finrank_bot] at h_small_matrix_rank
    omega
  · have boolean_component_weight : (pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (dimension_bound_lower a N) → K) ∈
        LinearMap.ker (small_matrix a N (G.map (mapRingHom φ))).mulVecLin := by
      refine (kernel_matrix_existence_matrix_norm_approximation _).mpr ?_
      rw [decode_first_is_left_inverse _ hx, decode_second_is_left_inverse _ hy]
      exact hxy
    have cons_le_sum_pairs : (pair_coefficients_root_height_bounds_3 (N - 1) (a * N) (N - 1) (a * N) x y : Fin (dimension_bound_lower a N) → K) ≠ 0 := by
      intro h0
      have hxy0 := pair_injective_on_degree_bounded hx hy degree_bound_zero_root_height_bounds_3 degree_bound_zero_root_height_bounds_3 (h0.trans pair_zero_root_height_bounds_3.symm)
      rcases kernel_nonzero with h | h
      · exact h hxy0.1
      · exact h hxy0.2
    have h1 := finrank_ge_one_for_nonzero (V := Fin (dimension_bound_lower a N) → K) _ boolean_component_weight cons_le_sum_pairs
    have h_coeff_eq_15 : 1 ≤ Module.finrank K (LinearMap.ker (small_matrix a N (G.map (mapRingHom φ))).mulVecLin) := h1
    omega

end bounded_height_framework.D
