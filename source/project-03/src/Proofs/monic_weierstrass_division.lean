module
public import Proofs.poly_div_mod_expansion
public import Proofs.poly_size_bounds
public import Proofs.coeff_sum_submultiplicative
public import Proofs.monic_coeff_predicate

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding Polynomial
open scoped Polynomial.Bivariate

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def kernel_vanishing_condition (ν : subadditive_monotone_functional R) (s : ℕ) (π : R →+* A) (φ : R →+* B) : Prop := ∀ r, ν.size r ≤ s → φ r = 0 → π r = 0

private def monic_lift_linear_recurrence_and_polynomial_bounds (n : ℕ) (P : R[X]) : R[X] := X ^ n + ∑ j ∈ Finset.range n, C (P.coeff j) * X ^ j

private theorem monic_lift_coeff (n k : ℕ) (P : R[X]) :
    (monic_lift_linear_recurrence_and_polynomial_bounds n P).coeff k = (if k = n then 1 else 0) + if k < n then P.coeff k else 0 := by
  simp only [monic_lift_linear_recurrence_and_polynomial_bounds, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private theorem monic_lift_satisfies_coefficient_and_degree_property (n : ℕ) (P : R[X]) : coeff_one_and_degree_le n (monic_lift_linear_recurrence_and_polynomial_bounds n P) := by
  refine ⟨by simp [monic_lift_coeff], ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  simp [monic_lift_coeff, show k ≠ n by omega, show ¬k < n by omega]

private theorem monic_weierstrass_division_map_commutes {S : Type} [CommRing S] (f : R →+* S) {n : ℕ} {P : R[X]} (hm : coeff_one_and_degree_le n (P.map f)) :
    (monic_lift_linear_recurrence_and_polynomial_bounds n P).map f = P.map f := by
  ext k
  rw [coeff_map, monic_lift_coeff, coeff_map]
  rcases lt_trichotomy k n with hk | rfl | hk
  · simp [hk, hk.ne]
  · rw [← coeff_map, hm.1]
    simp
  · rw [← coeff_map, coeff_eq_zero_of_natDegree_lt (hm.2.trans_lt hk)]
    simp [hk.ne', show ¬k < n by omega]

private theorem linear_combination_map_commutes {S : Type} [CommRing S] (f : R →+* S) {d : ℕ} (L : bounded_degree_index d → R)
    (u : R[X][Y]) : ∑ q, f (L q) * coefficient_extraction_linear_recurrence_and_polynomial_bounds d (u.map (mapRingHom f)) q = f (∑ q, L q * coefficient_extraction_linear_recurrence_and_polynomial_bounds d u q) := by
  simp [coefficient_extraction_linear_recurrence_and_polynomial_bounds, coeff_map, map_sum]

private theorem map_ite_one_zero_2 {S : Type} [CommRing S] (f : R →+* S) (p : Prop) [Decidable p] :
    f (if p then 1 else 0) = if p then 1 else 0 := by
  split_ifs <;> simp

namespace kernel_vanishing_condition

variable {ν : subadditive_monotone_functional R} {π : R →+* A} {φ : R →+* B}

theorem mono {s s' : ℕ} (h : kernel_vanishing_condition ν s π φ) (hs : s' ≤ s) : kernel_vanishing_condition ν s' π φ := fun r hr => h r (hr.trans hs)

variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i j b n : ℕ}
include hG

theorem val_tendsto_inf (h : kernel_vanishing_condition ν (G^[j] b) π φ) (hij : i ≤ j) : kernel_vanishing_condition ν (G^[i] b) π φ :=
  h.mono (hG.lift_iterate_monotone hij le_rfl)

theorem eq (h : kernel_vanishing_condition ν (G^[i + 1] b) π φ) {x y : R} (hx : ν.size x ≤ G^[i] b) (hy : ν.size y ≤ G^[i] b)
    (hxy : φ x = φ y) : π x = π y := by
  have hxy' := h (x - y) (ν.norm_sub_le_of_le_padic_norm_bounds_and_embeddings hG hx hy) (by rw [map_sub, hxy, sub_self])
  rwa [map_sub, sub_eq_zero] at hxy'

theorem poly_height_instance (h : kernel_vanishing_condition ν (G^[i + 1] b) π φ) : kernel_vanishing_condition ν.poly_height_instance (G^[i] b) (mapRingHom π) (mapRingHom φ) := by
  intro p hp hφ
  ext k
  rw [coe_mapRingHom, coeff_map, coeff_zero]
  refine h _ (ν.coeff_bound_via_house hG hp k) ?_
  have hk := congrArg (fun r : B[X] => r.coeff k) hφ
  simpa [coeff_map] using hk

theorem approximation_poly_eq (h : kernel_vanishing_condition ν (G^[i + 2] b) π φ) {p q : R[X]} (hp : ν.poly_height_instance.size p ≤ G^[i] b)
    (hq : ν.poly_height_instance.size q ≤ G^[i] b) (hpq : p.map φ = q.map φ) : p.map π = q.map π := by
  have hk := (h.poly_height_instance hG (i := i + 1)).eq hG hp hq (by simpa using hpq)
  simpa using hk

theorem natDegree_bounded_by_family (h : kernel_vanishing_condition ν (G^[i + 1] b) π φ) {q : R[X]} (hq : ν.poly_height_instance.size q ≤ G^[i] b)
    (hn : (q.map φ).natDegree ≤ n) : (q.map π).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero] at hn ⊢
  intro N hN
  rw [coeff_map]
  refine h _ (ν.coeff_bound_via_house hG hq N) ?_
  rw [← coeff_map]
  exact hn N hN

theorem degree_le_bounded_by_family (h : kernel_vanishing_condition ν (G^[i + 2] b) π φ) {q : R[X]} (hq : ν.poly_height_instance.size q ≤ G^[i] b)
    (hn : coeff_one_and_degree_le n (q.map φ)) : coeff_one_and_degree_le n (q.map π) := by
  refine ⟨?_, (h.val_tendsto_inf hG (i := i + 1) (by omega)).natDegree_bounded_by_family hG hq hn.2⟩
  have hk := h.eq hG (i := i + 1) (ν.coeff_bound_via_house hG hq n) (ν.lam_ge_1 hG) (by rw [← coeff_map, hn.1, map_one])
  rw [coeff_map, hk, map_one]

theorem divisibility_by_family (h : kernel_vanishing_condition ν (G^[i + 3] b) π φ) {l q : R[X]} (hl : ν.poly_height_instance.size l ≤ G^[i] b)
    (hq : ν.poly_height_instance.size q ≤ G^[i] b) (hn : product_coeff_one n (l.map φ) (q.map φ)) :
    product_coeff_one n (l.map π) (q.map π) := by
  unfold product_coeff_one at hn ⊢
  rw [← Polynomial.map_mul, coeff_map] at hn ⊢
  have hk := h.eq hG (i := i + 2) (ν.coeff_bound_via_house hG (ν.poly_height_instance.dual_scalar_mul_le hG hl hq) n) (ν.lam_ge_1 hG) (by rw [hn, map_one])
  rw [hk, map_one]

theorem approximation_divisibility_monic (h : kernel_vanishing_condition ν (G^[i + 9] b) π φ) {P E : R[X]} (hm : P.Monic) (hP : ν.poly_height_instance.size P ≤ G^[i] b)
    (hE : ν.poly_height_instance.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) : P.map π ∣ E.map π := by
  have hk := h.poly_height_instance hG (i := i + 8) (E %ₘ P) (ν.valuation_bound_poly_mod_iterated hG hE hP) (by
    rw [coe_mapRingHom, map_modByMonic _ hm]
    exact (modByMonic_eq_zero_iff_dvd (hm.map _)).2 hd)
  rw [coe_mapRingHom, map_modByMonic _ hm] at hk
  exact (modByMonic_eq_zero_iff_dvd (hm.map _)).1 hk

theorem approximation_divisibility_monic_degree (h : kernel_vanishing_condition ν (G^[i + 14] b) π φ) {P E : R[X]} (hm : coeff_one_and_degree_le n (P.map φ)) (hn : n ≤ G^[i] b)
    (hP : ν.poly_height_instance.size P ≤ G^[i] b) (hE : ν.poly_height_instance.size E ≤ G^[i] b) (hd : P.map φ ∣ E.map φ) :
    P.map π ∣ E.map π := by
  have hπ : coeff_one_and_degree_le n (P.map π) := (h.val_tendsto_inf hG (i := i + 2) (by omega)).degree_le_bounded_by_family hG hP hm
  have hP' : ν.poly_height_instance.size (monic_lift_linear_recurrence_and_polynomial_bounds n P) ≤ G^[i + 2] b := by
    refine ν.poly_size_bound_from_degree_and_coeffs hG (i := i + 1) ((monic_lift_satisfies_coefficient_and_degree_property n P).2.trans (hG.up hn (by omega))) fun k => ?_
    rw [monic_lift_coeff]
    rcases lt_trichotomy k n with hk | rfl | hk
    · simpa [hk, hk.ne] using ν.coeff_bound_via_house hG hP k
    · simp
    · simp [hk.ne', show ¬k < n by omega]
  have hd' := (h.val_tendsto_inf hG (i := i + 11) (by omega)).approximation_divisibility_monic hG (i := i + 2) (monic_lift_satisfies_coefficient_and_degree_property n P).G_c_monic_and_degree_properties hP'
    (hG.up hE (by omega)) (by rwa [monic_weierstrass_division_map_commutes φ hm])
  rwa [monic_weierstrass_division_map_commutes π hπ] at hd'

theorem approximation_divisibility_mv_monic (h : kernel_vanishing_condition ν (G^[i + 10] b) π φ) {P E : R[X][Y]} (hm : P.Monic) (hP : ν.half_module.size P ≤ G^[i] b)
    (hE : ν.half_module.size E ≤ G^[i] b) (hd : P.map (mapRingHom φ) ∣ E.map (mapRingHom φ)) :
    P.map (mapRingHom π) ∣ E.map (mapRingHom π) := by
  exact (h.poly_height_instance hG (i := i + 9)).approximation_divisibility_monic hG hm hP hE hd

theorem approximation_parametrized_family (h : kernel_vanishing_condition ν (G^[i + 6] b) π φ) {α : Type} [DecidableEq α] {d : ℕ} {L : α → bounded_degree_index d → R}
    {v : α → R[X][Y]} (hd : d ≤ G^[i] b) (hL : ∀ a t, ν.size (L a t) ≤ G^[i] b)
    (boolean_component_weight : ∀ a, ν.half_module.size (v a) ≤ G^[i] b)
    (hφ : dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a t => φ (L a t)) fun a => (v a).map (mapRingHom φ)) :
    dual_basis_condition_linear_recurrence_and_polynomial_bounds (fun a t => π (L a t)) fun a => (v a).map (mapRingHom π) := by
  intro a c
  have hcard : (Finset.univ : Finset (bounded_degree_index d)).card ≤ G^[i + 4] b :=
    hG.up (hG.fintype_card_le_iterated_growth (hG.finite_type_cardinality_bound hd)) (by omega)
  have hx : ν.size (∑ q, L a q * coefficient_extraction_linear_recurrence_and_polynomial_bounds d (v c) q) ≤ G^[i + 5] b :=
    ν.norm_finset_sum_le_padic_norm_bounds_and_embeddings hG (i := i + 4) hcard fun q _ => ν.dual_scalar_mul_le hG (i := i + 3) (hG.up (hL a q) (by omega))
      (hG.up (ν.coefficient_extraction_size_bound hG (boolean_component_weight c) q) (by omega))
  have hy : ν.size (if a = c then (1 : R) else 0) ≤ G^[i + 5] b := ν.size_ite_le_iterated_bound hG (ν.lam_ge_1 hG) (ν.size_zero_le_iterated_bound hG)
  have hxy := h.eq hG (i := i + 5) hx hy (by rw [← linear_combination_map_commutes, map_ite_one_zero_2]; exact hφ a c)
  show ∑ q, π (L a q) * coefficient_extraction_linear_recurrence_and_polynomial_bounds d ((v c).map (mapRingHom π)) q = if a = c then 1 else 0
  rw [linear_combination_map_commutes, hxy, map_ite_one_zero_2]

end kernel_vanishing_condition

section Relations
variable {ι : Type} (t : ι → B) (s : ℕ)

def vanishing_ideal_set : Set (MvPolynomial ι ℤ) := {q | main_estimates_and_descent s q ∧ MvPolynomial.aeval t q = 0}

theorem aeval_vanishes_on_span : ∀ q ∈ Ideal.span (vanishing_ideal_set t s), MvPolynomial.aeval t q = 0 := by
  intro q hq
  have hle : Ideal.span (vanishing_ideal_set t s) ≤ RingHom.ker (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B) :=
    Ideal.span_le.2 fun r hr => RingHom.mem_ker.2 hr.2
  exact RingHom.mem_ker.1 (hle hq)

theorem holds_for_quotient_aeval : kernel_vanishing_condition (mv_polynomial_size_measure ι) s (Ideal.Quotient.mk (Ideal.span (vanishing_ideal_set t s)))
    (MvPolynomial.aeval t : MvPolynomial ι ℤ →ₐ[ℤ] B).toRingHom := by
  intro r hr hφ
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨mv_poly_size_le_iff_finite_set_bound.1 hr, hφ⟩)

end Relations

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
