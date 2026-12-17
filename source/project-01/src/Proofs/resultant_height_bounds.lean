module

public import Proofs.cone_transcendental_relations
public import Proofs.poly_height_coefficient_bounds
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Polynomial.RationalRoot

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.cone_product_relation

open bounded_height_framework_2.V.primcodable_structure bounded_integral_presentation.height_bounds_and_integral_closure

section Bezout
open Polynomial

variable {R : Type} [CommRing R]

theorem bezout_identity_for_irreducible_monic (f g : R[X]) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) (hm : 0 < m) :
    ∃ p q : R[X], f * p + g * q = C (f.resultant g m n) ∧ q.natDegree < m ∧
      ∀ k, ∃ c : Fin (m + n) → R, (∀ i, c i = 0 ∨ c i = 1) ∧
        q.coeff k = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ * c i := by
  classical
  let one : R[X]_(m + n) := degreeLT.basis R (m + n) ⟨0, by omega⟩
  have house_one_le_one_house_function_and_theta_polynomials : (one : R[X]) = 1 := by simp [one]
  let V := adjSylvester (m := m) (n := n) f g one
  have hV : V = ∑ i, (sylvester f g m n).adjugate i ⟨0, by omega⟩ • degreeLT.basisProd R m n i := by
    simp only [V, adjSylvester, one, Matrix.toLin_self]
    rfl
  have fiber_product_construction : f * (V.2 : R[X]) + g * (V.1 : R[X]) = C (f.resultant g m n) := by
    have h := congr(($(sylveserMap_comp_adjSylvester f g hf hg) one).1)
    simpa [V, house_one_le_one_house_function_and_theta_polynomials, Algebra.smul_def] using h
  refine ⟨V.2, V.1, fiber_product_construction, ?_, fun k => ⟨fun i => ((degreeLT.basisProd R m n i).1 : R[X]).coeff k, fun i => ?_, ?_⟩⟩
  · have h1 := V.1.2
    rw [mem_degreeLT] at h1
    by_cases h0 : (V.1 : R[X]) = 0
    · rw [h0, natDegree_zero]; exact hm
    · exact (natDegree_lt_iff_degree_lt h0).2 h1
  · induction i using Fin.addCases with
    | left j =>
      simp only [degreeLT.basisProd_castAdd, degreeLT.basis_val, coeff_X_pow]
      split_ifs <;> simp
    | right j => simp [degreeLT.basisProd_natAdd]
  · rw [hV]
    simp only [Prod.fst_sum, Prod.smul_fst, Submodule.coe_sum, Submodule.coe_smul, finset_sum_coeff, coeff_smul,
      smul_eq_mul]

end Bezout

open MvPolynomial

section approximation_condition_weighted_triple_approximation
variable {σ : Type}

theorem order_bound_sum {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, bounded_height_number_field_conditions g (f i)) :
    bounded_height_number_field_conditions (g + s.card) (∑ i ∈ s, f i) :=
  ((bounded_poly_closure_properties_holds σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 {g g' : ℕ} (h : g ≤ g') {q : Polynomial (MvPolynomial σ ℤ)} (hq : bounded_univariate_poly_of_mv g q) :
    bounded_univariate_poly_of_mv g' q :=
  ⟨hq.1.trans h, fun k => monotone_in_degree_ball_containment_algebraic_dependence h (hq.2 k)⟩

theorem optionEquivLeft_mul_height {g g' : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : bounded_univariate_poly_of_mv g P)
    (hQ : bounded_univariate_poly_of_mv g' Q) : bounded_univariate_poly_of_mv (2 * (g + g') + 1) (P * Q) := by
  classical
  have total_coeff_degree : (P * Q).natDegree ≤ g + g' := Polynomial.natDegree_mul_le.trans (add_le_add hP.1 hQ.1)
  refine ⟨total_coeff_degree.trans (by omega), fun k => ?_⟩
  by_cases hk : k ≤ g + g'
  · rw [Polynomial.coeff_mul]
    refine monotone_in_degree_ball_containment_algebraic_dependence ?_ (order_bound_sum _ _ fun x _ => coeff_bound_mul_coefficient_bound_shift (hP.2 x.1) (hQ.2 x.2))
    rw [Finset.Nat.card_antidiagonal]
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact coeff_bound_zero_coefficient_bound_shift _

theorem height_homogeneous_component {g : ℕ} {φ : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g φ) (j : ℕ) :
    bounded_height_number_field_conditions g (homogeneousComponent j φ) := by
  classical
  have hs : (homogeneousComponent j φ).support ⊆ φ.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨le_trans ?_ h.1, le_trans ?_ h.2⟩
  · unfold totalDegree; exact Finset.sup_mono hs
  · calc ∑ a ∈ (homogeneousComponent j φ).support, ((homogeneousComponent j φ).coeff a).natAbs
        ≤ ∑ a ∈ (homogeneousComponent j φ).support, (φ.coeff a).natAbs :=
          Finset.sum_le_sum fun a _ => by rw [coeff_homogeneousComponent]; split_ifs <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset hs

theorem height_adjugate_matrix {τ : Type} [Fintype τ] [DecidableEq τ] {b : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, bounded_height_number_field_conditions b (M i j)) (i j : τ) :
    bounded_height_number_field_conditions (Fintype.card τ * (b + Fintype.card τ)) (M.adjugate i j) := by
  rw [Matrix.adjugate_apply]
  refine height_matrix_det_bound _ fun k l => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · simpa using height_C_polynomial_l1_norm_height (σ := σ) (g := b) 1 (by simpa using Nat.one_le_two_pow)
    · exact coeff_bound_zero_coefficient_bound_shift _
  · exact h _ _

end approximation_condition_weighted_triple_approximation

section Expansion
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]

theorem aeval_homogeneous_scaling_weighted_dehomogenization_cone {A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

theorem aeval_homogeneous_scaling_extension {P : MvPolynomial σ ℤ} {d : ℕ} (hP : P.IsHomogeneous d) (T : L)
    (κ : σ → K) : aeval (fun j => T * algebraMap K L (κ j)) P = T ^ d * algebraMap K L (aeval κ P) := by
  rw [aeval_homogeneous_scaling_weighted_dehomogenization_cone hP, show (fun j => algebraMap K L (κ j)) = algebraMap K L ∘ κ from rfl,
    aeval_algebraMap_apply]

def dehomogenization (κ : σ → K) (N : MvPolynomial σ ℤ) : Polynomial K :=
  ∑ m ∈ Finset.range (N.totalDegree + 1), Polynomial.C (aeval κ (homogeneousComponent m N)) * Polynomial.X ^ m

theorem dehomogenization_coeff (κ : σ → K) (N : MvPolynomial σ ℤ) (k : ℕ) :
    (dehomogenization κ N).coeff k = aeval κ (homogeneousComponent k N) := by
  classical
  simp only [dehomogenization, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]

theorem aeval_map_mvPolynomial (T : L) (κ : σ → K) (N : MvPolynomial σ ℤ) :
    Polynomial.aeval T (dehomogenization κ N) = aeval (fun j => T * algebraMap K L (κ j)) N := by
  conv_rhs => rw [← sum_homogeneousComponent N]
  simp only [dehomogenization, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [aeval_homogeneous_scaling_extension (homogeneousComponent_isHomogeneous m N)]
  ring

def weighted_substitution (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial K :=
  ∑ i ∈ Finset.range (Q.natDegree + 1), dehomogenization κ (Q.coeff i) * Polynomial.C (c ^ i) * Polynomial.X ^ (wt * i)

theorem weighted_substitution_eval (T : L) (κ : σ → K) (c : K) (wt : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    Polynomial.aeval T (weighted_substitution κ c wt Q) =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c * T ^ wt) := by
  rw [Polynomial.eval₂_eq_sum_range, weighted_substitution, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, aeval_map_mvPolynomial, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, mul_pow, ← pow_mul]
  ring

def weighted_homogeneous_decomp_weighted_dehomogenization_cone (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) : Polynomial (MvPolynomial σ ℤ) :=
  ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
    Polynomial.monomial i (homogeneousComponent (j - wt * i) (Q.coeff i))

theorem weighted_homogeneous_coeff (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) (i : ℕ) :
    (weighted_homogeneous_decomp_weighted_dehomogenization_cone wt j Q).coeff i = if wt * i ≤ j then homogeneousComponent (j - wt * i) (Q.coeff i) else 0 := by
  classical
  simp only [weighted_homogeneous_decomp_weighted_dehomogenization_cone, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_range]
  by_cases h : i < Q.natDegree + 1
  · simp [h]
  · simp [h, Polynomial.coeff_eq_zero_of_natDegree_lt (show Q.natDegree < i by omega)]

theorem weighted_eval_identity (T : L) (κ : σ → K) (c : K) (wt j : ℕ) (Q : Polynomial (MvPolynomial σ ℤ)) :
    (weighted_homogeneous_decomp_weighted_dehomogenization_cone wt j Q).eval₂ (aeval (fun k => T * algebraMap K L (κ k))).toRingHom (algebraMap K L c * T ^ wt) =
      T ^ j * algebraMap K L ((weighted_substitution κ c wt Q).coeff j) := by
  classical
  have hcoeff : (weighted_substitution κ c wt Q).coeff j = ∑ i ∈ (Finset.range (Q.natDegree + 1)).filter (fun i => wt * i ≤ j),
      aeval κ (homogeneousComponent (j - wt * i) (Q.coeff i)) * c ^ i := by
    rw [Finset.sum_filter, weighted_substitution, Polynomial.finset_sum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C, dehomogenization_coeff]
  rw [hcoeff, weighted_homogeneous_decomp_weighted_dehomogenization_cone, Polynomial.eval₂_finset_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : wt * i ≤ j := (Finset.mem_filter.1 hi).2
  have hT : T ^ j = T ^ (j - wt * i) * T ^ (wt * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [Polynomial.eval₂_monomial]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [aeval_homogeneous_scaling_extension (homogeneousComponent_isHomogeneous _ _), map_mul, map_pow, mul_pow, ← pow_mul,
    hT]
  ring

end Expansion

section Cone
variable {ι α β : Type} [Fintype α] [Fintype β] {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {T : L}

open bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.transcendence_cone_existence

theorem cone_value_ring_hom_commutes {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (triple_from_pair ℓ ρ θ u x j) = triple_from_pair ℓ ρ θ u (φ ∘ x) j := by
  simp [triple_from_pair, weighted_product_term, map_sum, map_mul, map_pow, map_intCast]

theorem cone_gen_coeff_formula (C : transcendence_cone_existence.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    cone_generator_sequence C j = T * algebraMap K L (triple_from_pair C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := cone_value_ring_hom_commutes (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, cone_generator_sequence, triple_from_pair, triple_from_pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [weighted_product_term, cone_target_map, Function.comp, Option.elim, map_one]
  ring

theorem cone_aeval_nonzero (C : transcendence_cone_existence.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (cone_generator_sequence C) Δ ≠ 0 := by
  have h : aeval (cone_generator_sequence C) Δ = aeval (R := ℚ) (cone_generator_sequence C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem cone_map_mul_cone_resultant_height_bounds (C : transcendence_cone_existence.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    ring_hom_from_pq C (P * Q) = ring_hom_from_pq C P * ring_hom_from_pq C Q := Polynomial.eval₂_mul _ _

theorem cone_map_add (C : transcendence_cone_existence.Cone s ρ w θ u T n) (P Q : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) :
    ring_hom_from_pq C (P + Q) = ring_hom_from_pq C P + ring_hom_from_pq C Q := Polynomial.eval₂_add _ _

theorem aeval_c_eq (C : transcendence_cone_existence.Cone s ρ w θ u T n) (a : MvPolynomial (Fin (n + 2)) ℤ) :
    ring_hom_from_pq C (Polynomial.C a) = aeval (cone_generator_sequence C) a := by simp [ring_hom_from_pq]

theorem cone_F_is_prime (C : transcendence_cone_existence.Cone s ρ w θ u T n) : Prime C.F := by
  refine ⟨C.monic.ne_zero, fun hu => ?_, fun a b hab => ?_⟩
  · have h1 := (C.minimal 1).2 hu.dvd
    simp at h1
  · have h := (C.minimal (a * b)).2 hab
    rw [Polynomial.eval₂_mul, mul_eq_zero] at h
    exact h.imp (C.minimal a).1 (C.minimal b).1

theorem cone_F_positive_degree (C : transcendence_cone_existence.Cone s ρ w θ u T n) : 0 < C.F.natDegree := by
  by_contra h
  have hF : C.F = 1 := Polynomial.eq_one_of_monic_natDegree_zero C.monic (by omega)
  exact (cone_F_is_prime C).not_unit (by rw [hF]; exact isUnit_one)

theorem cone_resultant_nonzero (C : transcendence_cone_existence.Cone s ρ w θ u T n) (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hP : ring_hom_from_pq C P ≠ 0) : C.F.resultant P C.F.natDegree P.natDegree ≠ 0 := by
  classical
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ))) := IsFractionRing.injective _ _
  have hirr : Irreducible (C.F.map (algebraMap (MvPolynomial (Fin (n + 2)) ℤ)
      (FractionRing (MvPolynomial (Fin (n + 2)) ℤ)))) :=
    (C.monic.irreducible_iff_irreducible_map_fraction_map).1 (cone_F_is_prime C).irreducible
  have hnd : ¬ C.F ∣ P := fun h => hP ((C.minimal P).2 h)
  have hcop := hirr.coprime_iff_not_dvd.2 fun h => hnd ((Polynomial.map_dvd_map _ hinj C.monic).1 h)
  have h := Polynomial.resultant_ne_zero _ _ hcop
  rw [Polynomial.natDegree_map_eq_of_injective hinj, Polynomial.natDegree_map_eq_of_injective hinj,
    Polynomial.resultant_map_map] at h
  exact fun h0 => h (by rw [h0, map_zero])

def bound (g : ℕ) : ℕ := (11 * g + 3) * (21 * g + 6) + 14 * g + 3

theorem growth_bound_square {G : ℕ → ℕ} (hG : good_basis_data G) (g : ℕ) : bound g ≤ G^[2000] g := by
  have h2 : g + 2 ≤ G^[2] g := hG.up (i := 1) (by simpa using hG.g_lower_bound_linear g) (by norm_num)
  have h3 : 1000 * (g + 2) ≤ G^[3] g := hG.valuation_mul_mono (hG.thousand_le_double_iterate g) h2
  have h4 : 1000 * (g + 2) * (g + 2) ≤ G^[4] g := hG.valuation_mul_mono h3 (hG.up h2 (by norm_num))
  refine le_trans ?_ (hG.up h4 (by norm_num))
  unfold bound
  nlinarith

theorem index_type_constructor (hT : Transcendental K T) (C : transcendence_cone_existence.Cone s ρ w θ u T n) (c0 : K)
    (hy : C.y = algebraMap K L c0 * T ^ C.wt) {g : ℕ} (hF : bounded_univariate_poly_of_mv g C.F)
    (D : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (h_param_power_bound : bounded_height_number_field_conditions g D) (hnum : ∀ o, bounded_univariate_poly_of_mv g (num o)) (hD0 : D ≠ 0)
    (h_derivative_extension : D.IsHomogeneous D.totalDegree) (heval : ∀ o, ring_hom_from_pq C (num o) = aeval (cone_generator_sequence C) D * cone_target_map T w o)
    (a b : ι) (ha : w a ≠ 0) (hb : w b ≠ 0) :
    ∃ (D' : MvPolynomial (Fin (n + 2)) ℤ) (p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)),
      bounded_height_number_field_conditions (bound g) D' ∧ bounded_univariate_poly_of_mv (bound g) p ∧ D' ≠ 0 ∧ D'.IsHomogeneous D'.totalDegree ∧
      ring_hom_from_pq C p * (cone_target_map T w none * cone_target_map T w (some a) * cone_target_map T w (some b)) = aeval (cone_generator_sequence C) D' := by
  classical
  obtain ⟨κ, hκ⟩ : ∃ κ : Fin (n + 2) → K, ∀ j, cone_generator_sequence C j = T * algebraMap K L (κ j) := ⟨_, cone_gen_coeff_formula C⟩
  have ht : cone_generator_sequence C = fun j => T * algebraMap K L (κ j) := funext hκ
  have aeval_homogeneous_scaling_independence_valuation : ∀ Q, ring_hom_from_pq C Q =
      Q.eval₂ (aeval (fun j => T * algebraMap K L (κ j))).toRingHom (algebraMap K L c0 * T ^ C.wt) := fun Q => by
    rw [ring_hom_from_pq, ht, hy]
  have tuple_product_eq : cone_target_map T w none * cone_target_map T w (some a) * cone_target_map T w (some b) = T * algebraMap K L (w a * w b) := by
    simp only [cone_target_map, Option.elim, map_mul]; ring
  have hD : aeval (cone_generator_sequence C) D = T ^ D.totalDegree * algebraMap K L (aeval κ D) := by
    rw [ht, aeval_homogeneous_scaling_extension h_derivative_extension]
  let P := num none * num (some a) * num (some b)
  have h_deriv_approx : ring_hom_from_pq C P = aeval (cone_generator_sequence C) D ^ 3 * (T * algebraMap K L (w a * w b)) := by
    rw [← tuple_product_eq]; simp only [P, cone_map_mul_cone_resultant_height_bounds, heval]; ring
  have h_ideal_neq : ring_hom_from_pq C P ≠ 0 := by
    rw [h_deriv_approx]
    exact mul_ne_zero (pow_ne_zero _ (cone_aeval_nonzero C hD0))
      (mul_ne_zero hT.ne_zero ((map_ne_zero _).2 (mul_ne_zero ha hb)))
  have hN := cone_resultant_nonzero C P h_ideal_neq
  obtain ⟨p1, q, fiber_product_construction, hq_bound, hqc⟩ := bezout_identity_for_irreducible_monic C.F P le_rfl le_rfl (cone_F_positive_degree C)
  have pair_weight_measure_pos : ring_hom_from_pq C C.F = 0 := (C.minimal C.F).2 dvd_rfl
  have aeval_cone_gen_resultant : aeval (cone_generator_sequence C) (C.F.resultant P C.F.natDegree P.natDegree) = ring_hom_from_pq C q * ring_hom_from_pq C P := by
    have h := congrArg (ring_hom_from_pq C) fiber_product_construction
    rw [cone_map_add, cone_map_mul_cone_resultant_height_bounds, cone_map_mul_cone_resultant_height_bounds, pair_weight_measure_pos, aeval_c_eq] at h
    rw [← h]; ring
  have coefficients_realizable_as_mvpolynomials : dehomogenization κ (C.F.resultant P C.F.natDegree P.natDegree) = weighted_substitution κ c0 C.wt q *
      Polynomial.C (aeval κ D ^ 3 * (w a * w b)) * Polynomial.X ^ (3 * D.totalDegree + 1) := by
    refine sub_eq_zero.1 (transcendental_iff.1 hT _ ?_)
    rw [map_sub, aeval_map_mvPolynomial, ← ht, aeval_cone_gen_resultant, map_mul, map_mul, weighted_substitution_eval, ← aeval_homogeneous_scaling_independence_valuation, h_deriv_approx, hD]
    simp only [Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul]
    ring
  obtain ⟨k, hk⟩ : ∃ k, homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hN
    rw [← sum_homogeneousComponent (C.F.resultant P C.F.natDegree P.natDegree)]
    exact Finset.sum_eq_zero fun i _ => h i
  have h_resultant_ne_zero : aeval κ (homogeneousComponent k (C.F.resultant P C.F.natDegree P.natDegree)) ≠ 0 := by
    intro h0
    apply cone_aeval_nonzero C hk
    rw [ht, aeval_homogeneous_scaling_extension (homogeneousComponent_isHomogeneous _ _), h0, map_zero, mul_zero]
  have h_pair_elim := congrArg (fun f => Polynomial.coeff f k) coefficients_realizable_as_mvpolynomials
  simp only [dehomogenization_coeff, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C] at h_pair_elim
  have k_at_least_three : 3 * D.totalDegree + 1 ≤ k := by
    by_contra h
    rw [if_neg h] at h_pair_elim
    exact h_resultant_ne_zero h_pair_elim
  obtain ⟨j, rfl⟩ : ∃ j, k = j + (3 * D.totalDegree + 1) := ⟨k - (3 * D.totalDegree + 1), by omega⟩
  rw [if_pos k_at_least_three, Nat.add_sub_cancel] at h_pair_elim
  have hP : bounded_univariate_poly_of_mv (10 * g + 3) P :=
    poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (by omega) (optionEquivLeft_mul_height (optionEquivLeft_mul_height (hnum none) (hnum (some a))) (hnum (some b)))
  have hS : C.F.natDegree + P.natDegree ≤ 11 * g + 3 := by have := hF.1; have := hP.1; omega
  have h_p_divides : ∀ i i', bounded_height_number_field_conditions (10 * g + 3) (Polynomial.sylvester C.F P C.F.natDegree P.natDegree i i') := by
    intro i i'
    rcases sylvester_entry_structure C.F P C.F.natDegree P.natDegree i i' with h | ⟨k', h⟩ | ⟨k', h⟩ <;> rw [h]
    · exact coeff_bound_zero_coefficient_bound_shift _
    · exact monotone_in_degree_ball_containment_algebraic_dependence (by omega) (hF.2 k')
    · exact hP.2 k'
  have h_exists_bound : (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)) ≤
      (11 * g + 3) * (21 * g + 6) := Nat.mul_le_mul hS (by omega)
  have h_sc_reaches : bounded_height_number_field_conditions ((11 * g + 3) * (21 * g + 6)) (C.F.resultant P C.F.natDegree P.natDegree) := by
    have h1 := height_matrix_det_bound _ h_p_divides
    rw [Fintype.card_fin] at h1
    exact monotone_in_degree_ball_containment_algebraic_dependence h_exists_bound h1
  have hqb : ∀ i, bounded_height_number_field_conditions ((11 * g + 3) * (21 * g + 6) + (11 * g + 3)) (q.coeff i) := by
    intro i
    obtain ⟨c, h_witness_51, hc⟩ := hqc i
    rw [hc]
    have h0 : 0 < C.F.natDegree + P.natDegree := by have := cone_F_positive_degree C; omega
    have h1 := order_bound_sum (g := (C.F.natDegree + P.natDegree) * (10 * g + 3 + (C.F.natDegree + P.natDegree)))
      (Finset.univ : Finset (Fin (C.F.natDegree + P.natDegree)))
      (fun i' => (Polynomial.sylvester C.F P C.F.natDegree P.natDegree).adjugate i' ⟨0, h0⟩ * c i') fun i' _ => by
        have h2 := height_adjugate_matrix _ h_p_divides i' ⟨0, h0⟩
        rw [Fintype.card_fin] at h2
        rcases h_witness_51 i' with h3 | h3 <;> simp only [h3, mul_zero, mul_one]
        · exact coeff_bound_zero_coefficient_bound_shift _
        · exact h2
    rw [Finset.card_univ, Fintype.card_fin] at h1
    exact monotone_in_degree_ball_containment_algebraic_dependence (by linarith) h1
  refine ⟨homogeneousComponent (j + (3 * D.totalDegree + 1)) (C.F.resultant P C.F.natDegree P.natDegree),
    weighted_homogeneous_decomp_weighted_dehomogenization_cone C.wt j q * Polynomial.C (D ^ 3), ?_, ?_, hk, ?_, ?_⟩
  · exact monotone_in_degree_ball_containment_algebraic_dependence (by unfold bound; linarith) (height_homogeneous_component h_sc_reaches _)
  · refine ⟨?_, fun i => ?_⟩
    · refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
      refine (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_).trans ((hq_bound.le.trans hF.1).trans
        (by unfold bound; nlinarith))
      rw [weighted_homogeneous_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hi), map_zero, ite_self]
    · rw [Polynomial.coeff_mul_C, weighted_homogeneous_coeff]
      have valuation_descend := pow_ball_containment_algebraic_dependence h_param_power_bound 3
      split_ifs
      · exact monotone_in_degree_ball_containment_algebraic_dependence (by unfold bound; linarith) (coeff_bound_mul_coefficient_bound_shift (height_homogeneous_component (hqb i) _) valuation_descend)
      · rw [zero_mul]; exact coeff_bound_zero_coefficient_bound_shift _
  · rw [(homogeneousComponent_isHomogeneous _ _).totalDegree hk]
    exact homogeneousComponent_isHomogeneous _ _
  · rw [cone_map_mul_cone_resultant_height_bounds, aeval_c_eq, map_pow, hD, aeval_homogeneous_scaling_independence_valuation, weighted_eval_identity, tuple_product_eq, ht,
      aeval_homogeneous_scaling_extension (homogeneousComponent_isHomogeneous _ _), h_pair_elim, pow_add]
    simp only [map_mul, map_pow]
    ring

end Cone

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction.cone_product_relation

namespace bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction

open bounded_height_framework_2.V.primcodable_structure bounded_integral_presentation.height_bounds_and_integral_closure cone_product_relation

public theorem inverse : cone_product_relation := by
  intro hW G hG _ E s g ρ n ι α β L _ _ _ _ _ _ w θ u T _ _ hsg hT C D num h_param_power_bound hnum hD0 h_derivative_extension _ heval a b ha hb
  obtain ⟨c0, hy⟩ := hW E.K L s ρ n ι α β w θ u T hT C
  have hF : bounded_univariate_poly_of_mv g C.F := ⟨C.size.2.1.1.trans hsg, fun k => monotone_in_degree_ball_containment_algebraic_dependence hsg (C.size.2.1.2 k)⟩
  obtain ⟨D', p, h1, h2, h3, h4, h5⟩ := index_type_constructor hT C c0 hy hF D num h_param_power_bound hnum hD0 h_derivative_extension heval a b ha hb
  exact ⟨D', p, monotone_in_degree_ball_containment_algebraic_dependence (growth_bound_square hG g) h1, poly_of_mv_poly_degree_monotone_number_field_approximation_and_witt_vectors_2 (growth_bound_square hG g) h2, h3, h4, h5⟩

end bounded_height_framework_2.gaussian_theta_transformations.single_map_equivalence_data.cone_transcendental_construction
