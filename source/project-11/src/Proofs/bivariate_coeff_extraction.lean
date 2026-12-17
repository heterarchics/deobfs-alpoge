import Mathlib
import Proofs.wronskian_coeff_derivative

noncomputable section

namespace multivariate_polynomial_homogeneous

open Polynomial

variable {R : Type} [CommRing R]

def bivariate_degree_bound_multivariate_polynomial_homogeneous (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def fin_to_nat_pair (A T : ℕ) (k : Fin ((A + 1) * (T + 1))) : ℕ × ℕ :=
  ((finProdFinEquiv.symm k).1, (finProdFinEquiv.symm k).2)

def monomial_pair_multivariate_polynomial_homogeneous (e : ℕ × ℕ) : R[X][X] := monomial e.1 (monomial e.2 1)

def coeff_pair_root_height_bounds_3 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

theorem coeff_add_multivariate_polynomial_homogeneous (P Q : R[X][X]) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (P + Q) e = coeff_pair_root_height_bounds_3 P e + coeff_pair_root_height_bounds_3 Q e := by
  simp [coeff_pair_root_height_bounds_3]

theorem coeff_neg_multivariate_polynomial_homogeneous (P : R[X][X]) (e : ℕ × ℕ) : coeff_pair_root_height_bounds_3 (-P) e = -coeff_pair_root_height_bounds_3 P e := by
  simp [coeff_pair_root_height_bounds_3]

theorem coeff_zero_multivariate_polynomial_homogeneous (e : ℕ × ℕ) : coeff_pair_root_height_bounds_3 (0 : R[X][X]) e = 0 := by
  simp [coeff_pair_root_height_bounds_3]

theorem coeff_finset_sum_multivariate_polynomial_homogeneous {ι : Type} (s : Finset ι) (f : ι → R[X][X]) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (∑ i ∈ s, f i) e = ∑ i ∈ s, coeff_pair_root_height_bounds_3 (f i) e := by
  simp [coeff_pair_root_height_bounds_3]

theorem coeff_smul_const (c : R) (P : R[X][X]) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (C (C c) * P) e = c * coeff_pair_root_height_bounds_3 P e := by
  simp [coeff_pair_root_height_bounds_3, coeff_C_mul]

theorem coeff_monomial_pair (e f : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (monomial_pair_multivariate_polynomial_homogeneous e : R[X][X]) f = if e = f then 1 else 0 := by
  obtain ⟨e₁, e₂⟩ := e
  obtain ⟨f₁, f₂⟩ := f
  by_cases h₁ : e₁ = f₁ <;> by_cases h₂ : e₂ = f₂ <;>
    simp [coeff_pair_root_height_bounds_3, monomial_pair_multivariate_polynomial_homogeneous, coeff_monomial, h₁, h₂]

theorem coeff_map_ring_hom_multivariate_polynomial_homogeneous {K : Type} [CommRing K] (φ : R →+* K) (P : R[X][X]) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (P.map (mapRingHom φ)) e = φ (coeff_pair_root_height_bounds_3 P e) := by
  simp [coeff_pair_root_height_bounds_3, coeff_map]

theorem monomial_pair_map_id {K : Type} [CommRing K] (φ : R →+* K) (e : ℕ × ℕ) :
    (monomial_pair_multivariate_polynomial_homogeneous e : R[X][X]).map (mapRingHom φ) = monomial_pair_multivariate_polynomial_homogeneous e := by
  simp [monomial_pair_multivariate_polynomial_homogeneous]

theorem fin_to_nat_pair_injective (A T : ℕ) : Function.Injective (fin_to_nat_pair A T) := by
  intro k l h
  apply finProdFinEquiv.symm.injective
  simp only [fin_to_nat_pair, Prod.mk.injEq] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

theorem fin_to_nat_pair_bounded {A T : ℕ} (k : Fin ((A + 1) * (T + 1))) :
    (fin_to_nat_pair A T k).1 ≤ A ∧ (fin_to_nat_pair A T k).2 ≤ T :=
  ⟨Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).1.2,
    Nat.lt_succ_iff.mp (finProdFinEquiv.symm k).2.2⟩

theorem exists_index_for_bidegree_pair {A T : ℕ} {e : ℕ × ℕ} (h1 : e.1 ≤ A) (h2 : e.2 ≤ T) :
    ∃ k, fin_to_nat_pair A T k = e :=
  ⟨finProdFinEquiv (⟨e.1, Nat.lt_succ_of_le h1⟩, ⟨e.2, Nat.lt_succ_of_le h2⟩),
    by simp [fin_to_nat_pair]⟩

def interp_bivariate (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) : R[X][X] :=
  ∑ k, C (C (v k)) * monomial_pair_multivariate_polynomial_homogeneous (fin_to_nat_pair A T k)

theorem coeff_interp_bivariate (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) (e : ℕ × ℕ) :
    coeff_pair_root_height_bounds_3 (interp_bivariate A T v) e = ∑ k, if fin_to_nat_pair A T k = e then v k else 0 := by
  simp only [interp_bivariate, coeff_finset_sum_multivariate_polynomial_homogeneous, coeff_smul_const, coeff_monomial_pair, mul_ite, mul_one,
    mul_zero]

theorem coeff_interp_at_index (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R)
    (k : Fin ((A + 1) * (T + 1))) :
    coeff_pair_root_height_bounds_3 (interp_bivariate A T v) (fin_to_nat_pair A T k) = v k := by
  rw [coeff_interp_bivariate, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    simp [(fin_to_nat_pair_injective A T).ne hl]
  · simp

theorem coeff_interp_out_of_range {A T : ℕ} (v : Fin ((A + 1) * (T + 1)) → R) {e : ℕ × ℕ}
    (h : ¬ (e.1 ≤ A ∧ e.2 ≤ T)) : coeff_pair_root_height_bounds_3 (interp_bivariate A T v) e = 0 := by
  rw [coeff_interp_bivariate]
  refine Finset.sum_eq_zero fun k _ => ite_eq_right_iff.mpr fun hk => absurd ?_ h
  exact hk ▸ fin_to_nat_pair_bounded k

theorem bidegree_le_iff {A T : ℕ} {P : R[X][X]} :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T P ↔ ∀ e : ℕ × ℕ, coeff_pair_root_height_bounds_3 P e ≠ 0 → e.1 ≤ A ∧ e.2 ≤ T := by
  constructor
  · rintro ⟨h₁, h₂⟩ e he
    refine ⟨not_lt.mp fun h => he ?_, not_lt.mp fun h => he ?_⟩
    · simp [coeff_pair_root_height_bounds_3, coeff_eq_zero_of_natDegree_lt (h₁.trans_lt h)]
    · exact coeff_eq_zero_of_natDegree_lt ((h₂ e.1).trans_lt h)
  · intro h
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_,
      fun i => natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_⟩
    · ext j
      by_contra hc
      exact (h (i, j) hc).1.not_gt hi
    · by_contra hc
      exact (h (i, j) hc).2.not_gt hj

theorem bidegree_le_interp (A T : ℕ) (v : Fin ((A + 1) * (T + 1)) → R) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T (interp_bivariate A T v) :=
  bidegree_le_iff.mpr fun _ he => by_contra fun h => he (coeff_interp_out_of_range v h)

theorem interp_eq_self {A T : ℕ} {P : R[X][X]} (hP : bivariate_degree_bound_multivariate_polynomial_homogeneous A T P) :
    interp_bivariate A T (fun k => coeff_pair_root_height_bounds_3 P (fin_to_nat_pair A T k)) = P := by
  ext i j
  change coeff_pair_root_height_bounds_3 _ (i, j) = coeff_pair_root_height_bounds_3 P (i, j)
  by_cases h : i ≤ A ∧ j ≤ T
  · obtain ⟨k, hk⟩ := exists_index_for_bidegree_pair (e := (i, j)) h.1 h.2
    rw [← hk, coeff_interp_at_index]
  · rw [coeff_interp_out_of_range _ h]
    by_contra hc
    exact h (bidegree_le_iff.mp hP (i, j) (Ne.symm hc))

theorem bidegree_le_zero_of_all_coeffs_zero {A T : ℕ} {P : R[X][X]} (hP : bivariate_degree_bound_multivariate_polynomial_homogeneous A T P)
    (h : ∀ k, coeff_pair_root_height_bounds_3 P (fin_to_nat_pair A T k) = 0) : P = 0 := by
  rw [← interp_eq_self hP]
  simp [h, interp_bivariate]

theorem bidegree_le_zero {A T : ℕ} : bivariate_degree_bound_multivariate_polynomial_homogeneous A T (0 : R[X][X]) :=
  ⟨by simp, fun _ => by simp⟩

theorem bidegree_le_single_monomial (e : ℕ × ℕ) : bivariate_degree_bound_multivariate_polynomial_homogeneous e.1 e.2 (monomial_pair_multivariate_polynomial_homogeneous e : R[X][X]) := by
  refine bidegree_le_iff.mpr fun f hf => ?_
  rw [coeff_monomial_pair] at hf
  split_ifs at hf with h
  · exact h ▸ ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hf

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.mono {A T A' T' : ℕ} {u : R[X][X]} (h : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) (hA : A ≤ A')
    (hT : T ≤ T') : bivariate_degree_bound_multivariate_polynomial_homogeneous A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.bidegree_le_smul {A T : ℕ} {P : R[X][X]} (c : R) (hP : bivariate_degree_bound_multivariate_polynomial_homogeneous A T P) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T (C (C c) * P) :=
  bidegree_le_iff.mpr fun e he =>
    bidegree_le_iff.mp hP e (right_ne_zero_of_mul (by rwa [coeff_smul_const] at he))

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.derivative_preserves {A T : ℕ} {u : R[X][X]} (h : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T (Polynomial.derivative u) := by
  refine ⟨(natDegree_derivative_le u).trans ((Nat.sub_le _ _).trans h.1), fun i => ?_⟩
  rw [coeff_derivative, ← C_eq_natCast, ← C_1, ← C_add]
  exact (natDegree_mul_C_le _ _).trans (h.2 _)

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.bidegree_preserved_under_coefficient_derivative {A T : ℕ} {u : R[X][X]} (h : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T (bidegree_preserved_under_coefficient_derivative u) := by
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun i => ?_⟩
  · rw [coeff_derivative_coeff_multivariate_polynomial_homogeneous, coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hj), derivative_zero]
  · rw [coeff_derivative_coeff_multivariate_polynomial_homogeneous]
    exact (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (h.2 i))

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.add {A T : ℕ} {u v : R[X][X]} (hu : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) (boolean_component_weight : bivariate_degree_bound_multivariate_polynomial_homogeneous A T v) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T (u + v) := by
  refine ⟨natDegree_add_le_of_degree_le hu.1 boolean_component_weight.1, fun i => ?_⟩
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hu.2 i) (boolean_component_weight.2 i)

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.tag_negate {A T : ℕ} {u : R[X][X]} (hu : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) : bivariate_degree_bound_multivariate_polynomial_homogeneous A T (-u) :=
  ⟨(natDegree_neg u).trans_le hu.1, fun i => by rw [coeff_neg, natDegree_neg]; exact hu.2 i⟩

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.sub_2 {A T : ℕ} {u v : R[X][X]} (hu : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) (boolean_component_weight : bivariate_degree_bound_multivariate_polynomial_homogeneous A T v) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T (u - v) := by
  rw [sub_eq_add_neg]
  exact hu.add boolean_component_weight.tag_negate

theorem bivariate_degree_bound_multivariate_polynomial_homogeneous.mul {A T A₂ T₂ : ℕ} {u v : R[X][X]} (hu : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u)
    (boolean_component_weight : bivariate_degree_bound_multivariate_polynomial_homogeneous A₂ T₂ v) : bivariate_degree_bound_multivariate_polynomial_homogeneous (A + A₂) (T + T₂) (u * v) := by
  refine ⟨natDegree_mul_le.trans (add_le_add hu.1 boolean_component_weight.1), fun i => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (add_le_add (hu.2 _) (boolean_component_weight.2 _))

def pair_coefficients_multivariate_polynomial_homogeneous (A T A' T' : ℕ) (u w : R[X][X]) :
    Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R :=
  Fin.addCases (motive := fun _ => R) (fun k => coeff_pair_root_height_bounds_3 u (fin_to_nat_pair A T k))
    (fun k => coeff_pair_root_height_bounds_3 w (fin_to_nat_pair A' T' k))

def fst_of_pair (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  interp_bivariate A T fun k => v (Fin.castAdd _ k)

def snd_of_pair (A T A' T' : ℕ) (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    R[X][X] :=
  interp_bivariate A' T' fun k => v (Fin.natAdd _ k)

section
variable {A T A' T' : ℕ}

theorem fst_pair_roundtrip {u : R[X][X]} (w : R[X][X]) (hu : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) :
    fst_of_pair A T A' T' (pair_coefficients_multivariate_polynomial_homogeneous A T A' T' u w) = u := by
  simpa only [fst_of_pair, pair_coefficients_multivariate_polynomial_homogeneous, Fin.addCases_left] using interp_eq_self hu

theorem snd_pair_roundtrip (u : R[X][X]) {w : R[X][X]} (hw : bivariate_degree_bound_multivariate_polynomial_homogeneous A' T' w) :
    snd_of_pair A T A' T' (pair_coefficients_multivariate_polynomial_homogeneous A T A' T' u w) = w := by
  simpa only [snd_of_pair, pair_coefficients_multivariate_polynomial_homogeneous, Fin.addCases_right] using interp_eq_self hw

theorem pair_roundtrip (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    pair_coefficients_multivariate_polynomial_homogeneous A T A' T' (fst_of_pair A T A' T' v) (snd_of_pair A T A' T' v) = v := by
  funext c
  refine Fin.addCases (fun k => ?_) (fun k => ?_) c <;>
    simp [pair_coefficients_multivariate_polynomial_homogeneous, fst_of_pair, snd_of_pair, coeff_interp_at_index]

theorem pair_smul_multivariate_polynomial_homogeneous (c : R) (u w : R[X][X]) :
    c • pair_coefficients_multivariate_polynomial_homogeneous A T A' T' u w = pair_coefficients_multivariate_polynomial_homogeneous A T A' T' (C (C c) * u) (C (C c) * w) := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pair_coefficients_multivariate_polynomial_homogeneous, coeff_smul_const]

theorem pair_zero_multivariate_polynomial_homogeneous : pair_coefficients_multivariate_polynomial_homogeneous A T A' T' (0 : R[X][X]) 0 = 0 := by
  funext i
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i <;> simp [pair_coefficients_multivariate_polynomial_homogeneous, coeff_zero_multivariate_polynomial_homogeneous]

theorem pair_injective_multivariate_polynomial_homogeneous {u w u' w' : R[X][X]} (hu : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u) (hw : bivariate_degree_bound_multivariate_polynomial_homogeneous A' T' w)
    (hu' : bivariate_degree_bound_multivariate_polynomial_homogeneous A T u') (hw' : bivariate_degree_bound_multivariate_polynomial_homogeneous A' T' w')
    (h : pair_coefficients_multivariate_polynomial_homogeneous A T A' T' u w = pair_coefficients_multivariate_polynomial_homogeneous A T A' T' u' w') : u = u' ∧ w = w' :=
  ⟨by rw [← fst_pair_roundtrip w hu, h, fst_pair_roundtrip w' hu'],
    by rw [← snd_pair_roundtrip u hw, h, snd_pair_roundtrip u' hw']⟩

theorem fst_satisfies_pred (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A T (fst_of_pair A T A' T' v) :=
  bidegree_le_interp _ _ _

theorem snd_satisfies_pred (v : Fin ((A + 1) * (T + 1) + (A' + 1) * (T' + 1)) → R) :
    bivariate_degree_bound_multivariate_polynomial_homogeneous A' T' (snd_of_pair A T A' T' v) :=
  bidegree_le_interp _ _ _

end

end multivariate_polynomial_homogeneous
