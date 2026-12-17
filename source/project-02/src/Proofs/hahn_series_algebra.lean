import Proofs.discriminant_fiber_algebra

noncomputable section

open Set Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {R R' : Type} [CommRing R] [CommRing R']

theorem algebra_map_hahn_series_fiber_integral_analyticity (c : R) : algebraMap R R⸨X⸩ c = HahnSeries.C c := by
  simp [HahnSeries.algebraMap_apply']

theorem algebra_map_mul_hahn_series_eq_smul (c : R) (y : R⸨X⸩) : algebraMap R R⸨X⸩ c * y = c • y := by
  rw [algebra_map_hahn_series_fiber_integral_analyticity, HahnSeries.C_mul_eq_smul]

theorem smul_mul_right_hahn_series (c : R) (y z : R⸨X⸩) : (c • y) * z = c • (y * z) := by
  rw [← algebra_map_mul_hahn_series_eq_smul, ← algebra_map_mul_hahn_series_eq_smul, mul_assoc]

theorem mul_smul_right_hahn_series (c : R) (y z : R⸨X⸩) : y * (c • z) = c • (y * z) := by
  rw [← algebra_map_mul_hahn_series_eq_smul, ← algebra_map_mul_hahn_series_eq_smul, mul_left_comm]

theorem subalgebra_smul_coe_hahn_series {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : ((c • y : A) : R⸨X⸩) = c • (y : R⸨X⸩) := by
  rw [Algebra.smul_def, Subalgebra.coe_mul, ← algebra_map_mul_hahn_series_eq_smul]
  rfl

theorem scalar_closure_of_R {A : Subalgebra R R⸨X⸩} (c : R) {y : R⸨X⸩} (hy : y ∈ A) : c • y ∈ A :=
  algebra_map_mul_hahn_series_eq_smul c y ▸ A.mul_mem (A.algebraMap_mem c) hy

theorem aeval_coe_eq {A : Subalgebra R R⸨X⸩} (φ : A) (q : R[X]) : ((aeval φ q : A) : R⸨X⸩) = aeval φ.1 q :=
  (aeval_algHom_apply A.val φ q).symm

def subalgebra_to_linear_map (A : Subalgebra R R⸨X⸩) : A →ₗ[R] R⸨X⸩ where
  toFun y := y
  map_add' _ _ := rfl
  map_smul' := subalgebra_smul_coe_hahn_series

theorem aeval_polynomial_finite_sum (φ : R⸨X⸩) {q : R[X]} {n : ℕ} (hn : q.natDegree < n) :
    aeval φ q = ∑ e ∈ Finset.range n, q.coeff e • φ ^ e := by
  rw [aeval_def, eval₂_eq_sum_range' _ hn]
  exact Finset.sum_congr rfl fun e _ => algebra_map_mul_hahn_series_eq_smul _ _

theorem coe_hahn_series {A : Subalgebra R R⸨X⸩} {k : ℕ} (c : configuration_type_transcendence_size_parameter_2 k → R) (φ f : A) : ((denominator_2 c φ f : A) : R⸨X⸩) =
    f.1 ^ k - φ.1 ^ (k + 1) + ∑ p : configuration_type_transcendence_size_parameter_2 k, c p • (φ.1 ^ (p.1.1 : ℕ) * f.1 ^ (p.1.2 : ℕ)) := by
  simp only [denominator_2, Subalgebra.coe_add, Subalgebra.coe_sub, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum,
    subalgebra_smul_coe_hahn_series, Subalgebra.coe_mul]

def pole_bound_property (m : ℤ) (y : R⸨X⸩) : Prop := ∀ n < -m, y.coeff n = 0

namespace pole_bound_property
variable {m m' : ℤ} {y z : R⸨X⸩}

theorem zero_2 : pole_bound_property m (0 : R⸨X⸩) := fun _ _ => rfl

theorem mono (h : pole_bound_property m y) (hm : m ≤ m') : pole_bound_property m' y := fun n hn => h n (by omega)

theorem add (hy : pole_bound_property m y) (hz : pole_bound_property m z) : pole_bound_property m (y + z) := fun n hn => by
  rw [HahnSeries.coeff_add, hy n hn, hz n hn, add_zero]

theorem sub_2 (hy : pole_bound_property m y) (hz : pole_bound_property m z) : pole_bound_property m (y - z) := fun n hn => by
  rw [HahnSeries.coeff_sub, hy n hn, hz n hn, sub_zero]

theorem smul (c : R) (hy : pole_bound_property m y) : pole_bound_property m (c • y) := fun n hn => by
  rw [HahnSeries.coeff_smul, hy n hn, smul_zero]

theorem growth_bound_finset_sum {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} (h : ∀ i ∈ s, pole_bound_property m (v i)) : pole_bound_property m (∑ i ∈ s, v i) :=
  Finset.sum_induction v (pole_bound_property m) (fun _ _ => add) zero_2 h

theorem mul (hy : pole_bound_property m y) (hz : pole_bound_property m' z) : pole_bound_property (m + m') (y * z) := fun n hn => by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
  by_cases h : p.1 < -m
  · exact absurd (hy _ h) h1
  · exact absurd (hz _ (by omega)) h2

theorem valuation_mul_coeff_eq (hy : pole_bound_property m y) (hz : pole_bound_property m' z) :
    (y * z).coeff (-(m + m')) = y.coeff (-m) * z.coeff (-m') := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_single (-m, -m') (fun p hp kernel_nonzero => ?_) fun h => ?_
  · obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.1 hp
    by_cases h : p.1 < -m
    · exact absurd (hy _ h) h1
    · by_cases h' : p.2 < -m'
      · exact absurd (hz _ h') h2
      · exact absurd (Prod.ext (by omega) (by omega)) kernel_nonzero
  · by_contra kernel_nonzero
    exact h (Finset.mem_antidiagonal.2 ⟨left_ne_zero_of_mul kernel_nonzero, right_ne_zero_of_mul kernel_nonzero, by simp only; omega⟩)

theorem valuation_decrease (hy : pole_bound_property m y) (h : y.coeff (-m) = 0) : pole_bound_property (m - 1) y := fun n hn => by
  rcases eq_or_ne n (-m) with rfl | kernel_nonzero
  · exact h
  · exact hy n (by omega)

theorem map (ρ : R →+* R') (hy : pole_bound_property m y) : pole_bound_property m (y.map ρ) := fun n hn => by
  rw [HahnSeries.map_coeff, hy n hn, map_zero]

end pole_bound_property

theorem valuation_order (y : R⸨X⸩) : pole_bound_property (-y.order) y := fun _ hn =>
  HahnSeries.coeff_eq_zero_of_lt_order (by simpa using hn)

theorem valuation_exists_nat (y : R⸨X⸩) : ∃ m : ℕ, pole_bound_property m y :=
  ⟨(-y.order).toNat, (valuation_order y).mono (Int.self_le_toNat _)⟩

theorem valuation_iff_le_order {m : ℤ} {y : R⸨X⸩} (hy : y ≠ 0) : pole_bound_property m y ↔ -m ≤ y.order :=
  (HahnSeries.le_order_iff_forall hy).symm

theorem valuation_eq_neg_order {m : ℤ} {y : R⸨X⸩} (hy : pole_bound_property m y) (h : y.coeff (-m) ≠ 0) : y.order = -m :=
  le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h)
    ((valuation_iff_le_order (HahnSeries.ne_zero_of_coeff_ne_zero h)).1 hy)

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra

namespace bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.leading_term_at_k
open discriminant_fiber_algebra

variable {R R' : Type} [CommRing R] [CommRing R'] {k l : ℕ} {y z : R⸨X⸩}

theorem unit_series_implies_valuation (h : leading_term_at_k k y) : pole_bound_property k y := h.2

theorem multiset_nil : leading_term_at_k 0 (1 : R⸨X⸩) :=
  ⟨by simp, fun n hn => by rw [HahnSeries.coeff_one, ite_eq_right (by simpa using hn.ne)]⟩

theorem mul (hy : leading_term_at_k k y) (hz : leading_term_at_k l z) : leading_term_at_k (k + l) (y * z) :=
  ⟨by rw [Nat.cast_add, hy.unit_series_implies_valuation.valuation_mul_coeff_eq hz.unit_series_implies_valuation, hy.1, hz.1, mul_one],
    by rw [Nat.cast_add]; exact hy.unit_series_implies_valuation.mul hz.unit_series_implies_valuation⟩

theorem pow (hy : leading_term_at_k k y) (n : ℕ) : leading_term_at_k (n * k) (y ^ n) := by
  induction n with
  | zero => simpa using multiset_nil
  | succ n ih => rw [pow_succ, add_mul, one_mul]; exact ih.mul hy

theorem map (ρ : R →+* R') (hy : leading_term_at_k k y) : leading_term_at_k k (y.map ρ) :=
  ⟨by rw [HahnSeries.map_coeff, hy.1, map_one], hy.unit_series_implies_valuation.map ρ⟩

theorem has_finite_support_add (hy : leading_term_at_k k y) (hz : pole_bound_property (k - 1) z) : leading_term_at_k k (y + z) :=
  ⟨by rw [HahnSeries.coeff_add, hy.1, hz _ (by omega), add_zero], hy.unit_series_implies_valuation.add (hz.mono (by omega))⟩

theorem map_ne_zero_2 [Nontrivial R] (hy : leading_term_at_k k y) : y ≠ 0 :=
  HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hy.1]; exact one_ne_zero)

theorem hahn_order_preserved [Nontrivial R] (hy : leading_term_at_k k y) : y.order = -k :=
  valuation_eq_neg_order hy.unit_series_implies_valuation (by rw [hy.1]; exact one_ne_zero)

theorem has_finite_support_reduce (hy : leading_term_at_k k y) (hz : pole_bound_property k z) : pole_bound_property (k - 1) (z - z.coeff (-k) • y) :=
  (hz.sub_2 (hy.unit_series_implies_valuation.smul _)).valuation_decrease (by
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, hy.1, smul_eq_mul, mul_one, sub_self])

end bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting.leading_term_at_k

namespace bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
open integral_covering_and_lifting

variable {R R' : Type} [CommRing R] [CommRing R']

def map_data (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_zero' := by ext; simp
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite ρ]
  map_add' y z := by ext; simp
  map_mul' y z := HahnSeries.map_mul ρ.toNonUnitalRingHom

theorem hahn_series_map_ring_hom_apply_hahn_series_integralize (ρ : R →+* R') (y : R⸨X⸩) : map_data ρ y = y.map ρ := rfl

theorem hahn_series_map_ring_hom_smul (ρ : R →+* R') (c : R) (y : R⸨X⸩) : map_data ρ (c • y) = ρ c • map_data ρ y := by
  ext; simp [hahn_series_map_ring_hom_apply_hahn_series_integralize]

theorem hahn_series_map_ring_hom_algebra_map (ρ : R →+* R') (c : R) :
    map_data ρ (algebraMap R R⸨X⸩ c) = algebraMap R' R'⸨X⸩ (ρ c) := by
  rw [← mul_one (algebraMap R _ c), algebra_map_mul_hahn_series_eq_smul, hahn_series_map_ring_hom_smul, map_one, ← algebra_map_mul_hahn_series_eq_smul, mul_one]

theorem hahn_series_map_ring_hom_aeval (ρ : R →+* R') (φ : R⸨X⸩) (q : R[X]) :
    map_data ρ (aeval φ q) = aeval (map_data ρ φ) (q.map ρ) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
  congr 1
  ext1 c
  exact hahn_series_map_ring_hom_algebra_map ρ c

section Echelon
variable {ι : Type*} {s : Finset ι} {v : ι → R⸨X⸩} {w : ι → ℕ} {c : ι → R} {m : ℤ}

theorem finite_support_linear_combination (frame_derivative_formula : ∀ i ∈ s, leading_term_at_k (w i) (v i)) (hc : ∀ i ∈ s, m < w i → c i = 0) :
    pole_bound_property m (∑ i ∈ s, c i • v i) := pole_bound_property.growth_bound_finset_sum fun i hi => by
  by_cases h : m < w i
  · rw [hc i hi h, zero_smul]; exact pole_bound_property.zero_2
  · exact ((frame_derivative_formula i hi).unit_series_implies_valuation.mono (not_lt.1 h)).smul _

theorem coeff_finset_sum_smul (hw : InjOn w s) (frame_derivative_formula : ∀ i ∈ s, leading_term_at_k (w i) (v i)) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, w i < w j → c j = 0) : (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = c i := by
  rw [HahnSeries.coeff_sum, Finset.sum_eq_single_of_mem i hi]
  · rw [HahnSeries.coeff_smul, (frame_derivative_formula i hi).1, smul_eq_mul, mul_one]
  · intro j hj kernel_nonzero
    rw [HahnSeries.coeff_smul]
    rcases lt_trichotomy (w i) (w j) with h | h | h
    · rw [hc j hj h, zero_smul]
    · exact absurd (hw hi hj h).symm kernel_nonzero
    · rw [(frame_derivative_formula j hj).2 _ (by omega), smul_zero]

theorem coeff_vanishing_implies_coeff_zero (hw : InjOn w s) (frame_derivative_formula : ∀ i ∈ s, leading_term_at_k (w i) (v i))
    (h : ∀ i ∈ s, m < w i → (∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0) : ∀ i ∈ s, m < w i → c i = 0 := by
  classical
  by_contra kernel_nonzero
  push Not at kernel_nonzero
  obtain ⟨i, hi, hmax⟩ := (s.filter fun i => m < w i ∧ c i ≠ 0).exists_max_image w
    (let ⟨i, h1, h2⟩ := kernel_nonzero; ⟨i, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  obtain ⟨hi, hm, hc⟩ := Finset.mem_filter.1 hi
  refine hc ((coeff_finset_sum_smul hw frame_derivative_formula hi fun j hj hlt => ?_).symm.trans (h i hi hm))
  by_contra hj'
  exact absurd (hmax j (Finset.mem_filter.2 ⟨hj, by omega, hj'⟩)) (not_le.2 hlt)

theorem finite_support_sum_implies_coeff_zero (hw : InjOn w s) (frame_derivative_formula : ∀ i ∈ s, leading_term_at_k (w i) (v i))
    (h : pole_bound_property m (∑ j ∈ s, c j • v j)) : ∀ i ∈ s, m < w i → c i = 0 :=
  coeff_vanishing_implies_coeff_zero hw frame_derivative_formula fun _ _ hm => h _ (by omega)

theorem linear_independence_of_finite_support (hw : InjOn w s) (frame_derivative_formula : ∀ i ∈ s, leading_term_at_k (w i) (v i))
    (h : ∑ j ∈ s, c j • v j = 0) : ∀ i ∈ s, c i = 0 := fun i hi =>
  finite_support_sum_implies_coeff_zero (m := -1) hw frame_derivative_formula (h ▸ pole_bound_property.zero_2) i hi (by omega)

theorem exists_coefficient_adjustment (hw : InjOn w s) (frame_derivative_formula : ∀ i ∈ s, leading_term_at_k (w i) (v i)) (z : R⸨X⸩) :
    ∃ c : ι → R, ∀ i ∈ s, (z + ∑ j ∈ s, c j • v j).coeff (-(w i : ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on_max_value w generalizing z with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha hmax ih =>
    have hva := frame_derivative_formula a (Finset.mem_insert_self a s)
    have hvs : ∀ i ∈ s, leading_term_at_k (w i) (v i) := fun i hi => frame_derivative_formula i (Finset.mem_insert_of_mem hi)
    obtain ⟨c, hc⟩ := ih (hw.mono (by simp)) hvs (z + (-z.coeff (-(w a : ℤ))) • v a)
    refine ⟨Function.update c a (-z.coeff (-(w a : ℤ))), fun i hi => ?_⟩
    rw [Finset.sum_insert ha, Function.update_self, ← add_assoc,
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)]]
    rcases Finset.mem_insert.1 hi with rfl | hi
    · have hlt : ∀ j ∈ s, (w i : ℤ) - 1 < w j → c j = 0 := fun j hj h => absurd
        (hw (Finset.mem_insert_of_mem hj) (Finset.mem_insert_self i s) (by have := hmax j hj; omega))
        (ne_of_mem_of_not_mem hj ha)
      rw [HahnSeries.coeff_add, finite_support_linear_combination hvs hlt _ (by omega), HahnSeries.coeff_add, HahnSeries.coeff_smul,
        hva.1, smul_eq_mul, mul_one, add_neg_cancel, add_zero]
    · exact hc i hi

end Echelon

theorem coeff_vec_monic {d : ℕ} (b : Fin d → ℂ) : (pad_with_N b).Monic :=
  monic_X_pow_add (degree_sum_fin_lt b)

theorem interp_poly_degree {d : ℕ} (b : Fin d → ℂ) : (pad_with_N b).natDegree = d := by
  rw [pad_with_N, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact degree_sum_fin_lt b

theorem interp_poly_coeff_root_continuity_and_factorization {d : ℕ} (b : Fin d → ℂ) (i : Fin d) : (pad_with_N b).coeff i = b i := by
  rw [pad_with_N, coeff_add, coeff_X_pow, ite_eq_right i.2.ne, zero_add, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_C_mul_X_pow, ite_eq_right fun h => hj (Fin.ext h).symm]
  · simp

theorem coeff_vec_left_inverse {d : ℕ} {D : ℂ[X]} (hD : D.Monic) (hd : D.natDegree = d) :
    pad_with_N (fun i : Fin d => D.coeff i) = D := by
  subst hd
  conv_rhs => rw [hD.as_sum]
  rw [pad_with_N, Finset.sum_range fun i => C (D.coeff i) * X ^ i]

theorem coeff_vec_injective {d : ℕ} : Function.Injective (pad_with_N : (Fin d → ℂ) → ℂ[X]) := fun b b' h =>
  funext fun i => by rw [← interp_poly_coeff_root_continuity_and_factorization b, h, interp_poly_coeff_root_continuity_and_factorization]

section Gaps
variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ γ' : ℕ}

theorem order_gap_property.unique_2 (h : order_gap_property A γ) (h' : order_gap_property A γ') : γ = γ' :=
  Nat.cast_injective (h.2.symm.trans h'.2)

theorem order_gap_property.maps_to_zero (h : order_gap_property A γ) {y : ℂ⸨X⸩} (hy : y ∈ A) (h0 : pole_bound_property (-1) y) : y = 0 := by
  by_contra kernel_nonzero
  have h1 := (valuation_iff_le_order kernel_nonzero).1 h0
  have h2 := h.1 y hy
  omega

theorem order_neq_neg_iff {j : ℕ} : (∀ y ∈ A, y.order ≠ -j) ↔ ¬∃ y ∈ A, leading_term_at_k j y := by
  refine ⟨fun h ⟨y, hy, hm⟩ => h y hy hm.hahn_order_preserved, fun h y hy e => h ?_⟩
  rcases eq_or_ne y 0 with rfl | kernel_nonzero
  · obtain rfl : j = 0 := by simpa using e.symm
    exact ⟨1, A.one_mem, leading_term_at_k.multiset_nil⟩
  · have hc : y.coeff (-j) ≠ 0 := fun e' => kernel_nonzero (HahnSeries.coeff_order_eq_zero.1 (e ▸ e'))
    refine ⟨(y.coeff (-j))⁻¹ • y, scalar_closure_of_R _ hy, ?_, pole_bound_property.smul _ ((valuation_iff_le_order kernel_nonzero).2 e.ge)⟩
    rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc]

theorem alg_hom_aeval_eval_discriminant_fiber_algebra (x : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) : x (aeval φ q) = q.eval (x φ) := by
  rw [← aeval_algHom_apply, coe_aeval_eq_eval]

end Gaps

end bounded_height_framework.height_bound_conjectures_2.discriminant_fiber_algebra
