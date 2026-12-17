import Proofs.valuation_order_transfer

noncomputable section

namespace bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open bounded_height_framework.height_bound_conjectures_2.Field bounded_height_framework.height_bound_conjectures_2.integral_covering_and_lifting

namespace integral_equiv_root_of_unity

theorem integral_equiv_adjoin {k E F : Type} [Field k] [CommRing E] [CommRing F] [Algebra k E]
    [Algebra k F] (g : E →ₐ[k] F) (hg : Function.Injective g) (φ x : E) :
    IsIntegral (Algebra.adjoin k {g φ}) (g x) ↔ IsIntegral (Algebra.adjoin k {φ}) x := by
  have hST : (Algebra.adjoin k {φ}).map g = Algebra.adjoin k {g φ} :=
    AlgHom.map_adjoin_singleton g φ
  let e : Algebra.adjoin k {φ} ≃ₐ[k] Algebra.adjoin k {g φ} :=
    ((Algebra.adjoin k {φ}).equivMapOfInjective g hg).trans (Subalgebra.equivOfEq _ _ hST)
  have he : ∀ s : Algebra.adjoin k {φ}, ((e s : Algebra.adjoin k {g φ}) : F) = g s :=
    fun s => rfl
  constructor
  · rintro ⟨p, hp, hpx⟩
    refine ⟨p.map (e.symm : Algebra.adjoin k {g φ} →+* Algebra.adjoin k {φ}), hp.map _, hg ?_⟩
    rw [map_zero, ← hpx, Polynomial.eval₂_map]
    change (g : E →+* F) (Polynomial.eval₂ _ x p) = _
    rw [Polynomial.hom_eval₂]
    congr 1
    ext t
    change g ((e.symm t : Algebra.adjoin k {φ}) : E) = (t : F)
    rw [← he, e.apply_symm_apply]
  · intro h
    exact IsIntegral.map_of_comp_eq (e : Algebra.adjoin k {φ} →+* Algebra.adjoin k {g φ})
      (g : E →+* F) (by ext s; rfl) h

theorem power_basis_setup_minpoly_eq {K K' : Type} [Field K] [Field K'] [Algebra K K'] {n : ℕ} {f : K} {w : K'}
    (hn : 0 < n) (h : is_root_of_minpoly_degree n f w) : minpoly K w = X ^ n - C f := by
  have : FiniteDimensional K K' := FiniteDimensional.of_finrank_pos (h.2.2 ▸ hn)
  have hw : IsIntegral K w := .of_finite K w
  have total_coeff_degree : (minpoly K w).natDegree = n := by
    rw [← IntermediateField.adjoin.finrank hw, h.2.1, IntermediateField.finrank_top', h.2.2]
  symm
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hw)
    (monic_X_pow_sub_C f hn.ne') (minpoly.dvd K w ?_) ?_
  · simp [h.1]
  · rw [natDegree_X_pow_sub_C, total_coeff_degree]

theorem derivation_conjugation_existence {K K' L : Type} [Field K] [Field K'] [Field L] [Algebra K K'] [Algebra K L]
    {n : ℕ} {f : K} {w : K'} (hn : 0 < n) (h : is_root_of_minpoly_degree n f w) (u ζ : L)
    (hu : u ^ n = algebraMap K L f) (hζ : ζ ^ n = 1) : ∃ σ : K' →ₐ[K] L, σ w = ζ * u := by
  have : FiniteDimensional K K' := FiniteDimensional.of_finrank_pos (h.2.2 ▸ hn)
  have hw : IsIntegral K w := .of_finite K w
  have htop : Algebra.adjoin K {w} = ⊤ :=
    (IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic hw.isAlgebraic).1 h.2.1
  have hgen : (PowerBasis.ofAdjoinEqTop hw htop).gen = w := PowerBasis.ofAdjoinEqTop_gen hw htop
  have hy : aeval (ζ * u) (minpoly K (PowerBasis.ofAdjoinEqTop hw htop).gen) = 0 := by
    rw [hgen, power_basis_setup_minpoly_eq hn h]
    simp [mul_pow, hζ, hu]
  exact ⟨(PowerBasis.ofAdjoinEqTop hw htop).lift (ζ * u) hy,
    (congrArg _ hgen).symm.trans ((PowerBasis.ofAdjoinEqTop hw htop).lift_gen _ hy)⟩

theorem geom_sum_primitive_root_zero {L : Type} [Field L] {n m : ℕ} {ζ : L} (hζ : IsPrimitiveRoot ζ n)
    (hm : ¬ n ∣ m) : ∑ j : Fin n, (ζ ^ m) ^ (j : ℕ) = 0 := by
  refine (Fin.sum_univ_eq_sum_range (fun j => (ζ ^ m) ^ j) n).trans ?_
  have h1 : ζ ^ m ≠ 1 := fun h => hm ((hζ.pow_eq_one_iff_dvd m).1 h)
  rw [geom_sum_eq h1, ← pow_mul, mul_comm m n, pow_mul, hζ.pow_eq_one, one_pow, sub_self,
    zero_div]

end integral_equiv_root_of_unity

theorem integral_equiv_root_of_unity : uniformly_bounded_params := by
  intro k K K' _ _ _ _ _ _ _ n f φ w a hnk h
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hnk)
  have : NeZero (n : K') :=
    ⟨by rw [← map_natCast (algebraMap k K')]; exact (_root_.map_ne_zero _).2 hnk⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure K') n
  constructor
  · intro hx i
    set s := ∑ l, a l • w ^ (l : ℕ) with hs
    set C := Algebra.adjoin k {algebraMap K (AlgebraicClosure K') φ}
    set u := algebraMap K' (AlgebraicClosure K') w
    have hu : u ^ n = algebraMap K (AlgebraicClosure K') f := by
      rw [← map_pow, h.1, ← IsScalarTower.algebraMap_apply]
    have hconj : ∀ j : Fin n, ∃ σ : K' →ₐ[K] AlgebraicClosure K', σ w = ζ ^ (j : ℕ) * u :=
      fun j => integral_equiv_root_of_unity.derivation_conjugation_existence hn h u _ hu (by rw [← pow_mul, mul_comm, pow_mul,
        hζ.pow_eq_one, one_pow])
    choose σ hσ using hconj
    have h_val_ge_one : ∀ j, IsIntegral C (σ j s) := by
      intro j
      have := (integral_equiv_root_of_unity.integral_equiv_adjoin ((σ j).restrictScalars k) (σ j).toRingHom.injective
        (algebraMap K K' φ) s).2 hx
      rw [show ((σ j).restrictScalars k) (algebraMap K K' φ) =
        algebraMap K (AlgebraicClosure K') φ from (σ j).commutes φ] at this
      exact this
    have bounded_dependence_14 : ∀ j, σ j s = ∑ l : Fin n, algebraMap K (AlgebraicClosure K') (a l) *
        (ζ ^ (j : ℕ) * u) ^ (l : ℕ) := by
      intro j
      simp only [hs, map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, map_pow, hσ j]
    have log_height_bound : ∀ j l : Fin n, ζ ^ ((j : ℕ) * (n - i)) *
        (algebraMap K (AlgebraicClosure K') (a l) * (ζ ^ (j : ℕ) * u) ^ (l : ℕ)) =
        algebraMap K (AlgebraicClosure K') (a l) * u ^ (l : ℕ) *
          (ζ ^ (n - (i : ℕ) + l)) ^ (j : ℕ) := by
      intro j l
      ring
    have hinner : ∀ l : Fin n, ∑ j : Fin n, (ζ ^ (n - (i : ℕ) + l)) ^ (j : ℕ) =
        if l = i then (n : AlgebraicClosure K') else 0 := by
      intro l
      split_ifs with hl
      · subst hl
        rw [Nat.sub_add_cancel l.2.le, hζ.pow_eq_one]
        simp
      · apply integral_equiv_root_of_unity.geom_sum_primitive_root_zero hζ
        rintro ⟨c, hc⟩
        have hi := i.2
        have linear_le_tower := l.2
        have hl' : (l : ℕ) ≠ i := fun e => hl (Fin.ext e)
        have h2 : n * c < n * 2 := by rw [← hc]; omega
        have h0 : 0 < n * c := by rw [← hc]; omega
        have norm_inv_two_complex_le_one : c < 2 := Nat.lt_of_mul_lt_mul_left h2
        interval_cases c
        · simp at h0
        · rw [mul_one] at hc
          omega
    have key : ∑ j : Fin n, ζ ^ ((j : ℕ) * (n - i)) * σ j s =
        (n : AlgebraicClosure K') * (algebraMap K (AlgebraicClosure K') (a i) * u ^ (i : ℕ)) := by
      calc ∑ j : Fin n, ζ ^ ((j : ℕ) * (n - i)) * σ j s
          = ∑ j : Fin n, ∑ l : Fin n, ζ ^ ((j : ℕ) * (n - i)) *
              (algebraMap K (AlgebraicClosure K') (a l) * (ζ ^ (j : ℕ) * u) ^ (l : ℕ)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [bounded_dependence_14 j, Finset.mul_sum]
        _ = ∑ l : Fin n, algebraMap K (AlgebraicClosure K') (a l) * u ^ (l : ℕ) *
              ∑ j : Fin n, (ζ ^ (n - (i : ℕ) + l)) ^ (j : ℕ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => log_height_bound j l
        _ = _ := by
            simp only [hinner, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            ring
    have h_is_integral_8 : IsIntegral C ζ := by
      refine ⟨X ^ n - 1, by simpa using monic_X_pow_sub_C (1 : C) hn.ne', ?_⟩
      simp [hζ.pow_eq_one]
    have scaled_bound_lower : (n : AlgebraicClosure K') ≠ 0 := by
      rw [← map_natCast (algebraMap k (AlgebraicClosure K'))]
      exact (_root_.map_ne_zero _).2 hnk
    have hint : IsIntegral C (algebraMap K (AlgebraicClosure K') (a i) * u ^ (i : ℕ)) := by
      have hrw : algebraMap K (AlgebraicClosure K') (a i) * u ^ (i : ℕ) =
          algebraMap k (AlgebraicClosure K') ((n : k)⁻¹) *
            ∑ j : Fin n, ζ ^ ((j : ℕ) * (n - i)) * σ j s := by
        rw [key, map_inv₀, map_natCast, ← mul_assoc, inv_mul_cancel₀ scaled_bound_lower, one_mul]
      rw [hrw]
      refine IsIntegral.mul ?_ (IsIntegral.sum _ fun j _ => IsIntegral.mul (h_is_integral_8.pow _) (h_val_ge_one j))
      exact isIntegral_algebraMap (R := C) (x := ⟨_, C.algebraMap_mem ((n : k)⁻¹)⟩)
    have house_pow_le_pow_house : IsIntegral C (algebraMap K (AlgebraicClosure K') (a i ^ n * f ^ (i : ℕ))) := by
      have := hint.pow n
      rwa [mul_pow, ← pow_mul, mul_comm (i : ℕ) n, pow_mul, hu,
        ← map_pow (algebraMap K (AlgebraicClosure K')),
        ← map_pow (algebraMap K (AlgebraicClosure K')),
        ← map_mul (algebraMap K (AlgebraicClosure K'))] at this
    have := (integral_equiv_root_of_unity.integral_equiv_adjoin (IsScalarTower.toAlgHom k K (AlgebraicClosure K'))
      (algebraMap K (AlgebraicClosure K')).injective φ (a i ^ n * f ^ (i : ℕ))).1
    rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at this
    exact this house_pow_le_pow_house
  · intro ha
    refine IsIntegral.sum _ fun i _ => IsIntegral.of_pow hn ?_
    have h1 := (integral_equiv_root_of_unity.integral_equiv_adjoin (IsScalarTower.toAlgHom k K K')
      (algebraMap K K').injective φ (a i ^ n * f ^ (i : ℕ))).2 (ha i)
    rw [IsScalarTower.toAlgHom_apply, IsScalarTower.toAlgHom_apply] at h1
    have h2 : (a i • w ^ (i : ℕ)) ^ n = algebraMap K K' (a i ^ n * f ^ (i : ℕ)) := by
      rw [Algebra.smul_def, mul_pow, ← pow_mul, map_mul, map_pow, map_pow, ← h.1, ← pow_mul,
        mul_comm n]
    rwa [h2]

end bounded_height_framework.height_bound_conjectures_2.mordell_heights_and_laurent_derivatives
