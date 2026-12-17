import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace dvr_embedding_main_theorem

open Polynomial

section Digits

variable {k R : Type} [Field k] [CommRing R] (ι : k →+* R) (ϖ : R)
  (hd : ∀ x : R, ∃ c : k, ϖ ∣ x - ι c)

def slice_function (x : R) : k := (hd x).choose

theorem exists_div_by_varpa (x : R) : ϖ ∣ x - ι (slice_function ι ϖ hd x) := (hd x).choose_spec

def hensel_derivative_val_one_factorization (x : R) : R := (exists_div_by_varpa ι ϖ hd x).choose

theorem sub_eq_mul_quotient (x : R) : x - ι (slice_function ι ϖ hd x) = ϖ * hensel_derivative_val_one_factorization ι ϖ hd x :=
  (exists_div_by_varpa ι ϖ hd x).choose_spec

def iterate_residue (n : ℕ) (x : R) : k := slice_function ι ϖ hd ((hensel_derivative_val_one_factorization ι ϖ hd)^[n] x)

theorem residue_unique (hϖ : ¬IsUnit ϖ) {x : R} {a : k} (h : ϖ ∣ x - ι a) :
    slice_function ι ϖ hd x = a := by
  by_contra kernel_nonzero
  have h2 : ϖ ∣ ι (a - slice_function ι ϖ hd x) := by
    have := dvd_sub (exists_div_by_varpa ι ϖ hd x) h
    rw [map_sub]
    convert this using 1
    ring
  exact hϖ (isUnit_of_dvd_unit h2 ((sub_ne_zero.2 (Ne.symm kernel_nonzero)).isUnit.map ι))

def power_series_ratio (x : R) : PowerSeries k := PowerSeries.mk fun n => iterate_residue ι ϖ hd n x

theorem teichmuller_coeff (x : R) (i : ℕ) :
    PowerSeries.coeff i (power_series_ratio ι ϖ hd x) = iterate_residue ι ϖ hd i x :=
  PowerSeries.coeff_mk _ _

theorem dehomogenization (n : ℕ) (x : R) :
    x = (PowerSeries.trunc n (power_series_ratio ι ϖ hd x)).eval₂ ι ϖ + ϖ ^ n * (hensel_derivative_val_one_factorization ι ϖ hd)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [PowerSeries.trunc_succ, eval₂_add, eval₂_monomial, Function.iterate_succ_apply',
      teichmuller_coeff]
    have := sub_eq_mul_quotient ι ϖ hd ((hensel_derivative_val_one_factorization ι ϖ hd)^[n] x)
    unfold iterate_residue
    linear_combination ih + ϖ ^ n * this

variable [IsDomain R]

theorem coeff_matches_poly_below_degree (hϖ : ¬IsUnit ϖ) (h_varpi_ne_zero : ϖ ≠ 0) : ∀ (n : ℕ) (x : R) (p : k[X]) (y : R),
    x = p.eval₂ ι ϖ + ϖ ^ n * y → ∀ i < n, iterate_residue ι ϖ hd i x = p.coeff i := by
  intro n
  induction n with
  | zero => intro x p y _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro x p y hx i hi
    have hp : p.eval₂ ι ϖ = ϖ * p.divX.eval₂ ι ϖ + ι (p.coeff 0) := by
      conv_lhs => rw [← X_mul_divX_add p]
      simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]
    have h1 : x - ι (p.coeff 0) = ϖ * (p.divX.eval₂ ι ϖ + ϖ ^ n * y) := by
      rw [hx, hp]; ring
    have moller_character_formula : slice_function ι ϖ hd x = p.coeff 0 := residue_unique ι ϖ hd hϖ ⟨_, h1⟩
    have hs : hensel_derivative_val_one_factorization ι ϖ hd x = p.divX.eval₂ ι ϖ + ϖ ^ n * y := by
      apply mul_left_cancel₀ h_varpi_ne_zero
      rw [← sub_eq_mul_quotient, moller_character_formula, h1]
    rcases i with _ | i
    · exact moller_character_formula
    · have := ih (hensel_derivative_val_one_factorization ι ϖ hd x) p.divX y hs i (Nat.lt_of_succ_lt_succ hi)
      rw [coeff_divX] at this
      unfold iterate_residue
      rw [Function.iterate_succ_apply]
      exact this

variable (hϖ : ¬IsUnit ϖ) (h_varpi_ne_zero : ϖ ≠ 0)
include hϖ h_varpi_ne_zero

theorem teichmuller_of_constant (c : k) : power_series_ratio ι ϖ hd (ι c) = PowerSeries.C c := by
  ext i
  rw [teichmuller_coeff,
    coeff_matches_poly_below_degree ι ϖ hd hϖ h_varpi_ne_zero (i + 1) (ι c) (Polynomial.C c) 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_C, PowerSeries.coeff_C]

theorem teichmuller_of_varpa : power_series_ratio ι ϖ hd ϖ = PowerSeries.X := by
  ext i
  rw [teichmuller_coeff, coeff_matches_poly_below_degree ι ϖ hd hϖ h_varpi_ne_zero (i + 1) ϖ Polynomial.X 0 (by simp) i (Nat.lt_succ_self i),
    Polynomial.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem teichmuller_additive_teichmuller_expansion_valuation (x y : R) :
    power_series_ratio ι ϖ hd (x + y) = power_series_ratio ι ϖ hd x + power_series_ratio ι ϖ hd y := by
  ext i
  have hx := dehomogenization ι ϖ hd (i + 1) x
  have hy := dehomogenization ι ϖ hd (i + 1) y
  have := coeff_matches_poly_below_degree ι ϖ hd hϖ h_varpi_ne_zero (i + 1) (x + y)
    (PowerSeries.trunc (i + 1) (power_series_ratio ι ϖ hd x) + PowerSeries.trunc (i + 1) (power_series_ratio ι ϖ hd y))
    ((hensel_derivative_val_one_factorization ι ϖ hd)^[i + 1] x + (hensel_derivative_val_one_factorization ι ϖ hd)^[i + 1] y)
    (by rw [eval₂_add]; linear_combination hx + hy) i (Nat.lt_succ_self i)
  rw [map_add]
  simp only [teichmuller_coeff] at this ⊢
  rw [this, Polynomial.coeff_add]
  simp only [PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte, teichmuller_coeff]

theorem teichmuller_multiplicative_teichmuller_expansion_valuation (x y : R) :
    power_series_ratio ι ϖ hd (x * y) = power_series_ratio ι ϖ hd x * power_series_ratio ι ϖ hd y := by
  ext i
  have hx := dehomogenization ι ϖ hd (i + 1) x
  have hy := dehomogenization ι ϖ hd (i + 1) y
  set a := PowerSeries.trunc (i + 1) (power_series_ratio ι ϖ hd x)
  set b := PowerSeries.trunc (i + 1) (power_series_ratio ι ϖ hd y)
  set s := (hensel_derivative_val_one_factorization ι ϖ hd)^[i + 1] x
  set t := (hensel_derivative_val_one_factorization ι ϖ hd)^[i + 1] y
  have := coeff_matches_poly_below_degree ι ϖ hd hϖ h_varpi_ne_zero (i + 1) (x * y) (a * b)
    (a.eval₂ ι ϖ * t + s * b.eval₂ ι ϖ + ϖ ^ (i + 1) * s * t)
    (by rw [eval₂_mul]; linear_combination y * hx + (a.eval₂ ι ϖ + ϖ ^ (i + 1) * s) * hy)
    i (Nat.lt_succ_self i)
  rw [teichmuller_coeff, this, PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc _ _ (Nat.lt_succ_self i),
    ← Polynomial.coe_mul, Polynomial.coeff_coe]

def J : R →+* PowerSeries k where
  toFun := power_series_ratio ι ϖ hd
  map_one' := by simpa using teichmuller_of_constant ι ϖ hd hϖ h_varpi_ne_zero 1
  map_mul' := teichmuller_multiplicative_teichmuller_expansion_valuation ι ϖ hd hϖ h_varpi_ne_zero
  map_zero' := by simpa using teichmuller_of_constant ι ϖ hd hϖ h_varpi_ne_zero 0
  map_add' := teichmuller_additive_teichmuller_expansion_valuation ι ϖ hd hϖ h_varpi_ne_zero

end Digits

end dvr_embedding_main_theorem

namespace dvr_embedding_main_theorem

open scoped LaurentSeries

section l_function_analytic

variable {k : Type} [Field k]

theorem hahn_order_nonneg_of_power_series (g : PowerSeries k) : 0 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  by_cases hg : g = 0
  · simp [hg]
  · have kernel_nonzero : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
      rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
    by_contra hlt
    have hlt := not_le.1 hlt
    exact (mt HahnSeries.coeff_order_eq_zero.1 kernel_nonzero) (by simp [PowerSeries.coeff_coe, hlt])

theorem order_at_least_one (g : PowerSeries k) (hg : g ≠ 0) (h0 : PowerSeries.coeff 0 g = 0) :
    1 ≤ (HahnSeries.ofPowerSeries ℤ k g).order := by
  have kernel_nonzero : HahnSeries.ofPowerSeries ℤ k g ≠ 0 := by
    rwa [Ne, map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective]
  rw [HahnSeries.le_order_iff_forall kernel_nonzero]
  intro j hj
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · have : j = 0 := by omega
    subst this
    simpa using h0

theorem order_mul_inv_eq_zero (x : k⸨X⸩) (hx : x ≠ 0) : x.order + x⁻¹.order = 0 := by
  rw [← HahnSeries.order_mul hx (inv_ne_zero hx), mul_inv_cancel₀ hx, HahnSeries.order_one]

def padic_integral_closure (k : Type) [Field k] : ValuationSubring k⸨X⸩ where
  carrier := {x | 0 ≤ x.order}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a = 0
    · simp [h]
    by_cases h' : b = 0
    · simp [h']
    rw [HahnSeries.order_mul h h']
    omega
  one_mem' := by simp [HahnSeries.order_one]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    by_cases h : a + b = 0
    · simp [h]
    exact le_trans (le_min ha hb) (HahnSeries.min_order_le_order_add h)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [HahnSeries.order_neg] using ha
  mem_or_inv_mem' x := by
    simp only [Set.mem_ofPred_eq]
    by_cases h : x = 0
    · simp [h]
    have := order_mul_inv_eq_zero x h
    omega

theorem element_in_set_via_relation (x : k⸨X⸩) : x ∈ padic_integral_closure k ↔ 0 ≤ x.order := Iff.rfl

end l_function_analytic

theorem unit_in_valuation_subring_inv {K : Type} [Field K] {P : ValuationSubring K} {a : P}
    (h : IsUnit a) : (a : K)⁻¹ ∈ P := by
  obtain ⟨b, hb⟩ := h.exists_right_inv
  have h1 : (a : K) * b = 1 := by exact_mod_cast congrArg Subtype.val hb
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact b.2

end dvr_embedding_main_theorem

namespace dvr_embedding_main_theorem

open scoped LaurentSeries

theorem algebra_map_eq_hahn_series_C_teichmuller_expansion_valuation {k : Type} [Field k] (c : k) : algebraMap k k⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply, HahnSeries.ofPowerSeries_C]

theorem alg_hom_image_of_scalar_nonneg_order {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (c : k) :
    0 ≤ (j.toRingHom (algebraMap k K c)).order := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
  rw [algebra_map_eq_hahn_series_C_teichmuller_expansion_valuation, HahnSeries.order_C]

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem alg_hom_determines_valuation_subring (j : K →ₐ[k] k⸨X⸩) :
    ∃ P ∈ option_eval_helper k K, ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  refine ⟨(padic_integral_closure k).comap j.toRingHom, ⟨fun c => ?_, fun y hy => ?_⟩, fun f => Iff.rfl⟩
  · exact alg_hom_image_of_scalar_nonneg_order j c
  · set c := (j y).coeff 0
    set z := y - algebraMap k K c
    have hz : z ∈ (padic_integral_closure k).comap j.toRingHom := sub_mem hy (by
      exact alg_hom_image_of_scalar_nonneg_order j c)
    refine ⟨c, ?_⟩
    change ((padic_integral_closure k).comap j.toRingHom).valuation z < 1
    by_cases norm_nonneg_z : z = 0
    · rw [norm_nonneg_z, map_zero]; exact zero_lt_one
    have h := ((padic_integral_closure k).comap j.toRingHom).valuation_lt_one_iff ⟨z, hz⟩
    simp only at h
    refine h.1 ?_
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hinv := unit_in_valuation_subring_inv hu
    simp only [ValuationSubring.mem_comap, element_in_set_via_relation] at hinv hz
    have eval2_eq_upper_half : (j.toRingHom z) ≠ 0 := by simpa using norm_nonneg_z
    have hc0 : (j.toRingHom z).coeff 0 = 0 := by
      simp [z, c, HahnSeries.coeff_sub, algebra_map_eq_hahn_series_C_teichmuller_expansion_valuation, HahnSeries.C_apply]
    have h1 : 1 ≤ (j.toRingHom z).order := by
      rw [HahnSeries.le_order_iff_forall eval2_eq_upper_half]
      intro i hi
      rcases lt_or_eq_of_le (show i ≤ 0 by omega) with h2 | h2
      · exact HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le h2 hz)
      · rw [h2]; exact hc0
    have := order_mul_inv_eq_zero _ eval2_eq_upper_half
    rw [map_inv₀] at hinv
    omega

end dvr_embedding_main_theorem

namespace dvr_embedding_main_theorem

open scoped LaurentSeries

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem discrete_valuation_ring_gives_alg_hom (P : ValuationSubring K) (hP : P ∈ option_eval_helper k K)
    [IsDiscreteValuationRing P] :
    ∃ j : K →ₐ[k] k⸨X⸩, (∃ t, (j t).order = 1) ∧ ∀ f, 0 ≤ (j f).order ↔ f ∈ P := by
  obtain ⟨hk, hres⟩ := hP
  let ι : k →+* P := (algebraMap k K).codRestrict P hk
  obtain ⟨ϖ, hirr⟩ := IsDiscreteValuationRing.exists_irreducible P
  have hϖ : ¬IsUnit ϖ := hirr.not_isUnit
  have h_varpi_ne_zero : ϖ ≠ 0 := hirr.ne_zero
  have hmax : ∀ x : P, x ∈ IsLocalRing.maximalIdeal P ↔ ϖ ∣ x := fun x => by
    rw [hirr.maximalIdeal_eq, Ideal.mem_span_singleton]
  have hd : ∀ x : P, ∃ c : k, ϖ ∣ x - ι c := by
    intro x
    obtain ⟨c, hc⟩ := hres x x.2
    refine ⟨c, (hmax _).1 ((P.valuation_lt_one_iff _).2 ?_)⟩
    simpa [ι] using hc
  let multiplicative_map_structure := J ι ϖ hd hϖ h_varpi_ne_zero
  have h_teichmuller : multiplicative_map_structure ϖ = PowerSeries.X := teichmuller_of_varpa ι ϖ hd hϖ h_varpi_ne_zero
  have height_sum_bound_3 : ∀ c, multiplicative_map_structure (ι c) = PowerSeries.C c := teichmuller_of_constant ι ϖ hd hϖ h_varpi_ne_zero
  have h0 : ∀ x, PowerSeries.coeff 0 (multiplicative_map_structure x) = slice_function ι ϖ hd x := fun x => by
    show PowerSeries.coeff 0 (power_series_ratio ι ϖ hd x) = _
    rw [teichmuller_coeff]
    rfl
  have hinj : Function.Injective multiplicative_map_structure := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra kernel_nonzero
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible kernel_nonzero hirr
    rw [map_mul, map_pow, h_teichmuller] at hx
    have hc := PowerSeries.coeff_mul_X_pow (multiplicative_map_structure u) n 0
    rw [zero_add, hx, map_zero, h0] at hc
    have h_forall_k_j := exists_div_by_varpa ι ϖ hd u
    rw [← hc, map_zero, sub_zero] at h_forall_k_j
    exact hϖ (isUnit_of_dvd_unit h_forall_k_j u.isUnit)
  let g : P →+* k⸨X⸩ := (HahnSeries.ofPowerSeries ℤ k).comp multiplicative_map_structure
  have hg : Function.Injective g := HahnSeries.ofPowerSeries_injective.comp hinj
  let iterated_ratio_product : K →+* k⸨X⸩ := IsFractionRing.lift hg
  have iterated_ratio_eq_g : ∀ x : P, iterated_ratio_product (x : K) = g x := fun x => IsFractionRing.lift_algebraMap hg x
  let j : K →ₐ[k] k⸨X⸩ :=
    { iterated_ratio_product with
      commutes' := fun c => by
        change iterated_ratio_product ((ι c : P) : K) = _
        rw [iterated_ratio_eq_g, RingHom.comp_apply, height_sum_bound_3, HahnSeries.ofPowerSeries_C, algebra_map_eq_hahn_series_C_teichmuller_expansion_valuation] }
  have hj : ∀ f, j f = iterated_ratio_product f := fun _ => rfl
  refine ⟨j, ⟨(ϖ : K), ?_⟩, fun f => ⟨fun hf' => ?_, fun hf => ?_⟩⟩
  · rw [hj, iterated_ratio_eq_g, RingHom.comp_apply, h_teichmuller, HahnSeries.ofPowerSeries_X,
      HahnSeries.order_single one_ne_zero]
  · by_contra hf
    have rational_in_zmultiples_implies_zero : f ≠ 0 := fun h => hf (h ▸ P.zero_mem)
    have hfi : f⁻¹ ∈ P := (P.mem_or_inv_mem f).resolve_left hf
    let y : P := ⟨f⁻¹, hfi⟩
    have hy0 : y ≠ 0 := fun h => inv_ne_zero rational_in_zmultiples_implies_zero (congrArg Subtype.val h)
    have h_y_le_u_sq : ¬IsUnit y := fun hu => hf (by simpa [y] using unit_in_valuation_subring_inv hu)
    have hdy : slice_function ι ϖ hd y = 0 := residue_unique ι ϖ hd hϖ (by
      rw [map_zero, sub_zero]
      exact (hmax y).1 ((IsLocalRing.mem_maximalIdeal _).2 h_y_le_u_sq))
    have h1 : 1 ≤ (j f⁻¹).order := by
      change 1 ≤ (iterated_ratio_product ((y : P) : K)).order
      rw [iterated_ratio_eq_g, RingHom.comp_apply]
      exact order_at_least_one _ (fun h => hy0 (hinj (by rw [h, map_zero]))) (by rw [h0, hdy])
    have := order_mul_inv_eq_zero (j f) ((map_ne_zero j).2 rational_in_zmultiples_implies_zero)
    rw [← map_inv₀] at this
    omega
  · change 0 ≤ (iterated_ratio_product ((⟨f, hf⟩ : P) : K)).order
    rw [iterated_ratio_eq_g, RingHom.comp_apply]
    exact hahn_order_nonneg_of_power_series _

end dvr_embedding_main_theorem

theorem dvr_embedding_main_theorem : discrete_valuation_rings_and_embeddings := by
  intro k K _ _ _
  exact ⟨fun P hP _ => dvr_embedding_main_theorem.discrete_valuation_ring_gives_alg_hom P hP,
    fun j => dvr_embedding_main_theorem.alg_hom_determines_valuation_subring j⟩

end bounded_height_framework.smooth_proper_integral_curve
