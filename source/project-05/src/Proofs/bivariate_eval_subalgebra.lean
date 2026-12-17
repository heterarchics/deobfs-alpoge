module
public import Proofs.bivariate_poly_bijection

@[expose] public section

noncomputable section
namespace bounded_height_framework.valid_construction.bivariate_transcendence_valuation
open Polynomial IntermediateField

namespace bivariate_eval_subalgebra

def eval_aeval_aeval {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (s : lie_adjoint_and_bilinear_forms[X]) : B :=
  s.eval₂ (aevalAeval t u).toRingHom w

lemma alg_hom_commutes_aeval_aeval {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →ₐ[ℚ] C) (x y : B) (p : lie_adjoint_and_bilinear_forms) : φ (aevalAeval x y p) = aevalAeval (φ x) (φ y) p := by
  have : φ.comp (aevalAeval x y) = aevalAeval (φ x) (φ y) :=
    (aevalAevalEquiv ℚ C).symm.injective (by simp)
  exact congr($this p)

lemma aeval_aeval_unfold {B : Type} [CommRing B] [Algebra ℚ B] (x y : B) (p : lie_adjoint_and_bilinear_forms) :
    aevalAeval x y p = p.eval₂ (aeval x).toRingHom y := by
  have : aevalAeval x y = (eval₂RingHom (aeval x).toRingHom y).toRatAlgHom :=
    (aevalAevalEquiv ℚ B).symm.injective (by simp)
  exact congr($this p)

lemma aevalAeval_X_identity (p : lie_adjoint_and_bilinear_forms) : aevalAeval (R := ℚ) (C X : lie_adjoint_and_bilinear_forms) X p = p := by
  have : aevalAeval (R := ℚ) (C X : lie_adjoint_and_bilinear_forms) X = AlgHom.id ℚ lie_adjoint_and_bilinear_forms :=
    (aevalAevalEquiv ℚ lie_adjoint_and_bilinear_forms).symm.injective (by simp)
  exact congr($this p)

lemma ring_homomorphism_compat_bivariate_eval_subalgebra {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ B] [Algebra ℚ C]
    (φ : B →+* C) (t u w : B) (s : lie_adjoint_and_bilinear_forms[X]) : φ (eval_aeval_aeval t u w s) = eval_aeval_aeval (φ t) (φ u) (φ w) s := by
  unfold eval_aeval_aeval
  rw [hom_eval₂]
  congr 1
  exact RingHom.ext fun p => alg_hom_commutes_aeval_aeval φ.toRatAlgHom t u p

lemma aeval_closed_in_subalgebra {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {x y : B}
    (hx : x ∈ S) (hy : y ∈ S) (p : lie_adjoint_and_bilinear_forms) : aevalAeval x y p ∈ S := by
  have := alg_hom_commutes_aeval_aeval S.val ⟨x, hx⟩ ⟨y, hy⟩ p
  simp only [Subalgebra.coe_val] at this
  exact this ▸ (aevalAeval (⟨x, hx⟩ : S) ⟨y, hy⟩ p).2

lemma subalgebra_closed {B : Type} [CommRing B] [Algebra ℚ B] (S : Subalgebra ℚ B) {t u w : B}
    (ht : t ∈ S) (hu : u ∈ S) (hw : w ∈ S) (s : lie_adjoint_and_bilinear_forms[X]) : eval_aeval_aeval t u w s ∈ S := by
  have := ring_homomorphism_compat_bivariate_eval_subalgebra S.val.toRingHom ⟨t, ht⟩ ⟨u, hu⟩ ⟨w, hw⟩ s
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
  exact this ▸ (eval_aeval_aeval (⟨t, ht⟩ : S) ⟨u, hu⟩ ⟨w, hw⟩ s).2

def linear_remainder_poly (c : lie_adjoint_and_bilinear_forms) (s : lie_adjoint_and_bilinear_forms[X]) : lie_adjoint_and_bilinear_forms[X] := C c - C X * X * s

lemma linear_remainder_eval {B : Type} [CommRing B] [Algebra ℚ B] (t u w : B) (c : lie_adjoint_and_bilinear_forms) (s : lie_adjoint_and_bilinear_forms[X]) :
    eval_aeval_aeval t u w (linear_remainder_poly c s) = aevalAeval t u c - u * w * eval_aeval_aeval t u w s := by
  simp [eval_aeval_aeval, linear_remainder_poly]

lemma relation_transfer_under_eval (f A : lie_adjoint_and_bilinear_forms) (δ : lie_adjoint_and_bilinear_forms[X]) (hA : A ≠ 0)
    (hrel : eval_aeval_aeval (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹) δ = 0)
    {Ω : Type} [Field Ω] [CharZero Ω] (x ρ : Ω) (hx : x ≠ 0) (hα : aevalAeval x ρ A ≠ 0) :
    eval_aeval_aeval (aevalAeval x ρ f) (aevalAeval x ρ A * (x * aevalAeval x ρ A)⁻¹)
      (aevalAeval x ρ (derivative f) * (x * aevalAeval x ρ A)⁻¹) δ = 0 := by
  set m : lie_adjoint_and_bilinear_forms := C X * A
  have hm0 : m ≠ 0 := mul_ne_zero (by simp) hA
  have tau_eval_bound : IsUnit (algebraMap lie_adjoint_and_bilinear_forms E m) :=
    (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr hm0 |>.isUnit
  have h_is_unit_3 : IsUnit ((aevalAeval x ρ).toRingHom m) := by
    refine Ne.isUnit ?_
    change aevalAeval x ρ (C X * A) ≠ 0
    rw [map_mul, aevalAeval_X]
    exact mul_ne_zero hx hα
  let R := Localization.Away m
  let h_ring_hom_2 : R →+* E := IsLocalization.Away.lift m tau_eval_bound
  let lift_ring_hom : R →+* Ω := IsLocalization.Away.lift m h_is_unit_3
  let κ : R := IsLocalization.Away.invSelf m
  have hκ : κ * algebraMap lie_adjoint_and_bilinear_forms R m = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := R) m
  have hE : ∀ p, h_ring_hom_2 (algebraMap lie_adjoint_and_bilinear_forms R p) = ι p := fun p => IsLocalization.lift_eq _ p
  have sym_implies : ∀ p, lift_ring_hom (algebraMap lie_adjoint_and_bilinear_forms R p) = aevalAeval x ρ p := fun p => IsLocalization.lift_eq _ p
  have h_kappa_agrees : h_ring_hom_2 κ = (ι m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← hE, ← map_mul, hκ, map_one]
  have h_inverse : lift_ring_hom κ = (aevalAeval x ρ m)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← sym_implies, ← map_mul, hκ, map_one]
  set r := eval_aeval_aeval (algebraMap lie_adjoint_and_bilinear_forms R f) (algebraMap lie_adjoint_and_bilinear_forms R A * κ)
    (algebraMap lie_adjoint_and_bilinear_forms R (derivative f) * κ) δ
  have h_aeval_map_zero : h_ring_hom_2 r = 0 := by
    rw [ring_homomorphism_compat_bivariate_eval_subalgebra]
    simpa only [map_mul, hE, h_kappa_agrees] using hrel
  have ball_membership : lift_ring_hom r = 0 := by
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (S := R) m r
    have h1 := congr(h_ring_hom_2 $hp)
    rw [map_mul, h_aeval_map_zero, zero_mul, hE] at h1
    have hp0 : p = 0 := (map_eq_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mp h1.symm
    have h2 := congr(lift_ring_hom $hp)
    rw [map_mul, hp0, map_zero, map_zero, map_pow, sym_implies] at h2
    exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero _ h_is_unit_3.ne_zero)
  rw [ring_homomorphism_compat_bivariate_eval_subalgebra] at ball_membership
  simpa only [map_mul, sym_implies, h_inverse, m, aevalAeval_X] using ball_membership

lemma valuation_of_rationals_is_one {Ω : Type} [Field Ω] [CharZero Ω] (O : ValuationSubring Ω)
    (hQ : ∀ q : ℚ, (q : Ω) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : Ω) = 1 := by
  have h1 := (O.valuation_le_one_iff _).mpr (hQ q)
  have h2 := (O.valuation_le_one_iff _).mpr (hQ q⁻¹)
  have kernel_nonzero : O.valuation (q : Ω) ≠ 0 := by simpa using hq
  rw [Rat.cast_inv, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr kernel_nonzero)).mp h2)

lemma complexify_preserves_monic {f : lie_adjoint_and_bilinear_forms} (hf : f.Monic) (hd : 1 ≤ f.natDegree) (a : ℚ) :
    (f - C (C a)).Monic ∧ (f - C (C a)).natDegree = f.natDegree := by
  refine ⟨hf.sub_of_left ?_, natDegree_sub_C⟩
  calc degree (C (C a)) ≤ 0 := degree_C_le
    _ < degree f := by
      rw [degree_eq_natDegree hf.ne_zero]
      exact_mod_cast hd

theorem newton_iteration_convergence_criterion (f A c : lie_adjoint_and_bilinear_forms) (s : lie_adjoint_and_bilinear_forms[X]) (hf : f.Monic) (hd : 1 ≤ f.natDegree)
    (hA : A ≠ 0) (hrel : aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ *
      (ι (derivative f) / (ι (C X) * ι A)) *
        eval_aeval_aeval (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s)
    (a : ℚ) (ha : (c.coeff 0).eval a ≠ 0) : valuation_ratio_condition_bivariate_transcendence_valuation (f - C (C a)) (A %ₘ (f - C (C a))) := by
  obtain ⟨hG, h_log_height_bound_12⟩ := complexify_preserves_monic hf hd a
  refine ⟨natDegree_modByMonic_lt _ hG (fun h => by
    have := congr_arg natDegree h
    rw [natDegree_one, h_log_height_bound_12] at this
    omega), ?_⟩
  intro Ω _ _ O x ρ hQ h_x_ne_zero bounded_integral_power_and_root
  have bilinear_form_add_left_pointwise_product_bilinear_shift : aevalAeval x ρ f = algebraMap ℚ Ω a := by
    rw [map_sub, aevalAeval_C, aeval_C, sub_eq_zero] at bounded_integral_power_and_root
    exact bounded_integral_power_and_root
  have infimum_related_value : aevalAeval x ρ (A %ₘ (f - C (C a))) = aevalAeval x ρ A := by
    rw [modByMonic_eq_sub_mul_div A (f - C (C a)), map_sub, map_mul, bounded_integral_power_and_root, zero_mul, sub_zero]
  have homogeneous_poly_deriv_at_zero : derivative (f - C (C a)) = derivative f := by simp
  rw [infimum_related_value, homogeneous_poly_deriv_at_zero]
  set α := aevalAeval x ρ A with h_alpha_def
  set d := aevalAeval x ρ (derivative f) with h_diff_def
  have hx0 : x ≠ 0 := fun h => h_x_ne_zero (h ▸ O.zero_mem)
  by_cases moller_character_formula : d = 0
  · simp [moller_character_formula]
  by_cases hα0 : α = 0
  · simp [hα0]
  by_contra hW
  push Not at hW
  have h_algebra_map_id : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr hA
  have h_root_eq : ι (C X) ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr (by simp)
  have linear_comb_zero : eval_aeval_aeval (ι f) (ι A * (ι (C X * A))⁻¹) (ι (derivative f) * (ι (C X * A))⁻¹)
      (linear_remainder_poly c s) = 0 := by
    have e1 : ι A * (ι (C X * A))⁻¹ = (ι (C X))⁻¹ := by
      simp only [ι, map_mul] at h_algebra_map_id h_root_eq ⊢
      field_simp
    have e2 : ι (derivative f) * (ι (C X * A))⁻¹ = ι (derivative f) / (ι (C X) * ι A) := by
      simp only [ι, map_mul, div_eq_mul_inv]
    rw [e1, e2, linear_remainder_eval, hrel, sub_self]
  have existence_special_eigenvector := relation_transfer_under_eval f A (linear_remainder_poly c s) hA linear_comb_zero x ρ hx0 hα0
  have eval_rename_sum_inr_eq_aeval_map : α * (x * α)⁻¹ = x⁻¹ := by field_simp
  have bounded_rational_projection_from_linear_map : d * (x * α)⁻¹ = (x * α / d)⁻¹ := by field_simp
  rw [← h_alpha_def, ← h_diff_def, eval_rename_sum_inr_eq_aeval_map, bounded_rational_projection_from_linear_map, bilinear_form_add_left_pointwise_product_bilinear_shift, linear_remainder_eval, sub_eq_zero] at existence_special_eigenvector
  set W := x * α / d
  set v := O.valuation
  let convergent_subring : Subalgebra ℚ Ω := { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }
  have hvx : 1 < v x := not_le.mp fun h => h_x_ne_zero ((O.valuation_le_one_iff x).mp h)
  have hvu : v x⁻¹ < 1 := by
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ hvx
  have hvw : v W⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ hW
  have hmem : ∀ z : Ω, v z ≤ 1 → z ∈ convergent_subring := fun z hz => (O.valuation_le_one_iff z).mp hz
  have hs : v (eval_aeval_aeval (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) ≤ 1 :=
    (O.valuation_le_one_iff _).mpr
      (subalgebra_closed convergent_subring (convergent_subring.algebraMap_mem a) (hmem _ hvu.le) (hmem _ hvw) s)
  have hR : v (x⁻¹ * W⁻¹ * eval_aeval_aeval (algebraMap ℚ Ω a) x⁻¹ W⁻¹ s) < 1 := by
    rw [map_mul, map_mul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mul_le_one' hvw hs)) hvu
  have hc : aevalAeval (algebraMap ℚ Ω a) x⁻¹ c = x⁻¹ * aevalAeval (algebraMap ℚ Ω a) x⁻¹ c.divX +
      (((c.coeff 0).eval a : ℚ) : Ω) := by
    conv_lhs => rw [← X_mul_divX_add c]
    rw [map_add, map_mul, aevalAeval_Y, aevalAeval_C, aeval_algebraMap_apply_eq_algebraMap_eval]
    congr 1
  have hL : v (aevalAeval (algebraMap ℚ Ω a) x⁻¹ c) = 1 := by
    rw [hc, Valuation.map_add_eq_of_lt_right, valuation_of_rationals_is_one O hQ ha]
    rw [valuation_of_rationals_is_one O hQ ha, map_mul]
    have := (O.valuation_le_one_iff _).mpr
      (aeval_closed_in_subalgebra convergent_subring (convergent_subring.algebraMap_mem a) (hmem _ hvu.le) c.divX)
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this) hvu
  rw [existence_special_eigenvector] at hL
  exact (hR.trans_eq hL.symm).false

def denumerable_subring (t u w : E) : Subring E where
  carrier := {e | ∃ c : lie_adjoint_and_bilinear_forms, c.coeff 0 ≠ 0 ∧ ∃ s : lie_adjoint_and_bilinear_forms[X], e * aevalAeval t u c = eval_aeval_aeval t u w s}
  mul_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * s₂, ?_⟩
    simp only [map_mul, eval_aeval_aeval, eval₂_mul] at hs₁ hs₂ ⊢
    linear_combination (e₂ * aevalAeval t u c₂) * hs₁ + eval₂ (aevalAeval t u).toRingHom w s₁ * hs₂
  one_mem' := ⟨1, by simp, 1, by simp [eval_aeval_aeval]⟩
  add_mem' := by
    rintro e₁ e₂ ⟨c₁, h₁, s₁, hs₁⟩ ⟨c₂, h₂, s₂, hs₂⟩
    refine ⟨c₁ * c₂, by rw [mul_coeff_zero]; exact mul_ne_zero h₁ h₂, s₁ * C c₂ + s₂ * C c₁, ?_⟩
    simp only [map_mul, eval_aeval_aeval, eval₂_mul, eval₂_add, eval₂_C] at hs₁ hs₂ ⊢
    linear_combination aevalAeval t u c₂ * hs₁ + aevalAeval t u c₁ * hs₂
  zero_mem' := ⟨1, by simp, 0, by simp [eval_aeval_aeval]⟩
  neg_mem' := by
    rintro e ⟨c, h, s, hs⟩
    exact ⟨c, h, -s, by simp only [eval_aeval_aeval, eval₂_neg] at hs ⊢; linear_combination -hs⟩

lemma mem_denumerable_subring (t u w : E) (s : lie_adjoint_and_bilinear_forms[X]) : eval_aeval_aeval t u w s ∈ denumerable_subring t u w :=
  ⟨1, by simp, s, by simp⟩

lemma inverse_aevalAeval_mem_denumerable_subring (t u w : E) {c : lie_adjoint_and_bilinear_forms} (hc : c.coeff 0 ≠ 0) (h : aevalAeval t u c ≠ 0) :
    (aevalAeval t u c)⁻¹ ∈ denumerable_subring t u w :=
  ⟨c, hc, 1, by rw [eval_aeval_aeval, eval₂_one]; exact inv_mul_cancel₀ h⟩

lemma adjoin_t_mem_denumerable_subring (t u w : E) {e : E} (he : e ∈ ℚ⟮t⟯) : e ∈ denumerable_subring t u w := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff ℚ e).mp he
  have hr : aeval t r ∈ denumerable_subring t u w := by
    simpa [eval_aeval_aeval] using mem_denumerable_subring t u w (C (C r))
  by_cases hq : aeval t q = 0
  · simp [hq]
  have zero_character_bounded_denominator : (C q : lie_adjoint_and_bilinear_forms).coeff 0 ≠ 0 := by
    rw [coeff_C_zero]
    rintro rfl
    simp at hq
  have := inverse_aevalAeval_mem_denumerable_subring t u w zero_character_bounded_denominator (by simpa using hq)
  rw [aevalAeval_C] at this
  rw [div_eq_mul_inv]
  exact Subring.mul_mem _ hr this

lemma iota_eq_aevalAeval_X_X (g : lie_adjoint_and_bilinear_forms) : ι g = aevalAeval (ι (C X)) (ι X) g := by
  have := alg_hom_commutes_aeval_aeval (algebraMap lie_adjoint_and_bilinear_forms E).toRatAlgHom (C X) X g
  rw [aevalAeval_X_identity] at this
  exact this

lemma is_algebraic_ratio_derivative (f A : lie_adjoint_and_bilinear_forms) (hf : f.Monic) (hd : 1 ≤ f.natDegree) :
    IsAlgebraic (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
      (ι (C X) * ι A / ι (derivative f)) := by
  set D := (aevalAeval (R := ℚ) (ι f) (ι (C X))).range
  have hxD : ι (C X) ∈ D := ⟨X, aevalAeval_Y _ _⟩
  have h_theta_zero : ι f ∈ D := ⟨C X, aevalAeval_X _ _⟩
  let κ : ℚ[X] →+* D := (aeval (⟨ι (C X), hxD⟩ : D)).toRingHom
  have hκ : (algebraMap D E).comp κ = (aeval (ι (C X))).toRingHom := by
    refine Polynomial.ringHom_ext (fun q => ?_) ?_
    · simp [κ]
    · simp [κ]
  have hy : IsIntegral D (ι X) := by
    refine ⟨f.map κ - C ⟨ι f, h_theta_zero⟩, (hf.map κ).sub_of_left ?_, ?_⟩
    · rw [hf.degree_map κ, degree_eq_natDegree hf.ne_zero]
      exact degree_C_le.trans_lt (by exact_mod_cast hd)
    · rw [eval₂_sub, eval₂_map, hκ, eval₂_C, ← aeval_aeval_unfold, ← iota_eq_aevalAeval_X_X]
      exact sub_eq_zero.mpr rfl
  have hint : ∀ g : lie_adjoint_and_bilinear_forms, IsIntegral D (ι g) := fun g => by
    rw [iota_eq_aevalAeval_X_X]
    exact aeval_closed_in_subalgebra ((integralClosure D E).restrictScalars ℚ)
      (isIntegral_algebraMap (x := (⟨ι (C X), hxD⟩ : D))) hy g
  have e : ι (C X) * ι A / ι (derivative f) = ι (C X * A) * (ι (derivative f))⁻¹ := by
    simp only [ι, map_mul, div_eq_mul_inv]
  rw [e]
  exact (hint _).isAlgebraic.mul (IsAlgebraic.inv_iff.mpr (hint _).isAlgebraic)

lemma X_element_in_A (f A : lie_adjoint_and_bilinear_forms) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (w : E) (V : ValuationSubring E)
    (hB : ∀ e ∈ denumerable_subring (ι f) (ι (C X))⁻¹ w, e ∈ V) (hu : V.valuation (ι (C X))⁻¹ = 1) :
    ι (C X) * ι A / ι (derivative f) ∈ V := by
  set x₁ := ι (C X)
  set t := ι f
  set z := x₁ * ι A / ι (derivative f)
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr (by simp)
  have hvx : V.valuation x₁ = 1 := by
    rw [map_inv₀, inv_eq_one] at hu
    exact hu
  let mean_width : Subalgebra ℚ E := { V.toSubring with algebraMap_mem' := fun q => hB _ (by
    simpa [eval_aeval_aeval] using mem_denumerable_subring t x₁⁻¹ w (C (C (C q)))) }
  have hxV : x₁ ∈ mean_width := (V.valuation_le_one_iff _).mp hvx.le
  have htV : t ∈ mean_width := hB _ (by simpa [eval_aeval_aeval] using mem_denumerable_subring t x₁⁻¹ w (C (C X)))
  set D := (aevalAeval (R := ℚ) t x₁).range
  have h_ideal_restrict_eq : ∀ r : D, (r : E) ∈ V := by
    rintro ⟨_, g, rfl⟩
    exact aeval_closed_in_subalgebra mean_width htV hxV g
  obtain ⟨r, hr0, hint⟩ := (is_algebraic_ratio_derivative f A hf hd).exists_integral_multiple
  let φ : D →+* V := (algebraMap D E).codRestrict V.toSubring h_ideal_restrict_eq
  have hint' : IsIntegral V (r • z) :=
    IsIntegral.map_of_comp_eq φ (RingHom.id E) (RingHom.ext fun _ => rfl) hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint'
  have h_log_deriv_eq_2 : V.valuation ((r : E) * z) ≤ 1 := by
    have e : (r : E) * z = algebraMap V E y := by rw [hy]; rfl
    rw [e]
    exact V.valuation_le_one y
  obtain ⟨g, hg⟩ := r.2
  replace hg : aevalAeval t x₁ g = r := hg
  have h_r_lt_poly_f : (r : E) ≠ 0 := fun h => hr0 (Subtype.ext h)
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact h_r_lt_poly_f (by rw [← hg, map_zero])
  set N := g.natDegree
  have hc0 : (reflect N g).coeff 0 ≠ 0 := by
    rw [coeff_reflect, revAt_le (Nat.zero_le N), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hg0
  have hcx : aevalAeval t x₁⁻¹ (reflect N g) * x₁ ^ N = r := by
    let _ := invertibleOfNonzero hx₁
    rw [← hg, aeval_aeval_unfold, aeval_aeval_unfold, ← invOf_eq_inv]
    exact eval₂_reflect_mul_pow _ _ _ _ le_rfl
  have hc : aevalAeval t x₁⁻¹ (reflect N g) ≠ 0 := fun h => h_r_lt_poly_f (by rw [← hcx, h, zero_mul])
  have hvc : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) = 1 := by
    have hm := mem_denumerable_subring t x₁⁻¹ w (C (reflect N g))
    simp only [eval_aeval_aeval, eval₂_C] at hm
    have h1 := (V.valuation_le_one_iff _).mpr (hB _ hm)
    have h2 := (V.valuation_le_one_iff _).mpr (hB _ (inverse_aevalAeval_mem_denumerable_subring t x₁⁻¹ w hc0 hc))
    have kernel_nonzero : V.valuation (aevalAeval t x₁⁻¹ (reflect N g)) ≠ 0 := by simpa using hc
    rw [map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr kernel_nonzero)).mp h2)
  have coord_i_le_k_sq : V.valuation (r : E) = 1 := by
    rw [← hcx, map_mul, map_pow, hvc, hvx, one_pow, one_mul]
  rw [map_mul, coord_i_le_k_sq, one_mul] at h_log_deriv_eq_2
  exact (V.valuation_le_one_iff _).mp h_log_deriv_eq_2

theorem exists_nonzero_aeval_annihilator (f A : lie_adjoint_and_bilinear_forms) (hf : f.Monic) (hd : 1 ≤ f.natDegree) (hA : A ≠ 0)
    (hG : derivative_valuation_bound_bivariate_transcendence_valuation f A) : ∃ c : lie_adjoint_and_bilinear_forms, c.coeff 0 ≠ 0 ∧ ∃ s : lie_adjoint_and_bilinear_forms[X],
      aevalAeval (ι f) (ι (C X))⁻¹ c = (ι (C X))⁻¹ * (ι (derivative f) / (ι (C X) * ι A)) *
        eval_aeval_aeval (ι f) (ι (C X))⁻¹ (ι (derivative f) / (ι (C X) * ι A)) s := by
  set x₁ := ι (C X)
  set t := ι f
  set u := x₁⁻¹
  set w := ι (derivative f) / (x₁ * ι A)
  set B := denumerable_subring t u w
  have hx₁ : x₁ ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr (by simp)
  have h_algebra_map_id : ι A ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr hA
  have hfy : ι (derivative f) ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective lie_adjoint_and_bilinear_forms E)).mpr fun h => ?_
    have := derivative_eq_zero.mp h
    omega
  have hzw : x₁ * ι A / ι (derivative f) * w = 1 := by
    simp only [w]
    field_simp
  have huB : u ∈ B := by simpa [eval_aeval_aeval] using mem_denumerable_subring t u w (C X)
  have hwB : w ∈ B := by simpa [eval_aeval_aeval] using mem_denumerable_subring t u w X
  by_contra hno
  push Not at hno
  let I : Ideal B := Ideal.span {⟨u * w, B.mul_mem huB hwB⟩}
  have hI : I ≠ ⊤ := by
    intro h
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (h ▸ Submodule.mem_top : (1 : B) ∈ I)
    obtain ⟨c, hc0, s, hs⟩ := e.2
    apply hno c hc0 s
    have coroot_commutes_with_other_e : (e : E) * (u * w) = 1 := congr_arg Subtype.val he
    calc aevalAeval t u c = (e * (u * w)) * aevalAeval t u c := by rw [coroot_commutes_with_other_e, one_mul]
      _ = u * w * (e * aevalAeval t u c) := by ring
      _ = u * w * eval_aeval_aeval t u w s := by rw [hs]
  obtain ⟨V, h_prod_eq_one, norm_sq_eq_2⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hB : ∀ e ∈ B, e ∈ V := fun e he => h_prod_eq_one he
  have huw : V.valuation (u * w) < 1 :=
    (V.mem_nonunits_iff).mp (norm_sq_eq_2 ⟨_, Ideal.subset_span rfl, rfl⟩)
  have hvu := (V.valuation_le_one_iff u).mpr (hB _ huB)
  have hvw := (V.valuation_le_one_iff w).mpr (hB _ hwB)
  rcases lt_or_eq_of_le hvu with hlt | heq
  · have hat : valuation_ring_contains_adjoin f V := by
      refine ⟨fun c hc => hB c (adjoin_t_mem_denumerable_subring t u w hc), fun hx => ?_⟩
      have h1 := (V.valuation_le_one_iff x₁).mpr hx
      have : V.valuation (x₁ * u) < 1 := by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hlt
      rw [mul_inv_cancel₀ hx₁, map_one] at this
      exact lt_irrefl _ this
    have hz := hG V hat
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hvw) hz
    rw [hzw, map_one] at this
    exact lt_irrefl _ this
  · rw [map_mul, heq, one_mul] at huw
    have hzV := (V.valuation_le_one_iff _).mpr (X_element_in_A f A hf hd w V hB heq)
    have : V.valuation (x₁ * ι A / ι (derivative f) * w) < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hzV) huw
    rw [hzw, map_one] at this
    exact lt_irrefl _ this

end bivariate_eval_subalgebra

theorem main_theorem_41 : bivariate_eval_subalgebra := by
  intro f A hf hd hG
  by_cases hA : A = 0
  · refine Set.Finite.subset Set.finite_empty fun a ha => ha ?_
    obtain ⟨hG', h_log_height_bound_12⟩ := bivariate_eval_subalgebra.complexify_preserves_monic hf hd a
    refine ⟨?_, fun Ω _ _ O x ρ _ _ _ => ?_⟩
    · rw [hA, zero_modByMonic, natDegree_zero, h_log_height_bound_12]
      omega
    · simp [hA]
  obtain ⟨c, hc0, s, hrel⟩ := bivariate_eval_subalgebra.exists_nonzero_aeval_annihilator f A hf hd hA hG
  exact (finite_setOfPred_isRoot hc0).subset fun a ha =>
    by_contra fun bounded_integral_power_and_root => ha (bivariate_eval_subalgebra.newton_iteration_convergence_criterion f A c s hf hd hA hrel a bounded_integral_power_and_root)

end bounded_height_framework.valid_construction.bivariate_transcendence_valuation
