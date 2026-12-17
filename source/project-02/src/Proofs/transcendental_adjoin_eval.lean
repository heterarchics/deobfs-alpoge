import Proofs.derivation_presentation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data



namespace transcendental_adjoin_evaluation

open Polynomial IntermediateField

section Level

variable {E L : Type} [Field E] [Field L] [Algebra E L]

theorem nonzero_when_either_nonzero {x : L} (hx : Transcendental E x) {n : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range n, c j ≠ 0) :
    ∑ j ∈ Finset.range n, algebraMap E L (c j) * x ^ j ≠ 0 := by
  obtain ⟨ring_int_embedding, hj0, hcj⟩ := hc
  intro h
  apply hx
  refine ⟨∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j, fun h0 => hcj ?_, ?_⟩
  · have := congrArg (fun P : E[X] => P.coeff ring_int_embedding) h0
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, hj0] using this
  · simpa [map_sum] using h

@[reducible] def adjoin_simple_algebra (x : L) : Algebra E[X] E⟮x⟯ :=
  (aeval (AdjoinSimple.gen E x)).toRingHom.toAlgebra

attribute [local instance] adjoin_simple_algebra

theorem algebraMap_poly_eq_aeval (x : L) (p : E[X]) :
    ((algebraMap E[X] E⟮x⟯ p : E⟮x⟯) : L) = aeval x p :=
  (aeval_algHom_apply (E⟮x⟯).val (AdjoinSimple.gen E x) p).symm

theorem ring_is_fraction_ring {x : L} (hx : Transcendental E x) : IsFractionRing E[X] E⟮x⟯ := by
  have inj : Function.Injective (algebraMap E[X] E⟮x⟯) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    by_contra kernel_nonzero
    exact hx ⟨p, kernel_nonzero, by rw [← algebraMap_poly_eq_aeval, hp]; rfl⟩
  have : FaithfulSMul E[X] E⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  refine IsFractionRing.of_field E[X] E⟮x⟯ fun z => ?_
  obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff E (z : L)).mp z.2
  refine ⟨r, s, Subtype.ext ?_⟩
  rw [IntermediateField.coe_div, algebraMap_poly_eq_aeval, algebraMap_poly_eq_aeval]
  exact h

theorem analytic_clear_denominator {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) (F : E[X][X])
    (h0 : F.coeff 0 ≠ 0) {D : ℕ} (hD : ∀ i, (F.coeff i).natDegree ≤ D)
    (hF : F.eval₂ (aeval x).toRingHom y = 0) :
    ∃ p q : E[X], q ≠ 0 ∧ p.natDegree ≤ D ∧ q.natDegree ≤ D ∧ aeval x q * y = aeval x p := by
  have := ring_is_fraction_ring hx
  set r : E⟮x⟯ := ⟨y, hy⟩ with h_r_def
  have hr : aeval r F = 0 := by
    apply Subtype.val_injective
    have h1 := Polynomial.hom_eval₂ F (algebraMap E[X] E⟮x⟯) (E⟮x⟯).val.toRingHom r
    have h2 : (E⟮x⟯).val.toRingHom.comp (algebraMap E[X] E⟮x⟯) = (aeval x).toRingHom :=
      RingHom.ext fun p => algebraMap_poly_eq_aeval x p
    rw [h2] at h1
    show (E⟮x⟯).val.toRingHom (aeval r F) = (E⟮x⟯).val.toRingHom 0
    rw [map_zero, aeval_def]
    exact h1.trans hF
  have hnum := num_dvd_of_is_root (A := E[X]) hr
  have hden := den_dvd_of_is_root (A := E[X]) hr
  have hF0 : F ≠ 0 := fun h => h0 (by simp [h])
  refine ⟨IsFractionRing.num E[X] r, IsFractionRing.den E[X] r,
    nonZeroDivisors.coe_ne_zero _, (natDegree_le_of_dvd hnum h0).trans (hD 0),
    (natDegree_le_of_dvd hden (leadingCoeff_ne_zero.mpr hF0)).trans (hD _), ?_⟩
  have h3 := IsFractionRing.mk'_num_den' E[X] r
  have hd : algebraMap E[X] E⟮x⟯ (IsFractionRing.den E[X] r) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsFractionRing.den E[X] r).2
  rw [div_eq_iff hd] at h3
  have h4 := congrArg (fun z : E⟮x⟯ => (z : L)) h3
  simp only [IntermediateField.coe_mul, algebraMap_poly_eq_aeval] at h4
  rw [mul_comm, h4]

theorem clear {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) :
    ∃ F : E[X][X], F.coeff 0 ≠ 0 ∧ F.eval₂ (aeval x).toRingHom y = 0 := by
  have := ring_is_fraction_ring hx
  let : Algebra E[X] L := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower E[X] E⟮x⟯ L :=
    IsScalarTower.of_algebraMap_eq fun p => (algebraMap_poly_eq_aeval x p).symm
  obtain ⟨G, hG, h_g_exists_2⟩ := (IsFractionRing.isAlgebraic_iff E[X] E⟮x⟯ L).mpr hy
  obtain ⟨H, hGH, hH⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  refine ⟨H, ?_, ?_⟩
  · rwa [map_zero, sub_zero, X_dvd_iff] at hH
  · rw [hGH, map_zero, sub_zero, map_mul, map_pow, aeval_X] at h_g_exists_2
    have := (mul_eq_zero.mp h_g_exists_2).resolve_left (pow_ne_zero _ hy0)
    rw [aeval_def] at this
    exact this

end Level

section Sums

variable {E L : Type} [Field E] [Field L] [Algebra E L]

def eval_poly_sum (D : ℕ) (c : ℕ → E) (x : L) : L :=
  ∑ j ∈ Finset.range (D + 1), algebraMap E L (c j) * x ^ j

def singletons_iInf (d D : ℕ) (c : ℕ × ℕ → E) (x y : L) : L :=
  ∑ nat_log_eval ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1), algebraMap E L (c nat_log_eval) * x ^ nat_log_eval.2 * y ^ nat_log_eval.1

theorem nonzero_poly_eval_transcendental {x : L} (hx : Transcendental E x) {D : ℕ} {c : ℕ → E}
    (hc : ∃ j ∈ Finset.range (D + 1), c j ≠ 0) : eval_poly_sum D c x ≠ 0 :=
  nonzero_when_either_nonzero hx hc

theorem poly_eval_in_adjoin (D : ℕ) (c : ℕ → E) (x : L) : eval_poly_sum D c x ∈ E⟮x⟯ :=
  sum_mem fun _ _ =>
    mul_mem (IntermediateField.algebraMap_mem _ _) (pow_mem (mem_adjoin_simple_self E x) _)

theorem aeval_eq_sum_x {D : ℕ} (p : E[X]) (hp : p.natDegree ≤ D) (x : L) :
    aeval x p = eval_poly_sum D (fun j => p.coeff j) x := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp only [eval_poly_sum, Algebra.smul_def]

theorem exists_bilinear_vanishing {x : L} (hx : Transcendental E x) {y : L} (hy0 : y ≠ 0)
    (hy : IsAlgebraic E⟮x⟯ y) : ∃ (d D : ℕ) (c : ℕ × ℕ → E),
      (∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0) ∧ singletons_iInf d D c x y = 0 := by
  obtain ⟨F, h0, hF⟩ := clear hx hy0 hy
  have hle : ∀ i ∈ Finset.range (F.natDegree + 1), (F.coeff i).natDegree ≤
      (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree :=
    fun i hi => Finset.le_sup (f := fun i => (F.coeff i).natDegree) hi
  refine ⟨F.natDegree, (Finset.range (F.natDegree + 1)).sup fun i => (F.coeff i).natDegree,
    fun nat_log_eval => (F.coeff nat_log_eval.1).coeff nat_log_eval.2, ⟨(F.coeff 0).natDegree,
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hle 0 (by simp))),
      leadingCoeff_ne_zero.mpr h0⟩, ?_⟩
  rw [eval₂_eq_sum_range] at hF
  rw [← hF, singletons_iInf, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_eq_sum_x _ (hle i hi), eval_poly_sum,
    Finset.sum_mul]

theorem reduce_bilinear_to_univariate {x : L} (hx : Transcendental E x) {y : L} (hy : y ∈ E⟮x⟯) {d D : ℕ}
    {c : ℕ × ℕ → E} (h0 : ∃ j ∈ Finset.range (D + 1), c (0, j) ≠ 0)
    (hs : singletons_iInf d D c x y = 0) : ∃ α β : ℕ → E,
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ eval_poly_sum D β x * y = eval_poly_sum D α x := by
  obtain ⟨ring_int_embedding, hj0, hc0⟩ := h0
  set s := Finset.range (d + 1) ×ˢ Finset.range (D + 1)
  set F : E[X][X] := ∑ nat_log_eval ∈ s, Polynomial.C (monomial nat_log_eval.2 (c nat_log_eval)) * Polynomial.X ^ nat_log_eval.1 with h_squared_norm_bound
  have hcoeff : ∀ i, F.coeff i = ∑ nat_log_eval ∈ s, if i = nat_log_eval.1 then monomial nat_log_eval.2 (c nat_log_eval) else 0 := by
    intro i
    simp only [h_squared_norm_bound, finsetSum_coeff, coeff_C_mul_X_pow]
  have hD : ∀ i, (F.coeff i).natDegree ≤ D := by
    intro i
    rw [hcoeff]
    refine natDegree_sum_le_of_forall_le _ _ fun nat_log_eval hij => ?_
    split_ifs
    · exact (natDegree_monomial_le _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hij).2))
    · simp
  have hF0 : F.coeff 0 ≠ 0 := by
    intro h
    apply hc0
    have h' := congrArg (fun P : E[X] => P.coeff ring_int_embedding) h
    simp only [hcoeff, finsetSum_coeff, coeff_zero] at h'
    rw [Finset.sum_eq_single (0, ring_int_embedding)] at h'
    · simpa using h'
    · rintro ⟨i, j⟩ _ kernel_nonzero
      split_ifs with hi
      · subst hi
        rw [coeff_monomial]
        exact ite_eq_right_iff.mpr fun h => (kernel_nonzero (by simp only at h; rw [h])).elim
      · simp
    · intro hn
      exact absurd (Finset.mem_product.mpr ⟨by simp, hj0⟩) hn
  have factorization_eq_2 : F.eval₂ (aeval x).toRingHom y = 0 := by
    rw [← hs, h_squared_norm_bound, eval₂_finsetSum, singletons_iInf]
    refine Finset.sum_congr rfl fun nat_log_eval _ => ?_
    simp [aeval_monomial]
  obtain ⟨p, q, zero_character_bounded_denominator, hp, hq, h⟩ := analytic_clear_denominator hx hy F hF0 hD factorization_eq_2
  refine ⟨fun j => p.coeff j, fun j => q.coeff j, ⟨q.natDegree,
    Finset.mem_range.mpr (Nat.lt_succ_of_le hq), leadingCoeff_ne_zero.mpr zero_character_bounded_denominator⟩, ?_⟩
  rw [← aeval_eq_sum_x q hq, ← aeval_eq_sum_x p hp, h]

end Sums

section Limit

variable {𝒰 : Ultrafilter ℕ} {E L : ℕ → Type} [∀ k, Field (E k)] [∀ k, Field (L k)]
  [∀ k, Algebra (E k) (L k)] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {e : (∀ k, E k) →+* K} {ℓ : (∀ k, L k) →+* Ω}

theorem ultralimit_nonzero_eventually {F : ℕ → Type} [∀ k, Field (F k)] {M : Type} [Field M]
    {f : (∀ k, F k) →+* M} (hf : ultraproduct_ring_homomorphism 𝒰 f) {w : ∀ k, F k} (h : f w ≠ 0) :
    ∀ᶠ k in 𝒰, w k ≠ 0 :=
  Ultrafilter.eventually_not.mpr fun h' => h ((hf.2 w).mpr h')

theorem eval_poly_sum_commutes_with_ultralimit (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (D : ℕ) (c : ℕ → ∀ k, E k) (x : ∀ k, L k) :
    ℓ (fun k => eval_poly_sum D (fun j => c j k) (x k)) = eval_poly_sum D (fun j => e (c j)) (ℓ x) := by
  have : (fun k => eval_poly_sum D (fun j => c j k) (x k)) =
      ∑ j ∈ Finset.range (D + 1), (fun k => algebraMap (E k) (L k) (c j k)) * x ^ j := by
    funext k
    simp [eval_poly_sum, Finset.sum_apply]
  rw [this, map_sum, eval_poly_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, hc]

theorem eval_two_var_sum_commutes_with_ultralimit (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (d D : ℕ) (c : ℕ × ℕ → ∀ k, E k) (x y : ∀ k, L k) :
    ℓ (fun k => singletons_iInf d D (fun nat_log_eval => c nat_log_eval k) (x k) (y k)) =
      singletons_iInf d D (fun nat_log_eval => e (c nat_log_eval)) (ℓ x) (ℓ y) := by
  have : (fun k => singletons_iInf d D (fun nat_log_eval => c nat_log_eval k) (x k) (y k)) =
      ∑ nat_log_eval ∈ Finset.range (d + 1) ×ˢ Finset.range (D + 1),
        (fun k => algebraMap (E k) (L k) (c nat_log_eval k)) * x ^ nat_log_eval.2 * y ^ nat_log_eval.1 := by
    funext k
    simp [singletons_iInf, Finset.sum_apply]
  rw [this, map_sum, singletons_iInf]
  refine Finset.sum_congr rfl fun nat_log_eval _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow, hc]

theorem transcendence_preserved_by_ultralimit (he : ultraproduct_ring_homomorphism 𝒰 e) (hℓ : ultraproduct_ring_homomorphism 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) : Transcendental K (ℓ x) := by
  rintro ⟨P, hP, hPx⟩
  set c : ℕ → ∀ k, E k := fun j => Function.surjInv he.1 (P.coeff j)
  have hce : ∀ j, e (c j) = P.coeff j := fun j => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => eval_poly_sum P.natDegree (fun j => c j k) (x k)) = 0 := by
    rw [eval_poly_sum_commutes_with_ultralimit hc, ← hPx, aeval_eq_sum_x P le_rfl]
    simp only [hce]
  have h2 : ∀ᶠ k in 𝒰, c P.natDegree k ≠ 0 :=
    ultralimit_nonzero_eventually he (by rw [hce]; exact leadingCoeff_ne_zero.mpr hP)
  obtain ⟨k, from_membership, transfer_prop_a⟩ := (((hℓ.2 _).mp h1).and h2).exists
  exact nonzero_poly_eval_transcendental (hx k) ⟨P.natDegree, Finset.self_mem_range_succ _, transfer_prop_a⟩ from_membership

theorem alg_elem_in_adjoined_field (he : ultraproduct_ring_homomorphism 𝒰 e) (hℓ : ultraproduct_ring_homomorphism 𝒰 ℓ)
    (hc : ∀ w, algebraMap K Ω (e w) = ℓ fun k => algebraMap (E k) (L k) (w k))
    (x : ∀ k, L k) (hx : ∀ k, Transcendental (E k) (x k)) (w : ∀ k, L k)
    (hw : ∀ k, w k ∈ (E k)⟮x k⟯) (halg : IsAlgebraic K⟮ℓ x⟯ (ℓ w)) : ℓ w ∈ K⟮ℓ x⟯ := by
  by_cases hw0 : ℓ w = 0
  · rw [hw0]
    exact zero_mem _
  have hxK := transcendence_preserved_by_ultralimit he hℓ hc x hx
  obtain ⟨d, D, c, ⟨ring_int_embedding, hj0, hc0⟩, hs⟩ := exists_bilinear_vanishing hxK hw0 halg
  set a : ℕ × ℕ → ∀ k, E k := fun nat_log_eval => Function.surjInv he.1 (c nat_log_eval)
  have hae : ∀ nat_log_eval, e (a nat_log_eval) = c nat_log_eval := fun nat_log_eval => Function.surjInv_eq he.1 _
  have h1 : ℓ (fun k => singletons_iInf d D (fun nat_log_eval => a nat_log_eval k) (x k) (w k)) = 0 := by
    rw [eval_two_var_sum_commutes_with_ultralimit hc]
    simpa only [hae] using hs
  have h2 : ∀ᶠ k in 𝒰, a (0, ring_int_embedding) k ≠ 0 := ultralimit_nonzero_eventually he (by rw [hae]; exact hc0)
  have hS := ((hℓ.2 _).mp h1).and h2
  have hex : ∀ k, ∃ α β : ℕ → E k,
      (singletons_iInf d D (fun nat_log_eval => a nat_log_eval k) (x k) (w k) = 0 ∧ a (0, ring_int_embedding) k ≠ 0) →
      (∃ j ∈ Finset.range (D + 1), β j ≠ 0) ∧ eval_poly_sum D β (x k) * w k = eval_poly_sum D α (x k) := by
    intro k
    by_cases hk : singletons_iInf d D (fun nat_log_eval => a nat_log_eval k) (x k) (w k) = 0 ∧ a (0, ring_int_embedding) k ≠ 0
    · obtain ⟨α, β, h⟩ := reduce_bilinear_to_univariate (hx k) (hw k) ⟨ring_int_embedding, hj0, hk.2⟩ hk.1
      exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose α β hαβ using hex
  have hS' : ∀ᶠ k in 𝒰, (∃ j ∈ Finset.range (D + 1), β k j ≠ 0) ∧
      eval_poly_sum D (β k) (x k) * w k = eval_poly_sum D (α k) (x k) := hS.mono fun k hk => hαβ k hk
  have hq : eval_poly_sum D (fun j => e (fun k => β k j)) (ℓ x) ≠ 0 := by
    refine nonzero_poly_eval_transcendental hxK ?_
    by_contra cubic_diophantine_bound_for_helper_fn
    push Not at cubic_diophantine_bound_for_helper_fn
    have hz : ∀ᶠ k in 𝒰, ∀ j ∈ Finset.range (D + 1), β k j = 0 :=
      (Filter.eventually_all_finset _).mpr fun j hj => (he.2 _).mp (cubic_diophantine_bound_for_helper_fn j hj)
    obtain ⟨k, from_membership, transfer_prop_a⟩ := (hS'.and hz).exists
    obtain ⟨j, hj, kernel_nonzero⟩ := from_membership.1
    exact kernel_nonzero (transfer_prop_a j hj)
  have heq : eval_poly_sum D (fun j => e (fun k => β k j)) (ℓ x) * ℓ w =
      eval_poly_sum D (fun j => e (fun k => α k j)) (ℓ x) := by
    rw [← eval_poly_sum_commutes_with_ultralimit hc D (fun j k => β k j), ← eval_poly_sum_commutes_with_ultralimit hc D (fun j k => α k j), ← map_mul,
      ← sub_eq_zero, ← map_sub]
    exact (hℓ.2 _).mpr (hS'.mono fun k hk => sub_eq_zero.mpr hk.2)
  rw [mul_comm, ← eq_div_iff hq] at heq
  rw [heq]
  exact div_mem (poly_eval_in_adjoin _ _ _) (poly_eval_in_adjoin _ _ _)

end Limit

end transcendental_adjoin_evaluation

theorem transcendental_adjoin_evaluation : prop_implies_scheme_function_field_main_construction_6 := by
  intro _ 𝒰 E L _ _ _ K Ω _ _ _ _ e ℓ he hℓ hc x hx
  exact ⟨bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data.transcendental_adjoin_evaluation.transcendence_preserved_by_ultralimit he hℓ hc x hx,
    fun w hw halg =>
      bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data.transcendental_adjoin_evaluation.alg_elem_in_adjoined_field he hℓ hc x hx w hw halg⟩

end bounded_height_framework.smooth_proper_integral_curve.derivation_interpolation_data
