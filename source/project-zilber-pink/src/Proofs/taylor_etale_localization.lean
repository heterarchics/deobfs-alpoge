module
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Local

@[expose] public section

open MvPolynomial

namespace derivation_lift_etale_smooth

variable {A V : Type*} [CommRing A] [Fintype V] [DecidableEq V]

private theorem mv_polynomial_taylor_expansion {T : Type*} [CommRing T] (f g : MvPolynomial V A →+* T)
    (K : Ideal T) (hK : ∀ x ∈ K, ∀ y ∈ K, x * y = 0) (hC : ∀ a, f (C a) = g (C a))
    (hX : ∀ v, f (X v) - g (X v) ∈ K) (G : MvPolynomial V A) :
    f G - g G = ∑ v, g (pderiv v G) * (f (X v) - g (X v)) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [hC]
  | add p r hp hr =>
    simp only [map_add, add_mul, Finset.sum_add_distrib, ← hp, ← hr]
    ring
  | mul_X p w hp =>
    have hp_w : f p - g p ∈ K := hp ▸ Ideal.sum_mem _ fun v _ ↦ K.mul_mem_left _ (hX v)
    have key : ∑ v, g (pderiv v (p * X w)) * (f (X v) - g (X v)) =
        g (X w) * ∑ v, g (pderiv v p) * (f (X v) - g (X v)) + g p * (f (X w) - g (X w)) := by
      simp only [pderiv_mul, pderiv_X, map_add, map_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun v _ ↦ by ring
      · simp [Pi.single_apply]
    rw [key, ← hp, map_mul, map_mul]
    linear_combination hK _ hp_w _ (hX w)

theorem noetherian_etale_localization_existence [IsNoetherianRing A]
    (I : Ideal (MvPolynomial V A)) (b : Finset V) (t : MvPolynomial V A)
    (h : (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom.Etale)
    (q : Ideal (MvPolynomial V A)) [q.IsPrime] (hq : I ≤ q) (ht : t ∉ q)
    (eqn : b → MvPolynomial V A) (h_separation_6 : ∀ i, eqn i ∈ I)
    (differentiability_of_matrix_determinant : (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∉ q) :
    ∃ u ∉ q, ∀ G ∈ I, u * G ∈ Ideal.span (Set.range eqn) := by
  set J := Ideal.span (Set.range eqn) with left_kernel_of_one_minus_eps
  set φ := (aeval (fun v : {v // v ∉ b} ↦
      algebraMap (MvPolynomial V A ⧸ I) (Localization.Away (Ideal.Quotient.mk I t))
        (Ideal.Quotient.mk I (X v))) :
      MvPolynomial {v // v ∉ b} A →ₐ[A] Localization.Away (Ideal.Quotient.mk I t)).toRingHom
    with hφ
  let R := Localization.AtPrime q
  let L : Ideal (MvPolynomial V A) := J ⊔ I ^ 2
  let T := R ⧸ L.map (algebraMap _ R)
  let param_power : MvPolynomial V A →+* T := (Ideal.Quotient.mk _).comp (algebraMap _ R)
  let K : Ideal T := (I.map (algebraMap _ R)).map (Ideal.Quotient.mk _)
  have k_subset_k' : K * K = ⊥ := by
    rw [← Ideal.map_mul, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, ← Ideal.map_mul]
    exact Ideal.map_mono (le_sup_of_le_right (pow_two I).ge)
  have hK : ∀ x ∈ K, ∀ y ∈ K, x * y = 0 := fun x hx y hy ↦ by
    simpa [k_subset_k'] using Ideal.mul_mem_mul hx hy
  have is_nilpotent_k : IsNilpotent K := ⟨2, by rw [pow_two, k_subset_k']; rfl⟩
  have hfI : ∀ x ∈ I, param_power x ∈ K := fun x hx ↦ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ hx)
  have hunit : ∀ x ∉ q, IsUnit (param_power x) := fun x hx ↦
    (IsLocalization.map_units R (⟨x, hx⟩ : q.primeCompl)).map (Ideal.Quotient.mk _)
  let g_at_base : MvPolynomial V A ⧸ I →+* T ⧸ K :=
    Ideal.Quotient.lift I ((Ideal.Quotient.mk K).comp param_power)
      fun x hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (hfI x hx)
  have hg0 : IsUnit (g_at_base (Ideal.Quotient.mk I t)) := (hunit t ht).map (Ideal.Quotient.mk K)
  let gap_expression : Localization.Away (Ideal.Quotient.mk I t) →+* T ⧸ K :=
    IsLocalization.Away.lift (S := Localization.Away (Ideal.Quotient.mk I t)) _ hg0
  let away_ring_map : MvPolynomial V A →+* Localization.Away (Ideal.Quotient.mk I t) :=
    (algebraMap _ _).comp (Ideal.Quotient.mk I)
  have gap_eq : ∀ x, gap_expression (away_ring_map x) = Ideal.Quotient.mk K (param_power x) := fun x ↦ by
    simp [gap_expression, away_ring_map, g_at_base, IsLocalization.Away.lift_eq]
  have h_phi_eq_comp : φ = away_ring_map.comp (rename Subtype.val).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a ↦ ?_) fun v ↦ ?_
    · simp [hφ, away_ring_map, IsScalarTower.algebraMap_apply A (MvPolynomial V A ⧸ I)
        (Localization.Away (Ideal.Quotient.mk I t))]
      rfl
    · simp [hφ, away_ring_map]
  let _ : Algebra (MvPolynomial {v // v ∉ b} A) (Localization.Away (Ideal.Quotient.mk I t)) :=
    φ.toAlgebra
  have : Algebra.Etale (MvPolynomial {v // v ∉ b} A)
      (Localization.Away (Ideal.Quotient.mk I t)) := h
  let _ : Algebra (MvPolynomial {v // v ∉ b} A) T := (param_power.comp (rename Subtype.val).toRingHom).toAlgebra
  let h_localization_map : Localization.Away (Ideal.Quotient.mk I t) →ₐ[MvPolynomial {v // v ∉ b} A] T ⧸ K :=
    { gap_expression with
      commutes' := fun p ↦ by
        change gap_expression (φ p) = Ideal.Quotient.mk K (param_power (rename Subtype.val p))
        rw [h_phi_eq_comp]
        exact gap_eq _ }
  let σ := Algebra.FormallySmooth.lift K is_nilpotent_k h_localization_map
  let g₁ : MvPolynomial V A →+* T := σ.toRingHom.comp away_ring_map
  have hdiff : ∀ x, param_power x - g₁ x ∈ K := fun x ↦ by
    rw [← Ideal.Quotient.eq]
    change _ = Ideal.Quotient.mk K (σ (away_ring_map x))
    rw [Algebra.FormallySmooth.mk_lift]
    exact (gap_eq x).symm
  have hP : ∀ p, g₁ (rename Subtype.val p) = param_power (rename Subtype.val p) := fun p ↦ by
    change σ (away_ring_map.comp (rename Subtype.val).toRingHom p) = _
    rw [← h_phi_eq_comp]
    exact σ.commutes p
  have h_g1_zero : ∀ x ∈ I, g₁ x = 0 := fun x hx ↦ by
    change σ (algebraMap _ _ (Ideal.Quotient.mk I x)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero, map_zero]
  have det_ne_zero_4 : ∀ i, param_power (eqn i) = 0 := fun i ↦ Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_map_of_mem _ (le_sup_left (a := J) (Ideal.subset_span ⟨i, rfl⟩)))
  have h_complexity_eq : ∀ a, param_power (C a) = g₁ (C a) := fun a ↦ by
    simpa using (hP (C a)).symm
  have hout : ∀ v ∉ b, param_power (X v) - g₁ (X v) = 0 := fun v boolean_component_weight ↦ by
    have e := hP (X ⟨v, boolean_component_weight⟩)
    rw [rename_X] at e
    rw [e, sub_self]
  have hmul : Matrix.mulVec ((Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).map g₁)
      (fun j : b ↦ param_power (X (j : V)) - g₁ (X (j : V))) = 0 := by
    funext i
    have e := mv_polynomial_taylor_expansion param_power g₁ K hK h_complexity_eq (fun v ↦ hdiff _) (eqn i)
    rw [det_ne_zero_4 i, h_g1_zero _ (h_separation_6 i), sub_zero, ← Finset.sum_subset (Finset.subset_univ b)
      fun v _ boolean_component_weight ↦ by rw [hout v boolean_component_weight, mul_zero], ← Finset.sum_coe_sort b] at e
    simpa [Matrix.mulVec, dotProduct] using e.symm
  have jacobian_det_unit : IsUnit ((Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).map g₁).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hn : IsNilpotent (g₁ (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det -
        param_power (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det) :=
      have hm : g₁ (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det -
          param_power (Matrix.of fun i j : b ↦ pderiv (j : V) (eqn i)).det ∈ K := by
        rw [← neg_sub]
        exact K.neg_mem (hdiff _)
      ⟨2, by rw [pow_two]; exact hK _ hm _ hm⟩
    simpa using hn.isUnit_add_left_of_commute (hunit _ differentiability_of_matrix_determinant) (Commute.all _ _)
  have house_zero_eq_zero_house_function_and_theta_polynomials := Matrix.eq_zero_of_det_mem_nonZeroDivisors_of_mulVec_eq_zero
    jacobian_det_unit.mem_nonZeroDivisors hmul
  have hfg : param_power = g₁ := by
    refine MvPolynomial.ringHom_ext h_complexity_eq fun v ↦ ?_
    by_cases boolean_component_weight : v ∈ b
    · exact sub_eq_zero.mp (congr_fun house_zero_eq_zero_house_function_and_theta_polynomials ⟨v, boolean_component_weight⟩)
    · exact sub_eq_zero.mp (hout v boolean_component_weight)
  have h_mem_filter_6 : I.map (algebraMap _ R) ≤ J.map (algebraMap _ R) ⊔
      I.map (algebraMap _ R) • I.map (algebraMap _ R) := by
    rw [Ideal.smul_eq_mul, ← Ideal.map_mul, ← Ideal.map_sup, ← pow_two]
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    have : param_power x = 0 := by rw [hfg]; exact h_g1_zero x hx
    exact Ideal.mem_comap.mpr (Ideal.Quotient.eq_zero_iff_mem.mp this)
  have hIJ : I.map (algebraMap _ R) ≤ J.map (algebraMap _ R) := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (Ideal.FG.map (IsNoetherian.noetherian I) _) ?_ h_mem_filter_6
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top,
      ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono hq
  have hw : ∀ x ∈ I, ∃ w ∈ q.primeCompl, w * x ∈ J := fun x hx ↦ by
    obtain ⟨⟨y, s⟩, unique_derivation_implies_homogeneous_irreducibility⟩ := (IsLocalization.mem_map_algebraMap_iff q.primeCompl R).mp
      (hIJ (Ideal.mem_map_of_mem _ hx))
    rw [← map_mul] at unique_derivation_implies_homogeneous_irreducibility
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists q.primeCompl R).mp unique_derivation_implies_homogeneous_irreducibility
    exact ⟨c * s, q.primeCompl.mul_mem c.2 s.2, by
      rw [show (c : MvPolynomial V A) * s * x = c * (x * s) by ring, hc]
      exact J.mul_mem_left _ y.2⟩
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose! w hwq h_pos_weight using fun x (hx : x ∈ s) ↦ hw x (hs ▸ Ideal.subset_span hx)
  refine ⟨∏ x ∈ s, w x, q.primeCompl.prod_mem fun x hx ↦ hwq x hx, fun G hG ↦ ?_⟩
  have hle : I ≤ J.colon {∏ x ∈ s, w x} := by
    rw [← hs, Ideal.span_le]
    intro x hx
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem w hx
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul, hc,
      show x * (w x * c) = c * (w x * x) by ring]
    exact J.mul_mem_left _ (h_pos_weight x hx)
  have := Submodule.mem_colon_singleton.mp (hle hG)
  rwa [smul_eq_mul, mul_comm] at this

end derivation_lift_etale_smooth
