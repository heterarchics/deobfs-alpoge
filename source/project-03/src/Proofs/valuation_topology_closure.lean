module
public import Proofs.derivation_valuation_tower_bound

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.valuation_topological_closure

open Topology Filter

section Closure

variable {L' M Γ : Type} [Field L'] [Field M] [Algebra L' M]
  [LinearOrderedCommGroupWithZero Γ] [boolean_component_weight : Valued M Γ]

theorem valuation_ball_is_nhds_zero {z : M} (hz : z ≠ 0) :
    {y : M | Valued.v y < Valued.v z} ∈ 𝓝 (0 : M) := by
  rw [Valued.mem_nhds_zero]
  refine ⟨Units.mk0 ((Valued.v : Valuation M Γ).restrict z) (by simp [hz]), fun y hy => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hy
  exact (Valued.v : Valuation M Γ).restrict_lt_iff.mp hy

theorem valuation_ball_basis_nhds_zero {s : Set M} (hs : s ∈ 𝓝 (0 : M)) :
    ∃ z : M, z ≠ 0 ∧ {y : M | Valued.v y < Valued.v z} ⊆ s := by
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.mp hs
  obtain ⟨z, hz⟩ :=
    MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (.ofClass (Valued.v : Valuation M Γ)) γ.1
  refine ⟨z, ?_, fun y hy => hγ ?_⟩
  · rintro rfl
    exact γ.ne_zero (by rw [← hz]; simp)
  · show (Valued.v : Valuation M Γ).restrict y < γ.1
    rw [← hz, ← Valuation.restrict_def]
    exact (Valued.v : Valuation M Γ).restrict_lt_iff.mpr hy

theorem closure_preserves_valuation {S : Set M} {e : M} (he : e ∈ closure S)
    (he0 : e ≠ 0) : ∃ a ∈ S, Valued.v a = Valued.v e := by
  have h := Valued.locally_const (R := M) (x := e) (by simpa using he0)
  obtain ⟨a, ha, haS⟩ := mem_closure_iff_nhds.mp he _ h
  exact ⟨a, haS, ha⟩

include boolean_component_weight in
def topological_closure_intermediate_field (A : IntermediateField L' M) : IntermediateField L' M where
  toSubsemiring := A.toSubfield.toSubring.topologicalClosure.toSubsemiring
  algebraMap_mem' c := subset_closure (A.algebraMap_mem c)
  inv_mem' x hx := by
    change x⁻¹ ∈ closure (A : Set M)
    change x ∈ closure (A : Set M) at hx
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [inv_zero]
      exact subset_closure A.zero_mem
    · have h := mem_closure_image (continuousAt_inv₀ hx0) hx
      refine closure_mono ?_ h
      rintro _ ⟨a, ha, rfl⟩
      exact A.inv_mem ha

include boolean_component_weight in
theorem topological_closure_carrier_eq_closure (A : IntermediateField L' M) :
    (topological_closure_intermediate_field A : Set M) = closure (A : Set M) := rfl

include boolean_component_weight in
theorem intermediate_field_le_topological_closure (A : IntermediateField L' M) : A ≤ topological_closure_intermediate_field A := by
  intro x hx
  rw [← SetLike.mem_coe, topological_closure_carrier_eq_closure]
  exact subset_closure hx

theorem valuation_in_closure_is_power_of_pi (A : IntermediateField L' M) {π : M}
    (pi_ne_zero_2 : π ≠ 0) (h_level_bound_2 : Valued.v π < 1)
    (complex_sign_to_zmod2 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n) {x : M}
    (hx : x ∈ topological_closure_intermediate_field A) (hx0 : x ≠ 0) (hx1 : Valued.v x ≤ 1) :
    ∃ n : ℕ, Valued.v x = Valued.v π ^ n := by
  rw [← SetLike.mem_coe, topological_closure_carrier_eq_closure] at hx
  obtain ⟨a, h_succ_le_pow_two, ha⟩ := closure_preserves_valuation hx hx0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, eq_comm, Valuation.zero_iff] at ha
    exact hx0 ha
  obtain ⟨n, hn⟩ := complex_sign_to_zmod2 a h_succ_le_pow_two ha0
  have s_val_pos : 0 < Valued.v π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 pi_ne_zero_2
  have quadratic_form_real_part_nonnegativity : 0 ≤ n := by
    by_contra h
    have h1 := one_lt_zpow_of_neg₀ s_val_pos h_level_bound_2 (not_le.1 h)
    rw [← hn, ha] at h1
    exact absurd hx1 (not_le.2 h1)
  refine ⟨n.toNat, ?_⟩
  rw [← ha, hn, ← zpow_natCast, Int.toNat_of_nonneg quadratic_form_real_part_nonnegativity]

theorem closure_is_discrete_valuation_ring (A : IntermediateField L' M) {π : M}
    (h_img_in_a : π ∈ A) (pi_ne_zero_2 : π ≠ 0) (h_level_bound_2 : Valued.v π < 1)
    (complex_sign_to_zmod2 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n) :
    IsDiscreteValuationRing
      ((Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (topological_closure_intermediate_field A) M)) := by
  set R := (Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (topological_closure_intermediate_field A) M)
  have hcoe : ∀ r s : R, (((r * s : R) : topological_closure_intermediate_field A) : M) =
      ((r : topological_closure_intermediate_field A) : M) * ((s : topological_closure_intermediate_field A) : M) := fun _ _ => rfl
  have hle : ∀ r : R, Valued.v ((r : topological_closure_intermediate_field A) : M) ≤ 1 := fun r => r.2
  have hunit : ∀ r : R, Valued.v ((r : topological_closure_intermediate_field A) : M) = 1 → IsUnit r := by
    intro r hr
    have h_r_ne_zero_3 : (r : topological_closure_intermediate_field A) ≠ 0 := by
      intro h
      rw [h, ZeroMemClass.coe_zero, map_zero] at hr
      exact zero_ne_one hr
    let s : R := ⟨(r : topological_closure_intermediate_field A)⁻¹, by
      show Valued.v (((r : topological_closure_intermediate_field A)⁻¹ : topological_closure_intermediate_field A) : M) ≤ 1
      rw [IntermediateField.coe_inv, map_inv₀, hr, inv_one]⟩
    refine IsUnit.of_mul_eq_one s ?_
    apply Subtype.ext
    exact mul_inv_cancel₀ h_r_ne_zero_3
  have coeff_zero_nonzero : ∀ r : R, IsUnit r → Valued.v ((r : topological_closure_intermediate_field A) : M) = 1 := by
    rintro r ⟨u, rfl⟩
    have h1 := congrArg (fun t : R => Valued.v ((t : topological_closure_intermediate_field A) : M)) u.mul_inv
    simp only [hcoe, map_mul] at h1
    have h2 : Valued.v (((1 : R) : topological_closure_intermediate_field A) : M) = 1 := by
      show Valued.v (1 : M) = 1
      exact map_one _
    rw [h2] at h1
    refine le_antisymm (hle _) ?_
    by_contra h
    have h3 := mul_lt_one_of_lt_of_le (not_le.1 h) (hle ((u⁻¹ : Rˣ) : R))
    rw [h1] at h3
    exact lt_irrefl _ h3
  have s_val_pos : 0 < Valued.v π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 pi_ne_zero_2
  have house_pow_le_pow_house : ∀ r : R, r ≠ 0 →
      ∃ n : ℕ, Valued.v ((r : topological_closure_intermediate_field A) : M) = Valued.v π ^ n := by
    intro r hr
    refine valuation_in_closure_is_power_of_pi A pi_ne_zero_2 h_level_bound_2 complex_sign_to_zmod2 (r : topological_closure_intermediate_field A).2 ?_ (hle r)
    intro h
    exact hr (Subtype.ext (Subtype.ext h))
  let ϖ : R := ⟨⟨π, intermediate_field_le_topological_closure A h_img_in_a⟩, le_of_lt h_level_bound_2⟩
  have hϖ : Irreducible ϖ := by
    refine ⟨fun h => ?_, fun a b hab => ?_⟩
    · have := coeff_zero_nonzero ϖ h
      exact (ne_of_lt h_level_bound_2) this
    · have boolean_component_weight := congrArg (fun t : R => Valued.v ((t : topological_closure_intermediate_field A) : M)) hab
      simp only [hcoe, map_mul] at boolean_component_weight
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hab
        exact pi_ne_zero_2 (congrArg (fun t : R => ((t : topological_closure_intermediate_field A) : M)) hab)
      have corollary_Q : b ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hab
        exact pi_ne_zero_2 (congrArg (fun t : R => ((t : topological_closure_intermediate_field A) : M)) hab)
      obtain ⟨i, hi⟩ := house_pow_le_pow_house a ha0
      obtain ⟨j, hj⟩ := house_pow_le_pow_house b corollary_Q
      rw [hi, hj, ← pow_add] at boolean_component_weight
      have hij : 1 = i + j := (pow_right_strictAnti₀ s_val_pos h_level_bound_2).injective (by simpa using boolean_component_weight)
      rcases Nat.eq_zero_or_pos i with kernel_preservation_bounded_height_polynomials_and_eigenform_exi | kernel_preservation_bounded_height_polynomials_and_eigenform_exi
      · left
        exact hunit a (by rw [hi, kernel_preservation_bounded_height_polynomials_and_eigenform_exi, pow_zero])
      · right
        exact hunit b (by rw [hj, show j = 0 by omega, pow_zero])
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization ⟨ϖ, hϖ, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := house_pow_le_pow_house x hx
  have h_pow_ne_zero_5 : π ^ n ≠ 0 := pow_ne_zero _ pi_ne_zero_2
  let sub_zero_one : topological_closure_intermediate_field A := (x : topological_closure_intermediate_field A) * (⟨π, intermediate_field_le_topological_closure A h_img_in_a⟩ ^ n)⁻¹
  have u_exists_x : ((sub_zero_one : topological_closure_intermediate_field A) : M) = ((x : topological_closure_intermediate_field A) : M) * (π ^ n)⁻¹ := rfl
  have hvu : Valued.v ((sub_zero_one : topological_closure_intermediate_field A) : M) = 1 := by
    rw [u_exists_x, map_mul, map_inv₀, map_pow, hn, mul_inv_cancel₀]
    exact pow_ne_zero _ ((Valuation.ne_zero_iff _).2 pi_ne_zero_2)
  let u : R := ⟨sub_zero_one, le_of_eq hvu⟩
  obtain ⟨U, hU⟩ := hunit u hvu
  refine ⟨n, U, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  show π ^ n * ((U : R) : topological_closure_intermediate_field A) = ((x : topological_closure_intermediate_field A) : M)
  rw [hU]
  show π ^ n * (((x : topological_closure_intermediate_field A) : M) * (π ^ n)⁻¹) = _
  rw [mul_comm, mul_assoc, inv_mul_cancel₀ h_pow_ne_zero_5, mul_one]

theorem closure_is_henselian_local_ring [CompleteSpace M] (A : IntermediateField L' M)
    {π : M} (h_img_in_a : π ∈ A) (pi_ne_zero_2 : π ≠ 0) (h_level_bound_2 : Valued.v π < 1)
    (complex_sign_to_zmod2 : ∀ a ∈ A, a ≠ 0 → ∃ n : ℤ, Valued.v a = Valued.v π ^ n)
    (h_product_bound_4 : ∀ z : M, z ≠ 0 → ∃ n : ℕ, Valued.v π ^ n < Valued.v z) :
    HenselianLocalRing
      ((Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap (topological_closure_intermediate_field A) M)) := by
  set E := topological_closure_intermediate_field A with hE
  set R := (Valued.v : Valuation M Γ).valuationSubring.comap (algebraMap E M) with hR
  have aeval_in_ring_2 : ∀ e : E, e ∈ R ↔ Valued.v (e : M) ≤ 1 := fun e => Iff.rfl
  have h_pi_in_e : π ∈ E := intermediate_field_le_topological_closure A h_img_in_a
  have h_val_nonzero_4 : (0 : Γ) < Valued.v π := by
    rw [zero_lt_iff, ne_eq, Valuation.zero_iff]; exact pi_ne_zero_2
  have hdisc : ∀ e : E, Valued.v (e : M) < 1 → Valued.v (e : M) ≤ Valued.v π := by
    intro e he
    by_cases h0 : (e : M) = 0
    · rw [h0, map_zero]; exact zero_le
    have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (e : M) ∈ closure (A : Set M) := by rw [← topological_closure_carrier_eq_closure]; exact e.2
    obtain ⟨a, h_succ_le_pow_two, ha⟩ := closure_preserves_valuation nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h0
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, eq_comm, Valuation.zero_iff] at ha
      exact h0 ha
    obtain ⟨n, hn⟩ := complex_sign_to_zmod2 a h_succ_le_pow_two ha0
    rw [← ha, hn] at he ⊢
    rcases n with k | k
    · rcases k with _ | k
      · simp at he
      · rw [Int.ofNat_eq_natCast, zpow_natCast]
        exact pow_le_pow_right_of_le_one' h_level_bound_2.le (by omega) |>.trans_eq (pow_one _)
    · exfalso
      rw [zpow_negSucc] at he
      have hp : 0 < Valued.v π ^ (k + 1) := pow_pos h_val_nonzero_4 _
      exact absurd he (not_lt.2 ((one_le_inv₀ hp).2 (pow_le_one₀ h_val_nonzero_4.le h_level_bound_2.le)))
  have hunit : ∀ x : R, IsUnit x ↔ Valued.v ((x : E) : M) = 1 := by
    intro x
    constructor
    · rintro ⟨u, rfl⟩
      have h1 : Valued.v (((u : R) : E) : M) * Valued.v ((((u⁻¹ : Rˣ) : R) : E) : M) = 1 := by
        rw [← map_mul]
        have : ((u : R) : E) * (((u⁻¹ : Rˣ) : R) : E) = 1 := by
          rw [← Subring.coe_mul, u.mul_inv]; rfl
        rw [← IntermediateField.coe_mul, this, IntermediateField.coe_one, map_one]
      have ha : Valued.v (((u : R) : E) : M) ≤ 1 := ((aeval_in_ring_2 _).1 (u : R).2)
      have hb : Valued.v ((((u⁻¹ : Rˣ) : R) : E) : M) ≤ 1 :=
        ((aeval_in_ring_2 _).1 ((u⁻¹ : Rˣ) : R).2)
      by_contra kernel_nonzero
      have hlt := lt_of_le_of_ne ha kernel_nonzero
      have := mul_lt_one_of_lt_of_le hlt hb
      rw [h1] at this
      exact lt_irrefl _ this
    · intro h1
      have hx0 : (x : E) ≠ 0 := by
        intro h; rw [h, IntermediateField.coe_zero, map_zero] at h1; exact zero_ne_one h1
      have hinv : ((x : E)⁻¹) ∈ R := by
        rw [aeval_in_ring_2, IntermediateField.coe_inv, map_inv₀, h1, inv_one]
      exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : R) (Subtype.ext (mul_inv_cancel₀ hx0))
  let pi_element : R := ⟨⟨π, h_pi_in_e⟩, (aeval_in_ring_2 _).2 h_level_bound_2.le⟩
  have hdvd : ∀ (n : ℕ) (x : R),
      pi_element ^ n ∣ x ↔ Valued.v ((x : E) : M) ≤ Valued.v π ^ n := by
    intro n x
    constructor
    · rintro ⟨c, rfl⟩
      have hc : Valued.v ((c : E) : M) ≤ 1 := (aeval_in_ring_2 _).1 c.2
      have : (((pi_element ^ n * c : R) : E) : M) = π ^ n * ((c : E) : M) := rfl
      rw [this, map_mul, map_pow]
      exact mul_le_of_le_one_right' hc
    · intro hx
      have h_pi_pow_ne_zero : (π ^ n : M) ≠ 0 := pow_ne_zero _ pi_ne_zero_2
      have power_ne_zero_x : ((pi_element ^ n : R) : E) ≠ 0 := by
        intro h; apply h_pi_pow_ne_zero; exact congrArg (fun e : E => (e : M)) h
      have hc : ((x : E) / ((pi_element ^ n : R) : E)) ∈ R := by
        rw [aeval_in_ring_2]
        have : (((x : E) / ((pi_element ^ n : R) : E) : E) : M) = ((x : E) : M) / π ^ n := rfl
        rw [this, map_div₀, map_pow]
        exact div_le_one_of_le₀ hx zero_le
      refine ⟨⟨_, hc⟩, ?_⟩
      apply Subtype.ext
      show (x : E) = ((pi_element ^ n : R) : E) * ((x : E) / ((pi_element ^ n : R) : E))
      rw [mul_div_cancel₀ _ power_ne_zero_x]
  set I : Ideal R := Ideal.span {pi_element} with hI
  have hIn : ∀ (n : ℕ) (x : R), x ∈ (I ^ n • ⊤ : Submodule R R) ↔
      Valued.v ((x : E) : M) ≤ Valued.v π ^ n := by
    intro n x
    rw [smul_eq_mul, Ideal.mul_top, hI, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
      hdvd]
  have max_ideal_eq : IsLocalRing.maximalIdeal R = I := by
    ext x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunit, hI, Ideal.mem_span_singleton,
      ← pow_one pi_element, hdvd, pow_one]
    have hx1 : Valued.v ((x : E) : M) ≤ 1 := (aeval_in_ring_2 _).1 x.2
    constructor
    · intro h; exact hdisc _ (lt_of_le_of_ne hx1 h)
    · intro h heq; rw [heq] at h; exact absurd h_level_bound_2 (not_lt.2 h)
  have hclosed : ∀ c r : M, IsClosed {y : M | Valued.v (c - y) ≤ Valued.v r} := by
    intro c r
    have h := Valued.isClosed_closedBall M ((Valued.v : Valuation M Γ).restrict r)
    have heq : {y : M | Valued.v (c - y) ≤ Valued.v r} =
        (fun y => c - y) ⁻¹' {x | (Valued.v : Valuation M Γ).restrict x ≤
          (Valued.v : Valuation M Γ).restrict r} := by
      ext y; simp [Valuation.restrict_le_iff]
    rw [heq]
    exact h.preimage (continuous_const.sub continuous_id)
  have hcomplete : IsAdicComplete I R :=
    { toIsHausdorff := ⟨fun x hx => by
        have h : ∀ n : ℕ, Valued.v ((x : E) : M) ≤ Valued.v π ^ n := fun n =>
          (hIn n x).1 (by simpa using SModEq.sub_mem.1 (hx n))
        by_contra kernel_nonzero
        have hx0 : ((x : E) : M) ≠ 0 := by
          intro h0; apply kernel_nonzero; apply Subtype.ext; apply Subtype.ext; exact h0
        obtain ⟨n, hn⟩ := h_product_bound_4 _ hx0
        exact absurd (h n) (not_le.2 hn)⟩
      toIsPrecomplete := ⟨fun f hf => by
        have hf' : ∀ m n, m ≤ n →
            Valued.v (((f m : E) : M) - ((f n : E) : M)) ≤ Valued.v π ^ m := by
          intro m n hmn
          exact (hIn m (f m - f n)).1 (SModEq.sub_mem.1 (hf hmn))
        set g : ℕ → M := fun n => ((f n : E) : M) with hg
        have h_deriv_bound_6 : CauchySeq g := by
          rw [(Valued.hasBasis_uniformity M Γ).cauchySeq_iff]
          intro γ _
          obtain ⟨z, hz⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
            (.ofClass (Valued.v : Valuation M Γ)) γ.1
          have norm_nonneg_z : z ≠ 0 := by
            rintro rfl
            rw [map_zero] at hz
            exact γ.ne_zero hz.symm
          obtain ⟨N, hN⟩ := h_product_bound_4 z norm_nonneg_z
          refine ⟨N, fun m hm n hn => ?_⟩
          show (Valued.v : Valuation M Γ).restrict (g n - g m) < γ.1
          rw [← hz, ← Valuation.restrict_def, Valuation.restrict_lt_iff]
          rcases le_total m n with hmn | hnm
          · rw [← neg_sub, Valuation.map_neg]
            exact (hf' m n hmn).trans_lt
              ((pow_le_pow_right_of_le_one' h_level_bound_2.le hm).trans_lt hN)
          · exact (hf' n m hnm).trans_lt
              ((pow_le_pow_right_of_le_one' h_level_bound_2.le hn).trans_lt hN)
        obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_deriv_bound_6
        have hLE : L ∈ E := by
          rw [← SetLike.mem_coe, topological_closure_carrier_eq_closure]
          refine isClosed_closure.mem_of_tendsto hL (Eventually.of_forall fun n => ?_)
          rw [← topological_closure_carrier_eq_closure]
          exact (f n : E).2
        have hball : ∀ n, Valued.v (g n - L) ≤ Valued.v π ^ n := by
          intro n
          have := (hclosed (g n) (π ^ n)).mem_of_tendsto hL
            (eventually_atTop.2 ⟨n, fun m hm => by
              simp only [Set.mem_ofPred_eq, map_pow]
              exact hf' n m hm⟩)
          simpa [map_pow] using this
        have factorization_eq : (⟨L, hLE⟩ : E) ∈ R := by
          rw [aeval_in_ring_2]
          show Valued.v L ≤ 1
          have h0 := hball 0
          rw [pow_zero] at h0
          have hg0 : Valued.v (g 0) ≤ 1 := (aeval_in_ring_2 _).1 (f 0).2
          calc Valued.v L = Valued.v (g 0 - (g 0 - L)) := by rw [sub_sub_cancel]
            _ ≤ max (Valued.v (g 0)) (Valued.v (g 0 - L)) := Valuation.map_sub _ _ _
            _ ≤ 1 := max_le hg0 h0
        refine ⟨⟨⟨L, hLE⟩, factorization_eq⟩, fun n => ?_⟩
        rw [SModEq.sub_mem, hIn]
        exact hball n⟩ }
  have h_henselian_ring : HenselianRing R I := IsAdicComplete.henselianRing R I
  refine { is_henselian := fun p hp a₀ h₁ h₂ => ?_ }
  rw [max_ideal_eq] at h₁ ⊢
  exact HenselianRing.is_henselian p hp a₀ h₁ (h₂.map _)

theorem valuation_inequality_set_is_closed {X : Type} [TopologicalSpace X] {f g : X → M}
    (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | Valued.v (f x) ≤ Valued.v (g x)} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx
  have hfx : f x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact not_lt_zero hx
  have h1 : {y : M | Valued.v y = Valued.v (f x)} ∈ 𝓝 (f x) :=
    Valued.locally_const (by simpa using hfx)
  have h2 : {y : M | Valued.v (y - g x) < Valued.v (f x)} ∈ 𝓝 (g x) :=
    ((continuous_id.sub continuous_const).tendsto' (g x) 0 (sub_self _))
      (valuation_ball_is_nhds_zero hfx)
  filter_upwards [hf.continuousAt h1, hg.continuousAt h2] with y hy1 hy2
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_preimage] at hy1 hy2 ⊢
  rw [hy1]
  have : g y = (g y - g x) + g x := by ring
  rw [this]
  exact Valuation.map_add_lt _ hy2 hx

theorem derivation_extension_to_closure [CompleteSpace M] (A : IntermediateField L' M)
    (d : M → M) (h_val_nonneg : ∀ a ∈ A, d a ∈ A)
    (bound_add_diophantine_approximation_bounds_7 : ∀ a ∈ A, ∀ b ∈ A, d (a + b) = d a + d b)
    (hmul : ∀ a ∈ A, ∀ b ∈ A, d (a * b) = a * d b + b * d a)
    (aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : L'), ∀ a ∈ A, d (algebraMap L' M c * a) = algebraMap L' M c * d a)
    (hbound : ∀ a ∈ A, Valued.v (d a) ≤ Valued.v a) :
    ∃ h_triple_4 : Derivation L' (topological_closure_intermediate_field A) (topological_closure_intermediate_field A),
      (∀ a ∈ A, ∀ h : a ∈ topological_closure_intermediate_field A, ((h_triple_4 ⟨a, h⟩ : topological_closure_intermediate_field A) : M) = d a) ∧
      ∀ e : topological_closure_intermediate_field A, Valued.v ((h_triple_4 e : topological_closure_intermediate_field A) : M) ≤ Valued.v (e : M) := by
  set E := topological_closure_intermediate_field A with hE
  have h_le_sup_left : ∀ a ∈ A, a ∈ E := fun a ha => intermediate_field_le_topological_closure A ha
  have moller_character_formula : d 0 = 0 := by
    have := bound_add_diophantine_approximation_bounds_7 0 A.zero_mem 0 A.zero_mem
    rw [add_zero] at this
    exact left_eq_add.mp this
  have dist_sub_eq_sub : ∀ a ∈ A, ∀ b ∈ A, d (a - b) = d a - d b := by
    intro a ha b hb
    have := bound_add_diophantine_approximation_bounds_7 (a - b) (A.sub_mem ha hb) b hb
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have h_special_derivation : IsClosed (E : Set M) := by rw [hE, topological_closure_carrier_eq_closure]; exact isClosed_closure
  have : CompleteSpace E := h_special_derivation.completeSpace_coe
  let e : A → E := fun a => ⟨a, h_le_sup_left a a.2⟩
  let f : A → E := fun a => ⟨d a, h_le_sup_left _ (h_val_nonneg a a.2)⟩
  have h_uniform_inducing : IsUniformInducing (Subtype.val : E → M) := isUniformInducing_val (E : Set M)
  have h_valued_power : IsUniformInducing (Subtype.val : A → M) := isUniformInducing_val (A : Set M)
  have he : IsUniformInducing e := (h_uniform_inducing.of_comp_iff (f := e)).1 h_valued_power
  have h_second_component_11 : DenseRange e := by
    intro x
    have hind : Topology.IsInducing (Subtype.val : E → M) := h_uniform_inducing.isInducing
    rw [hind.closure_eq_preimage_closure_image, Set.mem_preimage]
    have : Subtype.val '' Set.range e = (A : Set M) := by
      ext y
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact a.2
      · intro hy
        exact ⟨e ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [this, ← topological_closure_carrier_eq_closure]
    exact x.2
  have hfu : UniformContinuous f := by
    rw [h_uniform_inducing.uniformContinuous_iff]
    show UniformContinuous fun a : A => d (a : M)
    change Tendsto _ _ _
    rw [uniformity_eq_comap_nhds_zero M, Filter.tendsto_comap_iff]
    intro s hs
    obtain ⟨z, hz, hzs⟩ := valuation_ball_basis_nhds_zero hs
    have hU : {p : A × A | Valued.v ((p.2 : M) - p.1) < Valued.v z} ∈ uniformity A := by
      rw [uniformity_subtype, uniformity_eq_comap_nhds_zero M, Filter.comap_comap]
      exact Filter.preimage_mem_comap (valuation_ball_is_nhds_zero hz)
    refine Filter.mem_map.2 (Filter.mem_of_superset hU fun p hp => hzs ?_)
    simp only [Set.mem_ofPred_eq] at hp
    show Valued.v (d (p.2 : M) - d p.1) < Valued.v z
    rw [← dist_sub_eq_sub _ p.2.2 _ p.1.2]
    exact lt_of_le_of_lt (hbound _ (A.sub_mem p.2.2 p.1.2)) hp
  let ψ : E → E := (he.isDenseInducing h_second_component_11).extend f
  have h_psi_alg_map : ∀ a, ψ (e a) = f a := uniformly_extend_of_ind he h_second_component_11 hfu
  have h_compact_support : Continuous ψ := (uniformContinuous_uniformly_extend he h_second_component_11 hfu).continuous
  have h_s_c_ne_zero : Continuous fun x : E => (x : M) := continuous_subtype_val
  have additive : ∀ x y : E, ψ (x + y) = ψ x + ψ y := by
    refine isClosed_property2 h_second_component_11 (isClosed_eq ?_ ?_) ?_
    · exact h_compact_support.comp (continuous_induced_rng.2
        ((h_s_c_ne_zero.comp continuous_fst).add (h_s_c_ne_zero.comp continuous_snd)))
    · exact continuous_induced_rng.2 ((h_s_c_ne_zero.comp (h_compact_support.comp continuous_fst)).add
        (h_s_c_ne_zero.comp (h_compact_support.comp continuous_snd)))
    · intro a b
      have : e a + e b = e (a + b) := rfl
      rw [this, h_psi_alg_map, h_psi_alg_map, h_psi_alg_map]
      exact Subtype.ext (bound_add_diophantine_approximation_bounds_7 _ a.2 _ b.2)
  have hmul' : ∀ x y : E, ψ (x * y) = x * ψ y + y * ψ x := by
    refine isClosed_property2 h_second_component_11 (isClosed_eq ?_ ?_) ?_
    · exact h_compact_support.comp (continuous_induced_rng.2
        ((h_s_c_ne_zero.comp continuous_fst).mul (h_s_c_ne_zero.comp continuous_snd)))
    · exact continuous_induced_rng.2
        (((h_s_c_ne_zero.comp continuous_fst).mul (h_s_c_ne_zero.comp (h_compact_support.comp continuous_snd))).add
          ((h_s_c_ne_zero.comp continuous_snd).mul (h_s_c_ne_zero.comp (h_compact_support.comp continuous_fst))))
    · intro a b
      have : e a * e b = e (a * b) := rfl
      rw [this, h_psi_alg_map, h_psi_alg_map, h_psi_alg_map]
      exact Subtype.ext (hmul _ a.2 _ b.2)
  have h_psi_comm : ∀ (c : L') (x : E), ψ (c • x) = c • ψ x := by
    intro c
    have aeval_homogeneous_scaling_span_integrality_transcendence : ∀ x : E, ((c • x : E) : M) = algebraMap L' M c * x :=
      fun x => Algebra.smul_def c (x : M)
    refine isClosed_property h_second_component_11 (isClosed_eq ?_ ?_) ?_
    · exact h_compact_support.comp (continuous_induced_rng.2 (by
        simp only [Function.comp_def, aeval_homogeneous_scaling_span_integrality_transcendence]
        exact continuous_const.mul h_s_c_ne_zero))
    · exact continuous_induced_rng.2 (by
        simp only [Function.comp_def, aeval_homogeneous_scaling_span_integrality_transcendence]
        exact continuous_const.mul (h_s_c_ne_zero.comp h_compact_support))
    · intro a
      have : c • e a = e (c • a) := rfl
      rw [this, h_psi_alg_map, h_psi_alg_map]
      apply Subtype.ext
      rw [aeval_homogeneous_scaling_span_integrality_transcendence]
      exact (congrArg d (Algebra.smul_def c (a : M))).trans (aeval_scaling_homogeneous_norm_and_integral_dependence c _ a.2)
  have homogeneous_poly_eval_bound_galois_valuation_analytic_structure : ∀ x : E, Valued.v ((ψ x : E) : M) ≤ Valued.v (x : M) := by
    refine isClosed_property h_second_component_11 (valuation_inequality_set_is_closed (h_s_c_ne_zero.comp h_compact_support) h_s_c_ne_zero) ?_
    intro a
    rw [h_psi_alg_map]
    exact hbound _ a.2
  let ℓ : E →ₗ[L'] E :=
    { toFun := ψ
      map_add' := additive
      map_smul' := h_psi_comm }
  refine ⟨Derivation.mk' ℓ fun x y => ?_, fun a ha h => ?_, fun x => homogeneous_poly_eval_bound_galois_valuation_analytic_structure x⟩
  · simp only [ℓ, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
    exact hmul' x y
  · have : (⟨a, h⟩ : E) = e ⟨a, ha⟩ := rfl
    change ((ψ (⟨a, h⟩ : E) : E) : M) = d a
    rw [this, h_psi_alg_map]

end Closure

end bounded_height_framework.gaussian_theta_transformations.valuation_topological_closure
