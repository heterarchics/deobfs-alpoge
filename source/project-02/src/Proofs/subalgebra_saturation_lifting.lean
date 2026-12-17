import Proofs.ideal_sheaf_implication_chain

noncomputable section

open bounded_height_framework.V.extended_scheme_height_properties

namespace bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def saturation_subalgebra_open_immersion_and_ideal_sheaf_lifting (A : Subalgebra k K) (s : A) : Subalgebra k K where
  carrier := {y | ∃ n : ℕ, (s : K) ^ n * y ∈ A}
  mul_mem' := by
    rintro y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show (s : K) ^ (n + m) * (y * z) = ((s : K) ^ n * y) * ((s : K) ^ m * z) by ring]
    exact A.mul_mem hn hm
  add_mem' := by
    rintro y z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    rw [show (s : K) ^ (n + m) * (y + z) =
      (s : K) ^ m * ((s : K) ^ n * y) + (s : K) ^ n * ((s : K) ^ m * z) by ring]
    exact A.add_mem (A.mul_mem (A.pow_mem s.2 m) hn) (A.mul_mem (A.pow_mem s.2 n) hm)
  algebraMap_mem' r := ⟨0, by rw [pow_zero, one_mul]; exact A.algebraMap_mem r⟩

theorem ring_hom_lift_injective {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    (f : X →+* Y) (hf : Function.Injective f) (g : Z →+* Y) (hg : ∀ z, g z ∈ f.range) :
    ∃ h : Z →+* X, f.comp h = g := by
  let e : X ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun x y hxy => hf (congrArg Subtype.val hxy), f.rangeRestrict_surjective⟩
  refine ⟨e.symm.toRingHom.comp (g.codRestrict f.range hg), ?_⟩
  ext z
  have h := congrArg Subtype.val (e.apply_symm_apply (g.codRestrict f.range hg z))
  exact h

theorem ideal_membership_saturation {A B : Subalgebra k K} (hAB : A ≤ B) (t : A)
    (hB : ∀ y ∈ B, ∃ n : ℕ, (t : K) ^ n * y ∈ A) (I : Ideal A) {z : B}
    (hz : z ∈ I.map (Subalgebra.inclusion hAB).toRingHom) :
    ∃ (n : ℕ) (a : A), a ∈ I ∧ (t : K) ^ n * z = a := by
  classical
  rw [Ideal.map] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨0, a, ha, by simp⟩
  | zero => exact ⟨0, 0, I.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, a, ha, hxa⟩ := hx
    obtain ⟨m, b, hb, hyb⟩ := hy
    refine ⟨n + m, t ^ m * a + t ^ n * b,
      I.add_mem (I.mul_mem_left _ ha) (I.mul_mem_left _ hb), ?_⟩
    push_cast
    rw [← hxa, ← hyb]
    ring
  | smul c x _ hx =>
    obtain ⟨n, a, ha, hxa⟩ := hx
    obtain ⟨m, hm⟩ := hB c c.2
    refine ⟨m + n, ⟨_, hm⟩ * a, I.mul_mem_left _ ha, ?_⟩
    rw [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, ← hxa]
    ring

theorem prime_spectrum_lift_localization {A B : Subalgebra k K} (hAB : A ≤ B) (t : A)
    (hinv : (t : K)⁻¹ ∈ B) (hB : ∀ y ∈ B, ∃ n : ℕ, (t : K) ^ n * y ∈ A)
    (q : PrimeSpectrum A) (hq : t ∉ q.asIdeal) :
    ∃ Q : PrimeSpectrum B, Q.asIdeal.comap (Subalgebra.inclusion hAB).toRingHom = q.asIdeal := by
  classical
  have height_of_finite_family_nonneg : (t : K) ≠ 0 := fun h =>
    hq (by rw [show t = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)
  have hq' := q.isPrime
  have hcomap : (q.asIdeal.map (Subalgebra.inclusion hAB).toRingHom).comap
      (Subalgebra.inclusion hAB).toRingHom = q.asIdeal := by
    refine le_antisymm (fun x hx => ?_) Ideal.le_comap_map
    obtain ⟨n, a, ha, hxa⟩ :=
      ideal_membership_saturation hAB t hB q.asIdeal (Ideal.mem_comap.mp hx)
    have e : t ^ n * x = a := Subtype.ext (by simpa using hxa)
    rcases hq'.mem_or_mem (e ▸ ha) with h | h
    · exact absurd (hq'.mem_of_pow_mem n h) hq
    · exact h
  refine ⟨⟨q.asIdeal.map (Subalgebra.inclusion hAB).toRingHom, ?_⟩, hcomap⟩
  refine ⟨fun htop => hq'.ne_top ?_, fun {y z} hyz => ?_⟩
  · rw [← hcomap, htop, Ideal.comap_top]
  · obtain ⟨m, hm⟩ := hB y y.2
    obtain ⟨l, hl⟩ := hB z z.2
    obtain ⟨n, a, ha, elem_cancel_result⟩ := ideal_membership_saturation hAB t hB q.asIdeal hyz
    have key : t ^ n * ((⟨_, hm⟩ : A) * ⟨_, hl⟩) = t ^ (m + l) * a := by
      apply Subtype.ext
      push_cast
      rw [← elem_cancel_result]
      push_cast
      ring
    have hmem : (⟨_, hm⟩ : A) * ⟨_, hl⟩ ∈ q.asIdeal := by
      have h0 : t ^ n * ((⟨_, hm⟩ : A) * ⟨_, hl⟩) ∈ q.asIdeal := key ▸ q.asIdeal.mul_mem_left _ ha
      rcases hq'.mem_or_mem h0 with h | h
      · exact absurd (hq'.mem_of_pow_mem n h) hq
      · exact h
    have back : ∀ (w : B) (p : ℕ) (hp : (t : K) ^ p * w ∈ A), (⟨_, hp⟩ : A) ∈ q.asIdeal →
        w ∈ q.asIdeal.map (Subalgebra.inclusion hAB).toRingHom := by
      intro w p hp hw
      have e : w = (⟨(t : K)⁻¹, hinv⟩ : B) ^ p * (Subalgebra.inclusion hAB).toRingHom ⟨_, hp⟩ := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, Subalgebra.coe_inclusion]
        rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ height_of_finite_family_nonneg), one_mul]
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hw)
    rcases hq'.mem_or_mem hmem with h | h
    · exact Or.inl (back y m hm h)
    · exact Or.inr (back z l hl h)

theorem adjoin_inverse_saturation (A : Subalgebra k K) (s : A) :
    ∀ y ∈ A ⊔ Algebra.adjoin k {(s : K)⁻¹}, ∃ n : ℕ, (s : K) ^ n * y ∈ A := by
  intro y hy
  have hle : A ⊔ Algebra.adjoin k {(s : K)⁻¹} ≤ saturation_subalgebra_open_immersion_and_ideal_sheaf_lifting A s := by
    refine sup_le (fun x hx => ⟨0, by simpa using hx⟩) (Algebra.adjoin_le ?_)
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    refine ⟨1, ?_⟩
    by_cases h : (s : K) = 0
    · simp [h]
    · rw [pow_one, mul_inv_cancel₀ h]
      exact A.one_mem
  exact hle hy

theorem ratio_saturation_condition (Z : auxiliary_polynomial_system_height_bound_transcendence k K) (j j' : Fin (Z.M + 1)) :
    ∀ y ∈ Z.local_deriv_bound j ⊔ Z.local_deriv_bound j', ∃ n : ℕ, (Z.x j' / Z.x j) ^ n * y ∈ Z.local_deriv_bound j := by
  intro y hy
  have hs : Z.x j' / Z.x j ∈ Z.local_deriv_bound j := Algebra.subset_adjoin ⟨j', rfl⟩
  have hle : Z.local_deriv_bound j ⊔ Z.local_deriv_bound j' ≤
      Z.local_deriv_bound j ⊔ Algebra.adjoin k {((⟨_, hs⟩ : Z.local_deriv_bound j) : K)⁻¹} := by
    refine sup_le le_sup_left (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    have hi : Z.x i / Z.x j ∈ Z.local_deriv_bound j := Algebra.subset_adjoin ⟨i, rfl⟩
    have e : Z.x i / Z.x j' = Z.x i / Z.x j * (Z.x j' / Z.x j)⁻¹ := by
      have := Z.x_ne j
      have := Z.x_ne j'
      field_simp
    change Z.x i / Z.x j' ∈ _
    rw [e]
    exact Subalgebra.mul_mem _ (le_sup_left (a := Z.local_deriv_bound j) hi)
      (le_sup_right (a := Z.local_deriv_bound j) (Algebra.subset_adjoin rfl))
  exact adjoin_inverse_saturation (Z.local_deriv_bound j) ⟨_, hs⟩ y (hle hy)

theorem ring_hom_uniqueness_adjoin {A A' : Subalgebra k K} (h_le_a : A ≤ A') {ι : Type} (u : ι → K)
    (hu : ∀ m, u m ∈ A') (a : A) (hua : ∀ m, u m * a ∈ A)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u))
    {R : Type} [CommRing R] {ψ₁ ψ₂ : A' →+* R}
    (h : ψ₁.comp (Subalgebra.inclusion h_le_a).toRingHom =
      ψ₂.comp (Subalgebra.inclusion h_le_a).toRingHom)
    (ha : ψ₁ (Subalgebra.inclusion h_le_a a) ∈ nonZeroDivisors R) : ψ₁ = ψ₂ := by
  have hle : ∀ y ∈ Algebra.adjoin A (Set.range u), y ∈ A' := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      exact hu m
    | algebraMap x => exact h_le_a x.2
    | add x y _ _ hx hy => exact A'.add_mem hx hy
    | mul x y _ _ hx hy => exact A'.mul_mem hx hy
  have hA : ∀ x : A, ψ₁ (Subalgebra.inclusion h_le_a x) = ψ₂ (Subalgebra.inclusion h_le_a x) :=
    fun x => RingHom.congr_fun h x
  have hsplit : ∀ m, (⟨u m, hu m⟩ : A') * Subalgebra.inclusion h_le_a a =
      Subalgebra.inclusion h_le_a ⟨u m * a, hua m⟩ := fun m => Subtype.ext (by simp)
  have key : ∀ m, ψ₁ ⟨u m, hu m⟩ = ψ₂ ⟨u m, hu m⟩ := by
    intro m
    have e : (ψ₁ ⟨u m, hu m⟩ - ψ₂ ⟨u m, hu m⟩) * ψ₁ (Subalgebra.inclusion h_le_a a) = 0 := by
      rw [sub_mul, ← map_mul, hsplit, hA a, ← map_mul, hsplit, hA, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).2 _ e)
  ext ⟨y, hy⟩
  suffices H : ∀ x (hx : x ∈ Algebra.adjoin A (Set.range u)),
      ψ₁ ⟨x, hle x hx⟩ = ψ₂ ⟨x, hle x hx⟩ from H y (hgen y hy)
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact key m
  | algebraMap x => exact hA x
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, hle _ (add_mem hx hy)⟩ : A') = ⟨x, hle x hx⟩ + ⟨y, hle y hy⟩ := rfl
    rw [e, map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, hle _ (mul_mem hx hy)⟩ : A') = ⟨x, hle x hx⟩ * ⟨y, hle y hy⟩ := rfl
    rw [e, map_mul, map_mul, ihx, ihy]

theorem extend_ring_hom_from_subalgebra {A A' : Subalgebra k K} (h_le_a : A ≤ A') {ι : Type} (u : ι → K)
    (h_u_in_a_prime : ∀ m, u m ∈ A') (a : A) (ha : (a : K) ≠ 0) (hua : ∀ m, u m * a ∈ A)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u))
    {R : Type} [CommRing R] (θ : A →+* R) (hθ : θ a ∈ nonZeroDivisors R) (s : ι → R)
    (hs : ∀ m, θ ⟨u m * a, hua m⟩ = s m * θ a) :
    ∃ ψ : A' →+* R, ψ.comp (Subalgebra.inclusion h_le_a).toRingHom = θ := by
  classical
  have haU : IsUnit (algebraMap A K a) := isUnit_iff_ne_zero.mpr (by simpa using ha)
  have ha0 : a ≠ 0 := fun h => ha (by rw [h]; rfl)
  let j : Localization.Away a →+* K := Localization.awayLift (algebraMap A K) a haU
  have h_j_invariant_algebraic : ∀ x : A, j (algebraMap A (Localization.Away a) x) = x :=
    fun x => IsLocalization.lift_eq _ _
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro l hl
    obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) l
    have h1 := congrArg j (IsLocalization.mk'_spec (Localization.Away a) x y)
    rw [map_mul, hl, zero_mul, h_j_invariant_algebraic] at h1
    have hx : x = 0 := Subtype.ext h1.symm
    simp [hx, IsLocalization.mk'_zero]
  have algebra_map_injective_3 : Function.Injective (algebraMap R (Localization.Away (θ a))) :=
    IsLocalization.injective (Localization.Away (θ a)) (Submonoid.powers_le.mpr hθ)
  let Φ : Localization.Away a →+* Localization.Away (θ a) := Localization.awayMap θ a
  have hΦ : ∀ x : A, Φ (algebraMap A (Localization.Away a) x) =
      algebraMap R (Localization.Away (θ a)) (θ x) := fun x => IsLocalization.map_eq _ _
  have hunit : IsUnit (algebraMap R (Localization.Away (θ a)) (θ a)) :=
    IsLocalization.Away.algebraMap_isUnit (θ a)
  let T : Subring K := ((algebraMap R (Localization.Away (θ a))).range.comap Φ).map j
  have hT : ∀ y ∈ Algebra.adjoin A (Set.range u), y ∈ T := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have hspec := IsLocalization.mk'_spec (Localization.Away a) (⟨u m * a, hua m⟩ : A)
        (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
      refine ⟨IsLocalization.mk' (Localization.Away a) (⟨u m * a, hua m⟩ : A)
        (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a), ⟨s m, ?_⟩, ?_⟩
      · have h1 := congrArg Φ hspec
        rw [map_mul, hΦ, hΦ, hs, map_mul] at h1
        exact ((hunit.mul_left_inj).mp h1).symm
      · have h1 := congrArg j hspec
        rw [map_mul, h_j_invariant_algebraic, h_j_invariant_algebraic] at h1
        exact mul_right_cancel₀ ha h1
    | algebraMap x => exact ⟨algebraMap A (Localization.Away a) x, ⟨θ x, (hΦ x).symm⟩, h_j_invariant_algebraic x⟩
    | add x y _ _ hx hy => exact T.add_mem hx hy
    | mul x y _ _ hx hy => exact T.mul_mem hx hy
  have hle : ∀ y ∈ A', y ∈ T := fun y hy => hT y (hgen y hy)
  obtain ⟨h1, norm_le_one_2⟩ := ring_hom_lift_injective j hj A'.val.toRingHom
    (fun y => by
      obtain ⟨l, _, e⟩ := hle y y.2
      exact ⟨l, e⟩)
  have h_ring_hom_right_inv : ∀ y : A', j (h1 y) = y := fun y => RingHom.congr_fun norm_le_one_2 y
  obtain ⟨ψ, hψ⟩ := ring_hom_lift_injective (algebraMap R (Localization.Away (θ a))) algebra_map_injective_3 (Φ.comp h1)
    (fun y => by
      obtain ⟨l, hl, e⟩ := hle y y.2
      have e' : h1 y = l := hj (by rw [h_ring_hom_right_inv, e])
      rw [RingHom.comp_apply, e']
      exact hl)
  refine ⟨ψ, ?_⟩
  ext x
  apply algebra_map_injective_3
  have e1 := RingHom.congr_fun hψ (Subalgebra.inclusion h_le_a x)
  have e2 : h1 (Subalgebra.inclusion h_le_a x) = algebraMap A (Localization.Away a) x :=
    hj (by rw [h_ring_hom_right_inv, h_j_invariant_algebraic]; rfl)
  refine e1.trans ?_
  rw [RingHom.comp_apply, e2, hΦ]

structure span_structure (Y : auxiliary_polynomial_system_height_bound_transcendence k K) where
  R : ℕ
  e : ℕ
  g : Fin (R + 1) → K
  g_nonzero : ∀ l, g l ≠ 0
  a : ∀ b, Fin (R + 1) → Y.local_deriv_bound b
  a_expr_formula : ∀ b l, (a b l : K) = g l / Y.x b ^ e

namespace span_structure

variable {Y : auxiliary_polynomial_system_height_bound_transcendence k K} (G : span_structure Y)

def fin_prod_equiv : Fin (Y.M + 1) × Fin (G.R + 1) ≃ Fin ((Y.M + 1) * G.R + Y.M + 1) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem fin_prod_equiv_zero_zero : G.fin_prod_equiv (0, 0) = 0 := by
  ext
  simp [fin_prod_equiv, finProdFinEquiv]

def make_instance : auxiliary_polynomial_system_height_bound_transcendence k K where
  M := (Y.M + 1) * G.R + Y.M
  x j := Y.x (G.fin_prod_equiv.symm j).1 * G.g (G.fin_prod_equiv.symm j).2 / G.g 0
  x_zero := by
    rw [show G.fin_prod_equiv.symm 0 = (0, 0) from G.fin_prod_equiv.symm_apply_eq.mpr G.fin_prod_equiv_zero_zero.symm]
    rw [Y.x_zero, one_mul]
    exact div_self (G.g_nonzero 0)
  x_ne := by
    intro j
    exact div_ne_zero (mul_ne_zero (Y.x_ne _) (G.g_nonzero _)) (G.g_nonzero 0)
  adjoin_eq_top_4 := by
    rw [eq_top_iff, ← Y.adjoin_eq_top_4]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨i, rfl⟩
    refine ⟨G.fin_prod_equiv (i, 0), ?_⟩
    simp [mul_div_assoc, div_self (G.g_nonzero 0)]

theorem constructed_x_at_index (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) :
    G.make_instance.x (G.fin_prod_equiv (i, l)) = Y.x i * G.g l / G.g 0 := by
  simp [make_instance]

theorem cross_ratio_identity_valuation_construction_and_ratio_identities (i i' : Fin (Y.M + 1)) (l m : Fin (G.R + 1)) :
    G.make_instance.x (G.fin_prod_equiv (i', m)) / G.make_instance.x (G.fin_prod_equiv (i, l)) =
      Y.x i' / Y.x i * (G.g m / G.g l) := by
  rw [constructed_x_at_index, constructed_x_at_index]
  have := Y.x_ne i
  have := Y.x_ne i'
  have := G.g_nonzero l
  have := G.g_nonzero m
  have := G.g_nonzero 0
  field_simp

theorem a_values_nonzero (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) : (G.a i l : K) ≠ 0 := by
  rw [G.a_expr_formula]
  exact div_ne_zero (G.g_nonzero l) (pow_ne_zero _ (Y.x_ne i))

theorem a_ratio_property (i : Fin (Y.M + 1)) (l m : Fin (G.R + 1)) :
    G.g m / G.g l * (G.a i l : K) = G.a i m := by
  rw [G.a_expr_formula, G.a_expr_formula]
  have := G.g_nonzero l
  have := pow_ne_zero G.e (Y.x_ne i)
  field_simp

theorem subalgebra_inclusion (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) :
    Y.local_deriv_bound i ≤ G.make_instance.local_deriv_bound (G.fin_prod_equiv (i, l)) := by
  refine Algebra.adjoin_le ?_
  rintro _ ⟨i', rfl⟩
  refine Algebra.subset_adjoin ⟨G.fin_prod_equiv (i', l), ?_⟩
  change G.make_instance.x (G.fin_prod_equiv (i', l)) / G.make_instance.x (G.fin_prod_equiv (i, l)) = Y.x i' / Y.x i
  rw [G.cross_ratio_identity_valuation_construction_and_ratio_identities, div_self (G.g_nonzero l), mul_one]

theorem X_element_in_A (i : Fin (Y.M + 1)) (l m : Fin (G.R + 1)) :
    G.g m / G.g l ∈ G.make_instance.local_deriv_bound (G.fin_prod_equiv (i, l)) := by
  refine Algebra.subset_adjoin ⟨G.fin_prod_equiv (i, m), ?_⟩
  change G.make_instance.x (G.fin_prod_equiv (i, m)) / G.make_instance.x (G.fin_prod_equiv (i, l)) = G.g m / G.g l
  rw [G.cross_ratio_identity_valuation_construction_and_ratio_identities, div_self (Y.x_ne i), one_mul]

theorem subalgebra_generated_by_g_ratios (i : Fin (Y.M + 1)) (l : Fin (G.R + 1)) :
    ∀ y ∈ G.make_instance.local_deriv_bound (G.fin_prod_equiv (i, l)),
      y ∈ Algebra.adjoin (Y.local_deriv_bound i) (Set.range fun m => G.g m / G.g l) := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    obtain ⟨⟨i', m⟩, rfl⟩ := G.fin_prod_equiv.surjective j
    change G.make_instance.x (G.fin_prod_equiv (i', m)) / G.make_instance.x (G.fin_prod_equiv (i, l)) ∈ _
    rw [G.cross_ratio_identity_valuation_construction_and_ratio_identities]
    have h1 : Y.x i' / Y.x i ∈ Y.local_deriv_bound i := Algebra.subset_adjoin ⟨i', rfl⟩
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (⟨_, h1⟩ : Y.local_deriv_bound i))
      (Algebra.subset_adjoin ⟨m, rfl⟩)
  | algebraMap r =>
    exact Subalgebra.algebraMap_mem _ (⟨_, (Y.local_deriv_bound i).algebraMap_mem r⟩ : Y.local_deriv_bound i)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

end span_structure

end bounded_height_framework.main_multivariable_approximation.open_immersion_and_ideal_sheaf_lifting
