import Mathlib

open Polynomial

namespace ideal_sheaf_smooth_resolution

variable {R : Type*} [CommRing R]

private theorem mem_one_of_mem_ideal (I : Ideal R) {a : R} (ha : a ∈ I) : a ∈ I ^ 1 := by
  rwa [pow_one]

private theorem mem_zero_ideal (I : Ideal R) (r : R) : r ∈ I ^ 0 := by
  rw [pow_zero, Ideal.one_eq_top]
  exact Submodule.mem_top

noncomputable def reesAlgebra_degree_component (I : Ideal R) (n : ℕ) : Submodule R ↥(reesAlgebra I) :=
  Submodule.comap (reesAlgebra I).val.toLinearMap
    (LinearMap.range (Polynomial.monomial (R := R) n))

theorem mem_degree_component_iff_monomial (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ reesAlgebra_degree_component I n ↔ ∃ r ∈ I ^ n, (p : R[X]) = Polynomial.monomial n r := by
  have hmem : p ∈ reesAlgebra_degree_component I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [hmem]
  constructor
  · rintro ⟨r, hr⟩
    have hp : (p : R[X]).coeff n ∈ I ^ n := (mem_reesAlgebra_iff I _).mp p.2 n
    have h_deg : (Polynomial.monomial n r : R[X]).coeff n = r := by simp
    rw [← hr, h_deg] at hp
    exact ⟨r, hp, hr.symm⟩
  · rintro ⟨r, -, hpr⟩
    exact ⟨r, hpr.symm⟩

theorem mem_degree_component_iff_coeff (I : Ideal R) (n : ℕ) (p : ↥(reesAlgebra I)) :
    p ∈ reesAlgebra_degree_component I n ↔ ∀ i, i ≠ n → (p : R[X]).coeff i = 0 := by
  have key : p ∈ reesAlgebra_degree_component I n ↔ ∃ r : R, Polynomial.monomial n r = (p : R[X]) := Iff.rfl
  rw [key]
  constructor
  · rintro ⟨r, hr⟩ i hi
    rw [← hr, Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
  · intro h
    refine ⟨(p : R[X]).coeff n, ?_⟩
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simp
    · simp [Polynomial.coeff_monomial, Ne.symm hi, h i hi]

theorem one_mem_degree_zero (I : Ideal R) : (1 : ↥(reesAlgebra I)) ∈ reesAlgebra_degree_component I 0 := by
  show ((1 : ↥(reesAlgebra I)) : R[X]) ∈ LinearMap.range (Polynomial.monomial (R := R) 0)
  refine LinearMap.mem_range.2 ⟨1, ?_⟩
  simp

theorem mul_mem_degree_add (I : Ideal R) {m n : ℕ} {p q : ↥(reesAlgebra I)}
    (hp : p ∈ reesAlgebra_degree_component I m) (hq : q ∈ reesAlgebra_degree_component I n) :
    p * q ∈ reesAlgebra_degree_component I (m + n) := by
  have key : ∀ (k : ℕ) (x : ↥(reesAlgebra I)),
      x ∈ reesAlgebra_degree_component I k ↔ ∃ r : R, Polynomial.monomial k r = (x : R[X]) :=
    fun _ _ => Iff.rfl
  obtain ⟨a, ha⟩ := (key m p).1 hp
  obtain ⟨b, hb⟩ := (key n q).1 hq
  refine (key (m + n) (p * q)).2 ⟨a * b, ?_⟩
  have hpq : ((p * q : ↥(reesAlgebra I)) : R[X]) = (p : R[X]) * (q : R[X]) := rfl
  rw [hpq, ← ha, ← hb, Polynomial.monomial_mul_monomial]

instance reesAlgebra_graded_monoid (I : Ideal R) : SetLike.GradedMonoid (reesAlgebra_degree_component I) where
  one_mem := one_mem_degree_zero I
  mul_mem := @fun _ _ _ _ hp hq => mul_mem_degree_add I hp hq

theorem reesAlgebra_iSupIndep (I : Ideal R) : iSupIndep (reesAlgebra_degree_component I) := by
  intro n
  rw [Submodule.disjoint_def]
  intro p hp hp'
  have hcoeff : ∀ i, i ≠ n → (p : R[X]).coeff i = 0 :=
    (mem_degree_component_iff_coeff I n p).1 hp
  have existence_of_differentiable_determinant_function : (⨆ (j : ℕ) (_ : j ≠ n), reesAlgebra_degree_component I j) ≤
      LinearMap.ker ((Polynomial.lcoeff R n).comp ((reesAlgebra I).val.toLinearMap)) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    have hx' := (mem_degree_component_iff_coeff I j x).1 hx n (Ne.symm hj)
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using hx'
  have hpn : (p : R[X]).coeff n = 0 := by
    have h := existence_of_differentiable_determinant_function hp'
    simpa [LinearMap.mem_ker, Polynomial.lcoeff_apply] using h
  have hp0 : (p : R[X]) = 0 := by
    ext i
    rcases eq_or_ne i n with rfl | hi
    · simpa using hpn
    · simpa using hcoeff i hi
  exact Subtype.ext (by simpa using hp0)

private theorem coeff_mem_ideal_power (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((p : R[X])).coeff i ∈ I ^ i := p.2 i

private theorem monomial_mem_degree_component (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    (⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩ : ↥(reesAlgebra I))
      ∈ reesAlgebra_degree_component I n := by
  refine (mem_degree_component_iff_coeff I n _).2 fun i hi => ?_
  show (Polynomial.monomial n r : R[X]).coeff i = 0
  rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]

theorem iSup_degree_components_eq_top (I : Ideal R) : (⨆ n : ℕ, reesAlgebra_degree_component I n) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun p => ?_
  have complex_sign_to_zmod2 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (coeff_mem_ideal_power I p i)⟩ : ↥(reesAlgebra I)) :=
    complex_sign_to_zmod2 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i
    (monomial_mem_degree_component I (coeff_mem_ideal_power I p i))

theorem reesAlgebra_isInternal (I : Ideal R) : DirectSum.IsInternal (reesAlgebra_degree_component I) := by
  exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top (reesAlgebra_degree_component I)).2
    ⟨reesAlgebra_iSupIndep I, iSup_degree_components_eq_top I⟩

private noncomputable def reesAlgebra_direct_sum_equiv (I : Ideal R) :
    DirectSum ℕ (fun n => ↥(reesAlgebra_degree_component I n)) ≃ ↥(reesAlgebra I) :=
  Equiv.ofBijective (DirectSum.coeAddMonoidHom (reesAlgebra_degree_component I)) (reesAlgebra_isInternal I)

private theorem reesAlgebra_direct_sum_coe_left_inverse (I : Ideal R) :
    Function.LeftInverse (DirectSum.coeAddMonoidHom (reesAlgebra_degree_component I))
      ⇑(reesAlgebra_direct_sum_equiv I).symm :=
  fun x => (reesAlgebra_direct_sum_equiv I).apply_symm_apply x

private theorem reesAlgebra_direct_sum_coe_right_inverse (I : Ideal R) :
    Function.RightInverse (DirectSum.coeAddMonoidHom (reesAlgebra_degree_component I))
      ⇑(reesAlgebra_direct_sum_equiv I).symm :=
  fun x => (reesAlgebra_direct_sum_equiv I).symm_apply_apply x

noncomputable instance rees_algebra_graded_instance (I : Ideal R) :
    GradedAlgebra (reesAlgebra_degree_component I) where
  __ := reesAlgebra_graded_monoid I
  decompose' := ⇑(reesAlgebra_direct_sum_equiv I).symm
  left_inv := reesAlgebra_direct_sum_coe_left_inverse I
  right_inv := reesAlgebra_direct_sum_coe_right_inverse I

theorem algebra_map_mem_degree_zero (I : Ideal R) (r : R) :
    algebraMap R ↥(reesAlgebra I) r ∈ reesAlgebra_degree_component I 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ r (one_mem_degree_zero I)

noncomputable def rees_monomial (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ↥(reesAlgebra I) :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr hr⟩

@[simp] theorem rees_monomial_coe (I : Ideal R) (n : ℕ) (r : R) (hr : r ∈ I ^ n) :
    ((rees_monomial I n r hr : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial n r := rfl

theorem rees_monomial_mem_degree_n (I : Ideal R) {n : ℕ} {r : R} (hr : r ∈ I ^ n) :
    rees_monomial I n r hr ∈ reesAlgebra_degree_component I n := by
  rw [mem_degree_component_iff_monomial]
  exact ⟨r, hr, rees_monomial_coe I n r hr⟩

noncomputable def rees_algebra_of_mem (I : Ideal R) (a : R) (ha : a ∈ I) : ↥(reesAlgebra I) :=
  rees_monomial I 1 a (mem_one_of_mem_ideal I ha)

@[simp] theorem rees_algebra_of_mem_coe (I : Ideal R) (a : R) (ha : a ∈ I) :
    ((rees_algebra_of_mem I a ha : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 a := rfl

theorem rees_algebra_of_mem_degree_one (I : Ideal R) {a : R} (ha : a ∈ I) :
    rees_algebra_of_mem I a ha ∈ reesAlgebra_degree_component I 1 :=
  rees_monomial_mem_degree_n I (mem_one_of_mem_ideal I ha)

noncomputable def rees_algebra_of_ideal_elem (I : Ideal R) (a : ↥I) : ↥(reesAlgebra I) :=
  rees_algebra_of_mem I (a : R) a.2

@[simp] theorem rees_algebra_of_ideal_elem_coe (I : Ideal R) (a : ↥I) :
    ((rees_algebra_of_ideal_elem I a : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 (a : R) := rfl

theorem rees_algebra_of_ideal_elem_degree_one (I : Ideal R) (a : ↥I) : rees_algebra_of_ideal_elem I a ∈ reesAlgebra_degree_component I 1 :=
  rees_algebra_of_mem_degree_one I a.2

private noncomputable def rees_coeff_monomial (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ↥(reesAlgebra I) :=
  rees_monomial I i ((p : R[X]).coeff i) (coeff_mem_ideal_power I p i)

private theorem rees_coeff_monomial_coe (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    ((rees_coeff_monomial I p i : ↥(reesAlgebra I)) : R[X])
      = Polynomial.monomial i ((p : R[X]).coeff i) := rfl

private theorem rees_coeff_monomial_mem_degree (I : Ideal R) (p : ↥(reesAlgebra I)) (i : ℕ) :
    rees_coeff_monomial I p i ∈ reesAlgebra_degree_component I i := by
  refine (mem_degree_component_iff_coeff I i _).2 fun j hj => ?_
  rw [rees_coeff_monomial_coe, Polynomial.coeff_monomial, if_neg (Ne.symm hj)]

private theorem rees_decomposition_sum (I : Ideal R) (p : ↥(reesAlgebra I)) :
    p = ∑ i ∈ (p : R[X]).support, rees_coeff_monomial I p i := by
  have complex_sign_to_zmod2 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  exact complex_sign_to_zmod2 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)

private theorem rees_degree_n_plus_one_in_span (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ (n + 1) →
      ∀ x : ↥(reesAlgebra I), (x : R[X]) = Polynomial.monomial (n + 1) r →
        x ∈ Ideal.span (Set.range (rees_algebra_of_ideal_elem I)) := by
  intro n
  induction n with
  | zero =>
    intro r hr x hx
    have hr' : r ∈ I := by simpa using hr
    have hxe : x = rees_algebra_of_ideal_elem I ⟨r, hr'⟩ := Subtype.ext (hx.trans rfl)
    rw [hxe]
    exact Ideal.subset_span (Set.mem_range_self _)
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on'
      (C := fun s _ => ∀ x : ↥(reesAlgebra I),
        (x : R[X]) = Polynomial.monomial (n + 1 + 1) s →
          x ∈ Ideal.span (Set.range (rees_algebra_of_ideal_elem I))) ?_ ?_ hr
    · intro m hm a ha x hx
      have hy : rees_monomial I (n + 1) m hm ∈ Ideal.span (Set.range (rees_algebra_of_ideal_elem I)) :=
        ih m hm (rees_monomial I (n + 1) m hm) rfl
      have co_intertwining : ((rees_monomial I (n + 1) m hm * rees_algebra_of_ideal_elem I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
          = Polynomial.monomial (n + 1 + 1) (m * a) := by
        show (Polynomial.monomial (n + 1) m : R[X]) * Polynomial.monomial 1 a
            = Polynomial.monomial (n + 1 + 1) (m * a)
        rw [Polynomial.monomial_mul_monomial]
      have hxe : x = rees_monomial I (n + 1) m hm * rees_algebra_of_ideal_elem I ⟨a, ha⟩ :=
        Subtype.ext (hx.trans co_intertwining.symm)
      rw [hxe]
      exact Ideal.mul_mem_right _ _ hy
    · intro s hs t ht hs' ht' x hx
      have aeval_homogeneous_scaling_span_integrality_transcendence : s ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact hs
      have htm : t ∈ I ^ (n + 1 + 1) := by rw [pow_succ]; exact ht
      have hxe : x = rees_monomial I (n + 1 + 1) s aeval_homogeneous_scaling_span_integrality_transcendence
          + rees_monomial I (n + 1 + 1) t htm := by
        refine Subtype.ext ?_
        show (x : R[X]) = Polynomial.monomial (n + 1 + 1) s + Polynomial.monomial (n + 1 + 1) t
        rw [hx]
        exact map_add (Polynomial.monomial (R := R) (n + 1 + 1)) s t
      rw [hxe]
      exact add_mem (hs' _ rfl) (ht' _ rfl)

theorem irrelevant_ideal_le_span_degree_one (I : Ideal R) :
    (HomogeneousIdeal.irrelevant (reesAlgebra_degree_component I)).toIdeal ≤
      Ideal.span (Set.range (rees_algebra_of_ideal_elem I)) := by
  intro p hp
  have hp1 : p ∈ HomogeneousIdeal.irrelevant (reesAlgebra_degree_component I) := hp
  rw [HomogeneousIdeal.mem_irrelevant_iff] at hp1
  have hsum : p = ∑ i ∈ (p : R[X]).support, rees_coeff_monomial I p i := rees_decomposition_sum I p
  have map_sum_matrix_bundle : (GradedRing.proj (reesAlgebra_degree_component I) 0)
        (∑ i ∈ (p : R[X]).support, rees_coeff_monomial I p i)
      = ∑ i ∈ (p : R[X]).support, (GradedRing.proj (reesAlgebra_degree_component I) 0) (rees_coeff_monomial I p i) :=
    map_sum (GradedRing.proj (reesAlgebra_degree_component I) 0) (fun i => rees_coeff_monomial I p i)
      ((p : R[X]).support)
  have h_sum_eq_6 : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (reesAlgebra_degree_component I) 0) (rees_coeff_monomial I p i) = 0 := by
    rw [← map_sum_matrix_bundle, ← hsum]
    exact hp1
  have sieve_exists : ∑ i ∈ (p : R[X]).support,
      (GradedRing.proj (reesAlgebra_degree_component I) 0) (rees_coeff_monomial I p i)
      = (GradedRing.proj (reesAlgebra_degree_component I) 0) (rees_coeff_monomial I p 0) := by
    refine Finset.sum_eq_single 0 (fun i _ hi => ?_) (fun h0 => ?_)
    · rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne (reesAlgebra_degree_component I) (rees_coeff_monomial_mem_degree I p i) hi
    · have hc : (p : R[X]).coeff 0 = 0 :=
        not_not.mp (fun h => h0 (Polynomial.mem_support_iff.mpr h))
      have hz : rees_coeff_monomial I p 0 = 0 := by
        refine Subtype.ext ?_
        show Polynomial.monomial 0 ((p : R[X]).coeff 0) = (0 : R[X])
        rw [hc, map_zero]
      rw [hz, map_zero]
  have norm_nonneg_z : rees_coeff_monomial I p 0 = 0 := by
    have h1 : (GradedRing.proj (reesAlgebra_degree_component I) 0) (rees_coeff_monomial I p 0) = 0 := by
      rw [← sieve_exists]
      exact h_sum_eq_6
    rw [GradedRing.proj_apply,
      DirectSum.decompose_of_mem_same (reesAlgebra_degree_component I) (rees_coeff_monomial_mem_degree I p 0)] at h1
    exact h1
  rw [hsum]
  refine sum_mem fun i _ => ?_
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [norm_nonneg_z]
    exact zero_mem _
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    exact rees_degree_n_plus_one_in_span I k ((p : R[X]).coeff (k + 1))
      (coeff_mem_ideal_power I p (k + 1)) (rees_coeff_monomial I p (k + 1))
      (rees_coeff_monomial_coe I p (k + 1))

private theorem monomial_in_adjoin_degree_one (I : Ideal R) :
    ∀ (n : ℕ) (r : R), r ∈ I ^ n →
      ∃ x : ↥(reesAlgebra I), x ∈ Algebra.adjoin R (Set.range (rees_algebra_of_ideal_elem I)) ∧
        (x : R[X]) = Polynomial.monomial n r := by
  intro n
  induction n with
  | zero =>
    intro r _
    refine ⟨algebraMap R ↥(reesAlgebra I) r, Subalgebra.algebraMap_mem _ r, ?_⟩
    rw [Polynomial.monomial_zero_left, Polynomial.C_eq_algebraMap]
    rfl
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro a ha b hb
      obtain ⟨x, hx, hxv⟩ := ih a ha
      refine ⟨x * rees_algebra_of_ideal_elem I ⟨b, hb⟩,
        mul_mem hx (Algebra.subset_adjoin ⟨⟨b, hb⟩, rfl⟩), ?_⟩
      have hcoe : ((x * rees_algebra_of_ideal_elem I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X])
          = (x : R[X]) * ((rees_algebra_of_ideal_elem I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) := rfl
      have hg : ((rees_algebra_of_ideal_elem I ⟨b, hb⟩ : ↥(reesAlgebra I)) : R[X]) = Polynomial.monomial 1 b := rfl
      rw [hcoe, hxv, hg, Polynomial.monomial_mul_monomial]
    · rintro u v ⟨x, hx, hxv⟩ ⟨y, hy, hyv⟩
      refine ⟨x + y, add_mem hx hy, ?_⟩
      have complex_eq_sum_deriv : ((x + y : ↥(reesAlgebra I)) : R[X]) = (x : R[X]) + (y : R[X]) := rfl
      rw [complex_eq_sum_deriv, hxv, hyv, map_add]

theorem adjoin_degree_one_is_top (I : Ideal R) :
    Algebra.adjoin R (Set.range (rees_algebra_of_ideal_elem I)) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  have complex_sign_to_zmod2 : ∀ x y : ↥(reesAlgebra I),
      (reesAlgebra I).val x = (reesAlgebra I).val y → x = y := fun _ _ h => Subtype.ext h
  have hsum : p = ∑ i ∈ (p : R[X]).support,
      (⟨Polynomial.monomial i ((p : R[X]).coeff i),
        reesAlgebra.monomial_mem.mpr (coeff_mem_ideal_power I p i)⟩ : ↥(reesAlgebra I)) :=
    complex_sign_to_zmod2 _ _ (by rw [map_sum]; exact Polynomial.as_sum_support _)
  rw [hsum]
  refine sum_mem fun i _ => ?_
  obtain ⟨x, hx, hxv⟩ :=
    monomial_in_adjoin_degree_one I i ((p : R[X]).coeff i)
      (coeff_mem_ideal_power I p i)
  have hxe : x = (⟨Polynomial.monomial i ((p : R[X]).coeff i),
      reesAlgebra.monomial_mem.mpr (coeff_mem_ideal_power I p i)⟩ : ↥(reesAlgebra I)) :=
    Subtype.ext hxv
  subst hxe
  exact hx

private theorem monomial_succ_in_span_degree_one (I : Ideal R) (m : ℕ) (r : R)
    (hr : r ∈ I ^ (m + 1)) :
    ∃ q ∈ Ideal.span (Set.range (rees_algebra_of_ideal_elem I)), (q : R[X]) = Polynomial.monomial (m + 1) r := by
  rw [pow_succ] at hr
  refine Submodule.mul_induction_on hr ?_ ?_
  · intro x hx a ha
    refine ⟨rees_monomial I m x hx * rees_algebra_of_ideal_elem I ⟨a, ha⟩,
      Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self _)), ?_⟩
    show ((rees_monomial I m x hx : ↥(reesAlgebra I)) : R[X])
        * ((rees_algebra_of_ideal_elem I ⟨a, ha⟩ : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x * ((⟨a, ha⟩ : ↥I) : R))
    rw [rees_monomial_coe, rees_algebra_of_ideal_elem_coe, Polynomial.monomial_mul_monomial]
  · rintro x y ⟨qx, q_pair, hx⟩ ⟨h_eq_3, hq_mem, hy⟩
    refine ⟨qx + h_eq_3, Ideal.add_mem _ q_pair hq_mem, ?_⟩
    show ((qx : ↥(reesAlgebra I)) : R[X]) + ((h_eq_3 : ↥(reesAlgebra I)) : R[X])
        = Polynomial.monomial (m + 1) (x + y)
    rw [hx, hy, map_add]

theorem rees_monomial_in_span_degree_one (I : Ideal R) {n : ℕ} (hn : 0 < n) {r : R}
    (hr : r ∈ I ^ n) :
    rees_monomial I n r hr ∈ Ideal.span (Set.range (rees_algebra_of_ideal_elem I)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨q, hq, hcoe⟩ := monomial_succ_in_span_degree_one I m r hr
  have h_approx_4 : rees_monomial I (m + 1) r hr = q :=
    Subtype.ext (by
      show Polynomial.monomial (m + 1) r = (q : R[X])
      exact hcoe.symm)
  rw [h_approx_4]
  exact hq

noncomputable def rees_degree_one_map (I : Ideal R) (a : ↥I) : ↥(reesAlgebra_degree_component I 1) :=
  ⟨rees_algebra_of_ideal_elem I a, rees_algebra_of_ideal_elem_degree_one I a⟩

private theorem rees_degree_one_map_add (I : Ideal R) (a b : ↥I) :
    rees_degree_one_map I (a + b) = rees_degree_one_map I a + rees_degree_one_map I b := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 1 ((a : R) + (b : R)) : R[X])
      = Polynomial.monomial 1 (a : R) + Polynomial.monomial 1 (b : R)
  rw [map_add]

private theorem rees_degree_one_map_smul (I : Ideal R) (r : R) (a : ↥I) :
    rees_degree_one_map I (r • a) = r • rees_degree_one_map I a := by
  have key : (Polynomial.monomial 1 ((r • a : ↥I) : R) : R[X])
      = r • (Polynomial.monomial 1 ((a : ↥I) : R) : R[X]) := by
    simp [Polynomial.smul_monomial]
  exact Subtype.ext (Subtype.ext key)

noncomputable def rees_degree_one_linear_map (I : Ideal R) : ↥I →ₗ[R] ↥(reesAlgebra_degree_component I 1) where
  toFun := rees_degree_one_map I
  map_add' := rees_degree_one_map_add I
  map_smul' := fun r a => rees_degree_one_map_smul I r a

noncomputable def rees_degree_zero_map (I : Ideal R) (r : R) : ↥(reesAlgebra_degree_component I 0) :=
  ⟨rees_monomial I 0 r (mem_zero_ideal I r),
    rees_monomial_mem_degree_n I (mem_zero_ideal I r)⟩

private theorem rees_degree_zero_map_one (I : Ideal R) : rees_degree_zero_map I 1 = 1 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (1 : R) : R[X]) = _
  exact Polynomial.monomial_zero_one

private theorem rees_degree_zero_map_mul (I : Ideal R) (r s : R) :
    rees_degree_zero_map I (r * s) = rees_degree_zero_map I r * rees_degree_zero_map I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r * s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) * (Polynomial.monomial 0 s : R[X])
  exact (Polynomial.monomial_mul_monomial 0 0 r s).symm

private theorem rees_degree_zero_map_zero (I : Ideal R) : rees_degree_zero_map I 0 = 0 := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (0 : R) : R[X]) = 0
  rw [map_zero]

private theorem rees_degree_zero_map_add (I : Ideal R) (r s : R) :
    rees_degree_zero_map I (r + s) = rees_degree_zero_map I r + rees_degree_zero_map I s := by
  refine Subtype.ext (Subtype.ext ?_)
  show (Polynomial.monomial 0 (r + s) : R[X])
      = (Polynomial.monomial 0 r : R[X]) + (Polynomial.monomial 0 s : R[X])
  exact map_add (Polynomial.monomial (R := R) 0) r s

noncomputable def rees_degree_zero_ring_hom (I : Ideal R) : R →+* ↥(reesAlgebra_degree_component I 0) where
  toFun := rees_degree_zero_map I
  map_one' := rees_degree_zero_map_one I
  map_mul' := rees_degree_zero_map_mul I
  map_zero' := rees_degree_zero_map_zero I
  map_add' := rees_degree_zero_map_add I

@[simp] theorem rees_degree_zero_coe_eq_C (I : Ideal R) (r : R) :
    ((rees_degree_zero_ring_hom I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  show (Polynomial.monomial 0 r : R[X]) = Polynomial.C r
  simp

theorem rees_algebra_quotient_injective (I : Ideal R) :
    Function.Injective (rees_degree_zero_ring_hom I) := by
  intro r s h
  have h1 := congrArg (fun x : ↥(reesAlgebra_degree_component I 0) => ((x : ↥(reesAlgebra I)) : R[X])) h
  have h2 : (Polynomial.monomial 0 r : R[X]) = Polynomial.monomial 0 s := h1
  have h3 : (Polynomial.monomial 0 r : R[X]).coeff 0 = (Polynomial.monomial 0 s : R[X]).coeff 0 :=
    congrArg (fun p : R[X] => p.coeff 0) h2
  simpa using h3

theorem rees_algebra_quotient_surjective (I : Ideal R) :
    Function.Surjective (rees_degree_zero_ring_hom I) := by
  rintro ⟨x, hx⟩
  have co_intertwining : ∀ i, i ≠ 0 → ((x : ↥(reesAlgebra I)) : R[X]).coeff i = 0 :=
    (mem_degree_component_iff_coeff I 0 x).1 hx
  refine ⟨((x : ↥(reesAlgebra I)) : R[X]).coeff 0, Subtype.ext (Subtype.ext ?_)⟩
  show (Polynomial.monomial 0 (((x : ↥(reesAlgebra I)) : R[X]).coeff 0) : R[X])
      = ((x : ↥(reesAlgebra I)) : R[X])
  ext i
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · rw [Polynomial.coeff_monomial, if_neg (Ne.symm hi)]
    exact (co_intertwining i hi).symm

theorem rees_algebra_quotient_bijective (I : Ideal R) :
    Function.Bijective (rees_degree_zero_ring_hom I) :=
  ⟨rees_algebra_quotient_injective I, rees_algebra_quotient_surjective I⟩

noncomputable def rees_algebra_degree_zero_ring_equiv (I : Ideal R) : R ≃+* ↥(reesAlgebra_degree_component I 0) :=
  RingEquiv.ofBijective (rees_degree_zero_ring_hom I) (rees_algebra_quotient_bijective I)

@[simp] theorem rees_algebra_ring_equiv_coe (I : Ideal R) (r : R) :
    rees_algebra_degree_zero_ring_equiv I r = rees_degree_zero_ring_hom I r := rfl

theorem rees_algebra_ring_equiv_to_polynomial (I : Ideal R) (r : R) :
    ((rees_algebra_degree_zero_ring_equiv I r : ↥(reesAlgebra I)) : R[X]) = Polynomial.C r := by
  simp only [rees_algebra_ring_equiv_coe, rees_degree_zero_coe_eq_C]

end ideal_sheaf_smooth_resolution
