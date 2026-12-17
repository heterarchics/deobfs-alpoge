import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace field_props_implies_prop_g

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem rank_quotient_additivity {N M P : Submodule k K} (hNM : N ≤ M) (hm_applied : M ≤ P) :
    Module.rank k (Quot P N) = Module.rank k (Quot P M) + Module.rank k (Quot M N) := by
  have hS : N.submoduleOf P ≤ M.submoduleOf P := fun x hx => hNM hx
  let g : Quot P N →ₗ[k] Quot P M := Submodule.factor hS
  let f : M →ₗ[k] Quot P N := (N.submoduleOf P).mkQ ∘ₗ Submodule.inclusion hm_applied
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  have existence_of_differentiable_determinant_function : LinearMap.ker f = N.submoduleOf M := by
    ext x
    show (N.submoduleOf P).mkQ (Submodule.inclusion hm_applied x) = 0 ↔ x ∈ N.submoduleOf M
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Iff.rfl
  have hrange : LinearMap.range f = LinearMap.ker g := by
    ext q
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    constructor
    · rintro ⟨x, hx⟩
      have h1 := (Submodule.Quotient.eq _).mp hx
      simp only [LinearMap.mem_ker, g]
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      have h2 : ((p : K)) = (x : K) - ((Submodule.inclusion hm_applied x - p : P) : K) := by
        simp
      show (p : K) ∈ M
      rw [h2]
      exact M.sub_mem x.2 (hNM h1)
    · intro hp
      simp only [LinearMap.mem_ker, g] at hp
      rw [← Submodule.mkQ_apply, Submodule.factor_mk, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero] at hp
      exact ⟨⟨p, hp⟩, rfl⟩
  have e1 : Quot M N ≃ₗ[k] LinearMap.range f :=
    (Submodule.quotEquivOfEq _ _ existence_of_differentiable_determinant_function.symm).trans f.quotKerEquivRange
  have h3 := LinearMap.rank_range_add_rank_ker g
  rw [LinearMap.range_eq_top.mpr hg, rank_top, ← hrange, ← e1.rank_eq] at h3
  exact h3.symm

theorem rank_quotient_eq_zero {M N : Submodule k K} (h : M ≤ N) : Module.rank k (Quot M N) = 0 := by
  have : Subsingleton (Quot M N) := by
    constructor
    intro a b
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [Submodule.Quotient.eq]
    exact h (M.sub_mem a.2 b.2)
  exact rank_subsingleton' k _

theorem rank_quotient_invariant_under_injective_map (f : K →ₗ[k] K) (hf : Function.Injective f) {M N M' N' : Submodule k K}
    (hM : M.map f = M') (hN : N.map f = N') :
    Module.rank k (Quot M N) = Module.rank k (Quot M' N') := by
  subst hM hN
  let e := M.equivMapOfInjective f hf
  refine (Submodule.Quotient.equiv (N.submoduleOf M) ((N.map f).submoduleOf (M.map f)) e ?_).rank_eq
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · intro hy
    obtain ⟨z, hz, hzy⟩ := hy
    obtain ⟨w, hw, hwy⟩ := y.2
    have hzw : z = w := hf (hzy.trans hwy.symm)
    subst hzw
    refine ⟨⟨z, hw⟩, hz, ?_⟩
    ext
    simp [e, hwy]

theorem rank_quotient_inf_sup_symmetry (p p' : Submodule k K) :
    Module.rank k (Quot p (p ⊓ p')) = Module.rank k (Quot (p ⊔ p') p') := by
  refine ((Submodule.quotEquivOfEq _ _ ?_).trans
    (LinearMap.quotientInfEquivSupQuotient p p')).rank_eq
  ext x
  simp [Submodule.submoduleOf]

theorem rank_decomposition_rank_quotient_and_integral_closure {h_zero_smul L : Submodule k K} (h : h_zero_smul ≤ L) :
    Module.rank k L = Module.rank k (Quot L h_zero_smul) + Module.rank k h_zero_smul := by
  rw [← (Submodule.submoduleOfEquivOfLe h).rank_eq]
  exact (Submodule.rank_quotient_add_rank _).symm

end field_props_implies_prop_g

namespace field_props_implies_prop_g

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_map_mul_left {B : Submodule k K} {u x : K} (hu : u ≠ 0) :
    x ∈ B.map (LinearMap.mulLeft k u) ↔ u⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    simpa [← mul_assoc, inv_mul_cancel₀ hu] using hb
  · intro h
    exact ⟨u⁻¹ * x, h, by simp [← mul_assoc, mul_inv_cancel₀ hu]⟩

theorem membership_iff_is_integral {t x : K} : x ∈ convex_closure k t ↔ IsIntegral (Algebra.adjoin k {t}) x := by
  unfold convex_closure
  rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]

theorem mem_weighted_homogeneous_self (t : K) : t ∈ convex_closure k t :=
  membership_iff_is_integral.mpr (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
    (x := ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩))

theorem integral_closure_power_intersection {t : K} (height_of_finite_family_nonneg : t ≠ 0) (m : ℕ) : integral_pair_set k t m =
    (convex_closure k t).toSubmodule ⊓ (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  apply le_antisymm
  · rw [integral_pair_set, Submodule.span_le]
    rintro f ⟨h1, h2⟩
    refine ⟨membership_iff_is_integral.mpr h1, (mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg)).mpr ?_⟩
    rw [← div_eq_inv_mul]
    exact membership_iff_is_integral.mpr h2
  · rintro f ⟨h1, h2⟩
    apply Submodule.subset_span
    refine ⟨membership_iff_is_integral.mp h1, ?_⟩
    rw [div_eq_inv_mul]
    exact membership_iff_is_integral.mp ((mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg)).mp h2)

section
variable {t : K} (height_of_finite_family_nonneg : t ≠ 0)
include height_of_finite_family_nonneg

theorem mul_preserves_scaled_integral_closure {m : ℕ} {b x : K} (hb : b ∈ convex_closure k t⁻¹)
    (hx : x ∈ (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    b * x ∈ (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  rw [mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg)] at hx ⊢
  rw [mul_left_comm]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem hb hx)

theorem scaled_integral_closure_monotone {m m' : ℕ} (h : m ≤ m') :
    (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
      (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m')) := by
  have hs : ∀ j : ℕ, (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ j)) ≤
      (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ (j + 1))) := by
    intro j x hx
    rw [mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg)] at hx ⊢
    have : (t ^ (j + 1))⁻¹ * x = t⁻¹ * ((t ^ j)⁻¹ * x) := by
      rw [pow_succ, mul_inv, mul_comm (t ^ j)⁻¹, mul_assoc]
    rw [this]
    exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (mem_weighted_homogeneous_self _) hx)
  exact monotone_nat_of_le_succ hs h

theorem integral_closure_le_scaled (m : ℕ) : (convex_closure k t⁻¹).toSubmodule ≤
    (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  intro x hx
  rw [mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg), ← inv_pow]
  exact (Subalgebra.mem_toSubmodule _).mpr (mul_mem (pow_mem (mem_weighted_homogeneous_self _) _) hx)

omit height_of_finite_family_nonneg in
theorem scaled_integral_closure_le_join (m : ℕ) : (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) ≤
    (convex_closure k t ⊔ convex_closure k t⁻¹).toSubmodule := by
  rintro x ⟨b, hb, rfl⟩
  exact (Subalgebra.mem_toSubmodule _).mpr
    (mul_mem (pow_mem (Algebra.mem_sup_left (mem_weighted_homogeneous_self t)) _) (Algebra.mem_sup_right hb))

theorem rank_scaled_integral_closure_formula (n : ℕ) (hn : Module.rank k (Quot (convex_closure k t⁻¹).toSubmodule
      ((convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n) (m : ℕ) :
    Module.rank k (Quot ((convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)))
      (convex_closure k t⁻¹).toSubmodule) = ((m * n : ℕ) : Cardinal) := by
  induction m with
  | zero =>
    rw [rank_quotient_eq_zero]
    · simp
    · intro x hx
      rw [mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg)] at hx
      simpa using hx
  | succ m ih =>
    rw [rank_quotient_additivity (integral_closure_le_scaled height_of_finite_family_nonneg m) (scaled_integral_closure_monotone height_of_finite_family_nonneg (Nat.le_succ m)), ih]
    have is_unit_preserved_under_ring_map : Module.rank k (Quot ((convex_closure k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ (m + 1)))) ((convex_closure k t⁻¹).toSubmodule.map
        (LinearMap.mulLeft k (t ^ m)))) = n := by
      rw [← hn]
      symm
      refine rank_quotient_invariant_under_injective_map (LinearMap.mulLeft k (t ^ (m + 1))) ?_ rfl ?_
      · intro a b hab
        exact mul_left_cancel₀ (pow_ne_zero _ height_of_finite_family_nonneg) hab
      · ext x
        rw [mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg), mem_map_mul_left (inv_ne_zero height_of_finite_family_nonneg),
          mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg)]
        have : t⁻¹⁻¹ * ((t ^ (m + 1))⁻¹ * x) = (t ^ m)⁻¹ * x := by
          rw [inv_inv, ← mul_assoc, pow_succ, mul_inv, mul_comm (t ^ m)⁻¹, ← mul_assoc,
            mul_inv_cancel₀ height_of_finite_family_nonneg, one_mul]
        rw [this]
    rw [is_unit_preserved_under_ring_map]
    push_cast
    ring

end

end field_props_implies_prop_g

namespace field_props_implies_prop_g

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem integral_closure_inf_trivial {t : K}
    (h2 : ∀ W : ValuationSubring K, Over k W → ((convex_closure k t : Set K) ⊆ W ↔ t ∈ W))
    (h2' : ∀ W : ValuationSubring K, Over k W → ((convex_closure k t⁻¹ : Set K) ⊆ W ↔ t⁻¹ ∈ W))
    (hPl : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) ↔ IsAlgebraic k f)
    (hc : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x) :
    (convex_closure k t).toSubmodule ⊓ (convex_closure k t⁻¹).toSubmodule = k ∙ (1 : K) := by
  apply le_antisymm
  · rintro f ⟨h0, h1⟩
    have cubic_diophantine_bound_for_helper_fn : ∀ W : ValuationSubring K, Over k W → f ∈ W := by
      intro W hW
      rcases W.mem_or_inv_mem t with h | h
      · exact (h2 W hW).mpr h h0
      · exact (h2' W hW).mpr h h1
    obtain ⟨c, hc'⟩ := hc f ((hPl f).mp cubic_diophantine_bound_for_helper_fn)
    exact Submodule.mem_span_singleton.mpr ⟨c, by rw [Algebra.smul_def, mul_one, hc']⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨one_mem (convex_closure k t), one_mem (convex_closure k t⁻¹)⟩

theorem eventual_join_decomposition {t : K} (height_of_finite_family_nonneg : t ≠ 0)
    [Module.Finite k (Quot (convex_closure k t).toSubmodule
      ((convex_closure k t).toSubmodule.map (LinearMap.mulLeft k t)))]
    (h3 : ∀ f, f ∈ convex_closure k t ⊔ convex_closure k t⁻¹ ↔ ∃ n : ℕ, t ^ n * f ∈ convex_closure k t)
    (h_g3_fixed : ∀ f, f ∈ convex_closure k t⁻¹ ⊔ convex_closure k t⁻¹⁻¹ ↔ ∃ n : ℕ, t⁻¹ ^ n * f ∈ convex_closure k t⁻¹) :
    ∃ m0 : ℕ, ∀ m, m0 ≤ m → (convex_closure k t ⊔ convex_closure k t⁻¹).toSubmodule ≤
      (convex_closure k t).toSubmodule ⊔
        (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := k) (M := Quot (convex_closure k t).toSubmodule
      ((convex_closure k t).toSubmodule.map (LinearMap.mulLeft k t)))
  choose y hy using fun i => Submodule.Quotient.mk_surjective _ (s i)
  have hM : ∀ i, ∃ n : ℕ,
      (y i : K) ∈ (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ n)) := by
    intro i
    obtain ⟨n, hn⟩ := (h_g3_fixed (y i)).mp (by rw [inv_inv]; exact Algebra.mem_sup_right (y i).2)
    refine ⟨n, (mem_map_mul_left (pow_ne_zero _ height_of_finite_family_nonneg)).mpr ?_⟩
    rw [← inv_pow]
    exact hn
  choose M hM using hM
  refine ⟨Finset.univ.sup M, fun m hm => ?_⟩
  have hy' : ∀ i, (y i : K) ∈ (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) :=
    fun i => scaled_integral_closure_monotone height_of_finite_family_nonneg ((Finset.le_sup (Finset.mem_univ i)).trans hm) (hM i)
  have key : ∀ j : ℕ, ∀ x ∈ convex_closure k t, t⁻¹ ^ j * x ∈ (convex_closure k t).toSubmodule ⊔
      (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m)) := by
    intro j
    induction j with
    | zero =>
      intro x hx
      rw [pow_zero, one_mul]
      exact Submodule.mem_sup_left hx
    | succ j ih =>
      intro x hx
      have hx' : Submodule.Quotient.mk (p := ((convex_closure k t).toSubmodule.map
          (LinearMap.mulLeft k t)).submoduleOf (convex_closure k t).toSubmodule)
          (⟨x, hx⟩ : (convex_closure k t).toSubmodule) ∈ span k (Set.range s) := by
        rw [hs]; exact Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hx'
      have hdiff : (⟨x, hx⟩ : (convex_closure k t).toSubmodule) - ∑ i, c i • y i ∈
          ((convex_closure k t).toSubmodule.map (LinearMap.mulLeft k t)).submoduleOf
            (convex_closure k t).toSubmodule := by
        rw [← Submodule.Quotient.eq, ← hc, ← Submodule.mkQ_apply, map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hy]
      obtain ⟨x1, hx1, h_diff⟩ := hdiff
      have hxe : x = ∑ i, c i • (y i : K) + t * x1 := by
        have h := h_diff
        simp only [LinearMap.mulLeft_apply, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
          Submodule.coe_sum, Submodule.coe_smul] at h
        linear_combination -h
      rw [hxe, mul_add, Finset.mul_sum]
      refine add_mem (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ => ?_)) ?_
      · rw [mul_smul_comm]
        exact Submodule.smul_mem _ _ (mul_preserves_scaled_integral_closure height_of_finite_family_nonneg (pow_mem (mem_weighted_homogeneous_self _) _) (hy' i))
      · have : t⁻¹ ^ (j + 1) * (t * x1) = t⁻¹ ^ j * x1 := by
          rw [pow_succ, mul_assoc, ← mul_assoc t⁻¹ t x1, inv_mul_cancel₀ height_of_finite_family_nonneg, one_mul]
        rw [this]
        exact ih x1 hx1
  intro f hf
  obtain ⟨n, hn⟩ := (h3 f).mp hf
  have : f = t⁻¹ ^ n * (t ^ n * f) := by
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ height_of_finite_family_nonneg), one_mul]
  rw [this]
  exact key n _ hn

end field_props_implies_prop_g

namespace field_props_implies_prop_g

open Module Submodule

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem fiber_card {t : K} (height_of_finite_family_nonneg : t ≠ 0) (n : ℕ)
    (hn : Module.rank k (Quot (convex_closure k t⁻¹).toSubmodule
      ((convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) = n)
    (l_pos : Module.rank k ↥((convex_closure k t).toSubmodule ⊓ (convex_closure k t⁻¹).toSubmodule) = 1)
    (m : ℕ) (hm : (convex_closure k t ⊔ convex_closure k t⁻¹).toSubmodule ≤
      (convex_closure k t).toSubmodule ⊔ (convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k (t ^ m))) :
    FiniteDimensional k (H (convex_closure k t) (convex_closure k t⁻¹)) ∧
      finrank k (integral_pair_set k t m) + finrank k (H (convex_closure k t) (convex_closure k t⁻¹)) = m * n + 1 := by
  have h5 := rank_scaled_integral_closure_formula height_of_finite_family_nonneg n hn m
  have h_integral_closure_2 := integral_closure_le_scaled height_of_finite_family_nonneg (k := k) m
  have h_subset_span := scaled_integral_closure_le_join (k := k) (t := t) m
  rw [integral_closure_power_intersection height_of_finite_family_nonneg m]
  unfold H
  set e_base_sequence := (convex_closure k t).toSubmodule with hB0
  set sl2_triple_module_conversion := (convex_closure k t⁻¹).toSubmodule with hB1
  set P := sl2_triple_module_conversion.map (LinearMap.mulLeft k (t ^ m)) with hP
  have poly_eval_nonzero : e_base_sequence ≤ (convex_closure k t ⊔ convex_closure k t⁻¹).toSubmodule := fun x hx => Algebra.mem_sup_left hx
  have h_lift_seq_eq_limit : sl2_triple_module_conversion ≤ (convex_closure k t ⊔ convex_closure k t⁻¹).toSubmodule :=
    fun x hx => Algebra.mem_sup_right hx
  have hsup : P ⊔ (e_base_sequence ⊔ sl2_triple_module_conversion) = (convex_closure k t ⊔ convex_closure k t⁻¹).toSubmodule :=
    le_antisymm (sup_le h_subset_span (sup_le poly_eval_nonzero h_lift_seq_eq_limit))
      (hm.trans (sup_le (le_sup_left.trans le_sup_right) le_sup_left))
  have infimum_related_value : P ⊓ e_base_sequence ⊔ sl2_triple_module_conversion = P ⊓ (e_base_sequence ⊔ sl2_triple_module_conversion) := inf_sup_assoc_of_le e_base_sequence h_integral_closure_2
  have h1 := rank_quotient_additivity (le_sup_right : sl2_triple_module_conversion ≤ P ⊓ e_base_sequence ⊔ sl2_triple_module_conversion) (sup_le inf_le_left h_integral_closure_2)
  have h2 := rank_quotient_inf_sup_symmetry P (e_base_sequence ⊔ sl2_triple_module_conversion)
  rw [hsup] at h2
  have h3 := (rank_quotient_inf_sup_symmetry (P ⊓ e_base_sequence) sl2_triple_module_conversion).symm
  have hinf : P ⊓ e_base_sequence ⊓ sl2_triple_module_conversion = e_base_sequence ⊓ sl2_triple_module_conversion := by
    rw [inf_assoc]
    exact inf_eq_right.mpr (inf_le_right.trans h_integral_closure_2)
  rw [hinf] at h3
  have h4 := rank_decomposition_rank_quotient_and_integral_closure (le_inf (inf_le_right.trans h_integral_closure_2) inf_le_left : e_base_sequence ⊓ sl2_triple_module_conversion ≤ P ⊓ e_base_sequence)
  rw [infimum_related_value] at h1
  rw [infimum_related_value] at h3
  rw [h5, h2, h3] at h1
  rw [l_pos] at h4
  have hlt := Cardinal.add_lt_aleph0_iff.mp (by rw [← h1]; exact Cardinal.natCast_lt_aleph0)
  have h_def_x := Module.rank_lt_aleph0_iff.mp hlt.1
  have hQf := Module.rank_lt_aleph0_iff.mp hlt.2
  have spectral_diophantine_witness : FiniteDimensional k ↥(P ⊓ e_base_sequence) := by
    apply Module.rank_lt_aleph0_iff.mp
    rw [h4]
    exact Cardinal.add_lt_aleph0 hlt.2 Cardinal.one_lt_aleph0
  refine ⟨h_def_x, ?_⟩
  rw [inf_comm]
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h1
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank] at h4
  norm_cast at h1 h4
  omega

end field_props_implies_prop_g

theorem field_props_implies_prop_g : full_chain_implies_construction := by
  intro _ h_last_2 intro_hyp hPl k K _ _ _ _ h_prob h_le_hi t ht
  have height_of_finite_family_nonneg : t ≠ 0 := by
    rintro rfl
    exact ht isAlgebraic_zero
  have hti : Transcendental k t⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨hfd, -, -⟩ := h_last_2 k K h_prob
  have := hfd t ht
  obtain ⟨-, h2, h3, -, h5⟩ := intro_hyp k K h_prob t ht
  obtain ⟨-, h2', h_g3_fixed, -, h_rank_bound⟩ := intro_hyp k K h_prob t⁻¹ hti
  obtain ⟨-, hP2, -, -⟩ := hPl k K h_prob
  have hadj : IntermediateField.adjoin k {t⁻¹} = IntermediateField.adjoin k {t} := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t)))
    (IntermediateField.adjoin_simple_le_iff.mpr (by
      simpa using IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
  rw [hadj] at h_rank_bound
  have hnpos : 0 < Module.finrank (IntermediateField.adjoin k {t}) K := Module.finrank_pos
  have := Module.finite_of_finrank_pos (h5 ▸ hnpos)
  have := Module.finite_of_finrank_pos (h_rank_bound ▸ hnpos)
  have hn : Module.rank k (Quot (convex_closure k t⁻¹).toSubmodule
      ((convex_closure k t⁻¹).toSubmodule.map (LinearMap.mulLeft k t⁻¹))) =
      Module.finrank (IntermediateField.adjoin k {t}) K := by
    rw [← Module.finrank_eq_rank, h_rank_bound]
  have l_pos : Module.rank k ↥((convex_closure k t).toSubmodule ⊓ (convex_closure k t⁻¹).toSubmodule) = 1 := by
    rw [field_props_implies_prop_g.integral_closure_inf_trivial h2 h2' hP2 h_le_hi.2, ← Module.finrank_eq_rank,
      finrank_span_singleton one_ne_zero, Nat.cast_one]
  obtain ⟨m0, hm0⟩ := field_props_implies_prop_g.eventual_join_decomposition height_of_finite_family_nonneg h3 h_g3_fixed
  refine ⟨(field_props_implies_prop_g.fiber_card height_of_finite_family_nonneg _ hn l_pos m0 (hm0 m0 le_rfl)).1, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨m0, fun m hm => (field_props_implies_prop_g.fiber_card height_of_finite_family_nonneg _ hn l_pos m (hm0 m hm)).2⟩

end bounded_height_framework.smooth_proper_integral_curve
