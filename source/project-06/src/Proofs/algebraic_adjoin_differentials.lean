module

public import Proofs.system_height_dichotomy

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_system
open elimination_height_bounds diophantine_approximation_height_bounds MvPolynomial

namespace local_approximation

variable {S : System} {lead : S.B → S.σ}

theorem map_aeval_eq_subst {A B ι : Type*} [CommRing A] [CommRing B] (f : A →+* B) (x : ι → A)
    (p : MvPolynomial ι ℤ) : f (aeval x p) = aeval (fun i => f (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

abbrev base_field_adjoin (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) : IntermediateField ℚ M.P.K :=
  IntermediateField.adjoin ℚ (Set.range fun s => M.X (.inl s))

theorem derivation_zero_on_pair (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) (D : Derivation (base_field_adjoin M) M.P.K M.P.K) : D = 0 := by
  set D' : Derivation ℚ M.P.K M.P.K := D.restrictScalars ℚ with hD'
  have hX : ∀ s, D' (M.X (.inl s)) = 0 := fun s => by
    have h : M.X (.inl s) = algebraMap (base_field_adjoin M) M.P.K
        ⟨_, IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩⟩ := rfl
    rw [hD', Derivation.restrictScalars_apply, h, Derivation.map_algebraMap]
  have hc : ∀ k, M.P.shift_deriv.repr D' k = 0 := fun k => by
    have h := congrArg (fun E : Derivation ℚ M.P.K M.P.K => E (M.X (.inl (M.free k).1)))
      (M.P.shift_deriv.sum_repr D')
    simp only [hX] at h
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum] at h
    simp only [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, Derivation.smul_apply, M.dual,
      smul_eq_mul, mul_ite, mul_one, mul_zero] at h
    rw [Finset.sum_eq_single k (fun j _ hj => if_neg fun e => hj (M.free.injective (Subtype.ext e)))
      (fun h => absurd (Finset.mem_univ k) h), if_pos rfl] at h
    exact h
  have h0 : D' = 0 := M.P.shift_deriv.ext_elem fun k => by simp [hc k]
  ext y
  have := congrArg (fun E : Derivation ℚ M.P.K M.P.K => E y) h0
  simpa [hD'] using this

theorem module_of_differentials_is_subsingleton (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) : Subsingleton Ω[M.P.K⁄base_field_adjoin M] := by
  have key : ∀ ω : Ω[M.P.K⁄base_field_adjoin M], ω = 0 := fun ω => by
    refine (Module.forall_dual_apply_eq_zero_iff M.P.K ω).mp fun f => ?_
    have hf : f = 0 := (KaehlerDifferential.linearMapEquivDerivation (base_field_adjoin M) M.P.K).map_eq_zero_iff.mp
      (derivation_zero_on_pair M _)
    simp [hf]
  exact ⟨fun a b => by rw [key a, key b]⟩

theorem extension_is_algebraic (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) : Algebra.IsAlgebraic (base_field_adjoin M) M.P.K := by
  classical
  have : Algebra.FormallyUnramified (base_field_adjoin M) M.P.K := ⟨module_of_differentials_is_subsingleton M⟩
  have : Algebra.EssFiniteType (base_field_adjoin M) M.P.K := by
    rw [← IntermediateField.fg_top_iff]
    refine ⟨Finset.univ.image M.P.x, ?_⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, eq_top_iff]
    intro y _
    have hle : IntermediateField.adjoin ℚ (Set.range M.P.x) ≤
        (IntermediateField.adjoin (base_field_adjoin M) (Set.range M.P.x)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz =>
        (IntermediateField.mem_restrictScalars _).mpr (IntermediateField.subset_adjoin _ _ hz)
    rw [M.P.adjoin_eq_top] at hle
    exact hle trivial
  have := Algebra.FormallyUnramified.isSeparable (base_field_adjoin M) M.P.K
  exact Algebra.IsSeparable.isAlgebraic _ _

theorem aeval_in_valuation_subring_mv_poly_coefficient_bounds (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) (p : MvPolynomial S.σ ℤ) :
    aeval (fun s => M.X (.inl s)) p ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem (Algebra.adjoin ℚ (Set.range M.X)) a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p s hp => simpa using mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self (Sum.inl s)))

def intermediate_field_of_ratios (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) : IntermediateField ℚ M.P.K :=
  Subalgebra.toIntermediateField
    { carrier := {y | ∃ p q : MvPolynomial S.σ ℤ, aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
        aeval (fun s => M.X (.inl s)) p * y = aeval (fun s => M.X (.inl s)) q}
      mul_mem' := by
        rintro a b ⟨p, q, hp, h⟩ ⟨p', q', hp', h'⟩
        refine ⟨p * p', q * q', by simpa using mul_ne_zero hp hp', ?_⟩
        simp only [map_mul, ← h, ← h']
        ring
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨p, q, hp, h⟩ ⟨p', q', hp', h'⟩
        refine ⟨p * p', q * p' + p * q', by simpa using mul_ne_zero hp hp', ?_⟩
        simp only [map_mul, map_add, ← h, ← h']
        ring
      zero_mem' := ⟨1, 0, by simp, by simp⟩
      algebraMap_mem' := fun r => by
        have hd : (r.den : M.P.K) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
        have hr : algebraMap ℚ M.P.K r = (r.num : M.P.K) / (r.den : M.P.K) := by
          rw [eq_ratCast, Rat.cast_def]
        refine ⟨(r.den : MvPolynomial S.σ ℤ), (r.num : MvPolynomial S.σ ℤ), by rw [map_natCast]; exact hd, ?_⟩
        rw [map_natCast, map_intCast, hr]
        field_simp }
    (by
      rintro y ⟨p, q, hp, h⟩
      by_cases hy : y = 0
      · exact ⟨1, 0, by simp, by simp [hy]⟩
      · refine ⟨q, p, ?_, ?_⟩
        · rw [← h]
          exact mul_ne_zero hp hy
        · rw [← h]
          field_simp)

theorem adjoin_le_fraction_field (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) : base_field_adjoin M ≤ intermediate_field_of_ratios M :=
  IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨s, rfl⟩
    exact ⟨1, X s, by simp, by simp⟩)

def support_constraint (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) : Subalgebra (base_field_adjoin M) M.P.K where
  carrier := {y | ∃ p : MvPolynomial S.σ ℤ, aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
    aeval (fun s => M.X (.inl s)) p * y ∈ Algebra.adjoin ℚ (Set.range M.X)}
  mul_mem' := by
    rintro a b ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p * p', by simpa using mul_ne_zero hp hp', ?_⟩
    rw [map_mul, show aeval (fun s => M.X (.inl s)) p * aeval (fun s => M.X (.inl s)) p' * (a * b) =
      (aeval (fun s => M.X (.inl s)) p * a) * (aeval (fun s => M.X (.inl s)) p' * b) by ring]
    exact mul_mem h h'
  one_mem' := ⟨1, by simp, by simpa using one_mem _⟩
  add_mem' := by
    rintro a b ⟨p, hp, h⟩ ⟨p', hp', h'⟩
    refine ⟨p * p', by simpa using mul_ne_zero hp hp', ?_⟩
    rw [map_mul, show aeval (fun s => M.X (.inl s)) p * aeval (fun s => M.X (.inl s)) p' * (a + b) =
      aeval (fun s => M.X (.inl s)) p' * (aeval (fun s => M.X (.inl s)) p * a) +
        aeval (fun s => M.X (.inl s)) p * (aeval (fun s => M.X (.inl s)) p' * b) by ring]
    exact add_mem (mul_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds M p') h) (mul_mem (aeval_in_valuation_subring_mv_poly_coefficient_bounds M p) h')
  zero_mem' := ⟨1, by simp, by simpa using zero_mem _⟩
  algebraMap_mem' := fun l => by
    obtain ⟨p, q, hp, h⟩ := adjoin_le_fraction_field M l.2
    exact ⟨p, hp, by rw [IntermediateField.algebraMap_apply, h]; exact aeval_in_valuation_subring_mv_poly_coefficient_bounds M q⟩

theorem exists_denominator_in_adjoin_algebraic_adjoin_weighted (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) (y : M.P.K) : ∃ p : MvPolynomial S.σ ℤ,
    aeval (fun s => M.X (.inl s)) p ≠ 0 ∧
      aeval (fun s => M.X (.inl s)) p * y ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  have := extension_is_algebraic M
  let F' : IntermediateField (base_field_adjoin M) M.P.K := (support_constraint M).toIntermediateField fun z hz =>
    Subalgebra.inv_mem_of_algebraic (support_constraint M) (x := ⟨z, hz⟩) (Algebra.IsAlgebraic.isAlgebraic z)
  have hle : IntermediateField.adjoin ℚ (Set.range M.P.x) ≤ F'.restrictScalars ℚ := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨b, rfl⟩
    rcases M.x_inl_formula b with h | ⟨l, h⟩
    · rw [h]
      exact one_mem _
    · rw [h]
      refine (IntermediateField.mem_restrictScalars _).mpr ?_
      change M.X l ∈ support_constraint M
      exact ⟨1, by simp, by simpa using Algebra.subset_adjoin (Set.mem_range_self l)⟩
  rw [M.P.adjoin_eq_top] at hle
  exact hle (IntermediateField.mem_top (x := y))

theorem division_elimination_bound (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) (G : Finset M.P.K) : ∃ P : MvPolynomial S.σ ℤ,
    aeval (fun s => M.X (.inl s)) P ≠ 0 ∧
      ∀ g ∈ G, aeval (fun s => M.X (.inl s)) P * g ∈ Algebra.adjoin ℚ (Set.range M.X) := by
  classical
  choose q hq denominator_exists using exists_denominator_in_adjoin_algebraic_adjoin_weighted M
  refine ⟨∏ g ∈ G, q g, ?_, fun g hg => ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => hq g
  · rw [map_prod, ← Finset.mul_prod_erase G _ hg,
      show aeval (fun s => M.X (.inl s)) (q g) *
          (∏ g' ∈ G.erase g, aeval (fun s => M.X (.inl s)) (q g')) * g =
        (∏ g' ∈ G.erase g, aeval (fun s => M.X (.inl s)) (q g')) *
          (aeval (fun s => M.X (.inl s)) (q g) * g) by ring]
    exact mul_mem (prod_mem fun g' _ => aeval_in_valuation_subring_mv_poly_coefficient_bounds M (q g')) (denominator_exists g)

abbrev weight_vector_algebraic_adjoin_weighted (S : System) (s : S.σ) : S.B → ℕ := Pi.single (S.β (.inl s)) 1

def lead_index_set (S : System) : Finset S.B := Finset.univ.image fun s => S.β (.inl s)

def complement_degree (S : System) (lead : S.B → S.σ) (D : ℕ) (α : S.σ →₀ ℕ) : S.σ →₀ ℕ :=
  ∑ b ∈ lead_index_set S, Finsupp.single (lead b) (D - Finsupp.weight (weight_vector_algebraic_adjoin_weighted S) α b)

def homogenize_witt_vector_ghost_component_ball_bounds (S : System) (lead : S.B → S.σ) (p : MvPolynomial S.σ ℤ) : MvPolynomial S.σ ℤ :=
  ∑ α ∈ p.support, monomial (α + complement_degree S lead p.totalDegree α) (p.coeff α)

theorem weight_le_total_degree (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (weight_vector_algebraic_adjoin_weighted S) α b ≤ α.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weight_vector_algebraic_adjoin_weighted, Pi.single_apply]
  refine Finset.sum_le_sum fun s _ => ?_
  split_ifs <;> simp

theorem weight_zero_outside_lead_set (α : S.σ →₀ ℕ) {b : S.B} (hb : b ∉ lead_index_set S) :
    Finsupp.weight (weight_vector_algebraic_adjoin_weighted S) α b = 0 := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, weight_vector_algebraic_adjoin_weighted, Pi.single_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [if_neg, mul_zero]
  rintro rfl
  exact hb (Finset.mem_image_of_mem _ (Finset.mem_univ s))

theorem complement_degree_weight_formula (hl : S.lead_is_section lead) (D : ℕ) (α : S.σ →₀ ℕ) (b : S.B) :
    Finsupp.weight (weight_vector_algebraic_adjoin_weighted S) (complement_degree S lead D α) b =
      if b ∈ lead_index_set S then D - Finsupp.weight (weight_vector_algebraic_adjoin_weighted S) α b else 0 := by
  rw [complement_degree, map_sum, Finset.sum_apply]
  rw [Finset.sum_congr rfl (g := fun b' => if b = b' then D - Finsupp.weight (weight_vector_algebraic_adjoin_weighted S) α b' else 0)]
  · exact Finset.sum_ite_eq _ _ _
  intro b' hb'
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb'
  rw [Finsupp.weight_single, Pi.smul_apply, weight_vector_algebraic_adjoin_weighted, hl s, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

theorem homogenized_is_weighted_homogeneous (hl : S.lead_is_section lead) (p : MvPolynomial S.σ ℤ) :
    (homogenize_witt_vector_ghost_component_ball_bounds S lead p).IsWeightedHomogeneous (weight_vector_algebraic_adjoin_weighted S)
      (fun b => if b ∈ lead_index_set S then p.totalDegree else 0) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun α hα => isWeightedHomogeneous_monomial _ _ _ ?_
  funext b
  rw [map_add, Pi.add_apply, complement_degree_weight_formula hl]
  split_ifs with hb
  · exact Nat.add_sub_cancel' ((weight_le_total_degree α b).trans (le_totalDegree hα))
  · rw [weight_zero_outside_lead_set α hb]

theorem aeval_homogenize_witt_vector_ghost_component_ball_bounds {A : Type*} [CommRing A] (y : S.σ → A) (hy : ∀ s, y (lead (S.β (.inl s))) = 1)
    (p : MvPolynomial S.σ ℤ) : aeval y (homogenize_witt_vector_ghost_component_ball_bounds S lead p) = aeval y p := by
  conv_rhs => rw [p.as_sum]
  rw [homogenize_witt_vector_ghost_component_ball_bounds, map_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  suffices h : (complement_degree S lead p.totalDegree α).prod (fun i k => y i ^ k) = 1 by rw [h, mul_one]
  refine Finset.prod_eq_one fun i hi => ?_
  dsimp only
  obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hi)
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hb
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hib), hy s, one_pow]

theorem bounded_point_existence (M : S.auxiliary_polynomial_system_height_bound_transcendence lead) {G : Finset M.P.K} (P : MvPolynomial S.σ ℤ)
    (hP : aeval (fun s => M.X (.inl s)) P ≠ 0)
    (hG : ∀ g ∈ G, aeval (fun s => M.X (.inl s)) P * g ∈ Algebra.adjoin ℚ (Set.range M.X))
    {F : Type} [Field F] [CharZero F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F)
    (hφ : aeval (fun s => φ (M.gen (.inl s))) P ≠ 0) :
    ∃ z : pointed_stalk_hom M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧ (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧
      ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l) := by
  set h : (Algebra.adjoin ℚ (Set.range M.X)) := aeval (fun s => M.gen (.inl s)) P with hh
  have hcoe : (h : M.P.K) = aeval (fun s => M.X (.inl s)) P := by
    rw [hh]
    exact map_aeval_eq_subst (Algebra.adjoin ℚ (Set.range M.X)).val.toRingHom _ P
  have h_phi_nonzero : φ h = aeval (fun s => φ (M.gen (.inl s))) P := map_aeval_eq_subst φ.toRingHom _ P
  have h0 : h ≠ 0 := fun e => hP (by rw [← hcoe, e]; rfl)
  have hK : ∀ y : Submonoid.powers h, IsUnit ((Algebra.adjoin ℚ (Set.range M.X)).val.toRingHom y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine (IsUnit.mk0 _ ?_).pow n
    change (h : M.P.K) ≠ 0
    rw [hcoe]
    exact hP
  have hF : ∀ y : Submonoid.powers h, IsUnit (φ.toRingHom y) := by
    rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine (IsUnit.mk0 _ ?_).pow n
    change φ h ≠ 0
    rw [h_phi_nonzero]
    exact hφ
  set ι : Localization.Away h →+* M.P.K := IsLocalization.lift hK
  set ψ : Localization.Away h →+* F := IsLocalization.lift hF
  have hι : ∀ r : (Algebra.adjoin ℚ (Set.range M.X)), ι (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ r) = (r : M.P.K) :=
    fun r => IsLocalization.lift_eq hK r
  have hψ : ∀ r : (Algebra.adjoin ℚ (Set.range M.X)), ψ (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ r) = φ r :=
    fun r => IsLocalization.lift_eq hF r
  have hM : Submonoid.powers h ≤ nonZeroDivisors (Algebra.adjoin ℚ (Set.range M.X)) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have hinj : Function.Injective ι := by
    rw [IsLocalization.lift_injective_iff]
    intro a b
    rw [(IsLocalization.injective (Localization.Away h) hM).eq_iff]
    exact ⟨fun e => by rw [e], fun e => Subtype.ext e⟩
  let e : Localization.Away h ≃+* ι.range := RingEquiv.ofBijective ι.rangeRestrict
    ⟨fun a b hab => hinj (by simpa using congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  refine ⟨⟨ι.range, ψ.comp e.symm.toRingHom⟩, fun g hg => ?_, fun q => ?_, fun l => ?_⟩
  · refine RingHom.mem_range.mpr ⟨IsLocalization.mk' (Localization.Away h)
      (⟨_, hG g hg⟩ : (Algebra.adjoin ℚ (Set.range M.X)))
      (⟨h, Submonoid.mem_powers h⟩ : Submonoid.powers h), ?_⟩
    rw [IsLocalization.lift_mk'_spec]
    change aeval (fun s => M.X (.inl s)) P * g = (h : M.P.K) * g
    rw [hcoe]
  · refine RingHom.mem_range.mpr
      ⟨algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (algebraMap ℚ (Algebra.adjoin ℚ (Set.range M.X)) q), ?_⟩
    rw [hι, Subalgebra.coe_algebraMap, eq_ratCast]
  · have hmem : M.X l ∈ ι.range :=
      RingHom.mem_range.mpr ⟨algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l), hι _⟩
    refine ⟨hmem, ?_⟩
    have hs : e.symm ⟨M.X l, hmem⟩ = algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l) := by
      rw [RingEquiv.symm_apply_eq]
      apply Subtype.ext
      change M.X l = ι (algebraMap (Algebra.adjoin ℚ (Set.range M.X)) _ (M.gen l))
      rw [hι]
      rfl
    change ψ (e.symm ⟨M.X l, hmem⟩) = φ (M.gen l)
    rw [hs, hψ]

end local_approximation

open local_approximation in
theorem exit : local_approximation := by
  intro S lead hl M G
  obtain ⟨P, hP, hG⟩ := division_elimination_bound M G
  have hX : aeval (fun s => M.X (.inl s)) (homogenize_witt_vector_ghost_component_ball_bounds S lead P) = aeval (fun s => M.X (.inl s)) P :=
    aeval_homogenize_witt_vector_ghost_component_ball_bounds _ (fun s => M.lead_minor_factorization s) P
  refine ⟨(homogenize_witt_vector_ghost_component_ball_bounds S lead P).totalDegree +
      ∑ α ∈ (homogenize_witt_vector_ghost_component_ball_bounds S lead P).support, ((homogenize_witt_vector_ghost_component_ball_bounds S lead P).coeff α).natAbs,
    homogenize_witt_vector_ghost_component_ball_bounds S lead P, fun h0 => hP ?_,
    ⟨⟨_, homogenized_is_weighted_homogeneous hl P⟩, Nat.le_add_right _ _, fun α => ?_⟩, ?_⟩
  · rw [← hX, h0, map_zero]
  · by_cases hα : α ∈ (homogenize_witt_vector_ghost_component_ball_bounds S lead P).support
    · exact (Finset.single_le_sum (f := fun α => ((homogenize_witt_vector_ghost_component_ball_bounds S lead P).coeff α).natAbs)
        (fun _ _ => Nat.zero_le _) hα).trans (Nat.le_add_left _ _)
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp
  · intro F _ _ φ hφ
    have hy : ∀ s, φ (M.gen (.inl (lead (S.β (.inl s))))) = 1 := fun s => by
      rw [show M.gen (.inl (lead (S.β (.inl s)))) = 1 from Subtype.ext (M.lead_minor_factorization s), map_one]
    rw [aeval_homogenize_witt_vector_ghost_component_ball_bounds _ hy] at hφ
    exact bounded_point_existence M P hP hG φ hφ

end bounded_height_framework.V.height_bound_system
