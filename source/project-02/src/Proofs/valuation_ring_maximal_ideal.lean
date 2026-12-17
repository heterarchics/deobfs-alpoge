import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace main_theorem_order_prop_6

open IsLocalRing Polynomial IntermediateField

variable {M : auxiliary_polynomial_system_height_bound_transcendence} (Γ : pullback_context M)

theorem valuation_lt_one_iff_represented (hC : valuation_ring_homomorphism_property) (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f.1 < 1 :=
  (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.surjective_cover).1 f

theorem valuation_lt_one_iff_maximal_ideal_valuation_ring_localization_lift (hC : valuation_ring_homomorphism_property) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ maximalIdeal M.O := by
  rw [← valuation_lt_one_iff_represented Γ hC ⟨_, Γ.base a⟩, Γ.const, map_eq_zero_iff _ (algebraMap M.residue_field_of_lift Γ.L).injective,
    residue_eq_zero_iff]

theorem valuation_ring_membership_from_integer_ring (hC : valuation_ring_homomorphism_property) (a : M.F) :
    algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range := by
  constructor
  · intro ha
    rcases ValuationRing.isInteger_or_isInteger M.O a with h | h
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := h
      by_cases hu : IsUnit b
      · refine ⟨(hu.unit⁻¹ : M.Oˣ), ?_⟩
        have hb' : algebraMap M.O M.F b = a⁻¹ := hb
        rw [← inv_inv a, ← hb', map_units_inv]
        rfl
      · have hm : b ∈ maximalIdeal M.O := hu
        have hlt := (valuation_lt_one_iff_maximal_ideal_valuation_ring_localization_lift Γ hC b).2 hm
        have hb' : algebraMap M.O M.K b = (algebraMap M.F M.K a)⁻¹ := by
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, show algebraMap M.O M.F b = a⁻¹ from hb,
            map_inv₀]
        by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        exfalso
        have kernel_nonzero : algebraMap M.F M.K a ≠ 0 := by simpa using ha0
        have h1 : Γ.V.valuation (algebraMap M.F M.K a) *
            Γ.V.valuation (algebraMap M.O M.K b) = 1 := by
          rw [← map_mul, hb', mul_inv_cancel₀ kernel_nonzero, map_one]
        have hle := (Γ.V.valuation_le_one_iff _).2 ha
        have : Γ.V.valuation (algebraMap M.F M.K a) * Γ.V.valuation (algebraMap M.O M.K b) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact absurd h1 (ne_of_lt this)
  · rintro ⟨b, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact Γ.base b


section reduction_problem_data

variable {C : Subalgebra M.O M.K} (h_exists_18 : (C : Set M.K) ⊆ Γ.V)

def hahn_series_algebra_map_eventual_arithmetic_properties : C →+* Γ.V where
  toFun c := ⟨c.1, h_exists_18 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def valuation_maximal_ideal : Ideal C := (maximalIdeal Γ.V).comap (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18)

instance : (valuation_maximal_ideal Γ h_exists_18).IsPrime := Ideal.comap_isPrime _ _

theorem mem_valuation_maximal_ideal_iff_valuation_lt_one (c : C) : c ∈ valuation_maximal_ideal Γ h_exists_18 ↔ Γ.V.valuation c.1 < 1 :=
  Γ.V.valuation_lt_one_iff (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 c)

theorem rho_map_eq_zero_iff_in_maximal_ideal (hC : valuation_ring_homomorphism_property) (c : C) :
    Γ.ρ (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 c) = 0 ↔ c ∈ valuation_maximal_ideal Γ h_exists_18 := by
  rw [valuation_lt_one_iff_represented Γ hC, mem_valuation_maximal_ideal_iff_valuation_lt_one]
  rfl

theorem rho_commutes_with_aeval {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 (aeval (⟨w, hw⟩ : C) g)) = aeval (Γ.ρ z) (g.map (residue M.O)) := by
  have h := Polynomial.ringHom_ext
    (f := (Γ.ρ.comp (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18)).comp (aeval (⟨w, hw⟩ : C)).toRingHom)
    (g := (aeval (Γ.ρ z)).toRingHom.comp (mapRingHom (residue M.O))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h g
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      coe_mapRingHom, map_C]
    exact Γ.const a
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_mapRingHom, map_X]
    exact congrArg Γ.ρ (Subtype.ext hz.symm)

theorem rho_map_on_compl_is_unit (hC : valuation_ring_homomorphism_property) (s : (valuation_maximal_ideal Γ h_exists_18).primeCompl) :
    IsUnit ((Γ.ρ.comp (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18)) s) :=
  isUnit_iff_ne_zero.2 fun h => s.2 ((rho_map_eq_zero_iff_in_maximal_ideal Γ h_exists_18 hC s).1 h)

def subgroup_map (hC : valuation_ring_homomorphism_property) : Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18) →+* Γ.L :=
  IsLocalization.lift (M := (valuation_maximal_ideal Γ h_exists_18).primeCompl) (rho_map_on_compl_is_unit Γ h_exists_18 hC)

theorem rho_map_decomposition (hC : valuation_ring_homomorphism_property) (c : C) (s : (valuation_maximal_ideal Γ h_exists_18).primeCompl) :
    Γ.ρ (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 c) =
      Γ.ρ (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 s) * subgroup_map Γ h_exists_18 hC (IsLocalization.mk' _ c s) := by
  unfold subgroup_map
  exact (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18))
    (rho_map_on_compl_is_unit Γ h_exists_18 hC) c _ s).1 rfl

theorem localization_lift_is_local_hom (hC : valuation_ring_homomorphism_property) : IsLocalHom (subgroup_map Γ h_exists_18 hC) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (valuation_maximal_ideal Γ h_exists_18).primeCompl x
  dsimp only at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hc
  have h := rho_map_decomposition Γ h_exists_18 hC c s
  rw [(rho_map_eq_zero_iff_in_maximal_ideal Γ h_exists_18 hC c).2 hc] at h
  have hs : Γ.ρ (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 s) ≠ 0 := fun h0 => s.2 ((rho_map_eq_zero_iff_in_maximal_ideal Γ h_exists_18 hC s).1 h0)
  exact hx.ne_zero ((mul_eq_zero.1 h.symm).resolve_left hs)

def residue_map_abbrev (hC : valuation_ring_homomorphism_property) : (valuation_maximal_ideal Γ h_exists_18).ResidueField →+* Γ.L :=
  haveI := localization_lift_is_local_hom Γ h_exists_18 hC
  IsLocalRing.ResidueField.lift (subgroup_map Γ h_exists_18 hC)

theorem residue_field_lift_factors_through_localization (hC : valuation_ring_homomorphism_property) (x : Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18)) :
    residue_map_abbrev Γ h_exists_18 hC (residue _ x) = subgroup_map Γ h_exists_18 hC x := by
  have := localization_lift_is_local_hom Γ h_exists_18 hC
  exact IsLocalRing.ResidueField.lift_residue_apply _ _

theorem residue_field_lift_surjective (hC : valuation_ring_homomorphism_property)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) :
    Function.Surjective (residue_map_abbrev Γ h_exists_18 hC) := by
  intro y
  obtain ⟨f, rfl⟩ := Γ.surjective_cover y
  obtain ⟨s, hs, frame_derivative_formula, approximation_bound_transfer⟩ := hloc f.1 f.2
  have homogeneous_submodule_as_span : (⟨s, hs⟩ : C) ∈ (valuation_maximal_ideal Γ h_exists_18).primeCompl := by
    show ¬ _ ∈ valuation_maximal_ideal Γ h_exists_18
    rw [mem_valuation_maximal_ideal_iff_valuation_lt_one]
    simp [frame_derivative_formula]
  refine ⟨residue _ (IsLocalization.mk' _ (⟨s * f.1, approximation_bound_transfer⟩ : C) ⟨⟨s, hs⟩, homogeneous_submodule_as_span⟩), ?_⟩
  rw [residue_field_lift_factors_through_localization]
  have h := rho_map_decomposition Γ h_exists_18 hC ⟨s * f.1, approximation_bound_transfer⟩ ⟨⟨s, hs⟩, homogeneous_submodule_as_span⟩
  have h2 : hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 ⟨s * f.1, approximation_bound_transfer⟩ = hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 ⟨s, hs⟩ * f := rfl
  have hs0 : Γ.ρ (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 ⟨s, hs⟩) ≠ 0 := fun h0 => homogeneous_submodule_as_span ((rho_map_eq_zero_iff_in_maximal_ideal Γ h_exists_18 hC _).1 h0)
  rw [h2, map_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

end reduction_problem_data


section Finite

variable {C : Subalgebra M.O M.K} (h_exists_18 : (C : Set M.K) ⊆ Γ.V)

theorem rho_map_aeval_in_integral_closure {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (hahn_series_algebra_map_eventual_arithmetic_properties Γ h_exists_18 (aeval (⟨w, hw⟩ : C) g)) ∈ M.residue_field_of_lift⟮Γ.ρ z⟯ := by
  rw [rho_commutes_with_aeval Γ h_exists_18 hw z hz]
  exact IntermediateField.algebra_adjoin_le_adjoin M.residue_field_of_lift _ (aeval_mem_adjoin_singleton M.residue_field_of_lift _)

set_option maxHeartbeats 800000 in
include h_exists_18 in
theorem finite_2 (hC : valuation_ring_homomorphism_property) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) (z : Γ.V) (hz : z.1 = w) :
    FiniteDimensional M.residue_field_of_lift⟮Γ.ρ z⟯ Γ.L := by
  classical
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := valuation_maximal_ideal Γ h_exists_18
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hfin : Module.Finite p'.ResidueField q.ResidueField := inferInstance
  have every_mv_polynomial_is_bounded : ∀ g : M.O[X], residue_map_abbrev Γ h_exists_18 hC (algebraMap M.O[X] q.ResidueField g) ∈ M.residue_field_of_lift⟮Γ.ρ z⟯ := by
    intro g
    change residue_map_abbrev Γ h_exists_18 hC (residue _ (algebraMap C (Localization.AtPrime q)
      (aeval (⟨w, hw⟩ : C) g))) ∈ _
    rw [residue_field_lift_factors_through_localization]
    unfold subgroup_map
    rw [IsLocalization.lift_eq]
    exact rho_map_aeval_in_integral_closure Γ h_exists_18 hw z hz g
  have hg' : ∀ g : M.O[X], residue_map_abbrev Γ h_exists_18 hC (algebraMap p'.ResidueField q.ResidueField
      (residue _ (algebraMap M.O[X] (Localization.AtPrime p') g))) ∈ M.residue_field_of_lift⟮Γ.ρ z⟯ := by
    intro g
    have e : residue (Localization.AtPrime p') (algebraMap M.O[X] _ g) =
      algebraMap M.O[X] p'.ResidueField g := rfl
    rw [e, ← IsScalarTower.algebraMap_apply]
    exact every_mv_polynomial_is_bounded g
  have hbase : ∀ a : p'.ResidueField,
      residue_map_abbrev Γ h_exists_18 hC (algebraMap p'.ResidueField q.ResidueField a) ∈ M.residue_field_of_lift⟮Γ.ρ z⟯ := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p'.primeCompl x
    dsimp only
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p') g s
    have hs : residue (Localization.AtPrime p') (algebraMap M.O[X] _ (s : M.O[X])) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact IsLocalization.map_units _ s
    have heq : residue _ (IsLocalization.mk' (Localization.AtPrime p') g s) =
        residue _ (algebraMap M.O[X] (Localization.AtPrime p') g) /
          residue _ (algebraMap M.O[X] (Localization.AtPrime p') (s : M.O[X])) := by
      rw [eq_div_iff hs, ← map_mul, hspec]
    rw [heq, map_div₀, map_div₀]
    exact div_mem (hg' g) (hg' s)
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨T.image (residue_map_abbrev Γ h_exists_18 hC), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := residue_field_lift_surjective Γ h_exists_18 hC hloc y
  have hr : r ∈ Submodule.span p'.ResidueField (T : Set q.ResidueField) := hT ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : residue_map_abbrev Γ h_exists_18 hC (a • x) =
        residue_map_abbrev Γ h_exists_18 hC (algebraMap p'.ResidueField q.ResidueField a) * residue_map_abbrev Γ h_exists_18 hC x := by
      rw [← map_mul, ← Algebra.smul_def a x]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hbase a⟩ : M.residue_field_of_lift⟮Γ.ρ z⟯) hx

end Finite

section Gen

variable {C : Subalgebra M.O M.K} (h_exists_18 : (C : Set M.K) ⊆ Γ.V)

include h_exists_18 in
theorem valuation_lt_one_iff_in_span_of_pi (hC : valuation_ring_homomorphism_property) {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.residue_field_of_lift (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) (g : M.O[X]) :
    Γ.V.valuation (aeval (⟨w, hw⟩ : C) g).1 < 1 ↔ g ∈ Ideal.span {Polynomial.C π} := by
  rw [← mem_valuation_maximal_ideal_iff_valuation_lt_one Γ h_exists_18, ← rho_map_eq_zero_iff_in_maximal_ideal Γ h_exists_18 hC, rho_commutes_with_aeval Γ h_exists_18 hw z hz,
    Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  constructor
  · intro h n
    have h0 : g.map (residue M.O) = 0 := (transcendental_iff.1 ht) _ h
    have := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff, hm] at this
    exact Ideal.mem_span_singleton.1 this
  · intro h
    have h0 : g.map (residue M.O) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, residue_eq_zero_iff, hm]
      exact Ideal.mem_span_singleton.2 (h n)
    rw [h0, map_zero]

include h_exists_18 in
theorem maximal_ideal_of_localization_generated_by_pi (hC : valuation_ring_homomorphism_property) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.residue_field_of_lift (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    maximalIdeal (Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18)) =
      Ideal.span {algebraMap C (Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18)) (algebraMap M.O C π)} := by
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := valuation_maximal_ideal Γ h_exists_18
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hu : Algebra.IsUnramifiedAt M.O[X] q := inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq M.O[X] p' q).1 hu).2
  have hp' : p' = Ideal.span {Polynomial.C π} := by
    ext g
    rw [← valuation_lt_one_iff_in_span_of_pi Γ h_exists_18 hC hw z hz ht hπ g, ← mem_valuation_maximal_ideal_iff_valuation_lt_one Γ h_exists_18]
    rfl
  rw [← h, hp', Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply M.O[X] C]
  congr 3
  exact aeval_C _ _

end Gen


section Local

variable {C : Subalgebra M.O M.K} (h_exists_18 : (C : Set M.K) ⊆ Γ.V)

theorem valuation_of_prime_compl_eq_one (s : (valuation_maximal_ideal Γ h_exists_18).primeCompl) : Γ.V.valuation (s : C).1 = 1 :=
  le_antisymm ((Γ.V.valuation_le_one_iff _).2 (h_exists_18 (s : C).2))
    (not_lt.1 fun h => s.2 ((mem_valuation_maximal_ideal_iff_valuation_lt_one Γ h_exists_18 _).2 h))

theorem prime_compl_maps_to_units (s : (valuation_maximal_ideal Γ h_exists_18).primeCompl) : IsUnit (algebraMap C M.K s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := valuation_of_prime_compl_eq_one Γ h_exists_18 s
  rw [show (s : C).1 = 0 from h, map_zero] at this
  exact zero_ne_one this

def pair_shift : Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18) →+* M.K :=
  IsLocalization.lift (M := (valuation_maximal_ideal Γ h_exists_18).primeCompl) (prime_compl_maps_to_units Γ h_exists_18)

theorem lift_mk_mul_compl_eq_coe (c : C) (s : (valuation_maximal_ideal Γ h_exists_18).primeCompl) :
    pair_shift Γ h_exists_18 (IsLocalization.mk' _ c s) * (s : C).1 = c.1 := by
  unfold pair_shift
  have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18))
    (prime_compl_maps_to_units Γ h_exists_18) c _ s).1 rfl
  rw [mul_comm]
  exact this.symm

theorem lift_commutes_with_algebra_map_valuation_ring_localization_lift (c : C) : pair_shift Γ h_exists_18 (algebraMap C _ c) = algebraMap C M.K c :=
  IsLocalization.lift_eq _ _

theorem lift_valuation_le_one (x : Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18)) : Γ.V.valuation (pair_shift Γ h_exists_18 x) ≤ 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (valuation_maximal_ideal Γ h_exists_18).primeCompl x
  dsimp only
  have h := congrArg Γ.V.valuation (lift_mk_mul_compl_eq_coe Γ h_exists_18 c s)
  rw [map_mul, valuation_of_prime_compl_eq_one, mul_one] at h
  rw [h]
  exact (Γ.V.valuation_le_one_iff _).2 (h_exists_18 c.2)

theorem lift_valuation_lt_one_for_nonunit (x : Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18)) (hx : ¬ IsUnit x) :
    Γ.V.valuation (pair_shift Γ h_exists_18 x) < 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (valuation_maximal_ideal Γ h_exists_18).primeCompl x
  dsimp only at hx ⊢
  rw [IsLocalization.AtPrime.isUnit_mk'_iff] at hx
  have h := congrArg Γ.V.valuation (lift_mk_mul_compl_eq_coe Γ h_exists_18 c s)
  rw [map_mul, valuation_of_prime_compl_eq_one, mul_one] at h
  rw [h]
  exact (mem_valuation_maximal_ideal_iff_valuation_lt_one Γ h_exists_18 c).1 (not_not.1 hx)

theorem lift_surjective_onto_valuation_ring [IsFractionRing C M.K] [ValuationRing (Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18))]
    (f : M.K) (hf : f ∈ Γ.V) : ∃ x, pair_shift Γ h_exists_18 x = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) f
  have corollary_Q : algebraMap C M.K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18)) a)
    (algebraMap C _ b)
  · have h1 := congrArg (pair_shift Γ h_exists_18) hc
    rw [map_mul, lift_commutes_with_algebra_map_valuation_ring_localization_lift, lift_commutes_with_algebra_map_valuation_ring_localization_lift] at h1
    have ha : algebraMap C M.K a ≠ 0 := by
      rintro h
      exact corollary_Q (by rw [← h1]; exact mul_eq_zero_of_left h _)
    have hc0 : pair_shift Γ h_exists_18 c ≠ 0 := by
      rintro h
      exact corollary_Q (by rw [← h1]; exact mul_eq_zero_of_right _ h)
    by_cases hu : IsUnit c
    · refine ⟨((hu.unit⁻¹ : (Localization.AtPrime (valuation_maximal_ideal Γ h_exists_18))ˣ) : _), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, ← h1]
      field_simp
    · exfalso
      have hlt := lift_valuation_lt_one_for_nonunit Γ h_exists_18 c hu
      have H_product_rule : (algebraMap C M.K a / algebraMap C M.K b) * pair_shift Γ h_exists_18 c = 1 := by
        rw [← h1]
        field_simp
      have := congrArg Γ.V.valuation H_product_rule
      rw [map_mul, map_one] at this
      have hle := (Γ.V.valuation_le_one_iff _).2 hf
      exact absurd this (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt))
  · have h1 := congrArg (pair_shift Γ h_exists_18) hc
    rw [map_mul, lift_commutes_with_algebra_map_valuation_ring_localization_lift, lift_commutes_with_algebra_map_valuation_ring_localization_lift] at h1
    exact ⟨c, by rw [← h1]; field_simp⟩

end Local


theorem nonzero_element_maps_nonzero {a : M.O} (ha : a ≠ 0) : algebraMap M.O M.K a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)

theorem good_model_construction (hC : valuation_ring_homomorphism_property) (h_c0_le_n : noetherian_integrally_closed_transcendental) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.torsor_construction) (c_in_span : (c.1 : Set M.K) ⊆ Γ.V) (z : Γ.V) (hz : z.1 = c.2)
    (ht : Transcendental M.residue_field_of_lift (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ IsNoetherianRing Γ.V ∧
      ∀ f ∈ Γ.V, Γ.V.valuation f < 1 → ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  obtain ⟨hfr, hw, het⟩ := M.atlas.local_deriv_bound c hc
  have infimum_bound : IsNoetherianRing c.1 := (h_c0_le_n M.O M.K c.1 c.2 (M.atlas.local_deriv_bound c hc)).1
  let D := Localization.AtPrime (valuation_maximal_ideal Γ c_in_span)
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (valuation_maximal_ideal Γ c_in_span).primeCompl D infimum_bound
  have hmax := maximal_ideal_of_localization_generated_by_pi Γ c_in_span hC hw het z hz ht hπ
  have height_of_finite_family_nonneg : algebraMap c.1 D (algebraMap M.O c.1 π) ≠ 0 := by
    intro h
    have h' := IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (valuation_maximal_ideal Γ c_in_span))
      (h.trans (map_zero _).symm)
    exact nonzero_element_maps_nonzero hπ.ne_zero (congrArg Subtype.val h')
  have bounded_integer_matrix_span : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact height_of_finite_family_nonneg
  have : ValuationRing D := ((IsDiscreteValuationRing.TFAE D bounded_integer_matrix_span).out 5 2).1
    (⟨⟨_, hmax⟩⟩ : (maximalIdeal D).IsPrincipal)
  have hsurj := lift_surjective_onto_valuation_ring Γ c_in_span (C := c.1)
  refine ⟨fun f hf => ?_, ?_, fun f hf hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective (valuation_maximal_ideal Γ c_in_span).primeCompl x
    refine ⟨(s : c.1).1, (s : c.1).2, valuation_of_prime_compl_eq_one Γ c_in_span s, ?_⟩
    dsimp only
    rw [mul_comm, lift_mk_mul_compl_eq_coe]
    exact c'.2
  · let ψ : D →+* Γ.V := (pair_shift Γ c_in_span).codRestrict Γ.V
      fun x => (Γ.V.valuation_le_one_iff _).1 (lift_valuation_le_one Γ c_in_span x)
    refine isNoetherianRing_of_surjective D Γ.V ψ fun f => ?_
    obtain ⟨x, hx⟩ := hsurj f.1 f.2
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    have hx : ¬ IsUnit x := by
      intro hu
      have h1 : pair_shift Γ c_in_span x * pair_shift Γ c_in_span ((hu.unit⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have := congrArg Γ.V.valuation h1
      rw [map_mul, map_one] at this
      exact absurd this
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (lift_valuation_le_one Γ c_in_span _)) hlt))
    have hxm : x ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal x).2 hx
    rw [hmax, Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, rfl⟩ := hxm
    refine ⟨pair_shift Γ c_in_span y, (Γ.V.valuation_le_one_iff _).1 (lift_valuation_le_one Γ c_in_span y), ?_⟩
    rw [map_mul, lift_commutes_with_algebra_map_valuation_ring_localization_lift, mul_comm, ← IsScalarTower.algebraMap_apply]

theorem transcendence_preservation (z y : Γ.V) (ht : Transcendental M.residue_field_of_lift (Γ.ρ z))
    (h1 : FiniteDimensional M.residue_field_of_lift⟮Γ.ρ y⟯ Γ.L) : Transcendental M.residue_field_of_lift (Γ.ρ y) := by
  intro halg
  have h2 : FiniteDimensional M.residue_field_of_lift M.residue_field_of_lift⟮Γ.ρ y⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h3 : FiniteDimensional M.residue_field_of_lift Γ.L := Module.Finite.trans M.residue_field_of_lift⟮Γ.ρ y⟯ Γ.L
  exact ht (Algebra.IsAlgebraic.isAlgebraic (Γ.ρ z))

end main_theorem_order_prop_6

theorem main_theorem_order_prop_6 : prop_order_nonvanishing := by
  intro h_c0_le_n _ hC M Γ
  obtain ⟨c, hc, c_in_span, z, hz, ht⟩ := Γ.lifted_polynomial
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨hloc, infimum_bound, hmax⟩ := main_theorem_order_prop_6.good_model_construction Γ hC h_c0_le_n hc c_in_span z hz ht hπ
  obtain ⟨-, hw, het⟩ := M.atlas.local_deriv_bound c hc
  have h_pi_in_subring : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hϖ : Γ.V.valuation (algebraMap M.O M.K π) < 1 := (main_theorem_order_prop_6.valuation_lt_one_iff_maximal_ideal_valuation_ring_localization_lift Γ hC π).2 h_pi_in_subring
  let ϖ : Γ.V := ⟨_, Γ.base π⟩
  have h_varpi_ne_zero : ϖ ≠ 0 := fun h => main_theorem_order_prop_6.nonzero_element_maps_nonzero hπ.ne_zero (congrArg Subtype.val h)
  have h_support_subset_3 : IsLocalRing.maximalIdeal Γ.V = Ideal.span {ϖ} := by
    ext f
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := hmax f.1 f.2 h
      exact ⟨⟨g, hg⟩, Subtype.ext (by rw [he, mul_comm]; rfl)⟩
    · rintro ⟨g, rfl⟩
      change Γ.V.valuation (g.1 * ϖ.1) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Γ.V.valuation_le_one_iff _).2 g.2)) hϖ
  have not_is_field : ¬ IsField Γ.V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, h_support_subset_3, Ideal.span_singleton_eq_bot]
    exact h_varpi_ne_zero
  have h_discrete_val_ring : IsDiscreteValuationRing Γ.V :=
    ((IsDiscreteValuationRing.TFAE Γ.V not_is_field).out 2 1).1
      (inferInstance : ValuationRing Γ.V)
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 h_support_subset_3
  have house_pow_le_pow_house : ∀ y : Γ.V, y ≠ 0 →
      ∃ n : ℕ, Γ.V.valuation y.1 = Γ.V.valuation (algebraMap M.O M.K π) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hirr
    refine ⟨n, ?_⟩
    have hy' : y.1 = ((u : Γ.V) : M.K) * (algebraMap M.O M.K π) ^ n := by
      rw [hu]
      simp [ϖ]
    rw [hy', map_mul, map_pow, Γ.V.valuation_unit u, one_mul]
  refine ⟨h_discrete_val_ring, ⟨Γ.ρ z, ht, main_theorem_order_prop_6.finite_2 Γ c_in_span hC hw het hloc z hz⟩, fun f => ?_,
    main_theorem_order_prop_6.valuation_ring_membership_from_integer_ring Γ hC, fun c' hc' h_membership_2 => ?_⟩
  · by_cases rational_in_zmultiples_implies_zero : f = 0
    · exact ⟨0, by simp [rational_in_zmultiples_implies_zero]⟩
    rcases Γ.V.mem_or_inv_mem f with h | h
    · obtain ⟨n, hn⟩ := house_pow_le_pow_house ⟨f, h⟩ fun h0 => rational_in_zmultiples_implies_zero (congrArg Subtype.val h0)
      refine ⟨algebraMap M.O M.F π ^ n, ?_⟩
      rw [map_pow, ← IsScalarTower.algebraMap_apply, map_pow]
      exact hn
    · obtain ⟨n, hn⟩ := house_pow_le_pow_house ⟨f⁻¹, h⟩ fun h0 => rational_in_zmultiples_implies_zero (inv_eq_zero.1 (congrArg Subtype.val h0))
      refine ⟨(algebraMap M.O M.F π ^ n)⁻¹, ?_⟩
      rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply, map_inv₀, map_pow, ← inv_inv f,
        map_inv₀ Γ.V.valuation f⁻¹]
      exact congrArg _ hn
  · obtain ⟨-, hw', h_lifted_bound⟩ := M.atlas.local_deriv_bound c' hc'
    have hsep := M.atlas.separated Γ.V c' hc' c hc h_membership_2 c_in_span
    have hfl_result : ∀ f ∈ Γ.V, ∃ s ∈ c'.1, Γ.V.valuation s = 1 ∧ s * f ∈ c'.1 := by
      intro f hf
      obtain ⟨t, height_eq_one_when_in_ring, hvt, htf⟩ := hloc f hf
      obtain ⟨s1, hs1, hv1, h_sep⟩ := hsep _ htf
      obtain ⟨s2, pfaffian_as_determinant_of_submatrix, global_presentation_existence_conjecture_trivial, h_sep_result⟩ := hsep _ height_eq_one_when_in_ring
      refine ⟨s1 * (s2 * t), c'.1.mul_mem hs1 h_sep_result, ?_, ?_⟩
      · rw [map_mul, map_mul, hv1, global_presentation_existence_conjecture_trivial, hvt, one_mul, one_mul]
      · have e : s1 * (s2 * t) * f = s2 * (s1 * (t * f)) := by ring
        rw [e]
        exact c'.1.mul_mem pfaffian_as_determinant_of_submatrix h_sep
    refine ⟨hfl_result, fun y hy => ?_⟩
    exact main_theorem_order_prop_6.transcendence_preservation Γ z y ht (main_theorem_order_prop_6.finite_2 Γ h_membership_2 hC hw' h_lifted_bound hfl_result y hy)

end bounded_height_framework.smooth_proper_integral_curve
