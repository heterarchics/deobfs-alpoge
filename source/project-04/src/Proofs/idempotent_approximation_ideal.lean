module
public import Proofs.graded_localization_algebra
public import Proofs.artin_rees_kernel_separation

@[expose] public section

noncomputable section

namespace bounded_height_framework.graded_localization_algebra

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem idempotent_approximation_mod_ideal_power {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have existence_of_differentiable_determinant_function : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', coroot_commutes_with_other_e, h_idempotent_3⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ existence_of_differentiable_determinant_function
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at h_idempotent_3
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at coroot_commutes_with_other_e

theorem idempotent_congruence_mod_ideal_power {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem simultaneous_idempotent_approximation {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ invert_coordinate B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (invert_coordinate B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (invert_coordinate B y c ⊔ invert_coordinate B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ invert_coordinate B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (invert_coordinate B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (invert_coordinate B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (invert_coordinate B y c ⊔ invert_coordinate B y c').toSubmodule := by
  have key : ∀ c, ∃ x : invert_coordinate B y c, ((x : K) - e c ∈ 𝔪 • (invert_coordinate B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (invert_coordinate B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := idempotent_approximation_mod_ideal_power 𝔪 n (⟨e c, he c⟩ : invert_coordinate B y c)
      ((ideal_smul_subalgebra_coe_iff _ _ _).mp (hi c))
    exact ⟨x, (ideal_smul_subalgebra_coe_iff _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (ideal_smul_subalgebra_coe_iff _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : invert_coordinate B y c ≤ invert_coordinate B y c ⊔ invert_coordinate B y c' := le_sup_left
  have hr : invert_coordinate B y c' ≤ invert_coordinate B y c ⊔ invert_coordinate B y c' := le_sup_right
  let u : ↥(invert_coordinate B y c ⊔ invert_coordinate B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(invert_coordinate B y c ⊔ invert_coordinate B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (invert_coordinate B y c ⊔ invert_coordinate B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (ideal_smul_subalgebra_coe_iff _ _ (u - u')).mpr (idempotent_congruence_mod_ideal_power 𝔪 n
    ((ideal_smul_subalgebra_coe_iff _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((ideal_smul_subalgebra_coe_iff _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((ideal_smul_subalgebra_coe_iff _ _ (u - u')).mp h4))

theorem mem_adjoin_of_mem_monomial_set {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ span_power B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := graded_piece_iff_homogeneous_aeval.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem mem_smul_div_power_in_smul_submodule {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • span_power B y m) (c : ι) :
    s / y c ^ m ∈ I • (invert_coordinate B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (div_power_in_localization ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem mul_mem_smul_submodule (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (ideal_smul_subalgebra_coe_iff A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((ideal_smul_subalgebra_coe_iff A I ⟨x, hxA⟩).mp hx))

theorem alg_hom_maps_ideal_image {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem ideal_image_eq_zero_implies_elem_zero {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem idempotent_lift_in_maximal_ideal_smul [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, approximation_property_graded_localization_algebra B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : invert_coordinate B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, div_x_b_mem_fractional_ideal y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ invert_coordinate B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (invert_coordinate B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (invert_coordinate B y c ⊔ invert_coordinate B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (invert_coordinate B y c).toSubmodule := by
  classical
  let localization_at_prime_derivation_existence_localization := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B localization_at_prime_derivation_existence_localization :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing localization_at_prime_derivation_existence_localization := Algebra.FiniteType.isNoetherianRing B localization_at_prime_derivation_existence_localization
  let G : Submodule B localization_at_prime_derivation_existence_localization := (span_power B y m).comap localization_at_prime_derivation_existence_localization.val.toLinearMap
  have h_map_eq_meet : G.map localization_at_prime_derivation_existence_localization.val.toLinearMap = span_power B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, mem_adjoin_of_mem_monomial_set ht⟩, ht, rfl⟩
  have fg_of_injective_map : G.FG := Submodule.fg_of_fg_map_injective localization_at_prime_derivation_existence_localization.val.toLinearMap Subtype.val_injective
    (h_map_eq_meet ▸ graded_piece_finitely_generated y m)
  obtain ⟨ν, Q, h_q_plus_one_bound, card_lower_bound_3, h_quotient_prop⟩ := bounded_height_framework.ring_localization_derivation.kernel_power_ideal_separation s G fg_of_injective_map
  have : Module.Finite B (localization_at_prime_derivation_existence_localization ⧸ Q) := bounded_height_framework.ring_localization_derivation.quotient_finite_type_ring_localization_derivation s h_q_plus_one_bound
  let φ : G →ₗ[B] localization_at_prime_derivation_existence_localization ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h_quotient_prop _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := bounded_height_framework.ring_localization_derivation.artin_rees_injective_module φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', h_e_prime, h_idempotent_approx_2, h_approx_11, h_idempotent_approx⟩ := simultaneous_idempotent_approximation 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (h_e_prime c') (Subalgebra.pow_mem _ (div_x_b_mem_fractional_ideal y c c') m))
    (fun c₁ c₂ => by
      have h1 := hy c₁
      have h2 := hy c₂
      have hk : (y c₂ / y c₁) ^ m * (y c / y c₂) ^ m = (y c / y c₁) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      have heq : e' c₁ * (y c / y c₁) ^ m - (y c₂ / y c₁) ^ m * (e' c₂ * (y c / y c₂) ^ m) =
          (y c / y c₁) ^ m * (e' c₁ - e' c₂) := by
        linear_combination (-e' c₂) * hk
      rw [heq]
      exact mul_mem_smul_submodule _ _
        ((le_sup_left : invert_coordinate B y c₁ ≤ _) (Subalgebra.pow_mem _ (div_x_b_mem_fractional_ideal y c c₁) m)) (h_idempotent_approx c₁ c₂))
  let polynomial_system_condition : Ideal localization_at_prime_derivation_existence_localization := Q ⊔ (𝔪 ^ n).map (algebraMap B localization_at_prime_derivation_existence_localization)
  have quotient_mk_vanishes : ∀ a ∈ polynomial_system_condition, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := alg_hom_maps_ideal_image s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (card_lower_bound_3 hq)]; exact Ideal.zero_mem _) hsx
  let σ : localization_at_prime_derivation_existence_localization ⧸ polynomial_system_condition →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ polynomial_system_condition ((Ideal.Quotient.mkₐ B 𝔪).comp s) quotient_mk_vanishes
  have hσ : ∀ a, σ (Ideal.Quotient.mk polynomial_system_condition a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B localization_at_prime_derivation_existence_localization) := by
      have : a = (a - algebraMap B localization_at_prime_derivation_existence_localization (s a)) + algebraMap B localization_at_prime_derivation_existence_localization (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup h_q_plus_one_bound (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have l_pos : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (localization_at_prime_derivation_existence_localization ⧸ polynomial_system_condition)), z = 0 := fun z hz =>
    ideal_image_eq_zero_implies_elem_zero (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : localization_at_prime_derivation_existence_localization := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have is_unit_val : IsUnit (localization_at_prime_derivation_existence_localization.val y₀) := (hy c₀).isUnit
  have kernel_nonzero : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have quotient_is_unit : IsUnit (Ideal.Quotient.mkₐ B polynomial_system_condition y₀) := by
    obtain ⟨v, fatou_component⟩ := Ideal.Quotient.exists_inv kernel_nonzero
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk polynomial_system_condition y₀ * algebraMap B (localization_at_prime_derivation_existence_localization ⧸ polynomial_system_condition) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, fatou_component, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk polynomial_system_condition y₀ * algebraMap B (localization_at_prime_derivation_existence_localization ⧸ polynomial_system_condition) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let exponential_growth_bound_height_bound_thue_siegel : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ is_unit_val
  have algebra_map_lift_eq : ∀ a : localization_at_prime_derivation_existence_localization, exponential_growth_bound_height_bound_thue_siegel (algebraMap localization_at_prime_derivation_existence_localization S a) = a := fun a => IsLocalization.Away.lift_eq y₀ is_unit_val a
  have hfK : Function.Injective exponential_growth_bound_height_bound_thue_siegel := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (exponential_growth_bound_height_bound_thue_siegel : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change exponential_growth_bound_height_bound_thue_siegel (algebraMap localization_at_prime_derivation_existence_localization S a) = exponential_growth_bound_height_bound_thue_siegel (algebraMap localization_at_prime_derivation_existence_localization S a') at h
    rw [algebra_map_lift_eq, algebra_map_lift_eq] at h
    rw [Subtype.ext h]
  have h_exp_growth_eq : exponential_growth_bound_height_bound_thue_siegel (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg exponential_growth_bound_height_bound_thue_siegel (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, algebra_map_lift_eq] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : invert_coordinate B y c₀ ≤ exponential_growth_bound_height_bound_thue_siegel.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap localization_at_prime_derivation_existence_localization S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change exponential_growth_bound_height_bound_thue_siegel (algebraMap localization_at_prime_derivation_existence_localization S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, algebra_map_lift_eq, h_exp_growth_eq, div_eq_mul_inv])
  let witt_map : S →ₐ[B] localization_at_prime_derivation_existence_localization ⧸ polynomial_system_condition := IsLocalization.Away.liftAlgHom y₀ quotient_is_unit
  have quotient_map_eq : ∀ a : localization_at_prime_derivation_existence_localization, witt_map (algebraMap localization_at_prime_derivation_existence_localization S a) = Ideal.Quotient.mk polynomial_system_condition a := fun a =>
    IsLocalization.Away.lift_eq y₀ quotient_is_unit a
  let ρ : invert_coordinate B y c₀ →ₐ[B] localization_at_prime_derivation_existence_localization ⧸ polynomial_system_condition :=
    witt_map.comp ((AlgEquiv.ofInjective exponential_growth_bound_height_bound_thue_siegel hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : invert_coordinate B y c₀) (a : localization_at_prime_derivation_existence_localization) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk polynomial_system_condition y₀ ^ k = Ideal.Quotient.mk polynomial_system_condition a := by
    intro t a k h
    have hfz : exponential_growth_bound_height_bound_thue_siegel ((AlgEquiv.ofInjective exponential_growth_bound_height_bound_thue_siegel hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective exponential_growth_bound_height_bound_thue_siegel hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective exponential_growth_bound_height_bound_thue_siegel hfK).symm (Subalgebra.inclusion hle t) * algebraMap localization_at_prime_derivation_existence_localization S y₀ ^ k =
        algebraMap localization_at_prime_derivation_existence_localization S a := hfK (by rw [map_mul, map_pow, algebra_map_lift_eq, algebra_map_lift_eq, hfz]; exact h)
    have h3 := congrArg witt_map h2
    rw [map_mul, map_pow, quotient_map_eq, quotient_map_eq] at h3
    exact h3
  have hP2 : ∀ t : invert_coordinate B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, div_x_b_mem_fractional_ideal y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ kernel_nonzero (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx h_add_case =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, h_add_case]
    | mul x x' hx hx' ihx h_add_case =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, h_add_case]
  let E : invert_coordinate B y c₀ := ⟨e' c₀, h_e_prime c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact l_pos _ (alg_hom_maps_ideal_image ρ _ ((ideal_smul_subalgebra_coe_iff _ _ (E * E - E)).mp (h_approx_11 c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact ideal_image_eq_zero_implies_elem_zero (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (alg_hom_maps_ideal_image ψ 𝔪 ((ideal_smul_subalgebra_coe_iff _ _ (E - ⟨e c₀, he c₀⟩)).mp (h_idempotent_approx_2 c₀)))
  have b_in_adjoin : b ∈ localization_at_prime_derivation_existence_localization := mem_adjoin_of_mem_monomial_set hb
  let T : invert_coordinate B y c₀ := ⟨b / y c₀ ^ m, div_power_in_localization hb c₀⟩
  let linear_combination_map_modular_lift_approximations : invert_coordinate B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (div_x_b_mem_fractional_ideal y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - linear_combination_map_modular_lift_approximations ∈ (𝔪 ^ n).map (algebraMap B (invert_coordinate B y c₀)) :=
      (ideal_smul_subalgebra_coe_iff _ _ (T - linear_combination_map_modular_lift_approximations)).mp (hbt c₀)
    have h2 := l_pos _ (alg_hom_maps_ideal_image ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk polynomial_system_condition ⟨b, b_in_adjoin⟩ = 0 := by
    rw [← hρ T ⟨b, b_in_adjoin⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have h_in_poly_system : (⟨b, b_in_adjoin⟩ : localization_at_prime_derivation_existence_localization) ∈ polynomial_system_condition := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, b_in_adjoin⟩ : localization_at_prime_derivation_existence_localization) ∈ G := hb
  have h_orthogonality : φ ⟨⟨b, b_in_adjoin⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (localization_at_prime_derivation_existence_localization ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, q_pair⟩ := Submodule.mem_sup.mp h_in_poly_system
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B localization_at_prime_derivation_existence_localization) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, b_in_adjoin⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, b_in_adjoin⟩ : localization_at_prime_derivation_existence_localization) = Ideal.Quotient.mk Q x
      rw [← q_pair, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have main_result_assembled_ultrametric_germ_davenport : b ∈ 𝔪 • span_power B y m := by
    have h1 := Submodule.mem_map_of_mem (f := localization_at_prime_derivation_existence_localization.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ h_orthogonality)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (invert_coordinate B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (mem_smul_div_power_in_smul_submodule 𝔪 main_result_assembled_ultrametric_germ_davenport c) hbc) (h_idempotent_approx_2 c)

end bounded_height_framework.graded_localization_algebra
