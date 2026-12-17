module
public import Proofs.idempotent_approximation_ideal
public import Proofs.idempotent_splitting_domain
public import Proofs.idempotent_annihilator
public import Proofs.kaehler_differential_kernel

@[expose] public section

noncomputable section

namespace bounded_height_framework.graded_localization_algebra

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem exists_quotient_alg_hom {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) [𝔪.IsMaximal]
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) : ∃ ψ : adjoin_subalgebra B y c₀ →ₐ[B] B ⧸ 𝔪,
      ∀ a, ψ ⟨y a / y c₀, ratio_in_valuation_ring_graded_localization_algebra y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
        Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩) := by
  classical
  let := Ideal.Quotient.field 𝔪
  let u : Algebra.adjoin B (Set.range y) := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  let def_delta_applied_term : ι → Algebra.adjoin B (Set.range y) := fun a => ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩
  let u₁ : Submonoid.powers u := ⟨u, 1, pow_one u⟩
  have hθ : ∀ x : Submonoid.powers u, IsUnit ((Algebra.adjoin B (Set.range y)).val (x : _)) := by
    rintro ⟨_, n, rfl⟩
    simp [u, hy c₀]
  have hχ : ∀ x : Submonoid.powers u, IsUnit (((Ideal.Quotient.mkₐ B 𝔪).comp s) (x : _)) := by
    rintro ⟨_, n, rfl⟩
    simp only [map_pow, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    refine IsUnit.pow _ (isUnit_iff_ne_zero.mpr ?_)
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  let θ : Localization.Away u →ₐ[B] K := IsLocalization.liftAlgHom hθ
  let χ : Localization.Away u →ₐ[B] B ⧸ 𝔪 := IsLocalization.liftAlgHom hχ
  have h_adjoin_powers : ∀ (a : Algebra.adjoin B (Set.range y)) (v : Submonoid.powers u),
      θ (IsLocalization.mk' (Localization.Away u) a v) = (a : K) / ((v : Algebra.adjoin B (Set.range y)) : K) := by
    intro a v
    have boolean_component_weight : ((v : Algebra.adjoin B (Set.range y)) : K) ≠ 0 := (hθ v).ne_zero
    rw [eq_div_iff boolean_component_weight]
    have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
      (g := ((Algebra.adjoin B (Set.range y)).val : _ →+* K)) hθ a
      (θ (IsLocalization.mk' (Localization.Away u) a v)) v).1 rfl
    simpa [mul_comm] using this.symm
  have hinj : Function.Injective θ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, v⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers u) x
    rw [h_adjoin_powers, div_eq_zero_iff] at hx
    rcases hx with hx | hx
    · have : a = 0 := Subtype.ext hx
      simp [this]
    · exact absurd hx (hθ v).ne_zero
  have zero_lin_term_eq_one : ∀ a, θ (IsLocalization.mk' (Localization.Away u) (def_delta_applied_term a) u₁) = y a / y c₀ := fun a => by
    rw [h_adjoin_powers]
  have hle : adjoin_subalgebra B y c₀ ≤ θ.range := by
    rw [adjoin_subalgebra, Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact ⟨_, zero_lin_term_eq_one a⟩
  let e := AlgEquiv.ofInjective θ hinj
  refine ⟨χ.comp (e.symm.toAlgHom.comp (Subalgebra.inclusion hle)), fun a => ?_⟩
  have he : e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, ratio_in_valuation_ring_graded_localization_algebra y a c₀⟩) =
      IsLocalization.mk' (Localization.Away u) (def_delta_applied_term a) u₁ := by
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    simp only [Subalgebra.coe_inclusion, AlgEquiv.ofInjective_apply, e]
    rw [zero_lin_term_eq_one]
  show χ (e.symm (Subalgebra.inclusion hle ⟨y a / y c₀, ratio_in_valuation_ring_graded_localization_algebra y a c₀⟩)) * _ = _
  rw [he]
  have := (IsLocalization.lift_mk'_spec (S := Localization.Away u)
    (g := (((Ideal.Quotient.mkₐ B 𝔪).comp s : _ →ₐ[B] B ⧸ 𝔪) : _ →+* B ⧸ 𝔪)) hχ (def_delta_applied_term a)
    (χ (IsLocalization.mk' (Localization.Away u) (def_delta_applied_term a) u₁)) u₁).1 rfl
  simpa [mul_comm] using this.symm

theorem smooth_idempotent_existence {A : Type*} [CommRing A] [Algebra B A] [IsNoetherianRing B]
    [Algebra.FiniteType B A] [Algebra.Smooth B A] (𝔪 : Ideal B) [𝔪.IsMaximal] (f : A) :
    ∃ e : A, e * e - e ∈ 𝔪.map (algebraMap B A) ∧
      (∀ a, a * f ∈ 𝔪.map (algebraMap B A) ↔ a * e - a ∈ 𝔪.map (algebraMap B A)) ∧
      ∀ ψ : A →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, f ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B A)) → ψ e = 1 := by
  let := Ideal.Quotient.field 𝔪
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing B A
  have : Algebra.Smooth (B ⧸ 𝔪) (A ⧸ 𝔪.map (algebraMap B A)) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A 𝔪).symm
  obtain ⟨ē, h_idempotent_5, h_radius_bound_2⟩ := bounded_height_framework.ring_localization_derivation.idempotent_annihilator_characterization
    (fun q _ => bounded_height_framework.ring_localization_derivation.smooth_localization_is_domain (k := B ⧸ 𝔪) q)
    (Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f)
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective ē
  refine ⟨e, ?_, fun a => ?_, fun ψ hψ => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, h_idempotent_5.eq, sub_self]
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul,
      sub_eq_zero]
    exact h_radius_bound_2 _
  · have existence_of_differentiable_determinant_function : ∀ a ∈ 𝔪.map (algebraMap B A), ψ a = 0 := by
      intro a ha
      have hle : 𝔪.map (algebraMap B A) ≤ RingHom.ker ψ := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
      exact hle ha
    let ψ' : A ⧸ 𝔪.map (algebraMap B A) →+* B ⧸ 𝔪 := Ideal.Quotient.lift _ ψ.toRingHom existence_of_differentiable_determinant_function
    have hf : ∀ ν : ℕ, Ideal.Quotient.mk (𝔪.map (algebraMap B A)) f ∈ RingHom.ker ψ' ^ ν := by
      intro ν
      have h1 := Ideal.mem_map_of_mem (Ideal.Quotient.mk (𝔪.map (algebraMap B A))) (hψ ν)
      rw [Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_pow] at h1
      refine Ideal.pow_right_mono ?_ ν h1
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simpa [ψ', RingHom.mem_ker] using hx
    have : (RingHom.ker ψ').IsPrime := RingHom.ker_isPrime ψ'
    have := bounded_height_framework.ring_localization_derivation.idempotent_complement_in_prime (RingHom.ker ψ') h_idempotent_5 h_radius_bound_2 hf
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
    exact this.symm

theorem elementary_operation_mod_ideal_join {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B) {m : ℕ} {b : K} {c c' : ι}
    {e e' : K} (coroot_commutes_with_other_e : e' ∈ adjoin_subalgebra B y c')
    (h_radius_bound_2 : ∀ a ∈ adjoin_subalgebra B y c, a * (b / y c ^ m) ∈ 𝔪 • (adjoin_subalgebra B y c).toSubmodule ↔
      a * e - a ∈ 𝔪 • (adjoin_subalgebra B y c).toSubmodule)
    (hz : e' * (b / y c' ^ m) ∈ 𝔪 • (adjoin_subalgebra B y c').toSubmodule) :
    e' * e - e' ∈ 𝔪 • (adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c').toSubmodule := by
  obtain ⟨t, ht⟩ : ∃ t, t = y c' / y c := ⟨_, rfl⟩
  have htc : t ∈ adjoin_subalgebra B y c := ht ▸ ratio_in_valuation_ring_graded_localization_algebra y c' c
  have hl : adjoin_subalgebra B y c ≤ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c' := le_sup_left
  have hr : adjoin_subalgebra B y c' ≤ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c' := le_sup_right
  have h1 : e' * (b / y c ^ m) ∈ 𝔪 • (adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c').toSubmodule := by
    have : e' * (b / y c ^ m) = t ^ m * (e' * (b / y c' ^ m)) := by
      rw [ht, div_pow]
      field_simp [hy c, hy c']
    rw [this]
    exact mul_mem_smul_submodule _ 𝔪 (hl (pow_mem htc m)) (Submodule.smul_mono le_rfl hr hz)
  obtain ⟨N, hN⟩ := join_localization_ratio_power_exists hy (hr coroot_commutes_with_other_e)
  rw [← ht] at hN
  have h2 := mul_mem_smul_submodule _ 𝔪 (hl (pow_mem htc N)) h1
  obtain ⟨N', hN'⟩ := join_ideal_localization_ratio_power_exists hy 𝔪 h2
  rw [← ht] at hN'
  have h3 := (h_radius_bound_2 _ (mul_mem (pow_mem htc N') hN)).1 (by
    rwa [show t ^ N' * (t ^ N * e') * (b / y c ^ m) = t ^ N' * (t ^ N * (e' * (b / y c ^ m))) by ring])
  have h4 : (y c / y c') ^ (N' + N) ∈ adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c' :=
    hr (pow_mem (ratio_in_valuation_ring_graded_localization_algebra y c c') _)
  have h5 := mul_mem_smul_submodule _ 𝔪 h4 (Submodule.smul_mono le_rfl hl h3)
  have hinv : (y c / y c') ^ (N' + N) * t ^ (N' + N) = 1 := by
    rw [ht, ← mul_pow, div_mul_div_cancel₀ (hy c'), div_self (hy c), one_pow]
  convert h5 using 1
  linear_combination (-(e' * e - e')) * hinv

theorem main_membership_from_ker_condition [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ c, Algebra.Smooth B (adjoin_subalgebra B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, approximation_property_graded_localization_algebra B y (𝔪 ^ n) m) (hi : ideal_divisibility_condition B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : adjoin_subalgebra B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, ratio_in_valuation_ring_graded_localization_algebra y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    {b : K} (hb : b ∈ span_power B y m)
    (h : ∀ n : ℕ, (⟨b / y c₀ ^ m, graded_elem_div_pow_mem_localization hb c₀⟩ : adjoin_subalgebra B y c₀) ∈ RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B _)) :
    b ∈ 𝔪 • span_power B y m := by
  classical
  have hG : ∀ c, ∃ e : adjoin_subalgebra B y c, e * e - e ∈ 𝔪.map (algebraMap B (adjoin_subalgebra B y c)) ∧
      (∀ a, a * ⟨b / y c ^ m, graded_elem_div_pow_mem_localization hb c⟩ ∈ 𝔪.map (algebraMap B (adjoin_subalgebra B y c)) ↔
        a * e - a ∈ 𝔪.map (algebraMap B (adjoin_subalgebra B y c))) ∧
      ∀ ψ : adjoin_subalgebra B y c →ₐ[B] B ⧸ 𝔪, (∀ n : ℕ, (⟨b / y c ^ m, graded_elem_div_pow_mem_localization hb c⟩ : adjoin_subalgebra B y c) ∈
        RingHom.ker ψ ^ n ⊔ 𝔪.map (algebraMap B (adjoin_subalgebra B y c))) → ψ e = 1 := fun c => by
    have := aeval_homogeneous_scaling_span_integrality_transcendence c
    exact smooth_idempotent_existence 𝔪 _
  choose e he1 e2_intertwining h_ratio_bound_2 using hG
  have teichmuller_mem_iff : ∀ c, ∀ a ∈ adjoin_subalgebra B y c, a * (b / y c ^ m) ∈ 𝔪 • (adjoin_subalgebra B y c).toSubmodule ↔
      a * e c - a ∈ 𝔪 • (adjoin_subalgebra B y c).toSubmodule := by
    intro c a ha
    have := e2_intertwining c ⟨a, ha⟩
    rw [← ideal_smul_subalgebra_coe_iff, ← ideal_smul_subalgebra_coe_iff] at this
    simpa using this
  have is_idempotent : ∀ c, (e c : K) * e c - e c ∈ 𝔪 • (adjoin_subalgebra B y c).toSubmodule := fun c => by
    simpa using (ideal_smul_subalgebra_coe_iff _ 𝔪 _).2 (he1 c)
  have over_field : ∀ c c', (e c' : K) * e c - e c' ∈ 𝔪 • (adjoin_subalgebra B y c ⊔ adjoin_subalgebra B y c').toSubmodule :=
    fun c c' => elementary_operation_mod_ideal_join hy 𝔪 (e c').2 (teichmuller_mem_iff c) ((teichmuller_mem_iff c' _ (e c').2).2 (is_idempotent c'))
  have hE := idempotent_lift_in_maximal_ideal_smul hy 𝔪 hs s c₀ ψ h₀ hψ (fun c => 1 - (e c : K))
    (fun c => sub_mem (one_mem _) (e c).2)
    (fun c => by
      convert is_idempotent c using 1
      ring)
    (fun c c' => by
      have h1 := over_field c c'
      have h2 := over_field c' c
      rw [sup_comm] at h2
      convert sub_mem h2 h1 using 1
      ring)
    (by
      have : (⟨1 - (e c₀ : K), sub_mem (one_mem _) (e c₀).2⟩ : adjoin_subalgebra B y c₀) = 1 - e c₀ := rfl
      rw [this, map_sub, map_one, h_ratio_bound_2 c₀ ψ h, sub_self])
  refine hi b hb fun c => ?_
  have := (teichmuller_mem_iff c 1 (one_mem _)).2 (by
    convert neg_mem (hE c) using 1
    ring)
  simpa using this

theorem kaehler_differential_map_vanishes_mod_ideal {A : Type*} [CommRing A] [Algebra B A] (𝔪 : Ideal B) {ω : Ω[A⁄B]}
    (hω : ω ∈ 𝔪 • (⊤ : Submodule B Ω[A⁄B])) :
    KaehlerDifferential.map B (B ⧸ 𝔪) A (A ⧸ 𝔪.map (algebraMap B A)) ω = 0 := by
  refine Submodule.smul_induction_on hω (fun x hx ω _ => ?_) (fun ω₁ ω₂ h₁ h₂ => by
    rw [map_add, h₁, h₂, add_zero])
  rw [← algebraMap_smul A x ω, map_smul,
    ← algebraMap_smul (A ⧸ 𝔪.map (algebraMap B A)) (algebraMap B A x),
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx), zero_smul]

theorem approximation_by_scalar_multiple [Algebra ℚ B] [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (aeval_homogeneous_scaling_span_integrality_transcendence : ∀ c, Algebra.Smooth B (adjoin_subalgebra B y c)) (𝔪 : Ideal B) [𝔪.IsMaximal] {m : ℕ}
    (hs : ∀ n, approximation_property_graded_localization_algebra B y (𝔪 ^ n) m) (hi : ideal_divisibility_condition B y 𝔪 m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪) {b : K} (hb : b ∈ span_power B y m)
    (h : KaehlerDifferential.D B (adjoin_subalgebra B y c₀) ⟨b / y c₀ ^ m, graded_elem_div_pow_mem_localization hb c₀⟩ ∈
      𝔪 • (⊤ : Submodule B Ω[adjoin_subalgebra B y c₀⁄B])) :
    ∃ r : B, b - r • y c₀ ^ m ∈ 𝔪 • span_power B y m := by
  classical
  let := Ideal.Quotient.field 𝔪
  have : CharZero (B ⧸ 𝔪) := algebraRat.charZero _
  obtain ⟨ψ, hψ⟩ := exists_quotient_alg_hom hy 𝔪 s c₀ h₀
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (ψ ⟨b / y c₀ ^ m, graded_elem_div_pow_mem_localization hb c₀⟩)
  refine ⟨r, ?_⟩
  have hb' : b - r • y c₀ ^ m ∈ span_power B y m := sub_mem hb (Submodule.smul_mem _ r (power_in_valuation_ring y c₀ m))
  refine main_membership_from_ker_condition hy aeval_homogeneous_scaling_span_integrality_transcendence 𝔪 hs hi s c₀ ψ h₀ hψ hb' fun n => ?_
  have : Algebra.Smooth B (adjoin_subalgebra B y c₀) := aeval_homogeneous_scaling_span_integrality_transcendence c₀
  have : Algebra.Smooth (B ⧸ 𝔪) (adjoin_subalgebra B y c₀ ⧸ 𝔪.map (algebraMap B (adjoin_subalgebra B y c₀))) :=
    Algebra.Smooth.of_equiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (adjoin_subalgebra B y c₀) 𝔪).symm
  have existence_of_differentiable_determinant_function : ∀ a ∈ 𝔪.map (algebraMap B (adjoin_subalgebra B y c₀)), ψ a = 0 := by
    intro a ha
    have hle : 𝔪.map (algebraMap B (adjoin_subalgebra B y c₀)) ≤ RingHom.ker ψ := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact hle ha
  let ψ' : adjoin_subalgebra B y c₀ ⧸ 𝔪.map (algebraMap B (adjoin_subalgebra B y c₀)) →ₐ[B ⧸ 𝔪] B ⧸ 𝔪 :=
    AlgHom.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (Ideal.Quotient.liftₐ (𝔪.map (algebraMap B (adjoin_subalgebra B y c₀))) ψ existence_of_differentiable_determinant_function)
  have hψ' : ∀ a, ψ' (Ideal.Quotient.mk _ a) = ψ a := fun a => rfl
  have hD : KaehlerDifferential.D (B ⧸ 𝔪) (adjoin_subalgebra B y c₀ ⧸ 𝔪.map (algebraMap B (adjoin_subalgebra B y c₀)))
      (Ideal.Quotient.mk _ ⟨b / y c₀ ^ m, graded_elem_div_pow_mem_localization hb c₀⟩) = 0 := by
    rw [← kaehler_differential_map_vanishes_mod_ideal 𝔪 h, KaehlerDifferential.map_D]
    rfl
  have hE := bounded_height_framework.ring_localization_derivation.closed_form_in_high_kernel_power ψ' hD n
  rw [hψ', ← hr, Ideal.Quotient.algebraMap_quotient_map_quotient, ← map_sub] at hE
  have hle : RingHom.ker ψ' ^ n ≤ (RingHom.ker ψ ^ n).map (Ideal.Quotient.mk (𝔪.map (algebraMap B (adjoin_subalgebra B y c₀)))) := by
    rw [Ideal.map_pow]
    refine Ideal.pow_right_mono (fun q hq => ?_) n
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact Ideal.mem_map_of_mem _ (by rwa [RingHom.mem_ker, ← hψ'])
  have hmem := hle hE
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hmem
  convert hmem using 1
  apply Subtype.ext
  have hc : y c₀ ^ m ≠ 0 := pow_ne_zero _ (hy c₀)
  simp only [Subalgebra.coe_sub, Subalgebra.coe_algebraMap, Algebra.smul_def]
  field_simp

end bounded_height_framework.graded_localization_algebra
