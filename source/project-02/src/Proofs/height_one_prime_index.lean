import Proofs.valuation_ring_smul

noncomputable section
namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
namespace matrix_valuation_submodule
open NumberField IsDedekindDomain

set_option linter.unusedSectionVars false

variable {E K : Type} [Field E] [NumberField E] [Field K] [Algebra E K]

theorem exists_element_in_height_one_prime (M0 M : Submodule (𝓞 E) K)
    (hfin : M0.toAddSubgroup.relIndex M.toAddSubgroup ≠ 0) (kernel_nonzero : ¬ M ≤ M0) :
    ∃ m ∈ M, m ∉ M0 ∧ ∃ P : HeightOneSpectrum (𝓞 E), ∀ a ∈ P.asIdeal, a • m ∈ M0 := by
  obtain ⟨m0, h_not_le_2, hm0⟩ := SetLike.not_le_iff_exists.mp kernel_nonzero
  set I : Ideal (𝓞 E) := M0.comap (LinearMap.toSpanSingleton (𝓞 E) K m0) with eq_i_def
  have hI : ∀ a, a ∈ I ↔ a • m0 ∈ M0 := fun a => by
    simp [eq_i_def, LinearMap.toSpanSingleton_apply]
  have t_ideal_is_top : I ≠ ⊤ := by
    intro h
    apply hm0
    have h1 : (1 : 𝓞 E) ∈ I := by rw [h]; exact Submodule.mem_top
    rwa [hI, one_smul] at h1
  have hk : ((M0.toAddSubgroup.relIndex M.toAddSubgroup : ℕ) : 𝓞 E) • m0 ∈ M0 := by
    have h1 : Nat.card (↥M ⧸ M0.comap M.subtype) •
        (Submodule.Quotient.mk ⟨m0, h_not_le_2⟩ : ↥M ⧸ M0.comap M.subtype) = 0 := card_nsmul_eq_zero'
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h1
    rw [Nat.cast_smul_eq_nsmul]
    exact h1
  have h_ideal_eq_bot : I ≠ ⊥ := by
    intro h
    have h1 := (hI _).mpr hk
    rw [h, Ideal.mem_bot] at h1
    exact hfin (by exact_mod_cast h1)
  obtain ⟨P, prime_annihilator_max, hIP⟩ := Ideal.exists_le_maximal I t_ideal_is_top
  have hP0 : P ≠ ⊥ := fun h => h_ideal_eq_bot (le_bot_iff.mp (h ▸ hIP))
  obtain ⟨J, left_kernel_of_one_minus_eps⟩ := Ideal.dvd_iff_le.mpr hIP
  have hJI : ¬ J ≤ I := by
    intro h_j_le_integral
    have hIJ : I ≤ J := by rw [left_kernel_of_one_minus_eps]; exact Ideal.mul_le_inf.trans inf_le_right
    have det_bounds_eq : J = I := le_antisymm h_j_le_integral hIJ
    rw [det_bounds_eq] at left_kernel_of_one_minus_eps
    have hI0 : I ≠ 0 := by rwa [Ne, Ideal.zero_eq_bot]
    have h2 : I * P = I * 1 := by rw [mul_one, mul_comm]; exact left_kernel_of_one_minus_eps.symm
    exact prime_annihilator_max.ne_top (by rw [← Ideal.one_eq_top (R := 𝓞 E)]; exact mul_left_cancel₀ hI0 h2)
  obtain ⟨a, haJ, haI⟩ := SetLike.not_le_iff_exists.mp hJI
  refine ⟨a • m0, M.smul_mem a h_not_le_2, fun h => haI ((hI a).mpr h), ⟨P, prime_annihilator_max.isPrime, hP0⟩, ?_⟩
  intro b hb
  rw [smul_smul]
  apply (hI _).mp
  rw [left_kernel_of_one_minus_eps]
  exact Ideal.mul_mem_mul hb haJ

theorem rel_index_eq_abs_norm_of_height_one (P : HeightOneSpectrum (𝓞 E)) (M0 : Submodule (𝓞 E) K) (m : K) (hm : m ∉ M0)
    (hP : ∀ a ∈ P.asIdeal, a • m ∈ M0) :
    M0.toAddSubgroup.relIndex (M0 ⊔ Submodule.span (𝓞 E) {m}).toAddSubgroup =
      Ideal.absNorm P.asIdeal := by
  set gram_determinant_properties := M0 ⊔ Submodule.span (𝓞 E) {m} with hM1
  have hm1 : m ∈ gram_determinant_properties := Submodule.mem_sup_right (Submodule.mem_span_singleton_self m)
  let f : 𝓞 E →ₗ[𝓞 E] ↥gram_determinant_properties ⧸ M0.comap gram_determinant_properties.subtype :=
    (M0.comap gram_determinant_properties.subtype).mkQ ∘ₗ LinearMap.toSpanSingleton (𝓞 E) gram_determinant_properties ⟨m, hm1⟩
  have hf : ∀ a, f a = 0 ↔ a • m ∈ M0 := by
    intro a; simp [f, Submodule.Quotient.mk_eq_zero]
  have existence_of_differentiable_determinant_function : LinearMap.ker f = P.asIdeal := by
    ext a
    rw [LinearMap.mem_ker, hf]
    constructor
    · intro ha
      by_contra hn
      obtain ⟨y, i, hi, hyi⟩ := P.isMaximal.exists_inv hn
      apply hm
      have e : m = y • (a • m) + i • m := by rw [smul_smul, ← add_smul, hyi, one_smul]
      rw [e]; exact M0.add_mem (M0.smul_mem y ha) (hP i hi)
    · exact hP a
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨r, ?_⟩
    simp only [f, LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
      Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    convert M0.neg_mem hy using 1
    simp
  show Nat.card (↥gram_determinant_properties ⧸ M0.comap gram_determinant_properties.subtype) = _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr ((Submodule.quotEquivOfEq _ _ existence_of_differentiable_determinant_function.symm).trans
    (f.quotKerEquivOfSurjective hsurj)).toEquiv).symm

theorem relIndex_ne_zero_x {n : ℕ} (s : Fin n → K) (M : Submodule (𝓞 E) K) (hfg : M.FG)
    (hMs : (M : Set K) ⊆ Submodule.span E (Set.range s)) :
    (Submodule.span (𝓞 E) (Set.range s)).toAddSubgroup.relIndex M.toAddSubgroup ≠ 0 := by
  set N := Submodule.span (𝓞 E) (Set.range s) with hN
  obtain ⟨G, hG⟩ := hfg
  have h_deg : ∀ g : G, ∃ e : Fin n → E, ∑ j, e j • s j = g := fun g =>
    (Submodule.mem_span_range_iff_exists_fun E).mp (hMs (hG ▸ Submodule.subset_span g.2))
  choose e he using h_deg
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 E))
    (Finset.univ : Finset (G × Fin n)) (fun q => e q.1 q.2)
  set d : 𝓞 E := (b : 𝓞 E) with hd
  have d_hyp : ∀ g ∈ G, d • g ∈ N := by
    intro g hg
    have independent_on_Z : g = ∑ j, e ⟨g, hg⟩ j • s j := (he ⟨g, hg⟩).symm
    rw [independent_on_Z, Finset.smul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    obtain ⟨a, ha⟩ := hb (⟨g, hg⟩, j) (Finset.mem_univ _)
    have e2 : d • (e ⟨g, hg⟩ j • s j) = a • s j := by
      rw [integral_smul_eq_algebraMap_smul, integral_smul_eq_algebraMap_smul, smul_smul, ← Algebra.smul_def]
      congr 1
      exact ha.symm
    rw [e2]
    exact N.smul_mem a (Submodule.subset_span ⟨j, rfl⟩)
  have level_dvd_m : ∀ x ∈ M, d • x ∈ N := by
    intro x hx
    rw [← hG] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact d_hyp x hx
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact N.add_mem hx hy
    | smul r x _ hx => rw [smul_comm]; exact N.smul_mem r hx
  have moller_character_formula : d ≠ 0 := nonZeroDivisors.ne_zero b.2
  set k : ℕ := Ideal.absNorm (Ideal.span {d}) with hk
  have transition_matrix_existence : k ≠ 0 := by
    rw [hk, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]; exact moller_character_formula
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (Ideal.absNorm_mem (Ideal.span {d}))
  have h_degree_bound_30 : ∀ x ∈ M, (k : 𝓞 E) • x ∈ N := by
    intro x hx
    rw [hk, ← hc, mul_smul]
    exact N.smul_mem c (level_dvd_m x hx)
  have : Module.Finite (𝓞 E) M := Module.Finite.iff_fg.mpr ⟨G, hG⟩
  have : Module.Finite ℤ M := Module.Finite.trans (𝓞 E) M
  have bound_helper : Module.IsTorsion ℤ (↥M ⧸ N.comap M.subtype) := by
    intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨⟨(k : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast transition_matrix_existence)⟩, ?_⟩
    show (k : ℤ) • (Submodule.Quotient.mk ⟨x, hx⟩ : ↥M ⧸ N.comap M.subtype) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    have h1 := h_degree_bound_30 x hx
    rw [← Int.cast_natCast, Int.cast_smul_eq_zsmul] at h1
    exact h1
  have := Module.finite_of_fg_torsion _ bound_helper
  show Nat.card (↥M ⧸ N.comap M.subtype) ≠ 0
  exact Nat.card_ne_zero.mpr ⟨inferInstance, this⟩

end matrix_valuation_submodule
end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
