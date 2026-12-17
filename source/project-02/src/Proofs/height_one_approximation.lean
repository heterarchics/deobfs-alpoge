import Proofs.flat_solution_system

noncomputable section
namespace bounded_height_framework.Flat.flat_condition_a
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

theorem ideal_factorization_not_contained (v : HeightOneSpectrum (𝓞 F)) {a : 𝓞 F} (ha : a ≠ 0) :
    ∃ L : Ideal (𝓞 F), Ideal.span {a} = v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a}) * L ∧
      ¬ L ≤ v.asIdeal := by
  obtain ⟨L, hL⟩ := pow_multiplicity_dvd v.asIdeal (Ideal.span {a})
  refine ⟨L, hL, fun hle => ?_⟩
  have hb : Ideal.span {a} ≠ (0 : Ideal (𝓞 F)) := by
    intro h
    exact ha (Ideal.span_singleton_eq_bot.1 h)
  have hfin : FiniteMultiplicity v.asIdeal (Ideal.span {a}) :=
    FiniteMultiplicity.of_prime_left (α := Ideal (𝓞 F)) v.prime hb
  have hle' : Ideal.span {a} ≤ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + 1) := by
    calc Ideal.span {a} = v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a}) * L := hL
      _ ≤ v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {a}) * v.asIdeal := Ideal.mul_mono_right hle
      _ = v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + 1) := (pow_succ _ _).symm
  exact hfin.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _) (Ideal.dvd_iff_le.2 hle')

theorem coprime_complement_power (v : HeightOneSpectrum (𝓞 F)) {L : Ideal (𝓞 F)} (hL : ¬ L ≤ v.asIdeal) (n : ℕ) :
    IsCoprime L (v.asIdeal ^ n) := by
  refine IsCoprime.pow_right (Ideal.isCoprime_iff_sup_eq.mpr ?_)
  by_contra h
  exact hL ((v.isMaximal.eq_of_le h le_sup_right).symm ▸ le_sup_left)

theorem approximation_chinese_remainder (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ)
    {v : HeightOneSpectrum (𝓞 F)} (frame_derivative_formula : v ∈ S) {a : 𝓞 F} (ha : a ≠ 0) :
    ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S, w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + e v),
        ε * y ∈ Ideal.span {a} * ∏ w ∈ S, w.asIdeal ^ e w := by
  classical
  obtain ⟨L, hL, h_fderiv_dot⟩ := ideal_factorization_not_contained v ha
  obtain ⟨Q, hQ⟩ : ∃ Q : Ideal (𝓞 F), Q = ∏ w ∈ S.erase v, w.asIdeal ^ e w := ⟨_, rfl⟩
  have hcop : IsCoprime (L * Q) (v.asIdeal ^ e v) := by
    refine IsCoprime.mul_left (coprime_complement_power v h_fderiv_dot _) ?_
    rw [hQ]
    refine IsCoprime.prod_left fun w hw => ?_
    exact HeightOneSpectrum.isCoprime_pow_of_ne w v (Finset.ne_of_mem_erase hw) _ _
  have h1 : (1 : 𝓞 F) ∈ L * Q ⊔ v.asIdeal ^ e v := by
    rw [hcop.sup_eq]; exact Submodule.mem_top
  obtain ⟨ε, hε, b, hb, h_free_module_equiv⟩ := Submodule.mem_sup.1 h1
  refine ⟨ε, ?_, ?_, ?_⟩
  · have : 1 - ε = b := by rw [← h_free_module_equiv]; ring
    rw [this]; exact hb
  · intro w hw hwv
    have h_lies_over : Q ≤ w.asIdeal ^ e w := by
      rw [hQ]
      exact Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun w => w.asIdeal ^ e w) (Finset.mem_erase.2 ⟨hwv, hw⟩))
    exact h_lies_over ((show L * Q ≤ Q from Ideal.mul_le_right) hε)
  · intro y hy
    have hmem : ε * y ∈ (L * Q) * v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + e v) :=
      Ideal.mul_mem_mul hε hy
    have heq : (L * Q) * v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {a}) + e v) =
        Ideal.span {a} * ∏ w ∈ S, w.asIdeal ^ e w := by
      rw [← Finset.mul_prod_erase S (fun w => w.asIdeal ^ e w) frame_derivative_formula, pow_add, ← hQ]
      conv_rhs => rw [hL]
      ring
    rw [← heq]; exact hmem

theorem approximation_mod_product_of_height_one_ideals (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ)
    (ε : HeightOneSpectrum (𝓞 F) → 𝓞 F) (h1 : ∀ v ∈ S, 1 - ε v ∈ v.asIdeal ^ e v)
    (h2 : ∀ v ∈ S, ∀ w ∈ S, w ≠ v → ε v ∈ w.asIdeal ^ e w) :
    1 - ∑ v ∈ S, ε v ∈ ∏ w ∈ S, w.asIdeal ^ e w := by
  classical
  rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · refine Submodule.mem_iInf _ |>.2 fun w => Submodule.mem_iInf _ |>.2 fun hw => ?_
    rw [← Finset.add_sum_erase S ε hw]
    have : 1 - (ε w + ∑ v ∈ S.erase w, ε v) = (1 - ε w) - ∑ v ∈ S.erase w, ε v := by ring
    rw [this]
    refine Ideal.sub_mem _ (h1 w hw) (Ideal.sum_mem _ fun v frame_derivative_formula => ?_)
    exact h2 v (Finset.mem_of_mem_erase frame_derivative_formula) w hw (Finset.ne_of_mem_erase frame_derivative_formula).symm
  · intro v _ w _ hvw
    exact HeightOneSpectrum.isCoprime_pow_of_ne v w hvw _ _

end bounded_height_framework.Flat.flat_condition_a
