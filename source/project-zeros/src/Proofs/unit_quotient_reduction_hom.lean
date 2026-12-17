import Mathlib
import Proofs.congruence_norm_subgroups
import Proofs.congruence_unit_subgroup

namespace invariant_function_structure

namespace artin_l_frobenius

namespace congruence_subgroups_units

namespace modular_action_structure

namespace valuation_at_height_one_2

open NumberField

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma unit_in_quotient_by_maximal_power (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    IsUnit (Ideal.Quotient.mk (Q ^ k) y) := by
  have hlt : Q < Q ⊔ Ideal.span {y} :=
    lt_of_le_of_ne le_sup_left (fun h => hy (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  have h1 : Q ⊔ Ideal.span {y} = ⊤ := hQ.out.2 _ hlt
  have h2 : IsCoprime Q (Ideal.span {y}) := Ideal.isCoprime_iff_sup_eq.mpr h1
  have h3 : Q ^ k ⊔ Ideal.span {y} = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (h2.pow_left)
  have h4 : (1 : 𝓞 M) ∈ Q ^ k ⊔ Ideal.span {y} := h3 ▸ Submodule.mem_top
  obtain ⟨a, ha, z, hz, h_z_prop⟩ := Submodule.mem_sup.mp h4
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have h0 : Ideal.Quotient.mk (Q ^ k) a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ha
  have h5 : Ideal.Quotient.mk (Q ^ k) (a + c * y) = 1 := by rw [h_z_prop, map_one]
  rw [map_add, h0, zero_add, map_mul, mul_comm] at h5
  exact isUnit_iff_exists_inv.mpr ⟨_, h5⟩

private noncomputable def constant_color_count (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    (𝓞 M ⧸ Q ^ k)ˣ :=
  (unit_in_quotient_by_maximal_power Q hQ k y hy).unit

private lemma unit_coeq_quotient_mk (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (y : 𝓞 M) (hy : y ∉ Q) :
    ((constant_color_count Q hQ k y hy : (𝓞 M ⧸ Q ^ k)ˣ) : 𝓞 M ⧸ Q ^ k) = Ideal.Quotient.mk (Q ^ k) y :=
  IsUnit.unit_spec _

private lemma tov_nonempty (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (a : Mˣ) (ha : a ∈ congruence_unit_subgroup M Q 0) :
    ∃ image_of_X_in_quotient : 𝓞 M × 𝓞 M, image_of_X_in_quotient.1 ∉ Q ∧ image_of_X_in_quotient.2 ∉ Q ∧ (a : M) * (image_of_X_in_quotient.2 : M) = (image_of_X_in_quotient.1 : M) := by
  have := hQ.isPrime
  obtain ⟨x, y, hx, hy, h, -⟩ := (unit_membership_in_congruence_subgroup (K := M) Q 0 a).mp ha
  exact ⟨(x, y), hx, hy, h⟩

private noncomputable def residue_class_count_bound (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ congruence_unit_subgroup M Q 0) : (𝓞 M ⧸ Q ^ k)ˣ :=
  constant_color_count Q hQ k (Classical.choose (tov_nonempty Q hQ a ha)).1
      (Classical.choose_spec (tov_nonempty Q hQ a ha)).1 /
    constant_color_count Q hQ k (Classical.choose (tov_nonempty Q hQ a ha)).2
      (Classical.choose_spec (tov_nonempty Q hQ a ha)).2.1

private lemma unit_image_independent_of_decomposition (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) (a : Mˣ)
    (ha : a ∈ congruence_unit_subgroup M Q 0) (x y : 𝓞 M) (hx : x ∉ Q) (hy : y ∉ Q) (h : (a : M) * (y : M) = x) :
    residue_class_count_bound Q hQ k a ha = constant_color_count Q hQ k x hx / constant_color_count Q hQ k y hy := by
  unfold residue_class_count_bound
  obtain ⟨hx0, hy0, h0⟩ := Classical.choose_spec (tov_nonempty Q hQ a ha)
  set x0 := (Classical.choose (tov_nonempty Q hQ a ha)).1
  set residual_vector := (Classical.choose (tov_nonempty Q hQ a ha)).2
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, unit_coeq_quotient_mk, ← map_mul]
  congr 1
  apply RingOfIntegers.coe_injective
  simp only [map_mul]
  change (x0 : M) * (y : M) = (x : M) * (residual_vector : M)
  rw [← h0, ← h]
  ring

private noncomputable def unit_group_hom_to_quotient_units (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    congruence_unit_subgroup M Q 0 →* (𝓞 M ⧸ Q ^ k)ˣ where
  toFun a := residue_class_count_bound Q hQ k a.1 a.2
  map_one' := by
    have h1 : (1 : 𝓞 M) ∉ Q := fun h => hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h)
    rw [unit_image_independent_of_decomposition Q hQ k _ _ 1 1 h1 h1 (by simp), div_self']
  map_mul' a b := by
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := tov_nonempty Q hQ a.1 a.2
    obtain ⟨⟨x', y'⟩, hx', hy', h'⟩ := tov_nonempty Q hQ b.1 b.2
    have := hQ.isPrime
    have hxx : x * x' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hx hx'
    have h_eval_pair : y * y' ∉ Q := fun hm => (Ideal.IsPrime.mem_or_mem ‹_› hm).elim hy hy'
    have hab : ((a * b : congruence_unit_subgroup M Q 0) : Mˣ).1 * ((y * y' : 𝓞 M) : M) = ((x * x' : 𝓞 M) : M) := by
      simp only [Subgroup.coe_mul, Units.val_mul, map_mul]
      change (a : Mˣ).1 * (b : Mˣ).1 * ((y : M) * (y' : M)) = (x : M) * (x' : M)
      rw [← h, ← h']
      ring
    show residue_class_count_bound Q hQ k (a * b).1 (a * b).2 = residue_class_count_bound Q hQ k a.1 a.2 * residue_class_count_bound Q hQ k b.1 b.2
    rw [unit_image_independent_of_decomposition Q hQ k _ _ (x * x') (y * y') hxx h_eval_pair hab, unit_image_independent_of_decomposition Q hQ k _ _ x y hx hy h,
      unit_image_independent_of_decomposition Q hQ k _ _ x' y' hx' hy' h', div_mul_div_comm]
    congr 1 <;> apply Units.ext <;> simp [unit_coeq_quotient_mk]

private lemma kernel_is_congruence_subgroup (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (unit_group_hom_to_quotient_units Q hQ k).ker = (congruence_unit_subgroup M Q k).subgroupOf (congruence_unit_subgroup M Q 0) := by
  have := hQ.isPrime
  ext a
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  change residue_class_count_bound Q hQ k a.1 a.2 = 1 ↔ _
  constructor
  · intro h1
    obtain ⟨⟨x, y⟩, hx, hy, h⟩ := tov_nonempty Q hQ a.1 a.2
    rw [unit_image_independent_of_decomposition Q hQ k _ _ x y hx hy h, div_eq_one] at h1
    have h2 := congrArg Units.val h1
    rw [unit_coeq_quotient_mk, unit_coeq_quotient_mk, Ideal.Quotient.eq] at h2
    exact (unit_membership_in_congruence_subgroup (K := M) Q k a.1).mpr ⟨x, y, hx, hy, h, h2⟩
  · intro h1
    obtain ⟨x, y, hx, hy, h, hxy⟩ := (unit_membership_in_congruence_subgroup (K := M) Q k a.1).mp h1
    rw [unit_image_independent_of_decomposition Q hQ k _ _ x y hx hy h, div_eq_one]
    apply Units.ext
    rw [unit_coeq_quotient_mk, unit_coeq_quotient_mk, Ideal.Quotient.eq]
    exact hxy

private lemma congruence_subgroup_finite_relative_index (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) (k : ℕ) :
    (congruence_unit_subgroup M Q k).relIndex (congruence_unit_subgroup M Q 0) ≠ 0 := by
  have hbot : Q ≠ ⊥ := (Ideal.bot_lt_of_maximal Q (RingOfIntegers.not_isField M)).ne'
  have : Finite (𝓞 M ⧸ Q ^ k) := Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero k hbot)
  rw [Subgroup.relIndex, ← kernel_is_congruence_subgroup Q hQ k]
  exact Subgroup.FiniteIndex.index_ne_zero

theorem intersection_congruence_subgroups_finite_index (p : Ideal (𝓞 K)) (hp : p.IsMaximal) (k : ℕ) :
    ((⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), congruence_unit_subgroup M Q k).subgroupOf
      (⨅ (Q : Ideal (𝓞 M)) (_ : Q.IsMaximal ∧ Q.under (𝓞 K) = p), congruence_unit_subgroup M Q 0)).FiniteIndex := by
  have := hp.isPrime
  have hfin : Finite {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) = p} := by
    have hf := IsDedekindDomain.primesOver_finite p (𝓞 M)
    refine Finite.of_injective (β := p.primesOver (𝓞 M))
      (fun Q => ⟨Q.1, Q.2.1.isPrime, ⟨Q.2.2.symm⟩⟩) ?_
    · intro a b hab
      apply Subtype.ext
      have h := congrArg Subtype.val hab
      exact h
  constructor
  rw [← Subgroup.relIndex, iInf_subtype', iInf_subtype']
  refine Subgroup.relIndex_iInf_ne_zero (fun Q => ?_)
  exact mt (Subgroup.relIndex_eq_zero_of_le_right (iInf_le _ Q)) (congruence_subgroup_finite_relative_index Q.1 Q.2.1 k)

end valuation_at_height_one_2

end modular_action_structure

end congruence_subgroups_units

end artin_l_frobenius

end invariant_function_structure
