module
public import Proofs.schinzel_height_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds NumberField IsDedekindDomain Module Real WithZeroMulInt Height

variable {F : Type} [Field F] [NumberField F]

private lemma pos_val_one_log_le_posLog {v : HeightOneSpectrum (𝓞 F)} {z : F}
    (h : 1 < v.valuation F z) :
    log (Ideal.absNorm v.asIdeal : ℝ) ≤ log⁺ (FinitePlace.mk v z) := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  have h0 : v.valuation F z ≠ 0 := (zero_lt_one.trans h).ne'
  have complex_sign_to_zmod2 : FinitePlace.mk v z =
      ((Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd : NNReal) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', toNNReal_neg_apply _ h0]
  have from_membership : 1 < (Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd := by
    have := toNNReal_strictMono hN h
    rwa [map_one, toNNReal_neg_apply _ h0] at this
  have hk : 1 ≤ (WithZero.unzero h0).toAdd := (one_lt_zpow_iff_right₀ hN).1 from_membership
  have hle : (Ideal.absNorm v.asIdeal : NNReal) ≤
      (Ideal.absNorm v.asIdeal : NNReal) ^ (WithZero.unzero h0).toAdd := by
    simpa using zpow_le_zpow_right₀ hN.le hk
  have hle' : (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v z := by
    rw [complex_sign_to_zmod2]; exact_mod_cast hle
  have hpos : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
    have : (1 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast hN
    linarith
  exact (log_le_log hpos hle').trans (le_max_right _ _)

private lemma sum_posLog_le_logHeight (z : F) :
    ∑ᶠ w : FinitePlace F, log⁺ (w z) ≤ logHeight₁ z := by
  rw [NumberField.logHeight₁_eq]
  have : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v z) :=
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg
  linarith

private lemma finite_sum_le_log_height_one {z : F} (S : Finset (HeightOneSpectrum (𝓞 F))) :
    ∑ v ∈ S, log⁺ (FinitePlace.mk v z) ≤ logHeight₁ z := by
  classical
  refine le_trans ?_ (sum_posLog_le_logHeight z)
  rw [← finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
  have hsupp : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      log⁺ (FinitePlace.equivHeightOneSpectrum.symm v z)) ⊆
        ↑(S ∪ (HeightOneSpectrum.Support.finite (𝓞 F) z).toFinset) := by
    intro v boolean_component_weight
    simp only [Finset.coe_union, Set.Finite.coe_toFinset]
    right
    by_contra h_val_bound_7
    apply boolean_component_weight
    have hle : v.valuation F z ≤ 1 := not_lt.1 h_val_bound_7
    have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal :=
      NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
    have h1 : toNNReal hN.ne_zero (v.valuation F z) ≤ 1 := (toNNReal_le_one_iff hN).2 hle
    rw [posLog_eq_zero_iff]
    change |FinitePlace.mk v z| ≤ 1
    rw [FinitePlace.mk_apply, abs_norm, FinitePlace.norm_embedding']
    exact_mod_cast h1
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ ↦ posLog_nonneg)

private noncomputable def support_union_finset (z : F) : Finset (HeightOneSpectrum (𝓞 F)) :=
  ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).toFinset

private lemma mem_support_union_of_valuation_ne_one {z : F} {v : HeightOneSpectrum (𝓞 F)} (hz : z ≠ 0)
    (boolean_component_weight : v.valuation F z ≠ 1) : v ∈ support_union_finset z := by
  simp only [support_union_finset, Set.Finite.mem_toFinset, Set.mem_union]
  rcases boolean_component_weight.lt_or_gt with h | h
  · right
    change 1 < v.valuation F z⁻¹
    rw [map_inv₀]
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hz) |>.2 h
  · left
    exact h

private lemma log_norm_bound_by_degree (z : F) :
    ∑ v ∈ support_union_finset z, log (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * logHeight₁ z := by
  have hloc : ∀ v ∈ support_union_finset z, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      log⁺ (FinitePlace.mk v z) + log⁺ (FinitePlace.mk v z⁻¹) := by
    intro v boolean_component_weight
    simp only [support_union_finset, Set.Finite.mem_toFinset, Set.mem_union] at boolean_component_weight
    rcases boolean_component_weight with h | h
    · exact (pos_val_one_log_le_posLog h).trans (le_add_of_nonneg_right posLog_nonneg)
    · exact (pos_val_one_log_le_posLog h).trans (le_add_of_nonneg_left posLog_nonneg)
  calc ∑ v ∈ support_union_finset z, log (Ideal.absNorm v.asIdeal : ℝ)
      ≤ ∑ v ∈ support_union_finset z, (log⁺ (FinitePlace.mk v z) + log⁺ (FinitePlace.mk v z⁻¹)) :=
        Finset.sum_le_sum hloc
    _ = ∑ v ∈ support_union_finset z, log⁺ (FinitePlace.mk v z) +
          ∑ v ∈ support_union_finset z, log⁺ (FinitePlace.mk v z⁻¹) := Finset.sum_add_distrib
    _ ≤ logHeight₁ z + logHeight₁ z⁻¹ :=
        add_le_add (finite_sum_le_log_height_one _) (finite_sum_le_log_height_one _)
    _ = 2 * logHeight₁ z := by rw [logHeight₁_inv]; ring

private lemma biUnion_sum_le_iterated_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
    linarith

theorem height_bound_via_valuations_valuation_height_bounds_5_2 : height_bound_via_valuations_valuation_height_bounds_5_3 := by
  intro F _ _ s x hs _ _ hcover
  classical
  have nonvanishing_log_representation : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ log (Ideal.absNorm v.asIdeal : ℝ) := by
    intro v
    apply log_nonneg
    exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have hsub : (Function.support fun v : HeightOneSpectrum (𝓞 F) ↦
      ∑ᶠ (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1),
        log (Ideal.absNorm v.asIdeal : ℝ)) ⊆ ↑(s.biUnion support_union_finset) := by
    intro v boolean_component_weight
    by_contra hvU
    apply boolean_component_weight
    have hP : ¬ (v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1) := by
      intro hP
      obtain ⟨z, hz, h_val_bound_7⟩ := hcover v hP
      exact hvU (Finset.mem_coe.2 (Finset.mem_biUnion.2
        ⟨z, hz, mem_support_union_of_valuation_ne_one (hs z hz) h_val_bound_7⟩))
    beta_reduce
    rw [finsum_eq_if]
    exact ite_eq_right_iff.2 fun h ↦ absurd h hP
  have h1 : (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
      (_ : v.valuation F x ≠ 1 ∨ v.valuation F (x - 1) ≠ 1), log (Ideal.absNorm v.asIdeal : ℝ))
        ≤ ∑ v ∈ s.biUnion support_union_finset, log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [finsum_eq_sum_of_support_subset _ hsub]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [finsum_eq_if]
    split_ifs
    · exact le_rfl
    · exact nonvanishing_log_representation v
  have h2 := biUnion_sum_le_iterated_sum s support_union_finset nonvanishing_log_representation
  have h3 : ∑ z ∈ s, ∑ v ∈ support_union_finset z, log (Ideal.absNorm v.asIdeal : ℝ) ≤
      ∑ z ∈ s, 2 * logHeight₁ z := Finset.sum_le_sum fun z _ ↦ log_norm_bound_by_degree z
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  have h_approx_bound_12 : ∑ z ∈ s, ht z = (∑ z ∈ s, logHeight₁ z) / finrank ℚ F := by
    simp only [ht, Finset.sum_div]
  rw [normalized_varying_places_height, h_approx_bound_12, div_le_iff₀ hd, mul_assoc, div_mul_cancel₀ _ hd.ne', Finset.mul_sum]
  exact h1.trans (h2.trans h3)

end valuation_height_bounds_4
