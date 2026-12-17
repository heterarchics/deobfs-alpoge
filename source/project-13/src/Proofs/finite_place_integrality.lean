import Proofs.finite_place_constraint_basis

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix

namespace index_multiplicativity

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_sum_le_one_finite_place_integral_bounds {α : Type} (v : FinitePlace F) (s : Finset α) (f : α → F)
    (h : ∀ a ∈ s, v (f a) ≤ 1) : v (∑ a ∈ s, f a) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans (max_le (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem matrix_vec_mul_valuation_bound {ι κ : Type} [Fintype κ] (v : FinitePlace F) (A : Matrix ι κ F) (a : κ → F)
    (hA : ∀ i k, v (A i k) ≤ 1) (ha : ∀ k, v (a k) ≤ 1) (l : ι) : v ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one_finite_place_integral_bounds v _ _ fun k _ => ?_
  rw [MulHomClass.map_mul v]
  exact (mul_le_mul (hA l k) (ha k) (apply_nonneg v _) zero_le_one).trans_eq (one_mul 1)

theorem integral_implies_finite_place_le_one (v : FinitePlace F) {x : F} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 F, (y : F) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F _ y

theorem finite_place_bounded_implies_integral {x : F} (h : ∀ v : FinitePlace F, v x ≤ 1) : IsIntegral ℤ x := by
  obtain ⟨y, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
    (R := 𝓞 F) F x fun v => by
      have boolean_component_weight := h (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at boolean_component_weight
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 (by exact_mod_cast boolean_component_weight)
  exact RingOfIntegers.isIntegral_coe y

end index_multiplicativity

open scoped Classical in
open index_multiplicativity in
theorem index_multiplicativity_proof : index_multiplicativity := by
  intro F ι _ _ _ _ n M Φ T w G₁ G₂ G₃ hw hΦ h₁ h₂ h₃ hfin
  have m₁ : ∀ a, a ∈ G₁ ↔ a ∈ bounded_set_for_places M Φ T := fun a => by rw [← SetLike.mem_coe, h₁]
  have m₂ : ∀ a, a ∈ G₂ ↔ a ∈ bounded_set_for_places M Φ {w} := fun a => by rw [← SetLike.mem_coe, h₂]
  have m₃ : ∀ a, a ∈ G₃ ↔ a ∈ bounded_set_for_places M Φ (insert w T) := fun a => by
    rw [← SetLike.mem_coe, h₃]
  have h_w_mem_t : ∀ v ∈ T, v ≠ w := fun v boolean_component_weight h => hw (h ▸ boolean_component_weight)
  have continuous_within_at := hΦ w (Finset.mem_insert_self w T)
  have h_entry_le_one : ∀ v ∈ T, ∀ i l, v ((Φ v * M) i l) ≤ 1 := fun v boolean_component_weight =>
    hΦ v (Finset.mem_insert_of_mem boolean_component_weight)
  have hint : ∀ a ∈ integral_vectors_add_subgroup F n, ∀ (v : FinitePlace F) k, v (a k) ≤ 1 := fun a ha v k =>
    integral_implies_finite_place_le_one v (ha k)
  have hA₁ : integral_vectors_add_subgroup F n ≤ G₁ := fun a ha => (m₁ a).2
    ⟨fun v boolean_component_weight l => matrix_vec_mul_valuation_bound v _ a (h_entry_le_one v boolean_component_weight) (hint a ha v) l, fun v _ k => hint a ha v k⟩
  have hA₂ : integral_vectors_add_subgroup F n ≤ G₂ := fun a ha => (m₂ a).2
    ⟨fun v boolean_component_weight l => by
      rw [Finset.mem_singleton.1 boolean_component_weight]
      exact matrix_vec_mul_valuation_bound w _ a continuous_within_at (hint a ha w) l, fun v _ k => hint a ha v k⟩
  have h13 : G₁ ≤ G₃ := fun a ha => by
    obtain ⟨opaque_X_property_from_group_data, hout⟩ := (m₁ a).1 ha
    refine (m₃ a).2 ⟨fun v boolean_component_weight l => ?_, fun v boolean_component_weight k => hout v (fun h => boolean_component_weight
      (Finset.mem_insert_of_mem h)) k⟩
    rcases Finset.mem_insert.1 boolean_component_weight with rfl | boolean_component_weight
    · exact matrix_vec_mul_valuation_bound v _ a continuous_within_at (hout v hw) l
    · exact opaque_X_property_from_group_data v boolean_component_weight l
  have h23 : G₂ ≤ G₃ := fun a ha => by
    obtain ⟨opaque_X_property_from_group_data, hout⟩ := (m₂ a).1 ha
    refine (m₃ a).2 ⟨fun v boolean_component_weight l => ?_, fun v boolean_component_weight k => hout v (fun h => boolean_component_weight
      (Finset.mem_singleton.1 h ▸ Finset.mem_insert_self w T)) k⟩
    rcases Finset.mem_insert.1 boolean_component_weight with rfl | boolean_component_weight
    · exact opaque_X_property_from_group_data v (Finset.mem_singleton_self v) l
    · exact matrix_vec_mul_valuation_bound v _ a (h_entry_le_one v boolean_component_weight)
        (hout v fun h => h_w_mem_t v boolean_component_weight (Finset.mem_singleton.1 h)) l
  have hinf : G₂ ⊓ G₁ = integral_vectors_add_subgroup F n := by
    refine le_antisymm (fun a ha k => finite_place_bounded_implies_integral fun v => ?_) (le_inf hA₂ hA₁)
    obtain ⟨-, h_m2_bound⟩ := (m₂ a).1 ha.1
    obtain ⟨-, h_mem_2⟩ := (m₁ a).1 ha.2
    by_cases boolean_component_weight : v ∈ T
    · exact h_m2_bound v (fun h => h_w_mem_t v boolean_component_weight (Finset.mem_singleton.1 h)) k
    · exact h_mem_2 v boolean_component_weight k
  change (integral_vectors_add_subgroup F n).relIndex G₁ * (integral_vectors_add_subgroup F n).relIndex G₂ ≤
    (integral_vectors_add_subgroup F n).relIndex G₃
  have e₁ : (integral_vectors_add_subgroup F n).relIndex G₁ = G₂.relIndex (G₁ ⊔ G₂) := by
    rw [AddSubgroup.relIndex_sup_right, ← AddSubgroup.inf_relIndex_right G₂ G₁, hinf]
  calc (integral_vectors_add_subgroup F n).relIndex G₁ * (integral_vectors_add_subgroup F n).relIndex G₂
      = (integral_vectors_add_subgroup F n).relIndex (G₁ ⊔ G₂) := by
        rw [e₁, mul_comm, AddSubgroup.relIndex_mul_relIndex _ _ _ hA₂ le_sup_right]
    _ ≤ (integral_vectors_add_subgroup F n).relIndex G₃ :=
        AddSubgroup.relIndex_le_of_le_right (sup_le h13 h23) hfin

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma finite_place_integral_bound_witt_vector_valuation_filtration_3 (v : FinitePlace F) (r : 𝓞 F) :
    v (algebraMap (𝓞 F) F r) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal v) r

private lemma finite_place_unit_cancellation (v : FinitePlace F) {z : F} {s t : 𝓞 F}
    (hs : s ∉ (FinitePlace.maximalIdeal v).asIdeal)
    (h : z * algebraMap (𝓞 F) F s = algebraMap (𝓞 F) F t) : v z ≤ 1 := by
  have hs1 : v (algebraMap (𝓞 F) F s) = 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact (FinitePlace.norm_eq_one_iff_notMem (K := F) (v := FinitePlace.maximalIdeal v) s).2 hs
  have ht := finite_place_integral_bound_witt_vector_valuation_filtration_3 v t
  rwa [← h, map_mul, hs1, mul_one] at ht

private lemma ideal_prime_factorization (P : Ideal (𝓞 F)) [P.IsPrime] (hP : P ≠ ⊤) {m : 𝓞 F}
    (hm : m ≠ 0) : ∃ (e : ℕ) (I : Ideal (𝓞 F)), Ideal.span {m} = P ^ e * I ∧ ¬ I ≤ P := by
  have hex : ∃ n, m ∉ P ^ n := by
    by_contra h
    simp only [not_exists, not_not] at h
    have hmem : m ∈ ⨅ n, P ^ n := (Submodule.mem_iInf (fun n : ℕ => P ^ n)).2 h
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP] at hmem
    exact hm (Ideal.mem_bot.1 hmem)
  classical
  obtain ⟨e, he⟩ : ∃ e, Nat.find hex = e + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => Nat.find_spec hex ?_
    rw [h0, pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top (R := 𝓞 F)
  have mem_map_witness : m ∈ P ^ e := by
    have := Nat.find_min hex (show e < Nat.find hex by omega)
    simpa using this
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 mem_map_witness)
  refine ⟨e, I, hI, fun hle => Nat.find_spec hex ?_⟩
  rw [he, pow_succ]
  have hle' : Ideal.span {m} ≤ P ^ e * P := hI ▸ Ideal.mul_mono_right hle
  exact hle' (Ideal.mem_span_singleton_self m)

theorem weak_approximation_property_main : weak_approximation_property_witt_vector_valuation_filtration_3 := by
  intro F _ _ w x
  obtain ⟨y, m, hm0, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  have hm : m ≠ 0 := nonZeroDivisors.ne_zero hm0
  have isderm_implies_homogeneity : algebraMap (𝓞 F) F m ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).2 hm
  set divisibility_constraints_full := FinitePlace.maximalIdeal w with sup_tangent_det_pos
  have hmax : divisibility_constraints_full.asIdeal.IsMaximal := divisibility_constraints_full.isMaximal
  obtain ⟨e, I, hI, hIP⟩ := ideal_prime_factorization divisibility_constraints_full.asIdeal hmax.ne_top hm
  have hsup : I ⊔ divisibility_constraints_full.asIdeal = ⊤ :=
    hmax.out.2 _ (lt_of_le_not_ge le_sup_right fun h => hIP (le_sup_left.trans h))
  have a_sup_morphism_eq_top : I ⊔ divisibility_constraints_full.asIdeal ^ e = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hsup).pow_right)
  obtain ⟨c, hc, p, hp, hcp⟩ :=
    Submodule.mem_sup.1 (show (1 : 𝓞 F) ∈ I ⊔ divisibility_constraints_full.asIdeal ^ e by rw [a_sup_morphism_eq_top]; trivial)
  have hmul : ∀ q ∈ divisibility_constraints_full.asIdeal ^ e, ∀ i ∈ I, ∃ t, q * i = t * m := by
    intro q hq i hi
    have h_inv_ge_one : q * i ∈ Ideal.span {m} := hI ▸ Ideal.mul_mem_mul hq hi
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h_inv_ge_one
    exact ⟨t, ht.symm⟩
  refine ⟨algebraMap (𝓞 F) F c * (algebraMap (𝓞 F) F y / algebraMap (𝓞 F) F m), ?_, ?_⟩
  · obtain ⟨i, hi, perm_avoiding_bound⟩ := Set.not_subset.1 hIP
    obtain ⟨t, ht⟩ := hmul p hp i hi
    refine finite_place_unit_cancellation w (s := i) (t := t * y) perm_avoiding_bound ?_
    have hp' : algebraMap (𝓞 F) F p = 1 - algebraMap (𝓞 F) F c := by
      rw [eq_sub_iff_add_eq, ← map_add, add_comm, hcp, map_one]
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul, hp'] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'
  · intro v boolean_component_weight
    have hnle : ¬ divisibility_constraints_full.asIdeal ^ e ≤ (FinitePlace.maximalIdeal v).asIdeal := by
      intro hle
      have hle' := Ideal.IsPrime.le_of_pow_le hle
      have heq := hmax.eq_of_le (FinitePlace.maximalIdeal v).isPrime.ne_top hle'
      apply boolean_component_weight
      rw [← FinitePlace.maximalIdeal_inj, ← sup_tangent_det_pos]
      exact (HeightOneSpectrum.ext heq).symm
    obtain ⟨q, hq, hqv⟩ := Set.not_subset.1 hnle
    obtain ⟨t, ht⟩ := hmul q hq c hc
    refine finite_place_unit_cancellation v (s := q) (t := t * y) hqv ?_
    have ht' := congrArg (algebraMap (𝓞 F) F) ht
    simp only [map_mul] at ht'
    rw [map_mul]
    field_simp
    linear_combination (algebraMap (𝓞 F) F y) * ht'

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField IsDedekindDomain HeightOneSpectrum Matrix

namespace index_one_dim_formula

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_le_iff_valuation_le_finite_place_valuation_equiv (w : FinitePlace F) (x y : F) :
    w x ≤ w y ↔ w.maximalIdeal.valuation F x ≤ w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).le_iff_le

theorem finite_place_lt_iff_valuation_lt (w : FinitePlace F) (x y : F) :
    w x < w y ↔ w.maximalIdeal.valuation F x < w.maximalIdeal.valuation F y := by
  rw [← FinitePlace.norm_embedding_eq w x, ← FinitePlace.norm_embedding_eq w y,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono (one_lt_absNorm_nnreal _)).lt_iff_lt

theorem finite_place_le_one_iff_valuation_le_one_finite_place_valuation_equiv (w : FinitePlace F) (x : F) :
    w x ≤ 1 ↔ w.maximalIdeal.valuation F x ≤ 1 := by
  simpa using finite_place_le_iff_valuation_le_finite_place_valuation_equiv w x 1

theorem finite_place_one_le_iff_valuation_one_le (w : FinitePlace F) (x : F) :
    1 ≤ w x ↔ 1 ≤ w.maximalIdeal.valuation F x := by
  simpa using finite_place_le_iff_valuation_le_finite_place_valuation_equiv w 1 x

theorem finite_place_ring_element_le_one (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 :=
  (finite_place_le_one_iff_valuation_le_one_finite_place_valuation_equiv w _).2 (valuation_le_one (K := F) _ x)

theorem finite_place_ideal_membership_multiplicity (w : FinitePlace F) (x n : 𝓞 F) (hn : n ≠ 0) :
    w (x : F) ≤ w (n : F) ↔ x ∈ w.maximalIdeal.asIdeal ^
      multiplicity w.maximalIdeal.asIdeal (Ideal.span {n}) := by
  rw [finite_place_le_iff_valuation_le_finite_place_valuation_equiv]
  change w.maximalIdeal.valuation F (algebraMap (𝓞 F) F x) ≤
    w.maximalIdeal.valuation F (algebraMap (𝓞 F) F n) ↔ _
  rw [valuation_of_algebraMap, valuation_of_algebraMap,
    intValuation_eq_exp_neg_multiplicity _ hn, intValuation_le_pow_iff_mem]

theorem finite_place_unit_ball_membership (w : FinitePlace F) (a : Fin 1 → F) :
    a ∈ valuation_unit_ball_addsubgroup 1 w ↔ w (a 0) ≤ 1 := by
  change (∀ k, w (a k) ≤ 1) ↔ _
  simp [Fin.forall_fin_one]

theorem finite_place_scaled_unit_ball_membership (w : FinitePlace F) (d : F) (a : Fin 1 → F) :
    a ∈ valuation_ball_comap_matrix w !![d] ↔ w (d * a 0) ≤ 1 := by
  change (∀ k, w ((!![d] *ᵥ a) k) ≤ 1) ↔ _
  simp [Matrix.mulVec, dotProduct]

end index_one_dim_formula

open index_one_dim_formula in
theorem finite_places_index_one_dim : index_one_dim_formula := by
  intro F _ _ w d hd h_wd_eq
  set v := w.maximalIdeal
  have h_val_lt_one_4 : v.valuation F d ≤ 1 := (finite_place_le_one_iff_valuation_le_one_finite_place_valuation_equiv w d).1 h_wd_eq
  obtain ⟨n, ⟨s, hs⟩, hns⟩ := v.exists_primeCompl_mul_eq_of_integer d h_val_lt_one_4
  have hs1 : w (s : F) = 1 := by
    have h := (valuation_eq_one_iff_notMem (K := F) (v := v)).2 hs
    exact le_antisymm (finite_place_ring_element_le_one w s) ((finite_place_one_le_iff_valuation_one_le w _).2 h.ge)
  have hwn : w (n : F) = w d := by
    change w (algebraMap (𝓞 F) F n) = w d
    rw [← hns, map_mul]
    change w d * w (s : F) = w d
    rw [hs1, mul_one]
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    have : w ((0 : 𝓞 F) : F) = 0 := by simp
    rw [hwn] at this
    exact hd (by simpa using this)
  let g : 𝓞 F →+ valuation_ball_comap_matrix w !![d] :=
    { toFun := fun x => ⟨fun _ => (x : F) / d, by
        rw [finite_place_scaled_unit_ball_membership, mul_div_cancel₀ _ hd]
        exact finite_place_ring_element_le_one w x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp [add_div] }
  let H := (valuation_unit_ball_addsubgroup 1 w).addSubgroupOf (valuation_ball_comap_matrix w !![d])
  let Φ : 𝓞 F →+ valuation_ball_comap_matrix w !![d] ⧸ H := (QuotientAddGroup.mk' H).comp g
  have hsurj : Function.Surjective Φ := by
    intro q
    induction q using QuotientAddGroup.induction_on with | H a => ?_
    obtain ⟨x, hx⟩ := v.exists_valuation_sub_lt_of_integer (x := d * (a : Fin 1 → F) 0)
      ((finite_place_le_one_iff_valuation_le_one_finite_place_valuation_equiv w _).1 ((finite_place_scaled_unit_ball_membership w d a).1 a.2))
      (Units.mk0 (v.valuation F d) (by simpa using hd))
    refine ⟨x, ?_⟩
    change (QuotientAddGroup.mk (g x) : valuation_ball_comap_matrix w !![d] ⧸ H) = QuotientAddGroup.mk a
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf, finite_place_unit_ball_membership]
    have hlt : w ((x : F) - d * (a : Fin 1 → F) 0) < w d :=
      (finite_place_lt_iff_valuation_lt w _ _).2 (by simpa using hx)
    have finrank_pos_3 : 0 < w d := FinitePlace.pos_iff.2 hd
    have heq : -((x : F) / d) + (a : Fin 1 → F) 0 = (d * (a : Fin 1 → F) 0 - x) / d := by
      field_simp; ring
    change w (-((x : F) / d) + (a : Fin 1 → F) 0) ≤ 1
    rw [heq, map_div₀, div_le_one finrank_pos_3, map_sub_rev]
    exact hlt.le
  have existence_of_differentiable_determinant_function : Φ.ker = (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})).toAddSubgroup := by
    ext x
    rw [AddMonoidHom.mem_ker, Submodule.mem_toAddSubgroup, ← finite_place_ideal_membership_multiplicity w x n quadratic_form_real_part_nonnegativity, hwn]
    change (QuotientAddGroup.mk (g x) : valuation_ball_comap_matrix w !![d] ⧸ H) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, finite_place_unit_ball_membership]
    change w ((x : F) / d) ≤ 1 ↔ _
    rw [map_div₀, div_le_one (FinitePlace.pos_iff.2 hd)]
  have hidx : valuation_index_witt_vector_valuation_filtration_3 w !![d] =
      Ideal.absNorm (v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {n})) := by
    rw [valuation_index_witt_vector_valuation_filtration_3, AddSubgroup.index_eq_card,
      ← Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv, existence_of_differentiable_determinant_function,
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
    rfl
  rw [hidx, map_pow, Nat.cast_pow, ← hwn]
  exact eq_inv_of_mul_eq_one_right (FinitePlace.apply_mul_absNorm_pow_eq_one w quadratic_form_real_part_nonnegativity)

end bounded_height_framework.witt_vector_valuation_filtration

end

noncomputable section
namespace bounded_height_framework.witt_vector_valuation_filtration
open NumberField Matrix
open scoped Classical

namespace index_mul_integral_eq
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def valuation_ring_integral_ball_matrix_valuation (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def matrix_to_integral_ball (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (valuation_ring_integral_ball_matrix_valuation w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma integral_ball_map_matrix_roundtrip (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (valuation_ring_integral_ball_matrix_valuation w).subtype.mapMatrix (matrix_to_integral_ball w M hM) = M := by
  ext i k; rfl

lemma adjugate_entries_bounded (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← integral_ball_map_matrix_roundtrip w M hM, ← RingHom.map_adjugate]
  exact ((matrix_to_integral_ball w M hM).adjugate i k).2

lemma det_ne_zero_of_injective {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : is_integral_matrix w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma unit_matrix_inverse_bounded {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : is_integral_matrix w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact adjugate_entries_bounded w U hU.1 i k

lemma bounded_matrix_preserves_lattice {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ valuation_unit_ball_addsubgroup n w) :
    M *ᵥ y ∈ valuation_unit_ball_addsubgroup n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (valuation_ring_integral_ball_matrix_valuation w).sum_mem fun j _ => (valuation_ring_integral_ball_matrix_valuation w).mul_mem (hM i j) (hy j)

lemma unit_matrix_lattice_iff {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : is_integral_matrix w U) {y : Fin n → F} : U *ᵥ y ∈ valuation_unit_ball_addsubgroup n w ↔ y ∈ valuation_unit_ball_addsubgroup n w := by
  refine ⟨fun h => ?_, bounded_matrix_preserves_lattice hU.1⟩
  have := bounded_matrix_preserves_lattice (unit_matrix_inverse_bounded hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_ne_zero_of_injective hU)),
    one_mulVec] at this

end index_mul_integral_eq

open index_mul_integral_eq in
theorem main_theorem_14 : index_mul_integral_eq := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_injective hU)
  constructor
  · have hpre : valuation_ball_comap_matrix w (U * B) = valuation_ball_comap_matrix w B := by
      ext a
      simp only [valuation_ball_comap_matrix, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact unit_matrix_lattice_iff hU
    show (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w (U * B)) = (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : valuation_ball_comap_matrix w (B * U) = (valuation_ball_comap_matrix w B).comap f := by
      ext a
      simp [valuation_ball_comap_matrix, f, mulVec_mulVec]
    have hint : valuation_unit_ball_addsubgroup n w = (valuation_unit_ball_addsubgroup n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (unit_matrix_lattice_iff hU).symm
    show (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w (B * U)) = (valuation_unit_ball_addsubgroup n w).relIndex (valuation_ball_comap_matrix w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end bounded_height_framework.witt_vector_valuation_filtration

end
