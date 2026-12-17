module

public import Proofs.integral_lift_descent_bounds

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
namespace fraction_ring_and_places

open IntermediateField bounded_height_framework.V TensorProduct

section Injective

variable {k S M : Type} [Field k] [CommRing S] [Algebra k S] [Field M] [Algebra k M]

private lemma linear_indep_preserved_under_alg_hom {β : Type} (b : Module.Basis β k S) (y : S →ₐ[k] M)
    (E : IntermediateField k M)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    LinearIndependent E (y ∘ b) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let φ := (Fintype.equivFin s).symm
  have h := hy _ (b ∘ Subtype.val ∘ φ)
    (b.linearIndependent.comp _ (Subtype.val_injective.comp φ.injective))
  exact (linearIndependent_equiv φ).mp h

private theorem tensor_product_map_injective_fraction_ring_and_places {R : Type} [CommRing R] [Algebra k R] (θ : R →ₐ[k] M)
    (hθ : Function.Injective θ) (y : S →ₐ[k] M) (E : IntermediateField k M) (hE : ∀ r, θ r ∈ E)
    (hy : ∀ (n : ℕ) (f : Fin n → S), LinearIndependent k f → LinearIndependent E (y ∘ f)) :
    Function.Injective (Algebra.TensorProduct.productMap θ y) := by
  let b := Module.Free.chooseBasis k S
  let B := Algebra.TensorProduct.basis R b
  have hb := linear_indep_preserved_under_alg_hom b y E hy
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hsum : t = ∑ β ∈ (B.repr t).support, B.repr t β • B β := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rfl
  have himage : Algebra.TensorProduct.productMap θ y t =
      ∑ β ∈ (B.repr t).support, (⟨θ (B.repr t β), hE _⟩ : E) • (y ∘ b) β := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def]
    rfl
  have house_zero_eq_zero_house_function_and_theta_polynomials := linearIndependent_iff'.mp hb _ (fun β => (⟨θ (B.repr t β), hE _⟩ : E))
    (himage ▸ ht)
  have h_divisibility_3 : B.repr t = 0 := by
    ext β
    by_cases hβ : β ∈ (B.repr t).support
    · have := congrArg Subtype.val (house_zero_eq_zero_house_function_and_theta_polynomials β hβ)
      exact hθ (by simpa using this)
    · simpa using hβ
  simpa using h_divisibility_3

end Injective

section height_one_localization_lift

variable {F L : Type} [Field F] [Field L] [Algebra F L] (R : Subalgebra F L) (ev : R →ₐ[F] F)

private def stalk_subring_function_field : Subring L where
  carrier := {a | ∃ r s : R, ev s ≠ 0 ∧ a * s = r}
  mul_mem' := by
    rintro a b ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * r', s * s', by simp [hs, hs'], ?_⟩
    simp only [MulMemClass.coe_mul]
    rw [← h, ← h']
    ring
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨r, s, hs, h⟩ ⟨r', s', hs', h'⟩
    refine ⟨r * s' + r' * s, s * s', by simp [hs, hs'], ?_⟩
    simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
    rw [← h, ← h']
    ring
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro a ⟨r, s, hs, h⟩
    refine ⟨-r, s, hs, ?_⟩
    simp only [NegMemClass.coe_neg]
    rw [← h]
    ring

private theorem mem_fraction_ring_iff {a : L} :
    a ∈ stalk_subring_function_field R ev ↔ ∃ r s : R, ev s ≠ 0 ∧ a * s = r := Iff.rfl

open Classical in
private def fraction_ring_eval (a : L) : F :=
  if h : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 then ev h.choose.1 / ev h.choose.2 else 0

private theorem fraction_ring_eval_eq_div {a : L} {r s : R} (hs : ev s ≠ 0) (h : a * s = r) :
    fraction_ring_eval R ev a = ev r / ev s := by
  have hx : ∃ p : R × R, ev p.2 ≠ 0 ∧ a * p.2 = p.1 := ⟨(r, s), hs, h⟩
  rw [fraction_ring_eval, dite_eq_left hx]
  obtain ⟨hp, hp'⟩ := hx.choose_spec
  have hrs : hx.choose.1 * s = r * hx.choose.2 := Subtype.ext (by
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, ← hp', ← h]
    ring)
  rw [div_eq_div_iff hp hs, ← map_mul, ← map_mul, hrs]

private theorem coe_mem_fraction_ring (r : R) : (r : L) ∈ stalk_subring_function_field R ev :=
  (mem_fraction_ring_iff R ev).2 ⟨r, 1, by simp, by simp⟩

private theorem fraction_ring_eval_coe (r : R) : fraction_ring_eval R ev r = ev r := by
  rw [fraction_ring_eval_eq_div R ev (r := r) (s := 1) (by simp) (by simp), map_one, div_one]

private def fraction_ring_ring_hom : stalk_subring_function_field R ev →+* F where
  toFun a := fraction_ring_eval R ev a.1
  map_one' := by
    change fraction_ring_eval R ev 1 = 1
    rw [fraction_ring_eval_eq_div R ev (r := 1) (s := 1) (by simp) (by simp), map_one, div_one]
  map_mul' a b := by
    change fraction_ring_eval R ev (a.1 * b.1) = fraction_ring_eval R ev a.1 * fraction_ring_eval R ev b.1
    obtain ⟨r, s, hs, h⟩ := (mem_fraction_ring_iff R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (mem_fraction_ring_iff R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : a.1 * b.1 * ((s * s' : R) : L) = ((r * r' : R) : L) := by
      simp only [MulMemClass.coe_mul]
      rw [← h, ← h']
      ring
    rw [fraction_ring_eval_eq_div R ev hss hab, fraction_ring_eval_eq_div R ev hs h, fraction_ring_eval_eq_div R ev hs' h',
      map_mul, map_mul,
      mul_div_mul_comm]
  map_zero' := by
    change fraction_ring_eval R ev 0 = 0
    rw [fraction_ring_eval_eq_div R ev (r := 0) (s := 1) (by simp) (by simp), map_zero, zero_div]
  map_add' a b := by
    change fraction_ring_eval R ev (a.1 + b.1) = fraction_ring_eval R ev a.1 + fraction_ring_eval R ev b.1
    obtain ⟨r, s, hs, h⟩ := (mem_fraction_ring_iff R ev).1 a.2
    obtain ⟨r', s', hs', h'⟩ := (mem_fraction_ring_iff R ev).1 b.2
    have hss : ev (s * s') ≠ 0 := by simp [hs, hs']
    have hab : (a.1 + b.1) * ((s * s' : R) : L) = ((r * s' + r' * s : R) : L) := by
      simp only [MulMemClass.coe_mul, AddMemClass.coe_add]
      rw [← h, ← h']
      ring
    rw [fraction_ring_eval_eq_div R ev hss hab, fraction_ring_eval_eq_div R ev hs h, fraction_ring_eval_eq_div R ev hs' h',
      map_add, map_mul,
      map_mul, map_mul, div_add_div _ _ hs hs']
    ring

private theorem basic_pair_val_eq_real {a : L} (ha : a ∈ stalk_subring_function_field R ev) :
    (⟨stalk_subring_function_field R ev, fraction_ring_ring_hom R ev⟩ : valuation_data_diophantine_approximation_framework_2 L F).val a = fraction_ring_eval R ev a := by
  rw [valuation_data_diophantine_approximation_framework_2.val, dite_eq_left ha]
  rfl

end height_one_localization_lift

section Points

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {D : Derivation F K K}
  {ι : Type} [DecidableEq ι] (P : derivation_extension_data D ι) (O : ι → upper_range_set F K)

private def local_subalgebra (Q : upper_range_set F K) : Subalgebra F K :=
  { (Q.1 : ValuationSubring K).toSubring with algebraMap_mem' := Q.2.1 }

private def valuation_subalgebra_alg_hom (Q : upper_range_set F K) (φ : Q.1 →+* F) (hφ : ∀ f, φ f = valuation_apply_x Q f)
    (hc : ∀ c : F, valuation_apply_x Q (algebraMap F K c) = c) : local_subalgebra Q →ₐ[F] F where
  toFun f := φ ⟨f.1, f.2⟩
  map_one' := φ.map_one
  map_mul' _ _ := φ.map_mul _ _
  map_zero' := φ.map_zero
  map_add' _ _ := φ.map_add _ _
  commutes' c := (hφ _).trans (hc c)

private def place_at_index (j : ι) : local_subalgebra (O j) →ₐ[F] P.L := (P.x j).comp (local_subalgebra (O j)).val

private def adjoin_places (S : Set ι) : Subalgebra F P.L :=
  Algebra.adjoin F (⋃ j ∈ S, Set.range (place_at_index P O j))

omit [NumberField F] in
private theorem place_mem_adjoin_places {S : Set ι} {j : ι} (hj : j ∈ S) (f : local_subalgebra (O j)) :
    place_at_index P O j f ∈ adjoin_places P O S :=
  Algebra.subset_adjoin (Set.mem_biUnion hj ⟨f, rfl⟩)

omit [NumberField F] in
private theorem adjoin_places_le_valuation {S T : Set ι} (h : S ⊆ T) :
    adjoin_places P O S ≤ (P.sub_2 T).toSubalgebra := by
  refine Algebra.adjoin_le ?_
  simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
  intro j hj f
  exact subset_adjoin F _ (Set.mem_biUnion (h hj) ⟨f.1, rfl⟩)

omit [NumberField F] in
private theorem linear_independent_places (i : ι) (n : ℕ) (f : Fin n → local_subalgebra (O i))
    (hf : LinearIndependent F f) : LinearIndependent (P.sub_2 {i}ᶜ) (place_at_index P O i ∘ f) :=
  P.independent i n (Subtype.val ∘ f) (hf.map' (local_subalgebra (O i)).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective))

omit [NumberField F] in
private theorem exists_alg_hom_extending_places (e : ∀ j, local_subalgebra (O j) →ₐ[F] F) (S : Finset ι) :
    ∃ ev : adjoin_places P O (S : Set ι) →ₐ[F] F,
      ∀ j (hj : j ∈ (S : Set ι)) f, ev ⟨place_at_index P O j f, place_mem_adjoin_places P O hj f⟩ = e j f := by
  induction S using Finset.induction_on with
  | empty =>
    have h : adjoin_places P O ((∅ : Finset ι) : Set ι) = ⊥ := by simp [adjoin_places]
    exact ⟨(Algebra.botEquiv F P.L).toAlgHom.comp (Subalgebra.equivOfEq _ _ h).toAlgHom,
      fun j hj => by simp at hj⟩
  | insert i S hi ih =>
    obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := ih
    have hS : (S : Set ι) ⊆ {i}ᶜ := fun j hj h =>
      hi (by rw [Set.mem_singleton_iff.mp h] at hj; exact hj)
    let μ := Algebra.TensorProduct.productMap (adjoin_places P O (S : Set ι)).val (place_at_index P O i)
    have hμ : Function.Injective μ := tensor_product_map_injective_fraction_ring_and_places _ Subtype.val_injective (place_at_index P O i)
      (P.sub_2 {i}ᶜ) (fun r => adjoin_places_le_valuation P O hS r.2) (linear_independent_places P O i)
    have hrange : μ.range = adjoin_places P O (insert i S : Finset ι) := by
      rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val]
      unfold adjoin_places
      rw [Finset.coe_insert, Set.biUnion_insert, Algebra.adjoin_union, ← AlgHom.coe_range,
        Algebra.adjoin_eq, sup_comm]
    let E := (Subalgebra.equivOfEq _ _ hrange.symm).trans (AlgEquiv.ofInjective μ hμ).symm
    have hE : ∀ (r : adjoin_places P O ((insert i S : Finset ι) : Set ι)) t, μ t = r → E r = t :=
      fun r t h => hμ (by
        rw [h]
        change ((AlgEquiv.ofInjective μ hμ) ((AlgEquiv.ofInjective μ hμ).symm _) : P.L) = _
        rw [AlgEquiv.apply_symm_apply]
        rfl)
    refine ⟨(Algebra.TensorProduct.productMap ev (e i)).comp E.toAlgHom, fun j hj f => ?_⟩
    change Algebra.TensorProduct.productMap ev (e i) (E _) = _
    rw [Finset.coe_insert, Set.mem_insert_iff] at hj
    rcases hj with rfl | hj
    · rw [hE _ (1 ⊗ₜ f) (by simp [μ])]
      simp
    · rw [hE _ (⟨place_at_index P O j f, place_mem_adjoin_places P O hj f⟩ ⊗ₜ 1) (by simp [μ])]
      simp [homogeneous_form_eval_diophantine_approximation_main_2 j hj f]

omit [NumberField F] in
private theorem pd_preserves_subalgebra (hD : ∀ i, ∀ f ∈ (O i).1, D f ∈ (O i).1) (S : Set ι) (i : ι) {a : P.L}
    (ha : a ∈ adjoin_places P O S) : P.pd i a ∈ adjoin_places P O S := by
  unfold adjoin_places at ha ⊢
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    simp only [Set.mem_iUnion, Set.mem_range] at ha
    obtain ⟨j, hj, f, rfl⟩ := ha
    change P.pd i (P.x j f.1) ∈ _
    rw [P.pd_diagonal]
    split_ifs with h
    · subst h
      exact place_mem_adjoin_places P O hj ⟨D f.1, hD i f.1 f.2⟩
    · exact zero_mem _
  | algebraMap c =>
    rw [Derivation.map_algebraMap]
    exact zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | mul a b ha' hb' ha hb =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha' hb) (mul_mem hb' ha)

end Points

end fraction_ring_and_places

open fraction_ring_and_places bounded_height_framework.V in
theorem integral_closure_invertibility_implies_subring_existence : invertibility_implies_opaque := by
  intro h_approximation F K _ _ _ _ D ι _ _ P O hD
  choose φ hφ hc _ using fun i => (h_approximation F K).1 (O i)
  obtain ⟨ev, homogeneous_form_eval_diophantine_approximation_main_2⟩ := exists_alg_hom_extending_places P O (fun i => valuation_subalgebra_alg_hom (O i) (φ i) (hφ i) (hc i)) Finset.univ
  have hmem : ∀ i, ∀ f ∈ (O i).1, P.x i f ∈ adjoin_places P O ((Finset.univ : Finset ι) : Set ι) :=
    fun i f hf => place_mem_adjoin_places P O (S := ((Finset.univ : Finset ι) : Set ι)) (by simp) ⟨f, hf⟩
  refine ⟨⟨stalk_subring_function_field _ ev, fraction_ring_ring_hom _ ev⟩, ⟨fun i f hf => ?_, fun c => ?_, fun i a ha => ?_,
    fun a ha boolean_component_weight => ?_⟩⟩
  · have hA := coe_mem_fraction_ring _ ev ⟨_, hmem i f hf⟩
    refine ⟨hA, ?_⟩
    rw [basic_pair_val_eq_real _ ev hA, fraction_ring_eval_coe]
    exact (homogeneous_form_eval_diophantine_approximation_main_2 i (by simp) ⟨f, hf⟩).trans (hφ i ⟨f, hf⟩)
  · have hA := coe_mem_fraction_ring _ ev (algebraMap F _ c)
    refine ⟨hA, ?_⟩
    exact (basic_pair_val_eq_real _ ev hA).trans ((fraction_ring_eval_coe _ ev _).trans (AlgHom.commutes ev c))
  · obtain ⟨r, s, hs, h⟩ := (mem_fraction_ring_iff _ ev).1 ha
    have h1 := congrArg (P.pd i) h
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    refine (mem_fraction_ring_iff _ ev).2 ⟨⟨P.pd i r, pd_preserves_subalgebra P O hD _ i r.2⟩ * s -
      r * ⟨P.pd i s, pd_preserves_subalgebra P O hD _ i s.2⟩, s * s, by simp [hs], ?_⟩
    simp only [MulMemClass.coe_mul, AddSubgroupClass.coe_sub]
    rw [← h1, ← h]
    ring
  · obtain ⟨r, s, hs, h⟩ := (mem_fraction_ring_iff _ ev).1 ha
    rw [basic_pair_val_eq_real _ ev ha, fraction_ring_eval_eq_div _ ev hs h] at boolean_component_weight
    have hr : ev r ≠ 0 := fun h0 => boolean_component_weight (by rw [h0, zero_div])
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [zero_mul] at h
      exact hr (by rw [show r = 0 from Subtype.ext h.symm, map_zero])
    refine (mem_fraction_ring_iff _ ev).2 ⟨s, r, hr, ?_⟩
    rw [← h, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

end valuation_height_bounds_4.heights_valuations_kahler
