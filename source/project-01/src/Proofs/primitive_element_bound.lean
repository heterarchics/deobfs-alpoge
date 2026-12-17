module
public import Proofs.cone_height_bounds

@[expose] public section

noncomputable section

namespace bounded_height_framework_2.gaussian_theta_transformations

open Module

open Polynomial IntermediateField in
lemma primitive_element_two_generators {F E : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [Algebra.IsSeparable F E] (α β : E) :
    ∃ c : ℕ, c ≤ (minpoly F α).natDegree * (minpoly F β).natDegree ∧
      F⟮α, β⟯ = F⟮α + (c : F) • β⟯ := by
  have hα := Algebra.IsSeparable.isIntegral F α
  have hβ := Algebra.IsSeparable.isIntegral F β
  let f := minpoly F α
  let g := minpoly F β
  let alg_map := algebraMap F E
  let alg_map_splitting := algebraMap E (SplittingField (g.map alg_map))
  let ϕ := alg_map_splitting.comp alg_map
  obtain ⟨c, hcle, hc⟩ : ∃ c : ℕ, c ≤ f.natDegree * g.natDegree ∧
      ∀ α' ∈ (f.map ϕ).roots, ∀ β' ∈ (g.map ϕ).roots,
        -(α' - alg_map_splitting α) / (β' - alg_map_splitting β) ≠ ϕ (c : F) := by
    classical
    let s := ((f.map ϕ).roots.bind fun α' => (g.map ϕ).roots.map
      fun β' => -(α' - alg_map_splitting α) / (β' - alg_map_splitting β)).toFinset
    let t := (Finset.range (f.natDegree * g.natDegree + 1)).image fun c : ℕ => ϕ (c : F)
    have hinj : Function.Injective fun c : ℕ => ϕ (c : F) :=
      ϕ.injective.comp Nat.cast_injective
    have hs : s.card ≤ f.natDegree * g.natDegree := by
      refine (Multiset.toFinset_card_le _).trans ?_
      rw [Multiset.card_bind]
      simp only [Function.comp_def, Multiset.card_map, Multiset.map_const', Multiset.sum_replicate,
        smul_eq_mul]
      calc (f.map ϕ).roots.card * (g.map ϕ).roots.card
          ≤ (f.map ϕ).natDegree * (g.map ϕ).natDegree :=
            Nat.mul_le_mul (card_roots' _) (card_roots' _)
        _ = _ := by rw [natDegree_map, natDegree_map]
    have ht : t.card = f.natDegree * g.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    obtain ⟨e, he, transcendence_linear_dependence_from_unique_derivation⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : s.card < t.card)
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    refine ⟨c, Nat.lt_succ_iff.mp (Finset.mem_range.mp hc), fun α' hα' β' hβ' h => transcendence_linear_dependence_from_unique_derivation ?_⟩
    simp only [s, Multiset.mem_toFinset, Multiset.mem_bind, Multiset.mem_map]
    exact ⟨α', hα', β', hβ', h⟩
  refine ⟨c, hcle, ?_⟩
  generalize (c : F) = c₀ at hc ⊢
  let γ := α + c₀ • β
  suffices h_beta_in_field : β ∈ F⟮γ⟯ by
    apply le_antisymm
    · rw [adjoin_le_iff]
      have alpha_in_adjoin : α ∈ F⟮γ⟯ := by
        rw [← add_sub_cancel_right α (c₀ • β)]
        exact F⟮γ⟯.sub_mem (mem_adjoin_simple_self F γ) (F⟮γ⟯.toSubalgebra.smul_mem h_beta_in_field c₀)
      rintro x (rfl | rfl) <;> assumption
    · rw [adjoin_simple_le_iff]
      have h_alpha_in_adjoin : α ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert α {β})
      have h_beta_in_adjoin : β ∈ F⟮α, β⟯ := subset_adjoin F {α, β} (Set.mem_insert_of_mem α rfl)
      exact F⟮α, β⟯.add_mem h_alpha_in_adjoin (F⟮α, β⟯.smul_mem h_beta_in_adjoin)
  classical
  let p := EuclideanDomain.gcd ((f.map (algebraMap F F⟮γ⟯)).comp
    (C (AdjoinSimple.gen F γ) - (C ↑c₀ : F⟮γ⟯[X]) * X)) (g.map (algebraMap F F⟮γ⟯))
  let h := EuclideanDomain.gcd ((f.map alg_map).comp (C γ - C (alg_map c₀) * X)) (g.map alg_map)
  have h_map_ne_zero_9 : g.map alg_map ≠ 0 := map_ne_zero (minpoly.ne_zero hβ)
  have h_ne_zero : h ≠ 0 :=
    mt EuclideanDomain.gcd_eq_zero_iff.mp (not_and.mpr fun _ => h_map_ne_zero_9)
  suffices h_p_map_eq : p.map (algebraMap F⟮γ⟯ E) = C h.leadingCoeff * (X - C β) by
    have eq_ratio_2 : β = algebraMap F⟮γ⟯ E (-p.coeff 0 / p.coeff 1) := by
      simp [map_div₀, map_neg, ← coeff_map, ← coeff_map, h_p_map_eq,
        mul_sub, coeff_C, mul_div_cancel_left₀ β (mt leadingCoeff_eq_zero.mp h_ne_zero)]
    rw [eq_ratio_2]
    exact Subtype.mem (-p.coeff 0 / p.coeff 1)
  have h_sep : h.Separable := separable_gcd_right _ (.map (Algebra.IsSeparable.isSeparable F β))
  have h_root : h.eval β = 0 := by
    apply eval_gcd_eq_zero
    · rw [eval_comp, eval_sub, eval_mul, eval_C, eval_C, eval_X, eval_map_algebraMap, ←
        Algebra.smul_def, add_sub_cancel_right, minpoly.aeval]
    · rw [eval_map_algebraMap, minpoly.aeval]
  have h_splits : Splits (h.map alg_map_splitting) := by
    rw [← Polynomial.gcd_map]
    exact (SplittingField.splits _).of_dvd (map_ne_zero h_map_ne_zero_9)
      (EuclideanDomain.gcd_dvd_right _ _)
  have h_roots : ∀ x ∈ (h.map alg_map_splitting).roots, x = alg_map_splitting β := by
    intro x hx
    rw [mem_roots_map h_ne_zero] at hx
    specialize hc (alg_map_splitting γ - alg_map_splitting (alg_map c₀) * x) (by
      have h_root_left := root_left_of_root_gcd hx
      rw [eval₂_comp, eval₂_sub, eval₂_mul, eval₂_C, eval₂_C, eval₂_X, eval₂_map] at h_root_left
      exact (mem_roots_map (minpoly.ne_zero hα)).mpr h_root_left)
    specialize hc x (by
      rw [mem_roots_map (minpoly.ne_zero hβ), ← eval₂_map]
      exact root_right_of_root_gcd hx)
    by_contra a
    apply hc
    apply (div_eq_iff (sub_ne_zero.mpr a)).mpr
    simp only [γ, Algebra.smul_def, map_add, map_mul, RingHom.comp_apply, ϕ]
    ring
  rw [← eq_X_sub_C_of_separable_of_root_eq h_sep h_root h_splits h_roots]
  trans EuclideanDomain.gcd (?_ : E[X]) (?_ : E[X])
  · dsimp only [γ]
    convert! (gcd_map (algebraMap F⟮γ⟯ E)).symm
  · simp only [map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
      map_C, AdjoinSimple.algebraMap_gen, Polynomial.map_mul, map_X]
    congr

lemma single_generator_finite_dim {F E : Type*} [Field F] [CharZero F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {r : ℕ} (hr : Module.finrank F E ≤ r) {ι : Type*}
    [DecidableEq ι] (z : ι → E) (S : Finset ι) :
    ∃ c : ι → ℕ, (∀ j, c j ≤ r * r) ∧ (∀ j ∉ S, c j = 0) ∧
      IntermediateField.adjoin F {∑ j ∈ S, (c j : E) * z j} =
        IntermediateField.adjoin F (z '' S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨c, h_basis_ext, hc0, hc⟩ := ih
    set γ := ∑ j ∈ S, (c j : E) * z j with hγ
    obtain ⟨c', h_ext_result, hc'⟩ := primitive_element_two_generators (F := F) γ (z a)
    refine ⟨Function.update c a c', ?_, ?_, ?_⟩
    · intro j
      rcases eq_or_ne j a with rfl | h
      · rw [Function.update_self]
        exact h_ext_result.trans (Nat.mul_le_mul ((minpoly.natDegree_le _).trans hr)
          ((minpoly.natDegree_le _).trans hr))
      · rw [Function.update_of_ne h]
        exact h_basis_ext j
    · intro j hj
      have h_val_lt_one_2 : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne h_val_lt_one_2]
      exact hc0 j fun h => hj (Finset.mem_insert_of_mem h)
    · rw [Finset.sum_insert ha, Function.update_self,
        Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj ha)],
        ← hγ, add_comm, show ((c' : E) * z a) = (c' : F) • z a by
          rw [Algebra.smul_def, map_natCast], ← hc', Finset.coe_insert, Set.image_insert_eq]
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · have hxS : γ ∈ IntermediateField.adjoin F (z '' S) := by
            rw [← hc]
            exact IntermediateField.mem_adjoin_simple_self F γ
          exact IntermediateField.adjoin.mono F _ _ (Set.subset_insert _ _) hxS
        · exact IntermediateField.subset_adjoin F _ (Set.mem_insert _ _)
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rcases hx with rfl | hx
        · exact IntermediateField.subset_adjoin F _ (by simp)
        · have h_sep_property : x ∈ IntermediateField.adjoin F {γ} := by
            rw [hc]
            exact IntermediateField.subset_adjoin F _ hx
          exact IntermediateField.adjoin.mono F _ _ (by simp) h_sep_property

lemma uniform_single_generator_bound (r : ℕ) : ∃ N : ℕ,
    ∀ (L L' : Type) [Field L] [CharZero L] [Field L'] [Algebra L L'] [FiniteDimensional L L'],
      finrank L L' ≤ r → ∀ (ι : Type) [Fintype ι] (z : ι → L'),
        IntermediateField.adjoin L (Set.range z) = ⊤ →
        ∃ c : ι → ℕ, (∀ j, c j ≤ N) ∧ IntermediateField.adjoin L {∑ j, (c j : L') * z j} = ⊤ := by
  refine ⟨r * r, fun L L' _ _ _ _ _ hr ι _ z hz => ?_⟩
  classical
  obtain ⟨c, h_basis_ext, -, hc⟩ := single_generator_finite_dim hr z Finset.univ
  refine ⟨c, h_basis_ext, ?_⟩
  rw [hc, Finset.coe_univ, Set.image_univ, hz]

end bounded_height_framework_2.gaussian_theta_transformations
