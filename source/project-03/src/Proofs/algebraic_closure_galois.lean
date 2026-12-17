import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

namespace integrality_implies_character_bound

variable {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

omit [Fact p.Prime] in
theorem char_p_of_algebraic_closure : CharP (integral_span k) p :=
  charP_of_injective_algebraMap (algebraMap k (integral_span k)).injective p

theorem algebraic_element_in_integral_closure_algebraic_closure_characteristic_and_galois (u : integral_span k) {x : integral_span k} (hx : IsAlgebraic k x) :
    x ∈ padic_integral_closure u :=
  hx.isIntegral.tower_top

theorem galois_action_fixes_algebraic_elements {s : Set (integral_span k)} (σ : galois_group_fixing_set s) {x : integral_span k}
    (hx : IsAlgebraic k x) : σ.1 x = x := by
  have h : σ.1 ∈ fixingSubgroup (integral_span k ≃ₐ[k] integral_span k)
      (insert (block_to_move k) s ∪ {x | IsAlgebraic k x}) := σ.2
  have := (mem_fixingSubgroup_iff _).mp h x (Or.inr hx)
  rwa [AlgEquiv.smul_def] at this

theorem plus_two_bounded_by_l (card_le_pow_self : valuation_aeval_commutes) (energy_functional : character_lifting_existence) {s : Set (integral_span k)}
    (v : Finset (integral_span k))
    (boolean_component_weight : ∀ y ∈ padic_integral_closure (block_to_move k), ∀ y' ∈ padic_integral_closure (block_to_move k)⁻¹,
      (∀ σ ∈ galois_group_fixing_set s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ padic_integral_closure (block_to_move k),
        ∃ a' ∈ padic_integral_closure (block_to_move k)⁻¹, (∀ σ ∈ galois_group_fixing_set s, σ a = a) ∧
          (y - y') ^ p ^ i - a - a' ∈
            Submodule.span (algebraicClosure k (integral_span k)) (v : Set (integral_span k)))
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (χ : ι → (galois_group_fixing_set s →* Multiplicative (ZMod p)))
    (hχ : ∀ j, ramification_character_condition (χ j)) (τ : ι → galois_group_fixing_set s)
    (hτ : ∀ i j, (χ j (τ i)).toAdd = if i = j then 1 else 0) :
    Fintype.card ι ≤ v.card := by
  have := char_p_of_algebraic_closure (k := k) (p := p)
  choose y hy h_map_ne_zero using fun j => energy_functional k p s (χ j) (block_to_move k) (Or.inl rfl) (hχ j)
  choose y' hy' hy_eq_2 using fun j => energy_functional k p s (χ j) (block_to_move k)⁻¹ (Or.inr rfl) (hχ j)
  have hfix : ∀ j, ∀ σ ∈ galois_group_fixing_set s, σ (y j - y' j) = y j - y' j := by
    intro j σ hσ
    have h1 := h_map_ne_zero j ⟨σ, hσ⟩
    have h2 := hy_eq_2 j ⟨σ, hσ⟩
    dsimp only at h1 h2
    rw [map_sub]
    linear_combination h1 - h2
  choose i a ha a' ha' h_mem_a_3 hw using fun j => boolean_component_weight (y j) (hy j) (y' j) (hy' j) (hfix j)
  by_contra h_finite_family
  have hlt := not_le.mp h_finite_family
  have hnot : ¬ LinearIndependent (algebraicClosure k (integral_span k))
      (fun j => (⟨_, hw j⟩ : Submodule.span (algebraicClosure k (integral_span k))
        (v : Set (integral_span k)))) := by
    intro hli
    have h1 := hli.fintype_card_le_finrank
    have h2 := finrank_span_finset_le_card (R := algebraicClosure k (integral_span k)) v
    exact absurd (h1.trans h2) (not_le.mpr hlt)
  obtain ⟨g, hg, ring_int_embedding, hj0⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hg' : ∑ j, (g j : integral_span k) * ((y j - y' j) ^ p ^ i j - a j - a' j) = 0 := by
    have := congrArg Subtype.val hg
    simpa [Submodule.coe_sum, Algebra.smul_def] using this
  set c := ∑ j, (g j : integral_span k) * (y j ^ p ^ i j - a j) with hc
  have hc' : c = ∑ j, (g j : integral_span k) * (y' j ^ p ^ i j + a' j) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hg']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sub_pow_char_pow]
    ring
  have h_is_algebraic : ∀ j, IsAlgebraic k (g j : integral_span k) := fun j => mem_algebraicClosure_iff.mp (g j).2
  have hermitian_matrix_eq : c ∈ padic_integral_closure (block_to_move k) :=
    Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ (algebraic_element_in_integral_closure_algebraic_closure_characteristic_and_galois _ (h_is_algebraic j))
      (Subalgebra.sub_mem _ (Subalgebra.pow_mem _ (hy j) _) (ha j))
  have h_nonvanishing_8 : c ∈ padic_integral_closure (block_to_move k)⁻¹ := by
    rw [hc']
    exact Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _
      (algebraic_element_in_integral_closure_algebraic_closure_characteristic_and_galois _ (h_is_algebraic j))
      (Subalgebra.add_mem _ (Subalgebra.pow_mem _ (hy' j) _) (ha' j))
  have h_derivation_in := galois_action_fixes_algebraic_elements (τ ring_int_embedding) (card_le_pow_self k c hermitian_matrix_eq h_nonvanishing_8)
  have reduce_polynomial_identity_to_S : ∀ j, (τ ring_int_embedding).1 (y j) = y j + if ring_int_embedding = j then 1 else 0 := by
    intro j
    have h := h_map_ne_zero j (τ ring_int_embedding)
    rw [hτ] at h
    split_ifs at h ⊢ with hj
    · simp only [ZMod.val_one, Nat.cast_one] at h
      linear_combination h
    · simp only [ZMod.val_zero, Nat.cast_zero] at h
      linear_combination h
  have e : ∀ j, (τ ring_int_embedding).1 ((g j : integral_span k) * (y j ^ p ^ i j - a j)) =
      (g j : integral_span k) * (y j ^ p ^ i j - a j) + if ring_int_embedding = j then (g j : integral_span k) else 0 := by
    intro j
    rw [map_mul, map_sub, map_pow, reduce_polynomial_identity_to_S, galois_action_fixes_algebraic_elements (τ ring_int_embedding) (h_is_algebraic j), h_mem_a_3 j _ (τ ring_int_embedding).2,
      add_pow_char_pow]
    split_ifs <;> simp [zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
    ring
  have homogeneous_component_preserved_under_move : (τ ring_int_embedding).1 c = c + (g ring_int_embedding : integral_span k) := by
    rw [hc, map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib,
      Finset.sum_ite_eq]
    simp
  have h0 : (g ring_int_embedding : integral_span k) = 0 := by
    have := homogeneous_component_preserved_under_move.symm.trans h_derivation_in
    simpa using this
  exact hj0 (by simpa using h0)

end integrality_implies_character_bound

open integrality_implies_character_bound in
theorem integrality_implies_character_bound : implication_integrality_to_character_bound := by
  intro card_le_pow_self energy_functional h_tot k _ p _ _ s hs
  obtain ⟨v, boolean_component_weight⟩ := h_tot k p s hs
  refine ⟨p ^ v.card, fun M _ χ hp hχ => ?_⟩
  classical
  let H := χ.range
  have exp_nilpotent_intertiner : ∀ x : Additive H, p • x = 0 := by
    intro x
    obtain ⟨σ, hσ⟩ := MonoidHom.mem_range.mp (Additive.toMul x).2
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [toMul_nsmul, toMul_zero, SubgroupClass.coe_pow, OneMemClass.coe_one, ← hσ, hp σ]
  let _ : Module (ZMod p) (Additive H) := AddCommGroup.zmodModule exp_nilpotent_intertiner
  have hind : ∀ t : Finset (Additive H),
      (LinearIndependent (ZMod p) fun i : t => (i : Additive H)) → t.card ≤ v.card := by
    intro t ht
    have ht' : LinearIndepOn (ZMod p) id (t : Set (Additive H)) := ht
    have hsub := ht'.subset_extend (Set.subset_univ _)
    let e : t → ↥(ht'.extend (Set.subset_univ _)) := fun x => ⟨x.1, hsub x.2⟩
    let ψ : t → (galois_group_fixing_set s →* Multiplicative (ZMod p)) := fun x =>
      (AddMonoidHom.toMultiplicativeRight
        ((Module.Basis.extend ht').coord (e x)).toAddMonoidHom).comp χ.rangeRestrict
    choose τ hτ using fun x : t => χ.rangeRestrict_surjective (Additive.toMul x.1)
    have key := plus_two_bounded_by_l card_le_pow_self energy_functional v boolean_component_weight ψ ?_ τ ?_
    · simpa using key
    · intro x
      obtain ⟨⟨s', hs', h1⟩, h2⟩ := hχ
      refine ⟨⟨s', hs', fun σ hσ => ?_⟩, fun σ O hO hc => ?_⟩
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h1 σ hσ)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
      · have h : χ.rangeRestrict σ = 1 := Subtype.ext (by simpa using h2 σ O hO hc)
        simp only [ψ, MonoidHom.comp_apply, h, map_one]
    · intro x y
      simp only [ψ, MonoidHom.comp_apply, AddMonoidHom.toMultiplicativeRight_apply_apply,
        toAdd_ofAdd, LinearMap.toAddMonoidHom_coe, hτ x]
      have hb := Module.Basis.extend_apply_self ht' (e x)
      rw [show Additive.ofMul (Additive.toMul x.1) = ((e x : _) : Additive H) from rfl, ← hb,
        Module.Basis.coord_apply, Module.Basis.repr_self_apply]
      by_cases hxy : x = y
      · subst hxy
        simp
      · have kernel_nonzero : e x ≠ e y := by
          intro h
          have h2 := congrArg Subtype.val h
          exact hxy (Subtype.ext h2)
        simp [hxy, kernel_nonzero]
  have hrank := rank_le hind
  have hlt : Module.rank (ZMod p) (Additive H) < Cardinal.aleph0 :=
    lt_of_le_of_lt hrank (Cardinal.natCast_lt_aleph0)
  have hmf : Module.Finite (ZMod p) (Additive H) :=
    (@Module.rank_lt_aleph0_iff (ZMod p) (Additive H) _ _ _ (Module.Free.of_divisionRing _ _)
      _).mp hlt
  have hfr := Module.finrank_le_of_rank_le hrank
  have hcard := @Module.natCard_eq_pow_finrank (ZMod p) (Additive H) _ _ _ hmf
  have : Finite (Additive H) := @Module.finite_of_finite (ZMod p) (Additive H) _ _ _ _ hmf
  have : Finite H := (inferInstance : Finite (Additive H))
  have hfin : (Set.range χ).Finite := by
    rw [← MonoidHom.coe_range]
    exact Set.toFinite _
  rw [← hfin.cast_ncard_eq, ← Nat.card_coe_set_eq, ← MonoidHom.coe_range]
  have hH : Nat.card (↥(χ.range : Set M)) = Nat.card (Additive H) := rfl
  rw [hH, hcard, Nat.card_zmod]
  exact_mod_cast Nat.pow_le_pow_right (Fact.out : p.Prime).pos hfr

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
