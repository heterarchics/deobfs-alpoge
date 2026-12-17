import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

theorem is_integral_of_monic_poly_with_integral_coeffs {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {x : Ω}
    (q : Polynomial Ω) (hq : q.Monic) (hx : q.eval x = 0)
    (hc : ∀ n, IsIntegral R (q.coeff n)) : IsIntegral R x := by
  have hl : q ∈ Polynomial.lifts (algebraMap (integralClosure R Ω) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have h : IsIntegral (integralClosure R Ω) x :=
    ⟨r, hrm, by rw [← Polynomial.eval_map, hr]; exact hx⟩
  exact isIntegral_trans x h

theorem adjoin_single_is_integral {k : Type} [Field k] {u x : integral_span k}
    (hx : x ∈ Algebra.adjoin k {u}) : IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (R := Algebra.adjoin k {u}) (x := ⟨x, hx⟩)

theorem adjoin_inverse_clears_denominator {k : Type} [Field k] {u : integral_span k} (hu : u ≠ 0) {b : integral_span k}
    (hb : b ∈ Algebra.adjoin k {u⁻¹}) : ∃ j : ℕ, u ^ j * b ∈ Algebra.adjoin k {u} := by
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hu]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x + y) = u ^ j * (u ^ i * x) + u ^ i * (u ^ j * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hu' _) hi) (mul_mem (pow_mem hu' _) hj)
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x * y) = (u ^ i * x) * (u ^ j * y) := by ring
    rw [e]
    exact mul_mem hi hj

theorem adjoin_power_monotone_neron_group_law_main_theorems {k : Type} [Field k] {u b : integral_span k} {i j : ℕ} (hij : i ≤ j)
    (h : u ^ i * b ∈ Algebra.adjoin k {u}) : u ^ j * b ∈ Algebra.adjoin k {u} := by
  have e : u ^ j * b = u ^ (j - i) * (u ^ i * b) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [e]
  exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k u) _) h

theorem integral_closure_inverse_clears_denominator {k : Type} [Field k] {u : integral_span k} (hu : u ≠ 0) {z : integral_span k}
    (hz : z ∈ padic_integral_closure u⁻¹) : ∃ j : ℕ, u ^ j * z ∈ padic_integral_closure u := by
  obtain ⟨P, p_eq_maximal_ideal, hPz⟩ := hz
  set Q := P.map (algebraMap (Algebra.adjoin k {u⁻¹}) (integral_span k)) with hQ
  have h_witness_exists_3 : Q.Monic := p_eq_maximal_ideal.map _
  have hQz : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact hPz
  have hc : ∀ n, ∃ j : ℕ, u ^ j * Q.coeff n ∈ Algebra.adjoin k {u} := by
    intro n
    rw [hQ, Polynomial.coeff_map]
    exact adjoin_inverse_clears_denominator hu (P.coeff n).2
  choose twisted_determinant differentiability_of_specific_matrix_map using hc
  refine ⟨(Finset.range (Q.natDegree + 1)).sup twisted_determinant, ?_⟩
  set J := (Finset.range (Q.natDegree + 1)).sup twisted_determinant
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  refine is_integral_of_monic_poly_with_integral_coeffs (Q.scaleRoots (u ^ J)) ((Polynomial.monic_scaleRoots_iff _).2 h_witness_exists_3)
    (by rw [Polynomial.scaleRoots_eval_mul, hQz, mul_zero]) ?_
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases hn : n < Q.natDegree
  · have hle : twisted_determinant n ≤ J := Finset.le_sup (Finset.mem_range.2 (by omega))
    have h1 := adjoin_power_monotone_neron_group_law_main_theorems hle (differentiability_of_specific_matrix_map n)
    obtain ⟨m, hm⟩ : ∃ m, Q.natDegree - n = m + 1 := ⟨Q.natDegree - n - 1, by omega⟩
    have e : Q.coeff n * (u ^ J) ^ (Q.natDegree - n) = (u ^ J * Q.coeff n) * (u ^ J) ^ m := by
      rw [hm, pow_succ]; ring
    rw [e]
    exact (adjoin_single_is_integral h1).mul (adjoin_single_is_integral (pow_mem (pow_mem hu' _) _))
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [← h, h_witness_exists_3.coeff_natDegree]; exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact isIntegral_zero

theorem fixed_element_power_in_separable_intersection {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : IntermediateField F Ω)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[E] Ω, σ c = c) :
    ∃ i : ℕ, c ^ p ^ i ∈ E ⊓ separableClosure F Ω := by
  classical
  have h_exists_21 : Algebra.IsAlgebraic E Ω :=
    Algebra.IsAlgebraic.extendScalars (R := F) (algebraMap F E).injective
  have : IsAlgClosure E Ω := ⟨inferInstance, h_exists_21⟩
  have h_ce_upper : IsAlgebraic E c := Algebra.IsAlgebraic.isAlgebraic c
  have hsep : (minpoly E c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨-, hx⟩
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' h_ce_upper hx
      rw [← hσ]
      exact hc σ
    · intro hx
      rw [hx]
      exact ⟨minpoly.ne_zero h_ce_upper.isIntegral, minpoly.aeval E c⟩
  have hpc : c ∈ perfectClosure E Ω := mem_perfectClosure_iff_natSepDegree_eq_one.2 hsep
  have : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
  have : ExpChar E p := ExpChar.prime Fact.out
  obtain ⟨i, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 hpc
  have hi : c ^ p ^ i ∈ E := by rw [← hy]; exact y.2
  have : CharP (separableClosure F Ω) p := RingHom.charP _ (algebraMap _ Ω).injective p
  have : ExpChar (separableClosure F Ω) p := ExpChar.prime Fact.out
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (F := separableClosure F Ω) (E := Ω) (q := p)
    (x := c ^ p ^ i)
  refine ⟨i + n, ?_, ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem hi _
  · rw [pow_add, pow_mul, ← hz]
    exact z.2

theorem separable_finite_dim_integral_basis {k' Ω : Type} [Field k'] [Field Ω] [Algebra (RatFunc k') Ω]
    [Algebra (Polynomial k') Ω] [IsScalarTower (Polynomial k') (RatFunc k') Ω]
    (K : IntermediateField (RatFunc k') Ω) [FiniteDimensional (RatFunc k') K]
    [Algebra.IsSeparable (RatFunc k') K] :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Ω), (∀ x, g x ∈ K ∧ IsIntegral (Polynomial k') (g x)) ∧
      ∀ z ∈ K, IsIntegral (Polynomial k') z →
        ∃ f : ι → Polynomial k', z = ∑ x, algebraMap (Polynomial k') Ω (f x) * g x := by
  classical
  let C := integralClosure (Polynomial k') K
  have hfin : Module.Finite (Polynomial k') C :=
    IsIntegralClosure.finite (Polynomial k') (RatFunc k') K C
  obtain ⟨G, hG⟩ := hfin.fg_top
  have : IsScalarTower (Polynomial k') K Ω := IsScalarTower.of_algebraMap_eq (fun P => by
    rw [IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') K,
      ← IsScalarTower.algebraMap_apply (RatFunc k') K Ω,
      ← IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') Ω])
  have hiff : ∀ z : K, IsIntegral (Polynomial k') (z : Ω) ↔ IsIntegral (Polynomial k') z :=
    fun z => isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial k') K Ω)
      (algebraMap K Ω).injective
  refine ⟨{x // x ∈ G}, Finset.fintypeCoeSort G, fun x => ((x.1 : K) : Ω),
    fun x => ⟨(x.1 : K).2, (hiff _).2 x.1.2⟩, ?_⟩
  intro z z_in_closed_ball hz
  let w : C := ⟨⟨z, z_in_closed_ball⟩, (hiff ⟨z, z_in_closed_ball⟩).1 hz⟩
  have hw : w ∈ Submodule.span (Polynomial k') (G : Set C) := by rw [hG]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hw
  let ρ : C →+* Ω := (algebraMap K Ω).comp (algebraMap C K)
  have hρ : ∀ P, ρ (algebraMap (Polynomial k') C P) = algebraMap (Polynomial k') Ω P := fun P => by
    simp only [ρ, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (Polynomial k') C K,
      ← IsScalarTower.algebraMap_apply (Polynomial k') K Ω]
  have hsum : ∑ g ∈ G, algebraMap (Polynomial k') Ω (f g) * ((g : K) : Ω) = z := by
    have := congrArg ρ hf
    rw [map_sum] at this
    simp only [Algebra.smul_def, map_mul, hρ] at this
    exact this
  refine ⟨fun x => f x.1, ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort G]

theorem galois_fixed_integral_spanning (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Set (integral_span k)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → integral_span k),
      (∀ x, g x ∈ padic_integral_closure (block_to_move k) ∧ ∀ σ ∈ galois_group_fixing_set s, σ (g x) = g x) ∧
      ∀ c : integral_span k, (∀ σ ∈ galois_group_fixing_set s, σ c = c) →
        (∃ j : ℕ, block_to_move k ^ j * c ∈ padic_integral_closure (block_to_move k)) →
        ∃ i J : ℕ, ∃ f : ι → Polynomial (algebraicClosure k (integral_span k)),
          block_to_move k ^ J * c ^ p ^ i = ∑ x, (f x).eval₂
            (algebraMap (algebraicClosure k (integral_span k)) (integral_span k)) (block_to_move k) * g x := by
  classical
  let k' := algebraicClosure k (integral_span k)
  have all_algebraic : ∀ c : k', IsAlgebraic k (c : integral_span k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_abc_ineq_conj : ∀ (u : integral_span k) (c : k'), (c : integral_span k) ∈ padic_integral_closure u := fun u c =>
    ((all_algebraic c).isIntegral).tower_top
  have main_approximation_existence_e7_padic_matrix_and_dense_action : Transcendental k (block_to_move k) := by
    unfold block_to_move
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (integral_span k)).injective]
    exact RatFunc.transcendental_X
  have height_of_finite_family_nonneg : block_to_move k ≠ 0 := main_approximation_existence_e7_padic_matrix_and_dense_action.ne_zero
  have t_le_k : Transcendental k' (block_to_move k) := fun h => main_approximation_existence_e7_padic_matrix_and_dense_action (h.restrictScalars k)
  let group_obj_to_over_morphism : Polynomial k' →+* integral_span k :=
    Polynomial.eval₂RingHom (algebraMap k' (integral_span k)) (block_to_move k)
  have phi_bound : nonZeroDivisors (Polynomial k') ≤ (nonZeroDivisors (integral_span k)).comap group_obj_to_over_morphism := by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
    intro h0
    exact t_le_k ⟨P, hP', by rw [Polynomial.aeval_def]; exact h0⟩
  let φ : RatFunc k' →+* integral_span k := RatFunc.liftRingHom group_obj_to_over_morphism phi_bound
  let residue_field_alg_inst : Algebra (RatFunc k') (integral_span k) := φ.toAlgebra
  let iA : Algebra (Polynomial k') (integral_span k) :=
    (φ.comp (algebraMap (Polynomial k') (RatFunc k'))).toAlgebra
  have : IsScalarTower (Polynomial k') (RatFunc k') (integral_span k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ P : Polynomial k', algebraMap (Polynomial k') (integral_span k) P =
      Polynomial.eval₂ (algebraMap k' (integral_span k)) (block_to_move k) P := fun P =>
    RatFunc.liftRingHom_algebraMap group_obj_to_over_morphism phi_bound P
  have hAC : ∀ c : k', algebraMap (Polynomial k') (integral_span k) (Polynomial.C c) = c := fun c => by
    rw [hA, Polynomial.eval₂_C]; rfl
  have h_mul_le_9 : algebraMap (Polynomial k') (integral_span k) Polynomial.X = block_to_move k := by
    rw [hA, Polynomial.eval₂_X]
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.liftRingHom
    ((algebraMap (Polynomial k') (RatFunc k')).comp (Polynomial.mapRingHom (algebraMap k k'))) (by
      intro P hP
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff (algebraMap k k').injective]
      exact hP')
  have hcomp : (algebraMap (RatFunc k') (integral_span k)).comp ψ =
      (RingHom.id (integral_span k)).comp (algebraMap (RatFunc k) (integral_span k)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_C, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hAC]
      change _ = algebraMap (RatFunc k) (integral_span k)
        (algebraMap (Polynomial k) (RatFunc k) (algebraMap k (Polynomial k) a))
      rw [← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (integral_span k)]
      rfl
    · simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_X, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, h_mul_le_9, RatFunc.algebraMap_X]
      rfl
  have halg : Algebra.IsAlgebraic (RatFunc k') (integral_span k) := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).ringHom_of_comp_eq ψ (RingHom.id _)
      ψ.injective hcomp⟩
  have h_sum_bound_18 : ∀ σ ∈ galois_group_fixing_set s, ∀ y ∈ insert (block_to_move k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  let E : IntermediateField (RatFunc k') (integral_span k) := IntermediateField.adjoin (RatFunc k') s
  have frame_elem_in_e : ∀ c : k', (c : integral_span k) ∈ E := fun c => by
    rw [← hAC c, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (integral_span k)]
    exact E.algebraMap_mem _
  have all_t_in_e : block_to_move k ∈ E := by
    rw [← h_mul_le_9, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (integral_span k)]
    exact E.algebraMap_mem _
  have h_witness_2 : s ⊆ E := IntermediateField.subset_adjoin _ _
  have h_rho_fixes_j : ∀ σ ∈ galois_group_fixing_set s, ∀ x : RatFunc k',
      σ (algebraMap (RatFunc k') (integral_span k) x) = algebraMap (RatFunc k') (integral_span k) x := by
    intro σ hσ x
    have h : ((σ : integral_span k ≃ₐ[k] integral_span k) : integral_span k →+* integral_span k).comp φ = φ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
      apply Polynomial.ringHom_ext
      · intro c
        change σ (algebraMap (Polynomial k') (integral_span k) (Polynomial.C c)) =
          algebraMap (Polynomial k') (integral_span k) (Polynomial.C c)
        rw [hAC]
        exact h_sum_bound_18 σ hσ _ (Or.inr (all_algebraic c))
      · change σ (algebraMap (Polynomial k') (integral_span k) Polynomial.X) =
          algebraMap (Polynomial k') (integral_span k) Polynomial.X
        rw [h_mul_le_9]
        exact h_sum_bound_18 σ hσ _ (Or.inl (Set.mem_insert _ _))
    exact RingHom.congr_fun h x
  have fixes_y : ∀ σ ∈ galois_group_fixing_set s, ∀ x ∈ E, σ x = x := by
    intro σ hσ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact h_sum_bound_18 σ hσ x (Or.inl (Set.mem_insert_of_mem _ hx))
    | algebraMap x => exact h_rho_fixes_j σ hσ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let K : IntermediateField (RatFunc k') (integral_span k) :=
    E ⊓ separableClosure (RatFunc k') (integral_span k)
  have cone_height_bound : K ≤ E := inf_le_left
  have : CharP (integral_span k) p := charP_of_injective_algebraMap (algebraMap k (integral_span k)).injective p
  have h_extra_48 : ∀ c : integral_span k, (∀ σ ∈ galois_group_fixing_set s, σ c = c) → ∃ i : ℕ, c ^ p ^ i ∈ K := by
    intro c hc
    refine fixed_element_power_in_separable_intersection p E c (fun σ => ?_)
    let τ : integral_span k ≃ₐ[k] integral_span k := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by
      have ha : algebraMap k (integral_span k) a ∈ E := frame_elem_in_e (algebraMap k k' a)
      exact σ.commutes ⟨_, ha⟩)
    have hτ : τ ∈ galois_group_fixing_set s := (mem_fixingSubgroup_iff _).2 (fun y hy => by
      rw [AlgEquiv.smul_def]
      have h_y_witness : y ∈ E := by
        rcases hy with hy | hy
        · rcases hy with rfl | hy
          · exact all_t_in_e
          · exact h_witness_2 hy
        · exact frame_elem_in_e ⟨y, mem_algebraicClosure_iff.2 hy⟩
      exact σ.commutes ⟨y, h_y_witness⟩)
    exact hc τ hτ
  have : Finite s := hs.to_subtype
  have : FiniteDimensional (RatFunc k') E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional (RatFunc k') K := FiniteDimensional.of_injective
    (IntermediateField.inclusion cone_height_bound).toLinearMap (IntermediateField.inclusion cone_height_bound).injective
  have : Algebra.IsSeparable (RatFunc k') K :=
    ⟨fun x => IsSeparable.of_algHom _ K.val (x.2.2 : IsSeparable _ _)⟩
  have h_is_integral_10 : block_to_move k ∈ padic_integral_closure (block_to_move k) :=
    adjoin_single_is_integral (Algebra.self_mem_adjoin_singleton k (block_to_move k))
  have weighted_sum_bound_sieve_approximation_implications : block_to_move k ∈ K := by
    rw [← h_mul_le_9, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (integral_span k)]
    exact K.algebraMap_mem _
  have h_equiv : ∀ y : integral_span k, IsIntegral (Polynomial k') y → y ∈ padic_integral_closure (block_to_move k) := by
    rintro y ⟨P, p_eq_maximal_ideal, h_deriv_approx⟩
    refine is_integral_of_monic_poly_with_integral_coeffs (P.map (algebraMap (Polynomial k') (integral_span k))) (p_eq_maximal_ideal.map _)
      (by rw [Polynomial.eval_map]; exact h_deriv_approx) ?_
    intro n
    show _ ∈ padic_integral_closure (block_to_move k)
    rw [Polynomial.coeff_map, hA, Polynomial.eval₂_eq_sum_range]
    exact sum_mem (fun m _ => mul_mem (h_abc_ineq_conj _ _) (pow_mem h_is_integral_10 _))
  have bound_monotone_exponent : ∀ y ∈ padic_integral_closure (block_to_move k), IsIntegral (Polynomial k') y := by
    rintro y ⟨P, p_eq_maximal_ideal, h_deriv_approx⟩
    refine is_integral_of_monic_poly_with_integral_coeffs (P.map (algebraMap (Algebra.adjoin k {block_to_move k}) (integral_span k)))
      (p_eq_maximal_ideal.map _) (by rw [Polynomial.eval_map]; exact h_deriv_approx) ?_
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ∀ z ∈ Algebra.adjoin k {block_to_move k}, IsIntegral (Polynomial k') z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← h_mul_le_9]
        exact isIntegral_algebraMap
      | algebraMap r =>
        have e : algebraMap k (integral_span k) r =
            algebraMap (Polynomial k') (integral_span k) (Polynomial.C (algebraMap k k' r)) := by
          rw [hAC]; rfl
        rw [e]
        exact isIntegral_algebraMap
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    exact h2 _ (P.coeff n).2
  obtain ⟨ι, hι, g, hg, h_deformation⟩ := separable_finite_dim_integral_basis K
  refine ⟨ι, hι, g, fun x => ⟨h_equiv _ (hg x).2, fun σ hσ => fixes_y σ hσ _ (cone_height_bound (hg x).1)⟩, ?_⟩
  rintro c hc ⟨j, hj⟩
  obtain ⟨i, h_alg_map_in_e⟩ := h_extra_48 c hc
  have hint : block_to_move k ^ (j * p ^ i) * c ^ p ^ i ∈ padic_integral_closure (block_to_move k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_mem hj _
  obtain ⟨f, hf⟩ := h_deformation _ (mul_mem (pow_mem weighted_sum_bound_sieve_approximation_implications _) h_alg_map_in_e) (bound_monotone_exponent _ hint)
  refine ⟨i, j * p ^ i, f, ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl (fun x _ => by rw [hA])

theorem frobenius_fixed_element_decomposition_claim : frobenius_fixed_element_decomposition := by
  intro k _ p _ _ s hs
  classical
  obtain ⟨ι, _, g, hg, h_main_bound_3⟩ := galois_fixed_integral_spanning k p s hs
  let k' := algebraicClosure k (integral_span k)
  have all_algebraic : ∀ c : k', IsAlgebraic k (c : integral_span k) := fun c => mem_algebraicClosure_iff.1 c.2
  have h_abc_ineq_conj : ∀ (u : integral_span k) (c : k'), (c : integral_span k) ∈ padic_integral_closure u := fun u c =>
    ((all_algebraic c).isIntegral).tower_top
  have height_of_finite_family_nonneg : block_to_move k ≠ 0 := by
    unfold block_to_move
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k) (integral_span k)).injective]
    exact RatFunc.X_ne_zero
  have h_sum_bound_18 : ∀ σ ∈ galois_group_fixing_set s, ∀ y ∈ insert (block_to_move k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  have h_is_integral_10 : block_to_move k ∈ padic_integral_closure (block_to_move k) :=
    adjoin_single_is_integral (Algebra.self_mem_adjoin_singleton k (block_to_move k))
  have h_inv_in_conjunction : (block_to_move k)⁻¹ ∈ padic_integral_closure (block_to_move k)⁻¹ :=
    adjoin_single_is_integral (Algebra.self_mem_adjoin_singleton k (block_to_move k)⁻¹)
  have h_b_le_n : ∀ x, ∃ N : ℕ, (block_to_move k)⁻¹ ^ N * g x ∈ padic_integral_closure (block_to_move k)⁻¹ := fun x =>
    integral_closure_inverse_clears_denominator (inv_ne_zero height_of_finite_family_nonneg) (by rw [inv_inv]; exact (hg x).1)
  choose Nf nf_exists using h_b_le_n
  let N := Finset.univ.sup Nf
  let v : Finset (integral_span k) :=
    (Finset.univ ×ˢ Finset.range N).image (fun xl => (block_to_move k)⁻¹ ^ xl.2 * g xl.1)
  refine ⟨v, ?_⟩
  let good_function_structure_probabilistic_independence_bounds : Submodule k' (integral_span k) :=
    { carrier := {z | ∃ a ∈ padic_integral_closure (block_to_move k), ∃ a' ∈ padic_integral_closure (block_to_move k)⁻¹,
        (∀ σ ∈ galois_group_fixing_set s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (integral_span k))}
      add_mem' := by
        rintro derivation_pair_in_closure total_scale ⟨a1, imaginary_part_inequality, h_digit_weighted, h_submodule_base_ge_one, fourier_parity, h1⟩ ⟨a2, main_implication_one_holds_number_theoretic_transfer, a2', h_per_vertex_budget, implies_euclidean_plane, h2⟩
        refine ⟨a1 + a2, add_mem imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer, h_digit_weighted + a2', add_mem h_submodule_base_ge_one h_per_vertex_budget,
          fun σ hσ => by rw [map_add, fourier_parity σ hσ, implies_euclidean_plane σ hσ], ?_⟩
        have e : derivation_pair_in_closure + total_scale - (a1 + a2) - (h_digit_weighted + a2') = (derivation_pair_in_closure - a1 - h_digit_weighted) + (total_scale - a2 - a2') := by ring
        rw [e]
        exact add_mem h1 h2
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, by simp⟩
      smul_mem' := by
        rintro c z ⟨a, ha, a', ha', hE, h⟩
        refine ⟨c • a, ?_, c • a', ?_, fun σ hσ => ?_, ?_⟩
        · rw [Algebra.smul_def]; exact mul_mem (h_abc_ineq_conj _ c) ha
        · rw [Algebra.smul_def]; exact mul_mem (h_abc_ineq_conj _ c) ha'
        · have h1 : σ (algebraMap k' (integral_span k) c) = algebraMap k' (integral_span k) c :=
            h_sum_bound_18 σ hσ _ (Or.inr (all_algebraic c))
          rw [Algebra.smul_def, map_mul, h1, hE σ hσ]
        · rw [← smul_sub, ← smul_sub]; exact Submodule.smul_mem _ c h }
  have h_bounded_3 : ∀ z, z ∈ good_function_structure_probabilistic_independence_bounds ↔ ∃ a ∈ padic_integral_closure (block_to_move k), ∃ a' ∈ padic_integral_closure (block_to_move k)⁻¹,
      (∀ σ ∈ galois_group_fixing_set s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (integral_span k)) :=
    fun z => Iff.rfl
  have hmono : ∀ x, ∀ e : ℤ, (block_to_move k) ^ e * g x ∈ good_function_structure_probabilistic_independence_bounds := by
    intro x e
    have h_alpha_coord_eq : Nf x ≤ N := Finset.le_sup (Finset.mem_univ x)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [zpow_natCast]
      refine (h_bounded_3 _).2 ⟨block_to_move k ^ m * g x, mul_mem (pow_mem h_is_integral_10 _) (hg x).1, 0, zero_mem _,
        fun σ hσ => ?_, by simp⟩
      rw [map_mul, map_pow, h_sum_bound_18 σ hσ _ (Or.inl (Set.mem_insert _ _)), (hg x).2 σ hσ]
    · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat (le_of_lt he)
      have e1 : block_to_move k ^ e * g x = (block_to_move k)⁻¹ ^ l * g x := by
        rw [hl, zpow_neg, zpow_natCast, inv_pow]
      rw [e1]
      rcases lt_or_ge l N with h_mem_cast | h_mem_cast
      · refine (h_bounded_3 _).2 ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, ?_⟩
        rw [sub_zero, sub_zero]
        apply Submodule.subset_span
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(x, l), Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_range.2 h_mem_cast⟩, rfl⟩)
      · refine (h_bounded_3 _).2 ⟨0, zero_mem _, (block_to_move k)⁻¹ ^ l * g x, ?_, fun σ _ => map_zero σ,
          by simp⟩
        have e2 : (block_to_move k)⁻¹ ^ l * g x = (block_to_move k)⁻¹ ^ (l - Nf x) * ((block_to_move k)⁻¹ ^ Nf x * g x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_trans h_alpha_coord_eq h_mem_cast)]
        rw [e2]
        exact mul_mem (pow_mem h_inv_in_conjunction _) (nf_exists x)
  have log_height_bound_2 : ∀ x, ∀ J : ℕ, ∀ P : Polynomial k',
      ((block_to_move k) ^ J)⁻¹ * P.eval₂ (algebraMap k' (integral_span k)) (block_to_move k) * g x ∈ good_function_structure_probabilistic_independence_bounds := by
    intro x J P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hP hQ
    | monomial n c =>
      have e : ((block_to_move k) ^ J)⁻¹ * (Polynomial.monomial n c).eval₂ (algebraMap k' (integral_span k))
          (block_to_move k) * g x = c • ((block_to_move k) ^ ((n : ℤ) - J) * g x) := by
        rw [Polynomial.eval₂_monomial, zpow_sub₀ height_of_finite_family_nonneg, zpow_natCast, zpow_natCast,
          Algebra.smul_def, div_eq_mul_inv]
        ring
      rw [e]
      exact good_function_structure_probabilistic_independence_bounds.smul_mem c (hmono x _)
  intro y hy y' hy' hfix
  obtain ⟨j, hj⟩ := integral_closure_inverse_clears_denominator height_of_finite_family_nonneg hy'
  have hj' : block_to_move k ^ j * (y - y') ∈ padic_integral_closure (block_to_move k) := by
    rw [mul_sub]
    exact sub_mem (mul_mem (pow_mem h_is_integral_10 _) hy) hj
  obtain ⟨i, J, f, hsum⟩ := h_main_bound_3 (y - y') hfix ⟨j, hj'⟩
  have in_good_bounds : (y - y') ^ p ^ i ∈ good_function_structure_probabilistic_independence_bounds := by
    have e : (y - y') ^ p ^ i = ((block_to_move k) ^ J)⁻¹ * (block_to_move k ^ J * (y - y') ^ p ^ i) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ height_of_finite_family_nonneg), one_mul]
    rw [e, hsum, Finset.mul_sum]
    exact sum_mem (fun x _ => by rw [← mul_assoc]; exact log_height_bound_2 x J (f x))
  obtain ⟨a, ha, a', ha', bilinear_form_add_left_pointwise_product_bilinear_shift, h_deformation⟩ := (h_bounded_3 _).1 in_good_bounds
  exact ⟨i, a, ha, a', ha', bilinear_form_add_left_pointwise_product_bilinear_shift, h_deformation⟩

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
