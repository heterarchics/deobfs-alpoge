import Proofs.galois_valuation_ramification

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems

open Function

section section_name_17

variable {k : Type} [Field k]

theorem generator_in_integral_closure : block_to_move k ∈ padic_integral_closure (block_to_move k) :=
  (mem_integralClosure_iff _ _).2 (isIntegral_algebraMap (R := Algebra.adjoin k {block_to_move k})
    (x := ⟨block_to_move k, Algebra.self_mem_adjoin_singleton k _⟩))

theorem algebraic_element_in_integral_closure_neron_group_law_main_theorems {c : integral_span k} (hc : IsAlgebraic k c) :
    c ∈ padic_integral_closure (block_to_move k) :=
  (mem_integralClosure_iff _ _).2 (hc.isIntegral.tower_top (A := Algebra.adjoin k {block_to_move k}))

theorem algebra_map_eq_aeval_generator :
    algebraMap (Polynomial k) (integral_span k) = (Polynomial.aeval (block_to_move k)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (integral_span k), RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp
  · simp [block_to_move, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (integral_span k),
      RatFunc.algebraMap_X]

theorem aeval_coercion_commutes_neron_group_law_main_theorems (x : padic_integral_closure (block_to_move k)) (f : Polynomial k) :
    ((Polynomial.aeval x f : padic_integral_closure (block_to_move k)) : integral_span k) =
      Polynomial.aeval (x : integral_span k) f := by
  simpa using (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom k (padic_integral_closure (block_to_move k)) (integral_span k)) x f).symm

theorem integral_closure_elements_are_integral_neron_group_law_main_theorems {y : integral_span k} (hy : y ∈ padic_integral_closure (block_to_move k)) :
    IsIntegral (Polynomial k) y := by
  obtain ⟨p, pm_intertwining, hp⟩ := (mem_integralClosure_iff _ _).1 hy
  let ψ : Polynomial k →ₐ[k] Algebra.adjoin k {block_to_move k} :=
    Polynomial.aeval ⟨block_to_move k, Algebra.self_mem_adjoin_singleton k _⟩
  have hψ : Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h, Subtype.ext (by simp [ψ, Polynomial.aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective ψ.toRingHom hψ p)) pm_intertwining
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap (Polynomial k) (integral_span k) =
      (algebraMap (Algebra.adjoin k {block_to_move k}) (integral_span k)).comp ψ.toRingHom := by
    rw [algebra_map_eq_aeval_generator]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hp

theorem ring_hom_preserves_integral_closure (τ : integral_span k →+* integral_span k)
    (hk : ∀ c : k, τ (algebraMap k _ c) = algebraMap k _ c) (ht : τ (block_to_move k) = block_to_move k) :
    ∀ x ∈ padic_integral_closure (block_to_move k), τ x ∈ padic_integral_closure (block_to_move k) := by
  have hR : ∀ r ∈ Algebra.adjoin k {block_to_move k}, τ r = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  intro x hx
  obtain ⟨p, pm_intertwining, hp⟩ := (mem_integralClosure_iff _ _).1 hx
  refine (mem_integralClosure_iff _ _).2 ⟨p, pm_intertwining, ?_⟩
  have hc : τ.comp (algebraMap (Algebra.adjoin k {block_to_move k}) (integral_span k)) = algebraMap _ _ := by
    ext r; exact hR r.1 r.2
  rw [← hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem prime_ideal_trivial_on_algebraic {P : Ideal (padic_integral_closure (block_to_move k))} (hP : P ≠ ⊤)
    {z : padic_integral_closure (block_to_move k)} (hz : IsAlgebraic k (z : integral_span k)) (element_in_b : z ∈ P) : z = 0 := by
  by_contra h
  have norm_nonneg_z : (z : integral_span k) ≠ 0 := fun h' => h (Subtype.ext h')
  have hinv := algebraic_element_in_integral_closure_neron_group_law_main_theorems hz.inv
  exact hP (Ideal.eq_top_of_isUnit_mem P element_in_b
    (IsUnit.of_mul_eq_one (a := z) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ norm_nonneg_z))))

theorem frobenius_power_is_cardinality_power [Fintype k] {R : Type} [CommRing R] [Algebra k R] (n : ℕ)
    (x : R) : ((FiniteField.frobeniusAlgHom k R).toRingHom ^ n) x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    simp [← pow_mul, pow_succ]

end section_name_17

section section_name_16

variable {k : Type} [Field k]

theorem exists_injective_family_of_minpolys (k : Type) [Field k] (N : ℕ) :
    ∃ f : Fin N → Polynomial k, Injective f ∧
      ∀ i, ∃ b : integral_span k, IsIntegral k b ∧ f i = minpoly k b := by
  let A : Set (integral_span k) := {b | IsIntegral k b}
  let M : Set (Polynomial k) := (fun b => minpoly k b) '' A
  have hA : A.Infinite := by
    have : IsAlgClosed (algebraicClosure k (integral_span k)) :=
      (inferInstance : IsAlgClosure k (algebraicClosure k (integral_span k))).isAlgClosed
    have hsub : Set.range (fun x : algebraicClosure k (integral_span k) => (x : integral_span k)) ⊆ A := by
      rintro _ ⟨x, rfl⟩
      exact (mem_algebraicClosure_iff.1 x.2).isIntegral
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Subtype.val_injective)
  have hM : M.Infinite := by
    intro hfin
    apply hA
    refine (hfin.biUnion fun f _ => f.rootSet_finite (integral_span k)).subset ?_
    intro b hb
    simp only [Set.mem_iUnion]
    refine ⟨minpoly k b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hb, minpoly.aeval k b⟩
  let e := hM.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
  obtain ⟨b, hb, hbe⟩ := (e i.val).2
  exact ⟨b, hb, hbe.symm⟩

theorem exists_maximal_ideal_containing_poly_root {f : Polynomial k} (hf : 0 < f.natDegree) :
    ∃ P : Ideal (padic_integral_closure (block_to_move k)), P.IsMaximal ∧
      Polynomial.aeval (⟨block_to_move k, generator_in_integral_closure⟩ : padic_integral_closure (block_to_move k)) f ∈ P := by
  let mv_poly_ring_weighted_homogeneity_frobenius_approximation := Algebra.adjoin k {block_to_move k}
  let t0 : mv_poly_ring_weighted_homogeneity_frobenius_approximation := ⟨block_to_move k, Algebra.self_mem_adjoin_singleton k _⟩
  have pred_trace : Transcendental k (block_to_move k) := by
    unfold block_to_move
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (integral_span k)).injective]
    exact RatFunc.transcendental_X
  have norm_sq_eq_2 : ¬ IsUnit (Polynomial.aeval t0 f) := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ : ∃ h : Polynomial k, Polynomial.aeval (block_to_move k) h = ((u⁻¹ : mv_poly_ring_weighted_homogeneity_frobenius_approximationˣ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation) := by
      have := ((u⁻¹ : mv_poly_ring_weighted_homogeneity_frobenius_approximationˣ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation).2
      change _ ∈ Algebra.adjoin k {block_to_move k} at this
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨h, hh⟩ := this
      exact ⟨h, hh⟩
    have h1 : Polynomial.aeval (block_to_move k) (f * h - 1) = 0 := by
      have hmul : ((u : mv_poly_ring_weighted_homogeneity_frobenius_approximation) * ((u⁻¹ : mv_poly_ring_weighted_homogeneity_frobenius_approximationˣ) : mv_poly_ring_weighted_homogeneity_frobenius_approximation)) = 1 := u.mul_inv
      rw [hu] at hmul
      have hc := congrArg Subtype.val hmul
      rw [map_sub, map_mul, map_one, hh, ← sub_eq_zero.2 hc]
      simp [t0, mv_poly_ring_weighted_homogeneity_frobenius_approximation, Polynomial.aeval_subalgebra_coe]
    have h2 : f * h - 1 = 0 := by
      by_contra kernel_nonzero
      exact pred_trace ⟨_, kernel_nonzero, h1⟩
    have h3 : IsUnit f := IsUnit.of_mul_eq_one h (sub_eq_zero.1 h2)
    have := Polynomial.natDegree_eq_zero_of_isUnit h3
    omega
  obtain ⟨P0, hP0, h_f_p_zero⟩ := Ideal.exists_le_maximal (Ideal.span {Polynomial.aeval t0 f})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := padic_integral_closure (block_to_move k)) P0 (by
      intro x hx
      have hx0 : x = 0 := Subtype.ext (by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 hx)
        exact this)
      rw [hx0]; exact P0.zero_mem)
  refine ⟨Q, hQ, ?_⟩
  have hmem : Polynomial.aeval t0 f ∈ Q.under mv_poly_ring_weighted_homogeneity_frobenius_approximation := hQP ▸ h_f_p_zero (Ideal.subset_span rfl)
  have heq : algebraMap mv_poly_ring_weighted_homogeneity_frobenius_approximation (padic_integral_closure (block_to_move k)) (Polynomial.aeval t0 f) =
      Polynomial.aeval (⟨block_to_move k, generator_in_integral_closure⟩ : padic_integral_closure (block_to_move k)) f := by
    apply Subtype.ext
    rw [aeval_coercion_commutes_neron_group_law_main_theorems]
    simp [t0, mv_poly_ring_weighted_homogeneity_frobenius_approximation, Polynomial.aeval_subalgebra_coe]
  rw [← heq]
  exact hmem

theorem minpoly_degree_bounded_by_finrank_neron_group_law_main_theorems (E : IntermediateField (RatFunc k) (integral_span k))
    [FiniteDimensional (RatFunc k) E] {y : integral_span k} (h_y_witness : y ∈ E)
    (hyi : IsIntegral (Polynomial k) y) :
    (minpoly (Polynomial k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hyi
  have h2 : (minpoly (RatFunc k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
    rw [← IntermediateField.minpoly_eq (⟨y, h_y_witness⟩ : E)]
    exact minpoly.natDegree_le _
  rwa [h1, Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h2

end section_name_16

section h_section_6

variable {k : Type} [Field k]

theorem aeval_eval2_commute_neron_group_law_main_theorems (y : padic_integral_closure (block_to_move k)) (g : Polynomial (Polynomial k))
    (hg : Polynomial.aeval (y : integral_span k) g = 0) :
    g.eval₂ (Polynomial.aeval (⟨block_to_move k, generator_in_integral_closure⟩ : padic_integral_closure (block_to_move k))).toRingHom y
      = 0 := by
  apply Subtype.ext
  have hc : (algebraMap (padic_integral_closure (block_to_move k)) (integral_span k)).comp
      (Polynomial.aeval (⟨block_to_move k, generator_in_integral_closure⟩ : padic_integral_closure (block_to_move k))).toRingHom =
      algebraMap (Polynomial k) (integral_span k) := by
    rw [algebra_map_eq_aeval_generator]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      rfl
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      rfl
  have := Polynomial.hom_eval₂ g
    (Polynomial.aeval (⟨block_to_move k, generator_in_integral_closure⟩ : padic_integral_closure (block_to_move k))).toRingHom
    (algebraMap (padic_integral_closure (block_to_move k)) (integral_span k)) y
  rw [hc] at this
  exact this.trans hg

theorem finite_field_frobenius_power_identity [Fintype k] {F : Type} [Field F] [Algebra k F]
    (f : Polynomial k) (rational_in_zmultiples_implies_zero : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A) (b z : F)
    (hb : Polynomial.aeval b f = 0) (g : Polynomial (Polynomial k)) (hgm : g.Monic)
    (h_g_d_bound : g.natDegree ≤ D) (hz : g.eval₂ (Polynomial.aeval b).toRingHom z = 0) :
    z ^ (Fintype.card k ^ (A * D).factorial) = z := by
  classical
  have main_hypothesis_chain_two_unconditional : IsIntegral k b := (show IsAlgebraic k b from ⟨f, rational_in_zmultiples_implies_zero, hb⟩).isIntegral
  let weighted_summable_submodule := IntermediateField.adjoin k {b}
  have : FiniteDimensional k weighted_summable_submodule := IntermediateField.adjoin.finiteDimensional main_hypothesis_chain_two_unconditional
  have : Finite weighted_summable_submodule := Module.finite_of_finite k
  let _ : Fintype weighted_summable_submodule := Fintype.ofFinite _
  have moller_column_decomposition : Fintype.card weighted_summable_submodule = Fintype.card k ^ Module.finrank k weighted_summable_submodule := Module.card_eq_pow_finrank
  have h_finrank_le_bound : Module.finrank k weighted_summable_submodule ≤ A := by
    rw [IntermediateField.adjoin.finrank main_hypothesis_chain_two_unconditional]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k b hb) rational_in_zmultiples_implies_zero).trans hfA
  have h_finrank_pos_4 : 0 < Module.finrank k weighted_summable_submodule := Module.finrank_pos
  let exponential_size_bound : weighted_summable_submodule := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  let G := g.map (Polynomial.aeval exponential_size_bound).toRingHom
  have measurable_g : G.Monic := hgm.map _
  have find_spec_prop : G.natDegree ≤ D := by
    rw [hgm.natDegree_map]; exact h_g_d_bound
  have hG : Polynomial.aeval z G = 0 := by
    have hc1 : (algebraMap (↥weighted_summable_submodule) F).comp (Polynomial.aeval exponential_size_bound).toRingHom =
        (Polynomial.aeval (R := k) b).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1, hz]
  have hzi : IsIntegral weighted_summable_submodule z := ⟨G, measurable_g, hG⟩
  let zmod_two := IntermediateField.adjoin weighted_summable_submodule {z}
  have : FiniteDimensional weighted_summable_submodule zmod_two := IntermediateField.adjoin.finiteDimensional hzi
  have : Finite zmod_two := Module.finite_of_finite weighted_summable_submodule
  let _ : Fintype zmod_two := Fintype.ofFinite _
  have modular_difference_expression_derivative : Fintype.card zmod_two = Fintype.card weighted_summable_submodule ^ Module.finrank weighted_summable_submodule zmod_two :=
    Module.card_eq_pow_finrank
  have h_finrank_bound : Module.finrank weighted_summable_submodule zmod_two ≤ D := by
    rw [IntermediateField.adjoin.finrank hzi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd weighted_summable_submodule _ hG) measurable_g.ne_zero).trans find_spec_prop
  have finrank_pos_2 : 0 < Module.finrank weighted_summable_submodule zmod_two := Module.finrank_pos
  obtain ⟨j, hj⟩ : Module.finrank k weighted_summable_submodule * Module.finrank weighted_summable_submodule zmod_two ∣ (A * D).factorial :=
    Nat.dvd_factorial (Nat.mul_pos h_finrank_pos_4 finrank_pos_2) (Nat.mul_le_mul h_finrank_le_bound h_finrank_bound)
  have key := FiniteField.pow_card_pow j
    (⟨z, IntermediateField.mem_adjoin_simple_self weighted_summable_submodule _⟩ : zmod_two)
  rw [modular_difference_expression_derivative, moller_column_decomposition, ← pow_mul, ← pow_mul, ← mul_assoc, ← hj] at key
  exact congrArg Subtype.val key

theorem frobenius_power_mod_maximal_ideal [Fintype k] (P : Ideal (padic_integral_closure (block_to_move k))) [P.IsMaximal]
    (f : Polynomial k) (rational_in_zmultiples_implies_zero : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨block_to_move k, generator_in_integral_closure⟩ : padic_integral_closure (block_to_move k)) f ∈ P)
    (y : padic_integral_closure (block_to_move k)) (hyi : IsIntegral (Polynomial k) (y : integral_span k))
    (h_approx_growth : (minpoly (Polynomial k) (y : integral_span k)).natDegree ≤ D) :
    y ^ (Fintype.card k ^ (A * D).factorial) - y ∈ P := by
  let _ : Field (padic_integral_closure (block_to_move k) ⧸ P) := Ideal.Quotient.field P
  let orbit_sum_ring_hom : padic_integral_closure (block_to_move k) := ⟨block_to_move k, generator_in_integral_closure⟩
  let π := Ideal.Quotient.mkₐ k P
  have hb : Polynomial.aeval (π orbit_sum_ring_hom) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hfP]
  have hgm : (minpoly (Polynomial k) (y : integral_span k)).Monic := minpoly.monic hyi
  have hz : (minpoly (Polynomial k) (y : integral_span k)).eval₂ (Polynomial.aeval (π orbit_sum_ring_hom)).toRingHom
      (π y) = 0 := by
    have hc1 : (Polynomial.aeval (R := k) (π orbit_sum_ring_hom)).toRingHom =
        π.toRingHom.comp (Polynomial.aeval (R := k) orbit_sum_ring_hom).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, AlgHom.commutes]
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
    rw [hc1]
    refine (Polynomial.hom_eval₂ (minpoly (Polynomial k) (y : integral_span k))
      (Polynomial.aeval (R := k) orbit_sum_ring_hom).toRingHom π.toRingHom y).symm.trans ?_
    rw [aeval_eval2_commute_neron_group_law_main_theorems y _ (minpoly.aeval _ _), map_zero]
  have key := finite_field_frobenius_power_identity f rational_in_zmultiples_implies_zero A D hfA (π orbit_sum_ring_hom) (π y) hb _ hgm h_approx_growth hz
  rw [← Ideal.Quotient.eq]
  simpa [π, map_pow] using key

theorem valuation_subring_frobenius_condition (P : Ideal (padic_integral_closure (block_to_move k))) [hP : P.IsPrime]
    (O : ValuationSubring (integral_span k))
    (hO : ∀ x, x ∈ O ↔ ∃ a b : padic_integral_closure (block_to_move k), b ∉ P ∧ x * b = a)
    (hN : ∀ x : padic_integral_closure (block_to_move k), x.1 ∈ O.nonunits ↔ x ∈ P)
    (φ : integral_span k →+* integral_span k) (Q : ℕ)
    (quasiconvex_descendant : ∀ x ∈ padic_integral_closure (block_to_move k), φ x ∈ padic_integral_closure (block_to_move k))
    (hφ : ∀ x : padic_integral_closure (block_to_move k), (⟨φ x, quasiconvex_descendant x x.2⟩ : padic_integral_closure (block_to_move k)) - x ^ Q ∈ P) :
    congruent_mod_lattice_matrix_quadratic_forms_2 O φ (· ^ Q) := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := (hO x).1 hx
  let lift_ring_hom_2 : padic_integral_closure (block_to_move k) := ⟨φ a, quasiconvex_descendant a a.2⟩
  let abc_conjunction : padic_integral_closure (block_to_move k) := ⟨φ b, quasiconvex_descendant b b.2⟩
  have h_b_ne_zero_2 : b ^ Q ∉ P := fun h => hb (hP.mem_of_pow_mem Q h)
  have h_orthogonality : abc_conjunction ∉ P := by
    intro h
    apply h_b_ne_zero_2
    have : b ^ Q = abc_conjunction - (abc_conjunction - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem h (hφ b)
  have h_phi_eval_eq : φ x * φ b = φ a := by rw [← map_mul, hab]
  have h_in_o : φ x ∈ O := (hO _).2 ⟨lift_ring_hom_2, abc_conjunction, h_orthogonality, h_phi_eval_eq⟩
  refine ⟨h_in_o, O.pow_mem hx Q, ?_⟩
  let B : padic_integral_closure (block_to_move k) := abc_conjunction * b ^ Q
  have hB : B ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact h_orthogonality h
    · exact h_b_ne_zero_2 h
  let n : padic_integral_closure (block_to_move k) := lift_ring_hom_2 * b ^ Q - a ^ Q * abc_conjunction
  have hn : n ∈ P := by
    have : n = (lift_ring_hom_2 - a ^ Q) * b ^ Q - a ^ Q * (abc_conjunction - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ (hφ a)) (P.mul_mem_left _ (hφ b))
  have hab' : x ^ Q * (b : integral_span k) ^ Q = (a : integral_span k) ^ Q := by rw [← mul_pow, hab]
  have H_product_rule : (φ x - x ^ Q) * (B : integral_span k) = (n : integral_span k) := by
    simp only [B, n, lift_ring_hom_2, abc_conjunction, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow]
    linear_combination ((b : integral_span k) ^ Q) * h_phi_eval_eq - (φ b) * hab'
  have h_subset_9 : (B : integral_span k) ∈ O :=
    (hO _).2 ⟨B, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hv1 : O.valuation (B : integral_span k) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_subset_9
    have h2 : ¬ O.valuation (B : integral_span k) < 1 := fun h => hB ((hN B).1
      ((O.mem_nonunits_iff).2 h))
    exact le_antisymm h1 (not_lt.1 h2)
  have v_none_eq_x : O.valuation (n : integral_span k) < 1 := (O.mem_nonunits_iff).1 ((hN n).2 hn)
  rw [O.mem_nonunits_iff]
  rw [← H_product_rule, map_mul, hv1, mul_one] at v_none_eq_x
  exact v_none_eq_x

end h_section_6

section h_section_15

variable {k : Type} [Field k]

theorem exists_frobenius_autofixing_set [Fintype k] (hconj : twist_data) (s : Set (integral_span k))
    (E : IntermediateField (RatFunc k) (integral_span k)) [FiniteDimensional (RatFunc k) E]
    (h_witness_2 : insert (block_to_move k) s ⊆ E) (P : Ideal (padic_integral_closure (block_to_move k))) [P.IsMaximal]
    (f : Polynomial k) (rational_in_zmultiples_implies_zero : f ≠ 0) (A : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨block_to_move k, generator_in_integral_closure⟩ : padic_integral_closure (block_to_move k)) f ∈ P) :
    ∃ φ : integral_span k ≃ₐ[k] integral_span k, (∀ x ∈ insert (block_to_move k) s, φ x = x) ∧
      ∃ hS : ∀ x ∈ padic_integral_closure (block_to_move k), φ x ∈ padic_integral_closure (block_to_move k),
        ∀ x : padic_integral_closure (block_to_move k), (⟨φ x, hS x x.2⟩ : padic_integral_closure (block_to_move k)) -
          x ^ (Fintype.card k ^ (A * Module.finrank (RatFunc k) E).factorial) ∈ P := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have : ExpChar k p := ExpChar.prime hp
  let D := Module.finrank (RatFunc k) E
  let Q := Fintype.card k ^ (A * D).factorial
  let L := perfectClosure E (integral_span k)
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E (integral_span k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  have : Algebra.IsAlgebraic L (integral_span k) := Algebra.IsAlgebraic.tower_top (K := E) L
  have : IsAlgClosure L (integral_span k) := ⟨inferInstance, inferInstance⟩
  have : IsGalois L (integral_span k) := ⟨⟩
  let S := padic_integral_closure (block_to_move k)
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have : ExpChar (S ⧸ P) p := expChar_of_injective_ringHom (algebraMap k (S ⧸ P)).injective p
  have hfix : ∀ z ∈ E, ∀ σ : integral_span k ≃ₐ[L] integral_span k, σ z = z := by
    intro z hz σ
    have z_not_in_lattice : z ∈ L := by
      simpa using IntermediateField.algebraMap_mem L (⟨z, hz⟩ : E)
    exact σ.commutes (⟨z, z_not_in_lattice⟩ : L)
  have h_k_le_card : ∀ c : k, algebraMap k (integral_span k) c ∈ E := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (integral_span k)]
    exact E.algebraMap_mem _
  have all_t_in_e : block_to_move k ∈ E := h_witness_2 (Set.mem_insert _ _)
  have hstab : ∀ σ : integral_span k ≃ₐ[L] integral_span k, ∀ x ∈ S.toSubring, σ x ∈ S.toSubring :=
    fun σ x hx => ring_hom_preserves_integral_closure (σ : integral_span k →+* integral_span k)
      (fun c => hfix _ (h_k_le_card c) σ) (hfix _ all_t_in_e σ) x hx
  let j : S.toSubring →+* S := S.toSubring.subtype.codRestrict S (fun x => x.2)
  let fr : S →+* S := (FiniteField.frobeniusAlgHom k S).toRingHom ^ (A * D).factorial
  have hfr : ∀ x : S, fr x = x ^ Q := frobenius_power_is_cardinality_power _
  let e : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp j
  let e' : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp (fr.comp j)
  have h_log_height_bound_16 : ∀ (x : S.toSubring) (c : L), (x : integral_span k) = algebraMap L (integral_span k) c →
      e x = e' x := by
    intro x c hxc
    obtain ⟨n, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).1 c.2
    let y : S := (j x) ^ (p ^ n)
    have h_y_witness : (y : integral_span k) ∈ E := by
      have hy : (y : integral_span k) = (c : integral_span k) ^ p ^ n := by
        rw [Subalgebra.coe_pow]
        exact congrArg (fun z => z ^ p ^ n) hxc
      rw [hy, ← hw]
      exact w.2
    have hyi := integral_closure_elements_are_integral_neron_group_law_main_theorems y.2
    have hres := frobenius_power_mod_maximal_ideal P f rational_in_zmultiples_implies_zero A D hfA hfP y hyi
      (minpoly_degree_bounded_by_finrank_neron_group_law_main_theorems E h_y_witness hyi)
    have h1 : (Ideal.Quotient.mk P (j x) ^ Q) ^ p ^ n = (Ideal.Quotient.mk P (j x)) ^ p ^ n := by
      rw [pow_right_comm, ← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.2 hres
    have h2 : Ideal.Quotient.mk P (j x) ^ Q = Ideal.Quotient.mk P (j x) :=
      iterateFrobenius_inj (S ⧸ P) p n
        (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1)
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr, map_pow]
    exact h2.symm
  obtain ⟨σ, hσ⟩ := hconj L (integral_span k) (S ⧸ P) S.toSubring hstab e e' h_log_height_bound_16
  refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => hfix _ (h_k_le_card c) σ), ?_,
    fun x hx => hstab σ x hx, ?_⟩
  · intro x hx
    exact hfix x (h_witness_2 hx) σ
  · intro x
    have h := hσ ⟨x.1, x.2⟩
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr] at h
    rw [← Ideal.Quotient.eq]
    exact h.symm

end h_section_15

theorem implication_galois_valuation_to_construction_neron_group_law_main_theorems_2 : implication_galois_valuation_to_construction_neron_group_law_main_theorems_3 := by
  intro hconj hloc k _ _ s N hs
  classical
  let E := IntermediateField.adjoin (RatFunc k) (insert (block_to_move k) s)
  have : Finite (insert (block_to_move k) s : Set (integral_span k)) := (hs.insert _).to_subtype
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfinj, hfb⟩ := exists_injective_family_of_minpolys k N
  choose b main_hypothesis_chain_two_unconditional h_second using hfb
  let A := Finset.univ.sup (fun i => (f i).natDegree)
  have hfA : ∀ i, (f i).natDegree ≤ A := fun i =>
    Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  have rational_in_zmultiples_implies_zero : ∀ i, f i ≠ 0 := fun i => by rw [h_second i]; exact minpoly.ne_zero (main_hypothesis_chain_two_unconditional i)
  have h_eq_aeval : ∀ i, 0 < (f i).natDegree := fun i => by
    rw [h_second i]; exact minpoly.natDegree_pos (main_hypothesis_chain_two_unconditional i)
  choose P prime_annihilator_max hfP using fun i => exists_maximal_ideal_containing_poly_root (h_eq_aeval i)
  have hL := fun i => hloc k (block_to_move k) (P i) (Or.inl rfl) (prime_annihilator_max i)
  choose c hc using fun i => (hL i).1 ⟨block_to_move k, generator_in_integral_closure⟩
  choose O hO hN using fun i => (hL i).2
  have h_witness_2 : insert (block_to_move k) s ⊆ E := IntermediateField.subset_adjoin _ _
  have hfr := fun i => @exists_frobenius_autofixing_set k _ _ hconj s E _ h_witness_2 (P i) (prime_annihilator_max i) (f i)
    (rational_in_zmultiples_implies_zero i) A (hfA i) (hfP i)
  choose φ h_phi_witness quasiconvex_descendant hφ using hfr
  have bounded_integral_power_and_root : ∀ i, Polynomial.aeval (c i : integral_span k) (f i) = 0 := by
    intro i
    let orbit_sum_ring_hom : padic_integral_closure (block_to_move k) := ⟨block_to_move k, generator_in_integral_closure⟩
    have aeval_in_k0 : Polynomial.aeval (c i) (f i) ∈ P i := by
      obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (c i) orbit_sum_ring_hom
        ((f i).map (algebraMap k (padic_integral_closure (block_to_move k))))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hr
      have hsplit : Polynomial.aeval (c i) (f i) =
          (Polynomial.aeval (c i) (f i) - Polynomial.aeval orbit_sum_ring_hom (f i)) +
            Polynomial.aeval orbit_sum_ring_hom (f i) := by
        ring
      rw [hsplit, hr]
      refine (P i).add_mem ((P i).mul_mem_right r ?_) (hfP i)
      have := (P i).neg_mem (hc i).2
      rwa [neg_sub] at this
    have halg : IsAlgebraic k ((Polynomial.aeval (c i) (f i) : padic_integral_closure (block_to_move k)) : integral_span k) := by
      rw [aeval_coercion_commutes_neron_group_law_main_theorems]
      exact ((mem_integralClosure_iff _ _).1 (adjoin_le_integralClosure (hc i).1.isIntegral
        (Polynomial.aeval_mem_adjoin_singleton k _))).isAlgebraic
    have h0 := prime_ideal_trivial_on_algebraic (prime_annihilator_max i).ne_top halg aeval_in_k0
    have := congrArg Subtype.val h0
    rwa [aeval_coercion_commutes_neron_group_law_main_theorems] at this
  have exists_orthogonal_nilpotent_element : ∀ i, f i = minpoly k (c i : integral_span k) := fun i =>
    minpoly.eq_of_irreducible_of_monic (by rw [h_second i]; exact minpoly.irreducible (main_hypothesis_chain_two_unconditional i))
      (bounded_integral_power_and_root i) (by rw [h_second i]; exact minpoly.monic (main_hypothesis_chain_two_unconditional i))
  refine ⟨(A * Module.finrank (RatFunc k) E).factorial, fun i => (c i : integral_span k), O, φ,
    Nat.factorial_pos _, ?_, fun i => ⟨(hc i).1, ?_, ?_, h_phi_witness i, ?_⟩⟩
  · intro i j hij
    apply hfinj
    rw [exists_orthogonal_nilpotent_element i, exists_orthogonal_nilpotent_element j]
    simp only at hij
    rw [hij]
  · intro y hy
    exact (hO i y).2 ⟨⟨y, hy⟩, 1, fun h => (prime_annihilator_max i).ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp⟩
  · exact (hN i (⟨block_to_move k, generator_in_integral_closure⟩ - c i)).2 (hc i).2
  · exact valuation_subring_frobenius_condition (P i) (O i) (hO i) (hN i) (φ i : integral_span k →+* integral_span k) _
      (quasiconvex_descendant i) (hφ i)

end bounded_height_framework.gaussian_theta_transformations.neron_group_law_main_theorems
