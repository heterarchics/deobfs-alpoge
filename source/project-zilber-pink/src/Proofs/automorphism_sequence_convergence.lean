import Proofs.galois_descent_twist_analytic
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_descent_framework.automorphism_sequence_extension
open Polynomial Filter Topology

abbrev bound_composed := algebraicClosure ℚ ℂ

theorem shift {bound_composed : Type} [Field bound_composed] [Algebra bound_composed ℂ] {ι : Type} (v : ι → ℂ) (boolean_component_weight : IsTranscendenceBasis bound_composed v) (q : bound_composed) :
    ∃ σ : ℂ ≃+* ℂ, (∀ a : bound_composed, σ (algebraMap bound_composed ℂ a) = algebraMap bound_composed ℂ a) ∧ ∀ i, σ (v i) = v i + algebraMap bound_composed ℂ q := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v boolean_component_weight
  let e := boolean_component_weight.1.aevalEquiv
  let sh : MvPolynomial ι bound_composed ≃ₐ[bound_composed] MvPolynomial ι bound_composed := AlgEquiv.ofAlgHom
    (MvPolynomial.aeval fun i => MvPolynomial.X i + MvPolynomial.C q) (MvPolynomial.aeval fun i => MvPolynomial.X i - MvPolynomial.C q)
    (by ext i : 1; simp) (by ext i : 1; simp)
  let τ := e.symm.trans (sh.trans e)
  have key : ∀ p, IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv (MvPolynomial.aeval v p) = MvPolynomial.aeval v (sh p) := fun p => by
    rw [← boolean_component_weight.1.algebraMap_aevalEquiv p, IsAlgClosure.equivOfEquiv_algebraMap, ← boolean_component_weight.1.algebraMap_aevalEquiv (sh p)]
    congr 1
    show e (sh (e.symm (e p))) = e (sh p)
    rw [e.symm_apply_apply]
  generalize IsAlgClosure.equivOfEquiv ℂ ℂ τ.toRingEquiv = σ at key
  refine ⟨σ, fun a => ?_, fun i => ?_⟩
  · have := key (algebraMap _ _ a)
    rwa [sh.commutes, (MvPolynomial.aeval v).commutes] at this
  · have := key (MvPolynomial.X i)
    have h1 : sh (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C q := MvPolynomial.aeval_X _ _
    rwa [h1, map_add, MvPolynomial.aeval_X, MvPolynomial.aeval_C] at this

def structure_good_function (σ : ℕ → ℂ ≃+* ℂ) : Subfield ℂ where
  carrier := {w | Tendsto (fun n => σ n w) atTop (𝓝 w)}
  mul_mem' := fun {a b} ha hb => by
    show Tendsto (fun n => σ n (a * b)) atTop _
    simpa only [map_mul] using Tendsto.mul ha hb
  one_mem' := by
    show Tendsto (fun n => σ n 1) atTop _
    simpa only [map_one] using tendsto_const_nhds
  add_mem' := fun {a b} ha hb => by
    show Tendsto (fun n => σ n (a + b)) atTop _
    simpa only [map_add] using Tendsto.add ha hb
  zero_mem' := by
    show Tendsto (fun n => σ n 0) atTop _
    simpa only [map_zero] using tendsto_const_nhds
  neg_mem' := fun {a} ha => by
    show Tendsto (fun n => σ n (-a)) atTop _
    simpa only [map_neg] using Tendsto.neg ha
  inv_mem' := fun a ha => by
    show Tendsto (fun n => σ n a⁻¹) atTop _
    by_cases h : a = 0
    · simpa only [h, inv_zero, map_zero] using tendsto_const_nhds
    · simpa only [map_inv₀] using Tendsto.inv₀ ha h

theorem mem_fixed_convergent_subfield_iff {σ : ℕ → ℂ ≃+* ℂ} {w : ℂ} : w ∈ structure_good_function σ ↔ Tendsto (fun n => σ n w) atTop (𝓝 w) := Iff.rfl

theorem is_algebraic_mono {R : Type} [CommRing R] [Algebra R ℂ] (hi : Function.Injective (algebraMap R ℂ)) (E : Subfield ℂ)
    (h : ∀ r, algebraMap R ℂ r ∈ E) (ha : Algebra.IsAlgebraic R ℂ) : Algebra.IsAlgebraic E ℂ := ⟨fun w => by
  obtain ⟨p, hp, h0⟩ := ha.isAlgebraic w
  let f : R →+* E := (algebraMap R ℂ).codRestrict E h
  have hf : Function.Injective f := fun a b hab => hi (congrArg Subtype.val hab)
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp, ?_⟩
  rw [aeval_def, eval₂_map]; exact h0⟩

theorem approximate_function (σ : ℕ → ℂ ≃+* ℂ) (h : Algebra.IsAlgebraic (structure_good_function σ) ℂ) (α : ℂ) :
    ∃ σ' : ℕ → ℂ ≃+* ℂ, (∀ w ∈ structure_good_function σ, ∀ n, σ' n w = σ n w) ∧ α ∈ structure_good_function σ' := by
  classical
  haveI : IsAlgClosure (structure_good_function σ) ℂ := ⟨inferInstance, h⟩
  have hint : IsIntegral (structure_good_function σ) α := (h.isAlgebraic α).isIntegral
  set P := (minpoly (structure_good_function σ) α).map (algebraMap (structure_good_function σ) ℂ) with hP
  have hm : P.Monic := (minpoly.monic hint).map _
  have hα : P.eval α = 0 := by rw [hP, eval_map, ← aeval_def, minpoly.aeval]
  have h_witness_1 : α ∈ P.roots.toFinset := Multiset.mem_toFinset.2 ((mem_roots hm.ne_zero).2 hα)
  have H_product_rule : (P.roots.map fun r => X - C r).prod = P :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have hg : Tendsto (fun n => (P.map (σ n).toRingHom).eval α) atTop (𝓝 0) := by
    rw [← hα, eval_eq_sum_range]
    refine (tendsto_finset_sum (Finset.range (P.natDegree + 1)) fun i _ =>
      Tendsto.mul_const (α ^ i) (mem_fixed_convergent_subfield_iff.1 (show P.coeff i ∈ structure_good_function σ by rw [hP, coeff_map]; exact Subtype.coe_prop _))).congr fun n => ?_
    rw [eval_map, eval₂_eq_sum_range]; rfl
  have boolean_component_weight : ∀ n, (P.map (σ n).toRingHom).eval α = (P.roots.map fun r => α - σ n r).prod := fun n => by
    conv_lhs => rw [← H_product_rule]
    rw [Polynomial.map_multiset_prod, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  choose r hr exists_orthogonal_nilpotent_element using fun n => Finset.exists_min_image P.roots.toFinset (fun r => ‖α - σ n r‖₊) ⟨α, h_witness_1⟩
  have hb : ∀ n, ‖α - σ n (r n)‖₊ ^ Multiset.card P.roots ≤ ‖(P.map (σ n).toRingHom).eval α‖₊ := fun n => by
    have h1 : ‖(P.roots.map fun r => α - σ n r).prod‖₊ = (P.roots.map fun r => ‖α - σ n r‖₊).prod := by
      have := map_multiset_prod (nnnormHom : ℂ →*₀ NNReal) (P.roots.map fun r => α - σ n r)
      rw [Multiset.map_map] at this; exact this
    rw [boolean_component_weight, h1, ← Multiset.card_map (fun r => ‖α - σ n r‖₊)]
    refine Multiset.pow_card_le_prod fun x hx => ?_
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact exists_orthogonal_nilpotent_element n y (Multiset.mem_toFinset.2 hy)
  have hρ : ∀ n, ∃ ρ : ℂ ≃ₐ[structure_good_function σ] ℂ, ρ α = r n := fun n => by
    refine minpoly.exists_algEquiv_of_root' (h.isAlgebraic α) ?_
    have := (mem_roots hm.ne_zero).1 (Multiset.mem_toFinset.1 (hr n))
    rwa [IsRoot.def, hP, eval_map, ← aeval_def] at this
  choose ρ hρ using hρ
  refine ⟨fun n => (ρ n).toRingEquiv.trans (σ n), fun w hw n => congrArg (σ n) ((ρ n).commutes ⟨w, hw⟩), ?_⟩
  rw [mem_fixed_convergent_subfield_iff, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hg _ (pow_pos hε (Multiset.card P.roots))] with n hn
  show dist (σ n (ρ n α)) α < ε
  rw [hρ, dist_comm, dist_eq_norm]
  rw [dist_zero_right] at hn
  refine lt_of_pow_lt_pow_left₀ (Multiset.card P.roots) hε.le (lt_of_le_of_lt ?_ hn)
  exact_mod_cast hb n

theorem step_family (σ : ℕ → ℂ ≃+* ℂ) (h : Algebra.IsAlgebraic (structure_good_function σ) ℂ) (b : Finset ℂ) :
    ∃ σ' : ℕ → ℂ ≃+* ℂ, (∀ w ∈ structure_good_function σ, ∀ n, σ' n w = σ n w) ∧ ∀ w ∈ b, w ∈ structure_good_function σ' := by
  classical
  have up : ∀ s s' : ℕ → ℂ ≃+* ℂ, (∀ w ∈ structure_good_function s, ∀ n, s' n w = s n w) → ∀ w ∈ structure_good_function s, w ∈ structure_good_function s' := fun s s' hs w hw =>
    (mem_fixed_convergent_subfield_iff.1 hw).congr fun n => (hs w hw n).symm
  induction b using Finset.induction_on with
  | empty => exact ⟨σ, fun _ _ _ => rfl, by simp⟩
  | insert a b _ ih =>
    obtain ⟨s, hs, hb⟩ := ih
    obtain ⟨s', hs', ha⟩ := approximate_function s (is_algebraic_mono (R := structure_good_function σ) Subtype.val_injective _ (fun r => up σ s hs r.1 r.2) h) a
    refine ⟨s', fun w hw n => (hs' w (up σ s hs w hw) n).trans (hs w hw n), fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ha
    · exact up s s' hs' w (hb w hw)

theorem Z_satisfies_relation : fixed_field_is_algebraic := by
  intro z hz
  by_contra h
  have ht : Transcendental bound_composed z := fun ha => h (isIntegral_trans (R := ℚ) (A := bound_composed) z ha.isIntegral).isAlgebraic
  have hi : AlgebraicIndepOn bound_composed id ({z} : Set ℂ) := by
    rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]; exact ht
  obtain ⟨T, hypothesis_z, hT⟩ := exists_isTranscendenceBasis_superset hi
  choose σ h_coeff_eq_15 h2 using fun n : ℕ => shift _ hT (1 / ((n : bound_composed) + 1))
  have h1 : ∀ n (a : bound_composed), σ n (a : ℂ) = a := h_coeff_eq_15
  have h3 : ∀ n (i : T), σ n i = i + 1 / ((n : ℂ) + 1) := fun n i => by
    have := h2 n i
    rwa [map_div₀, map_add, map_one, map_natCast] at this
  have hq : Tendsto (fun n : ℕ => 1 / ((n : ℂ) + 1)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine this.congr fun n => ?_
    simp
  have hk : ∀ a : bound_composed, (a : ℂ) ∈ structure_good_function σ := fun a => by
    rw [mem_fixed_convergent_subfield_iff]; simpa only [h1] using tendsto_const_nhds
  have h_t : ∀ i : T, (i : ℂ) ∈ structure_good_function σ := fun i => by
    rw [mem_fixed_convergent_subfield_iff]; simpa only [h3, add_zero] using hq.const_add (i : ℂ)
  have ha : Algebra.IsAlgebraic (structure_good_function σ) ℂ := by
    refine is_algebraic_mono (R := Algebra.adjoin bound_composed (Set.range (Subtype.val : T → ℂ))) Subtype.val_injective _ ?_ hT.isAlgebraic
    rintro ⟨w, hw⟩
    show w ∈ structure_good_function σ
    induction hw using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h_t i
    | algebraMap q => exact hk q
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [fiber_norm_scaling, inf_comm, eventually_inf_principal] at hz
  obtain ⟨b, hb⟩ := (mem_iInf_finite _).1 hz
  obtain ⟨s, hs, quadratic_form_bound_by_rank⟩ := step_family σ ha b
  have hl : Tendsto s atTop (⨅ w ∈ b, comap (fun σ : ℂ ≃+* ℂ => σ w) (𝓝 w)) :=
    tendsto_iInf.2 fun w => tendsto_iInf.2 fun hw => tendsto_comap_iff.2 (quadratic_form_bound_by_rank w hw)
  obtain ⟨n, hn⟩ := (hl.eventually hb).exists
  have h4 : s n z = z := hn fun w hw => (hs w (hk ⟨w, mem_algebraicClosure_iff.2 hw⟩) n).trans (h1 n ⟨w, mem_algebraicClosure_iff.2 hw⟩)
  have h5 := (hs z (h_t ⟨z, hypothesis_z rfl⟩) n).trans (h3 n ⟨z, hypothesis_z rfl⟩)
  rw [h4] at h5
  have reduction_coordinate_height_dichotomy : (1 : ℂ) / ((n : ℂ) + 1) = 0 := by linear_combination -h5
  exact one_div_ne_zero (Nat.cast_add_one_ne_zero n) reduction_coordinate_height_dichotomy

end almost_complex_lattice_automorphic.galois_descent_framework.automorphism_sequence_extension
