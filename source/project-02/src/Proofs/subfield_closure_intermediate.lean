import Proofs.fiberwise_factorization_shift
import Proofs.alg_indep_field_bound
import Proofs.hahn_series_basis_span
import Proofs.dedekind_from_aeval

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
open integral_covering_and_lifting discriminant_fiber_algebra

section Rational

variable {ι A : Type} [CommRing A] [Algebra ℂ A] {e : Module.Basis ι ℂ A} {K : Subfield ℂ}

private theorem e_j_satisfies (j : ι) : coeffs_in_subfield_discriminant_fiber_algebra e K (e j) := fun i => by
  classical
  rw [e.repr_self, Finsupp.single_apply]
  split_ifs
  exacts [K.one_mem, K.zero_mem]

private theorem mem_K_of_mul (hm : ∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K (e i * e j)) {y z : A} (hy : coeffs_in_subfield_discriminant_fiber_algebra e K y)
    (hz : coeffs_in_subfield_discriminant_fiber_algebra e K z) : coeffs_in_subfield_discriminant_fiber_algebra e K (y * z) := fun l => by
  rw [← e.linearCombination_repr y, ← e.linearCombination_repr z, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, Finset.sum_mul_sum]
  simp only [map_sum, Finsupp.finsetSum_apply]
  refine K.sum_mem fun i _ => K.sum_mem fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul]
  exact K.mul_mem (K.mul_mem (hy i) (hz j)) (hm i j l)

private theorem top_is_K_closed : ideal_generated_by_subfield_coeffs e K ⊤ := fun y _ => by
  rw [← e.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨Submodule.mem_top, e_j_satisfies i⟩)

private theorem K_closed_mul_of_ideals (hm : ∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K (e i * e j)) {I J : Ideal A}
    (hI : ideal_generated_by_subfield_coeffs e K I) (left_kernel_of_one_minus_eps : ideal_generated_by_subfield_coeffs e K J) : ideal_generated_by_subfield_coeffs e K (I * J) := fun y hy => by
  refine Submodule.mul_induction_on hy (fun a ha b hb => ?_) fun _ _ => Submodule.add_mem _
  have h := Submodule.mul_mem_mul (hI a ha) (left_kernel_of_one_minus_eps b hb)
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨u, hu, v, frame_derivative_formula, rfl⟩
  exact ⟨Ideal.mul_mem_mul hu.1 frame_derivative_formula.1, mem_K_of_mul hm hu.2 frame_derivative_formula.2⟩

private theorem K_closed_prod_kers (h₁ : coeffs_in_subfield_discriminant_fiber_algebra e K 1) (hm : ∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K (e i * e j))
    (l : List (A →ₐ[ℂ] ℂ)) (hl : ∀ x ∈ l, ∀ i, x (e i) ∈ K) :
    ideal_generated_by_subfield_coeffs e K (l.map fun x => RingHom.ker x).prod := by
  induction l with
  | nil => simpa [Ideal.one_eq_top] using top_is_K_closed
  | cons x l ih =>
    have hx := integral_closure_ker_powers_mul h₁ hm x x (hl x (by simp)) (hl x (by simp)) 1 0
    rw [pow_one, pow_zero, Ideal.one_eq_top, Ideal.mul_top] at hx
    rw [List.map_cons, List.prod_cons]
    exact K_closed_mul_of_ideals hm hx (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

end Rational

private theorem exists_intermediate_field_bounding_adjoin (K : Subfield ℂ) (s : Set ℂ) : ∃ K₁ : IntermediateField K ℂ,
    Algebra.trdeg K K₁ ≤ Cardinal.mk s ∧ ∀ z, IsAlgebraic (Algebra.adjoin K s) z → z ∈ K₁ := by
  let K₁ : IntermediateField K ℂ :=
    ((Subalgebra.algebraicClosure (Algebra.adjoin K s) ℂ).restrictScalars K).toIntermediateField
      fun _ hz => IsAlgebraic.inv hz
  refine ⟨K₁, ?_, fun z hz => hz⟩
  have : FaithfulSMul K K₁ := (faithfulSMul_iff_algebraMap_injective K K₁).2 (algebraMap K K₁).injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis K K₁
  have hi : AlgebraicIndependent K fun b : B => (b.1 : ℂ) := hB.1.map' (f := K₁.val) Subtype.val_injective
  have hsub : range (fun b : B => (b.1 : ℂ)) ⊆ (AlgebraicIndependent.matroid K ℂ).closure s := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨b, rfl⟩
    exact b.1.2
  have hind : (AlgebraicIndependent.matroid K ℂ).Indep (range fun b : B => (b.1 : ℂ)) := hi.to_subtype_range
  rw [← hB.cardinalMk_eq_trdeg, ← Cardinal.mk_range_eq _ hi.injective]
  exact (hind.cardinalMk_le_cRk_of_subset hsub).trans
    ((Matroid.cRk_closure _ _).trans_le (Matroid.cRk_le_cardinalMk _ _))

private theorem algebraic_element_from_nested_poly {K : Subfield ℂ} {s : Set ℂ} {t z : ℂ} (ht : t ∈ Algebra.adjoin K s)
    {p : ℂ[X][X]} (hp : p.Monic) (hK : ∀ m n, (p.coeff m).coeff n ∈ K) (hz : p.eval₂ (evalRingHom t) z = 0) :
    IsAlgebraic (Algebra.adjoin K s) z := by
  have hl : p.map (evalRingHom t) ∈ lifts (algebraMap (Algebra.adjoin K s) ℂ) := by
    refine (lifts_iff_coeff_lifts _).2 fun m => ⟨⟨(p.map (evalRingHom t)).coeff m, ?_⟩, rfl⟩
    rw [coeff_map, coe_evalRingHom, eval_eq_sum_range]
    exact sum_mem fun n _ => mul_mem (Subalgebra.algebraMap_mem _ (⟨_, hK m n⟩ : K)) (pow_mem ht n)
  obtain ⟨q, hq, -, hm⟩ := lifts_and_natDegree_eq_and_monic hl (hp.map _)
  exact IsIntegral.isAlgebraic ⟨q, hm, by rw [← eval_map, hq, eval_map, hz]⟩

private theorem countable_subfield_with_finite_trdeg_approximation {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι]
    (e : Module.Basis ι ℂ A) (ψ : A)
    (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0) (t : ℂ) :
    ∃ K₀ : Subfield ℂ, (K₀ : Set ℂ).Countable ∧ coeffs_in_subfield_discriminant_fiber_algebra e K₀ 1 ∧ (∀ i j, coeffs_in_subfield_discriminant_fiber_algebra e K₀ (e i * e j)) ∧
      ∀ U : Set ℂ, U.Finite → ∃ K₁ : IntermediateField K₀ ℂ, Algebra.trdeg K₀ K₁ ≤ U.ncard ∧
        ∀ x : A →ₐ[ℂ] ℂ, (x ψ = t ∨ x ψ ∈ U) → ∀ i, x (e i) ∈ K₁ := by
  choose p hp hp0 using fun i => hψ (e i)
  let G : Set ℂ := range (e.repr 1) ∪ range (fun q : ι × ι × ι => e.repr (e q.1 * e q.2.1) q.2.2) ∪
    range (fun q : ι × ℕ × ℕ => ((p q.1).coeff q.2.1).coeff q.2.2) ∪ {t}
  have hG : G.Countable :=
    (((countable_range _).union (countable_range _)).union (countable_range _)).union (countable_singleton t)
  refine ⟨Subfield.closure G, Cardinal.le_aleph0_iff_set_countable.1 ((Subfield.cardinalMk_closure_le_max G).trans
    (max_le (Cardinal.le_aleph0_iff_set_countable.2 hG) le_rfl)),
    fun i => Subfield.subset_closure (.inl (.inl (.inl ⟨i, rfl⟩))),
    fun i j l => Subfield.subset_closure (.inl (.inl (.inr ⟨(i, j, l), rfl⟩))), fun U hU => ?_⟩
  obtain ⟨K₁, h₁, h₂⟩ := exists_intermediate_field_bounding_adjoin (Subfield.closure G) U
  refine ⟨K₁, h₁.trans_eq (Set.cast_ncard hU).symm, fun x hx i => h₂ _ (algebraic_element_from_nested_poly (t := x ψ) ?_ (hp i)
    (fun m n => Subfield.subset_closure (.inl (.inr ⟨(i, m, n), rfl⟩))) ?_)⟩
  · rcases hx with hx | hx
    · rw [hx]
      exact Subalgebra.algebraMap_mem _ (⟨t, Subfield.subset_closure (.inr rfl)⟩ : Subfield.closure G)
    · exact Algebra.subset_adjoin hx
  · have h := congrArg x.toRingHom (hp0 i)
    rw [hom_eval₂, map_zero] at h
    convert h using 2
    ext <;> simp

private theorem basis_element_not_in_kernel_product (valuation_to_absolute_value_valuation_norm_height_bounds : basis_element_not_in_span) {ι A : Type} [CommRing A] [Algebra ℂ A] [Countable ι]
    (e : Module.Basis ι ℂ A) (ψ : A)
    (hψ : ∀ y : A, ∃ p : ℂ[X][X], p.Monic ∧ p.eval₂ (aeval ψ : ℂ[X] →ₐ[ℂ] A).toRingHom y = 0) (t : ℂ)
    (s : Finset ι) (i₀ : ι) : ∃ a : s → ℂ, ∀ (l : List (A →ₐ[ℂ] ℂ)) (U : Set ℂ) (c : ℕ), U.Finite → U.ncard < c →
      (∀ x ∈ l, x ψ = t ∨ x ψ ∈ U) → Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = (c + 1 : ℕ) →
      Subalgebra.toSubmodule (fiber_marginal_sum (l.map fun x => RingHom.ker x).prod) ⊔ Submodule.span ℂ (e '' s) = ⊤ →
      ∀ β : ℂ, e i₀ + ∑ i : s, a i • e i - algebraMap ℂ A β ∉ (l.map fun x => RingHom.ker x).prod := by
  obtain ⟨K₀, hK, h₁, hm, hS⟩ := countable_subfield_with_finite_trdeg_approximation e ψ hψ t
  obtain ⟨a, ha⟩ := exists_algebraic_independent_family_over_countable_subfield K₀ hK s
  refine ⟨a, fun l U c hU hUc hl hr hsup β hβ => ?_⟩
  obtain ⟨K₁, pred_trace, hx⟩ := hS U hU
  have hle : ∀ y, coeffs_in_subfield_discriminant_fiber_algebra e K₀ y → coeffs_in_subfield_discriminant_fiber_algebra e K₁.toSubfield y := fun y hy i => K₁.algebraMap_mem ⟨_, hy i⟩
  have h_deformation := integral_closure_span_complement (hle _ h₁) (K_closed_prod_kers (hle _ h₁)
    (fun i j => hle _ (hm i j)) l fun y hy => hx y (hl y hy))
  refine valuation_to_absolute_value_valuation_norm_height_bounds ι A e K₀ K₁ {w | w ∈ fiber_marginal_sum (l.map fun x => RingHom.ker x).prod ∧ coeffs_in_subfield_discriminant_fiber_algebra e K₁.toSubfield w}
    s i₀ a c ha (fun w hw => hw.2) (pred_trace.trans_lt (by exact_mod_cast hUc))
    (by rw [h_deformation, rank_quotient_complement_subalgebra hr]) (by rw [h_deformation, hsup]) ?_
  rw [h_deformation]
  exact subalgebra_complement_mem_iff.2 ⟨β, hβ⟩

private theorem distinct_kernels_coprime {A : Type} [CommRing A] [Algebra ℂ A] {x y : A →ₐ[ℂ] ℂ} (h : x ≠ y) :
    IsCoprime (RingHom.ker x) (RingHom.ker y) := by
  have hmax : ∀ z : A →ₐ[ℂ] ℂ, (RingHom.ker z).IsMaximal := fun z =>
    RingHom.ker_isMaximal_of_surjective z fun c => ⟨algebraMap ℂ A c, by simp⟩
  refine Ideal.isCoprime_iff_sup_eq.2 ((hmax x).coprime_of_ne (hmax y) fun hk => h (AlgHom.ext fun w => ?_))
  have hw : w - algebraMap ℂ A (x w) ∈ RingHom.ker x := by simp [RingHom.mem_ker]
  rw [hk, RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hw
  exact hw.symm

theorem main_result_implies_rank_injectivity : implies_rank_and_injectivity := by
  intro E co g k C x f hC hn hk hf
  have cl := E.lattice_reduction_axioms
  have product_gaussian_measure := E.subalgebra_genus_properties_2
  have fl := E.disc_and_sep
  obtain ⟨e, he⟩ := exists_power_basis cl hC
  have hA := product_gaussian_measure.1 g C hC
  have sieve_nonzero_cond : ∀ j, 2 * g ≤ j → j ∉ C.cardinality_delta_norm_bounds := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have h_nat_degree_bound_3 : ∀ j (hj : 2 * g ≤ j), leading_term_at_k j (e ⟨j, sieve_nonzero_cond j hj⟩).1 := fun j hj => by
    simpa using valuation_preserved_by_linear_combination cl hC e he hj (sieve_nonzero_cond j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (h_nat_degree_bound_3 k (by omega)) (h_nat_degree_bound_3 (k + 1) (by omega))
  have hr := (co _ k _ b₀ hb₀ hn).1
  obtain ⟨⟨b₁, hb₁⟩, -⟩ := fl _ g (k + 1) f _ hA (by omega) hf (h_nat_degree_bound_3 (k + 2) (by omega))
  obtain ⟨a, ha⟩ := basis_element_not_in_kernel_product E.avoid e f hb₁.exists_element_with_property_j (x f)
    ((Finset.range k).subtype (· ∉ C.cardinality_delta_norm_bounds)) ⟨k, sieve_nonzero_cond k (by omega)⟩
  have hφ := valuation_preserved_by_linear_combination cl hC e he (by omega) (sieve_nonzero_cond k (by omega)) a
  set φ : C.ring := e ⟨k, sieve_nonzero_cond k (by omega)⟩ + ∑ i, a i • e i with phi_def
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k φ _ hA (by omega) hφ (h_nat_degree_bound_3 (k + 1) (by omega))
  have key : ∀ (l : List (C.ring →ₐ[ℂ] ℂ)) (U : Set ℂ) (c : ℕ), U.Finite → U.ncard < c → c ≤ 2 →
      (∀ y ∈ l, y f = x f ∨ y f ∈ U) → l.length = c + 1 →
        φ - algebraMap ℂ C.ring (x φ) ∉ (l.map fun y => RingHom.ker y).prod := by
    intro l U c hU hUc norm_inv_two_complex_le_one hl hlen
    have hrk : Module.rank ℂ (C.ring ⧸ (l.map fun y => RingHom.ker y).prod) = (c + 1 : ℕ) := by rw [hr l, hlen]
    exact ha l U c hU hUc hl hrk
      (span_plus_subalgebra_is_top cl product_gaussian_measure hC e he _ (rank_quotient_complement_subalgebra hrk) (by omega) (by omega)) _
  have hmem : ∀ y ∈ adjoin_element_of_sequence φ (x φ), φ - algebraMap ℂ C.ring (x φ) ∈ RingHom.ker y := fun y hy => by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, show y φ = x φ from hy, Algebra.algebraMap_self_apply, sub_self]
  have hx : x ∈ adjoin_element_of_sequence φ (x φ) := rfl
  refine ⟨φ, hφ, ?_, ?_⟩
  · by_contra hlt
    obtain ⟨z, hz⟩ := (co _ k φ b hb hn).2 (x φ) (not_le.1 hlt)
    by_cases hzx : z = x
    · subst hzx
      exact key [z, z] ∅ 1 finite_empty (by simp) (by norm_num) (by simp) rfl (by simpa [pow_two] using hz)
    · refine key [x, z, z] {z f} 2 (finite_singleton _) (by simp) le_rfl (by simp) rfl ?_
      have h := Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (distinct_kernels_coprime (Ne.symm hzx)).pow_right)
        (I := RingHom.ker x) (J := RingHom.ker z ^ 2)
      simpa [← pow_two, h] using And.intro (hmem x hx) hz
  · intro y hy y' hy' h_eval_pair
    by_contra kernel_nonzero
    by_cases hyx : y = x
    · subst hyx
      refine key [y, y'] ∅ 1 finite_empty (by simp) (by norm_num) (by simp [h_eval_pair]) rfl ?_
      simpa [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (distinct_kernels_coprime kernel_nonzero))]
        using And.intro (hmem y hy) (hmem y' hy')
    by_cases hyx' : y' = x
    · subst hyx'
      refine key [y', y] ∅ 1 finite_empty (by simp) (by norm_num) (by simp [h_eval_pair]) rfl ?_
      simpa [Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (distinct_kernels_coprime (Ne.symm kernel_nonzero)))]
        using And.intro (hmem y' hy') (hmem y hy)
    refine key [x, y, y'] {y f} 2 (finite_singleton _) (by simp) le_rfl (by simp [h_eval_pair]) rfl ?_
    have h₁ := Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1 (distinct_kernels_coprime kernel_nonzero))
    have h₂ := Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.1
      ((distinct_kernels_coprime (Ne.symm hyx)).mul_right (distinct_kernels_coprime (Ne.symm hyx'))))
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [h₂, h₁]
    exact ⟨hmem x hx, hmem y hy, hmem y' hy'⟩

end bounded_height_framework.height_bound_conjectures_2.resolution_approximation_system.analytic_shift_and_subalgebra
