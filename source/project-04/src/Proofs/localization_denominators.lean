import Proofs.hypothesis_chain_props

namespace bounded_height_framework.height_bound_conjectures_2.adelic_structure

open bounded_height_framework.V.extended_scheme_height_properties

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma subalgebra_elem_in_prime_ideal {A : Subalgebra k K} (q : PrimeSpectrum A) {x : K} (hx : x ∈ A) :
    x ∈ subalgebra_localization_denominators A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), by simpa using hx⟩

private lemma localization_add_closed {A : Subalgebra k K} (q : PrimeSpectrum A) {x y : K}
    (hx : x ∈ subalgebra_localization_denominators A q) (hy : y ∈ subalgebra_localization_denominators A q) : x + y ∈ subalgebra_localization_denominators A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨t, ht, h_bound_76⟩ := hy
  refine ⟨s * t, fun h => (q.isPrime.mem_or_mem h).elim hs ht, ?_⟩
  have h : ((s * t : A) : K) * (x + y) = (t : K) * ((s : K) * x) + (s : K) * ((t : K) * y) := by
    push_cast
    ring
  rw [h]
  exact A.add_mem (A.mul_mem t.2 hsx) (A.mul_mem s.2 h_bound_76)

private lemma prime_ideal_mul_closed {A : Subalgebra k K} (q : PrimeSpectrum A) {a x : K} (ha : a ∈ A)
    (hx : x ∈ subalgebra_localization_denominators A q) : a * x ∈ subalgebra_localization_denominators A q := by
  obtain ⟨s, hs, hsx⟩ := hx
  exact ⟨s, hs, by rw [mul_left_comm]; exact A.mul_mem ha hsx⟩

private lemma nonzero_outside_prime {A : Subalgebra k K} (q : PrimeSpectrum A) {s : A}
    (hs : s ∉ q.asIdeal) : (s : K) ≠ 0 := fun h =>
  hs (by rw [show s = 0 from Subtype.ext h]; exact q.asIdeal.zero_mem)

private lemma localization_finite_denominators (hA : property_localization) {A : Subalgebra k K}
    (q : PrimeSpectrum A) {ι : Type} [Fintype ι] (f : ι → K) (hf : ∀ i, f i ∈ subalgebra_localization_denominators A q) :
    ∃ s : A, s ∉ q.asIdeal ∧ ∀ i, f i ∈ adjoin_inverse_eval A s := by
  classical
  choose b hb hbf using hf
  have H_product_rule : (∏ i, b i) ∉ q.asIdeal := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := q.isPrime)).1 h
    exact hb i hi
  refine ⟨∏ i, b i, H_product_rule, fun i => ?_⟩
  refine ((hA k K A _ (∏ i, b i).2 (nonzero_outside_prime q H_product_rule)).1 (f i)).2 ⟨1, ?_⟩
  rw [pow_one, ← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), Subalgebra.coe_mul,
    mul_comm ((b i : A) : K), mul_assoc]
  exact A.mul_mem (SetLike.coe_mem _) (hbf i)

private lemma kaehler_differential_adjoin_span {S : Subalgebra k K} {n : ℕ} (z : Fin n → K)
    {T : Set K} (hTS : Algebra.adjoin k T ≤ S)
    (hT : ∀ t ∈ T, ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K t = ∑ i, c i • KaehlerDifferential.D k K (z i))
    {x : K} (hx : x ∈ Algebra.adjoin k T) : ∃ c : Fin n → K, (∀ i, c i ∈ S) ∧
      KaehlerDifferential.D k K x = ∑ i, c i • KaehlerDifferential.D k K (z i) := by
  induction hx using Algebra.adjoin_induction with
  | mem t ht => exact hT t ht
  | algebraMap r => exact ⟨0, fun _ => S.zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, h_entropy_bound_5⟩ := hx
    obtain ⟨c', hc', h_obtain_witness⟩ := hy
    exact ⟨c + c', fun i => S.add_mem (hc i) (hc' i), by
      simp [h_entropy_bound_5, h_obtain_witness, add_smul, Finset.sum_add_distrib]⟩
  | mul x y hxm integrality_result_2 hx hy =>
    obtain ⟨c, hc, h_entropy_bound_5⟩ := hx
    obtain ⟨c', hc', h_obtain_witness⟩ := hy
    refine ⟨fun i => x * c' i + y * c i,
      fun i => S.add_mem (S.mul_mem (hTS hxm) (hc' i)) (S.mul_mem (hTS integrality_result_2) (hc i)), ?_⟩
    rw [Derivation.leibniz, h_entropy_bound_5, h_obtain_witness, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [add_smul, mul_smul, mul_smul]

theorem gamma_decomposition_valuation_comparison : prop_a_implies_b_discriminant_height_main := by
  intro hA k K _ _ _ n d y A q z a hfg hL
  classical
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hfg
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨G, hG⟩ := hfg
  have a_jl_decomposition : ∀ x ∈ A, x ∈ subalgebra_localization_denominators A q := fun x hx => subalgebra_elem_in_prime_ideal q hx
  have h_ga_le_as : ∀ g : G, (g : K) ∈ A := fun g => hG ▸ Algebra.subset_adjoin g.2
  choose c supported_by_k h_entropy_bound_5 using fun g : G => hL.span g (a_jl_decomposition _ (h_ga_le_as g))
  let m : Fin n → K := fun i => (∏ j ∈ Finset.univ.erase i, z j) / z i
  let J : Fin n → Ideal A := fun i =>
    { carrier := {x | (x : K) * m i ∈ subalgebra_localization_denominators A q}
      add_mem' := fun {x y} hx hy => by
        simpa only [Set.mem_ofPred_eq, Subalgebra.coe_add, add_mul] using localization_add_closed q hx hy
      zero_mem' := by simpa using a_jl_decomposition 0 A.zero_mem
      smul_mem' := fun r x hx => by
        simpa only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, mul_assoc] using
          prime_ideal_mul_closed q r.2 hx }
  choose all_elements h_subspace_bound_2 using fun i => IsNoetherian.noetherian (J i)
  have term_ygpxyl : ∀ i, ∀ g ∈ all_elements i, (g : K) / z i ∈ subalgebra_localization_denominators A q := fun i g hg => by
    have gj_nonneg : g ∈ J i := h_subspace_bound_2 i ▸ Ideal.subset_span hg
    exact hL.coprime i g (a_jl_decomposition _ g.2) (by rw [mul_div_assoc]; exact gj_nonneg)
  obtain ⟨l, hl, opaque_theorem_in_namespace_Y, sieve_nonzero_cond, hmono⟩ := hL.monomial
  let f : Fin n ⊕ (G × Fin n) ⊕ (Σ i, all_elements i) ⊕ Fin d ⊕ Bool → K :=
    Sum.elim z (Sum.elim (fun p => c p.1 p.2) (Sum.elim (fun p => (p.2 : K) / z p.1)
      (Sum.elim (fun j => y j / y l) fun b => cond b
        (distance_p1X_2L (fun j => y j / y l) / ∏ i, z i ^ a i) ((∏ i, z i ^ a i) / distance_p1X_2L fun j => y j / y l))))
  have hf : ∀ x, f x ∈ subalgebra_localization_denominators A q := by
    rintro (i | ⟨g, i⟩ | ⟨i, g⟩ | j | (_ | _))
    · exact (hL.mem i).1
    · exact supported_by_k g i
    · exact term_ygpxyl i g g.2
    · exact opaque_theorem_in_namespace_Y j
    · exact hmono
    · exact sieve_nonzero_cond
  obtain ⟨s, hsq, hs⟩ := localization_finite_denominators hA q f hf
  have hs0 : (s : K) ≠ 0 := nonzero_outside_prime q hsq
  have h_submodule_le := (hA k K A s s.2 hs0).1
  have analytic_bound : ∀ x ∈ A, x ∈ adjoin_inverse_eval A s := fun x hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)
  have hinv : (s : K)⁻¹ ∈ adjoin_inverse_eval A s := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_ideal_span_3 : ∀ x ∈ A, ∃ e : Fin n → K, (∀ i, e i ∈ adjoin_inverse_eval A s) ∧
      KaehlerDifferential.D k K x = ∑ i, e i • KaehlerDifferential.D k K (z i) := by
    intro x hx
    rw [← hG] at hx
    refine kaehler_differential_adjoin_span z (by rw [hG]; exact fun x hx => analytic_bound x hx)
      (fun t ht => ⟨c ⟨t, ht⟩, fun i => hs (.inr (.inl (⟨t, ht⟩, i))), h_entropy_bound_5 ⟨t, ht⟩⟩) hx
  refine ⟨s, hsq, ⟨fun i => ⟨hs (.inl i), (hL.mem i).2⟩, fun w hw => ?_, fun i w hw h_wm_formula => ?_,
    ⟨l, hl, fun j => hs (.inr (.inr (.inr (.inl j)))), hs (.inr (.inr (.inr (.inr true)))),
      hs (.inr (.inr (.inr (.inr false))))⟩⟩⟩
  · refine kaehler_differential_adjoin_span z le_rfl ?_ hw
    rintro t (rfl | ht)
    · obtain ⟨e, he, h_le_degree⟩ := h_ideal_span_3 s s.2
      refine ⟨fun i => -((s : K)⁻¹ ^ 2) * e i,
        fun i => mul_mem (neg_mem (pow_mem hinv 2)) (he i), ?_⟩
      rw [Derivation.leibniz_inv, h_le_degree, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => (mul_smul _ _ _).symm
    · exact h_ideal_span_3 t ht
  · obtain ⟨e, he⟩ := (h_submodule_le w).1 hw
    obtain ⟨e', coroot_commutes_with_other_e⟩ := (h_submodule_le _).1 h_wm_formula
    have h_u_leq_abs_a : (s : K) ^ (e + e') * w ∈ A := by
      rw [pow_add, mul_comm ((s : K) ^ e), mul_assoc]
      exact A.mul_mem (A.pow_mem s.2 e') he
    let u : A := ⟨(s : K) ^ (e + e') * w, h_u_leq_abs_a⟩
    have hu : u ∈ J i := by
      show (s : K) ^ (e + e') * w * m i ∈ subalgebra_localization_denominators A q
      refine a_jl_decomposition _ ?_
      have h : (s : K) ^ (e + e') * w * m i =
          (s : K) ^ e * ((s : K) ^ e' * (w * (∏ j ∈ Finset.univ.erase i, z j) / z i)) := by
        simp only [m]
        ring
      rw [h]
      exact A.mul_mem (A.pow_mem s.2 e) coroot_commutes_with_other_e
    rw [← h_subspace_bound_2 i] at hu
    have key : ∀ x ∈ Ideal.span (all_elements i : Set A), (x : K) / z i ∈ adjoin_inverse_eval A s := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact hs (.inr (.inr (.inl ⟨i, x, hx⟩)))
      | zero => simp
      | add x y _ _ hx hy => simpa only [Subalgebra.coe_add, add_div] using add_mem hx hy
      | smul r x _ hx =>
        simpa only [smul_eq_mul, Subalgebra.coe_mul, mul_div_assoc] using mul_mem (analytic_bound _ r.2) hx
    have hw' : w / z i = ((s : K)⁻¹) ^ (e + e') * ((u : K) / z i) := by
      show w / z i = ((s : K)⁻¹) ^ (e + e') * ((s : K) ^ (e + e') * w / z i)
      rw [mul_div_assoc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
    rw [hw']
    exact mul_mem (pow_mem hinv _) (key u hu)

end bounded_height_framework.height_bound_conjectures_2.adelic_structure
