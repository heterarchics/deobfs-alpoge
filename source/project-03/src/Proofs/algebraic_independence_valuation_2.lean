module
public import Proofs.scalar_normalization_lift
public import Proofs.valued_basis_submodule

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

open valuation_derivation_degree.V char_p_frobenius_coefficients IntermediateField Module Polynomial

namespace extension_data_valuation_ring_integral_closure

variable {k L index_degree sum_type_with_bool_pair : Type} [Field k] [Field L] [Algebra k L] [Field index_degree] [Field sum_type_with_bool_pair] [Algebra index_degree sum_type_with_bool_pair]
  {R : extension_data_valuation_ring_integral_closure k L index_degree sum_type_with_bool_pair}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem valuation_mul_property {c : F} {u : L} (hc : R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap F L c) ≤ 1) (hu : u ∈ R.W) :
    algebraMap F L c * u ∈ R.W ∧
      R.reduce_element (algebraMap F L c * u) = R.reduce_base_element (algebraMap F k c) • R.reduce_element u := by
  have s_comp_c_eq : algebraMap F L c ∈ R.W := mem_ring_iff_val_le_one.mpr hc
  refine ⟨mul_mem s_comp_c_eq hu, ?_⟩
  rw [coeff_mul_2 s_comp_c_eq hu, IsScalarTower.algebraMap_apply F k L, valuation_compat_algebraMap, Algebra.smul_def]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem valuation_one_derivation_preserves_valuation_lt_one_group : R.reduce_base_element 1 = 1 := by
  apply (algebraMap index_degree sum_type_with_bool_pair).injective
  rw [← valuation_compat_algebraMap, map_one, map_one, coeff_one_2]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem valuation_zero_derivation_preserves_valuation_lt_one_group : R.reduce_base_element 0 = 0 := by
  apply (algebraMap index_degree sum_type_with_bool_pair).injective
  rw [← valuation_compat_algebraMap, map_zero, map_zero, residue_zero_residue_map_valuation_subring_2]

theorem independent_family_valuation {κ Q : Type} [Fintype κ] [DecidableEq κ] [Fintype Q] {u : Q → L} (hu : R.linear_independent_reductions u)
    {e_base_sequence : L} (hB0 : R.valuation_map_derivation_preserves_valuation_lt_one_group e_base_sequence = 1) {g : κ → L} {w : κ → Q → F}
    (hg : ∀ a, e_base_sequence * g a = ∑ q, algebraMap F L (w a q) * u q)
    (boolean_component_weight : ∀ a q, R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap F L (w a q)) ≤ 1) {J : κ → Q}
    (left_kernel_of_one_minus_eps : ∀ a b, w a (J b) = if a = b then 1 else 0) : R.linear_independent_reductions g := by
  have h_mem_ring : e_base_sequence ∈ R.W := mem_ring_iff_val_le_one.mpr hB0.le
  have h_ideal_nonzero : e_base_sequence ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB0
    exact zero_ne_one hB0
  have log_height_bound_2 : ∀ a q, algebraMap F L (w a q) * u q ∈ R.W := fun a q =>
    (valuation_mul_property (boolean_component_weight a q) (hu.mem q)).1
  have w_valuation_mem : ∀ a, e_base_sequence * g a ∈ R.W := fun a => by
    rw [hg a]
    exact R.W.sum_mem fun q _ => log_height_bound_2 a q
  have h_monomial_in : ∀ a, g a ∈ R.W := fun a => by
    have := (valuation_of_quotient_derivation_preserves_valuation_lt_one_group (w_valuation_mem a) hB0).1
    rwa [mul_div_cancel_left₀ _ h_ideal_nonzero] at this
  refine ⟨h_monomial_in, Fintype.linearIndependent_iff.mpr fun l hl b => ?_⟩
  have hres : ∀ a, R.reduce_element (e_base_sequence * g a) =
      ∑ q, R.reduce_base_element (algebraMap F k (w a q)) • R.reduce_element (u q) := fun a => by
    rw [hg a, coeff_finset_sum_derivation_preserves_valuation_lt_one_group fun q _ => log_height_bound_2 a q]
    exact Finset.sum_congr rfl fun q _ => (valuation_mul_property (boolean_component_weight a q) (hu.mem q)).2
  have hsum : ∑ q, (∑ a, l a * R.reduce_base_element (algebraMap F k (w a q))) • R.reduce_element (u q) = 0 := by
    have h1 : ∑ a, l a • R.reduce_element (e_base_sequence * g a) = R.reduce_element e_base_sequence * ∑ a, l a • R.reduce_element (g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [coeff_mul_2 h_mem_ring (h_monomial_in a), mul_smul_comm]
    rw [hl, mul_zero] at h1
    rw [← h1]
    simp_rw [hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hsum (J b)
  simp_rw [left_kernel_of_one_minus_eps] at hc
  rw [Finset.sum_eq_single b] at hc
  · simpa [valuation_one_derivation_preserves_valuation_lt_one_group] using hc
  · intro a _ hab
    simp [hab, valuation_zero_derivation_preserves_valuation_lt_one_group]
  · simp

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [Fintype ι] in
theorem base_change_fiber_data.aeval_t_nonzero (h : R.base_change_fiber_data (algebraMap K L x) fun j => algebraMap K L (y j)) {B : F[X]}
    (hB : B ≠ 0) : aeval x B ≠ 0 := by
  intro h0
  have ht : Transcendental k (algebraMap K L x) := transcendental_over_base_field h.transcendental_element.transcendental
  have h1 : aeval (algebraMap K L x) (B.map (algebraMap F k)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, h0, map_zero]
  exact (Polynomial.map_ne_zero hB) ((transcendental_iff_injective.mp ht) (h1.trans (map_zero _).symm))

theorem aeval_as_finite_sum {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval x p = ∑ i : Fin N, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_eq_sum_range' hN, Finset.sum_range (fun i => p.coeff i • x ^ i)]

variable [Algebra.IsPushout F K k L]

theorem base_change_fiber_data.algebraic_independence_coefficient_decomposition [transcendental_extension_class_valuation_derivation_degree k L]
    (h : R.base_change_fiber_data (algebraMap K L x) fun j => algebraMap K L (y j)) {n : ℕ} (b : Fin n → K) :
    ∃ (B : F[X]) (c : Fin n → ι → F[X]), aeval x B ≠ 0 ∧ R.valuation_map_derivation_preserves_valuation_lt_one_group (algebraMap K L (aeval x B)) = 1 ∧
      ∀ a, aeval x B * b a = ∑ j, aeval x (c a j) * y j := by
  classical
  choose B c hB hc using fun a => h.exists_generator_at_iterate F (b a)
  have hP : (∏ a, B a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hB a
  obtain ⟨d, hd⟩ := h.scalar_normalization_existence F (h.aeval_t_nonzero hP)
  have moller_character_formula : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨C d * ∏ a, B a, fun a j => C d * ((∏ a' ∈ Finset.univ.erase a, B a') * c a j),
    h.aeval_t_nonzero (mul_ne_zero (C_ne_zero.mpr moller_character_formula) hP), ?_, fun a => ?_⟩
  · rwa [map_mul, aeval_C, ← Algebra.smul_def]
  · simp only [map_mul, aeval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, map_prod]
    have e1 : algebraMap F K d * (aeval x (B a) * ∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * b a =
        algebraMap F K d * (∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * (aeval x (B a) * b a) := by ring
    rw [e1, hc a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem base_change_fiber_data.algebraic_independence_basis_existence [transcendental_extension_class_valuation_derivation_degree k L] {ι : Type} [Fintype ι] {x : K} {y : ι → K}
    (h : R.base_change_fiber_data (algebraMap K L x) fun j => algebraMap K L (y j)) (E : Submodule F K) [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.linear_independent_reductions fun a => algebraMap K L (e a) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨B, c, hB0, h_special_eigvec, hc⟩ := h.algebraic_independence_coefficient_decomposition (F := F) fun a => (b a : K)
  let N := (Finset.univ.sup fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree) + 1
  have hN : ∀ a j, (c a j).natDegree < N := fun a j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree)
      (Finset.mem_univ (a, j)))
  let φ : E →ₗ[F] (Fin N × ι → F) := b.constr F fun a q => (c a q.2).coeff q.1
  have key : ∀ f : E, aeval x B * (f : K) = ∑ q : Fin N × ι, φ f q • (x ^ (q.1 : ℕ) * y q.2) := by
    have is_unit_preserved_under_ring_map : (LinearMap.mulLeft F (aeval x B)).comp E.subtype =
        ∑ q : Fin N × ι, ((LinearMap.proj q : (Fin N × ι → F) →ₗ[F] F).comp φ).smulRight
          (x ^ (q.1 : ℕ) * y q.2) := by
      refine b.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, φ,
        Basis.constr_basis]
      rw [hc a, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_as_finite_sum (hN a j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    intro f
    have := LinearMap.congr_fun is_unit_preserved_under_ring_map f
    simpa using this
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := key f
    rw [hf] at h0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_eq_zero] at h0
    exact Subtype.ext (h0.resolve_left hB0)
  let ψ : E ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have hψ : ∀ z : LinearMap.range φ, φ (ψ.symm z) = z := fun z => by
    rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  have hfin : finrank F (LinearMap.range φ) = finrank F E := ψ.finrank_eq.symm
  obtain ⟨e', J, left_kernel_of_one_minus_eps, boolean_component_weight⟩ := submodule_basis_with_unit_valuation (R.valuation_map_derivation_preserves_valuation_lt_one_group.comap (algebraMap F L)) (LinearMap.range φ)
  let e : Basis (Fin (finrank F E)) F E := (e'.map ψ.symm).reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  have hu : R.linear_independent_reductions fun q : Fin N × ι => (algebraMap K L x) ^ (q.1 : ℕ) * algebraMap K L (y q.2) :=
    h.powers_times_y_span.comp (e := fun q : Fin N × ι => ((q.1 : ℕ), q.2)) fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (Fin.ext hq.1) hq.2
  have h_trace_zero : R.linear_independent_reductions fun a => algebraMap K L (ψ.symm (e' a)) := by
    refine independent_family_valuation hu h_special_eigvec (w := fun a => (e' a : Fin N × ι → F)) (fun a => ?_) (fun a q => boolean_component_weight a q)
      (J := J) (fun a b => left_kernel_of_one_minus_eps a b)
    rw [← map_mul, key, ← hψ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  convert h_trace_zero.comp (finCongr hfin).symm.injective using 1
  funext a
  simp [e, Basis.reindex_apply, Basis.map_apply]

theorem full_degree_preservation_over_subfield.algebraic_independence_basis_existence [transcendental_extension_class_valuation_derivation_degree k L] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] (h : R.full_degree_preservation_over_subfield K) (E : Submodule F K)
    [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.linear_independent_reductions fun a => algebraMap K L (e a) := by
  obtain ⟨x, n, y, hy⟩ := h.algebraic_power_basis_exists
  exact hy.algebraic_independence_basis_existence E

theorem transcendental_reduction_element.scalar_extension_preserves_finrank [transcendental_extension_class_valuation_derivation_degree k L] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {t : L} (h : R.transcendental_reduction_element t) (E : Submodule k L)
    [FiniteDimensional k E] :
    FiniteDimensional index_degree (R.span_of_reduced_submodule E) ∧ finrank index_degree (R.span_of_reduced_submodule E) = finrank k E := by
  obtain ⟨n, y, hy⟩ := h.algebraic_power_basis_exists
  have hy' : R.base_change_fiber_data (algebraMap L L t) fun j => algebraMap L L (y j) := by simpa using hy
  obtain ⟨e, he⟩ := base_change_fiber_data.algebraic_independence_basis_existence (F := k) hy' E
  have coroot_commutes_with_other_e : R.linear_independent_reductions fun a => (e a : L) := by simpa using he
  have h_deformation : Submodule.span k (Set.range fun a => (e a : L)) = E := by
    have hr : (Set.range fun a => (e a : L)) = E.subtype '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hres : R.span_of_reduced_submodule E = Submodule.span index_degree (Set.range fun a => R.reduce_element (e a : L)) :=
    (congrArg R.span_of_reduced_submodule h_deformation).symm.trans coroot_commutes_with_other_e.span_reduction_via_valuation_map
  refine ⟨?_, ?_⟩
  · rw [hres]
    exact FiniteDimensional.span_of_finite index_degree (Set.finite_range _)
  · rw [hres, finrank_span_eq_card coroot_commutes_with_other_e.linearIndependent, Fintype.card_fin]

theorem transcendental_reduction_element.scalar_extension_rank_inequality [transcendental_extension_class_valuation_derivation_degree k L] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {t : L} (h : R.transcendental_reduction_element t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule index_degree sum_type_with_bool_pair} [FiniteDimensional index_degree E']
    (hE : ∀ f ∈ E, R.reduce_element f ∈ E') : finrank k E ≤ finrank index_degree E' := by
  rw [← (h.scalar_extension_preserves_finrank E).2]
  exact Submodule.finrank_mono (radical_map_submodule_le_iff.mpr hE)

theorem transcendental_reduction_element.scalar_extension_rank_equality_implies_surjectivity [transcendental_extension_class_valuation_derivation_degree k L] [transcendental_extension_class_valuation_derivation_degree index_degree sum_type_with_bool_pair] {t : L} (h : R.transcendental_reduction_element t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule index_degree sum_type_with_bool_pair} [FiniteDimensional index_degree E']
    (hE : ∀ f ∈ E, R.reduce_element f ∈ E') (hd : finrank index_degree E' ≤ finrank k E) : R.span_of_reduced_submodule E = E' :=
  Submodule.eq_of_le_of_finrank_le (radical_map_submodule_le_iff.mpr hE) ((h.scalar_extension_preserves_finrank E).2 ▸ hd)

end extension_data_valuation_ring_integral_closure

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
