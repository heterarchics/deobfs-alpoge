import Proofs.valuation_basis_data

noncomputable section
namespace bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
open valuation_derivation_degree.V IsLocalRing Polynomial IntermediateField Module

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} [IsAlgClosed K] [CharZero K]
  [transcendence_cone_data K L] (h : closure_property_axiom) (hW : ∀ q : ℚ, (q : K) ∈ W) {f : L}
include h hW

theorem trace_equals_aeval (hf : Transcendental K f) {y : L} {p : K[X]} (hp : trace_represented_by_polynomial f y p) :
    (Algebra.trace K⟮f⟯ L y : L) = aeval f p := hp

theorem valuation_bound_from_transcendental_valuation_basis_trace_duality (hf : Transcendental K f) : ∀ y ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, (∀ β ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f, ∀ p n,
    trace_represented_by_polynomial f (y * β) p → W.valuation (p.coeff n) < 1) → ∀ V ∈ relevant_valuations_set W f, V.V.valuation y < 1 := by
  intro y hy ht V hV
  haveI : FiniteDimensional K⟮f⟯ L := transcendental_finite_dimensional_valuation_derivation_degree hf
  have cl := h.closure K L W hW f hf
  refine valuation_lt_one_via_traces (F := K⟮f⟯) V.V (fun q => by
    rw [← map_ratCast (algebraMap K L)]; exact (constant_function_in_set V _).2 (hW q)) (transcendental_element_in_valuation_rings h hW hf hy V hV) fun k hk => ?_
  have hA : y ^ (k - 1) ∈ integral_closure_gen_valuation_ring_axioms W.toSubring f := pow_mem hy _
  obtain ⟨p, hp, hpW⟩ := cl.2.2.2.2.2.1 _ (mul_mem hy hA)
  have e : y * y ^ (k - 1) = y ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [IntermediateField.algebraMap_apply, ← e, trace_equals_aeval h hW hf hp]
  exact (aeval_valuation_lt_one_iff_coeff_lt_one h hW hf hV hpW).2 fun n => ht _ hA p n hp

theorem span_G_is_top (hf : Transcendental K f) (Λ : valuation_basis_data W f) [Fintype (relevant_valuations_set W f)] :
    Submodule.span K⟮f⟯ (Set.range Λ.b) = ⊤ := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := transcendental_finite_dimensional_valuation_derivation_degree hf
  have cl := h.closure K L W hW f hf
  by_contra hS
  obtain ⟨φ, phi_bound, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hS)
  have hB := traceForm_nondegenerate K⟮f⟯ L
  set x := ((Algebra.traceForm K⟮f⟯ L).toDual hB).symm φ with h_x_def
  have hx : ∀ z, Algebra.trace K⟮f⟯ L (x * z) = φ z := fun z => by
    rw [← Algebra.traceForm_apply, ← LinearMap.BilinForm.toDual_def hB, h_x_def, LinearEquiv.apply_symm_apply]
  have x0 : x ≠ 0 := fun e => phi_bound (by
    ext z; rw [LinearMap.zero_apply, ← hx z, e, zero_mul, map_zero])
  have h_orthogonality : ∀ i, φ (Λ.b i) = 0 := fun i => hφ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, t0, ht, kernel_vanishes_on_range_complement, hV0, h1⟩ := loc_scale h hW cl.1 cl.2.1 x0
  obtain ⟨p, hp1, h_44⟩ := cl.2.2.2.2.2.2.1 (x / algebraMap K L t) ht
  set x' := aeval f p * (x / algebraMap K L t) with x_prime_def_2
  let g : K⟮f⟯ := aeval (AdjoinSimple.gen K f) p * (algebraMap K K⟮f⟯ t)⁻¹
  have hg : ∀ z, x' * z = g • (x * z) := fun z => by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_inv, IntermediateField.coe_algebraMap_apply, x_prime_def_2]
    ring
  have hx' : ∀ z, Algebra.trace K⟮f⟯ L (x' * z) = g * φ z := fun z => by
    rw [hg, LinearMap.map_smul, smul_eq_mul, hx]
  have h_val_eq_one : kernel_vanishes_on_range_complement.V.valuation x' = 1 := by rw [x_prime_def_2, Valuation.map_mul, hp1 kernel_vanishes_on_range_complement hV0, h1, one_mul]
  refine (valuation_bound_from_transcendental_valuation_basis_trace_duality h hW hf x' h_44 ?_ kernel_vanishes_on_range_complement hV0).ne h_val_eq_one
  intro β hβ q n hq
  have h_beta_in_val : ∀ V ∈ relevant_valuations_set W f, β ∈ V.V := transcendental_element_in_valuation_rings h hW hf hβ
  have hμ : ∀ i : (Σ V : relevant_valuations_set W f, Fin (Λ.d V)), (((Λ.c i.1).repr (i.1.1.subgroup_map β) i.2 : _) : i.1.1.residue_field_of_lift) ∈
      (ResidueField W)⟮i.1.1.subgroup_map f⟯ := fun i => ((Λ.c i.1).repr (i.1.1.subgroup_map β) i.2).2
  choose r h_linear_comb_def h_bound_53 h_r_le_r_prime using fun i => residue_field_gen_lifting h hW i.1.2 (hμ i)
  set z := β - ∑ i, r i * Λ.b i with z_def
  have radius_volume_bound_2 : ∀ i, ∀ V ∈ relevant_valuations_set W f, r i ∈ V.V := fun i V hV => valuation_ring_membership_independent h hW hf (h_linear_comb_def i) i.1.2 hV (h_bound_53 i)
  have bV : ∀ i, ∀ V ∈ relevant_valuations_set W f, Λ.b i ∈ V.V := fun i => transcendental_element_in_valuation_rings h hW hf (Λ.mem i)
  have hz : ∀ V ∈ relevant_valuations_set W f, V.V.valuation z < 1 := by
    intro V hV
    have sV : ∑ i, r i * Λ.b i ∈ V.V := sum_mem fun i _ => V.V.mul_mem _ _ (radius_volume_bound_2 i V hV) (bV i V hV)
    refine (V.residue_hahn_series_zero_iff (sub_mem (h_beta_in_val V hV) sV)).1 ?_
    rw [V.red_sub (h_beta_in_val V hV) sV, red_sum_integral _ _ _ fun i _ => V.V.mul_mem _ _ (radius_volume_bound_2 i V hV) (bV i V hV),
      Fintype.sum_sigma, Finset.sum_eq_single (⟨V, hV⟩ : relevant_valuations_set W f), sub_eq_zero]
    · conv_lhs => rw [← (Λ.c ⟨V, hV⟩).sum_repr (V.subgroup_map β)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [V.cast_zmod_mul (radius_volume_bound_2 _ V hV) (bV _ V hV), h_r_le_r_prime ⟨⟨V, hV⟩, j⟩, Algebra.smul_def]
      exact congrArg _ (Λ.self ⟨⟨V, hV⟩, j⟩).symm
    · intro V' _ hV'
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [V.cast_zmod_mul (radius_volume_bound_2 _ V hV) (bV _ V hV), Λ.other ⟨V', j⟩ ⟨V, hV⟩ (Ne.symm hV'), mul_zero]
    · simp
  have x_in_factor : ∀ V ∈ relevant_valuations_set W f, x' ∈ V.V := fun V hV => by
    rw [x_prime_def_2]; exact V.V.mul_mem _ _ ((V.V.valuation_le_one_iff _).1 (hp1 V hV).le) (ht V hV)
  have aeval_homogeneous_scaling_span_integrality_transcendence := trace_preserves_small_valuation h hW hf (x := x' * z) (fun V hV => valuation_mul_lt_one_right V.V (x_in_factor V hV) (hz V hV)) hV0
  have pred_trace : Algebra.trace K⟮f⟯ L (x' * β) = Algebra.trace K⟮f⟯ L (x' * z) := by
    have e : x' * β = x' * z + ∑ i, (⟨r i, h_linear_comb_def i⟩ : K⟮f⟯) • (x' * Λ.b i) := by
      simp only [z_def, Algebra.smul_def, IntermediateField.algebraMap_apply, mul_sub, Finset.mul_sum]
      have e2 : ∀ i, r i * (x' * Λ.b i) = x' * (r i * Λ.b i) := fun i => by ring
      simp only [e2, sub_add_cancel]
    rw [e, map_add, map_sum, add_eq_left]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.map_smul, hx', h_orthogonality, mul_zero, smul_zero]
  obtain ⟨q', hq', weight_bounded⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_44 hβ)
  have qq : q = q' := (transcendental_iff_injective.1 hf) ((trace_equals_aeval h hW hf hq).symm.trans (trace_equals_aeval h hW hf hq'))
  subst qq
  refine (aeval_valuation_lt_one_iff_coeff_lt_one h hW hf hV0 weight_bounded).1 ?_ n
  rw [← trace_equals_aeval h hW hf hq, pred_trace]; exact aeval_homogeneous_scaling_span_integrality_transcendence

theorem index_card_equality (hf : Transcendental K f) (Λ : valuation_basis_data W f) [Fintype (relevant_valuations_set W f)] :
    Fintype.card (Σ V : relevant_valuations_set W f, Fin (Λ.d V)) = finrank K⟮f⟯ L := by
  haveI : FiniteDimensional K⟮f⟯ L := transcendental_finite_dimensional_valuation_derivation_degree hf
  exact (finrank_eq_card_basis (Basis.mk (algebraic_independent_cons h hW hf Λ) (span_G_is_top h hW hf Λ).ge)).symm

end bounded_height_framework.filter_structure_shift_lift_convexity.valuation_basis_trace_duality
