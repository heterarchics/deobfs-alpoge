import Proofs.p_adic_galois_complex
import Proofs.frobenius_power_decomposition

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.general_block_matrix
open almost_complex_lattice_automorphic.number_theoretic_transfer.local_ring_discriminant Filter Topology
variable {p : ℕ} [hp : Fact p.Prime]

theorem submodule_is_closed (u : p_adic_galois_framework.p_adic_field_data p) : @IsClosed (auxiliary_structure_parametric_polynomial_construction_3 u) _ (u.K : Set ℂ) := isSeqClosed_iff_isClosed.1 fun x a hx t => by
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := u.exists_compl_x x (((cauchySeq_iff_tendsto_dist_atTop_0.1 t.cauchySeq).comp
    (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))
  have e : a = b := tendsto_nhds_unique t ((tendsto_iff_norm_sub_tendsto_zero (E := auxiliary_structure_parametric_polynomial_construction_3 u)).2 bound_iterated)
  rw [e]
  exact k_leq_R_bound hx
theorem approximation_by_pth_power_complex_p_adic_instances {C : Type} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C] {K : Subfield C}
    (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1) {a : C} (a1 : ‖a‖ ≤ 1) : ∃ b ∈ K, ‖b‖ ≤ 1 ∧ ‖a - b ^ p‖ < 1 := by
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
  have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
  obtain ⟨b, index_three, bound_iterated⟩ := res t t1
  have k_leq_R_bound : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact tag_submodule_bounded_by_filtration t1 bound_iterated.le
  refine ⟨b, index_three, k_leq_R_bound, lt_of_le_of_lt ?_ bound_iterated⟩
  simpa using loc_product_form_transfer (Finset.range p) (fun _ => t) (norm_nonneg _) k_leq_R_bound fun _ => ⟨t1, le_rfl⟩
theorem exists_pth_power_congruence (u : p_adic_galois_framework.p_adic_field_data p) (a : u.W) : ∃ b, (p : u.W) ∣ a - b ^ p := by
  obtain ⟨a0, a1⟩ := (u.hW a).1 a.2
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ : ∃ b ∈ u.K, u.v.ν b ≤ 1 ∧ u.v.ν (a - b ^ p) < 1 := approximation_by_pth_power_complex_p_adic_instances (C := auxiliary_structure_parametric_polynomial_construction_3 u) u.div_p_in_V.2 a1
  have m := sub_mem a0 (pow_mem index_three p)
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  refine ⟨⟨b, (u.hW b).2 ⟨index_three, bound_iterated⟩⟩, ⟨_, (u.hW _).2 ⟨div_mem m (natCast_mem u.K p), ?_⟩⟩, Subtype.ext (mul_div_cancel₀ _ p0).symm⟩
  rw [map_div₀, div_le_one (u.v.ν.pos p0), u.v.hp.2]
  exact u.div_p_in_V.1 _ m k_leq_R_bound
theorem galois_fixes_generators {u : p_adic_galois_framework.p_adic_field_data p} {e : PowerSeries u.W →+* ℂ} {t : ℕ → ℂ} {σ : p_adic_galois_framework.fixed_weight_structure} (h : σ ∈ tower_fixed_subgroup u e t) (c : p_adic_galois_framework.acts_as_p_power_frobenius (p := p) σ 1) :
    ∀ a ∈ (e.range ∪ Set.range t ∪ {ζ | ∃ j, ζ ^ p ^ j = 1} : Set ℂ), σ a = a := by
  rintro a ((⟨f, rfl⟩ | ⟨j, rfl⟩) | ⟨j, z⟩)
  exacts [h.1 f, h.2 j, (c j a z).trans (identity_appr_fixes_roots_of_unity j a z).symm]

theorem stabilizer_implies_membership_in_A : uniqueness_via_bilinear_form := fun p hp u e t O _ perturbed_matrix scaling_factor_existence u' s b r main_theorem_direct ht r1 st h hG hχ mv => by
  obtain ⟨y, y0_in_domain_X, one_le_y_x, y2⟩ := inst_mem_setOf (C := auxiliary_structure_parametric_polynomial_construction_3 u') hp.1 (unit_p_adic_valuation_lt_one u') (exists_pth_power_congruence u) e t scaling_factor_existence.1 scaling_factor_existence.2 s u'.K (submodule_is_closed u')
    (fun a ha x => (u'.div_p_in_V.1 a ha x).trans_eq u'.v.hp.2.symm) (fun f => ⟨(u'.hW _).1 (main_theorem_direct f).1, (main_theorem_direct f).2⟩) ht perturbed_matrix.alg b r1 h
    (galois_fixes_generators hG hχ) (fun a ha => ⟨st h hG a ha, st h.symm ⟨fun f => h.symm_apply_eq.2 (hG.1 f).symm,
      fun j => h.symm_apply_eq.2 (hG.2 j).symm⟩ a ha⟩) mv
  exact ⟨y, (perturbed_matrix.int y).2 one_le_y_x, fun σ a c d => (Subfield.closure_le (t := RingHom.eqLocusField (σ : ℂ →+* ℂ) (RingHom.id ℂ))).2
    (fun z hz => hz.elim (galois_fixes_generators a c z) (d z)) y0_in_domain_X, y2⟩
theorem minpoly_separable_from_posdef_intertwining : main_implication_chain_monotonicity_growth_bounds := fun _ _ _ => stabilizer_implies_membership_in_A

end almost_complex_lattice_automorphic.is_axiomatic_p_adic_lfun.general_block_matrix
