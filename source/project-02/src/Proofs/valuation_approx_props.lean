import Proofs.flat_derivation_extension
import Proofs.frame_derivative_root

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_vanishing_and_embedding_range

open bounded_height_framework.reduced_basis_valuation

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem derivation_vanishing_on_regular_points (hL : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext k' F'] (hg : 2 ≤ genus_2 k' F')
    (b : Derivation ℤ F' F') (hb : ∀ c, b (algebraMap k' F' c) = 0)
    (hreg : ∀ P : valuation_subring_data_reduced_basis_valuation k' F', P.upper_tail_sup 0 (b P.frame_K_of_other_place)) : b = 0 := by
  obtain ⟨x, hx, -⟩ := (inferInstance : alg_closed_char_zero_with_transcendental_ext k' F').finite_type_integral_finitely_generated
  have hnc : ∀ c : k', x ≠ algebraMap k' F' c := by
    rintro c rfl
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.exists_derivation_unit k' F' x hnc
  let X : Frame k' F' := ⟨x, D, hD⟩
  let b' : Derivation k' F' F' :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := fun c f => by
        show b (c • f) = c • b f
        rw [Algebra.smul_def, Algebra.smul_def, b.leibniz, hb, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := b.map_one_eq_zero
      leibniz' := b.leibniz }
  have hmul : ∀ f, b f = b x * D f := by
    intro f
    have h := congrArg (fun e : Derivation k' F' F' => e f) (hL.derivation_scaling_value k' F' D b' x hD)
    simpa [b'] using h
  have hh : b x = 0 := by
    by_contra kernel_nonzero
    have hmem : b x ∈ bounded_element_submodule k' (-X.K) := by
      rw [hL.valuation_ring_membership k' F']
      intro P
      have hz := P.valuation_uniformizer_val hL.h_val_surjective
      obtain ⟨hDz, hK⟩ := X.frame_derivative_and_K_identity hL.trivial_on_base hL.exists_derivation_unit hL.derivation_scaling_value hL.frame_k_formula P hz
      have H_product_rule : b x * D P.frame_K_of_other_place ≠ 0 := mul_ne_zero kernel_nonzero hDz
      have hr := hreg P
      rw [hmul] at hr
      have h0 := (P.iff_le_valuation H_product_rule).mp hr
      rw [hL.valuation_log_index_multiplicative_height_valuation_decompositio k' F' P _ _ kernel_nonzero hDz] at h0
      refine Or.inr ?_
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, hK]
      change 0 ≤ P.to_fin_conversion (b x) + P.to_fin_conversion (X.D P.frame_K_of_other_place) at h0
      omega
    have total_coeff_degree : (-X.K).degree_2 < 0 := by
      rw [divisor_data.valuation_neg_reduced_basis_valuation, hL.rank_formula_3 k' F' X]
      omega
    rw [hL.neg_degree_trivial k' F' _ total_coeff_degree, Submodule.mem_bot] at hmem
    exact kernel_nonzero hmem
  ext f
  rw [hmul, hh, zero_mul, Derivation.zero_apply]

theorem derivation_restrict_scalars_zero : good_element_condition_growth_sequence_moments (0 : Derivation ℤ k k) (0 : Derivation ℤ F F) := by
  intro c
  simp

theorem range_inclusion_of_compatible_embeddings (hL : conjecture_bundle_reduced_basis_valuation) (hE : combined_properties_conjunction_derivation_extension_lattice_reduction) [alg_closed_char_zero_with_transcendental_ext k F] [IsAlgClosed k']
    (i₁ i₂ : k →+* k') (j₁ j₂ : F →+* F') (h₁ : compatible_field_extension i₁ j₁) (h₂ : compatible_field_extension i₂ j₂)
    (hi : ∀ c, ∃ c₀, i₂ c = i₁ c₀) (hg : 2 ≤ genus_2 k F) (f : F) : j₂ f ∈ Set.range j₁ := by
  obtain ⟨hA, -, hC, hD⟩ := hE
  obtain ⟨h_separation_3, hgen, -, -, -, -, -, -⟩ := hA k F k' F' i₁ j₁ h₁
  have h_nested := (hA k F k' F' i₂ j₂ h₂).2.2.2.2.2.2.2
  have := h_separation_3
  apply hD k F k' F' i₁ j₁ h₁
  intro d' a' ha' h_forall_b_y
  have hd₁ : ∀ c, d' (i₁ c) = 0 := by
    intro c
    have h := ha' (i₁ c)
    rw [← h₁.comm, h_forall_b_y] at h
    exact (map_eq_zero_iff (algebraMap k' F') (algebraMap k' F').injective).mp h.symm
  have hd₂ : ∀ c, d' (i₂ c) = i₂ ((0 : Derivation ℤ k k) c) := by
    intro c
    obtain ⟨c₀, hc⟩ := hi c
    rw [hc, hd₁, Derivation.zero_apply, map_zero]
  obtain ⟨a₂, ha₂, hk₂⟩ := h_nested 0 0 d' derivation_restrict_scalars_zero hd₂
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ P : valuation_subring_data_reduced_basis_valuation k F, P.upper_tail_sup 0 ((0 : Derivation ℤ F F) P.frame_K_of_other_place) := fun P => by
    rw [Derivation.zero_apply]
    exact Or.inl rfl
  have h_weakly_regular_cons := (hC k F k' F' i₁ j₁ h₁ 0 0 d' a' derivation_restrict_scalars_zero ha'
    (fun f => by rw [h_forall_b_y, Derivation.zero_apply, map_zero])).1.mp house_zero_eq_zero_house_function_and_theta_polynomials
  have h_weakly_reg_cons := (hC k F k' F' i₂ j₂ h₂ 0 0 d' a₂ derivation_restrict_scalars_zero ha₂ hk₂).1.mp house_zero_eq_zero_house_function_and_theta_polynomials
  have hb : ∀ c, (a' - a₂) (algebraMap k' F' c) = 0 := by
    intro c
    rw [Derivation.sub_apply, ha' c, ha₂ c, sub_self]
  have hreg : ∀ P : valuation_subring_data_reduced_basis_valuation k' F', P.upper_tail_sup 0 ((a' - a₂) P.frame_K_of_other_place) := fun P => by
    rw [Derivation.sub_apply]
    exact P.val_sub_valuation_algebraic_properties_3 hL.valuation_log_index_multiplicative_height_valuation_decompositio hL.multiplicative_to_additive_valuation (h_weakly_regular_cons P) (h_weakly_reg_cons P)
  have heq : a' = a₂ :=
    sub_eq_zero.mp (derivation_vanishing_on_regular_points hL (hgen ▸ hg) _ hb hreg)
  rw [heq, hk₂, Derivation.zero_apply, map_zero]

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_vanishing_and_embedding_range

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open derivation_vanishing_and_embedding_range

theorem main_result_66 : triple_implication_to_derivation_extension_lattice_reduction_3 := by
  intro hL _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj hg σ j' hj'
  have h₁ : ∀ f, j' f ∈ Set.range j :=
    range_inclusion_of_compatible_embeddings hL hE i (i.comp σ.toRingHom) j j' hj hj' (fun c => ⟨σ c, rfl⟩) hg
  have h₂ : ∀ f, j f ∈ Set.range j' :=
    range_inclusion_of_compatible_embeddings hL hE (i.comp σ.toRingHom) i j' j hj' hj (fun c => ⟨σ.symm c, by simp⟩) hg
  have hrange : j'.range = j.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact h₁ f
    · rintro ⟨f, rfl⟩
      exact h₂ f
  let e : F ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => j.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let e' : F ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun a b h => j'.injective (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let J : F ≃+* F := (e'.trans (RingEquiv.subringCongr hrange)).trans e.symm
  have key : ∀ f, j (J f) = j' f := by
    intro f
    have h := congrArg Subtype.val (e.apply_symm_apply (RingEquiv.subringCongr hrange (e' f)))
    exact h
  refine ⟨J, fun c => j.injective ?_⟩
  rw [key, hj'.comm, hj.comm]
  rfl

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
