import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

namespace target_witness_existence

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {S : galois_frame_structure L}

def ideal_sheaf_data_infimum (M : reduction_problem_data Ω F S) (P : Finset S.dependent_pair_type) (ω : F) (β : S.dependent_pair_type) : F :=
  if β ∈ P ∨ S.H_dominates_image β ∈ P then M.par β + ω * M.par (S.H_dominates_image β) else 1

def encode_node {ρ : ℕ} (g : multiplicative_submultiplicative F ρ) (s : F) (e : Fin ρ → Ω) (φ : F) : ExtData Ω F ρ := ⟨g, s, e, 1, φ⟩

omit [Algebra L Ω] in
theorem mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation {b : Valuation Ω ℝ≥0} {M : reduction_problem_data Ω F S} {β : S.dependent_pair_type}
    (hR : ∀ a, a ∈ M.computable_with_exp_bound β ↔ ∀ V : ValuationSubring F, adjoin_simple_condition b V → (∀ a' ∈ M.computable_with_exp_bound β, a' ∈ V) → a ∈ V) {a : F}
    (h : ∀ V : ValuationSubring F, (∀ a' ∈ M.computable_with_exp_bound β, a' ∈ V) → a ∈ V) : a ∈ M.computable_with_exp_bound β :=
  (hR a).2 fun V _ hV => h V hV

omit [Field L] in
theorem mem_onepoint_image_iff {L : Type} [Field L] {S : galois_frame_structure L} (β : S.dependent_pair_type) : β ∈ S.count_in_N ↔ S.H_dominates_image β ≠ β := by
  simp [galois_frame_structure.count_in_N]

theorem action_membership_equiv {L : Type} [Field L] {S : galois_frame_structure L} (β : S.dependent_pair_type) : S.H_dominates_image β ∈ S.count_in_N ↔ β ∈ S.count_in_N := by
  rw [mem_onepoint_image_iff, mem_onepoint_image_iff, S.involution_is_identity]
  exact ne_comm

theorem smul_pair_expand_sum {ρ : ℕ} (c : F) (o : Fin ρ → F) :
    c • ((o, 0) : multiplicative_submultiplicative F ρ) = ∑ j, o j • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
  ext x
  · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_comm]
  · simp [Prod.snd_sum]

end target_witness_existence

open target_witness_existence in
theorem main_result_prop_implication_b : prop_implication_a_extended_scheme_cofinal_bounds_3 := by
  intro k valuation_extension_property_via_adjoin height_bound_witness hSp hId sl_condition L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG τ
  have diophantine_approximation_property_main_result : good_model b.1 M := hP.model.pre
  have moller_character_formula : ∀ i, 0 ≤ S.d i := (height_bound_witness L Ω F t hB hg E.X b S M hP.model P hP).1
  have hR : ∀ β a, a ∈ M.computable_with_exp_bound β ↔ ∀ V : ValuationSubring F, adjoin_simple_condition b.1 V → (∀ a' ∈ M.computable_with_exp_bound β, a' ∈ V) → a ∈ V :=
    fun β => ((valuation_extension_property_via_adjoin.rings L Ω F t hB E.X b S M diophantine_approximation_property_main_result).2 β).2.2.1
  have hgen : ∀ β ∈ S.count_in_N, M.gen E.X (S.H_dominates_image β) = -M.gen E.X β :=
    fun β hβ => (k.loc.cond_reduced_basis_2 L Ω F t hB E.X b S M diophantine_approximation_property_main_result β hβ).1
  have m_condition_existence_2 := (valuation_extension_property_via_adjoin.m_condition_existence_2 L Ω F t hB E.X b S M diophantine_approximation_property_main_result).1
  have gz_nonzero : ∀ β, G β ≠ 0 := hG.eval_term.ne
  obtain ⟨s₀, hs₀, hspec_applied⟩ := hSp L Ω F t hB E.X b S M diophantine_approximation_property_main_result G hG.eval_term (fun i => by
    have := hG.deg i; omega)
  have side : ∀ ω : F, ω = 1 ∨ ω = -1 → ∃ (s : Finset F) (W : F → Fin ρ → F),
      (∀ σ ∈ s, ∀ β, σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹) ∈ M.computable_with_exp_bound β ∧
        (if β ∈ P ∨ S.H_dominates_image β ∈ P then -ω * (σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.computable_with_exp_bound β) ∧
      (∀ σ ∈ s, ∀ β, lift_preservation_proofs E.X M P lam G β (W σ, σ) (σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.H_dominates_image β ∈ P then -ω * (σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹)) else 0)) ∧
      ∀ β, G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹ ≠ 0 ∧
        ∃ σ ∈ s, σ ≠ 0 ∧ G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹ / σ ∈ M.computable_with_exp_bound β := by
    intro ω hω
    obtain ⟨denominator_exists, hqv⟩ := hId L Ω F t hB E.X b S M diophantine_approximation_property_main_result P hP.sub ω hω (ideal_sheaf_data_infimum M P ω) (fun β => rfl)
    have mG := ((valuation_extension_property_via_adjoin.mul L Ω F t hB E.X b S M diophantine_approximation_property_main_result).2 G hG.eval_term).2.1 _ denominator_exists
    have h_val_extension := ((valuation_extension_property_via_adjoin.mul L Ω F t hB E.X b S M diophantine_approximation_property_main_result).2 _ mG.1).2.1 _ m_condition_existence_2.1
    obtain ⟨s, hs, hs'⟩ := hSp L Ω F t hB E.X b S M diophantine_approximation_property_main_result _ h_val_extension.1 (fun i => by
      have h1 := (h_val_extension.2.2 i).2.1
      have h2 := (mG.2.2 i).2.1
      have h3 := (m_condition_existence_2.2.2 i).1
      have := hG.deg i
      have := hqv i
      have := moller_character_formula i
      omega)
    have kernel_nonzero : ∀ β, G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹ ≠ 0 := fun β => h_val_extension.1.ne β
    have hc : ∀ σ ∈ s, ∀ β, σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹) ∈ M.computable_with_exp_bound β ∧
        (if β ∈ P ∨ S.H_dominates_image β ∈ P then -ω * (σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹)) else 0) ∈ M.computable_with_exp_bound β := by
      intro σ hσ β
      refine ⟨hs σ hσ β, ?_⟩
      split_ifs
      · refine mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation (hR β) fun V hV => ?_
        have := hV _ (hs σ hσ β)
        rcases hω with rfl | rfl
        · simpa using V.neg_mem _ this
        · simpa using this
      · exact mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation (hR β) fun V _ => V.zero_mem
    have hW : ∀ σ ∈ s, ∃ W : Fin ρ → F, ∀ β, lift_preservation_proofs E.X M P lam G β (W, σ)
        (σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹))
        (if β ∈ P ∨ S.H_dominates_image β ∈ P then -ω * (σ / (G β * ideal_sheaf_data_infimum M P ω β * (M.gen E.X β)⁻¹)) else 0) := by
      intro σ hσ
      refine sl_condition L Ω F t hB hg ρ r E η ξ hE b S M P w io hP hA f lam hF n G hG σ _ _ fun β => ⟨?_, ?_, ?_⟩
      · exact (hc σ hσ β).1
      · exact (hc σ hσ β).2
      · have h0 := kernel_nonzero β
        by_cases hβ : β ∈ P ∨ S.H_dominates_image β ∈ P
        · have hn : β ∈ S.count_in_N := hβ.elim (fun h => hP.sub h) fun h => (action_membership_equiv β).1 (hP.sub h)
          have ho : S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P := by rw [S.involution_is_identity]; exact hβ.symm
          simp only [ideal_sheaf_data_infimum, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, h2⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left mul_ne_zero_iff.1
          simp only [par_or_unit, ideal_sheaf_data_infimum, hβ, ho, ↓reduceIte, hgen β hn]
          have h_g3_fixed : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          field_simp
        · have ho : ¬(S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P) := by rw [S.involution_is_identity]; exact fun h => hβ h.symm
          simp only [ideal_sheaf_data_infimum, hβ, ↓reduceIte] at h0
          obtain ⟨⟨h1, -⟩, h3⟩ := (mul_ne_zero_iff.1 h0).imp_left           mul_ne_zero_iff.1
          have h_g3_fixed : M.gen E.X β ≠ 0 := fun h => h3 (by simp [h])
          simp only [par_or_unit, ideal_sheaf_data_infimum, hβ, ho, ↓reduceIte, zero_mul, add_zero]
          field_simp
    choose! W hW using hW
    exact ⟨s, W, hc, hW, fun β => ⟨kernel_nonzero β, hs' β |>.imp fun σ h => ⟨h.1, h.2.1, h.2.2.1⟩⟩⟩
  obtain ⟨s₁, W₁, hc₁, hW₁, hs₁⟩ := side 1 (.inl rfl)
  obtain ⟨s₂, W₂, hc₂, hW₂, hs₂⟩ := side (-1) (.inr rfl)
  obtain ⟨d, hd, m1, double_poly_map, implication_chain_7, galois_division_valuation, transfer_integral_closure, galois_analytic_div, stabilizer_axioms, chart_existence⟩ : ∃ d : Finset (ExtData Ω F ρ),
      (∀ i ∈ d, (∃ j, i = encode_node 0 0 (Pi.single j 1) 0) ∨ (∃ φ, i = encode_node 0 0 0 φ) ∨ (∃ a ∈ s₀, i = encode_node 0 a 0 0) ∨
        (∃ j, ∃ a ∈ s₀, i = encode_node (Pi.single j a, 0) 0 0 0) ∨ (∃ σ ∈ s₁, i = encode_node (W₁ σ, σ) 0 0 0) ∨
        (∃ σ ∈ s₂, i = encode_node (W₂ σ, σ) 0 0 0)) ∧
      (∀ j, encode_node 0 0 (Pi.single j 1) 0 ∈ d) ∧ encode_node 0 0 0 (algebraMap Ω F τ) ∈ d ∧
      (∀ β ∈ S.count_in_N, encode_node 0 0 0 (M.par β) ∈ d) ∧ (∀ a ∈ s₀, ∀ a' ∈ s₀, encode_node 0 0 0 (a' / a) ∈ d) ∧
      (∀ a ∈ s₀, encode_node 0 a 0 0 ∈ d) ∧ (∀ j, ∀ a ∈ s₀, encode_node (Pi.single j a, 0) 0 0 0 ∈ d) ∧
      (∀ σ ∈ s₁, encode_node (W₁ σ, σ) 0 0 0 ∈ d) ∧ (∀ σ ∈ s₂, encode_node (W₂ σ, σ) 0 0 0 ∈ d) := by
    refine ⟨(Finset.univ.image fun j : Fin ρ => encode_node 0 0 (Pi.single j 1) 0) ∪ {encode_node 0 0 0 (algebraMap Ω F τ)} ∪
      S.count_in_N.image (fun β => encode_node 0 0 0 (M.par β)) ∪ (s₀ ×ˢ s₀).image (fun p => encode_node 0 0 0 (p.2 / p.1)) ∪
      s₀.image (fun a => encode_node 0 a 0 0) ∪
      (Finset.univ ×ˢ s₀).image (fun p : Fin ρ × F => encode_node (Pi.single p.1 p.2, 0) 0 0 0) ∪
      s₁.image (fun σ => encode_node (W₁ σ, σ) 0 0 0) ∪ s₂.image (fun σ => encode_node (W₂ σ, σ) 0 0 0),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i hi
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hi
      rcases hi with (((((((⟨j, -, rfl⟩ | rfl) | ⟨β, -, rfl⟩) | ⟨p, -, rfl⟩) | ⟨a, ha, rfl⟩) | ⟨p, hp, rfl⟩) |
        ⟨σ, hσ, rfl⟩) | ⟨σ, hσ, rfl⟩)
      · exact .inl ⟨j, rfl⟩
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)
      · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
      · exact .inr (.inr (.inr (.inl ⟨p.1, p.2, (Finset.mem_product.1 hp).2, rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨σ, hσ, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨σ, hσ, rfl⟩))))
    all_goals simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton]
    · exact fun j => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (⟨j, Finset.mem_univ _, rfl⟩)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (trivial)))))))
    · exact fun β hβ => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨β, hβ, rfl⟩))))))
    · exact fun a ha a' ha' => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (⟨(a, a'), Finset.mem_product.2 ⟨ha, ha'⟩, rfl⟩)))))
    · exact fun a ha => Or.inl (Or.inl (Or.inl (Or.inr (⟨a, ha, rfl⟩))))
    · exact fun j a ha => Or.inl (Or.inl (Or.inr (⟨(j, a), Finset.mem_product.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩)))
    · exact fun σ hσ => Or.inl (Or.inr (⟨σ, hσ, rfl⟩))
    · exact fun σ hσ => Or.inr (⟨σ, hσ, rfl⟩)
  have := hB.char
  have hb2 : b.1 2 = 1 := by
    have := b.2.1 (2 : L) two_ne_zero
    rwa [map_ofNat] at this
  have h_17 : (2 : F) ≠ 0 := by
    have two_ne_zero_2 : (2 : Ω) ≠ 0 := fun h => by simp [h] at hb2
    have := (map_ne_zero (algebraMap Ω F)).2 two_ne_zero_2
    rwa [map_ofNat] at this
  have htwo : ∀ β, (2 : F)⁻¹ ∈ M.computable_with_exp_bound β := fun β => (hR β _).2 fun V hH _ => by
    have := hH (2⁻¹) (by rw [map_inv₀, hb2, inv_one])
    rwa [map_inv₀, map_ofNat] at this
  have h_energy_bound_2 : ∀ V : ValuationSubring F, ∀ i ∈ d, i.g ∈ energy_vector (g_image_finset d) V := fun V i hi =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  have sieve_exists : ∀ j (a c : F), c ≠ 0 →
      ((Pi.single j a : Fin ρ → F), (0 : F)) = (a / c) • (c • ((Pi.single j 1 : Fin ρ → F), (0 : F))) := by
    intro j a c hc
    rw [smul_smul, div_mul_cancel₀ _ hc]
    ext x
    · simp [Pi.single_apply]
    · simp
  refine ⟨d, ⟨fun i hi => ?_, ?_⟩, fun β V hV => ?_, fun β V hV => ?_, ⟨_, double_poly_map, rfl⟩, fun β hβ => ⟨_, implication_chain_7 β hβ, rfl⟩,
    fun β hβ => ?_⟩
  · rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩ <;> rfl
  · ext x
    simp only [e_image_finset, Finset.coe_image, Set.mem_image, Finset.mem_coe, Set.mem_insert_iff, Set.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, -, rfl⟩ | ⟨j, a, -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
      · exact .inr ⟨j, rfl⟩
      all_goals exact .inl rfl
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨_, double_poly_map, rfl⟩
      · exact ⟨_, m1 j, rfl⟩
  ·
    show d.sup (fun i => V.valuation i.s) = V.valuation (G β)
    obtain ⟨a, ha, ha0, w_analytic_at, -⟩ := hspec_applied β
    refine le_antisymm (Finset.sup_le fun i hi => ?_)
      (le_trans ((valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V ha0).2 (hV _ w_analytic_at)) (Finset.le_sup (f := fun i => V.valuation i.s) (transfer_integral_closure a ha)))
    rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨j, a', -, rfl⟩ | ⟨σ, -, rfl⟩ | ⟨σ, -, rfl⟩
    · simp [encode_node]
    · simp [encode_node]
    · exact (valuation_le_iff_div_mem_extended_scheme_cofinal_bounds V (gz_nonzero β)).2 (hV _ (hs₀ a' ha' β))
    · simp [encode_node]
    · simp [encode_node]
    · simp [encode_node]
  ·
    have h_main_2 : ∀ (g : multiplicative_submultiplicative F ρ) (a a' : F), a ∈ M.computable_with_exp_bound β → a' ∈ M.computable_with_exp_bound β → lift_preservation_proofs E.X M P lam G β g a a' →
        g ∈ Submodule.span V ((G β • ·) '' (Set.range (fun j => ((Pi.single j 1 : Fin ρ → F), (0 : F))) ∪
          {scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β, scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)})) := by
      rintro g a a' ha ha' ⟨o, ho, rfl⟩
      rw [smul_add, smul_add, smul_comm (G β) a, smul_comm (G β) a', smul_pair_expand_sum]
      refine add_mem (add_mem (Submodule.sum_mem _ fun j _ => ?_) ?_) ?_
      · exact valuation_ring_smul_mem (hV _ (ho j)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact valuation_ring_smul_mem (hV _ ha) (Submodule.subset_span ⟨_, .inr (.inl rfl), rfl⟩)
      · exact valuation_ring_smul_mem (hV _ ha') (Submodule.subset_span ⟨_, .inr (.inr rfl), rfl⟩)
    apply le_antisymm
    · refine Submodule.span_le.2 fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      rcases hd i hi with ⟨j, rfl⟩ | ⟨φ, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨j, a, ha, rfl⟩ | ⟨σ, hσ, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
      · show ((Pi.single j a : Fin ρ → F), (0 : F)) ∈ _
        rw [sieve_exists j a (G β) (gz_nonzero β)]
        exact valuation_ring_smul_mem (hV _ (hs₀ a ha β)) (Submodule.subset_span ⟨_, .inl ⟨j, rfl⟩, rfl⟩)
      · exact h_main_2 _ _ _ (hc₁ σ hσ β).1 (hc₁ σ hσ β).2 (hW₁ σ hσ β)
      · exact h_main_2 _ _ _ (hc₂ σ hσ β).1 (hc₂ σ hσ β).2 (hW₂ σ hσ β)
    · have he : ∀ j, G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) ∈ energy_vector (g_image_finset d) V := by
        intro j
        obtain ⟨a, ha, ha0, w_analytic_at, -⟩ := hspec_applied β
        have : G β • ((Pi.single j 1 : Fin ρ → F), (0 : F)) =
            (G β / a) • ((Pi.single j a : Fin ρ → F), (0 : F)) := by
          rw [sieve_exists j a (G β) (gz_nonzero β), smul_smul, div_mul_div_cancel₀ ha0, div_self (gz_nonzero β), one_smul]
        rw [this]
        exact valuation_ring_smul_mem (hV _ w_analytic_at) (h_energy_bound_2 V _ (galois_analytic_div j a ha))
      have step : ∀ (g : multiplicative_submultiplicative F ρ) (o : Fin ρ → F) (u a' : F), g ∈ energy_vector (g_image_finset d) V → (∀ j, o j ∈ M.computable_with_exp_bound β) → u ≠ 0 →
          u⁻¹ ∈ M.computable_with_exp_bound β → g = G β • ((o, 0) + u • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β + a' • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)) →
          G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β + (a' / u) • (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)) ∈ energy_vector (g_image_finset d) V := by
        intro g o u a' hg ho hu hu' coroot_commutes_with_other_e
        have h_degree_bound_38 : G β • ((o, 0) : multiplicative_submultiplicative F ρ) ∈ energy_vector (g_image_finset d) V := by
          rw [smul_pair_expand_sum]
          exact Submodule.sum_mem _ fun j _ => valuation_ring_smul_mem (hV _ (ho j)) (he j)
        have h1 : g - G β • ((o, 0) : multiplicative_submultiplicative F ρ) =
            u • (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β + (a' / u) • (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β))) := by
          rw [coroot_commutes_with_other_e]
          match_scalars <;> field_simp
          ring
        have h2 : G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β + (a' / u) • (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)) =
            u⁻¹ • (g - G β • ((o, 0) : multiplicative_submultiplicative F ρ)) := by
          rw [h1, inv_smul_smul₀ hu]
        rw [h2]
        exact valuation_ring_smul_mem (hV _ hu') (sub_mem hg h_degree_bound_38)
      obtain ⟨h_left_ne_zero, σ₁, h_growth_2, h_sigma_12, hu₁⟩ := hs₁ β
      obtain ⟨right_ne_zero, σ₂, h_sigma_14, h_sigma2, hu₂⟩ := hs₂ β
      obtain ⟨o₁, ho₁, he₁⟩ := hW₁ σ₁ h_growth_2 β
      obtain ⟨o₂, ho₂, he₂⟩ := hW₂ σ₂ h_sigma_14 β
      have X₁ := step _ o₁ _ _ (h_energy_bound_2 V _ (stabilizer_axioms σ₁ h_growth_2)) ho₁ (div_ne_zero h_sigma_12 h_left_ne_zero) (by rwa [inv_div]) he₁
      have X₂ := step _ o₂ _ _ (h_energy_bound_2 V _ (chart_existence σ₂ h_sigma_14)) ho₂ (div_ne_zero h_sigma2 right_ne_zero) (by rwa [inv_div]) he₂
      have coeff_eval_eq : G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β ∈ energy_vector (g_image_finset d) V ∧ G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β) ∈ energy_vector (g_image_finset d) V := by
        by_cases hc : β ∈ P ∨ S.H_dominates_image β ∈ P
        · simp only [hc, ↓reduceIte] at X₁ X₂
          rw [mul_div_assoc, div_self (div_ne_zero h_sigma_12 h_left_ne_zero), mul_one, neg_one_smul, ← sub_eq_add_neg] at X₁
          rw [mul_div_assoc, div_self (div_ne_zero h_sigma2 right_ne_zero), mul_one, neg_neg, one_smul] at X₂
          have h2 := hV _ (htwo β)
          constructor
          · have : G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β = (2 : F)⁻¹ • ((G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β - G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)) +
                (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β + G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β))) := by
              rw [show ∀ x y : multiplicative_submultiplicative F ρ, (x - y) + (x + y) = (2 : F) • x from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_17, one_smul]
            rw [this]
            exact valuation_ring_smul_mem h2 (add_mem X₁ X₂)
          · have : G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β) = (2 : F)⁻¹ • ((G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β + G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β)) -
                (G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β - G β • scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β))) := by
              rw [show ∀ x y : multiplicative_submultiplicative F ρ, (x + y) - (x - y) = (2 : F) • y from fun x y => by module, smul_smul,
                inv_mul_cancel₀ h_17, one_smul]
            rw [this]
            exact valuation_ring_smul_mem h2 (sub_mem X₂ X₁)
        · simp only [hc, ↓reduceIte, zero_div, zero_smul, add_zero] at X₁
          refine ⟨X₁, ?_⟩
          by_cases hn : β ∈ S.count_in_N
          · have ho : ¬(S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P) := by rw [S.involution_is_identity]; exact fun h => hc h.symm
            have hl : lam (S.H_dominates_image β) = lam β := funext fun j => by         simpa [hc] using hF.iterated_99_composition β j
            have : scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam (S.H_dominates_image β) = -scaled_lift_vector_extended_scheme_cofinal_bounds E.X M P lam β := by
              simp only [scaled_lift_vector_extended_scheme_cofinal_bounds, par_or_unit, hc, ho, ↓reduceIte, hl, hgen β hn, div_neg, neg_smul]
            rw [this, smul_neg]
            exact neg_mem X₁
          · have : S.H_dominates_image β = β := not_not.1 fun h => hn ((mem_onepoint_image_iff β).2 h)
            rw [this]
            exact X₁
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with ⟨j, rfl⟩ | rfl | rfl
      · exact he j
      · exact coeff_eval_eq.1
      · exact coeff_eval_eq.2
  ·
    obtain ⟨a, ha, ha0, w_analytic_at, aeval_homogeneous_scaling_span_integrality_transcendence⟩ := hspec_applied β
    obtain ⟨a', ha', h1, h2, h3⟩ := aeval_homogeneous_scaling_span_integrality_transcendence hβ
    refine ⟨_, galois_division_valuation a ha a' ha', ?_, h1, h2, h3⟩
    refine mem_valuation_ring_iff_val_le_one_quadratic_adjoin_valuation (hR β) fun V hV => ?_
    have := mul_mem (hV _ (hs₀ a' ha' β)) (hV _ w_analytic_at)
    have e : a' / G β * (G β / a) = a' / a := by field_simp [gz_nonzero β]
    simpa [encode_node, e] using this

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds
