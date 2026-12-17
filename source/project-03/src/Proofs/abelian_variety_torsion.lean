import Proofs.empty_2

namespace discriminant_bound_number_field

open galois_stabilizer_arithmetic kz_exponential_property group_action_lifting.T ring_automorphism_lifting.K vanishing_ideal_cone_geometry sigma_decomposition_and_lattice Matrix Module lattice_reindexing_linear_maps lattice_reindexing_linear_maps.galois_lattice_torsion IntermediateField

variable {K M L : intermediate_field_Q_galois_stabilizer_arithmetic} [NumberField K] [NumberField M] [NumberField L]

open padic_norm_roots_of_unity in
theorem torsion_extension_criterion {C : Type} [AddCommGroup C] (w : stabilizer_of_intermediate_field K →* AddMonoid.End C) {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ γ : stabilizer_of_intermediate_field K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 → w γ y = y) :
    ∃ (L : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : stabilizer_of_intermediate_field K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic := IsAlgClosure.isGalois ℚ algebraic_closure_Q_galois_stabilizer_arithmetic
  obtain ⟨G, -, h2, h3, h4⟩ := torsion_normal_subgroup_existence w hf hc
  have h1 : finitely_generated_stabilizer G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (ring_aut_to_alg_equiv_hom K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixed_field_fixing_subgroup_eq h1,
      Subgroup.index_map_of_injective _ (artin_map_injective K), artin_map_range_is_fixing_subgroup, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (ring_aut_to_alg_equiv_hom K)), @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (ring_aut_to_alg_equiv_hom K γ)).symm.trans ?_
  rw [fixed_field_fixing_subgroup_eq h1, Subgroup.mem_map_iff_mem (artin_map_injective K)]

theorem root_of_unity_extension {ζ : algebraic_closure_Q_galois_stabilizer_arithmetic} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : intermediate_field_Q_galois_stabilizer_arithmetic) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : stabilizer_of_intermediate_field K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : algebraic_closure_Q_galois_stabilizer_arithmetic →+* algebraic_closure_Q_galois_stabilizer_arithmetic).eqLocusField (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ} {ε : ℚ → algebraic_closure_Q_galois_stabilizer_arithmetic} {g l : ℕ} {X : Ab M e ε (Fin g)}
  {π : pair_of_rational_vectors (Fin g) →+ kz_exponential_property.main_structure_unitary_approximation_setup A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ}
  {φ : ι → pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors (Fin g)}

theorem main_classification (z : good_data_structure_galois_lattice_torsion X π W φ l) (le : K ≤ L) (f : ∀ γ : stabilizer_of_intermediate_field L, liftability_property_galois_lattice_torsion ε π φ (galois_stabilizer_arithmetic.project_x le γ)) :
    ∃ Y : Ab L e ε n, Y.Ω = W ∧ ∀ (γ : stabilizer_of_intermediate_field L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : kz_exponential_property.main_structure_unitary_approximation_setup A), ¬ p ∣ N → N • P = 0 → galois_stabilizer_arithmetic.project_x le γ • P = P) → ∀ N, ¬ p ∣ N → fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Y.Φ γ N := by
  classical
  obtain ⟨c, θ, half_dim_intersection, law⟩ := z.C_measure_equals
  let w : stabilizer_of_intermediate_field L →* AddMonoid.End (kz_exponential_property.main_structure_unitary_approximation_setup A) :=
    (DistribMulAction.toAddMonoidEnd (stabilizer_of_intermediate_field K) (kz_exponential_property.main_structure_unitary_approximation_setup A)).comp (galois_stabilizer_arithmetic.project_x le)
  let ρ : ι → pair_of_rational_vectors n →+ kz_exponential_property.main_structure_unitary_approximation_setup A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, valuation_bound_submodule, hN⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨U, -, u⟩ := law _ (f γ) N valuation_bound_submodule
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n := z.low
  have up : ∀ a ∈ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n, ∀ i, l • ρ i a = 0 := fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := lift_galois_action_to_quotient w ρ (vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, monomial_weight⟩ := group_action_lifting.T.coprime_power_divisibility.color_indicator (r := 2) l z.iso.ne
  have fx : ∀ γ : stabilizer_of_intermediate_field L, (∀ (j : ℕ) (P : kz_exponential_property.main_structure_unitary_approximation_setup A), 2 ^ j • P = 0 → galois_stabilizer_arithmetic.project_x le γ • P = P) →
      ∀ j, fixed_by_scalar_annihilator_sigma_decomposition_and_lattice Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (coprime_scalar_torsion_trivial (j := j) hd ?_ (by rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := monomial_weight
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have mollified_convolution_smooth_mollification : galois_representation_structure_sigma_decomposition_and_lattice ε θ Φ := by
    refine torsion_implies_finiteness half_dim_intersection ⟨fun γ N valuation_bound_submodule => ?_, fun N valuation_bound_submodule => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N valuation_bound_submodule
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : connected_decomposition_group_action n N × ι => lattice_reindexing_linear_maps.is_fourier_type.finite_stabilizer_of_polynomial (ρ x.2 (scaled_rational_vector_pair x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := vanishing_ideal_cone_geometry.integer_valued_sequences.exists_representative_decomposition valuation_bound_submodule hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (galois_stabilizer_arithmetic.project_x le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.sc_iterate_predicate.galois_fixes_torsion_at_high_level_galois_lattice_torsion.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, mollified_convolution_smooth_mollification, half_dim_intersection⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : pair_of_rational_vectors n ⧸ vanishing_ideal_cone_geometry.integer_lattice_vanishing_ideal_cone_geometry n) = x • (p ^ s • a : pair_of_rational_vectors n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end discriminant_bound_number_field
