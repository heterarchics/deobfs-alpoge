import Proofs.scheme_valuation_cover

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace galois_derivation_invariance

theorem adjoin_eq_top_is_galois (F : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] : IsGalois F dual_algebraic_closure_Q := by
  have : IsScalarTower ℚ F dual_algebraic_closure_Q := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ dual_algebraic_closure_Q), eq_ratCast (algebraMap ℚ F), map_ratCast]
  have : Algebra.IsAlgebraic F dual_algebraic_closure_Q := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F dual_algebraic_closure_Q := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois F dual_algebraic_closure_Q

theorem galois_orbit_spans (F : Type) [Field F] [NumberField F] [Algebra F dual_algebraic_closure_Q] {n : ℕ} (c : Fin n → dual_algebraic_closure_Q)
    (hc : LinearIndependent F c) :
    Submodule.span dual_algebraic_closure_Q (Set.range fun γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q => fun j => γ (c j)) = ⊤ := by
  classical
  have := adjoin_eq_top_is_galois F
  by_contra hT
  obtain ⟨f, rational_in_zmultiples_implies_zero, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hT)
  set Rel : Set (Fin n → dual_algebraic_closure_Q) :=
    {b | b ≠ 0 ∧ ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∑ j, b j * γ (c j) = 0} with polynomial_evaluation_main_result
  have hex : ∃ k, ∃ b ∈ Rel, (Finset.univ.filter fun j => b j ≠ 0).card = k := by
    refine ⟨_, fun j => f (fun i => if j = i then 1 else 0), ⟨?_, fun γ => ?_⟩, rfl⟩
    · intro h
      apply rational_in_zmultiples_implies_zero
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · have h := hf (Submodule.subset_span ⟨γ, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h
      simpa [smul_eq_mul, mul_comm] using h
  let drop_first_var_aeval := Nat.find hex
  obtain ⟨b, hb, h_dim_bound⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ b' ∈ Rel, drop_first_var_aeval ≤ (Finset.univ.filter fun j => b' j ≠ 0).card :=
    fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  obtain ⟨i0, h_not_in_ideal⟩ := Function.ne_iff.1 hb.1
  have kernel_preservation_bounded_height_polynomials_and_eigenform_exi : b i0 ≠ 0 := h_not_in_ideal
  set exponential_size_bound : Fin n → dual_algebraic_closure_Q := fun j => (b i0)⁻¹ * b j with hb1
  have h_exp_size_eq_one : exponential_size_bound i0 = 1 := inv_mul_cancel₀ kernel_preservation_bounded_height_polynomials_and_eigenform_exi
  have h_exp_size_zero : ∀ j, b j = 0 → exponential_size_bound j = 0 := fun j h => by simp [hb1, h]
  have h_sum_exp_bound : ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∑ j, exponential_size_bound j * γ (c j) = 0 := fun γ => by
    simp only [hb1, mul_assoc, ← Finset.mul_sum, hb.2 γ, mul_zero]
  have hfix : ∀ (δ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q) j, δ (exponential_size_bound j) = exponential_size_bound j := by
    intro δ
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    set product_le_exponential : Fin n → dual_algebraic_closure_Q := fun j => exponential_size_bound j - δ (exponential_size_bound j) with hb2
    have h_product_nonzero : product_le_exponential ≠ 0 := by
      obtain ⟨j, hj⟩ := kernel_nonzero
      exact Function.ne_iff.2 ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
    have sum_galois_eq_zero : ∀ γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q, ∑ j, product_le_exponential j * γ (c j) = 0 := by
      intro γ
      have h1 := h_sum_exp_bound γ
      have h2 := congrArg δ (h_sum_exp_bound (γ.trans δ.symm))
      simp only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply] at h2
      simp only [hb2, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hlt : (Finset.univ.filter fun j => product_le_exponential j ≠ 0).card < drop_first_var_aeval := by
      show _ < Nat.find hex
      rw [← h_dim_bound]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i0, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hj h
        apply hj
        simp [hb2, h_exp_size_zero j h]
      · simp [kernel_preservation_bounded_height_polynomials_and_eigenform_exi]
      · simp [hb2, h_exp_size_eq_one]
    exact absurd (exists_orthogonal_nilpotent_element product_le_exponential ⟨h_product_nonzero, sum_galois_eq_zero⟩) (not_le.2 hlt)
  have hmem : ∀ j, ∃ a : F, algebraMap F dual_algebraic_closure_Q a = exponential_size_bound j := fun j => by
    have : exponential_size_bound j ∈ (⊥ : IntermediateField F dual_algebraic_closure_Q) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 (fun δ => hfix δ j)
    exact IntermediateField.mem_bot.1 this
  choose a ha using hmem
  have hsum : ∑ j, a j • c j = 0 := by
    have := h_sum_exp_bound AlgEquiv.refl
    simpa [Algebra.smul_def, ha] using this
  have h0 := ha i0
  rw [Fintype.linearIndependent_iff.1 hc a hsum i0, map_zero, h_exp_size_eq_one] at h0
  exact zero_ne_one h0

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F dual_algebraic_closure_Q K]

theorem element_as_finite_sum [NumberField F] (hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤) (f : K) :
    ∃ a : dual_algebraic_closure_Q →₀ K₀, f = a.sum fun c k => algebraMap dual_algebraic_closure_Q K c * algebraMap K₀ K k := by
  have := adjoin_eq_top_is_galois F
  have halg : ∀ x ∈ Set.range (algebraMap dual_algebraic_closure_Q K), IsAlgebraic K₀ x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsAlgebraic F c := Algebra.IsAlgebraic.isAlgebraic c
    exact (hc.algHom (IsScalarTower.toAlgHom F dual_algebraic_closure_Q K)).tower_top K₀
  have htop : IntermediateField.adjoin K₀ (Set.range (algebraMap dual_algebraic_closure_Q K)) = ⊤ := by
    set L := IntermediateField.adjoin K₀ (Set.range (algebraMap dual_algebraic_closure_Q K)) with hL
    let L' : IntermediateField dual_algebraic_closure_Q K := L.toSubfield.toIntermediateField fun c =>
      IntermediateField.subset_adjoin K₀ _ ⟨c, rfl⟩
    have hle : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact L.algebraMap_mem k
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ L' := hle (hadj ▸ IntermediateField.mem_top)
    exact hx
  have hf : f ∈ Algebra.adjoin K₀ (Set.range (algebraMap dual_algebraic_closure_Q K)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, htop]
    simp
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : (Submonoid.closure (Set.range (algebraMap dual_algebraic_closure_Q K)) : Set K) =
      Set.range (algebraMap dual_algebraic_closure_Q K) := by
    refine le_antisymm ?_ Submonoid.subset_closure
    intro x hx
    have := (Submonoid.closure_le (S := (algebraMap dual_algebraic_closure_Q K).rangeS.toSubmonoid)).2
      (fun y hy => hy) hx
    exact this
  have hf' : f ∈ Submodule.span K₀ (Set.range (algebraMap dual_algebraic_closure_Q K)) := by
    have := (Subalgebra.mem_toSubmodule _).2 hf
    rwa [Algebra.adjoin_eq_span, nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat] at this
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  refine ⟨a, ?_⟩
  rw [← ha]
  simp only [Finsupp.sum, Algebra.smul_def, mul_comm]

theorem element_as_linear_independent_sum [NumberField F] (hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤)
    (f : K) :
    ∃ (m : ℕ) (b : Fin m → dual_algebraic_closure_Q) (k : Fin m → K₀), LinearIndependent F b ∧
      f = ∑ l, algebraMap dual_algebraic_closure_Q K (b l) * algebraMap K₀ K (k l) := by
  obtain ⟨a, rfl⟩ := element_as_finite_sum (F := F) hadj f
  set C := Submodule.span F (a.support : Set dual_algebraic_closure_Q)
  have : FiniteDimensional F C := FiniteDimensional.span_finset F a.support
  let tower_function_growth_tower_construction := Module.finBasis F C
  have hmem : ∀ c : a.support, (c : dual_algebraic_closure_Q) ∈ C := fun c => Submodule.subset_span c.2
  let r : a.support → Fin (Module.finrank F C) → F := fun c => tower_function_growth_tower_construction.repr ⟨c, hmem c⟩
  refine ⟨_, fun l => (tower_function_growth_tower_construction l : dual_algebraic_closure_Q), fun l => ∑ c : a.support, r c l • a c, ?_, ?_⟩
  · exact tower_function_growth_tower_construction.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  · have hc : ∀ c : a.support,
        (c : dual_algebraic_closure_Q) = ∑ l, algebraMap F dual_algebraic_closure_Q (r c l) * (tower_function_growth_tower_construction l : dual_algebraic_closure_Q) := by
      intro c
      have := congrArg Subtype.val (tower_function_growth_tower_construction.sum_repr ⟨c, hmem c⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
    simp only [hc]
    simp only [map_sum, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end galois_derivation_invariance

namespace galois_derivation_invariance

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F dual_algebraic_closure_Q] [Algebra K₀ K] [Algebra dual_algebraic_closure_Q K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F dual_algebraic_closure_Q K]

theorem derivation_commutes_with_automorphism_galois_derivation_invariance (hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame dual_algebraic_closure_Q K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q)
    (h_alg_indep_ext : ∀ c, σ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c))
    (h_sigma_exists_2 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (x : K) :
    X.D (σ x) = σ (X.D x) := by
  let S : Subfield K :=
    { carrier := {x | X.D (σ x) = σ (X.D x)}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
        simp only [smul_eq_mul, map_add, map_mul]
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp only [map_neg, hx]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
        simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  let E : IntermediateField dual_algebraic_closure_Q K := S.toIntermediateField fun c => by
    show X.D (σ _) = σ (X.D _)
    rw [h_alg_indep_ext, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  have hle : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show X.D (σ _) = σ (X.D _)
    rw [h_sigma_exists_2, hD, h_sigma_exists_2]
  have hx : x ∈ E := hle (hadj ▸ IntermediateField.mem_top)
  exact hx

theorem eq_of_radius_eq {P Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K} (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem invariant (hL : conjecture_bundle_reduced_basis_valuation) [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K]
    (hadj : adjoin dual_algebraic_closure_Q (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame dual_algebraic_closure_Q K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : dual_algebraic_closure_Q ≃+* dual_algebraic_closure_Q)
    (h_alg_indep_ext : ∀ c, σ (algebraMap dual_algebraic_closure_Q K c) = algebraMap dual_algebraic_closure_Q K (γ c))
    (h_sigma_exists_2 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (w : ℕ) (f : K)
    (hf : f ∈ X.R w 0) : σ f ∈ X.R w 0 := by
  have hcomm := derivation_commutes_with_automorphism_galois_derivation_invariance hadj X d hD σ γ h_alg_indep_ext h_sigma_exists_2
  let φ : FieldIsomorphism dual_algebraic_closure_Q K K := ⟨σ, γ, h_alg_indep_ext⟩
  let ψ : FieldIsomorphism dual_algebraic_closure_Q K K := ⟨σ.symm, γ.symm, fun c => by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, h_alg_indep_ext, RingEquiv.apply_symm_apply]⟩
  have h_rk_apply : ∀ Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, (Q.map_3 ψ).map_3 φ = Q := fun Q => by
    apply eq_of_radius_eq
    ext x
    simp [valuation_subring_data_reduced_basis_valuation.map_3, ValuationSubring.mem_comap, φ, ψ]
  have hK : ∀ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, X.K (P.map_3 φ) = X.K P := by
    intro P
    obtain ⟨z, hz⟩ := hL.h_val_surjective dual_algebraic_closure_Q K P
    have h1 := (hL.frame_place_compat dual_algebraic_closure_Q K K φ P z).1
    have h2 := (hL.frame_place_compat dual_algebraic_closure_Q K K φ P (X.D z)).1
    rw [hL.frame_k_formula dual_algebraic_closure_Q K X P z hz, hL.frame_k_formula dual_algebraic_closure_Q K X (P.map_3 φ) (σ z) (h1.trans hz)]
    rw [hcomm]
    exact congrArg Neg.neg h2
  have e : X.R w 0 = bounded_element_submodule dual_algebraic_closure_Q ((w : ℤ) • X.K + 0) := rfl
  rw [e, hL.valuation_ring_membership dual_algebraic_closure_Q K] at hf ⊢
  intro Q
  obtain ⟨P, rfl⟩ : ∃ P : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K, P.map_3 φ = Q := ⟨_, h_rk_apply Q⟩
  have hP := hf P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    smul_eq_mul, hK] at hP ⊢
  unfold valuation_subring_data_reduced_basis_valuation.upper_tail_sup at hP ⊢
  have h1 := (hL.frame_place_compat dual_algebraic_closure_Q K K φ P f).1
  rcases hP with h | h
  · left
    show σ f = 0
    rw [h, map_zero]
  · right
    exact h.trans_eq h1.symm

end

end galois_derivation_invariance

theorem galois_derivation_invariance : scheme_prop_l := by
  intro hL hG hr_applied F K₀ _ _ _ _ h_le_hi K _ _ _ _ _ _ _ _ X d hadj hx hD w
  obtain ⟨⟨ρ, h_ratio_2, h_delta_bound_3⟩, -, hind⟩ := hG F K₀ h_le_hi K X d hadj hx hD
  have hreg : ∀ (w : ℕ) φ, is_wth_power_form d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 :=
    hr_applied F K₀ h_le_hi K X d hadj hx hD
  have h_deformation : ∀ w : ℕ,
      X.R w 0 = Submodule.span dual_algebraic_closure_Q (algebraMap K₀ K '' {φ | is_wth_power_form d w φ}) := by
    intro w
    apply le_antisymm
    · intro f hf
      obtain ⟨m, b, k, hb, rfl⟩ := galois_derivation_invariance.element_as_linear_independent_sum (F := F) hadj f
      have hk : ∀ l, algebraMap K₀ K (k l) ∈ X.R w 0 := by
        intro l
        let channel_compatible : (Fin m → dual_algebraic_closure_Q) →ₗ[dual_algebraic_closure_Q] K :=
          ∑ l, (LinearMap.proj l).smulRight (algebraMap K₀ K (k l))
        have cardinality_bound_5 : ∀ v, channel_compatible v = ∑ l, algebraMap dual_algebraic_closure_Q K (v l) * algebraMap K₀ K (k l) := by
          intro v
          simp [channel_compatible, Algebra.smul_def]
        have hle :
            Submodule.span dual_algebraic_closure_Q (Set.range fun γ : dual_algebraic_closure_Q ≃ₐ[F] dual_algebraic_closure_Q => fun j => γ (b j)) ≤
            (X.R w 0).comap channel_compatible := by
          rw [Submodule.span_le]
          rintro _ ⟨γ, rfl⟩
          show channel_compatible _ ∈ X.R w 0
          rw [cardinality_bound_5]
          have := galois_derivation_invariance.invariant hL hadj X d hD (ρ γ) γ.toRingEquiv (fun c => h_ratio_2 γ c)
            (h_delta_bound_3 γ) w _ hf
          simpa [map_sum, map_mul, h_ratio_2, h_delta_bound_3] using this
        rw [galois_derivation_invariance.galois_orbit_spans F b hb] at hle
        have := hle (Submodule.mem_top (x := Pi.single l 1))
        simpa [cardinality_bound_5, Pi.single_apply] using this
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, (hreg w (k l)).2 (hk l), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hreg w φ).1 hφ
  have hgen : finrank dual_algebraic_closure_Q (X.R 1 0) = genus_2 dual_algebraic_closure_Q K := by
    have h_matrix_eq := hL.linear_dim_growth dual_algebraic_closure_Q K X X.K
    have prod_ne_zero_3 := hL.rank_formula_3 dual_algebraic_closure_Q K X
    have h0 : finrank dual_algebraic_closure_Q (bounded_element_submodule dual_algebraic_closure_Q (X.K - X.K)) = 1 := by
      rw [sub_self]
      have hle := hL.rank_upper_bound_2 dual_algebraic_closure_Q K 0 (by simp [divisor_data.degree_2])
      have : FiniteDimensional dual_algebraic_closure_Q (bounded_element_submodule dual_algebraic_closure_Q (0 : divisor_data dual_algebraic_closure_Q K)) := hL.h_finite_dim_7 dual_algebraic_closure_Q K 0
      have hpos : 0 < finrank dual_algebraic_closure_Q (bounded_element_submodule dual_algebraic_closure_Q (0 : divisor_data dual_algebraic_closure_Q K)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨1, (hL.valuation_ring_membership dual_algebraic_closure_Q K 0 1).2 fun P => Or.inr ?_⟩, ?_⟩
        · have := hL.trivial_on_base dual_algebraic_closure_Q K P 1 one_ne_zero
          rw [map_one] at this
          simp [this]
        · intro h
          exact one_ne_zero (congrArg Subtype.val h)
      simp [divisor_data.degree_2] at hle
      omega
    have hX : X.R 1 0 = bounded_element_submodule dual_algebraic_closure_Q X.K := by simp [Frame.R]
    rw [hX]
    rw [h0] at h_matrix_eq
    omega
  refine ⟨h_deformation w, hgen, fun hw hg => ?_⟩
  set g := genus_2 dual_algebraic_closure_Q K with g_def_2
  let ιF : K₀ →ₗ[F] K := (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  let S : Submodule F K₀ := ((X.R w 0).restrictScalars F).comap ιF
  have hS : ∀ φ, φ ∈ S ↔ is_wth_power_form d w φ := fun φ => (hreg w φ).symm
  have : FiniteDimensional dual_algebraic_closure_Q (X.R w 0) := hL.h_finite_dim_7 dual_algebraic_closure_Q K _
  have finrank_additivity : finrank dual_algebraic_closure_Q (X.R w 0) = dim g w := by
    have e : X.R w 0 = bounded_element_submodule dual_algebraic_closure_Q ((w : ℤ) • X.K + 0) := rfl
    have total_coeff_degree : ((w : ℤ) • X.K + 0).degree_2 = w * (2 * g - 2) := by
      rw [add_zero, ← hL.rank_formula_3 dual_algebraic_closure_Q K X]
      simp only [divisor_data.degree_2]
      rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]
    have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
    have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have := hL.finrank_degree dual_algebraic_closure_Q K ((w : ℤ) • X.K + 0) (by
      rw [total_coeff_degree]
      nlinarith [mul_le_mul_of_nonneg_right hw' (show (0 : ℤ) ≤ 2 * g - 2 by linarith)])
    rw [total_coeff_degree] at this
    rw [e]
    show finrank dual_algebraic_closure_Q (bounded_element_submodule dual_algebraic_closure_Q _) = (2 * w - 1) * (g - 1)
    zify [show 1 ≤ 2 * w by omega, show 1 ≤ g by omega]
    rw [this]
    ring
  have hbound : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → (∀ i, e i ∈ S) →
      N ≤ finrank dual_algebraic_closure_Q (X.R w 0) := by
    intro N e he hS'
    have hi := hind N e he
    let v : Fin N → X.R w 0 := fun i => ⟨algebraMap K₀ K (e i), hS' i⟩
    have hcomp : algebraMap K₀ K ∘ e = (X.R w 0).subtype ∘ v := rfl
    rw [hcomp] at hi
    have frame_derivative_formula : LinearIndependent dual_algebraic_closure_Q v := LinearIndependent.of_comp _ hi
    simpa using frame_derivative_formula.fintype_card_le_finrank
  have hfin : FiniteDimensional F S := by
    let weight_function_for_triple := Basis.ofVectorSpace F S
    have : Finite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let em := Infinite.natEmbedding (Basis.ofVectorSpaceIndex F S)
      let e : Fin (finrank dual_algebraic_closure_Q (X.R w 0) + 1) → K₀ := fun j => (weight_function_for_triple (em j) : K₀)
      have he : LinearIndependent F e :=
        (weight_function_for_triple.linearIndependent.comp _ (em.injective.comp Fin.val_injective)).map' S.subtype
          (Submodule.ker_subtype S)
      have := hbound _ e he (fun j => (weight_function_for_triple (em j)).2)
      omega
    exact Module.Finite.of_basis weight_function_for_triple
  let tower_function_growth_tower_construction := Module.finBasis F S
  let e0 : Fin (finrank F S) → K₀ := fun i => (tower_function_growth_tower_construction i : K₀)
  have he0 : LinearIndependent F e0 := tower_function_growth_tower_construction.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have evaluated_at_t : Submodule.span F (Set.range e0) = S := by
    have : Set.range e0 = S.subtype '' Set.range tower_function_growth_tower_construction := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, tower_function_growth_tower_construction.span_eq, Submodule.map_top, Submodule.range_subtype]
  have padic_val_bound : finrank F S ≤ finrank dual_algebraic_closure_Q (X.R w 0) := hbound _ e0 he0 (fun i => (tower_function_growth_tower_construction i).2)
  have h_card_sum_2 : finrank dual_algebraic_closure_Q (X.R w 0) ≤ finrank F S := by
    have : FiniteDimensional dual_algebraic_closure_Q (Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K ∘ e0))) :=
      FiniteDimensional.span_of_finite dual_algebraic_closure_Q (Set.finite_range _)
    have hsub : X.R w 0 ≤ Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K ∘ e0)) := by
      rw [h_deformation w, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      have quasiconvex_descendant : φ ∈ Submodule.span F (Set.range e0) := by rw [evaluated_at_t]; exact (hS φ).2 hφ
      have hm : ιF φ ∈ (Submodule.span F (Set.range e0)).map ιF :=
        Submodule.mem_map_of_mem quasiconvex_descendant
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact Submodule.span_le_restrictScalars F dual_algebraic_closure_Q _ hm
    calc finrank dual_algebraic_closure_Q (X.R w 0)
        ≤ finrank dual_algebraic_closure_Q (Submodule.span dual_algebraic_closure_Q (Set.range (algebraMap K₀ K ∘ e0))) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin (finrank F S)) := finrank_range_le_card _
      _ = finrank F S := Fintype.card_fin _
  have hN : finrank F S = dim g w := by rw [← finrank_additivity]; omega
  have hsurj : Function.Surjective (Fin.cast hN.symm) := fun i => ⟨Fin.cast hN i, by simp⟩
  refine ⟨e0 ∘ Fin.cast hN.symm, he0.comp _ (Fin.cast_injective _), fun φ => ?_⟩
  rw [hsurj.range_comp, evaluated_at_t, hS]

end bounded_height_framework.scheme_height_bounds.Scheme
