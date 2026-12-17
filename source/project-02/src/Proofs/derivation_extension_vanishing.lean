import Proofs.flat_derivation_extension

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_extension_vanishing

open bounded_height_framework.reduced_basis_valuation bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction Module IntermediateField
open scoped Classical

theorem derivation_extension_derivation_extension_vanishing (hA : transfer_properties) (hC : flatness_and_rank_transfer) {Ω F Ω' F' : Type} [Field Ω] [Field F] [Algebra Ω F]
    [alg_closed_char_zero_with_transcendental_ext Ω F] [Field Ω'] [Field F'] [Algebra Ω' F'] [IsAlgClosed Ω'] (ι : Ω →+* Ω')
    (j : F →+* F') (h : compatible_field_extension ι j) (d : Derivation ℤ Ω' Ω') (hd : ∀ c, d (ι c) = 0) :
    ∃ a : Derivation ℤ F' F', good_element_condition_growth_sequence_moments d a ∧ ∀ P : valuation_subring_data_reduced_basis_valuation Ω' F', P.upper_tail_sup 0 (a P.frame_K_of_other_place) := by
  have h0 : good_element_condition_growth_sequence_moments (0 : Derivation ℤ Ω Ω) (0 : Derivation ℤ F F) := fun c => by simp
  obtain ⟨a, ha, haj⟩ := (hA Ω F Ω' F' ι j h).2.2.2.2.2.2.2 0 0 d h0 (fun c => by simp [hd])
  exact ⟨a, ha, ((hC Ω F Ω' F' ι j h 0 0 d a h0 ha (fun f => by simp [haj])).1).1
    fun P => Or.inl (by simp)⟩

def kernel_of_derivation_frame_existence_construction {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω] [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω')
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0) :
    IntermediateField ℂ Ω where
  carrier := {μ | δ (e μ) = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul, Derivation.leibniz] at *
    simp [ha, hb]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    simp [ha, hb]
  algebraMap_mem' c := by simp [hc]
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, map_inv₀, Derivation.leibniz_inv] at *
    simp [ha]

theorem derivation_vanishes_on_transcendence_basis_derivation_extension_vanishing (hD : derivation_nondegeneracy) {Ω Ω' : Type} [Field Ω] [Field Ω'] [Algebra ℂ Ω]
    [Algebra ℂ Ω'] (e : Ω →ₐ[ℂ] Ω') {s : Set Ω} (ht : IsTranscendenceBasis ℂ ((↑) : s → Ω))
    (δ : Derivation ℤ Ω' Ω') (hc : ∀ c : ℂ, δ (algebraMap ℂ Ω' c) = 0)
    (hs : ∀ l : s, δ (e l) = 0) (μ : Ω) : δ (e μ) = 0 := by
  have hle : adjoin ℂ (Set.range ((↑) : s → Ω)) ≤ kernel_of_derivation_frame_existence_construction e δ hc :=
    adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact hs l)
  set L := adjoin ℂ (Set.range ((↑) : s → Ω))
  let _ : Algebra L Ω' := (e.toRingHom.comp (algebraMap L Ω)).toAlgebra
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hμ : IsAlgebraic L μ := ht.isAlgebraic_field.isAlgebraic μ
  let f : Ω →ₐ[L] Ω' := { e.toRingHom with commutes' := fun _ => rfl }
  exact ((hD L Ω').2 (e μ)).mp (hμ.algHom f) δ (fun c => hle c.2)

theorem matrix_injectivity_preserved_under_ring_hom {ι κ K K' : Type} [Fintype ι] [Fintype κ] [Field K] [Field K'] (σ : K →+* K')
    (A : Matrix ι κ K) (hA : ∀ c : ι → K, (∀ m, ∑ k, c k * A k m = 0) → c = 0) (c' : ι → K')
    (hc : ∀ m, ∑ k, c' k * σ (A k m) = 0) : c' = 0 := by
  have hinj : LinearMap.ker (Matrix.toLin' A.transpose) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro c hc0
    apply hA c
    intro m
    have := congrFun hc0 m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using this
  obtain ⟨g, hg⟩ := (Matrix.toLin' A.transpose).exists_leftInverse_of_injective hinj
  have hB : LinearMap.toMatrix' g * A.transpose = 1 := by
    rw [← LinearMap.toMatrix'_toLin' A.transpose, ← LinearMap.toMatrix'_comp, hg,
      LinearMap.toMatrix'_id]
  have hz : (A.transpose.map σ).mulVec c' = 0 := by
    funext m
    simpa [Matrix.mulVec, dotProduct, mul_comm] using hc m
  calc c' = ((LinearMap.toMatrix' g * A.transpose).map σ).mulVec c' := by
        rw [hB, Matrix.map_one _ σ.map_zero σ.map_one, Matrix.one_mulVec]
    _ = 0 := by
        rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]

theorem derivation_vanishing_compatibility (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (hD : derivation_nondegeneracy) (hE : combined_properties_conjunction_derivation_extension_lattice_reduction)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (n : ℕ)
    (pred_trace : Algebra.trdeg ℂ Ω = n) (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ d : Derivation ℤ Ω Ω, linear_constraints d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : compatible_field_extension i.toRingHom j)
    (he : compatible_field_extension e.toRingHom j') (d' : Derivation ℤ Ω' Ω') (hd' : ∀ c, d' (i c) = 0)
    (μ : Ω) : d' (e μ) = 0 := by
  have : CharZero Ω := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := Ω) (F := F)
  obtain ⟨hA, hB, hC, -⟩ := hE
  obtain ⟨x, hx, -⟩ := alg_closed_char_zero_with_transcendental_ext.finite_type_integral_finitely_generated (k := Ω) (F := F)
  obtain ⟨formal_derivative_coefficientwise, rep_zero_witness⟩ := hL.exists_derivation_unit Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  let X : Frame Ω F := ⟨x, formal_derivative_coefficientwise, rep_zero_witness⟩
  have hA' := hA Ω F Ω' F' e.toRingHom j' he
  have : alg_closed_char_zero_with_transcendental_ext Ω' F' := hA'.1
  obtain ⟨X', h_prime_ctrl, -, ring_hom_condition⟩ := hB Ω F Ω' F' e.toRingHom j' he X
  obtain ⟨hlift, θ, theta_exists, h_theta_bound_3, -⟩ := hP Ω F X
  obtain ⟨-, θ', h_theta_witness, h_theta_prop_2, -⟩ := hP Ω' F' X'
  obtain ⟨s, ht⟩ := exists_isTranscendenceBasis ℂ Ω
  have : Finite s := by
    rw [← Cardinal.lt_aleph0_iff_finite, ht.cardinalMk_eq_trdeg, pred_trace]
    exact Cardinal.natCast_lt_aleph0
  have : Fintype s := Fintype.ofFinite s
  have valuation_bound_estimate_discriminant_solution_decomposition : ∀ k : s, ∃ p : Derivation ℤ Ω Ω, (∀ c : ℂ, p (algebraMap ℂ Ω c) = 0) ∧
      ∀ l : s, p l = if l = k then 1 else 0 := fun k => by
    obtain ⟨p, hp0, hp1⟩ := ((hD ℂ Ω).1 s (↑) ht 0 fun l => if l = k then 1 else 0).exists
    exact ⟨p, fun c => by simpa using hp0 c, hp1⟩
  choose p hp0 hp1 using valuation_bound_estimate_discriminant_solution_decomposition
  choose a ha using fun k => (hlift (p k) 0).exists
  have h_derivation_rule_2 : ∀ k, ∃ p' : Derivation ℤ Ω' Ω', ∀ c, p' (e c) = e (p k c) := fun k => by
    let _ : Algebra Ω Ω' := e.toRingHom.toAlgebra
    obtain ⟨κ, y, hy⟩ := exists_isTranscendenceBasis' Ω Ω'
    obtain ⟨q, hq, -⟩ := ((hD Ω Ω').1 κ y hy ((Algebra.linearMap Ω Ω').compDer (p k)) 0).exists
    exact ⟨q, fun c => hq c⟩
  choose p' hp' using h_derivation_rule_2
  choose b hb hbj using fun k => hA'.2.2.2.2.2.2.2 (p k) (a k) (p' k) (ha k).1 (hp' k)
  have homomorphism_lift_via_surjection : ∀ k, ∀ q ∈ X.R 2 0, frame_deriv_sum X' (b k) (j' q) = e (frame_deriv_sum X (a k) q) := fun k q hq =>
    (hC Ω F Ω' F' e.toRingHom j' he (p k) (a k) (p' k) (b k) (ha k).1 (hb k) (hbj k)).2 X X'
      h_prime_ctrl q hq
  have hmem : ∀ q ∈ X.R 2 0, j' q ∈ X'.R 2 0 := fun q hq => by
    rw [ring_hom_condition]; exact Submodule.subset_span ⟨q, hq, rfl⟩
  have hci : ∀ z : ℂ, d' (algebraMap ℂ Ω' z) = 0 := fun z => by
    rw [← i.commutes z]; exact hd' _
  have hcp : ∀ k (z : ℂ), p' k (algebraMap ℂ Ω' z) = 0 := fun k z => by
    rw [← e.commutes z, hp', hp0, map_zero]
  set c : s → Ω' := fun k => d' (e k)
  have hsum : ∀ w, (∑ k, c k • p' k) w = ∑ k, c k * p' k w := fun w => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
    simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply]
  have h_prod_bound : ∀ ν, (d' - ∑ k, c k • p' k) (e ν) = 0 := by
    refine derivation_vanishes_on_transcendence_basis_derivation_extension_vanishing hD e ht _ (fun z => ?_) (fun l => ?_)
    · simp [hsum, hci, hcp]
    · simp only [Derivation.coe_sub, Pi.sub_apply, hsum, hp', hp1]
      simp [c]
  have h_theta_le_bound : θ' d' = 0 := (h_theta_prop_2 d').mpr (derivation_extension_derivation_extension_vanishing hA hC i.toRingHom j hi d' hd')
  have h_theta_bound_4 : θ' (d' - ∑ k, c k • p' k) = 0 :=
    (h_theta_prop_2 _).mpr (derivation_extension_derivation_extension_vanishing hA hC e.toRingHom j' he _ h_prod_bound)
  have h_last_16 : θ' (∑ k, c k • p' k) = 0 := by
    have := congrArg₂ (· - ·) h_theta_le_bound h_theta_bound_4
    simpa [map_sub] using this
  have : FiniteDimensional Ω (X.R 2 0) := hL.h_finite_dim_7 Ω F _
  let geometric_sum_def := Module.finBasis Ω (X.R 2 0)
  let M : Matrix s (Fin (finrank Ω (X.R 2 0))) Ω := fun k m => θ (p k) (geometric_sum_def m)
  have hM : ∀ v : s → Ω, (∀ m, ∑ k, v k * M k m = 0) → v = 0 := fun v frame_derivative_formula => by
    have hz : θ (∑ k, v k • p k) = 0 := by
      refine geometric_sum_def.ext fun m => ?_
      simpa [M, map_sum, LinearMap.sum_apply] using frame_derivative_formula m
    have h_linear_map_2 : linear_constraints (∑ k, v k • p k) := fun z => by
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum]
      simp [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp0]
    have h0 := homogeneous_lift_valuation_coefficient_matrix_encoding _ h_linear_map_2 ((h_theta_bound_3 _).mp hz)
    funext l
    have := congrArg (fun D : Derivation ℤ Ω Ω => D l) h0
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum] at this
    simpa [Finset.sum_apply, Derivation.coeFnAddMonoidHom_apply, hp1] using this
  have hc0 : c = 0 := by
    refine matrix_injectivity_preserved_under_ring_hom e.toRingHom M hM c fun m => ?_
    have := congrArg (fun L : X'.R 2 0 →ₗ[Ω'] Ω' => L ⟨j' (geometric_sum_def m), hmem _ (geometric_sum_def m).2⟩) h_last_16
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← h_theta_witness _ _ (hb k), homomorphism_lift_via_surjection k _ (geometric_sum_def m).2, theta_exists _ _ (ha k).1]
    rfl
  exact derivation_vanishes_on_transcendence_basis_derivation_extension_vanishing hD e ht d' hci (fun l => congrFun hc0 l) μ

theorem range_inclusion_of_compatible_embeddings (hL : conjecture_bundle_reduced_basis_valuation) (hP : derivation_extension_and_trace) (hD : derivation_nondegeneracy) (hE : combined_properties_conjunction_derivation_extension_lattice_reduction)
    {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [alg_closed_char_zero_with_transcendental_ext Ω F] (n : ℕ)
    (pred_trace : Algebra.trdeg ℂ Ω = n) (homogeneous_lift_valuation_coefficient_matrix_encoding : ∀ d : Derivation ℤ Ω Ω, linear_constraints d → Flat F d → d = 0)
    {Ω' F' : Type} [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω']
    (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F') (hi : compatible_field_extension i.toRingHom j)
    (he : compatible_field_extension e.toRingHom j') : Set.range e ⊆ Set.range i := by
  rintro _ ⟨μ, rfl⟩
  have : CharZero Ω := alg_closed_char_zero_with_transcendental_ext.char_zero_k (k := Ω) (F := F)
  have : IsAlgClosed Ω := alg_closed_char_zero_with_transcendental_ext.h_alg_closed (k := Ω) (F := F)
  let _ : Algebra Ω Ω' := i.toRingHom.toAlgebra
  have halg : IsAlgebraic Ω (e μ) := ((hD Ω Ω').2 (e μ)).mpr fun d hd =>
    derivation_vanishing_compatibility hL hP hD hE n pred_trace homogeneous_lift_valuation_coefficient_matrix_encoding i e j j' hi he d hd μ
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one Ω (e μ)
    (IsAlgClosed.degree_eq_one_of_irreducible Ω (minpoly.irreducible halg.isIntegral))
  exact ⟨c, hc⟩

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction.derivation_extension_vanishing

namespace bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction

open derivation_extension_vanishing in
theorem prop_chain_c_main_result : prop_chain_c_derivation_extension_lattice_reduction := by
  intro hL hP hD hE _ Ω F _ _ _ _ _ _ pred_trace homogeneous_lift_valuation_coefficient_matrix_encoding Ω' F' _ _ _ _ _ i e j j' hi he
  exact Set.Subset.antisymm (range_inclusion_of_compatible_embeddings hL hP hD hE _ pred_trace homogeneous_lift_valuation_coefficient_matrix_encoding e i j' j he hi)
    (range_inclusion_of_compatible_embeddings hL hP hD hE _ pred_trace homogeneous_lift_valuation_coefficient_matrix_encoding i e j j' hi he)

end bounded_height_framework.reduced_basis_valuation.derivation_extension_lattice_reduction
