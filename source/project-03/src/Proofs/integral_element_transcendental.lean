import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace base_field_adjoin_degree

open Module IntermediateField IsLocalRing

variable {M : auxiliary_polynomial_system_height_bound_transcendence}

def integral_element_add_subgroup (ψ : M.K) (A : Subalgebra M.O M.K) : AddSubgroup M.K where
  carrier := {x | witt_vanishing_criterion ψ A x}
  add_mem' {x y} hx hy := by
    have hx' : witt_vanishing_criterion ψ A x := hx
    have hy' : witt_vanishing_criterion ψ A y := hy
    intro P hP hA hψ
    rw [mul_add]
    exact add_mem (hx' P hP hA hψ) (hy' P hP hA hψ)
  zero_mem' := by
    intro P _ _ _
    rw [mul_zero]
    exact P.zero_mem
  neg_mem' {x} hx := by
    have hx' : witt_vanishing_criterion ψ A x := hx
    intro P hP hA hψ
    rw [mul_neg]
    exact neg_mem (hx' P hP hA hψ)

lemma integral_element_mul_by_algebra_element {ψ : M.K} {A : Subalgebra M.O M.K} {a x : M.K} (ha : a ∈ A)
    (hx : witt_vanishing_criterion ψ A x) : witt_vanishing_criterion ψ A (a * x) := by
  intro P hP hA hψ
  rw [mul_left_comm]
  exact mul_mem (hA ha) (hx P hP hA hψ)

lemma integral_element_divisibility_integral_element_transcendental_inverse {Γ : matrix_filtration_data M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    {ψ t x : M.K} (hA : good_chart_condition Γ Q A) (ht : pole_order_condition ψ A t) (hx : x ∈ A)
    (boolean_component_weight : witt_vanishing_criterion ψ A x) : ∃ a' ∈ A, x = t * a' := by
  refine (ht.2 x hx).1 ?_
  refine hA.normal (x * ψ) ?_
  intro P hP h_sigma_5
  by_cases hψ : ψ ∈ P
  · exact mul_mem (h_sigma_5 hx) hψ
  · rw [mul_comm]
    exact boolean_component_weight P hP h_sigma_5 hψ

lemma transcendental_inv_integral_closure_valuation_2 {F K : Type} [Field F] [Field K] [Algebra F K] {ψ : K}
    (hψ : Transcendental F ψ) : Transcendental F ψ⁻¹ :=
  fun h => hψ (IsAlgebraic.inv_iff.mp h)

lemma inverse_times_integral_element_is_integral (intro_hyp : transcendental_valuation_structure) {ψ : M.K} (hψ : Transcendental M.F ψ)
    (A : Subalgebra M.O M.K) {r : M.K} (hr : r ∈ convex_closure M.F ψ⁻¹) :
    witt_vanishing_criterion ψ A (ψ⁻¹ * r) := by
  intro P hP _ psi_not_in_p
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left psi_not_in_p
  have hsub := ((intro_hyp M.F M.K M.function.1 ψ⁻¹ (transcendental_inv_integral_closure_valuation_2 hψ)).2.1 P hP).2 hinv
  rw [← mul_assoc, mul_inv_cancel₀ hψ.ne_zero, one_mul]
  exact hsub hr

lemma adjoin_inv_eq_adjoin_kaehler_differential_adjoin {F K : Type} [Field F] [Field K] [Algebra F K] (ψ : K) : F⟮ψ⁻¹⟯ = F⟮ψ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self F ψ)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self F ψ⁻¹)

lemma loc_scale {O F ι : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [Fintype ι] (g : ι → F) (hg : ∃ i, g i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ d : ι → O, (∀ i, algebraMap O F (d i) = c * g i) ∧ ∃ i, IsUnit (d i) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => ValuationRing.valuation O F (g i)) ⟨hg.choose, Finset.mem_univ _⟩
  have kernel_nonzero : g i₀ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hg
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hi ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  have hint : ∀ i, ∃ d : O, algebraMap O F d = (g i₀)⁻¹ * g i := by
    intro i
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    rw [inv_mul_le_one₀]
    · exact hi₀ i (Finset.mem_univ _)
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr kernel_nonzero)
  choose d hd using hint
  refine ⟨(g i₀)⁻¹, inv_ne_zero kernel_nonzero, d, hd, i₀, ?_⟩
  have h1 : algebraMap O F (d i₀) = algebraMap O F 1 := by
    rw [hd, inv_mul_cancel₀ kernel_nonzero, map_one]
  rw [IsFractionRing.injective O F h1]
  exact isUnit_one

lemma integral_basis_mod_maximal_ideal (hPl : ramification_filtration) (symplectic_faithful : good_hypothesis) {Γ : matrix_filtration_data M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} {ψ : M.K} (hA : good_chart_condition Γ Q A) (t : Γ.V) (ht : pole_order_condition ψ A t.1)
    (π : M.O) (hπ : π ∈ maximalIdeal M.O) :
    ∃ α : Fin (valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ t)) → Γ.V, (∀ j, (α j).1 ∈ A) ∧
      ∀ (d : Fin (valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ t)) → M.O) (y : M.K), y ∈ A →
        witt_vanishing_criterion ψ A (∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y) →
          ∀ j, d j ∈ maximalIdeal M.O := by
  classical
  obtain ⟨-, -, -, hW⟩ := hPl M.residue_field_field_extension_valuation Γ.L (symplectic_faithful M Γ).2.1
  have hball : ∀ σ f, f ∈ valuation_ideal_span M.residue_field_field_extension_valuation Q σ ↔ Q.valuation f ≤ Q.valuation σ :=
    fun σ => ((hW Q hA.base).2 σ).1
  obtain ⟨v, boolean_component_weight⟩ : ∃ v : Fin (valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ t)) → Quot (valuation_ideal_span M.residue_field_field_extension_valuation Q 1) (valuation_ideal_span M.residue_field_field_extension_valuation Q (Γ.ρ t)),
      LinearIndependent M.residue_field_field_extension_valuation v := by
    by_cases hfin : FiniteDimensional M.residue_field_field_extension_valuation (Quot (valuation_ideal_span M.residue_field_field_extension_valuation Q 1) (valuation_ideal_span M.residue_field_field_extension_valuation Q (Γ.ρ t)))
    · exact ⟨_, (Module.finBasis M.residue_field_field_extension_valuation _).linearIndependent⟩
    · have h0 : valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ t) = 0 := Module.finrank_of_not_finite hfin
      have : IsEmpty (Fin (valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation Q (Γ.ρ t))) := by
        rw [h0]
        infer_instance
      exact ⟨fun j => (IsEmpty.false j).elim, linearIndependent_empty_type⟩
  have hlift : ∀ j, ∃ a : Γ.V, a.1 ∈ A ∧ ∃ h : Γ.ρ a ∈ valuation_ideal_span M.residue_field_field_extension_valuation Q 1,
      Submodule.Quotient.mk ⟨Γ.ρ a, h⟩ = v j := by
    intro j
    obtain ⟨⟨f, hf⟩, hfv⟩ := Submodule.Quotient.mk_surjective _ (v j)
    have lin_indep : f ∈ (Q : Set Γ.L) := by
      have h1 := (hball 1 f).1 hf
      rw [map_one] at h1
      exact (Q.valuation_le_one_iff f).1 h1
    rw [← hA.image] at lin_indep
    obtain ⟨a, h_succ_le_pow_two, rfl⟩ := lin_indep
    exact ⟨a, h_succ_le_pow_two, hf, hfv⟩
  choose α norm_bound_2 h_log_bound_12 h_alpha using hlift
  refine ⟨α, norm_bound_2, fun d y hy h_homogeneous_in_set => ?_⟩
  have hxA : ∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y ∈ A :=
    A.add_mem (A.sum_mem fun j _ => A.mul_mem (A.algebraMap_mem _) (norm_bound_2 j))
      (A.mul_mem (A.algebraMap_mem _) hy)
  obtain ⟨a', h_divisibility_11, hxa⟩ := integral_element_divisibility_integral_element_transcendental_inverse hA ht hxA h_homogeneous_in_set
  have hx1 : (∑ j, ⟨_, Γ.base (d j)⟩ * α j + ⟨_, Γ.base π⟩ * ⟨y, hA.le hy⟩ : Γ.V) =
      t * ⟨a', hA.le h_divisibility_11⟩ := by
    apply Γ.V.subtype_injective
    simp only [map_add, map_sum, map_mul, ValuationSubring.subtype_apply]
    exact hxa
  have hx2 := congrArg Γ.ρ hx1
  simp only [map_add, map_sum, map_mul, Γ.const, (residue_eq_zero_iff π).mpr hπ, map_zero,
    zero_mul, add_zero] at hx2
  have h_rho_in_q : Γ.ρ ⟨a', hA.le h_divisibility_11⟩ ∈ Q := by
    have : Γ.ρ ⟨a', hA.le h_divisibility_11⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]
      exact ⟨_, h_divisibility_11, rfl⟩
    exact this
  have hmem : ∑ j, residue M.O (d j) • Γ.ρ (α j) ∈ valuation_ideal_span M.residue_field_field_extension_valuation Q (Γ.ρ t) := by
    rw [hball]
    simp only [Algebra.smul_def]
    rw [hx2, map_mul]
    exact mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h_rho_in_q)
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∑ j, residue M.O (d j) • v j = 0 := by
    have h1 : ∑ j, residue M.O (d j) • v j = (((valuation_ideal_span M.residue_field_field_extension_valuation Q (Γ.ρ t)).submoduleOf
        (valuation_ideal_span M.residue_field_field_extension_valuation Q 1)).mkQ (∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_log_bound_12 j⟩ : valuation_ideal_span M.residue_field_field_extension_valuation Q 1))) := by
      simp only [map_sum, map_smul, Submodule.mkQ_apply, h_alpha]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show ((∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_log_bound_12 j⟩ : valuation_ideal_span M.residue_field_field_extension_valuation Q 1) : valuation_ideal_span M.residue_field_field_extension_valuation Q 1) : Γ.L)
      ∈ valuation_ideal_span M.residue_field_field_extension_valuation Q (Γ.ρ t)
    rw [Submodule.coe_sum]
    exact hmem
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp boolean_component_weight _ house_zero_eq_zero_house_function_and_theta_polynomials j)

end base_field_adjoin_degree

theorem base_field_adjoin_degree : prop_i_field_extension_valuation := by
  intro h_last_5 intro_hyp hPl symplectic_faithful _ h_main_goal_2 M ι _ Γ Q A ψ hA hinj hψ t ht
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_pi_in_subring : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have pi_ne_zero_2 : π ≠ 0 := hπ.ne_zero
  have h_level : algebraMap M.O M.K π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr pi_ne_zero_2)
  have hl := fun i => base_field_adjoin_degree.integral_basis_mod_maximal_ideal hPl symplectic_faithful (hA i) (t i) (ht i) π h_pi_in_subring
  choose α norm_bound_2 h_alpha_eq_pr using hl
  have happ : ∀ p : (Σ i, Fin (valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation (Q i) ((Γ i).ρ (t i)))), ∃ b ∈ convex_closure M.F ψ⁻¹,
      ∀ k, ∃ a' ∈ A k, witt_vanishing_criterion ψ (A k) (b - (if k = p.1 then
        (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - a') := by
    intro p
    refine h_main_goal_2 M ι Γ Q A ψ hA hinj hψ _ (fun k => ⟨π, pi_ne_zero_2, ?_⟩)
    split_ifs with h
    · subst h
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ h_level, one_mul]
      exact norm_bound_2 _ _
    · rw [smul_zero]
      exact (A k).zero_mem
  choose b h_ceil_bound_3 w h_w_ne_zero hw using happ
  have h_pi_in_sq : algebraMap M.O M.K π ∈ convex_closure M.F ψ⁻¹ := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (convex_closure M.F ψ⁻¹).algebraMap_mem _
  have aeval_in_ring_2 : ∀ p, algebraMap M.O M.K π * b p ∈ (convex_closure M.F ψ⁻¹).toSubmodule :=
    fun p => (convex_closure M.F ψ⁻¹).mul_mem h_pi_in_sq (h_ceil_bound_3 p)
  have h_psi_injective_2 := base_field_adjoin_degree.transcendental_inv_integral_closure_valuation_2 hψ
  have h_log_height_4 := intro_hyp M.F M.K M.function.1 ψ⁻¹ h_psi_injective_2
  have hrank := h_log_height_4.2.2.2.2
  rw [base_field_adjoin_degree.adjoin_inv_eq_adjoin_kaehler_differential_adjoin] at hrank
  have hind : LinearIndependent M.F (fun p => (Submodule.Quotient.mk
      (⟨algebraMap M.O M.K π * b p, aeval_in_ring_2 p⟩ : (convex_closure M.F ψ⁻¹).toSubmodule) :
      Quot (convex_closure M.F ψ⁻¹).toSubmodule
        ((convex_closure M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra kernel_nonzero
    push Not at kernel_nonzero
    obtain ⟨c, -, d, hd, ⟨k₀, j₀⟩, hu⟩ := base_field_adjoin_degree.loc_scale (O := M.O) g kernel_nonzero
    have hg' : ((∑ p, g p • (⟨algebraMap M.O M.K π * b p, aeval_in_ring_2 p⟩ :
        (convex_closure M.F ψ⁻¹).toSubmodule) : (convex_closure M.F ψ⁻¹).toSubmodule) : M.K) ∈
        (convex_closure M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹) := by
      have h1 : Submodule.mkQ (((convex_closure M.F ψ⁻¹).toSubmodule.map
          (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
          (convex_closure M.F ψ⁻¹).toSubmodule) (∑ p, g p • (⟨algebraMap M.O M.K π * b p, aeval_in_ring_2 p⟩ :
          (convex_closure M.F ψ⁻¹).toSubmodule)) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Submodule.mkQ_apply] using hg
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [Submodule.coe_sum] at hg'
    obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hg'
    rw [LinearMap.mulLeft_apply] at hr'
    have hy : ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) =
        ψ⁻¹ * (algebraMap M.F M.K c * r) := by
      rw [mul_left_comm, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hd p, Submodule.coe_smul, Algebra.smul_def,
        map_mul, mul_assoc]
    have h_basis_ext : algebraMap M.F M.K c * r ∈ convex_closure M.F ψ⁻¹ :=
      (convex_closure M.F ψ⁻¹).mul_mem ((convex_closure M.F ψ⁻¹).algebraMap_mem c) hr
    have hvy := base_field_adjoin_degree.inverse_times_integral_element_is_integral intro_hyp hψ (A k₀) h_basis_ext
    rw [← hy] at hvy
    have h_sum_bound_4 : witt_vanishing_criterion ψ (A k₀) (∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
        - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀)) := by
      refine (base_field_adjoin_degree.integral_element_add_subgroup ψ (A k₀)).sum_mem fun p _ => ?_
      refine base_field_adjoin_degree.integral_element_mul_by_algebra_element ((A k₀).algebraMap_mem _) ?_
      have h1 := base_field_adjoin_degree.integral_element_mul_by_algebra_element ((A k₀).algebraMap_mem π) (hw p k₀)
      have he : algebraMap M.O M.K π * b p - (if k₀ = p.1 then (α p.1 p.2).1 else 0) -
          algebraMap M.O M.K π * w p k₀ = algebraMap M.O M.K π * (b p - (if k₀ = p.1 then
          (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - w p k₀) := by
        split_ifs
        · rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ h_level, one_mul]
        · ring
      rw [he]
      exact h1
    have hsplit : ∑ p : (Σ i, Fin (valuation_rank_field_extension_valuation M.residue_field_field_extension_valuation (Q i) ((Γ i).ρ (t i)))),
        algebraMap M.O M.K (d p) * (if k₀ = p.1 then (α p.1 p.2).1 else 0) =
        ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hx : witt_vanishing_criterion ψ (A k₀) (∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
        algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀) := by
      have h1 : witt_vanishing_criterion ψ (A k₀) (_ - _) := (base_field_adjoin_degree.integral_element_add_subgroup ψ (A k₀)).sub_mem hvy h_sum_bound_4
      have he : ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
          algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀ =
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) -
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
            - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀) := by
        rw [← hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [he]
      exact h1
    have hyA : ∑ p, algebraMap M.O M.K (d p) * w p k₀ ∈ A k₀ :=
      (A k₀).sum_mem fun p _ => (A k₀).mul_mem ((A k₀).algebraMap_mem _) (h_w_ne_zero p k₀)
    have hmax := h_alpha_eq_pr k₀ (fun j => d ⟨k₀, j⟩) _ hyA hx j₀
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmax) hu
  have hfd : FiniteDimensional (IntermediateField.adjoin M.F {ψ}) M.K :=
    (h_last_5 M.F M.K M.function.1).1 ψ hψ
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  have : Module.Finite M.F (Quot (convex_closure M.F ψ⁻¹).toSubmodule
      ((convex_closure M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) :=
    Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma, hrank] at hcard
  simpa only [Fintype.card_fin] using hcard

end bounded_height_framework.smooth_proper_integral_curve
