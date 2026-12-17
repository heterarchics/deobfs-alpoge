import Proofs.field_valuation_structure

noncomputable section

namespace bounded_height_framework.smooth_proper_integral_curve

open height_bound_conjectures_2

namespace valuation_subring_extension

theorem var_selector {K Ω : Type} [Field K] [Field Ω] (C : Subring K) (χ : C →+* Ω)
    (hχ : Function.Surjective χ) (w : ValuationSubring Ω) (hC : valuation_ring_homomorphism_property) :
    ∃ P W : ValuationSubring K, (∀ b : C, b.1 ∈ P) ∧
      (∀ b : C, P.valuation b.1 < 1 ↔ χ b = 0) ∧
      (∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → χ b ∈ w → f ∈ W) ∧
      ∀ f ∈ P, ∀ b : C, P.valuation (b.1 - f) < 1 → w.valuation (χ b) < 1 →
        W.valuation f < 1 := by
  obtain ⟨P, h_intro_13, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker χ)
    (RingHom.ker_ne_top χ)
  have existence_of_differentiable_determinant_function : ∀ b : C, χ b = 0 → P.valuation b.1 < 1 := fun b hb =>
    (ValuationSubring.mem_nonunits_iff P).1 (hI ⟨b, RingHom.mem_ker.2 hb, rfl⟩)
  let f_residue_map : C →+* IsLocalRing.ResidueField P :=
    (IsLocalRing.residue P).comp (Subring.inclusion h_intro_13)
  have rho_le_bound_2 : RingHom.ker χ ≤ RingHom.ker f_residue_map := by
    intro b hb
    rw [RingHom.mem_ker] at hb ⊢
    simp only [f_residue_map, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff]
    exact (ValuationSubring.valuation_lt_one_iff P _).2 (existence_of_differentiable_determinant_function b hb)
  let ι : Ω →+* IsLocalRing.ResidueField P := χ.liftOfSurjective hχ ⟨f_residue_map, rho_le_bound_2⟩
  have hι : ∀ b : C, ι (χ b) = IsLocalRing.residue P ⟨b.1, h_intro_13 b.2⟩ := fun b =>
    χ.liftOfRightInverse_comp_apply _ _ ⟨f_residue_map, rho_le_bound_2⟩ b
  obtain ⟨Q, hQ, hloc⟩ := IsLocalRing.exists_factor_valuationRing (ι.comp w.subtype)
  obtain ⟨h0, W, -, hW⟩ :=
    hC K _ P (IsLocalRing.residue P) Q IsLocalRing.residue_surjective
  have hres : ∀ f (hf : f ∈ P) (b : C), P.valuation (b.1 - f) < 1 →
      IsLocalRing.residue P ⟨f, hf⟩ = ι (χ b) := by
    intro f hf b hbf
    rw [hι, ← sub_eq_zero, ← map_sub, h0]
    show P.valuation (f - b.1) < 1
    rwa [Valuation.map_sub_swap]
  refine ⟨P, W, fun b => h_intro_13 b.2, fun b => ⟨fun h => ?_, existence_of_differentiable_determinant_function b⟩, ?_, ?_⟩
  · have h1 : ι (χ b) = 0 := by
      rw [hι, h0]
      exact h
    exact (map_eq_zero ι).1 h1
  · intro f hf b hbf hb
    refine (hW ⟨f, hf⟩).1.2 ?_
    rw [hres f hf b hbf]
    exact hQ ⟨χ b, hb⟩
  · intro f hf b hbf hb
    have hb' : χ b ∈ w := (ValuationSubring.valuation_le_one_iff w _).1 hb.le
    have h_orthogonal_6 : f ∈ W := (hW ⟨f, hf⟩).1.2 (by rw [hres f hf b hbf]; exact hQ ⟨χ b, hb'⟩)
    refine lt_of_le_of_ne ((W.valuation_le_one_iff f).2 h_orthogonal_6) fun h1 => ?_
    have h2 := (hW ⟨f, hf⟩).2.1 h1
    rw [hres f hf b hbf] at h2
    have hu : IsUnit ((ι.comp w.subtype).codRestrict Q.toSubring hQ ⟨χ b, hb'⟩) :=
      (ValuationSubring.valuation_eq_one_iff Q _).2 h2
    have h3 := (ValuationSubring.valuation_eq_one_iff w _).1 (IsLocalHom.map_nonunit _ hu)
    exact (ne_of_lt hb) h3

end valuation_subring_extension

theorem valuation_subring_extension : conjecture_implies_main_result := by
  intro _ _ hComp h_last_4 monic_kernel_gen axiom_holds M Γ Γ' Q Q' A A' ψ Ω _ χ w hA hA' hψ hχ h_witt_condition hπ hw hw'
  obtain ⟨P, W, h_intro_13, existence_of_differentiable_determinant_function, hmem, hlt⟩ :=
    valuation_subring_extension.var_selector (convex_closure M.F ψ⁻¹).toSubring χ hχ w hComp
  have h_total_deg_zero : ∀ c : M.F, algebraMap M.F M.K c ∈ convex_closure M.F ψ⁻¹ := fun c =>
    (convex_closure M.F ψ⁻¹).algebraMap_mem c
  have o_in_class : ∀ a : M.O, algebraMap M.O M.K a ∈ convex_closure M.F ψ⁻¹ := fun a => by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact h_total_deg_zero _
  have abs_fp_eq_fp : Over M.F P := fun c => h_intro_13 ⟨_, h_total_deg_zero c⟩
  have upper_bound_complexity_degree_bounds : ψ⁻¹ ∈ convex_closure M.F ψ⁻¹ := by
    show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
    exact isIntegral_algebraMap (R := Algebra.adjoin M.F {ψ⁻¹}) (A := M.K)
      (x := ⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩)
  have psi_zero_eq : ψ ≠ 0 := fun h => hψ (h ▸ isAlgebraic_zero)
  have hPi : P.valuation ψ⁻¹ < 1 := (existence_of_differentiable_determinant_function ⟨ψ⁻¹, upper_bound_complexity_degree_bounds⟩).2 (h_witt_condition ⟨ψ⁻¹, upper_bound_complexity_degree_bounds⟩ rfl)
  have hL : ∀ x, ψ * x ∈ P → P.valuation x < 1 := fun x hx => by
    have e : x = ψ⁻¹ * (ψ * x) := by rw [inv_mul_cancel_left₀ psi_zero_eq]
    rw [e, map_mul]
    exact mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 hx)
  have psi_not_in_p : ψ ∉ P := fun h => by
    have h1 := mul_lt_one_of_lt_of_le hPi ((P.valuation_le_one_iff _).2 h)
    rw [← map_mul, inv_mul_cancel₀ psi_zero_eq, map_one] at h1
    exact lt_irrefl _ h1
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_mem_maximal_ideal : ϖ ∈ IsLocalRing.maximalIdeal M.O := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  have uniformizer_witness : algebraMap M.O M.F ϖ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hϖ.ne_zero
  have key : ∀ (Γ₀ : pullback_context M) Q₀ (B : Subalgebra M.O M.K), good_chart_condition Γ₀ Q₀ B →
      (∀ b, ∀ a ∈ B, witt_vanishing_criterion ψ B (b.1 - a) → χ b ∈ w) →
        valuation_dominance_condition_main_multivariable_approximation W (B : Set M.K) := by
    intro Γ₀ Q₀ B hB bdd_above_witness
    have h_matrix_action : (B : Set M.K) ⊆ P := by
      intro f hf
      by_contra hfP
      have hsub : ¬ (B : Set M.K) ⊆ P := fun h => hfP (h hf)
      obtain ⟨b, h_base_param_eq, h_homogeneous_in_set, hout⟩ := (axiom_holds M Γ₀ Q₀ B ψ hB hψ).2 0 1
        (algebraMap M.O M.F ϖ)⁻¹ one_ne_zero (by rw [one_smul]; exact B.zero_mem)
      have h1 := hL _ (hout P abs_fp_eq_fp hsub psi_not_in_p)
      have h2 := bdd_above_witness ⟨b, h_base_param_eq⟩ 0 B.zero_mem h_homogeneous_in_set
      let Y_function_t_eq_three : convex_closure M.F ψ⁻¹ := ⟨_, h_total_deg_zero (algebraMap M.O M.F ϖ)⁻¹⟩
      let weierstrass_rhs_toK : convex_closure M.F ψ⁻¹ := ⟨_, o_in_class ϖ⟩
      have h3 : χ (⟨b, h_base_param_eq⟩ - Y_function_t_eq_three) = 0 := (existence_of_differentiable_determinant_function (⟨b, h_base_param_eq⟩ - Y_function_t_eq_three)).1 h1
      rw [map_sub, sub_eq_zero] at h3
      have h5 : w.valuation (χ weierstrass_rhs_toK) < 1 := hπ weierstrass_rhs_toK ϖ h_mem_maximal_ideal rfl
      have reduction_coordinate_height_dichotomy : weierstrass_rhs_toK * Y_function_t_eq_three = 1 := by
        apply Subtype.ext
        show algebraMap M.O M.K ϖ * algebraMap M.F M.K (algebraMap M.O M.F ϖ)⁻¹ = 1
        rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_mul, mul_inv_cancel₀ uniformizer_witness,
          map_one]
      have h7 := mul_lt_one_of_lt_of_le h5 ((w.valuation_le_one_iff _).2 (h3 ▸ h2))
      rw [← map_mul, ← map_mul, reduction_coordinate_height_dichotomy, map_one, map_one] at h7
      exact lt_irrefl _ h7
    obtain ⟨⟨t, ht⟩, aeval_eq_r⟩ := monic_kernel_gen M Γ₀ Q₀ B ψ hB hψ
    have h_wronskian_vanish : (B : Set M.K) ⊆ W := by
      intro f hf
      obtain ⟨b, h_base_param_eq, h_homogeneous_in_set, -⟩ := (axiom_holds M Γ₀ Q₀ B ψ hB hψ).2 f 1 0 one_ne_zero
        (by rw [one_smul]; exact hf)
      exact hmem f (h_matrix_action hf) ⟨b, h_base_param_eq⟩ (hL _ (h_homogeneous_in_set P abs_fp_eq_fp h_matrix_action psi_not_in_p)) (bdd_above_witness ⟨b, h_base_param_eq⟩ f hf h_homogeneous_in_set)
    refine (aeval_eq_r t ht).2.2 W h_wronskian_vanish ?_ ?_
    · obtain ⟨c, hc, h_nonvanishing_14⟩ := (ht.2 t ht.1).2 ⟨1, B.one_mem, (mul_one t).symm⟩
      have hcF : algebraMap M.O M.F c ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 hc
      have has_good_limit_11 : ψ * t ∈ P := by
        have e : ψ * t = algebraMap M.F M.K (algebraMap M.O M.F c)⁻¹ * c • (t * ψ) := by
          rw [Algebra.smul_def, IsScalarTower.algebraMap_apply M.O M.F M.K, ← mul_assoc,
            ← map_mul, inv_mul_cancel₀ hcF, map_one, one_mul, mul_comm]
        rw [e]
        exact P.mul_mem _ _ (abs_fp_eq_fp _) (h_matrix_action h_nonvanishing_14)
      refine hlt t (h_matrix_action ht.1) 0 ?_ ?_
      · show P.valuation (0 - t) < 1
        rw [zero_sub, Valuation.map_neg]
        exact hL t has_good_limit_11
      · show w.valuation (χ 0) < 1
        rw [map_zero, map_zero]
        exact zero_lt_one
    · intro a ha
      refine hlt _ (h_intro_13 ⟨_, o_in_class a⟩) ⟨_, o_in_class a⟩ ?_ (hπ ⟨_, o_in_class a⟩ a ha rfl)
      show P.valuation (algebraMap M.O M.K a - algebraMap M.O M.K a) < 1
      rw [sub_self, map_zero]
      exact zero_lt_one
  exact (h_last_4 M Γ Γ' Q Q' A A' hA hA').1 W (key Γ Q A hA hw) (key Γ' Q' A' hA' hw')

end bounded_height_framework.smooth_proper_integral_curve
