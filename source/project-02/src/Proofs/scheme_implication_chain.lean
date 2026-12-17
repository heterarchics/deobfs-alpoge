import Proofs.dvr_approximation_property
import Proofs.hensel_lemma_valuation_subring
import Proofs.valuation_log_equiv

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.Scheme

open Module reduced_basis_valuation IntermediateField NumberField special_subvariety_dynamical_conjectures smooth_proper_integral_curve KaehlerDifferential AlgebraicGeometry IsLocalRing
open scoped Classical TensorProduct

theorem scheme_implication_chain_scheme_theoretic_main_3 : linear_independence_bound_property_scheme_theoretic_main → ring_like_structure_on_relation → frame_span_and_basis_condition → frame_divisibility_bound → finite_place_approximation_property := by
  intro h_equivariant_perm h_eval_result h_subalgebra_le h_field_3 F K₀ _ _ _ _ h_le_hi K _ _ _ _ _ _ _ _ X d hadj hx hD n' C l O _ n B θ ch s h_cover_11 hd hg hO h_intro_var_49 hA
  obtain ⟨ν, m, rank_bound_condition_rank_bound_group_action, hν, hm, hs, approx_comap_prop, h_homogeneous_in_set, co_intertwining⟩ := h_equivariant_perm F K₀ h_le_hi O d h_cover_11 hd n B θ ch s _ hA
    fun w hw => (h_subalgebra_le F K₀ h_le_hi K X d hadj hx hD w).2.2 hw hg
  have deep : ∀ n₀ n₁, 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → ∀ (q : F) (v : AbsoluteValue dual_algebraic_closure_Q ℝ), main_approximation_theorem.weighted_homogeneous_support_condition v l → l q < 1 →
      (∀ a, l a < 1 → l a ≤ l q) → commutator_square_condition v X n₀ n₁ (fun w j => algebraMap K₀ K (rank_bound_condition_rank_bound_group_action w j)) (up q) ν m := by
    intro n₀ n₁ h₀ h₁ h₂ q v frame_derivative_formula _ hq
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have one_le_I1 : ∀ a : O, v (up (a : F)) ≤ 1 := fun a => (frame_derivative_formula.entry_le_one _).2 ((hO _).1 a.2)
    have p1 : v (up (π : F)) ≤ v (up q) := (frame_derivative_formula.instance_size_le_iff _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
      (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
        (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
    have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
      rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
      obtain ⟨b, rfl⟩ := ha
      push_cast
      rw [map_mul, map_pow]
      exact (mul_le_of_le_one_right (by positivity) (one_le_I1 b)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
    have smul_2 : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply]
    refine ⟨fun i i' k => ?_, fun i k => ?_⟩
    · obtain ⟨y, parameter_y_at_least_one, y2⟩ := (co_intertwining n₀ n₁ h₀ h₁ h₂).1 i i' k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [hD, ← map_mul, ← map_sub, parameter_y_at_least_one, map_sum, smul_2]
      · dsimp only
        split_ifs with h
        exacts [p2 _ _ (y2 j h), one_le_I1 _]
    · obtain ⟨y, parameter_y_at_least_one, y2⟩ := (co_intertwining n₀ n₁ h₀ h₁ h₂).2 i k
      refine ⟨fun j => up (y j : F), ?_, fun j _ => ?_⟩
      · simp only [← map_mul, parameter_y_at_least_one, map_sum, smul_2]
      · dsimp only
        split_ifs with h
        exacts [by simpa using p2 1 _ (by simpa only [pow_one] using y2 j h.1 h.2), one_le_I1 _]
  choose theta_shifted_by_characteristic h_continuous_4 using fun i => h_eval_result F K₀ h_le_hi O d h_cover_11 hd (B i) (θ i) (hA.1 i)
  refine ⟨ν, m, hν, hm, hs, fun w j => algebraMap K₀ K (rank_bound_condition_rank_bound_group_action w j), ?_, deep⟩
  refine ⟨(Finset.univ.biUnion theta_shifted_by_characteristic).image
      (fun W : ValuationSubring K₀ => (algebraMap K₀ K '' (W : Set K₀))),
    ?_, ?_⟩
  · intro w hw
    refine ⟨?_, fun j => (h_intro_var_49 _).2 ⟨_, rfl⟩⟩
    rw [(h_subalgebra_le F K₀ h_le_hi K X d hadj hx hD w).1]
    have h_set_eq_singleton : {φ | is_wth_power_form d w φ} = (Submodule.span F (Set.range (rank_bound_condition_rank_bound_group_action w)) : Set K₀) := by
      ext φ; exact (approx_comap_prop w hw).2.1 φ
    rw [h_set_eq_singleton, scheme_prop_o_instance.span_algebraMap_composition]; rfl
  intro v frame_derivative_formula
  have h_val_psi_iff : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (frame_derivative_formula a).trans (hO a).symm
  refine ⟨fun w hw a U imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer => h_field_3 F K₀ h_le_hi K X d hadj hx hD O n B θ h_cover_11 hA.1 w _ (rank_bound_condition_rank_bound_group_action w)
    (approx_comap_prop w hw) v h_val_psi_iff a U imaginary_part_inequality main_implication_one_holds_number_theoretic_transfer, ?_⟩
  intro V hV
  set W := V.comap (algebraMap K₀ K) with h_span
  have h_mem_iff_4 : ∀ f, f ∈ W ↔ algebraMap K₀ K f ∈ V := fun f => ValuationSubring.mem_comap
  have h_height_bound_33 : ∀ a : F, algebraMap F K a ∈ V ↔ a ∈ O := by
    intro a; rw [IsScalarTower.algebraMap_apply F dual_algebraic_closure_Q K, hV]; exact h_val_psi_iff a
  have alg_map_in_oval : weighted_homogeneous_support_condition O W := by
    intro a; rw [h_mem_iff_4, ← IsScalarTower.algebraMap_apply]; exact h_height_bound_33 a
  set i := ch W with hi
  have h_wronskian_vanish : (B i : Set K₀) ⊆ W := hA.2.1 W alg_map_in_oval
  have P := hA.1 i
  obtain ⟨c, s_comp_c_eq, u, hθ⟩ := P.log W h_wronskian_vanish
  have h_kernel_nonzero_5 : algebraMap K₀ K (θ i) =
      algebraMap K₀ K c * (X.D (algebraMap K₀ K u) / algebraMap K₀ K u) := by
    rw [hθ, map_mul, map_div₀, hD]
  have theta_ne_zero : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have g_not_in_ideal : ∀ w, 2 ≤ w → ∀ j, rank_bound_condition_rank_bound_group_action w j / θ i ^ w ∈ B i := fun w hw j =>
    scheme_prop_o_instance.single_element_div_in_ball O d B θ (approx_comap_prop w hw) j i
  have is_unit_preserved_under_ring_map : ∀ w j, algebraMap K₀ K (rank_bound_condition_rank_bound_group_action w j) / algebraMap K₀ K (θ i) ^ w =
      algebraMap K₀ K (rank_bound_condition_rank_bound_group_action w j / θ i ^ w) := by
    intro w j; rw [map_div₀, map_pow]
  refine ⟨algebraMap K₀ K (θ i), theta_ne_zero,
    ⟨algebraMap K₀ K c, (h_mem_iff_4 c).1 s_comp_c_eq, algebraMap K₀ K u, by rw [pow_one]; exact h_kernel_nonzero_5⟩, ?_, ?_⟩
  · intro w hw j
    rw [is_unit_preserved_under_ring_map]; exact (h_mem_iff_4 _).1 (h_wronskian_vanish (g_not_in_ideal w hw j))
  intro hT
  have h_witness_153 : W ∉ theta_shifted_by_characteristic i := by
    intro h_surj_5
    apply hT
    have h_set_eq_singleton : {φ ∈ V | C.is_fixed F φ} = algebraMap K₀ K '' (W : Set K₀) := by
      ext φ
      simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, h_intro_var_49]
      constructor
      · rintro ⟨hφ, f, rfl⟩; exact ⟨f, (h_mem_iff_4 f).2 hφ, rfl⟩
      · rintro ⟨f, hf, rfl⟩; exact ⟨(h_mem_iff_4 f).1 hf, f, rfl⟩
    rw [h_set_eq_singleton]
    exact Finset.mem_image.2 ⟨W, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h_surj_5⟩, rfl⟩
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat := h_continuous_4 i W h_witness_153 alg_map_in_oval h_wronskian_vanish
  have box_extension_bound : ∀ b ∈ B i, ∃ a : dual_algebraic_closure_Q, algebraMap K₀ K b - algebraMap dual_algebraic_closure_Q K a ∈ V.nonunits := by
    intro b hb
    obtain ⟨p, pm_intertwining, hpb⟩ := nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat b hb
    refine scheme_prop_o_instance.hensel_lemma_existence O V (fun a => (h_height_bound_33 a).2 a.2) _ ((h_mem_iff_4 b).1 (h_wronskian_vanish hb)) p pm_intertwining ?_
    rw [h_span, scheme_prop_o_instance.comap_nonunit_iff] at hpb
    have heq : Polynomial.eval₂ ((algebraMap F K).comp O.subtype) (algebraMap K₀ K b) p =
        algebraMap K₀ K (Polynomial.aeval b p) := by
      rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      ext a
      simp [IsScalarTower.algebraMap_apply F K₀ K]
      rfl
    rw [heq]; exact hpb
  refine ⟨fun w hw j => ?_, fun j hj => ?_⟩
  · obtain ⟨a, ha⟩ := box_extension_bound _ (g_not_in_ideal w hw j)
    exact ⟨a, by rw [is_unit_preserved_under_ring_map]; exact ha⟩
  have h_good_set_prop : algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j) =
      algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * algebraMap K₀ K (θ i) ^ 2 := by
    rw [← is_unit_preserved_under_ring_map, div_mul_cancel₀ _ (pow_ne_zero _ theta_ne_zero)]
  have hq : algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) ∈ V := (h_mem_iff_4 _).1 (h_wronskian_vanish (g_not_in_ideal 2 le_rfl j))
  by_cases h_extra_43 : ∀ b ∈ B i, d b / θ i ∈ W.nonunits
  ·
    have h_homogeneous_in_set : rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2 ∈ W.nonunits := h_homogeneous_in_set j hj W alg_map_in_oval h_extra_43
    rw [h_span, scheme_prop_o_instance.comap_nonunit_iff] at h_homogeneous_in_set
    have h2 := scheme_prop_o_instance.valuation_subring_mul_nonunit V (V.pow_mem ((h_mem_iff_4 c).1 s_comp_c_eq) 2) h_homogeneous_in_set
    refine ⟨algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * algebraMap K₀ K c ^ 2, ?_, algebraMap K₀ K u, ?_⟩
    · rw [mul_comm]; exact h2
    · beta_reduce; rw [h_good_set_prop, h_kernel_nonzero_5]; ring
  ·
    push Not at h_extra_43
    obtain ⟨b, hb, number_field_height_bound_main⟩ := h_extra_43
    obtain ⟨a, ha⟩ := box_extension_bound b hb
    set u' := algebraMap K₀ K b - algebraMap dual_algebraic_closure_Q K a with hu'
    have h_dual_deriv_3 : X.D u' = algebraMap K₀ K (d b) := by
      rw [hu', map_sub, hD, Derivation.map_algebraMap, sub_zero]
    rw [h_span, scheme_prop_o_instance.comap_nonunit_iff] at number_field_height_bound_main
    obtain ⟨hs0, h_inv_in_b⟩ := scheme_prop_o_instance.nonunit_complement_is_inverse_in_ring V number_field_height_bound_main
    have hs : algebraMap K₀ K (d b / θ i) = X.D u' / algebraMap K₀ K (θ i) := by
      rw [map_div₀, h_dual_deriv_3]
    have h_deriv_ne_zero_2 : X.D u' ≠ 0 := by intro h0; apply hs0; rw [hs, h0, zero_div]
    have hu0 : u' ≠ 0 := by intro h0; apply h_deriv_ne_zero_2; rw [h0, map_zero]
    have hc' : u' * (algebraMap K₀ K (d b / θ i))⁻¹ ∈ V.nonunits := by
      rw [mul_comm]; exact scheme_prop_o_instance.valuation_subring_mul_nonunit V h_inv_in_b ha
    have h_theta_2 : algebraMap K₀ K (θ i) =
        u' * (algebraMap K₀ K (d b / θ i))⁻¹ * (X.D u' / u') := by
      rw [hs]; field_simp
    have h1 := scheme_prop_o_instance.valuation_subring_mul_nonunit V hq hc'
    have h2 := scheme_prop_o_instance.valuation_subring_mul_nonunit V (ValuationSubring.nonunits_subset hc') h1
    refine ⟨algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2, ?_,
      u', ?_⟩
    · have e : algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹) ^ 2 =
          u' * (algebraMap K₀ K (d b / θ i))⁻¹ *
            (algebraMap K₀ K (rank_bound_condition_rank_bound_group_action 2 j / θ i ^ 2) * (u' * (algebraMap K₀ K (d b / θ i))⁻¹)) := by
        ring
      rw [e]; exact h2
    · beta_reduce; rw [h_good_set_prop, h_theta_2]; ring

end bounded_height_framework.scheme_height_bounds.Scheme
