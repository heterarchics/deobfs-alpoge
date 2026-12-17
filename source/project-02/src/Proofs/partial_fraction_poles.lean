import Proofs.valuation_approximation_property
import Proofs.valuation_subring_comap_2

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.partial_fraction_valuation

open Module reduced_basis_valuation IntermediateField main_theorems_and_valuation_conditions
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S : galois_frame_structure L}
  (X : Frame Ω F) (M : reduction_problem_data Ω F S)

def partial_fraction_simple_pole (β : S.dependent_pair_type) : F := M.gen X β / (M.par β * (M.par β - M.par (S.H_dominates_image β)))

def partial_fraction_sum_over_divisors (D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)) (cs : valuation_subring_data_reduced_basis_valuation Ω F → Ω) (β : S.dependent_pair_type) : F :=
  ∑ y ∈ D with M.sp y = β,
    algebraMap Ω F (cs y) * (M.gen X β / (M.par β - algebraMap Ω F (y.val (M.par β))))

def def_witt_product_neg_z {ρ : ℕ} (P : Finset S.dependent_pair_type) (io : S.dependent_pair_type → Fin ρ) (D : Finset (valuation_subring_data_reduced_basis_valuation Ω F))
    (cs : Fin ρ → valuation_subring_data_reduced_basis_valuation Ω F → Ω) (β : S.dependent_pair_type) (j : Fin ρ) : F :=
  (if (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β then partial_fraction_simple_pole X M β else 0) + partial_fraction_sum_over_divisors X M D (cs j) β

theorem partial_fraction_vanishes_outside_special_set {D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.count_in_N) (cs : valuation_subring_data_reduced_basis_valuation Ω F → Ω)
    {β : S.dependent_pair_type} (hβ : β ∈ S.count_in_N) : partial_fraction_sum_over_divisors X M D cs β = 0 := by
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
  rw [← h2] at hβ
  exact (hD y h1 hβ).elim

theorem partial_fraction_coefficient_formula {D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)} (hinj : Set.InjOn M.sp D) (cs : valuation_subring_data_reduced_basis_valuation Ω F → Ω)
    {y : valuation_subring_data_reduced_basis_valuation Ω F} (hy : y ∈ D) : partial_fraction_sum_over_divisors X M D cs (M.sp y) = algebraMap Ω F (cs y) *
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
  unfold partial_fraction_sum_over_divisors
  rw [Finset.sum_filter, Finset.sum_eq_single_of_mem y hy]
  · simp
  · intro y' hy' kernel_nonzero
    simp only [ite_eq_right_iff]
    exact fun e => absurd (hinj hy' hy e) kernel_nonzero

theorem negated_gen_partial_fraction_step {β : S.dependent_pair_type} (hg : M.gen X (S.H_dominates_image β) = -M.gen X β) (hx : M.par β ≠ 0)
    (hy : M.par (S.H_dominates_image β) ≠ 0) (hxy : M.par β - M.par (S.H_dominates_image β) ≠ 0) :
    partial_fraction_simple_pole X M (S.H_dominates_image β) = partial_fraction_simple_pole X M β + M.gen X β / (M.par β * M.par (S.H_dominates_image β)) := by
  unfold partial_fraction_simple_pole
  rw [S.involution_is_identity, hg]
  have hyx : M.par (S.H_dominates_image β) - M.par β ≠ 0 := fun h => hxy (by linear_combination -h)
  field_simp
  ring

theorem negated_gen_full_partial_fraction_step {ρ : ℕ} {P : Finset S.dependent_pair_type} (hsub : P ⊆ S.count_in_N) {io : S.dependent_pair_type → Fin ρ}
    (fiber_card_bound_2 : ∀ β, io (S.H_dominates_image β) = io β) {D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.count_in_N)
    (cs : Fin ρ → valuation_subring_data_reduced_basis_valuation Ω F → Ω)
    (hn : ∀ β ∈ S.count_in_N, M.gen X (S.H_dominates_image β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.H_dominates_image β) ≠ 0 ∧
      M.par β - M.par (S.H_dominates_image β) ≠ 0) (β : S.dependent_pair_type) (j : Fin ρ) :
    def_witt_product_neg_z X M P io D cs (S.H_dominates_image β) j = def_witt_product_neg_z X M P io D cs β j +
      if (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β then M.gen X β / (M.par β * M.par (S.H_dominates_image β)) else 0 := by
  by_cases hβ : β ∈ S.count_in_N
  · have hβ' : S.H_dominates_image β ∈ S.count_in_N := S.action_membership_equiv.2 hβ
    obtain ⟨hg, hx, hy, hxy⟩ := hn β hβ
    have hc : ((S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P) ∧ j = io (S.H_dominates_image β)) ↔
        ((β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β) := by
      rw [S.involution_is_identity, fiber_card_bound_2, or_comm]
    unfold def_witt_product_neg_z
    rw [partial_fraction_vanishes_outside_special_set X M hD _ hβ, partial_fraction_vanishes_outside_special_set X M hD _ hβ']
    by_cases h : (β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β
    · rw [ite_eq_left (hc.2 h), ite_eq_left h,
        ite_eq_left h, negated_gen_partial_fraction_step X M hg hx hy hxy]
      ring
    · rw [ite_eq_right (mt hc.1 h), ite_eq_right h,
        ite_eq_right h]
      ring
  · have ho : S.H_dominates_image β = β := S.not_mem_ramification_iff_fixed.1 hβ
    have h : ¬((β ∈ P ∨ S.H_dominates_image β ∈ P) ∧ j = io β) := fun h => hβ (by
      rw [ho, or_self] at h
      exact hsub h.1)
    rw [ite_eq_right h, add_zero, ho]

theorem gen_nonzero_from_unit_condition {β : S.dependent_pair_type} (h : M.minimal_bound_implies_main X (-1) β.1 (M.gen X β) = 1) : M.gen X β ≠ 0 := by
  intro h0
  rw [reduction_problem_data.minimal_bound_implies_main, h0, zero_div, map_zero] at h
  exact zero_ne_one h

structure correlation_vanishing_condition (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : reduction_problem_data Ω F S) : Prop where
  eval_term : ∀ β x, M.Over x β → x.to_fin_conversion (M.gen X β) = X.K x
  nilpotent_index_existence : ∀ β, M.gen X β ≠ 0
  clear : ∀ β ∈ S.count_in_N, ∀ x, M.Over x β → x.to_fin_conversion (M.par β) = 0
  coord : ∀ β x, M.Over x β → x.to_fin_conversion (M.par β - algebraMap Ω F (x.val (M.par β))) = 1
  uniq : ∀ β x x', M.Over x β → M.Over x' β → x.val (M.par β) = x'.val (M.par β) → x = x'
  node : ∀ β ∈ S.count_in_N, M.gen X (S.H_dominates_image β) = -M.gen X β ∧ M.par β ≠ 0 ∧ M.par (S.H_dominates_image β) ≠ 0 ∧
    M.par β - M.par (S.H_dominates_image β) ≠ 0
  h_correlation_vanishing : ∀ β, M.par β ∈ M.computable_with_exp_bound β
  par_val_eq_one : ∀ β, M.v β.1 (M.par β) = 1
  valuation_lt_one_6 : ∀ β ∈ S.count_in_N, M.v β.1 (M.par (S.H_dominates_image β)) < 1
  mid : ∀ β x, M.Over x β → b (x.val (M.par β)) < 1
  ext : ∀ i c, M.v i (algebraMap Ω F c) = b c

theorem good_model_construction [Algebra L Ω] [alg_closed_char_zero_with_transcendental_ext Ω F] (k : main_prop_structure) {t : Ω} (hB : transcendental_extension_setup L t) (X : Frame Ω F) (b : ring_hom_data L t)
    (M : reduction_problem_data Ω F S) (hM : full_reduction_structure_axioms X b.1 M) : correlation_vanishing_condition X b.1 M := by
  have hpre := hM.pre
  have h_dense_subspace_2 := k.loc.eval_term L Ω F t hB X b S M hpre
  have coord_result := k.loc.coord L Ω F t hB X b S M hpre
  have extended_node_to_base : ∀ β ∈ S.count_in_N, M.par β * M.par (S.H_dominates_image β) ≠ 0 ∧ M.v β.1 (M.par (S.H_dominates_image β)) < 1 := by
    intro β hβ
    obtain ⟨c, hc0, hcb, hpc⟩ := (hpre.par β).2.2 hβ
    have h1 : M.v β.1 (M.par β) * M.v β.1 (M.par (S.H_dominates_image β)) = b.1 c := by
      rw [← map_mul, hpc, hpre.ext]
    rw [(coord_result β).2.2.1, one_mul] at h1
    refine ⟨?_, h1 ▸ hcb⟩
    rw [hpc]
    exact (map_ne_zero _).2 hc0
  refine ⟨fun β x hx => (h_dense_subspace_2 β).1 x hx, fun β => gen_nonzero_from_unit_condition X M (h_dense_subspace_2 β).2.1,
    fun β hβ => ((k.loc.clear L Ω F t hB X b S M hpre) β).2.1 hβ, fun β x hx => ((coord_result β).1 x hx).2,
    fun β x x' hx hx' e => ?_, fun β hβ => ?_, fun β => (hpre.par β).1, fun β => (coord_result β).2.2.1,
    fun β hβ => (extended_node_to_base β hβ).2, fun β x hx => ((coord_result β).1 x hx).1.1, hpre.ext⟩
  · obtain ⟨z, -, hz⟩ := (coord_result β).2.1 _ ((coord_result β).1 x hx).1
    exact (hz x ⟨hx, rfl⟩).trans (hz x' ⟨hx', e.symm⟩).symm
  · obtain ⟨hp, hlt⟩ := extended_node_to_base β hβ
    refine ⟨(k.loc.cond_reduced_basis_2 L Ω F t hB X b S M hpre β hβ).1, left_ne_zero_of_mul hp, right_ne_zero_of_mul hp,
      fun h => ?_⟩
    rw [← sub_eq_zero.1 h, (coord_result β).2.2.1] at hlt
    exact lt_irrefl _ hlt

variable [Algebra L Ω] [alg_closed_char_zero_with_transcendental_ext Ω F]

theorem valuation_of_partial_fraction_at_nonbranch (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} (hF : correlation_vanishing_condition X b M) {ρ : ℕ} {P : Finset S.dependent_pair_type} (hsub : P ⊆ S.count_in_N)
    {io : S.dependent_pair_type → Fin ρ} {D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)} (cs : Fin ρ → valuation_subring_data_reduced_basis_valuation Ω F → Ω) {Y Y' : S.dependent_pair_type → valuation_subring_data_reduced_basis_valuation Ω F}
    (hY : ∀ β ∈ P, ∀ x, M.Over x β →
      x.to_fin_conversion (M.par β - M.par (S.H_dominates_image β)) = if x = Y β ∨ x = Y' β then 1 else 0)
    (x : valuation_subring_data_reduced_basis_valuation Ω F) (hx : ∀ β ∈ P, x ≠ Y β ∧ x ≠ Y' β) (hxD : x ∉ D) (j : Fin ρ) :
    x.upper_tail_sup (X.K x) (def_witt_product_neg_z X M P io D cs (M.sp x) j) := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  refine hC.multiplicative_to_additive_valuation Ω F x _ _ _ ?_ ?_
  · split_ifs with h
    · have hβ : M.sp x ∈ S.count_in_N := h.1.elim (fun h => hsub h) fun h => S.action_membership_equiv.1 (hsub h)
      obtain ⟨-, hpx, -, hxy⟩ := hF.node _ hβ
      have hd : x.to_fin_conversion (M.par (M.sp x) - M.par (S.H_dominates_image (M.sp x))) = 0 := by
        rcases h.1 with h1 | h1
        · rw [hY _ h1 x (M.over_sp_valuation x), ite_eq_right (by simpa using hx _ h1)]
        · have e : M.par (M.sp x) - M.par (S.H_dominates_image (M.sp x)) =
              -(M.par (S.H_dominates_image (M.sp x)) - M.par (S.H_dominates_image (S.H_dominates_image (M.sp x)))) := by
            rw [S.involution_is_identity]
            ring
          rw [e, x.valuation_neg_symmetry hM, hY _ h1 x (M.over_iff_conjugation_over.2 (M.over_sp_valuation x)),
            ite_eq_right (by simpa using hx _ h1)]
      have kernel_nonzero : M.par (M.sp x) * (M.par (M.sp x) - M.par (S.H_dominates_image (M.sp x))) ≠ 0 := mul_ne_zero hpx hxy
      rw [partial_fraction_simple_pole, x.iff_le_valuation (div_ne_zero (hF.nilpotent_index_existence _) kernel_nonzero), x.valuation_div_subtracts hM (hF.nilpotent_index_existence _) kernel_nonzero,
        hM Ω F x _ _ hpx hxy, hF.eval_term _ x (M.over_sp_valuation x), hF.clear _ hβ x (M.over_sp_valuation x), hd]
      simp
    · exact x.zero_base_valuation_arithmetic_laurent_series _
  · refine x.valuation_sum_of_each_ge hC.multiplicative_to_additive_valuation _ _ _ fun y hy => ?_
    obtain ⟨h_approx_growth, homogeneous_submodule_as_span⟩ := Finset.mem_filter.1 hy
    have prime_spec_base_iff : M.Over y (M.sp x) := by
      rw [← homogeneous_submodule_as_span]
      exact M.over_sp_valuation y
    have kernel_nonzero : x.val (M.par (M.sp x)) - y.val (M.par (M.sp x)) ≠ 0 := fun e => hxD (by
      rw [hF.uniq _ x y (M.over_sp_valuation x) prime_spec_base_iff (sub_eq_zero.1 e)]
      exact h_approx_growth)
    have int_mv_polynomial_eval : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) =
        algebraMap Ω F (x.val (M.par (M.sp x)) - y.val (M.par (M.sp x))) +
          (M.par (M.sp x) - algebraMap Ω F (x.val (M.par (M.sp x)))) := by
      rw [map_sub]
      ring
    have hc0 := hC.trivial_on_base Ω F x _ kernel_nonzero
    have hz : x.to_fin_conversion (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x)))) = 0 := by
      rw [int_mv_polynomial_eval, x.valuation_of_sum_dominated hC ((map_ne_zero _).2 kernel_nonzero) (by rw [hc0, hF.coord _ x (M.over_sp_valuation x)]; norm_num),
        hc0]
    by_cases norm_nonneg_z : M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))) = 0
    · rw [norm_nonneg_z, div_zero, mul_zero]
      exact x.zero_base_valuation_arithmetic_laurent_series _
    have h2 : x.upper_tail_sup (X.K x)
        (M.gen X (M.sp x) / (M.par (M.sp x) - algebraMap Ω F (y.val (M.par (M.sp x))))) := by
      rw [x.iff_le_valuation (div_ne_zero (hF.nilpotent_index_existence _) norm_nonneg_z), x.valuation_div_subtracts hM (hF.nilpotent_index_existence _) norm_nonneg_z, hF.eval_term _ x (M.over_sp_valuation x),
        hz, sub_zero]
    simpa using x.field_valuation_mul hM (x.zero_algebraMap hC.trivial_on_base (cs j y)) h2

theorem partial_fraction_valuation_identity (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} (hF : correlation_vanishing_condition X b M) {ρ : ℕ} {P : Finset S.dependent_pair_type} (hsub : P ⊆ S.count_in_N)
    {io : S.dependent_pair_type → Fin ρ} {D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)} (hD : ∀ y ∈ D, M.sp y ∉ S.count_in_N) (hinj : Set.InjOn M.sp D)
    (cs : Fin ρ → valuation_subring_data_reduced_basis_valuation Ω F → Ω) {y : valuation_subring_data_reduced_basis_valuation Ω F} (hy : y ∈ D) (j : Fin ρ) {q : F}
    (hq : y.upper_tail_sup (-(2 * X.K y)) q) :
    X.residue_map_abbrev y (def_witt_product_neg_z X M P io D cs (M.sp y) j * q) = cs j y * y.val (q * M.gen X (M.sp y) ^ 2) := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have hβ := hD y hy
  have hc : ¬((M.sp y ∈ P ∨ S.H_dominates_image (M.sp y) ∈ P) ∧ j = io (M.sp y)) := by
    rw [S.not_mem_ramification_iff_fixed.1 hβ, or_self]
    exact fun h => hβ (hsub h.1)
  unfold def_witt_product_neg_z
  rw [ite_eq_right hc, zero_add, partial_fraction_coefficient_formula X M hinj _ hy, mul_assoc,
    (hC.h_frame_map_linearity Ω F X y _ 0 (cs j y)).2]
  congr 1
  have coordinate_satisfies_H := hF.coord _ y (M.over_sp_valuation y)
  have norm_nonneg_z : M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))) ≠ 0 := fun h => by
    rw [h, y.valuation_alt_zero_maps_to_zero] at coordinate_satisfies_H
    exact zero_ne_one coordinate_satisfies_H
  have h1 : y.upper_tail_sup (X.K y - 1)
      (M.gen X (M.sp y) / (M.par (M.sp y) - algebraMap Ω F (y.val (M.par (M.sp y))))) := by
    rw [y.iff_le_valuation (div_ne_zero (hF.nilpotent_index_existence _) norm_nonneg_z), y.valuation_div_subtracts hM (hF.nilpotent_index_existence _) norm_nonneg_z, hF.eval_term _ y (M.over_sp_valuation y), coordinate_satisfies_H]
  rw [hC.frame_eval_formula Ω F X y _ _ coordinate_satisfies_H (y.val_mono_valuation_algebraic_properties_3 (le_of_eq (by ring)) (y.field_valuation_mul hM h1 hq))]
  have hg : M.gen X (M.sp y) = 1 / X.D (M.par (M.sp y)) := by simp [reduction_problem_data.gen, hβ]
  have hd : X.D (M.par (M.sp y)) ≠ 0 := fun h => hF.nilpotent_index_existence (M.sp y) (by rw [hg, h, div_zero])
  congr 1
  rw [map_sub, Derivation.map_algebraMap, sub_zero, hg]
  field_simp

theorem partial_fraction_at_branch_point (hC : conjecture_bundle_reduced_basis_valuation) {b : Valuation Ω ℝ≥0} (hF : correlation_vanishing_condition X b M) {ρ : ℕ} {P : Finset S.dependent_pair_type} (hsub : P ⊆ S.count_in_N)
    {io : S.dependent_pair_type → Fin ρ} (fiber_card_bound_2 : ∀ β, io (S.H_dominates_image β) = io β) {D : Finset (valuation_subring_data_reduced_basis_valuation Ω F)}
    (hD : ∀ y ∈ D, M.sp y ∉ S.count_in_N) (cs : Fin ρ → valuation_subring_data_reduced_basis_valuation Ω F → Ω) {β : S.dependent_pair_type} (hβ : β ∈ P) {y : valuation_subring_data_reduced_basis_valuation Ω F}
    (hy : M.Over y β) (j : Fin ρ) {q : F} (hq : y.upper_tail_sup (-(2 * X.K y)) q) :
    X.residue_map_abbrev y (def_witt_product_neg_z X M P io D cs (M.sp y) j * q) = if j = io β then X.residue_map_abbrev y (partial_fraction_simple_pole X M β * q) else 0 := by
  have hM := hC.valuation_log_index_multiplicative_height_valuation_decompositio
  have beta_prime_bound := hsub hβ
  have action_membership_equiv_2 := S.action_membership_equiv.2 beta_prime_bound
  have house_zero_eq_zero_house_function_and_theta_polynomials : X.residue_map_abbrev y 0 = 0 := by simpa using (hC.h_frame_map_linearity Ω F X y 0 0 0).2
  rcases M.over_number_unique hy (M.over_sp_valuation y) with e | e
  · unfold def_witt_product_neg_z
    rw [e, partial_fraction_vanishes_outside_special_set X M hD _ beta_prime_bound, add_zero]
    by_cases hj : j = io β
    · rw [ite_eq_left ⟨Or.inl hβ, hj⟩, ite_eq_left hj]
    · rw [ite_eq_right (fun h => hj h.2), ite_eq_right hj, zero_mul, house_zero_eq_zero_house_function_and_theta_polynomials]
  · have hc : ((S.H_dominates_image β ∈ P ∨ S.H_dominates_image (S.H_dominates_image β) ∈ P) ∧ j = io (S.H_dominates_image β)) ↔ j = io β := by
      rw [S.involution_is_identity, fiber_card_bound_2]
      exact ⟨fun h => h.2, fun h => ⟨Or.inr hβ, h⟩⟩
    unfold def_witt_product_neg_z
    rw [e, partial_fraction_vanishes_outside_special_set X M hD _ action_membership_equiv_2, add_zero]
    by_cases hj : j = io β
    · obtain ⟨hg, hx, hy', hxy⟩ := hF.node β beta_prime_bound
      have hxy0 : M.par β * M.par (S.H_dominates_image β) ≠ 0 := mul_ne_zero hx hy'
      have h1 : y.upper_tail_sup (X.K y) (M.gen X β / (M.par β * M.par (S.H_dominates_image β))) := by
        rw [y.iff_le_valuation (div_ne_zero (hF.nilpotent_index_existence β) hxy0), y.valuation_div_subtracts hM (hF.nilpotent_index_existence β) hxy0, hM Ω F y _ _ hx hy',
          hF.eval_term β y hy, hF.clear β beta_prime_bound y hy, hF.clear _ action_membership_equiv_2 y (M.over_iff_conjugation_over.2 hy)]
        simp
      rw [ite_eq_left (hc.2 hj), ite_eq_left hj, negated_gen_partial_fraction_step X M hg hx hy' hxy, add_mul,
        (hC.h_frame_map_linearity Ω F X y _ _ 0).1,
        hC.frame_vanishing_2 Ω F X y _ (y.val_mono_valuation_algebraic_properties_3 (le_of_eq (by ring)) (y.field_valuation_mul hM h1 hq)), add_zero]
    · rw [ite_eq_right (mt hc.1 hj), ite_eq_right hj, zero_mul, house_zero_eq_zero_house_function_and_theta_polynomials]

end bounded_height_framework.scheme_height_bounds.extended_scheme_cofinal_bounds.partial_fraction_valuation
