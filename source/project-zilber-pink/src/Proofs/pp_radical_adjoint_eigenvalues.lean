import Proofs.weighted_adjoint_eigenvalues
import Proofs.eigenvalue_ad_decomposition
import Proofs.cayley_transform_lie_algebra_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.L
open Matrix Finset
variable {n : ℕ} {L : structure_alt_jac n} {y b v : Fin n → ℝ} {ι : Type} [Fintype ι] {e : ι → Fin n → ℝ}

theorem pp_radical_membership_iff_commuting_power_condition : b ∈ Lie.pp L y ↔ eigenvector_equation L y b := by
  rw [anti_commutation_iff, Lie.pp, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, add_comm,
    add_eq_zero_iff_eq_neg]
theorem sl2_triple_structure_simultaneous_diagonalization_lie.reindexing_invariance_simultaneous_diagonalization_lie {κ : Type} [Fintype κ] (o : sl2_triple_structure_simultaneous_diagonalization_lie L y e) (σ : κ ≃ ι) : sl2_triple_structure_simultaneous_diagonalization_lie L y (e ∘ σ) :=
  ⟨fun i j => ⟨(o.mapped_G_satisfies_condition _ _).1, fun d => (o.mapped_G_satisfies_condition _ _).2 (σ.injective.ne d)⟩, fun i => by
    have := o.def_complement_element (σ i)
    rwa [← σ.sum_comp] at this, fun i => o.sl2 _⟩
theorem single_basis_evaluation [DecidableEq ι] (i : ι) : lattice_reindexing_linear_maps L y e (Pi.single i 1) = construct_H_from_e L y (e i) := by
  rw [lattice_reindexing_linear_maps, sum_eq_single i (fun j _ d => by rw [Pi.single_eq_of_ne d, zero_smul]) (by simp), Pi.single_eq_same, one_smul]
variable (h : y ∈ special_mu_set L) (o : sl2_triple_structure_simultaneous_diagonalization_lie L y e)
include h o
theorem sl2_triple_structure_simultaneous_diagonalization_lie.ad_action_on_eigenbasis_diagonal (i : ι) : ad L ℝ (construct_H_from_e L y (e i)) *ᵥ left_mult_conjugation L y *ᵥ e i = -(left_mult_conjugation L y *ᵥ e i) :=
  ((construct_H_satisfies_anti_commutation h _).span_covers_top h ((o.main_result_step_two i).trans (one_smul ℝ _).symm)).trans (neg_one_smul _ _)
theorem sl2_triple_structure_simultaneous_diagonalization_lie.ad_action_off_diagonal_vanishes {i j : ι} (d : i ≠ j) : ad L ℝ (construct_H_from_e L y (e i)) *ᵥ left_mult_conjugation L y *ᵥ e j = 0 :=
  ((construct_H_satisfies_anti_commutation h _).span_covers_top h ((o.embed_inr_to_complex d).trans (zero_smul ℝ _).symm)).trans (by rw [neg_zero, zero_smul])
theorem sl2_triple_structure_simultaneous_diagonalization_lie.ad_action_on_y (i : ι) : ad L ℝ (construct_H_from_e L y (e i)) *ᵥ y = e i - left_mult_conjugation L y *ᵥ e i := by
  classical
  have := o.h_nonzero h (Pi.single i 1)
  rw [single_basis_evaluation, zero_smul, y0_in_domain_X, mulVec_sub, sub_eq_zero, mulVec_sum] at this
  rw [this, sum_eq_single i (fun j _ d => by rw [mulVec_add, o.embed_inr_to_complex d.symm, o.ad_action_off_diagonal_vanishes h d.symm, add_zero]) (by simp),
    mulVec_add, o.main_result_step_two, o.ad_action_on_eigenbasis_diagonal h, sub_eq_add_neg]
theorem sl2_triple_structure_simultaneous_diagonalization_lie.eigenvalue_integrality {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) {m : ℝ} (k : ad L ℝ (lattice_reindexing_linear_maps L y e ε) *ᵥ v = m • v) (d : v ≠ 0) :
    ∃ z : ℤ, 2 * m = z := by
  classical
  let u : ι → Fin n → ℝ := fun i => if ε i = 1 then e i else left_mult_conjugation L y *ᵥ e i
  let w : ι → Fin n → ℝ := fun i => if ε i = 1 then left_mult_conjugation L y *ᵥ e i else e i
  have disjoint_complement_and_subgroup := disjoint_filter_filter_not univ univ fun i => ε i = 1
  refine (eigenvalue_integer_bound_and_nonvanishing (L := L) (e := ∑ i, u i) (f := ∑ i, w i) (k := -(2 : ℝ)⁻¹ • lattice_reindexing_linear_maps L y e ε) ?_ ?_ ?_ ?_ ?_ d ?_).2.1
  · rw [cross_terms_vanish_in_sum_product fun i j d => ?_, lattice_reindexing_linear_maps, smul_sum]
    · refine sum_congr rfl fun i _ => ?_
      simp only [u, w, construct_H_from_e]
      split_ifs with a
      · rw [a]; module
      · rw [(t i).resolve_left a, ad_antisymmetric_simultaneous_diagonalization_lie]; module
    · simp only [u, w]
      split_ifs
      exacts [(o.mapped_G_satisfies_condition i j).2 d, (o.mapped_G_satisfies_condition i j).1, by rw [← (left_mult_matrix_is_invertible h.1).commutator_x, (o.mapped_G_satisfies_condition i j).1, mulVec_zero],
        by rw [ad_antisymmetric_simultaneous_diagonalization_lie, (o.mapped_G_satisfies_condition j i).2 d.symm, neg_zero]]
  · rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [w]
    split_ifs with a
    · rw [o.unit_factor_of_two h, a]; module
    · rw [o.weighted_ad_eigenvalue, (t i).resolve_left a]; module
  · rw [sum_ite, add_comm]; exact o.multiplicative_map_preserves_nilpotent h _ _ disjoint_complement_and_subgroup.symm
  · rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [u]
    split_ifs with a
    · rw [o.weighted_ad_eigenvalue, a]; module
    · rw [o.unit_factor_of_two h, (t i).resolve_left a]; module
  · rw [sum_ite]; exact o.multiplicative_map_preserves_nilpotent h _ _ disjoint_complement_and_subgroup
  · rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, k]; module
theorem sl2_triple_structure_simultaneous_diagonalization_lie.minimal_polynomial_annihilates_ad {ε : ι → ℝ} (t : ∀ i, ε i = 1 ∨ ε i = -1) : ad L ℝ (lattice_reindexing_linear_maps L y e ε) * (ad L ℝ (lattice_reindexing_linear_maps L y e ε) ^ 2 - 1) *
    ((4 : ℝ) • ad L ℝ (lattice_reindexing_linear_maps L y e ε) ^ 2 - 1) = 0 := by
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) ((weighted_sum_satisfies_condition_simultaneous_diagonalization_lie (e := e) h ε).sym h)
  have := c.ext (id * (id ^ 2 - 1) * ((4 : ℝ) • id ^ 2 - 1)) 0 fun m q => by
    obtain ⟨v, d, k⟩ := c.span_covers_top m q
    have t' : ∀ i, |ε i| ≤ 1 := fun i => by rcases t i with a | a <;> simp [a]
    obtain ⟨z, hz⟩ := o.eigenvalue_integrality h t k d
    have integer_matrix_one : z ≤ 2 := by exact_mod_cast (by linarith [o.le h ε zero_le_one t' k d] : (z : ℝ) ≤ 2)
    have total_scale : -2 ≤ z := by exact_mod_cast (by linarith [o.upper_tail_sup h ε zero_le_one t' k d] : -2 ≤ (z : ℝ))
    show m * (m ^ 2 - 1) * (4 * m ^ 2 - 1) = 0
    rw [show m = z / 2 by linarith]
    interval_cases z <;> norm_num
  simpa only [map_mul, map_sub, map_pow, map_smul, map_one, map_zero, c.id] using this
omit h o

theorem homogeneous_polynomial_extension_holds : Lie.analytic_torsor_property := by
  intro n L y h b hb
  have p := pp_radical_membership_iff_commuting_power_condition.1 hb
  obtain ⟨c⟩ := simultaneous_diagonalization_exists (posDef_simultaneous_diagonalization_lie h) (p.sym h)
  obtain ⟨T, t1, o, t2⟩ := spec h p c
  replace o := o.reindexing_invariance_simultaneous_diagonalization_lie T.equivFin.symm
  rw [← T.equivFin.symm.sum_comp] at t2
  have sum_bounded_by_next_growth := fun a => t1 _ (T.equivFin.symm a).2
  generalize hτ : (fun a => (T.equivFin.symm a).1) = τ
  replace hτ := congrFun hτ
  simp only [Function.comp_def, hτ] at o t2 sum_bounded_by_next_growth
  have he := fun a => c.spectral_idempotent_eigenvector (τ a) y
  refine ⟨_, τ, fun a => construct_H_from_e L y (c.E (τ a) *ᵥ y), ⟨t2, fun a => ⟨(sum_bounded_by_next_growth a).1, fun z => (sum_bounded_by_next_growth a).2 ?_, pp_radical_membership_iff_commuting_power_condition.2 (construct_H_satisfies_anti_commutation h _), ?_⟩,
    fun a a' d => ⟨?_, ?_⟩, fun ε => ?_⟩, ⟨fun m a => ?_, fun m => ⟨hb, ?_⟩⟩, fun U s hU m a => ?_⟩
  · rw [← o.main_result_step_two a, z, ad_zero_simultaneous_diagonalization_lie, zero_mulVec]
  · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, o.ad_action_on_y h, mulVec_sub, o.main_result_step_two, o.ad_action_on_eigenbasis_diagonal h, mulVec_sub, mulVec_neg, o.main_result_step_two,
      o.ad_action_on_eigenbasis_diagonal h, neg_neg]
  · have := o.h_lift_zmod h (Pi.single a 1) (Pi.single a' 1)
    rwa [single_basis_evaluation, single_basis_evaluation] at this
  · rw [Lie.commutator_x, Lie.commutator_x, o.ad_action_on_y h, mulVec_sub, o.embed_inr_to_complex d, o.ad_action_off_diagonal_vanishes h d, sub_self]
  · have := o.minimal_polynomial_annihilates_ad h (ε := fun a => ((ε a : ℤ) : ℝ)) fun a => by rcases Int.units_eq_one_or (ε a) with q | q <;> simp [q]
    simpa only [lattice_reindexing_linear_maps, Int.cast_smul_eq_zsmul, Units.smul_def] using this
  · have := eigenvalue_positive_posdef (posDef_simultaneous_diagonalization_lie h) m.2 (a := 1 - τ a * τ a) (by
      rw [sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, he, mulVec_smul, he, smul_smul, sub_smul, one_smul]) (sum_bounded_by_next_growth a).2
    nlinarith [(sum_bounded_by_next_growth a).1]
  · have := c.pos (1 - id ^ 2) fun a q => by
      obtain ⟨v, d, k⟩ := c.span_covers_top a q
      replace k := (congrArg (ad L ℝ · *ᵥ v) t2).symm.trans k
      have n1 : ‖τ‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => (abs_of_pos (sum_bounded_by_next_growth i).1).trans_lt (m i)
      have matrix_right_inverse := o.le h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      have matrix_left_inverse := o.upper_tail_sup h τ (norm_nonneg τ) (norm_le_pi_norm τ) k d
      show 0 < 1 - a ^ 2
      nlinarith
    rwa [map_sub, map_one, map_pow, c.id] at this
  · have cm : c.E (τ a) * ad L ℝ b = ad L ℝ b * c.E (τ a) := by
      have := (Commute.all (fun x => by classical exact if x = τ a then (1 : ℝ) else 0) id).map c.F
      rwa [c.id] at this
    have e1 : c.E (τ a) *ᵥ y ∈ U := by
      rw [← U.smul_mem_iff (sum_bounded_by_next_growth a).1.ne', ← he, mulVec_mulVec, ← cm, ← mulVec_mulVec, ad_antisymmetric_simultaneous_diagonalization_lie]
      exact c.lift_matrix_invariance (s b m) _ _ (neg_mem (hU b m))
    refine U.smul_mem _ (s _ e1 _ ?_)
    rw [left_mult_conjugation, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    exact add_mem e1 (U.smul_mem _ (hU _ (hU _ e1)))

end almost_complex_lattice_automorphic.L
