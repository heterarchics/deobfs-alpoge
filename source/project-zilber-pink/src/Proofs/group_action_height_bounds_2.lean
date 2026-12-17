import Mathlib
import Proofs.subvariety_filtration
import Proofs.weight_space_decomposition
import Proofs.group_action_orbit_finiteness_2
import Proofs.diophantine_lie_ideal_bounds
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace matrix_quadratic_form_bounds.group_action_height_bounds

variable {g : ℕ}

private theorem int_to_rat_mul (A B : matrix_over g ℤ) : omega_is_good (A * B) = omega_is_good A * omega_is_good B := by
  simpa [omega_is_good] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem group_action_identity_group_action_lie_algebra_3 (hL2 : symplectic_action_axiom) (τ : triplet_structure g) : multiplicative_action_instance (1 : multiplicative_submultiplicative g).1 τ = τ := by
  rw [(hL2 g).1, show omega_is_good ((1 : multiplicative_submultiplicative g) : matrix_over g ℤ) = 1 by simp [omega_is_good]]
  exact ((hL2 g).2.2.1 τ).1

private theorem group_action_preserves_subset (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance γ.1 τ ∈ symm_implies g := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).1

private theorem group_action_mul_compat_group_action_lie_algebra (hL2 : symplectic_action_axiom) (δ γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (δ * γ).1 τ = multiplicative_action_instance δ.1 (multiplicative_action_instance γ.1 τ) := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, int_to_rat_mul]
  exact ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).2.2 _ (exists_integer_valued_element_sharing_kernel δ).1

private theorem group_action_neg_invariant_group_action_lie_algebra (hL2 : symplectic_action_axiom) (γ : multiplicative_submultiplicative g) {τ : triplet_structure g} (hτ : τ ∈ symm_implies g) :
    multiplicative_action_instance (-γ.1) τ = multiplicative_action_instance γ.1 τ := by
  obtain ⟨hq, exists_integer_valued_element_sharing_kernel, h1, hα⟩ := hL2 g
  have hm : (-1 : matrix_over g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : omega_is_good (-γ.1) = -1 * omega_is_good γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (exists_integer_valued_element_sharing_kernel γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem orbit_closure_under_level (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))} (hl : filtration_pair g M 𝒯)
    {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : lift_matrix_invariance g M ≤ Γ) {D : Set (triplet_structure g)} (hD : D ⊆ symm_implies g) :
    jet_universe_contains_special_set Γ (jet_universe_contains_special_set (lift_matrix_invariance g M) D) = jet_universe_contains_special_set Γ D := by
  ext
  constructor
  · rintro ⟨γ, hγ, _, ⟨δ, hδ, τ, hτ, rfl⟩, rfl⟩
    exact ⟨γ * δ, mul_mem hγ (hΓ hδ), τ, hτ, (group_action_mul_compat_group_action_lie_algebra hL2 γ δ (hD hτ)).symm⟩
  · rintro ⟨γ, hγ, τ, hτ, rfl⟩
    exact ⟨γ, hγ, τ, ⟨1, one_mem _, τ, hτ, (group_action_identity_group_action_lie_algebra_3 hL2 τ).symm⟩, rfl⟩

private theorem finite_index_orbit_finiteness (hL2 : symplectic_action_axiom) {M : ℕ} (hst : (lift_matrix_invariance g M).FiniteIndex)
    (hinv : ∀ W, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W → jet_universe_contains_special_set (lift_matrix_invariance g M) W = W) (Γ : Subgroup (multiplicative_submultiplicative g))
    {W : Set (triplet_structure g)} (hW : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => multiplicative_action_instance γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ symm_implies g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ lift_matrix_invariance g M, (fun τ => multiplicative_action_instance s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ lift_matrix_invariance g M, (fun τ => multiplicative_action_instance s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨multiplicative_action_instance (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show multiplicative_action_instance s.1 (multiplicative_action_instance (s⁻¹).1 τ) = τ
    rw [← group_action_mul_compat_group_action_lie_algebra hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, group_action_identity_group_action_lie_algebra_3 hL2]
  have := hst
  refine (Set.finite_range fun q : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M => (fun τ => multiplicative_action_instance q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (lift_matrix_invariance g M) γ
  refine ⟨(γ : multiplicative_submultiplicative g ⧸ lift_matrix_invariance g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => group_action_mul_compat_group_action_lie_algebra hL2 γ s (hWs hτ)

private theorem orbit_equiv_characterization (hL2 : symplectic_action_axiom) {M : ℕ} {𝒯 : Finset (Finset (separating_model_data g M))}
    (hl : filtration_pair g M 𝒯) {Γ : Subgroup (multiplicative_submultiplicative g)} (hΓ : lift_matrix_invariance g M ≤ Γ) (S' : Set (triplet_structure g)) :
    schneider_transcendence_height Γ S' ↔ ∃ S, schneider_transcendence_height (lift_matrix_invariance g M) S ∧ S' = F.theta_image_set (fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, h_omega_set 𝔥 ⊆ symm_implies g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, kernel_nonzero, rfl⟩
    exact ⟨jet_universe_contains_special_set (lift_matrix_invariance g M) (h_omega_set 𝔥), ⟨𝔥, kernel_nonzero, rfl⟩, (orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, kernel_nonzero, rfl⟩, rfl⟩
    exact ⟨𝔥, kernel_nonzero, orbit_closure_under_level hL2 hl hΓ (hdom 𝔥)⟩

open approximation_growth_bounds approximation_growth_bounds.U in
theorem lift_set_along_divisibility (x : approximation_growth_bounds.symplectic_structure) (e7_weight_finset : integral_closure_valuation_2) (coefficient_true_branch : quadratic_form_norm_bound_matrix_quadratic_form_bounds) (d_j_b_maps_join_SS_to_join_SS : zero_locus_analyticity) (nm : finite_index_zero_locus_transfer) (int : zilber_pink_proof) {M M' : ℕ} (l : OpSubgroupStructure g M)
    (l' : OpSubgroupStructure g M') (d : M ∣ M') {W V' : Set (triplet_structure g)} (hW : Sub M W) (hV : ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M') V' ∨ V' = W)
    (h : W ⊆ jet_universe_contains_special_set (lift_matrix_invariance g M) V') : ∃ W', Sub M' W' ∧ W' ⊆ V' ∧ jet_universe_contains_special_set (lift_matrix_invariance g M) W' = W ∧ good_dim M' W' = good_dim M W ∧
      relation_monotone_zero_level M' W' = relation_monotone_zero_level M W := by
  obtain ⟨a1, -, -, -, -, a2, -⟩ := x.diff_order_2 g M _ l.1
  obtain ⟨bound_iterated, -, k_leq_R_bound, -, card_le_two_pow_T, block_matrix_assembly, -⟩ := x.diff_order_2 g M' _ l'.1
  choose ι hι using (int g M M' l'.1.1 (dvd_trans (by norm_num) l.1.2.1) d).1
  have le : lift_matrix_invariance g M' ≤ lift_matrix_invariance g M := fun γ hγ => (a1 γ).2 fun τ hτ => ((bound_iterated γ).1 hγ τ hτ).imp fun s hs =>
    ⟨hs.1, funext fun c => by rw [hι, hs.2, Pi.smul_apply, Pi.smul_apply, hι]⟩
  have st := matrix_quadratic_form_bounds.group_action_height_bounds.weight_space_decomposition x.gram_det_bounds x.diff_order_2 x.valuation_bounds_3 e7_weight_finset coefficient_true_branch d_j_b_maps_join_SS_to_join_SS nm g
  have m := x.exists_reduction g M' _ l'.1
  exact F.filtration_dimension_equality (a := fun (γ : multiplicative_submultiplicative g) τ => multiplicative_action_instance γ.1 τ) x.height_bound_implies_2 (x.dimension_equals_height _ _ _ _ _ m).1
    (fun τ hτ => ⟨group_action_identity_group_action_lie_algebra_3 x.gram_det_bounds τ, fun γ _ => ⟨group_action_preserves_subset x.gram_det_bounds γ hτ, fun δ _ => group_action_mul_compat_group_action_lie_algebra x.gram_det_bounds δ γ hτ⟩⟩)
    (fun W hW => ⟨finite_index_orbit_finiteness x.gram_det_bounds k_leq_R_bound block_matrix_assembly _ hW, fun γ _ => card_le_two_pow_T γ W hW⟩)
    (fun W => ((and_iff_left_of_imp (a2 W)).symm.trans (st M _ l.1 _ le_rfl W).symm).trans (st M' _ l'.1 _ le W))
    (fun S hS γ _ => (x.spec_condition_b_2 g M' _ l'.1).2.1 S hS γ) (orbit_equiv_characterization x.gram_det_bounds l'.1 le)
    (x.gaussian_sum_period_domain_2 _ _ _ _ _ _ _ _ _ m (x.linearization_hypotheses g M' _ l'.1 l'.2)).1 hW hV h

open approximation_growth_bounds approximation_growth_bounds.U in
theorem _root_.approximation_growth_bounds.U.subring_containment_property.of_exists_and_bound (x : approximation_growth_bounds.symplectic_structure) (e7_weight_finset : integral_closure_valuation_2) (coefficient_true_branch : quadratic_form_norm_bound_matrix_quadratic_form_bounds) (d_j_b_maps_join_SS_to_join_SS : zero_locus_analyticity) (nm : finite_index_zero_locus_transfer) : main_result_from_hDC :=
  fun int g M _ V l l' d hV => (lift_set_along_divisibility x e7_weight_finset coefficient_true_branch d_j_b_maps_join_SS_to_join_SS nm int l l' d hV (.inr rfl)
    ((x.diff_order_2 g M _ l.1).2.2.2.2.2.1 V hV.1).ge).imp fun _ h => ⟨h.1, h.2.2⟩

end matrix_quadratic_form_bounds.group_action_height_bounds
