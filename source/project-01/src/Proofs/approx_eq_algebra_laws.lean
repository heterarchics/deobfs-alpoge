import Proofs.nondegenerate_polynomial
set_option autoImplicit false

noncomputable section
open MvPolynomial
open scoped InnerProductSpace

namespace derivation_frame_existence.spectral_sl2_analytic
namespace threshold_at_least_one_diophantine_approximation
variable {n : ℕ} {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {U U' V V' W W' : Module.End ℂ S}

theorem floor_div_unique (h : auxiliary_data_transcendence_bounded_freeness U V) (h' : auxiliary_data_transcendence_bounded_freeness U V') : V = V' :=
  LinearMap.ext fun v => ext_inner_left ℂ fun u => (h u v).symm.trans (h' u v)

theorem add (h : auxiliary_data_transcendence_bounded_freeness U U') (h' : auxiliary_data_transcendence_bounded_freeness V V') : auxiliary_data_transcendence_bounded_freeness (U + V) (U' + V') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, h, h']

theorem sub_2 (h : auxiliary_data_transcendence_bounded_freeness U U') (h' : auxiliary_data_transcendence_bounded_freeness V V') : auxiliary_data_transcendence_bounded_freeness (U - V) (U' - V') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, h, h']

theorem smul (a : ℂ) (h : auxiliary_data_transcendence_bounded_freeness U U') : auxiliary_data_transcendence_bounded_freeness (a • U) (starRingEnd ℂ a • U') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, h]

theorem mul (h : auxiliary_data_transcendence_bounded_freeness U U') (h' : auxiliary_data_transcendence_bounded_freeness V V') : auxiliary_data_transcendence_bounded_freeness (U * V) (V' * U') := fun u v => (h (V u) v).trans (h' u (U' v))

theorem single_element (h : auxiliary_data_transcendence_bounded_freeness U U') (h' : auxiliary_data_transcendence_bounded_freeness V V') (h'' : auxiliary_data_transcendence_bounded_freeness W W') (e : U * V - V * U = W) : V' * U' - U' * V' = W' :=
  floor_div_unique (e ▸ sub_2 (mul h h') (mul h' h)) h''

theorem independent_family_Z (h : auxiliary_data_transcendence_bounded_freeness U U') (h' : auxiliary_data_transcendence_bounded_freeness V V') (c : Commute U V) : Commute U' V' :=
  floor_div_unique (mul h' h) (c.eq ▸ mul h h')

theorem squared_norm_vector (h : auxiliary_data_transcendence_bounded_freeness U U') (u : S) : ((‖U u‖ ^ 2 : ℝ) : ℂ) = ⟪u, (U' * U) u⟫_ℂ := by
  rw [Complex.ofReal_pow]
  exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U u)).symm.trans (h u (U u))

theorem normal_form (h : auxiliary_data_transcendence_bounded_freeness U U') (c : Commute U U') (u : S) : ‖U' u‖ = ‖U u‖ := by
  have e := squared_norm_vector h.symm u
  rw [c.eq, ← squared_norm_vector h u, Complex.ofReal_inj] at e
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

theorem index_var (h : auxiliary_data_transcendence_bounded_freeness U U') (e : U * U' + U' * U = 1) (u : S) : ‖U u‖ ≤ ‖u‖ ∧ ‖U' u‖ ≤ ‖u‖ := by
  have a : ‖U' u‖ ^ 2 + ‖U u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← Complex.ofReal_inj, Complex.ofReal_add, squared_norm_vector h u, squared_norm_vector h.symm u, ← inner_add_right, ← LinearMap.add_apply, e, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
  exact ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U' u‖]) (norm_nonneg u) |>.2, abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg ‖U u‖]) (norm_nonneg u) |>.2⟩

theorem shift_deriv (m : hermitian_complex_structure n →ₐ[ℂ] Module.End ℂ S) (i : Fin n) (h : ∀ j, U * m (X j) - m (X j) * U = if i = j then 1 else 0) (g : hermitian_complex_structure n) :
    U * m g - m g * U = m (pderiv i g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [pderiv_C, map_zero, algHom_C, Algebra.commutes, sub_self]
  | add p q hp hq => rw [map_add, map_add, map_add, ← hp, ← hq]; noncomm_ring
  | mul_X p j hp =>
    have e : m (pderiv i (X j)) = U * m (X j) - m (X j) * U := by
      rw [h]
      split_ifs with q
      · rw [q, pderiv_X_self, map_one]
      · rw [pderiv_X_of_ne (Ne.symm q), map_zero]
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, ← hp, e]
    noncomm_ring

theorem double_commutator_map (m : hermitian_complex_structure n →ₐ[ℂ] Module.End ℂ S) (h : ∀ j, Commute U (m (X j))) (g : hermitian_complex_structure n) : Commute U (m g) := by
  induction g using MvPolynomial.induction_on with
  | C a => rw [algHom_C]; exact (Algebra.commutes a U).symm
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | mul_X p j hp => rw [map_mul]; exact hp.mul_right (h j)
end threshold_at_least_one_diophantine_approximation

open threshold_at_least_one_diophantine_approximation in
theorem box_twist_len_condition_holds : entropy_admissibility := by
  intro n S _ _ M
  have ad := M.alg.adj
  have upper_half_digit := M.ring_hom_preserves_adjoin_membership
  have left_right_mul : ∀ i j, Commute (M.c (.inl i)) (M.c' (.inr j)) := fun i j => sub_eq_zero.1 ((M.alg.commutation_rel _ _).trans (by simp))
  have range_x_subset_elim_x_y : ∀ i j, Commute (M.c (.inr i)) (M.c' (.inl j)) := fun i j => sub_eq_zero.1 ((M.alg.commutation_rel _ _).trans (by simp))
  have loc_additive : ∀ i j, M.c (.inl i) * M.c' (.inl j) - M.c' (.inl j) * M.c (.inl i) = if i = j then 1 else 0 := fun i j => (M.alg.commutation_rel _ _).trans (by simp)
  have rr : ∀ i j, M.c (.inr j) * M.c' (.inr i) - M.c' (.inr i) * M.c (.inr j) = if i = j then 1 else 0 := fun i j => (M.alg.commutation_rel _ _).trans (by simp [eq_comm])
  have pa : ∀ i, auxiliary_data_transcendence_bounded_freeness (M.p i) (M.p' i) := fun i => by
    have := smul (1 / 2 : ℂ) (sub_2 (ad (.inl i)) (ad (.inr i)).symm)
    rwa [map_div₀, map_one, map_ofNat] at this
  have mm : ∀ g h, Commute (M.m g) (M.m h) := fun g h => (Commute.all g h).map M.m
  have c1 : ∀ i g, M.c (.inl i) * M.m g - M.m g * M.c (.inl i) = M.m (pderiv i g) := fun i => shift_deriv M.m i fun j => by
    rw [M.h_height_bound_25, ← loc_additive, mul_add, add_mul, (M.alg.comm _ _).eq]
    abel
  have c2 : ∀ i g, Commute (M.c (.inr i)) (M.m g) := fun i => double_commutator_map M.m fun j => M.h_height_bound_25 j ▸ (range_x_subset_elim_x_y i j).add_right (M.alg.comm _ _)
  have matrix_divisibility_implies_subspace_preservation : ∀ i g, Commute (M.c' (.inl i)) (M.m g) := fun i => double_commutator_map M.m fun j => M.h_height_bound_25 j ▸ (M.alg.comm' _ _).add_right (range_x_subset_elim_x_y j i).symm
  have four_element_fin_vector : ∀ i g, M.m g * M.c' (.inr i) - M.c' (.inr i) * M.m g = M.m (pderiv i g) := fun i g => by
    rw [← shift_deriv (U := -M.c' (.inr i)) M.m i (fun j => by
      rw [M.h_height_bound_25, ← rr, neg_mul, mul_neg, mul_add, add_mul, (M.alg.comm' _ _).eq]
      abel) g]
    noncomm_ring
  have d1 := fun i g => single_element (upper_half_digit g) (ad (.inr i)).symm (upper_half_digit _) (four_element_fin_vector i g)
  have two_le_W3_two_pow_2 := fun i g => single_element (ad (.inl i)) (upper_half_digit g) (upper_half_digit _) (c1 i g)
  have rho_inv_mul_eq_one : ∀ g h, Commute (M.m g) (M.m' h) := fun g h => (double_commutator_map M.m (fun j => sub_eq_zero.1 (by
    rw [M.h_height_bound_25, ← sub_self (M.m' (pderiv j h))]
    nth_rw 1 [← two_le_W3_two_pow_2 j h]
    rw [← d1 j h]
    noncomm_ring)) g).symm
  have p1 : ∀ i g, M.p i * M.m g - M.m g * M.p i = M.m (pderiv i g) := fun i g => by
    have e : (M.c (.inl i) - M.c' (.inr i)) * M.m g - M.m g * (M.c (.inl i) - M.c' (.inr i)) = M.m (pderiv i g) + M.m (pderiv i g) := by
      nth_rw 1 [← c1 i g]
      rw [← four_element_fin_vector i g]
      noncomm_ring
    rw [cone_data_transcendence_cone_existence.p, smul_mul_assoc, mul_smul_comm, ← smul_sub, e, smul_add, ← add_smul, add_halves, one_smul]
  have p2 : ∀ i g, Commute (M.p' i) (M.m g) := fun i g => ((matrix_divisibility_implies_subspace_preservation i g).sub_left (c2 i g)).smul_left _
  have field_extension_valuation_closure : ∀ i j, Commute (M.p i) (M.p j) := fun i j =>
    ((((M.alg.comm _ _).sub_right (left_right_mul i j)).sub_left ((left_right_mul j i).symm.sub_right (M.alg.comm' _ _))).smul_left _).smul_right _
  have existence_of_t_and_pi : ∀ i j, Commute (M.p i) (M.p' j) := fun i j => by
    have e : Commute (M.c (.inl i) - M.c' (.inr i)) (M.c' (.inl j) - M.c (.inr j)) := sub_eq_zero.1 (by
      rw [← sub_eq_zero.2 ((loc_additive i j).trans (rr i j).symm), mul_sub, sub_mul, sub_mul, mul_sub, sub_mul, sub_mul, (M.alg.comm (.inl i) (.inr j)).eq, (M.alg.comm' (.inr i) (.inl j)).eq]
      abel)
    exact (e.smul_left _).smul_right _
  have e1 : ∀ s g, Commute (M.e s) (M.m g) := fun s => double_commutator_map M.m fun j => M.h_height_bound_25 j ▸ (M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.1.add_right (M.aeval_tower_composition_algebra_tower_analytic_eval s _).1
  have phi_preserves_sum_condition : ∀ s g, Commute (M.e' s) (M.m g) := fun s => double_commutator_map M.m fun j => M.h_height_bound_25 j ▸ (M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.2.2.add_right (M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.2.1
  exact
    { weight_split_3 := pa
      add' := fun g h => floor_div_unique (upper_half_digit _) (map_add M.m g h ▸ add (upper_half_digit g) (upper_half_digit h))
      isRat_smul := fun a g => floor_div_unique (upper_half_digit _) (map_smul M.m a g ▸ smul a (upper_half_digit g))
      mul' := fun g h => floor_div_unique (upper_half_digit _) (by rw [mul_comm g, map_mul]; exact mul (upper_half_digit h) (upper_half_digit g))
      one' := floor_div_unique (upper_half_digit _) (by rw [map_one]; exact fun _ _ => rfl)
      X' := fun i => floor_div_unique (upper_half_digit _) (M.h_height_bound_25 i ▸ add (ad _).symm (ad _))
      mm := fun g h => ⟨mm g h, rho_inv_mul_eq_one g h, independent_family_Z (upper_half_digit g) (upper_half_digit h) (mm g h)⟩
      cm := fun i g => ⟨c1 i g, c2 i g, matrix_divisibility_implies_subspace_preservation i g, four_element_fin_vector i g⟩
      valuation_comap_inequality := fun i g => ⟨d1 i g, independent_family_Z (ad _).symm (upper_half_digit g) (matrix_divisibility_implies_subspace_preservation i g), independent_family_Z (ad _) (upper_half_digit g) (c2 i g), two_le_W3_two_pow_2 i g⟩
      pm := fun i g => ⟨p1 i g, p2 i g, independent_family_Z (pa i).symm (upper_half_digit g) (p2 i g), single_element (pa i) (upper_half_digit g) (upper_half_digit _) (p1 i g)⟩
      pp := fun i j => ⟨field_extension_valuation_closure i j, existence_of_t_and_pi i j, independent_family_Z (pa i) (pa j) (field_extension_valuation_closure i j)⟩
      em := fun s g => ⟨e1 s g, independent_family_Z (M.eval_shift_hom.adj s).symm (upper_half_digit g) (phi_preserves_sum_condition s g), phi_preserves_sum_condition s g, independent_family_Z (M.eval_shift_hom.adj s) (upper_half_digit g) (e1 s g)⟩
      poly_range_in_domain := fun s i => ⟨((M.aeval_tower_composition_algebra_tower_analytic_eval s _).1.sub_right (M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.1).smul_right _, ((M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.1.sub_right (M.aeval_tower_composition_algebra_tower_analytic_eval s _).1).smul_right _,
        ((M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.2.1.sub_right (M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.2.2).smul_right _, ((M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.2.2.sub_right (M.aeval_tower_composition_algebra_tower_analytic_eval s _).2.2.1).smul_right _⟩
      enorm := fun s => index_var (M.eval_shift_hom.adj s) ((M.eval_shift_hom.eval_shift_hom s s).trans (by simp))
      max_normalized_valuation_ratio := fun g => normal_form (upper_half_digit g) (rho_inv_mul_eq_one g g)
      pair_norm_function := fun i => normal_form (pa i) (existence_of_t_and_pi i i) }

end derivation_frame_existence.spectral_sl2_analytic
