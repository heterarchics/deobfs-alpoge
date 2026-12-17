import Proofs.trace_bilinear_form_bounds
set_option autoImplicit false
noncomputable section
namespace matrix_quadratic_form_bounds.number_theoretic_transfer.G
open Matrix Complex Filter Topology Metric
open matrix_quadratic_form_bounds.good_uniformization_hypotheses (topologically_generates upper_triangle_function sym restrict_upper transcendence_flatness_framework extend_action upper_to_real_block coord_is_special conjugate_by_gamma_group_action_analytic_solution approximation_structure_probabilistic_independence_bounds full_point fiber_action_on_point good_set_conditions bounded_coefficient_condition_bounded_growth_radical entropy_bound_function sub_equiv_mapped_inductive)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem cast_mem_image {Λ : Set (indexed_function g ℤ)} {y : indexed_function g ℤ} (h : y ∈ Λ) : int_to_real_matrix y ∈ span_of_integer_set Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem cast_image_submodule_extension {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (indexed_function g ℤ)} (f : indexed_function g ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (int_to_real_matrix y) ∈ U) : ∀ y ∈ span_of_integer_set Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem conjugation_preserves_span {Λ Λ' : Set (indexed_function g ℤ)} {P Q : indexed_function g ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ') :
    ∀ y ∈ span_of_integer_set Λ, int_to_real_matrix P * y * int_to_real_matrix Q ∈ span_of_integer_set Λ' :=
  cast_image_submodule_extension (LinearMap.mulRight ℝ (int_to_real_matrix Q) ∘ₗ LinearMap.mulLeft ℝ (int_to_real_matrix P)) _ fun y hy => by
    have := cast_mem_image (h y hy)
    rwa [cast_mul_2, cast_mul_2] at this
theorem trace_product_compatibility (y z : indexed_function g ℤ) : ((majorant_bound_xkt y z : ℤ) : ℝ) = majorant_bound_xkt (int_to_real_matrix y) (int_to_real_matrix z) := by
  have left_kernel_of_one_minus_eps : ∀ i j, ((J (Fin g) ℤ i j : ℤ) : ℝ) = J (Fin g) ℝ i j := by
    rintro (i | i) (j | j) <;> simp [J, one_apply]
  have hW : int_to_real_matrix (flat_instance_indexed_norm_entropy_fiber g ℤ) = flat_instance_indexed_norm_entropy_fiber g ℝ := by ext p q; simp [int_to_real_matrix, flat_instance_indexed_norm_entropy_fiber, kroneckerMap_apply, left_kernel_of_one_minus_eps]
  have e : majorant_bound_xkt (int_to_real_matrix y) (int_to_real_matrix z) = (int_to_real_matrix (y * flat_instance_indexed_norm_entropy_fiber g ℤ * zᵀ * flat_instance_indexed_norm_entropy_fiber g ℤ)).trace := by
    rw [cast_mul_2, cast_mul_2, cast_mul_2, hW]; rfl
  rw [e]; simp [majorant_bound_xkt, trace, int_to_real_matrix]
theorem bounded_matrix_trace_bound {n : Type} [Fintype n] {b : ℝ} {x : Matrix n n ℝ} (h : shift_le_out b x) : |x.trace| ≤ Fintype.card n * b :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ b fun c _ => h c c).trans (by simp))
theorem identity_matrix_bounded_by_one_group_action_estimates : shift_le_out 1 (flat_instance_indexed_norm_entropy_fiber g ℝ) := by
  have h : shift_le_out 1 (J (Fin g) ℝ) := by simpa using left_J_mul_preserves_property (g := g) norm_bound_identity
  exact bound_mono_real (entrywise_bound_kronecker h h) (by norm_num)

theorem group_property_a_holds : linear_independent_divisibility_implication := fun gamma_component_divisibility t2 sum_bounded_by_next_growth g => by
  obtain ⟨-, -, t2⟩ := t2 g
  obtain ⟨_, -, sum_bounded_by_next_growth⟩ := sum_bounded_by_next_growth g
  set P : ℕ := Fintype.card (fin_g_coproduct g × fin_g_coproduct g) with hP
  obtain ⟨c, hc⟩ := exists_nat_ceil_dominates_power ((P * P : ℕ) * 4 * ((P * P).factorial * ((P : ℝ) ^ 4 + 1) ^ (P * P))) (2 + 2 * (P * P))
  refine ⟨c, fun 𝔩 τ N v n x B hn hp hB hN hx li st => ?_⟩
  obtain ⟨H, hH, q_bracket_bound, -⟩ := t2 τ hn.1
  obtain ⟨d0, d1, -⟩ := sum_bounded_by_next_growth 𝔩 τ N v hn hp
  let φ : Module.End ℝ (indexed_function g ℝ) := LinearMap.mulRight ℝ (int_to_real_matrix v) - LinearMap.mulLeft ℝ (int_to_real_matrix v)
  have hφ : ∀ y, φ y = y * int_to_real_matrix v - int_to_real_matrix v * y := fun _ => rfl
  have hφ' : ∀ y, φ (int_to_real_matrix y) = int_to_real_matrix (y * v - v * y) := fun y => by rw [cast_sub_2, cast_mul_2, cast_mul_2, hφ]
  have cm : Commute (diophantine_approx_class (cast_to_complex τ) (cast_to_complex τ)) φ := by
    ext1 y
    rw [bracket_expand] at d0
    simp only [Module.End.mul_apply, bracket_expand, hφ]
    linear_combination (norm := noncomm_ring) y * d0 - d0 * y
  have hs : span_of_integer_set (Set.range x) = Submodule.span ℝ (Set.range fun i => int_to_real_matrix (x i)) := by
    rw [span_of_integer_set, ← Set.range_comp]; rfl
  let good_rank_condition : Matrix (Fin n) (Fin n) ℤ := of fun i j => majorant_bound_xkt (x i) (x j)
  let block_count_matrix : Matrix (Fin n) (Fin n) ℤ := of fun i j => majorant_bound_xkt (x i * v - v * x i) (x j * v - v * x j)
  have := gamma_component_divisibility _ (reindex_family_via_equiv_structure_transfer_via_reindexing (flat_instance_indexed_norm_entropy_fiber g ℝ) (flat_instance_indexed_norm_entropy_fiber g ℝ)) (positive_definite_endomorphism (cast_to_complex τ)) φ n (fun i => int_to_real_matrix (x i)) (4 * N ^ 2)
    ((Int.castRingHom ℝ).mapMatrix good_rank_condition) ((Int.castRingHom ℝ).mapMatrix block_count_matrix)
    (fun u w => (q_bracket_bound u w).trans ((trace_product_symm (posSemidef_implies_symm hH.inv.posSemidef) (posSemidef_implies_symm hH.posSemidef) _ _).trans (q_bracket_bound w u).symm))
    (fun u hu => (zero_from_trace_condition hH.inv hH hu).trans_eq (q_bracket_bound u u).symm)
    ((Commute.one_left φ).add_left (((cm.pow_left 2).mul_left
      ((cm.pow_left 2).add_left (Commute.ofNat_left 16 φ))).smul_left _)) d1 li
    (fun i => by
      have m := cast_mem_image (Set.mem_range_self (f := x) i)
      rw [← hs]
      simp only [positive_definite_endomorphism, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, pow_two,
        Module.End.ofNat_apply, Module.End.one_apply]
      exact add_mem m (Submodule.smul_mem _ _ (st _ (st _ (add_mem (st _ (st _ m)) (nsmul_mem m _))))))
    (fun i j => ⟨trace_product_compatibility _ _, by rw [hφ', hφ']; exact trace_product_compatibility _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · refine Or.inl fun y hy => sub_eq_zero.1 ?_
    exact cast_image_submodule_extension φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) y hy
  have e : (((Int.castRingHom ℝ).mapMatrix good_rank_condition).adjugate * (Int.castRingHom ℝ).mapMatrix block_count_matrix).trace =
      ((good_rank_condition.adjugate * block_count_matrix).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e] at h1 h2
  refine Or.inr ⟨(good_rank_condition.adjugate * block_count_matrix).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn' : n ≤ P * P := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin] at this
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix good_rank_condition i j| ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := fun i j => by
      have := bounded_matrix_trace_bound (mul_closed_in (mul_closed_in (mul_closed_in (entrywise_bound_int_cast_iff.2 (hx i)) identity_matrix_bounded_by_one_group_action_estimates) (entrywise_bound_transpose_group_action_estimates (entrywise_bound_int_cast_iff.2 (hx j)))) identity_matrix_bounded_by_one_group_action_estimates)
      refine ((congrArg abs (trace_product_compatibility (x i) (x j))).trans_le this).trans ?_
      rw [← hP]; nlinarith [sq_nonneg B]
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((P : ℝ) ^ 4 + 1) * B ^ 2 := by
      have : (0 : ℝ) ≤ (P : ℝ) ^ 4 := by positivity
      nlinarith [mul_nonneg this (sq_nonneg B)]
    calc _ ≤ ((P * P : ℕ) : ℝ) * (4 * B ^ 2) * ((P * P).factorial * (((P : ℝ) ^ 4 + 1) * B ^ 2) ^ (P * P)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · refine Int.natCast_dvd.1 (Finset.dvd_sum fun i _ => det_divisible_right_mul _ (fun i j => ?_) i i)
    exact Finset.dvd_sum fun p _ => det_divisible_left_mul (det_divisible_left_mul (det_divisible_left_mul (hl i) _) _) _ p p

theorem torus_param_injective_on_commuting (l1 : inverse_sq_list) {τ τ' : triplet_structure g} (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) (e : cast_to_complex τ * cast_to_complex τ' = cast_to_complex τ' * cast_to_complex τ) :
    τ = τ' := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ h
  obtain ⟨bound_iterated, -, card_le_two_pow_T, -⟩ := (l1 g).1 τ' h'
  refine (l1 g).2.1 h h' (sub_eq_zero.1 ((a3.add card_le_two_pow_T).isUnit.mul_left_cancel ?_))
  unfold neg_j_times_tau
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * bound_iterated - J (Fin g) ℝ * a1 + J (Fin g) ℝ * e

theorem group_property_b_holds : injective_indexing_implication := fun l1 choice_q_H_pi_bound _ g => ⟨fun _ h _ h' => torus_param_injective_on_commuting l1 h h', fun G _ ρ 𝒯 F => by
  have vanishing_set_closure : ∀ {X : Type} [TopologicalSpace X] (f : (Bool → triplet_structure g) → X) (C : Set X),
      ContinuousOn f {τ | ∀ j, τ j ∈ symm_implies g} → Set.MapsTo f 𝒯 C →
      ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ symm_implies g}, f τ ∈ closure C :=
    fun f C hf hm τ hτ => ((hf τ hτ.2).mono F.mem).mem_closure hτ.1 hm
  have cc : ∀ j, ContinuousOn (fun τ : Bool → triplet_structure g => cast_to_complex (τ j)) {τ | ∀ j, τ j ∈ symm_implies g} := fun j =>
    (l1 g).2.2.1.comp (continuous_apply j).continuousOn fun τ h => h j
  have action_preserves_C : Continuous (commutator_kronecker : matrix_over g ℝ → indexed_function g ℝ) := (ad_linear_map_simultaneous_diagonalization_lie ℝ).continuous_of_finiteDimensional
  refine ⟨⟨fun τ h => h.2, fun γ τ h => ⟨?_, fun j => (equivariance_of_embedding choice_q_H_pi_bound _ (h.2 j)).1⟩,
    F.conn.subset_closure (fun τ h => ⟨subset_closure h, F.mem τ h⟩) Set.inter_subset_left, F.four,
    fun i j Λ hΛ τ h τ' h' y hy => ?_, fun j => ?_⟩, fun i j Λ hΛ τ h y hy hD γ => ?_⟩
  · refine vanishing_set_closure (fun τ j => multiplicative_action_instance (ρ j γ).1 (τ j)) 𝒯 (continuousOn_pi.2 fun j => ?_) (F.lift_matrix_invariance γ) τ h
    simp only [(choice_q_H_pi_bound g).1]
    exact ((choice_q_H_pi_bound g).2.2.2 _ ((choice_q_H_pi_bound g).2.1 _).1).1.comp (continuous_apply j).continuousOn fun τ h => h j
  · obtain ⟨τ₁, h₁⟩ := closure_nonempty_iff.1 ⟨τ, h.1⟩
    have k : ∀ τ ∈ closure 𝒯 ∩ {τ | ∀ j, τ j ∈ symm_implies g},
        diophantine_approx_class (cast_to_complex (τ j) - cast_to_complex (τ₁ j)) (cast_to_complex (τ i) - cast_to_complex (τ₁ i)) y ∈ span_of_integer_set Λ := fun τ h => by
      have := vanishing_set_closure (fun τ => commutator_kronecker (cast_to_complex (τ j) - cast_to_complex (τ₁ j)) * y - y * commutator_kronecker (cast_to_complex (τ i) - cast_to_complex (τ₁ i))) (span_of_integer_set Λ)
        (((action_preserves_C.comp_continuousOn ((cc j).sub continuousOn_const)).mul continuousOn_const).sub
          (continuousOn_const.mul (action_preserves_C.comp_continuousOn ((cc i).sub continuousOn_const))))
        (fun τ h => F.key i j Λ hΛ τ h τ₁ h₁ y hy) τ h
      rwa [(span_of_integer_set Λ).closed_of_finiteDimensional.closure_eq] at this
    have := sub_mem (k τ h) (k τ' h')
    rwa [← LinearMap.sub_apply, ← bracket_sub_bilinear, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right] at this
  · obtain ⟨Z, h1, h2⟩ := F.split j
    refine ⟨Z, h1, fun U hU τ h x hx => ?_⟩
    have := vanishing_set_closure (fun τ => (cast_to_complex (τ j) - Z) * x - x * (cast_to_complex (τ j) - Z)) U
      ((((cc j).sub continuousOn_const).mul continuousOn_const).sub
        (continuousOn_const.mul ((cc j).sub continuousOn_const))) (fun τ h => h2 U hU τ h x hx) τ h
    rwa [U.closed_of_finiteDimensional.closure_eq] at this
  · have k := add_mem (F.key i j Λ hΛ _ (F.lift_matrix_invariance γ⁻¹ τ h) τ h _ (cast_mem_image hy)) hD
    rw [bracket_sub_bilinear, LinearMap.sub_apply, sub_add_cancel, (equivariance_of_embedding choice_q_H_pi_bound _ (F.mem τ h j)).2, (equivariance_of_embedding choice_q_H_pi_bound _ (F.mem τ h i)).2,
      map_inv, map_inv] at k
    have := conjugation_preserves_span (hΛ γ) _ k
    rwa [← norm_equivariance_of_mul, group_action_inv_left_group_action_estimates, group_action_inv_left_group_action_estimates, ← cast_mul_2, ← cast_mul_2] at this⟩

end matrix_quadratic_form_bounds.number_theoretic_transfer.G
