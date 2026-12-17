import Proofs.block_diagonal_matrix
import Proofs.group_action_lie_algebra

set_option autoImplicit false
noncomputable section
namespace approximation_growth_bounds.U.fiber_subalgebra_lie
open matrix_quadratic_form_bounds Matrix approximation_growth_bounds.U.product_structure_property approximation_growth_bounds.group_action_lie_algebra Module Function
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j : ℕ}

def build_triple (𝔥 : Lie (j * g)) (i : Fin j) : Lie g where
  carrier := {A | φ ℚ (Pi.single i A) ∈ 𝔥}
  add_mem' a b := by rw [Set.mem_setOf_eq, Pi.single_add, map_add]; exact add_mem a b
  zero_mem' := by rw [Set.mem_setOf_eq, Pi.single_zero, map_zero]; exact zero_mem _
  smul_mem' c A a := by rw [Set.mem_setOf_eq, Pi.single_smul, map_smul]; exact 𝔥.smul_mem c a
  lie_mem' {A B} a b := by
    show φ ℚ (Pi.single i (A * B - B * A)) ∈ 𝔥
    rw [Pi.single_sub, Pi.single_mul, Pi.single_mul, map_sub, map_mul, map_mul]
    exact 𝔥.lie_mem a b
variable {𝔥 : Lie (j * g)} {i : Fin j}
theorem map_commutes_with_single {R R' : Type} [CommRing R] [CommRing R'] (f : R → R') (h : f 0 = 0) (A : matrix_over g R) :
    (φ R (Pi.single i A)).map f = φ R' (Pi.single i (A.map f)) := (block_diagonal_map _ _ h _).trans (congrArg _ (funext fun k =>
  Pi.apply_single (fun _ (A : matrix_over g R) => A.map f) (fun _ => Matrix.map_zero _ h) i A k))
theorem fiber_membership_iff (Y : matrix_over g ℝ) : Y ∈ real_span_lie (build_triple 𝔥 i) ↔ φ ℝ (Pi.single i Y) ∈ real_span_lie 𝔥 := by
  simp only [toR_mem_span_toR]
  exact forall_congr' fun l => by rw [map_commutes_with_single _ (map_zero l)]; rfl
theorem fiber_element_extraction {q : Fin j → triplet_structure g} (hq : ∀ k, q k ∈ symm_implies g) (h : compatible_tau_lie 𝔥 (reindex_family_via_equiv_structure_transfer_via_reindexing q)) : compatible_tau_lie (build_triple 𝔥 i) (q i) := by
  refine ⟨hq i, fun A hA => by simpa using (block_diag_invertibility_iff _).1 (h.2.1 _ hA) i, fun A hA => (fiber_membership_iff _).2 ?_⟩
  have := h.2.2 _ hA
  rw [block_diag_real_map_decomposition hq, toR, map_commutes_with_single _ Rat.cast_zero, ← map_mul, ← map_mul, ← map_sub, ← Pi.single_mul_right,
    ← Pi.single_mul_left, ← Pi.single_sub] at this
  exact this
theorem product_update_split {p : Fin j → triplet_structure g} (hp : ∀ k, p k ∈ symm_implies g) {τ : triplet_structure g} (h : τ ∈ symm_implies g) (k) : update p i τ k ∈ symm_implies g := by
  rw [update_apply]; split_ifs; exacts [h, hp k]
theorem fiber_conjugacy_iff {p : Fin j → triplet_structure g} (hp : ∀ k, p k ∈ symm_implies g) {τ τ' : triplet_structure g} (h : τ ∈ symm_implies g) (h' : τ' ∈ symm_implies g) :
    τ' ∈ shifted_set (build_triple 𝔥 i) τ ↔ reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ') ∈ shifted_set 𝔥 (reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ)) := by
  have e : cast_to_complex (reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ')) - cast_to_complex (reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ)) = φ ℝ (Pi.single i (cast_to_complex τ' - cast_to_complex τ)) := by
    rw [block_diag_real_map_decomposition (product_update_split hp h), block_diag_real_map_decomposition (product_update_split hp h'), ← map_sub]
    refine congrArg _ (funext fun k => ?_)
    by_cases hk : k = i
    · simp [hk]
    · simp [hk]
  exact ⟨fun a => ⟨block_matrix_symm_posdef (product_update_split hp h'), e ▸ (fiber_membership_iff _).1 a.2⟩, fun a => ⟨h', (fiber_membership_iff _).2 (e ▸ a.2)⟩⟩
theorem lie_bracket_componentwise (choice_q_H_pi_bound : symplectic_action_axiom) (δ : Fin j → multiplicative_submultiplicative g) {witness_lie : Lie (j * g)} (h : compatible_data (omega_is_good (symplectic_block_diag δ).1) 𝔥 witness_lie) :
    compatible_data (omega_is_good (δ i).1) (build_triple 𝔥 i) (build_triple witness_lie i) := fun A => (h _).trans (by
  rw [show omega_is_good (symplectic_block_diag δ).1 = φ ℚ fun k => omega_is_good (δ k).1 from block_diagonal_map _ _ Int.cast_zero _,
    inv_closed_in _ fun k => SymplecticGroup.symplectic_det ((choice_q_H_pi_bound g).2.1 (δ k)).1, ← map_mul, ← map_mul, ← Pi.single_mul_right,
    ← Pi.single_mul_left]
  rfl)
theorem diophantine_union (f : symplectic_structure) {M : ℕ} {𝒯} (hl : filtration_pair g M 𝒯) {V : Set (triplet_structure g)} (hV : Sub M V) {ι : Type} [Countable ι]
    (Z : ι → Set (triplet_structure g)) (one_point_weighted_sum_probabilistic_independence_bounds : ∀ a, ring_like_structure_on_relation (unrestricted_homogeneous_eval_set M) (Z a)) (h : ∀ τ ∈ V, ∃ a, τ ∈ Z a) : ∃ a, V ⊆ Z a := by
  by_contra! n
  have : ∀ a, ∃ (k : ℕ) (P : MvPolynomial (separating_model_data g M) ℂ), P.IsHomogeneous k ∧ (∀ τ ∈ Z a, MvPolynomial.eval (rational_theta_series M τ) P = 0) ∧
      ∃ τ ∈ V, MvPolynomial.eval (rational_theta_series M τ) P ≠ 0 := fun a => by
    obtain ⟨T, t, e⟩ := one_point_weighted_sum_probabilistic_independence_bounds a
    obtain ⟨τ, a1, a2⟩ := Set.not_subset.1 (n a)
    obtain ⟨T', -, e'⟩ := hV.1
    by_contra! H
    refine a2 (e ▸ ⟨(e'.subset a1).1, fun F hF => ?_⟩)
    obtain ⟨k, P, p1, -, rfl⟩ := t hF
    exact H k P p1 (fun x hx => (e.subset hx).2 _ hF) τ a1
  choose k P p1 p2 two_pow_le_ack_three using this
  obtain ⟨q, q_bracket_bound, pm_identity⟩ := (f.lie_adjoint_bilinear_forms _ _ _ _ _ (f.exists_reduction g M 𝒯 hl)).1 V _ hV
    (Set.countable_range fun x : ι × (separating_model_data g M →₀ ℕ) => (P x.1).coeff x.2)
  obtain ⟨a, ha⟩ := h q q_bracket_bound
  obtain ⟨τ, t1, t2⟩ := two_pow_le_ack_three a
  exact t2 ((pm_identity t1).2 _ ⟨k a, P a, p1 a, fun m => ⟨(a, m), rfl⟩, rfl⟩ (p2 a q ha))

theorem low (f : symplectic_structure) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (alg : primality_on_support) : lub_bound_property := by
  intro g j M V p k hl hV hp hk h
  have e2_matrix_product : V ⊆ symm_implies g := fun τ hτ => let ⟨_, _, e⟩ := hV.1; (e.subset hτ).1
  have hs : ∀ i, p i ∈ symm_implies g := fun i => e2_matrix_product (hp i)
  have choice_q_H_pi_bound := f.gram_det_bounds
  have ad : ∀ {G : ℕ} {x : triplet_structure G}, x ∈ symm_implies G → good_sequence_properties (minimal_sub_object x) x := fun hx => ((choice_cp_log_q_bound _).2.2.2.2 _ hx).1
  have top_divides_y0 : ∀ {G : ℕ} {x : triplet_structure G} {𝔪}, good_sequence_properties 𝔪 x → compatible_tau_lie 𝔪 x := fun hx => ((f.lie_decomp_2 _ _).2.1 _ hx).1
  have h_half_dim_bound : ∀ i, k ≤ product_height (build_triple (minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing p)) i) (p i) := fun i => by
    choose 𝔪 h_ne_top_2 using fun γ : multiplicative_submultiplicative (j * g) => (f.equivariance_axiom _ _ ((choice_q_H_pi_bound _).2.1 γ).1).1 (minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing p))
    let Y : multiplicative_submultiplicative (j * g) → triplet_structure g → Prop := fun γ τ => τ ∈ symm_implies g ∧ good_sequence_properties (𝔪 γ) (reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ)) ∧
      product_height (𝔪 γ) (reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ)) = sd (reindex_family_via_equiv_structure_transfer_via_reindexing p)
    have param_b_n_k_product : ∀ γ τ, Y γ τ → compatible_tau_lie (build_triple (𝔪 γ) i) τ := fun γ τ y => by
      simpa using fiber_element_extraction (i := i) (product_update_split hs y.1) (top_divides_y0 y.2.1)
    haveI : Countable (matrix_over (j * g) ℤ) := inferInstanceAs (Countable (fin_g_coproduct (j * g) → fin_g_coproduct (j * g) → ℤ))
    obtain ⟨⟨γ, hγ⟩, c⟩ := diophantine_union f hl.1 hV (fun a : {γ // ∃ τ, Y γ τ} => jet_universe_contains_special_set (lift_matrix_invariance g M) (shifted_set (build_triple (𝔪 a.1) i) a.2.choose))
      (fun a => ((alg g M _ hl.1).1 _ _ (param_b_n_k_product _ _ a.2.choose_spec)).1.1) fun τ hτ => by
        obtain ⟨γ, -, x, hx, e⟩ := h (update p i τ) fun l => by rw [update_apply]; split_ifs; exacts [hτ, hp l]
        obtain ⟨n0, d, -, a, -⟩ := (f.lie_decomp_2 _ _).2.1 _ (ad (block_matrix_symm_posdef hs))
        obtain ⟨-, -, bound_iterated, -, k_leq_R_bound⟩ := ((f.equivariance_axiom _ _ ((choice_q_H_pi_bound _).2.1 γ).1).2.2 _ _ (h_ne_top_2 γ)).2.2 x hx.1
        rw [← (choice_q_H_pi_bound _).1, ← e] at bound_iterated k_leq_R_bound
        have y : Y γ τ := ⟨e2_matrix_product hτ, bound_iterated ((a x).1 hx), k_leq_R_bound.trans ((f.galois_gl_finite_fiber_2 _ _ _ n0).2.1 x (d ▸ hx)).2.2⟩
        have y' := (⟨τ, y⟩ : ∃ τ, Y γ τ).choose_spec
        exact ⟨⟨γ, τ, y⟩, 1, one_mem _, τ, (fiber_conjugacy_iff hs y'.1 y.1).2 ⟨y.2.1.1, sub_mem y.2.1.2.2 y'.2.1.2.2⟩,
          (group_action_identity_group_action_lie_algebra_3 choice_q_H_pi_bound τ).symm⟩
    have y := hγ.choose_spec
    dsimp only at c
    generalize hγ.choose = τ₁ at c y
    obtain ⟨δ, -, τ₂, t, e⟩ := c (hp i)
    have k₁ := (hk _ _ (param_b_n_k_product γ τ₁ y) c).trans_eq ((f.galois_gl_finite_fiber_2 _ _ _ (param_b_n_k_product γ τ₁ y)).2.1 τ₂ t).2.2.symm
    have w := (fiber_conjugacy_iff hs y.1 t.1).1 t
    obtain ⟨n₂, -, m₂⟩ := (f.galois_gl_finite_fiber_2 _ _ _ (top_divides_y0 y.2.1)).2.1 _ w
    have modular_e4 : mobius_transform_matrix_quadratic_form_bounds (omega_is_good (symplectic_block_diag (update 1 i δ)).1) (reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ₂)) = reindex_family_via_equiv_structure_transfer_via_reindexing p := by
      rw [← (choice_q_H_pi_bound _).1, symplectic_block_diag_pairing choice_q_H_pi_bound _ (product_update_split hs t.1)]
      refine congrArg _ (funext fun l => ?_)
      by_cases hl : l = i
      · rw [hl, update_self, update_self, e]
      · rw [update_of_ne hl, update_of_ne hl]; exact group_action_identity_group_action_lie_algebra_3 choice_q_H_pi_bound _
    obtain ⟨c₁, c₂, -⟩ := (f.equivariance_axiom _ _ ((choice_q_H_pi_bound _).2.1 (symplectic_block_diag (update 1 i δ))).1).2.1 _ w.1
    rw [modular_e4] at c₁ c₂
    have le : minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing (update p i τ₂)) ≤ 𝔪 γ := sInf_le (by simpa using add_mem w.2 y.2.1.2.2)
    have r := ((f.galois_gl_finite_fiber_2 _ _ _ n₂).2.2.2.1 _ (top_divides_y0 (ad w.1))).1.1 ((((f.galois_gl_finite_fiber_2 _ _ _ (top_divides_y0 (ad w.1))).2.2.2.1 _ n₂).2
      fun x hx => ⟨hx.1, integral_form_monotone le hx.2⟩).2 (m₂.trans (y.2.2.trans c₂)).le).ge
    have c₃ := lie_bracket_componentwise (i := i) choice_q_H_pi_bound _ c₁
    rw [update_self] at c₃
    have m₃ := (((f.equivariance_axiom _ _ ((choice_q_H_pi_bound _).2.1 δ).1).2.2 _ _ c₃).2.2 τ₂ t.1).2.2.2.2
    rw [← (choice_q_H_pi_bound _).1, ← e] at m₃
    rw [m₃]
    refine k₁.trans (Nat.div_le_div_right (Submodule.finrank_mono fun X hX => ⟨(fiber_membership_iff _).2 (r ⟨(fiber_membership_iff _).1 hX.1,
      (block_diag_lattice_membership_iff (product_update_split hs t.1) _).2 fun l => ?_⟩), hX.2⟩))
    by_cases hl : l = i
    · rw [hl, update_self, Pi.single_eq_same]; exact hX.2
    · rw [Pi.single_eq_of_ne hl]; exact zero_mem _
  have h₁ : ∑ i, finrank ℝ ↥(real_span_lie (build_triple (minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing p)) i) ⊓ mono_order (p i)) ≤ finrank ℝ ↥(real_span_lie (minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing p)) ⊓ mono_order (reindex_family_via_equiv_structure_transfer_via_reindexing p)) := by
    rw [← finrank_pi_fintype]
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _ ((φ ℝ).toLinearMap.comp
      (LinearMap.pi fun i => (Submodule.subtype _).comp (LinearMap.proj i))) fun X => ⟨?_, (block_diag_lattice_membership_iff hs _).2 fun i => (X i).2.2⟩)
      fun X Z e => funext fun i => Subtype.ext (congrFun (block_diagonal_injective _ (congrArg Subtype.val e)) i)
    show φ ℝ (fun i => (X i).1) ∈ real_span_lie (minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing p))
    rw [← Finset.univ_sum_single fun i => (X i).1, map_sum]
    exact sum_mem fun i _ => (fiber_membership_iff _).1 (X i).2.1
  have h₂ := Finset.card_nsmul_le_sum Finset.univ _ (k * 2) fun i _ => (Nat.le_div_iff_mul_le two_pos).1 (h_half_dim_bound i)
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc] at h₂
  exact (Nat.le_div_iff_mul_le two_pos).2 (h₂.trans h₁)
theorem squared_preservation (f : symplectic_structure) (choice_cp_log_q_bound : analytic_coordinate_subalgebra) (alg : primality_on_support) : main_conjecture_implies_product_sd_lower_bound := fun _ => low f choice_cp_log_q_bound alg

end approximation_growth_bounds.U.fiber_subalgebra_lie
