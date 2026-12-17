import Proofs.theta_series_quadratic_forms_3
import Proofs.lie_algebra_height_control
import Proofs.dual_basis_symmetric_alg
import Proofs.good_triples_height

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ}

namespace theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds
theorem finite_transversal_existence_galois_action_height_bounds (X : growth_data_sorting_network_permutation_bounds) (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (multiplicative_submultiplicative (g + r)),
    G.card ≤ (Fintype.card (separating_model_data g M)).factorial * (4 * M) ^ Fintype.card (coefficient_sum_type g r M) ∧
      ∀ γ, fixes_low_vectors γ → ∃ γ' ∈ G, fixes_low_vectors γ' ∧ γ'⁻¹ * γ ∈ star_preserves_lie_bracket g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : multiplicative_submultiplicative (g + r) // fixes_low_vectors γ} := ⟨⟨1, X.identity_satisfies_galois_action_height_bounds⟩⟩
  choose π n H using fun γ : {γ : multiplicative_submultiplicative (g + r) // fixes_low_vectors γ} => X.existence_permutation_phase_factor (M := M) hM h2 γ.2
  let d : {γ : multiplicative_submultiplicative (g + r) // fixes_low_vectors γ} → (separating_model_data g M ≃ separating_model_data g M) × (coefficient_sum_type g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, Finset.card_image_le.trans (by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun (α := coefficient_sum_type g r M), ZMod.card]), fun γ h => ?_⟩
  have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
  generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
  have hi := X.units_inv γ'.2
  refine ⟨γ'.2, (X.membership_characterization_galois_action_height_bounds _).2 ⟨X.units_mul hi h, fun T hT => ?_⟩⟩
  obtain ⟨s, hs, twisted_eval_hom⟩ := H ⟨γ, h⟩ T hT
  obtain ⟨s', hs', es'⟩ := H γ' T hT
  have := X.theta_equivariance hM h2 hi (X.group_action_preserves_subset γ'.2 hT) (X.group_action_preserves_subset h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
    obtain ⟨k, rfl⟩ := (π γ').surjective k
    obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
    have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
      rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← exp_int_one q, ← exp_addition_formula]
      congr 1
      push_cast; field_simp
    rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, twisted_eval_hom (o, k), e2, smul_eq_mul]
    field_simp⟩
  rwa [← X.action_composition_group_action_height_bounds_2 hi γ'.2 hT, inv_mul_cancel, X.gl_rep_one, ← X.action_composition_group_action_height_bounds_2 hi h hT] at this

open MvPolynomial in
theorem homogeneous_polynomial_transfer (X : growth_data_sorting_network_permutation_bounds) (hM : 0 < M) (h2 : 2 ∣ M) {γ : multiplicative_submultiplicative (g + r)} (h : fixes_low_vectors γ) {n : ℕ} {P : MvPolynomial (coefficient_sum_type g r M) ℂ}
    (hP : P.IsHomogeneous n) : ∃ P' : MvPolynomial (coefficient_sum_type g r M) ℂ, P'.IsHomogeneous n ∧
      ∀ T ∈ extended_siegel_domain g r, eval (co M T) P' = 0 ↔ eval (co M (multiplicative_action_instance γ.1 T)) P = 0 := by
  obtain ⟨π, m, H⟩ := X.existence_permutation_phase_factor hM h2 h
  refine ⟨bind₁ (fun k => C (ex (m (k.1, π.symm k.2) / (4 * M))) * MvPolynomial.X (k.1, π.symm k.2)) P,
    by simpa using! hP.aeval _ fun k => isHomogeneous_C_mul_X (ex (m (k.1, π.symm k.2) / (4 * M))) (k.1, π.symm k.2),
    fun T hT => ?_⟩
  obtain ⟨s, s0, e⟩ := H T hT
  rw [eval_bind_eval]
  refine (relation_at_zero (θ := id) (K := Set.univ) ⟨n, P, hP, fun _ => trivial, rfl⟩ ⟨s, s0, funext fun k => ?_⟩).symm
  have := e (k.1, π.symm k.2)
  simp only [Equiv.apply_symm_apply] at this
  refine this.trans ?_
  simp only [id, Pi.smul_apply, smul_eq_mul, map_mul, eval_C, eval_X, mul_assoc]
end theta_series_lie_algebra.B.growth_data_sorting_network_permutation_bounds

namespace theta_series_lie_algebra.pade_approximation_main
theorem existence_delta_property (choice_q_H_pi_bound : symplectic_action_axiom) (m1 : seminorm_axioms) (double_poly_map : symplectic_embedding_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (fin_n_vector : N.reduction_main_conjunction) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) :
    ∃ δ : multiplicative_submultiplicative (g + r), fixes_low_vectors δ ∧ good_triples_height.is_bounded_matrix (multiplicative_action_instance δ.1 T) := by
  obtain ⟨γ, hc⟩ := (fin_n_vector g).1 (delta_i T) hT.2
  obtain ⟨a1, a2, -, matrix_map_subtype, cs, -⟩ := ad_J_is_idempotent_cubed g r
  obtain ⟨b, hb⟩ : ∃ b : is_product_function g r ℤ, ∀ i j, |(toR (omega_is_good γ.1) * abs_ev T + map_to_real_x (conditional_vector_map ℚ b)) i j| ≤ 1 / 2 :=
    ⟨of fun i j => -_root_.round ((toR (omega_is_good γ.1) * abs_ev T) i j), fun i j => by
      simpa [map_to_real_x, sub_eq_add_neg] using abs_sub_round ((toR (omega_is_good γ.1) * abs_ev T) i j)⟩
  obtain ⟨δ, hδ, s, e, hs⟩ := (double_poly_map g r).2.2.2 γ b _ (((a1 T hT).2.1.map re).add
    ((bracket_is_symmetric (map_to_real_x (conditional_vector_map ℚ b)) (toR (omega_is_good γ.1) * abs_ev T) m1).smul (2 : ℝ)⁻¹))
  have hγ := ((choice_q_H_pi_bound g).2.1 γ).1
  have witt_trunc_lift : s.IsSymm := by
    obtain ⟨γ', -, b', s', h1, e'⟩ := (((double_poly_map g r).1 ℚ).1 _).1 ((double_poly_map g r).2.2.1 δ hδ).1
    rw [e] at e'
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => (fromBlocks_decomp ..).symm.trans
      ((congrFun (congrFun (congrArg (modular_pair_from_lifted_values ℚ) e') i) j).trans (fromBlocks_decomp ..))
    have h2 : s - _ = s' - _ := Matrix.ext fun i j => (fromBlocks_decomp ..).symm.trans
      ((congrFun (congrFun (congrArg (right_block_submatrix ℚ) e') i) j).trans (fromBlocks_decomp ..))
    exact sub_left_injective h2 ▸ h1
  refine ⟨δ, hδ, ?_⟩
  have h4 := (a2 (delta_i T) hT.2 (abs_ev T) (at_5 T) (a1 T hT).2.1).2.2.2.2 _ hγ (conditional_vector_map ℚ b) s witt_trunc_lift
  rw [show scaled_y0 _ _ _ = T from (a1 T hT).1, ← e, ← (choice_q_H_pi_bound _).1, ← (choice_q_H_pi_bound _).1] at h4
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2, -⟩ := a2 _ hc.1 (toR (omega_is_good γ.1) * abs_ev T + map_to_real_x (conditional_vector_map ℚ b)) _ ((a1 T hT).2.1.add (((witt_trunc_lift.map Rat.cast).add
    ((bracket_is_symmetric (map_to_real_x (conditional_vector_map ℚ b)) (toR (omega_is_good γ.1) * abs_ev T) m1).smul (2 : ℝ)⁻¹)).map ofReal))
  rw [h4]
  refine ⟨matrix_right_inverse, matrix_left_inverse.symm ▸ hc, unit_shift_lemma.symm ▸ fun i j => (hb i j).trans (by norm_num),
    fun i j => le_of_eq_of_le (congrArg abs ?_) ((hs i j).trans (by norm_num))⟩
  exact (congrArg re (congrFun (congrFun pair_four_eq_neg_2 i) j)).trans
    ((add_assoc (at_5 T i j).re (map_to_real_x s i j) _).symm.trans (add_right_comm _ _ _))
end theta_series_lie_algebra.pade_approximation_main

namespace theta_series_lie_algebra.C
theorem symmetric_subgroup_cover {𝔲 : Sub r} (witt_trunc_lift : ∀ S ∈ 𝔲, S.IsSymm) (c : optional_ordered_pair r → separating_model_data g M) : ∃ Z : poly_degree_bound_structure g r M 𝔲, (∀ i, (Z.β' i).degree = 1) ∧
    ∀ T ∈ extended_siegel_domain g r, (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.main_hypotheses_bundle_automorphic_transfer_framework_2 := by
  obtain ⟨κ, a, a1, a2, a3⟩ := exists_linearIndependent' ℚ
    fun o : optional_ordered_pair r => (LinearMap.proj o ∘ₗ mul_vec_linear_map_symmetric_algebra_coefficients r ∘ₗ 𝔲.subtype : Module.Dual ℚ 𝔲)
  have := Fintype.ofInjective a a1
  obtain ⟨e⟩ : Nonempty (κ ↪ Fin (Module.finrank ℚ 𝔲)) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, ← Subspace.dual_finrank_eq]; exact a3.fintype_card_le_finrank)
  obtain ⟨o, ho⟩ : ∃ o : Fin (Module.finrank ℚ 𝔲) → optional_ordered_pair r, ∀ k, o (e k) = a k :=
    ⟨Function.extend e a fun _ => none, e.injective.extend_apply _ _⟩
  refine ⟨⟨fun i => Finsupp.single (o i, c (o i)) 1, fun _ => Finsupp.single (none, c none) 1,
    fun i => by simp only [Finsupp.degree_single], fun S m h => symmetric_rational_matrix_vanishes (witt_trunc_lift _ m) (funext fun k => ?_)⟩,
    fun i => Finsupp.degree_single _ _, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine (Submodule.span_le (p := LinearMap.ker (Module.Dual.eval ℚ 𝔲 ⟨S, m⟩))).2 ?_
      (a2.ge (Submodule.subset_span ⟨k, rfl⟩))
    rintro _ ⟨k, rfl⟩
    have := (equivalence_same_degree_and_eval.1 (h (e k))).2 S (Submodule.mem_span_singleton_self S)
    rw [eval_finite_combination_eq_weighted_sum, eval_finite_combination_eq_weighted_sum, wt_single, wt_single, show int_to_rat_coe S none = 0 by simp [int_to_rat_coe, fin_enum_to_poly_ring, dotProduct], mul_zero, Nat.cast_one,
      one_mul, ho] at this
    exact this
  · constructor <;> exact (monomial_eval_single _ _ _).trans_ne (pow_ne_zero _ (h _))
end theta_series_lie_algebra.C
