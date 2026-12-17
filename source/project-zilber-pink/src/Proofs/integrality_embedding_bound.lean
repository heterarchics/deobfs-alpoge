import Proofs.fiber_product_bounds
import Proofs.lie_algebra_embedding_nilpotent
import Proofs.diophantine_approx_bound_4

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.T
open Matrix almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure almost_complex_lattice_automorphic.transfer_structure_congruence.def_family_of_subgroups augmented_filter_structure diophantine_approximation_bounds_7 diophantine_approximation_bounds_7.trivial_iteration_bounds
open fast_growing_bounds_algebraic (growth_param_conditions A fast_growing_structure vanishing_ideal_cone_geometry bounded_integral_element_bounded_integrality neighborhood_structure compatible_embedding_structure)
open fast_growing_bounds_algebraic.tower_exp_and_integral_bounds (denominator_monotone alpha_k_is_integer zero_bounded_tower_exp_and_integral_bounds)
open fast_growing_bounds_algebraic.K (iterated_ack_right_bound sc_from_ack_two ackermann_bound_index_leq_A1)
open matrix_quadratic_form_bounds (matrix_over)
open theta_series_lie_algebra (combine_integrals)
variable {g r Z Y : ℕ} {F : ℕ → ℕ}

theorem monotone_in_rank_bound {D : data_bundle_almost_complex_lattice_automorphic} (h : bounded_integral_element_bounded_integrality D Z) (l : Z ≤ Y) : bounded_integral_element_bounded_integrality D Y :=
  ⟨le_trans h.1 l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Nat.cast_le.2 l)⟩, fun i => denominator_monotone (h.2.2 i) l⟩
theorem integrality_monotone {B : augmented_filter_structure g} (h : basis_good_condition B Z) (l : Z ≤ Y) : basis_good_condition B Y :=
  ⟨monotone_in_rank_bound h.1 l, monotone_in_rank_bound h.2.1 l, monotone_in_rank_bound h.2.2.1 l, fun i j k => denominator_monotone (h.2.2.2 i j k) l⟩
theorem sum_equiv_forall_iff {n n' m : ℕ} {e : Fin n ⊕ Fin n' ≃ Fin m} {α : Type} {x x'} (Q : α → Prop) :
    (∀ i, Q (vec_concat e x x' i)) ↔ (∀ i, Q (x i)) ∧ ∀ i, Q (x' i) := e.surjective.forall.trans (Sum.forall.trans (by simp [sum_elim_inl_inr]))
theorem eval_as_dot_product {n : ℕ} (b : Fin n → matrix_over g ℤ) (a : vec_2 n ℂ) (p q) : threshold_count ℂ b a p q = ∑ i, a i * b i p q := by
  simp [rank_equals_kR, Matrix.sum_apply]
theorem coeff_integrality {B : augmented_filter_structure g} {b} (e : B.ρ = threshold_count ℚ b) (h : basis_good_condition B Z) (i p q) : vanishing_ideal_cone_geometry Z (b i p q : ℂ) := by
  have := fast_growing_bounds_algebraic.K.P.algebraic_element_preserved_forward (Rat.castHom ℂ) (h.2.2.2 i p q)
  rw [e, eval_single_eq_coeff] at this
  exact Rat.cast_intCast (α := ℂ) (b i p q) ▸ this
theorem existence_of_commuting_projection {D E : data_bundle_almost_complex_lattice_automorphic} (ε : Fin D.n → Fin E.n) (z : growth_param_conditions Z) (h : ∀ y ∈ E.X, (fun a => y (ε a)) ∈ D.X)
    (commutator_x : ∀ x y : vec_2 E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (ε a)) = ad D.L ℚ (fun a => x (ε a)) *ᵥ fun a => y (ε a)) :
    ∃ α, neighborhood_structure Z α ∧ compatible_embedding_structure E D α 0 ∧ ∀ y, map_to_real_x α *ᵥ y + 0 = fun a => y (ε a) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if ε a = k then 1 else 0 := ⟨of fun a k => _, fun _ _ => rfl⟩
  have k : ∀ y, α *ᵥ y = fun a => y (ε a) := fun y => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ y, map_to_real_x α *ᵥ y + 0 = fun a => y (ε a) := fun y => funext fun a => by
    simp [e, map_to_real_x, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have o : 1 ≤ Z := le_trans (by decide) z
  refine ⟨α, fun a j => ?_, ⟨fun x => ext_iff_mulVec.2 fun y => ?_, ⟨by simp [ad], ?_⟩, fun y u => k' y ▸ h y u⟩, k'⟩
  · rw [e]
    split_ifs
    exacts [Int.cast_one (R := ℚ) ▸ alpha_k_is_integer (by simpa using o) o, zero_bounded_tower_exp_and_integral_bounds o]
  · rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, commutator_x]
  · refine Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => ?_
    rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨(bounded_lattice_approximation.trivial_submodule_point_properties (mem_connectedComponentIn D.mem)).2.1, zero_mem _⟩ : D.minimal_sub_object 0 ≤ ⊥) u), mulVec_zero]

variable {B B' : augmented_filter_structure g} {B₂ : augmented_filter_structure (g + g)} {E₂ : data_bundle_almost_complex_lattice_automorphic} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n}
  {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n} {b : Fin B.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} {b' : Fin B'.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over g ℤ} {b₂ : Fin B₂.transfer_structure_transfer_structure_and_integral_closure.n → matrix_over (g + g) ℤ}
  {Λ : Matrix (Fin B₂.E.n) (Fin E₂.n) ℤ}
theorem lifting_condition_integrality_embedding_bounded.small (h : lifting_condition_integrality_embedding_bounded e e₂ b b' b₂ Λ) (ρ : B.ρ = threshold_count ℚ b) (ρ' : B'.ρ = threshold_count ℚ b') (ρ₂ : B₂.ρ = threshold_count ℚ b₂) (s : basis_good_condition B Z) (s' : basis_good_condition B' Z)
    (s₂ : basis_good_condition B₂ Z) (i k) : |Λ i k| ≤ A 5 Z := by
  have z := s.1.1
  have o : 1 ≤ Z := le_trans (by decide) z
  have l := fun j => diophantine_approximation_bounds_7.ackermann_level_ordering (Nat.zero_le j) Z
  obtain ⟨a, d, a', d', w⟩ := surj_onto_image (e₂ := e₂) (Pi.single k (1 : ℂ))
  have q : ∀ j, vanishing_ideal_cone_geometry Z (Pi.single (M := fun _ => ℂ) k 1 j) := fun j => by
    rw [Pi.single_apply]
    split_ifs
    exacts [Int.cast_one (R := ℂ) ▸ alpha_k_is_integer (by simpa using o) o, zero_bounded_tower_exp_and_integral_bounds o]
  rw [w, sum_equiv_forall_iff, sum_equiv_forall_iff, sum_equiv_forall_iff] at q
  obtain ⟨t, u, v⟩ := h.ex ℂ a d a' d'
  have : ∀ j, vanishing_ideal_cone_geometry (A 5 Z) (vec_concat B₂.e t (vec_concat e d d') j) := (sum_equiv_forall_iff _).2 ⟨fun j => tower_additivity 4 1 Z ▸ unique_solution_bound ((sc_from_ack_two z).f_preserves_bound 1) (s₂.2.1.2.1.1.trans (l 1))
    (b := fun p : _ × _ => fun i => b₂ i p.1 p.2) (t := fun p => threshold_count ℂ b₂ t p.1 p.2) (fun p i => denominator_monotone (coeff_integrality ρ₂ s₂ _ _ _) (l 1)) (fun p => by
      rw [v, block_diagonal_alg_hom_spec, reindex_apply, submatrix_apply]
      generalize (theta_series_lie_algebra.g_inverse_lipschitz g g).symm p.1 = p1
      generalize (theta_series_lie_algebra.g_inverse_lipschitz g g).symm p.2 = p2
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      exacts [(eval_as_dot_product b a p1 p2).symm.subst (dot_product z s.2.1.2.1.1 q.1.1 fun i => coeff_integrality ρ s i _ _), zero_bounded_tower_exp_and_integral_bounds (o.trans (l 1)),
        zero_bounded_tower_exp_and_integral_bounds (o.trans (l 1)), (eval_as_dot_product b' a' p1 p2).symm.subst (dot_product z s'.2.1.2.1.1 q.2.1 fun i => coeff_integrality ρ' s' i _ _)])
    (fun x => ⟨fun c => h.m₂.coord_injective (Matrix.ext fun p p' => (eval_as_dot_product _ _ _ _).trans (c (p, p'))), fun c p => c ▸ (eval_as_dot_product _ _ _ _).symm⟩) j,
    (sum_equiv_forall_iff _).2 ⟨fun j => denominator_monotone (q.1.2 j) (l 5), fun j => denominator_monotone (q.2.2 j) (l 5)⟩⟩
  rw [← u, ← w] at this
  simpa using ((fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation.bounded_complex_number_property_holds_root_norm_and_integrality _ _ (this i)).2.2.2.2.2.2 (Λ i k) (by simp)).2
theorem lifting_condition_integrality_embedding_bounded.existence_bounded_rank (h : lifting_condition_integrality_embedding_bounded e e₂ b b' b₂ Λ) (a₀ : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (to_onnf_abbrev : fast_growing_structure F) (gamma_existence_2 : fast_growing_bounds_algebraic.self_referential_property F) (s₂ : bounded_integral_element_bounded_integrality E₂ Z)
    (s : bounded_integral_element_bounded_integrality B₂.E Z) (hA : ∀ i j, |Λ i j| ≤ A 5 Z) {U N y} (o : E₂.compatible_tau_lie U y) (d : E₂.valuation_divisibility_property_bounded_integer_matrix_constructions U N) (n : N ≤ Z) :
    ∃ N' ≤ F^[5] Z, B₂.E.valuation_divisibility_property_bounded_integer_matrix_constructions (U.map (Λ.map Int.cast).mulVecLin) N' := by
  obtain ⟨a, la, ha⟩ := submatrix_2 B₂.E Z s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  obtain ⟨γ, hγ, q⟩ := (gamma_existence_2 E₂ Z s₂).1 y o.1
  have t := (((x.lv E₂ 3).1 γ).1 hγ).1
  have o' := (bounded_lattice_approximation.transpose_2 x.lv x.action_preserves_subspace_and_rank t o).1
  obtain ⟨v, boolean_component_weight⟩ := ((x.le_H_plus_one_times_pi E₂ _ _ o').2.1 N).1 (bounded_lattice_approximation.map_preserves_dependence t d)
  have sp : bounded_rational_submodule _ (F (F Z) * N ^ 2) := bounded_approximation_properties.computable_pred_nat_le_computable_function_closure_5 boolean_component_weight o' fun i => Submodule.subset_span ⟨(boolean_component_weight.2 _).1, _, rfl, fun j => by
    rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
    exact_mod_cast (gamma_existence_2 E₂ _ (monotone_in_rank_bound s₂ (F_strictly_exceeds_identity to_onnf_abbrev Z).le)).2.1 _ _ N v q o' boolean_component_weight j i⟩
  obtain ⟨N', nb, bounded_of_succ⟩ := (ha _ (E₂.n * (A 5 Z * (F (F Z) * N ^ 2))) (Submodule.map_le_iff_le_comap.2 (integral_lift_result.lift_equiv sp fun w u v =>
    Submodule.subset_span ⟨⟨_, u, rfl⟩, Λ *ᵥ w, (bounded_lattice_approximation.embedding_mul_vec _ _).symm, fun i => integral_lift_result.extract_witness_from_existential_bounded_field_degree_framework (hA i) v⟩))).1 _
    (h.prime_bound.top_divides_y0 (fun w => by rw [int_cast_q_to_r_commutes, h.commutator_x]) (h.scalar_multiple_in_eigenspace a₀.l o'.1) o')
  obtain ⟨η, i, j⟩ := h.gamma_in_level3_implies_L_property a₀.G.f.complexification_tensor_lift a₀.G.f.gram_det_bounds x.lv (inv_mem hγ)
  refine ⟨N', nb.trans ?_, ?_⟩
  · have l : Z ≤ F^[4] Z := iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (Nat.zero_le 4) Z
    have z : growth_param_conditions (F^[4] Z) := le_trans s.1 l
    have c := fun j (u : j ≤ 9 * 4) => (diophantine_approximation_bounds_7.ackermann_level_ordering u Z).trans (A_9i_le_iterated_F to_onnf_abbrev 4 Z)
    have : fast_growing_bounds_algebraic.K.sc_reaches_class (iterated_ack_right_bound z) E₂.n 0 := ⟨s₂.2.1.1.trans l⟩
    have : fast_growing_bounds_algebraic.K.sc_reaches_class (iterated_ack_right_bound z) N 0 := ⟨n.trans l⟩
    have : fast_growing_bounds_algebraic.K.sc_reaches_class (iterated_ack_right_bound z) a 0 := ⟨la.trans (c 30 (by omega))⟩
    have : fast_growing_bounds_algebraic.K.sc_reaches_class (iterated_ack_right_bound z) (A 5 Z) 0 := ⟨c 5 (by omega)⟩
    have : fast_growing_bounds_algebraic.K.sc_reaches_class (iterated_ack_right_bound z) (F (F Z)) 0 := ⟨iterate_F_monotone_diophantine_approximation_bounds_8 to_onnf_abbrev (m := 2) (by omega) Z⟩
    exact (ackermann_bound_index_leq_A1 z _).trans (((diophantine_approximation_bounds_7.ackermann_level_ordering (by omega) _).trans (to_onnf_abbrev.le _)).trans (iterate_F_succ_bound to_onnf_abbrev le_rfl))
  convert bounded_lattice_approximation.map_preserves_dependence i bounded_of_succ using 1
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  refine congrArg (Submodule.map · _) (LinearMap.ext fun w => ?_)
  simp only [LinearMap.comp_apply, mulVecLin_apply, j]
  rw [mulVec_mulVec w (int_vec_to_rat γ⁻¹), show int_vec_to_rat γ⁻¹ * int_vec_to_rat γ = 1 from (gl_int_to_matrix_R_inv γ).2, one_mulVec]
theorem existence_compatible_subspace_integrality_embedding_bounded (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (x : full_theorem_hypotheses) (submatrix_2 : fast_growing_bounds_algebraic.approximation_valuation_bounds.uniform_bound_statement_approximation_valuation_bounds_2) (to_onnf_abbrev : fast_growing_structure F) (gamma_existence_2 : fast_growing_bounds_algebraic.self_referential_property F) (p : is_product_embedding e) (p₂ : is_product_embedding e₂) (s : basis_good_condition B Z) (s' : basis_good_condition B' Z)
    (s₂ : basis_good_condition B₂ Z) (t : bounded_integral_element_bounded_integrality E₂ Z) (G : nat_le_mul_class E₂.n) : ∃ U : nat_le_mul_class B₂.E.n, (∀ N ≤ Z, ∀ y, E₂.compatible_tau_lie G y → E₂.valuation_divisibility_property_bounded_integer_matrix_constructions G N → ∃ N' ≤ F^[5] Z, B₂.E.valuation_divisibility_property_bounded_integer_matrix_constructions U N') ∧
      ∀ 𝔥 (x : B.P r) (x' : B'.P r), good_sequence_properties (B := B₂) (𝔥, U) (combine_integrals x.1 x'.1, probability_x e x.2 x'.2) ↔ paired_relation_structure B B' e₂ 𝔥 G x x' := by
  obtain ⟨b, ρ, m⟩ := good_config_implies_basis B.pi_single_one_degree_bound
  obtain ⟨b', ρ', m'⟩ := good_config_implies_basis B'.pi_single_one_degree_bound
  obtain ⟨b₂, ρ₂, m₂⟩ := good_config_implies_basis B₂.pi_single_one_degree_bound
  obtain ⟨Λ, h⟩ := lifting_exists p p₂ m m' m₂
  refine ⟨_, fun N n y o d => h.existence_bounded_rank a x submatrix_2 to_onnf_abbrev gamma_existence_2 t s₂.2.2.1 (h.small ρ ρ' ρ₂ s s' s₂) o d n, fun 𝔥 z z' => and_congr_right fun u => ?_⟩
  obtain ⟨m1, double_poly_map⟩ := (theta_series_lie_algebra.LT.block_matrix_bilinear.mem_set_block_diag_iff _ _).1 u.1
  refine and_congr ((maps_into_E_X B₂ u.1).trans ((p.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (maps_into_E_X B m1) (maps_into_E_X B' double_poly_map))).symm))
    (and_congr h.prime_bound.sub_2 ?_)
  rw [h.shifted_value a.l m1 double_poly_map, ← int_cast_q_to_r_commutes]
  exact h.prime_bound.lift_zero_mem

end automorphic_transfer_framework.T
