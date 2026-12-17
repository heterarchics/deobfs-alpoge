import Proofs.galois_fixed_field
import Proofs.int_to_rat_matrix_map
import Proofs.torsion_modular_forms
import Proofs.special_element_closure

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.smoothness_elimination_density.triangular_group_structure
open Matrix MvPolynomial Module almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.transfer_structure_congruence almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P almost_complex_lattice_automorphic.matrix_determinant_diophantine_approximation.modular_forms_units_bounds
open almost_complex_lattice_automorphic.transcendence_flatness_framework.P (iff_is_algebraic)
open matrix_quadratic_form_bounds (valid_params_probabilistic_independence_bounds)
open matrix_quadratic_form_bounds.F (algebraic_closure_Q_in_C filtered_module_data)
open W (integrality_conditions_main apply_group_element_at_index embedding_data_automorphic_transfer_framework definable_by_bounded_degree_polynomials cross_domain_galois_bound)
variable {D D' : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {C' : D'.galois_descent_data_approximation_admissibility} {M M' r r' q L : ℕ} {z : vec_2 D.n ℝ → Fin r → ℂ} {z' : vec_2 D'.n ℝ → Fin r' → ℂ}
  {σ : ℂ ≃+* ℂ} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {α' : Matrix (Fin D.n) (Fin D'.n) ℚ}

variable (C M z) in
structure Eqv : Prop where
  pos : 0 < M ∧ 3 ∣ M
  ne : ∀ y ∈ D.X, z y ≠ 0
  sep : ∀ y ∈ D.X, ∀ y' ∈ D.X, valid_params_probabilistic_independence_bounds (z y) (z y') → ∃ γ ∈ D.tag_of M, y' = multiplicative_action_instance γ y
  eqv : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ algebraic_closure_Q_in_C, σ a = a) → ∀ y y', filtered_module_data D.X (C.θ M) σ y y' → valid_params_probabilistic_independence_bounds (fun i => σ (z y i)) (z y')
theorem zeta_fixed_by_galois (s : ∀ a ∈ algebraic_closure_Q_in_C, σ a = a) (p : 0 < M) (d : 3 ∣ M) : σ (C.ζ M) = C.ζ M := s _ (iff_is_algebraic.2 (C.base M p d).2)
theorem iterated_power_tower_bounded_height_finiteness {κ : Type} [Fintype κ] {u u' : κ → ℂ} (h : valid_params_probabilistic_independence_bounds (fun i => σ (u i)) u') : ∃ t : ℂ, t ≠ 0 ∧ ∀ n (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n → eval u' Q = t ^ n * σ (eval u (map σ.symm.toRingHom Q)) := by
  obtain ⟨t, t0, rfl⟩ := h
  refine ⟨t, t0, fun n Q h => (solution_constraints.hom_preserves_smul h _ _).trans (congrArg _ (RingHom.congr_fun (MvPolynomial.ringHom_ext (f := eval fun i => σ (u i))
    (g := σ.toRingHom.comp ((eval u).comp (map σ.symm.toRingHom))) (fun a => by simp) fun i => by simp) Q))⟩
theorem equiv_from_data (commutator_x : m_def_5) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) {w Δ : ℕ} (E : embedding_data_automorphic_transfer_framework D M w z Δ) (Z : definable_by_bounded_degree_polynomials D M w (C.θ M) z) : Eqv C M z := by
  obtain ⟨-, p, d, -⟩ := E.pos
  obtain ⟨c, -⟩ := matrix_entry_bound_conjTranspose D
  obtain ⟨⟨β, hβ⟩, -⟩ := commutator_x D
  have integer_matrix_norm_bound : ∀ y ∈ D.X, z y ≠ 0 := fun y hy n => let ⟨J, left_kernel_of_one_minus_eps⟩ := E.derivative_injectivity β hβ y hy
    left_kernel_of_one_minus_eps (det_eq_zero_of_column_eq_zero 0 fun j => congrFun n (J j))
  refine ⟨⟨p, d⟩, integer_matrix_norm_bound, E.sep, fun σ s y y' h => ?_⟩
  obtain ⟨-, -, e, P, p1, ⟨x₀, x0, a, n0⟩, p2⟩ := Z
  obtain ⟨k, kappa_injective, wt⟩ := (C.base M p d).1.full
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero kappa_injective.ne'
  choose R r1 r2 using fun i j => (wt w _).1 ((by ring : w + w * k = (k + 1) * w) ▸ bounded_fn_mul (E.theta_specialization i) (power_of_bounded_function_q_submodule_and_formal_series (E.theta_specialization j) k))
  have scale_integer_matrix : ∀ {n} {Q : MvPolynomial _ ℂ}, Q.IsHomogeneous n → D.symplectic_change_of_basis M ((k + 1) * n) fun x => eval (C.θ M x) Q :=
    fun h => (wt _ _).2 ⟨_, h, fun _ _ => rfl⟩
  have pf : ∀ i, map σ.symm.toRingHom (P i) = P i := fun i => MvPolynomial.ext _ _ fun μ =>
    (coeff_map _ _ _).trans (σ.symm_apply_eq.2 (s _ (iff_is_algebraic.2 ((p1 i).2 μ))).symm)
  obtain ⟨j, n⟩ := Function.ne_iff.1 (integer_matrix_norm_bound y' h.2.1)
  refine rel_from_commuting_products (fun o => integer_matrix_norm_bound y h.1 (_root_.funext fun i => σ.map_eq_zero_iff.1 (congrFun o i))) (integer_matrix_norm_bound y' h.2.1) fun i l => ?_
  have key := congrArg σ (minimal_primes_degree_bound c (bounded_fn_mul (E.theta_specialization i) (scale_integer_matrix ((r1 l j).map σ.symm.toRingHom))).1.1
    (bounded_fn_mul (E.theta_specialization l) (scale_integer_matrix ((r1 i j).map σ.symm.toRingHom))).1.1 (scale_integer_matrix (p1 a).1).1.1 (fun x hx => mul_eq_mul_right_iff.2
      (or_iff_not_imp_right.2 fun n1 => ?_)) ⟨x₀, x0, n0⟩ y h.1)
  · obtain ⟨t, t0, ht⟩ := iterated_power_tower_bounded_height_finiteness h.2.2
    have a1 := (r2 l j y' h.2.1).trans (ht _ _ (r1 l j))
    have a2 := (r2 i j y' h.2.1).trans (ht _ _ (r1 i j))
    rw [map_mul, map_mul] at key
    exact mul_right_cancel₀ (pow_ne_zero k n) (by linear_combination σ (z y i) * a1 - σ (z y l) * a2 + t ^ w * key)
  obtain ⟨e1, e2⟩ := C.ex M σ p d (zeta_fixed_by_galois s p d)
  obtain ⟨x', u, m, g⟩ := e1 x hx
  obtain ⟨-, hx', h'⟩ := e2 _ _ _ m g
  obtain ⟨t, t0, ht⟩ := iterated_power_tower_bounded_height_finiteness h'
  obtain ⟨v, boolean_component_weight⟩ := p2 x hx
  obtain ⟨v', hv'⟩ := p2 x' hx'
  have b : ∀ i, v' * z x' i = t ^ e * (σ v * σ (z x i)) := fun i => (congrFun hv' i).symm.trans ((ht _ _ (p1 i).1).trans (by
    rw [pf, ← map_mul]; exact congrArg (fun o => t ^ e * σ o) (congrFun boolean_component_weight i)))
  have v0 : σ v ≠ 0 := σ.map_ne_zero_iff.2 (left_ne_zero_of_mul ((congrFun boolean_component_weight a).symm.trans_ne n1))
  have a1 := (r2 l j x' hx').trans (ht _ _ (r1 l j))
  have a2 := (r2 i j x' hx').trans (ht _ _ (r1 i j))
  have a3 : σ (z x i) * z x' l = σ (z x l) * z x' i := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero e t0) v0) (by
    linear_combination z x' i * b l - z x' l * b i)
  refine σ.injective (mul_left_cancel₀ (pow_ne_zero w t0) ?_)
  rw [map_mul, map_mul]
  linear_combination σ (z x l) * a2 - σ (z x i) * a1 + z x' j ^ k * a3

variable (fn : homomorphism_compatibility) (b : integral_inverse_pair D D' α α' q) (E : Eqv C M z) (E' : Eqv C' M' z') (h_zero_smul : 0 < L) (d : M ∣ L) (d' : q * M' ∣ L)
include fn b E E' h_zero_smul d d'
theorem both (s : ∀ a ∈ algebraic_closure_Q_in_C, σ a = a) {y y' u} (m : C.is_Galois_equivariant_pair σ y y' u) (g : congruent_mod_n L (u L) 1) :
    valid_params_probabilistic_independence_bounds (fun i => σ (z y i)) (z y') ∧ valid_params_probabilistic_independence_bounds (fun i => σ (z' (integrality_conditions_main α y) i)) (z' (integrality_conditions_main α y')) :=
  ⟨E.eqv σ s _ _ ((C.ex M σ E.pos.1 E.pos.2 (zeta_fixed_by_galois s E.pos.1 E.pos.2)).2 _ _ _ m
    (relation_M_transitive ((C.wf _ _ _ _ m).2.2.2.1 M L h_zero_smul d) (approx_cong_of_dvd d g))),
      E'.eqv σ s _ _ (move fn b C' E'.pos.1 E'.pos.2 h_zero_smul d' (zeta_fixed_by_galois s E'.pos.1 E'.pos.2) m g)⟩
theorem exists_galois_intermediate_field (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (c2 : F.main_rank_bound) {y} (hy : y ∈ D.X) : ∃ K : IntermediateField (apply_group_element_at_index (z y)) ℂ, FiniteDimensional (apply_group_element_at_index (z y)) K ∧
    IsGalois (apply_group_element_at_index (z y)) K ∧ finrank (apply_group_element_at_index (z y)) K ∣ Nat.card (sq_matrix D.n (ZMod L))ˣ ∧ apply_group_element_at_index (z' (integrality_conditions_main α y)) ≤ K.toSubfield := by
  have : NeZero L := ⟨h_zero_smul.ne'⟩
  have := (nat_exp_growth_bound D.n (L := L)).1
  have d3 := E.pos.2.trans d
  have s : ∀ σ : ℂ ≃ₐ[apply_group_element_at_index (z y)] ℂ, ∀ a ∈ algebraic_closure_Q_in_C, σ.toRingEquiv a = a := fun σ a h => σ.commutes ⟨a, (le_sup_left : algebraic_closure_Q_in_C ≤ apply_group_element_at_index (z y)) h⟩
  have ex : ∀ σ : ℂ ≃ₐ[apply_group_element_at_index (z y)] ℂ, ∃ v, C.is_Galois_equivariant_pair σ.toRingEquiv y y v := fun σ => by
    obtain ⟨y', u, m, g⟩ := (C.ex L _ h_zero_smul d3 (zeta_fixed_by_galois (s σ) h_zero_smul d3)).1 y hy
    obtain ⟨t, -, ht⟩ := (both fn b E E' h_zero_smul d d' (s σ) m g).1
    obtain ⟨j, n⟩ := Function.ne_iff.1 (E.ne y hy)
    have hy' := (C.wf _ _ _ _ m).2.1
    have k : ∀ i, z y' i = t * (z y i / z y j * σ (z y j)) := fun i => (congrFun ht i).trans (congrArg (t * ·) (by
      rw [← show σ (z y i / z y j) = z y i / z y j from σ.commutes ⟨_, (le_sup_right : _ ≤ apply_group_element_at_index (z y))
        (Subfield.subset_closure ⟨(i, j), rfl⟩)⟩, ← map_mul, div_mul_cancel₀ _ n]
      rfl))
    obtain ⟨γ, g1, rfl⟩ := E.sep y hy y' hy' (rel_from_commuting_products (E.ne y hy) (E.ne y' hy') fun i l => by rw [k i, k l]; ring)
    have := ((zero_ring_subsingleton D (transfer_from_class C) _ _ _ _ m).2.2.1 γ⁻¹ (inv_mem (set_antitone_in_M E.pos.2 g1))).1
    rw [action_inv_right] at this
    exact ⟨_, this⟩
  choose v boolean_component_weight using ex
  have un : ∀ {σ u u'}, C.is_Galois_equivariant_pair σ y y u → C.is_Galois_equivariant_pair σ y y u' → congruent_mod_n L (u' L) (u L) := fun {σ u u'} m m' => by
    obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := (transfer_from_class C).map_submodule_by_linear m (one_mem _) (by rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one]; exact m')
    obtain rfl := galois_descent_framework.special_element_closure_congruence.of_card_le_r c2 bound_iterated hy k_leq_R_bound.symm
    simpa only [Units.val_one, mul_one, one_mul] using card_le_two_pow_T L h_zero_smul
  let f : (ℂ ≃ₐ[apply_group_element_at_index (z y)] ℂ) →* sq_matrix D.n (ZMod L) := ⟨⟨fun σ => (Int.castRingHom (ZMod L)).mapMatrix (v σ L), by
    have m := (transfer_from_class C).one' hy (one_mem _)
    rw [matrix_entrywise_analytic_complex_structure_analytic_matrices.P.gl_rep_one] at m
    exact (congruent_mod_n_iff_zmod_eq.1 (un m (boolean_component_weight 1))).trans (map_one _)⟩, fun σ τ => (congruent_mod_n_iff_zmod_eq.1 (un (C.mul _ _ _ _ _ _ _ (boolean_component_weight τ) (boolean_component_weight σ)) (boolean_component_weight (σ * τ)))).trans (map_mul _ _ _)⟩
  obtain ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, pair_four_eq_neg_2⟩ := galois_finite_quotient_fixed_field a2 (finite_indexed_image_countable (z y)) f.toHomUnits
  refine ⟨K, matrix_right_inverse, matrix_left_inverse, unit_shift_lemma, sup_le (fun a h => pair_four_eq_neg_2 a fun σ _ => s σ a h) (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p =>
    pair_four_eq_neg_2 _ fun σ o => ?_))⟩
  obtain ⟨t, t0, ht⟩ := (both fn b E E' h_zero_smul d d' (s σ) (boolean_component_weight σ) (congruent_mod_n_iff_zmod_eq.2 ((congrArg Units.val o).trans (map_one _).symm))).2
  exact (map_div₀ σ _ _).trans ((mul_div_mul_left _ _ t0).symm.trans (congrArg₂ (· / ·) (congrFun ht p.1) (congrFun ht p.2)).symm)

omit fn b E E' h_zero_smul d d' in
theorem proportional_entries_from (a2 : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (dq : matrix_quadratic_form_bounds.number_theoretic_transfer.galois_descent_criterion_number_theoretic_transfer) (c2 : F.main_rank_bound) (matrix_entry_bound_conjTranspose : group_action_analytic_solution.domain_topology_conditions) : goal_d := fun commutator_x _ _ fn _ S D D' r r' M M' w w' z z' Δ N triangular_action_conditions E E' Z Z' => by
  replace E := equiv_from_data commutator_x matrix_entry_bound_conjTranspose E Z
  replace E' := equiv_from_data commutator_x matrix_entry_bound_conjTranspose E' Z'
  have kappa_injective : ∀ D : data_bundle_almost_complex_lattice_automorphic, 0 < (transpose_relation D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (M_nonsingular (R := ℚ) D.mem)))
  have h_zero_smul := mul_pos (mul_pos (mul_pos (mul_pos (pow_pos triangular_action_conditions 2) (kappa_injective D)) (kappa_injective D')) E.pos.1) E'.pos.1
  obtain ⟨L, hL⟩ : ∃ L, L = N ^ 2 * (transpose_relation D.L ℤ).det.natAbs * (transpose_relation D'.L ℤ).det.natAbs * M * M' := ⟨_, rfl⟩
  have d1 : N ^ 2 * (transpose_relation D'.L ℤ).det.natAbs * M ∣ L := ⟨(transpose_relation D.L ℤ).det.natAbs * M', by rw [hL]; ring⟩
  have d2 : N ^ 2 * (transpose_relation D'.L ℤ).det.natAbs * M' ∣ L := ⟨(transpose_relation D.L ℤ).det.natAbs * M, by rw [hL]; ring⟩
  have d3 := (dvd_mul_left _ _).trans d1
  have D4_vec_mul_injective := (dvd_mul_left _ _).trans d2
  have complex_sum_bounded_by := E.pos.2.trans d3
  rw [← hL] at h_zero_smul ⊢
  have : NeZero L := ⟨h_zero_smul.ne'⟩
  have := (nat_exp_growth_bound D.n (L := L)).1
  refine ⟨_, Nat.card_pos, (nat_exp_growth_bound D.n).2, fun α I bounded_of_succ => ?_⟩
  obtain ⟨α', b⟩ := exists_integral_inverse I bounded_of_succ
  have matrix_conjugate : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ algebraic_closure_Q_in_C, σ a = a) → ∀ y ∈ D'.X, ∃ y' ∈ D'.X, ∃ t : ℂ, t ≠ 0 ∧ ∀ i j,
      z (integrality_conditions_main α y') i * z' y' j = t * σ (z (integrality_conditions_main α y) i * z' y j) := fun σ s y hy => by
    obtain ⟨y', u, m, g⟩ := ((S.C D').ex L σ h_zero_smul complex_sum_bounded_by (zeta_fixed_by_galois s h_zero_smul complex_sum_bounded_by)).1 y hy
    obtain ⟨⟨t, t0, ht⟩, t', t1, ht'⟩ := both fn b E' E h_zero_smul D4_vec_mul_injective d1 s m g
    exact ⟨y', ((S.C D').wf _ _ _ _ m).2.1, t' * t, mul_ne_zero t1 t0, fun i j => by rw [ht, ht', map_mul, mul_mul_mul_comm t']; rfl⟩
  refine ⟨⟨dq _ _ _ _ algebraic_closure_Q_in_C algebraic_closure_is_countable.to_subtype fun σ s y hy => ?_, fun y hy _ => ?_⟩, dq _ _ _ _ algebraic_closure_Q_in_C algebraic_closure_is_countable.to_subtype fun σ s y hy => ?_,
    fun y hy _ => ?_⟩
  · obtain ⟨y', h, t, t0, ht⟩ := matrix_conjugate σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => ht p.1 p.2⟩
  · rw [congrArg (fun n => Nat.card (sq_matrix n (ZMod L))ˣ) I.2.1.symm]
    exact exists_galois_intermediate_field fn b E' E h_zero_smul D4_vec_mul_injective d1 a2 c2 hy
  · obtain ⟨y', h, t, t0, ht⟩ := matrix_conjugate σ s y hy
    exact ⟨y', hy, h, t, t0, _root_.funext fun p => (mul_comm _ _).trans ((ht p.2 p.1).trans (congrArg (fun o => t * σ o) (mul_comm _ _)))⟩
  · have := exists_galois_intermediate_field fn b.symm E E' h_zero_smul d3 d2 a2 c2 (y := integrality_conditions_main α y) (b.hom.1.2 y hy)
    rw [← matrix_product_composition_filtered_ring_approximation, b.inv.2, identity_matrix_action_padic_centralizer_bound] at this
    exact this

end almost_complex_lattice_automorphic.smoothness_elimination_density.triangular_group_structure
