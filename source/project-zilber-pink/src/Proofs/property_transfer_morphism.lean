import Proofs.growth_function_iteration
import Proofs.lie_algebra_representation
import Proofs.bounded_equivalence_classes
import Proofs.ackermann_growth_bounds

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.integral_dependence_proof
open almost_complex_lattice_automorphic Matrix fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open fast_growing_bounds_algebraic.K (sc_from_growth sc_reaches_class algebraic_element bounded_equivalence_monotone count_in_set)
open almost_complex_lattice_automorphic.LT.M (structure_lt_m intertwining_data_cone_pullback_descent existence_of_structured_representation reduce_mod_n_eq_map rho_linear_decomposition)
variable {F G : Sc} {R n r : ℕ} {L : structure_alt_jac n} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem leaf_2 (g : fast_growing_structure F) {β : Type} [derivation_basis_structure ℂ β] {S : Unit × β → Prop} (b : growth_param_conditions R) (c : to_lex_ordering ℂ β ≤ R ∧ complex_invariance R S) {x} (hx : S ((), x)) :
    ∃ y, S ((), y) ∧ coordinate_integrality ℂ (F R) y :=
  have z : ∀ R, to_lex_ordering ℂ Unit ≤ R := fun _ => Fintype.card_empty.trans_le (Nat.zero_le _)
  let ⟨y, p, q⟩ := (K.holds_free_lattice_evaluation.main_K_tensor_ranking_instance Unit β R b (z _) c.1 _ c.2 () () x hx).1
  ⟨y, p, fun j => denominator_monotone (K.holds_free_lattice_evaluation.bounded_field_operations_property_holds.1 Unit β _ (gl_scaling_invariance.tower_one_lower_bound b) (z _) (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer c.1) () y (fun j => j.elim) q j) (gl_scaling_invariance.A_composition_law_bounded_growth_height_transcendence.le.trans (a_k_r_le_f_r_small_k (F := F) g R))⟩
section
set_option synthInstance.maxSize 99999
set_option synthInstance.maxHeartbeats 400000
theorem existence_of_matrix_satisfying_linear_and_compatibility_constraints (g : fast_growing_structure F) (s : bounded_by_s_class R L) (c : Fintype.card ι ≤ R) {e f : Fin r → vec_2 n ℂ} {X Y : Fin r → Matrix ι ι ℂ}
    (h : ∀ i, vector_weight_support R (e i) ∧ vector_weight_support R (f i)) (h' : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds R (X i) ∧ theta_function_properties_trace_identities_and_valuation_bounds R (Y i)) :
    to_lex_ordering ℂ (Fin n → Matrix ι ι ℂ) ≤ F^[30] R ∧ complex_invariance (F^[30] R) fun p : Unit × (Fin n → Matrix ι ι ℂ) =>
      (∀ i, ∑ k, e i k • p.2 k = X i ∧ ∑ k, f i k • p.2 k = Y i) ∧ (∀ x y : vec_2 n ℂ, ∑ k, (ad L ℂ x *ᵥ y) k • p.2 k =
        (∑ k, x k • p.2 k) * (∑ k, y k • p.2 k) - (∑ k, y k • p.2 k) * ∑ k, x k • p.2 k) ∧
      ∀ x : vec_2 n ℂ, (∀ i, ad L ℂ x *ᵥ e i = 0 ∧ ad L ℂ x *ᵥ f i = 0) → ∑ k, x k • p.2 k = 0 := by
  have b := s.1
  have := K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_growth g b
  have : sc_reaches_class (sc_from_growth g b) n 0 := ⟨s.2.1⟩
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ k, algebraic_element ℂ (sc_from_growth g b) ((L.c k).map (Int.cast : ℤ → ℂ)) 0 := fun k => ⟨fun y => alpha_k_is_integer (s.2.2 k y.1 y.2.1) (k_leq_R_bound b)⟩
  have : ∀ i, algebraic_element ℂ (sc_from_growth g b) (e i) 0 := fun i => ⟨fun y => (h i).1 y.1⟩
  have : ∀ i, algebraic_element ℂ (sc_from_growth g b) (f i) 0 := fun i => ⟨fun y => (h i).2 y.1⟩
  have : ∀ i, algebraic_element ℂ (sc_from_growth g b) (X i) 0 := fun i => ⟨fun y => (h' i).1 y.1 y.2.1⟩
  have : ∀ i, algebraic_element ℂ (sc_from_growth g b) (Y i) 0 := fun i => ⟨fun y => (h' i).2 y.1 y.2.1⟩
  unfold ad
  exact ⟨count_in_set (sc_from_growth g b) _ 30, bounded_equivalence_monotone (sc_from_growth g b) 30⟩
omit [DecidableEq ι] in
theorem existence_of_vector_satisfying_ratio_constraints (g : fast_growing_structure F) (b : growth_param_conditions R) (c : Fintype.card ι ≤ R) {a : Fin r → ℂ} (h : vector_weight_support R a) (o : ι) (T : ι → ι → Fin r → Prop) :
    to_lex_ordering ℂ (ι → ℂ) ≤ F^[30] R ∧ complex_invariance (F^[30] R) fun p : Unit × (ι → ℂ) => p.2 o = 1 ∧ ∀ m m' i, T m m' i → p.2 m' * a i = p.2 m := by
  have := K.holds_free_lattice_evaluation.K_satisfies_bounded_equivalence_instance.sc_from_growth g b
  have : sc_reaches_class (sc_from_growth g b) (Fintype.card ι) 0 := ⟨c⟩
  have : ∀ i, algebraic_element ℂ (sc_from_growth g b) (a i) 0 := fun i => ⟨fun _ => h i⟩
  exact ⟨count_in_set (sc_from_growth g b) _ 30, bounded_equivalence_monotone (sc_from_growth g b) 30⟩
end
theorem ad_scaling_real_extended (h : separable_property F G) (pj : bounded_by_power_of_scheme F) : abelian_range_decomposition G := fun D E r A P R s cm sp ad_orthogonality => by
  have g := h.1
  have sl := (property_iff.1 s).1
  obtain ⟨r1, c1, -⟩ := pj D R _ E r A ⊤ P sl (mem_connectedComponentIn D.mem) cm sp
  obtain ⟨t, o, matrix_entry_bound_conjTranspose, Q, val, z, hh⟩ := existence_of_structured_representation P D.mem cm ad_orthogonality
  have c : Fintype.card t ≤ F R := (Fintype.card_coe t).trans_le (matrix_entry_bound_conjTranspose.trans ((gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (j := 0) s.1 (k_leq_R_bound s.1) (r1.trans sl.2.1)).trans (a_k_r_le_f_r_small_k (F := F) g R)))
  have em : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds (F R) (intertwining_data_cone_pullback_descent t i) := fun i p q => by
    rw [intertwining_data_cone_pullback_descent, of_apply]; split_ifs; exacts [limit_coordinate_one (f_preserves_bound (F := F) g s.1), zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (f_preserves_bound (F := F) g s.1))]
  obtain ⟨X, ⟨x1, c0_prime_bound, n0_times_c0_cubed_bound⟩, delta_le_v0_times_two_pow_T⟩ := leaf_2 g (iterate_preserves_bound g s.1 31) (existence_of_matrix_satisfying_linear_and_compatibility_constraints g (sl.mono (r_le_f_r (F := F) g R)) c (Y := fun i => (intertwining_data_cone_pullback_descent t i)ᵀ) (sp.mono (r_le_f_r (F := F) g R)).2
    fun i => ⟨em i, fun p q => em i q p⟩) (x := fun k => Q.ρ (Pi.single k 1)) (by
      simp only [← rho_linear_decomposition Q.ρ]; exact ⟨val, Q.lie, z⟩)
  obtain ⟨y, one_le_y_x, y2⟩ := leaf_2 g (iterate_preserves_bound g s.1 32) (existence_of_vector_satisfying_ratio_constraints g (iterate_preserves_bound g s.1 2) (c.trans (r_le_f_r (F := F) g _)) (a := fun i => -P.c i)
    (fun i => height_neg_basis_existence_decomposition (F := F) g (f_preserves_bound (F := F) g s.1) (c1 i)) ⟨0, o⟩ fun m m' i => m'.1 = m.1 + Pi.single i 1) ((hh _).2 rfl)
  have u : ∀ k, F (F^[k] R) = F^[k + 1] R := fun k => (Function.iterate_succ_apply' F k R).symm
  refine ⟨t, ⟨0, o⟩, Q, c.trans (h.iterate_le_g_r R 1), fun m => (hh y).1 one_le_y_x ▸ denominator_monotone (y2 (m, ())) ((u 32).trans_le (h.iterate_le_g_r R 33)), fun k p q => ?_⟩
  rw [← reduce_mod_n_eq_map P D.mem cm (ρ := Fintype.linearCombination ℂ X) c0_prime_bound Q.lie (fun i => ⟨(x1 i).1.trans (val i).1.symm,
    (x1 i).2.trans (val i).2.symm⟩) (fun x a => (n0_times_c0_cubed_bound x a).trans (z x a).symm), Fintype.linearCombination_apply_single, one_smul]
  exact denominator_monotone (delta_le_v0_times_two_pow_T (k, p, q, ())) ((u 31).trans_le (h.iterate_le_g_r R 32))

end fast_growing_bounds_algebraic.basis_existence_decomposition.integral_dependence_proof
