import Proofs.growth_function_iteration
import Proofs.pseudoinverse_valuation_extension
import Proofs.orthogonality_rational_span

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.basis_existence_decomposition.matrix_eigenvalue_lattice
open almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.matrix_degree_bounded.galois_span_eigenvectors Matrix Submodule Set fast_growing_bounds_algebraic.tower_exp_and_integral_bounds
open almost_complex_lattice_automorphic.LT.A (le_pow_base_bound)
open fast_growing_bounds_algebraic.K.holds_free_lattice_evaluation (bounded_complex_number_property_holds_root_norm_and_integrality pair_action_identity property_implies_bounded_rational_solution_existence K_satisfies_bounded_equivalence_instance)
open fast_growing_bounds_algebraic.K (sc_from_ack_two sc_reaches_class algebraic_element predicate_approximation_truncation count_in_set infl_bound_via_A)
variable {F G : Sc} {R n m : ℕ} {U V : nat_le_mul_class n}

theorem denominator_clearing_preserved {x : vec_2 n ℚ} (h : vector_weight_support R x) : vector_weight_support R (le_pow_base_bound x) := fun i => algebraic_element_preserved_forward (Rat.castHom ℂ) (h i)
theorem bounded_factorial_instance {q : ℚ} (h : vanishing_ideal_cone_geometry R q) : ∃ a : ℤ, R.factorial * q = a ∧ |a| ≤ (R.factorial * R : ℕ) :=
  factorial_clears_denominator_bound_orthogonality_diophantine_approximation ((bounded_complex_number_property_holds_root_norm_and_integrality R q (algebraic_element_preserved_forward (Rat.castHom ℂ) h)).2.2.2.2.2.2 q rfl)
theorem toc (h : bounded_sum_inductive R U) : cons_bit U ≤ span ℂ {x ∈ cons_bit U | vector_weight_support R x} :=
  (rational_span_lifts_to_complex h).trans (span_mono (by rintro _ ⟨x, p, rfl⟩; exact ⟨mem_span_iff_x.2 p.1, denominator_clearing_preserved p.2⟩))
theorem bounded_approximation_property_orthogonality_diophantine_approximation (h : bounded_sum_inductive R U) : transfer_structure_congruence.bounded_rational_submodule U (R.factorial * R) := rational_span_integer_bounded_implies_diophantine_approx h R.factorial_pos fun _ p i => bounded_factorial_instance (p i)
section
variable (g : fast_growing_structure F) (b : growth_param_conditions R)
include g b
theorem factorial_le_f : R.factorial ≤ F R := (count_in_set (sc_from_ack_two b) _ 9).trans (g.le R)
theorem factorial_R_le_F_R : R.factorial * R ≤ F R := (count_in_set (sc_from_ack_two b) _ 9).trans (g.le R)
theorem l_fixes_vector_c : R * (R.factorial * R) ≤ F R := (count_in_set (sc_from_ack_two b) _ 9).trans (g.le R)
variable (l : n ≤ R)
include l
theorem complex_nullspace_is {T : Set (vec_2 n ℂ)} (t : ∀ l ∈ T, vector_weight_support R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ le_pow_base_bound x = 0) : bounded_sum_inductive (F R) U := by
  refine (ring_hom_common_zero fun x p i => (property_implies_bounded_rational_solution_existence (Fin n) R T b ((Fintype.card_fin n).trans_le l) fun l p => rank_condition_equiv.2 (t l p)).1 x ((h x).1 p) i).trans
    (span_mono fun x p => ⟨(h x).2 p.1, fun i => denominator_monotone ?_ (a_k_r_le_f_r_small_k g R (k := 1))⟩)
  obtain ⟨u, v⟩ := p.2 i
  rw [← Rat.coe_int_num_of_den_eq_one u] at v ⊢
  exact alpha_k_is_integer (by exact_mod_cast v) ((k_leq_R_bound b).trans (bound_A_monotone 1 R))
theorem rational_nullspace_is {T : Set (vec_2 n ℚ)} (t : ∀ l ∈ T, vector_weight_support R l) (h : ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ x = 0) : bounded_sum_inductive (F R) U :=
  complex_nullspace_is g b l (T := le_pow_base_bound '' T) (forall_mem_image.2 fun l p => denominator_clearing_preserved (t l p)) fun x => by
    simp only [h, forall_mem_image, dot_product_coe_rational, Rat.cast_eq_zero]
theorem predicate_monotone_in_radius_v2 (h : cons_bit U ≤ span ℂ {x ∈ cons_bit U | vector_weight_support R x}) : ∃ T : Set (vec_2 n ℂ), (∀ l ∈ T, vector_weight_support (F R) l) ∧ ∀ x, x ∈ U ↔ ∀ l ∈ T, l ⬝ᵥ le_pow_base_bound x = 0 := by
  have := ((linear_combination_of_evaluations g.le R (Fin n) {x ∈ cons_bit U | vector_weight_support R x} (of fun x => x.1) 0 ⊤ b ((Fintype.card_fin n).trans_le l) (fun x => x.2.2)
    fun _ => zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound b)).1 fun _ => ⟨trivial, fun _ => trivial⟩).1
  refine ⟨_, ?_, dual_annihilator_of_submodule (fun _ => And.left) h ?_ fun l p => this l (funext fun s => p s.1 s.2)⟩
  exacts [fun _ p => p.2.1, fun l p s q => congrFun p.1 ⟨s, q⟩]
theorem span_condition_gives_FF (h : cons_bit U ≤ span ℂ {x ∈ cons_bit U | vector_weight_support R x}) : bounded_sum_inductive (F (F R)) U :=
  let ⟨_, t, k⟩ := predicate_monotone_in_radius_v2 g b l h; complex_nullspace_is g (f_preserves_bound g b) (l.trans (r_le_f_r g R)) t k
theorem good_map_inter (h : bounded_sum_inductive R U) (h' : bounded_sum_inductive R V) : bounded_sum_inductive (F (F R)) (U ⊓ V) :=
  let ⟨T, t, k⟩ := predicate_monotone_in_radius_v2 g b l (toc h); let ⟨T', t', k'⟩ := predicate_monotone_in_radius_v2 g b l (toc h')
  complex_nullspace_is g (f_preserves_bound g b) (l.trans (r_le_f_r g R)) (T := T ∪ T') (fun l p => p.elim (t l) (t' l)) fun x => by rw [mem_inf, k, k', forall_mem_union]
variable {C : Fin n → Matrix (Fin n) (Fin n) ℂ} (c : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds R (C i))
include c
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem cube_eq_neg_self_implies {a} (h : {a | a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a}.Countable)
    (p : a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a) : theta_function_properties_trace_identities_and_valuation_bounds (F^[5] R) a := by
  have := fast_growing_bounds_algebraic.K.bounded_equivalence_extension.sc_from_ack_two K_satisfies_bounded_equivalence_instance b
  have : sc_reaches_class (sc_from_ack_two b) n 0 := ⟨l⟩
  have : algebraic_element ℂ (sc_from_ack_two b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have d : complex_invariance (A 40 R) fun a : Matrix (Fin n) (Fin n) ℂ => a ^ 3 = -a ∧ ∀ x : Fin n → ℂ, a * ∑ i, x i • C i = (∑ i, x i • C i) * a := predicate_approximation_truncation (sc_from_ack_two b) 40
  exact fun i j => denominator_monotone (kernel_sub.finsupp_of_tuple (b.trans (bound_A_monotone 40 R)) (count_in_set (sc_from_ack_two b) _ 40) d h p (i, j, ())) ((A_composition_law_bounded_growth_height_transcendence 3 40 R).le.trans (infl_bound_via_A g (by omega) R))
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem span_element_cubic_implies (l' : m ≤ R) {u : Fin m → Fin n → ℂ} (k : ∀ i, vector_weight_support R (u i)) {x}
    (h : {x : Fin n → ℂ | (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i}.Countable)
    (p : (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i) : vector_weight_support (F^[5] R) x := by
  have := fast_growing_bounds_algebraic.K.bounded_equivalence_extension.sc_from_ack_two K_satisfies_bounded_equivalence_instance b
  have : sc_reaches_class (sc_from_ack_two b) n 0 := ⟨l⟩
  have : sc_reaches_class (sc_from_ack_two b) m 0 := ⟨l'⟩
  have : algebraic_element ℂ (sc_from_ack_two b) C 0 := ⟨fun y => c y.1 y.2.1 y.2.2.1⟩
  have : algebraic_element ℂ (sc_from_ack_two b) u 0 := ⟨fun y => k y.1 y.2.1⟩
  have d : complex_invariance (A 40 R) fun x : Fin n → ℂ => (∃ s : Fin m → ℂ, ∑ k, s k • u k = x) ∧ (∑ i, x i • C i) ^ 3 = -∑ i, x i • C i := predicate_approximation_truncation (sc_from_ack_two b) 40
  exact fun i => denominator_monotone (kernel_sub.finsupp_of_tuple (b.trans (bound_A_monotone 40 R)) (count_in_set (sc_from_ack_two b) _ 40) d h p (i, ())) ((A_composition_law_bounded_growth_height_transcendence 3 40 R).le.trans (infl_bound_via_A g (by omega) R))
end
section
variable {D : data_bundle_almost_complex_lattice_automorphic} {U : nat_le_mul_class D.n} (g : fast_growing_structure F) (s : bounded_by_s_class R D.L)
include s
theorem D_L_c_i_maps_to {K : Type} [CommRing K] (i) : theta_function_properties_trace_identities_and_valuation_bounds R ((D.L.c i).map (Int.cast : ℤ → K)) := fun j k => alpha_k_is_integer (s.2.2 i j k) (k_leq_R_bound s.1)
include g
theorem D_L_K_is_FF {K : Type} [CommRing K] : theta_function_properties_trace_identities_and_valuation_bounds (F (F R)) (transpose_relation D.L K) := fun i j => algebraic_element_preserved_forward (Int.castRingHom K)
  (height_finset_sum_basis_existence_decomposition g (f_preserves_bound g s.1) (((Finset.card_fin _).trans_le s.2.1).trans (r_le_f_r g R)) fun k _ =>
    strong_pred_mul_left g s.1 ((Fintype.card_fin _).trans_le s.2.1) (D_L_c_i_maps_to (K := ℤ) s i) (D_L_c_i_maps_to s j) k k)
theorem invariant_subspace_under_lie_action (h : ∀ x, ∀ z ∈ U, ad D.L ℚ x *ᵥ z ∈ U) : bounded_sum_inductive (F^[7] R) U := by
  obtain ⟨a, p, q, r⟩ := witt_ideal h
  have := cube_eq_neg_self_implies g s.1 s.2.1 (D_L_c_i_maps_to s) (main_parametrized_luftig D) p
  exact span_condition_gives_FF g (iterate_preserves_bound g s.1 5) (s.2.1.trans (up g R 0 5)) (r.trans (span_mono (forall_mem_range.2 fun j => ⟨q j, (this · j)⟩)))
theorem D_good_y_is_FF {y} (h : D.matrix_entrywise_bounded_analytic y) (k : vector_weight_support R y) : bounded_sum_inductive (F (F R)) (D.minimal_sub_object y) := by
  obtain ⟨W, p, q⟩ := dual_space_orthogonal_complement_equivalence h
  have w : bounded_sum_inductive (F R) W := complex_nullspace_is g s.1 s.2.1 (T := {unit_conjugate y}) (forall_eq.2 fun i => algebraic_element_preserved_forward Complex.ofRealHom (k i)) fun l => (p l).trans (by simp)
  exact rational_nullspace_is g (f_preserves_bound g s.1) (s.2.1.trans (r_le_f_r g R)) (T := {x ∈ W | vector_weight_support (F R) x}) (fun _ => And.right) fun x =>
    (q x).trans ⟨fun a l c => a l c.1, fun a l c => multidim_character_sum a (w c)⟩
variable (h : bounded_sum_inductive R U)
include h
theorem ad_cubic_in_U_implies_F5 (c : U ≤ D.exists_commute U) {x} (p : x ∈ cons_bit U) (q : ad D.L ℂ x ^ 3 = -ad D.L ℂ x) : vector_weight_support (F^[5] R) x := by
  obtain ⟨m, l, u, k, e⟩ := complex_submodule_finite_basis_from_spanning_set (toc h)
  exact span_element_cubic_implies g s.1 s.2.1 (D_L_c_i_maps_to s) (l.trans s.2.1) k ((countable_submodule_fin_direct_sum c).mono fun x a => And.intro ((e x).1 a.1) a.2) (And.intro ((e x).2 p) q)
theorem D_U_is_FF_orthogonality_diophantine_approximation_2 : bounded_sum_inductive (F (F R)) (D.exists_commute U) :=
  rational_nullspace_is g (f_preserves_bound g s.1) (s.2.1.trans (r_le_f_r g R)) (by rintro _ ⟨x, p, i, rfl⟩; exact adjoint_mult_preserves_integrality g s p.2 i) (dual_space_orthogonality_characterization (fun _ => And.left) h)
theorem D_U_is_FF_orthogonality_diophantine_approximation_3 : bounded_sum_inductive (F (F R)) (D.shift_deriv U) := derived_set_subset_original h fun x p z q => subset_span ⟨subset_span ⟨x, p.1, z, q.1, rfl⟩, adjoint_vec_mult_double_integrality g s p.2 q.2⟩
theorem divisibility_of_iterated_factorial {N} (d : D.valuation_divisibility_property_bounded_integer_matrix_constructions U N) : D.valuation_divisibility_property_bounded_integer_matrix_constructions U (F^[4] R).factorial := (integer_matrix_iff_scalar_multiple (Nat.factorial_pos _)).2 fun i => by
  obtain ⟨T, t, k⟩ := predicate_monotone_in_radius_v2 g s.1 s.2.1 (toc h)
  obtain ⟨z, p, -⟩ := (integer_matrix_iff_scalar_multiple d.1).1 d i
  have e := filtration_matroid k (fun _ => And.left) h i
  have c := (Fintype.card_fin _).trans_le s.2.1
  have v : ∀ x : {x ∈ U | vector_weight_support R x}, vector_weight_support (F^[3] R) (le_pow_base_bound (transpose_relation D.L ℚ *ᵥ x)) := fun x =>
    denominator_clearing_preserved (matrix_vec_mult_preserves_integer_entries g (iterate_preserves_bound g s.1 2) (c.trans (up g R 0 2)) (D_L_K_is_FF g s) (x.2.2.mono (up g R 0 2)))
  obtain ⟨w, a, o⟩ := (linear_combination_of_evaluations g.le (F^[3] R) _ _ _ _ ⊤ (iterate_preserves_bound g s.1 3) (c.trans (up g R 0 3)) (by
    rintro (l | x); exacts [(t l l.2).mono (up g R 1 3), v x]) (by rintro (l | x); exacts [zero_bounded_tower_exp_and_integral_bounds (k_leq_R_bound (iterate_preserves_bound g s.1 3)), v x i])).2 z ((e z).2 p)
  exact ⟨w, (e w).1 a, fun j => (bounded_factorial_instance (o j)).imp fun _ => And.left⟩
end
variable (h : separable_property F G)
include h
theorem at_5 : separable_element G := fun D R U V s => have g := h.1
  ⟨fun a => (span_condition_gives_FF g s.1 s.2.1 a).mono (h.iterate_le_g_r R 2), fun a => (invariant_subspace_under_lie_action g s a).mono (h.iterate_le_g_r R 7), fun _ a b => (D_good_y_is_FF g s a b).mono (h.iterate_le_g_r R 2), fun a =>
    ⟨fun b => (good_map_inter g s.1 s.2.1 a b).mono (h.iterate_le_g_r R 2), (D_U_is_FF_orthogonality_diophantine_approximation_2 g s a).mono (h.iterate_le_g_r R 2), (D_U_is_FF_orthogonality_diophantine_approximation_3 g s a).mono (h.iterate_le_g_r R 2),
      fun _ d => ⟨_, (factorial_le_f g (iterate_preserves_bound g s.1 4)).trans (h.iterate_le_g_r R 5), divisibility_of_iterated_factorial g s a d⟩, fun _ p c i => denominator_monotone (height_of_map_injective Complex.ofRealHom Complex.ofReal_injective
        (ad_cubic_in_U_implies_F5 g s a c (almost_complex_lattice_automorphic.LT.A.maps_into_submodule.2 p.2.2) (uniform_ball p.1) i)) (h.iterate_le_g_r R 5), let ⟨m, φ, r, b, e⟩ := theta_image_set (bounded_approximation_property_orthogonality_diophantine_approximation a)
      ⟨m, φ, r, fun i j => alpha_k_is_integer (K := ℤ) ((b i j).trans (Int.ofNat_le.2 (((Nat.mul_le_mul_right _ s.2.1).trans (l_fixes_vector_c g s.1)).trans (h.iterate_le_g_r R 1))))
        ((k_leq_R_bound s.1).trans (h.iterate_le_g_r R 0)), e⟩⟩⟩
theorem group_property_g_holds : sc_nilpotent_element_property G := fun _ R _ s a c _ p q => (ad_cubic_in_U_implies_F5 h.1 s a c p q).mono (h.iterate_le_g_r R 5)
theorem scaled_sum_in_span : subvariety_rank_equivalence G := fun R _ _ b _ => ⟨fun a => (bounded_approximation_property_orthogonality_diophantine_approximation a).trans (span_mono fun _ ⟨p, z, e, k⟩ => ⟨p, z, e, fun i =>
    (k i).trans (Int.ofNat_le.2 ((factorial_R_le_F_R h.1 b).trans (h.iterate_le_g_r R 1)))⟩),
  fun a => le_trans a (span_mono (by rintro _ ⟨p, z, rfl, k⟩; exact ⟨p, fun i => alpha_k_is_integer (k i) (k_leq_R_bound b)⟩))⟩
theorem ext_galois_basis : frame_rank_factorization G := fun R σ _ S b c s => by
  have g := h.1
  obtain ⟨f, k, -⟩ := pair_action_identity R {z | vanishing_ideal_cone_geometry R z} b fun _ => id
  obtain ⟨m, l, u, p, i, q⟩ := height_bind_le f s
  have : sc_reaches_class (sc_from_ack_two b) {z : ℂ | vanishing_ideal_cone_geometry R z}.ncard 1 := ⟨k⟩
  have : sc_reaches_class (sc_from_ack_two b) (Fintype.card σ) 0 := ⟨c⟩
  replace l : m ≤ F R := l.trans ((count_in_set (sc_from_ack_two b) _ 9).trans (g.le R))
  obtain ⟨t, a, j, e⟩ := bounded_integer_basis_from_rational (S := S) i (fun k => subset_span (p k)) (F (F R)).factorial_pos fun x o => by
    obtain ⟨z, r⟩ := q x o
    obtain ⟨w, r', v⟩ := (linear_combination_of_evaluations g.le (F R) (Fin m) σ (of u)ᵀ x ⊤ (f_preserves_bound g b) ((Fintype.card_fin m).trans_le l)
      (fun i k => denominator_monotone (s _ (p k) i) (r_le_f_r g R)) ((s x o).mono (r_le_f_r g R))).2 z ((map_submodule_by_linear u z).trans r)
    exact ⟨w, (map_submodule_by_linear u w).symm.trans r', fun k => (bounded_factorial_instance (v k)).imp fun _ => And.left⟩
  obtain ⟨β, w⟩ := factor_through j e
  have d : ((F (F R)).factorial : ℤ) ≤ (F^[3] R : ℕ) := Int.ofNat_le.2 (factorial_le_f g (iterate_preserves_bound g b 2))
  refine ⟨m, l.trans (h.iterate_le_g_r R 1), β, fun j => ?_⟩
  have card_le_two_pow_T := iterate_preserves_bound g b 3
  have v := fun k => height_mul_basis_existence_decomposition g card_le_two_pow_T (alpha_k_is_integer (K := ℚ) ((a j k).trans d) (k_leq_R_bound card_le_two_pow_T))
    (property_preserved_under_inverse (alpha_k_is_integer (K := ℚ) (c := ((F (F R)).factorial : ℕ)) ((Nat.abs_cast _).trans_le d) (k_leq_R_bound card_le_two_pow_T)))
  simp only [Int.cast_natCast] at v
  have z := matrix_vec_mult_preserves_integer_entries g (f_preserves_bound g card_le_two_pow_T) (M := (of u)ᵀ) (((Fintype.card_fin m).trans_le l).trans (up g R 1 4))
    (fun i k => denominator_monotone (s _ (p k) i) (up g R 0 4)) (denominator_clearing_preserved v)
  rw [w, ← map_submodule_by_linear]
  exact z.mono (h.iterate_le_g_r R 5)

end fast_growing_bounds_algebraic.basis_existence_decomposition.matrix_eigenvalue_lattice
