import Proofs.theta_abelian_heights
import Proofs.modular_character_sum
import Proofs.integer_valued_lattice_forms
import Proofs.integral_lattice_valuation
import Proofs.antisymmetric_bilinear_lattice
import Proofs.gauss_sum_quadratic_forms
import Proofs.torsion_character_kernel
set_option autoImplicit false

namespace theta_abelian_variety_heights.P.character_sum_periodicity
open vanishing_ideal_cone_geometry Matrix
open ring_automorphism_lifting.K (extended_index_type_sieve_bilinear_intersection_axioms)
variable {n k : Type} [Fintype n] [DecidableEq n] [Field k] {r : ℕ} {e : ℚ → k} {θ : pair_of_rational_vectors n → k} (h : theta_function_axiomatization r e θ)
theorem primrec2_pair_fst (b : extended_index_type_sieve_bilinear_intersection_axioms n 4) : 4 • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 n := integer_valued_sequences.smul_representative_mem (by norm_num) b
theorem zeta_eval_pair : project_to_tail (0 : extended_index_type_sieve_bilinear_intersection_axioms n 4) = 0 := by ext <;> simp [project_to_tail]
theorem Q_times_opaque_zero_le_J (x : pair_of_rational_vectors n) : cross_term_matrix 0 x = 0 := by simp [cross_term_matrix]
include h
theorem ev {s t : ℚ} (z : ℤ) (q : s = t + 2 * z) : e s = e t := by rw [q, h.add, antisymmetric_bilinear_lattice.e_two_mul_eq_one_of_mem h, mul_one]
theorem predicate_pullback_morphism (t : ℚ) : IsOfFinOrder (e t) := isOfFinOrder_iff_pow_eq_one.2 ⟨2 * t.den, Nat.mul_pos two_pos t.den_pos, by
  rw [← zpow_natCast, ← (integer_valued_sequences.exp_mul_pow_eq h _ t).1, ← antisymmetric_bilinear_lattice.e_two_mul_eq_one_of_mem h t.num, Int.cast_natCast, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Nat.cast_two]⟩
theorem shift {c : pair_of_rational_vectors n} (m : 4 • c ∈ growth_condition_transcendence_degree_bounds_6 n) (a : pair_of_rational_vectors n) (b : extended_index_type_sieve_bilinear_intersection_axioms n 4) :
    theta_term_vanishing_ideal_cone_geometry 4 e θ (a + c) b = e ((4 • c).1 ⬝ᵥ (4 • c).2 + cross_term_matrix (4 • a) (4 • c) + 2 * cross_term_matrix (project_to_tail b) (4 • c)) * theta_term_vanishing_ideal_cone_geometry 4 e θ a b := by
  unfold theta_term_vanishing_ideal_cone_geometry
  rw [smul_add, add_right_comm (4 • a), h.affine_transform _ _ m, ← mul_assoc, ← mul_assoc, ← h.add, ← h.add]
  refine congrArg (fun t => e t * θ (4 • a + project_to_tail b)) ?_
  simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, LinearMap.add_apply]
  ring
theorem prod_card_bound {a : pair_of_rational_vectors n} {N : ℕ} (u : N • a ∈ growth_condition_transcendence_degree_bounds_6 n) (m : ℕ) : theta_term_vanishing_ideal_cone_geometry 4 e θ ((m + N) • a) = theta_term_vanishing_ideal_cone_geometry 4 e θ (m • a) := funext fun b => by
  obtain ⟨z, hz⟩ := integer_valued_sequences.dot_product_integer_valued_lattice_bilinear_pairing (integer_valued_sequences.mem_2.1 u).1 (integer_valued_sequences.mem_2.1 u).2
  obtain ⟨y, hy⟩ := integer_valued_sequences.bilinear_form_integer_valued (primrec2_pair_fst b) u
  have w := antisymmetric_bilinear_lattice.bilinear_form_antisymmetric_antisymmetric_bilinear_lattice a a
  have q : (4 • N • a).1 ⬝ᵥ (4 • N • a).2 + cross_term_matrix (4 • m • a) (4 • N • a) + 2 * cross_term_matrix (project_to_tail b) (4 • N • a) = 0 + 2 * (8 * z + y : ℤ) := by
    simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hz hy ⊢
    push_cast
    linear_combination 16 * hz + 2 * hy + 8 * m * N * w
  rw [add_smul, shift h (nsmul_mem u 4), ev h _ q, antisymmetric_bilinear_lattice.e_zero_eq_one_antisymmetric_bilinear_lattice h, one_mul]
theorem H_det_one {g : k → k} (block_map : ∀ x y, g (x * y) = g x * g y) {N : ℕ} {U : pair_of_rational_vectors n →ₗ[ℚ] pair_of_rational_vectors n} (A : group_action_lifting.commutes_with_family e θ g (32 * N) U)
    (f : ∀ a, 32 • a ∈ growth_condition_transcendence_degree_bounds_6 n → U a - a ∈ growth_condition_transcendence_degree_bounds_6 n) {a : pair_of_rational_vectors n} (u : N • a ∈ growth_condition_transcendence_degree_bounds_6 n) : g ∘ theta_term_vanishing_ideal_cone_geometry 4 e θ a = theta_term_vanishing_ideal_cone_geometry 4 e θ (U a) := funext fun b => by
  have pb : (32 * N) • project_to_tail b ∈ growth_condition_transcendence_degree_bounds_6 n := integer_valued_sequences.up (Dvd.dvd.mul_right (by norm_num) N) (primrec2_pair_fst b)
  have pa : (32 * N) • 4 • a ∈ growth_condition_transcendence_degree_bounds_6 n := by
    rw [smul_comm]
    exact nsmul_mem (integer_valued_sequences.up (dvd_mul_left N 32) u) 4
  have pc : (32 * N) • (4 • a + project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 n := by
    rw [smul_add]
    exact add_mem pa pb
  obtain ⟨l, m, q⟩ : ∃ l ∈ growth_condition_transcendence_degree_bounds_6 n, U (project_to_tail b) = project_to_tail b + 8 • l :=
    ⟨_, f ((8 : ℚ)⁻¹ • project_to_tail b) (by rw [show 32 • (8 : ℚ)⁻¹ • project_to_tail b = 4 • project_to_tail b by module]; exact primrec2_pair_fst b), by rw [map_smul]; module⟩
  obtain ⟨z, hz⟩ := integer_valued_sequences.dot_product_integer_valued_lattice_bilinear_pairing (integer_valued_sequences.mem_2.1 m).1 (integer_valued_sequences.mem_2.1 m).2
  obtain ⟨y, hy⟩ := integer_valued_sequences.bilinear_form_integer_valued (primrec2_pair_fst b) m
  have w := antisymmetric_bilinear_lattice.bilinear_form_antisymmetric_antisymmetric_bilinear_lattice l (U a)
  rw [Function.comp_apply]
  unfold theta_term_vanishing_ideal_cone_geometry
  rw [block_map, (A.2 _ pb).2 _ pa, (A.2 _ pc).1, map_add U, map_nsmul U, q, ← add_assoc (4 • U a), h.affine_transform _ _ (nsmul_mem m 8), ← mul_assoc, ← h.add]
  refine congrArg (· * θ (4 • U a + project_to_tail b)) (ev h (32 * z + y) ?_)
  · simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, map_sub, map_nsmul, LinearMap.add_apply, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct,
      dotProduct_smul] at hy ⊢
    push_cast
    linear_combination 64 * hz + 2 * hy + 32 * w
theorem main_product_construction [CharZero k] {i : extended_index_type_sieve_bilinear_intersection_axioms n 4} (i0 : i ≠ 0) : ∑ j : extended_index_type_sieve_bilinear_intersection_axioms n 4, e (2 * cross_term_matrix (project_to_tail i) (4 • project_to_tail j)) = 0 := by
  obtain ⟨j, q⟩ : ∃ j : extended_index_type_sieve_bilinear_intersection_axioms n 4, e (2 * cross_term_matrix (project_to_tail i) (4 • project_to_tail j)) ≠ 1 := by
    by_contra! q
    have d := fun x => bounded_finite_sum (project_to_tail i).1 (project_to_tail i).2 x (f := fun c y => ((c y : ℕ) : ℚ) / (4 : ℕ)) fun _ _ => rfl
    refine i0 (Prod.ext (funext fun x => not_not.1 fun m => pair_of_fin2 h.add h.one m ?_) (funext fun x => not_not.1 fun m => pair_of_fin2 h.add h.one m ?_))
    · exact (congrArg e ((d x).1.trans (vanishing_of_t_entries _)).symm).trans (q (0, Pi.single x 1))
    · have a : e (-((i.2 x : ℕ) / 2)) = 1 := (congrArg e ((d x).2.trans (congrArg Neg.neg (vanishing_of_t_entries _))).symm).trans (q (Pi.single x 1, 0))
      rw [← mul_one (e _), ← a, ← h.add, add_neg_cancel, antisymmetric_bilinear_lattice.e_zero_eq_one_antisymmetric_bilinear_lattice h, a]
  refine sum_char_is_zero_if_nontrivial (χ := fun j : extended_index_type_sieve_bilinear_intersection_axioms n 4 => e (2 * cross_term_matrix (project_to_tail i) (4 • project_to_tail j))) (fun a b => ?_) q
  have m : project_to_tail (a + b) - (project_to_tail a + project_to_tail b) ∈ growth_condition_transcendence_degree_bounds_6 n := integer_valued_sequences.mem_2.2 ⟨fun x => four_element_fin_vector (a.1 x) (b.1 x), fun x => four_element_fin_vector (a.2 x) (b.2 x)⟩
  obtain ⟨y, hy⟩ := integer_valued_sequences.bilinear_form_integer_valued (primrec2_pair_fst i) m
  refine (ev h y ?_).trans (h.add _ _)
  · simp only [antisymmetric_bilinear_lattice.bilinear_form_equals_definition, map_add, map_sub, map_nsmul, LinearMap.smul_apply] at hy ⊢
    linear_combination 2 * hy
end theta_abelian_variety_heights.P.character_sum_periodicity

open theta_abelian_variety_heights.P.character_sum_periodicity vanishing_ideal_cone_geometry Matrix in
theorem theta_abelian_variety_heights.P.main_implication_5 (matrix_factorization_consequence : theta_abelian_variety_heights.transcendence_basis_extension_main) : theta_abelian_variety_heights.galois_equivariance_property_theta_abelian_variety_heights := by
  intro g e W c ε θ ex_mem_degree_sum k lv
  have c0 : c ≠ 0 := fun z => ex_mem_degree_sum.sg.vector_x_one_ne_zero (m := 4) (by decide) (by norm_num) (replace_form 0) (funext fun b => by rw [lattice_reindexing_linear_maps.torsion_character_quotient_representation.kernel_evaluation_formula_torsion_character_quotient_representation ex_mem_degree_sum, z, zero_mul]; rfl)
  have h : theta_function_axiomatization 2 ε θ := theta_function_axiomatization.independence_descend e.injective (RingHom.id _) c0 (by simpa only [ex_mem_degree_sum.ex, ← ex_mem_degree_sum.coefficient_true_branch] using linear_form_preservation ex_mem_degree_sum.sg two_ne_zero)
  refine ⟨⟨(matrix_factorization_consequence g e W c ε θ ex_mem_degree_sum).1, fun a => ?_, fun s a b => ?_, 0, _, fun j => project_to_tail ((Fintype.equivFin (ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4)).symm j), Fintype.card_pos,
    by convert card_ge_three_bound g, fun a i => ⟨a + (4 : ℚ)⁻¹ • project_to_tail i, _, predicate_pullback_morphism h (cross_term_matrix (project_to_tail i) (4 • a)), ?_⟩, fun a => ?_⟩, fun s N U a _ A f u => H_det_one h (map_mul s) A f u⟩
  · obtain ⟨N, n, u⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    exact character_sum_periodicity.fin n (prod_card_bound h u)
  · obtain ⟨N, n, u⟩ := integral_lattice_valuation.norm_le_one_clears_denominator a
    obtain ⟨M, m, v⟩ := integral_lattice_valuation.norm_le_one_clears_denominator b
    obtain ⟨U, A, f, -⟩ := lv s (N * M) (mul_ne_zero n m)
    refine ⟨U.toAddMonoidHom, fun x y => H_det_one h (map_mul s) A f ?_⟩
    rw [smul_add, smul_comm _ x, smul_comm _ y]
    exact add_mem (zsmul_mem (integer_valued_sequences.up (dvd_mul_right N M) u) x) (zsmul_mem (integer_valued_sequences.up (dvd_mul_left M N) v) y)
  · unfold theta_term_vanishing_ideal_cone_geometry
    rw [zeta_eval_pair, show 4 • (a + (4 : ℚ)⁻¹ • project_to_tail i) = 4 • a + project_to_tail i by module, add_zero, Q_times_opaque_zero_le_J, antisymmetric_bilinear_lattice.e_zero_eq_one_antisymmetric_bilinear_lattice h, one_mul]
  · generalize (Fintype.equivFin (ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4)).symm = E
    have key : ∀ i, ∑ j, ε (-((4 • project_to_tail (E j)).1 ⬝ᵥ (4 • project_to_tail (E j)).2 + cross_term_matrix (4 • a) (4 • project_to_tail (E j)))) * theta_term_vanishing_ideal_cone_geometry 4 ε θ (a + project_to_tail (E j)) i =
        (∑ j : ring_automorphism_lifting.K.extended_index_type_sieve_bilinear_intersection_axioms (Fin g) 4, ε (2 * cross_term_matrix (project_to_tail i) (4 • project_to_tail j))) * theta_term_vanishing_ideal_cone_geometry 4 ε θ a i := fun i =>
      (Finset.sum_congr rfl fun j _ => by rw [shift h (primrec2_pair_fst _), ← mul_assoc, ← h.add, neg_add_cancel_left]).trans
        ((E.sum_comp fun j => ε (2 * cross_term_matrix (project_to_tail i) (4 • project_to_tail j)) * theta_term_vanishing_ideal_cone_geometry 4 ε θ a i).trans (Finset.sum_mul _ _ _).symm)
    refine ⟨_, fun j => predicate_pullback_morphism h _, (key 0).trans ?_, fun i n => (key i).trans (by rw [main_product_construction h n, zero_mul])⟩
    simp only [zeta_eval_pair, Q_times_opaque_zero_le_J, mul_zero, antisymmetric_bilinear_lattice.e_zero_eq_one_antisymmetric_bilinear_lattice h, Finset.sum_const, Finset.card_univ, nsmul_one]
