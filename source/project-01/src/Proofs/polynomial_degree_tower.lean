import Proofs.orbit_proportionality_height_bounds
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace hilbert_function_degree_bounds.C
open MvPolynomial Module Matrix height_chain_conjectures.approximation_germ_main
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation)
noncomputable section
variable {f : monomial_map_structure 2} {R n J m : ℕ} {ι : Fin 3 → exponential_map_posdef 1} {q : exponential_map_posdef 2} {A : Fin 2 → exponential_map_posdef 2}

theorem tower_monotone_upper {j k x y : ℕ} (n : ℕ) (h : y ≤ T k x) (hn : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := T_monotone_in_both_args (tower_le_monotone h) hn le_rfl
theorem sum_bound_delta_pow_674 {j k x y : ℕ} (h : T k x ≤ y) : T (j + k) x ≤ T j y :=
  (iterate_add_approximation_growth_bounds j k _).symm.trans_le (mono_right_2 _ (h.trans (Nat.le_add_right _ _)))
theorem swap_sum_components : bounded_height_difference := fun f R c j k => by
  induction k with
  | zero => exact fun _ => ⟨by rw [pow_zero]; rfl, 1, one_ne_zero, fun i => (E291425.homogeneous_injective_system.pull_identity_morphism_pullback_composition _).trans
      (by rw [map_one, one_mul]; exact (bind₁_X_right _ i).symm)⟩
  | succ k ih =>
    intro h
    obtain ⟨d1, a, a0, e⟩ := ih (by omega)
    obtain ⟨d2, -, x, x0, e'⟩ := c.step (j + k) (by omega)
    refine ⟨?_, x * a ^ f.d, mul_ne_zero x0 (pow_ne_zero _ a0), fun i => ?_⟩
    · rw [height_chain_conjectures.approximation_germ_main.comp, E291425.homogeneous_injective_system.compose_d_eq, mul_assoc, ← add_assoc, d2, mul_left_comm, d1]; ring
    · rw [height_chain_conjectures.approximation_germ_main.comp, E291425.homogeneous_injective_system.compose_pull, ← add_assoc, e', map_mul, algHom_C, algebraMap_eq, map_mul, mul_assoc, map_pow]
      refine congrArg _ ((bind₁_bind₁ _ _ _).trans (((congrArg (bind₁ · (f.F i)) (funext e)).trans
        (E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 (f.hom i) (C a) _)).trans (congrArg _ (bind₁_bind₁ _ _ _).symm)))
theorem pow_iterate_mul (f : monomial_map_structure 2) (l k : ℕ) : (f.pow l).pow k = f.pow (l * k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, f.pow_add_morphism_pullback_composition, ← ih]; rfl
theorem eval_substitution_bind (ι : Fin 3 → exponential_map_posdef 1) (t : affine_space_over_algebraic_closure_polynomial_degree_height_tower 1) (G : exponential_map_posdef 2) : eval (scaled_y0 ι t) G = eval t (bind₁ ι G) := (height_chain_conjectures.eval_bind_one_eq_ev_compose _ _ _).symm
theorem bind1_eq_zero_iff_dvd (h : homogeneous_prime_annihilator m ι q) {G : exponential_map_posdef 2} {e : ℕ} (g : G.IsHomogeneous e) : bind₁ ι G = 0 ↔ q ∣ G := by
  rcases eq_or_ne G 0 with rfl | n
  · simp
  · exact (rational_point_extension dual_algebraic_closure_Q m ι q h).1 G (complex_structure_matrix.is_nonzero_homogeneous_intro g n).1
theorem linear_combination_homogeneous {e : ℕ} (a : equivariant_matrix e A) (c : Fin 2 → dual_algebraic_closure_Q) : (∑ i, c i • A i).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun i _ => (homogeneousSubmodule _ dual_algebraic_closure_Q e).smul_mem _ (a i)
theorem eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 (h : homogeneous_prime_annihilator m ι q) {e : ℕ} (a : equivariant_matrix e A) : matrix_entries_are_polynomials_of_bounded_degree 0 ι A ↔ has_nontrivial_linear_combination A q := by
  have k : ∀ c : Fin 2 → dual_algebraic_closure_Q, bind₁ ι (∑ i, c i • A i) = ∑ i, C (c i) * bind₁ ι (A i) := fun c => by
    simp only [map_sum, smul_eq_C_mul, map_mul, bind₁_C_right]
  refine ⟨fun ⟨k', x, var_index_eq, x0, x1, C0prime_lower_bound⟩ => ?_, fun ⟨c, c0, d⟩ => ⟨0, fun i => C (c i), le_rfl, fun z => c0 (funext fun i =>
    C_eq_zero.1 (congrFun z i)), fun i => isHomogeneous_C _ _, (k c).symm.trans ((bind1_eq_zero_iff_dvd h (linear_combination_homogeneous a c)).2 d)⟩⟩
  have e : ∀ i, x i = C ((x i).coeff 0) := fun i =>
    totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 ((x1 i).totalDegree_le.trans var_index_eq))
  exact ⟨fun i => (x i).coeff 0, fun z => x0 (funext fun i => (e i).trans (C_eq_zero.2 (congrFun z i))),
    (bind1_eq_zero_iff_dvd h (linear_combination_homogeneous a _)).1 ((k _).trans (by simpa only [← e] using C0prime_lower_bound))⟩
theorem q_total_degree_eq_m (h : homogeneous_prime_annihilator m ι q) : q.totalDegree = m := h.hom.2.totalDegree h.prime.ne_zero
theorem matrix_entries_are_polynomials_of_bounded_degree.le (h : homogeneous_prime_annihilator m ι q) {e : ℕ} (a : equivariant_matrix e A) (i : LinearIndependent dual_algebraic_closure_Q A) (d : matrix_entries_are_polynomials_of_bounded_degree 0 ι A) : m ≤ e :=
  let ⟨c, c0, d⟩ := (eval_zero_iff_dvd_coefficients_valuation_integral_closure_2 h a).1 d
  ((q_total_degree_eq_m h).ge.trans (totalDegree_le_of_dvd_of_isDomain d fun z => c0 (funext (Fintype.linearIndependent_iff.1 i c z)))).trans
    (linear_combination_homogeneous a c).totalDegree_le
theorem auxiliary_sequence_data.norm_finset_sum_le_padic_norm_bounds_and_embeddings (c : auxiliary_sequence_data f R) {S : Finset ℕ} {G : exponential_map_posdef 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R ∧ c.q j ∣ G) :
    ∑ j ∈ S, c.m j ≤ G.totalDegree := by
  have d := Finset.prod_dvd_of_isRelPrime (t := S) (s := c.q) (fun i a j b e => (c.pr i).prime.irreducible.isRelPrime_iff_not_dvd.2
    fun x => e (c.ne i (h i a).1 j (h j b).1 x)) fun j a => (h j a).2
  exact ((IsHomogeneous.prod S c.q c.m fun j _ => (c.pr j).hom.2).totalDegree
    (Finset.prod_ne_zero_iff.2 fun j _ => (c.pr j).prime.ne_zero)).ge.trans (totalDegree_le_of_dvd_of_isDomain d g)
theorem auxiliary_sequence_data.card_le_sum_m (c : auxiliary_sequence_data f R) (S : Finset ℕ) : S.card ≤ ∑ j ∈ S, c.m j :=
  (Finset.card_eq_sum_ones S).trans_le (Finset.sum_le_sum fun j _ => (c.pr j).to_nat_primrec)
theorem auxiliary_sequence_data.exists_close_index (c : auxiliary_sequence_data f R) {S : Finset ℕ} {G : exponential_map_posdef 2} (g : G ≠ 0) (h : ∀ j ∈ S, j ≤ R) (l : G.totalDegree < S.card) :
    ∃ j ∈ S, ¬ c.q j ∣ G := by
  by_contra! k
  exact l.not_ge ((c.card_le_sum_m S).trans (c.norm_finset_sum_le_padic_norm_bounds_and_embeddings g fun j a => ⟨h j a, k j a⟩))
theorem main_construction_polynomial_degree_height_tower.D_positive (c : main_construction_polynomial_degree_height_tower f n J) : 0 < c.D := (c.pr 0).to_nat_primrec.trans_le (c.le 0 (Nat.zero_le _))
theorem main_construction_polynomial_degree_height_tower.tag_of (c : main_construction_polynomial_degree_height_tower f n J) {x : ℕ} (h : f.d ^ x ≤ n) : x ≤ J := (Nat.pow_le_pow_iff_right c.sum_is_type_fn.1).1
  (h.trans ((Nat.le_mul_of_pos_right _ (Nat.pow_pos c.D_positive)).trans c.sigma_tendsto_at_top))
theorem main_construction_polynomial_degree_height_tower.tower_bound_implies_x_le_J (c : main_construction_polynomial_degree_height_tower f n J) {x k y : ℕ} (h : x ≤ T k y) (d : f.d ≤ T k y) (l : T (k + 2) y ≤ n) : x ≤ J :=
  c.tag_of ((T_inequality_via_sum_indices 2 k ((Le.le_of_le_R d).pow (Le.le_of_le_R h))).trans l)
theorem iterate_vanishing_from_pow (f : monomial_map_structure 2) {k : ℕ} {y : affine_space_over_algebraic_closure_polynomial_degree_height_tower 2} (h : eval y (f.pow k).to_matrix = 0) : ∃ s, eval (f.primrec_fst_of_tuple^[s] y) f.to_matrix = 0 := by
  rw [f.pow_jacobian_product, map_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨s, -, h⟩ := h
  exact ⟨s, f.pow_eval_iterate s y ▸ ((f.pow s).pull_aeval_commute y _).symm.trans h⟩

end
end hilbert_function_degree_bounds.C
