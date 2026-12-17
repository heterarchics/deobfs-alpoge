import Proofs.root_group_unit_factorization
set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
open Matrix almost_complex_lattice_automorphic.L
open frobenius_lift_framework (graded_structure)
variable {n l : ℕ} {H : graded_structure n l} {R : Type} [CommRing R] {Λ : lie_algebra_basis_structure l} {A : Subring R} {Ψ ker_cod_restrict : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : sq_matrix n R}

variable (H A) in
def boolean_formula (Q : Fin n → R → Prop) (N : ℕ) (g : sq_matrix n R) : Prop := ∃ s : List (Fin n × R), s.length ≤ N ∧ (∀ p ∈ s, Q p.1 p.2) ∧
  ∃ t ∈ T H A, g = (s.map fun p => x H p.1 p.2).prod * t
variable {Q Q' : Fin n → R → Prop} {N N' : ℕ} {s : List (Fin n)}
theorem boolean_formula.mono (h : boolean_formula H A Q N g) (e : N ≤ N') (k : ∀ i a, Q i a → Q' i a) : boolean_formula H A Q' N' g :=
  let ⟨s, a, b, c⟩ := h; ⟨s, a.trans e, fun p q => k _ _ (b p q), c⟩
theorem boolean_formula.tor (h : g ∈ T H A) : boolean_formula H A Q 0 g := ⟨[], le_rfl, by simp, g, h, by simp⟩
theorem boolean_formula.F {a : vec_2 n R} (h : ∀ i ∈ s, Q i (a i)) : boolean_formula H A Q s.length (F H s a) :=
  ⟨s.map fun i => (i, a i), by simp, by simpa using h, 1, one_mem _, by rw [List.map_map, mul_one]; rfl⟩
theorem unit_product_commute (u : Fin l → Rˣ) (s : List (Fin n × R)) : diagonal_torus_element_root_group_frobenius H u * (s.map fun p => x H p.1 p.2).prod =
    ((s.map fun p => (p.1, (prod_pow_units u (H.wt p.1)).1 * p.2)).map fun p => x H p.1 p.2).prod * diagonal_torus_element_root_group_frobenius H u := by
  induction s with
  | nil => simp
  | cons p s ih => simp only [List.map_cons, List.prod_cons]; rw [← mul_assoc, diagonal_conjugates_root_elem, mul_assoc, ih, mul_assoc]
theorem boolean_formula.mul (k : ∀ i a, ∀ r ∈ A, Q i a → Q i (r * a)) (h : boolean_formula H A Q N g) (h' : boolean_formula H A Q N' g') : boolean_formula H A Q (N + N') (g * g') := by
  obtain ⟨s, a, b, t, c, rfl⟩ := h
  obtain ⟨s', a', b', t', c', rfl⟩ := h'
  obtain ⟨u, d, rfl⟩ := mem_torus_iff_diagonal.1 c
  refine ⟨s ++ s'.map fun p => (p.1, (prod_pow_units u (H.wt p.1)).1 * p.2), by simpa using add_le_add a a', fun p q => ?_, _, mul_mem c c', ?_⟩
  · rcases List.mem_append.1 q with q | q
    · exact b p q
    · obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
      exact k _ _ _ (prod_pow_units_mem_subgroup d _).1 (b' p r)
  · rw [List.map_append, List.prod_append, mul_assoc, ← mul_assoc (diagonal_torus_element_root_group_frobenius H u), unit_product_commute, mul_assoc, mul_assoc]
variable (H A) in
def Q_nonneg_diagonal (S : Set (Fin n)) (i : Fin n) (a : R) : Prop := H.wt i ≠ 0 ∧ i ∈ S ∧ a ∈ A
theorem projection_matrix {S} (i) (a : R) : ∀ r ∈ A, Q_nonneg_diagonal H A S i a → Q_nonneg_diagonal H A S i (r * a) := fun _ p q => ⟨q.1, q.2.1, mul_mem p q.2.2⟩
theorem boolean_formula.G (h : boolean_formula H A (Q_nonneg_diagonal H A {i | H.wt i ∈ Λ}) N g) : g ∈ G H Λ A := by
  obtain ⟨s, -, b, t, c, rfl⟩ := h
  refine mul_mem (list_prod_mem fun _ q => ?_) (torus_in_group_G c)
  obtain ⟨p, r, rfl⟩ := List.mem_map.1 q
  exact root_elem_in_group_G (b p r).1 (b p r).2.1 (b p r).2.2
theorem list_prod_in_group (Ψ : Set (Fin l → ℤ)) : ∃ s : List (Fin n), s.Nodup ∧ s.length ≤ n ∧ ∀ i, i ∈ s ↔ H.wt i ∈ Ψ := by
  classical
  exact ⟨(Finset.univ.filter fun i => H.wt i ∈ Ψ).toList, Finset.nodup_toList _,
    (Finset.nodup_toList _).length_le_card.trans_eq (Fintype.card_fin n), by simp⟩
theorem factorization_via_weight_list (γ' : hypothesis_structure_nonzero_weights H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ tower_10_pow_100 Λ ν 0) (h : g ∈ p_adic_field_data H Λ A ν) :
    ∃ a : vec_2 n R, (∀ i, a i ∈ A) ∧ (∀ i, i ∉ s → a i = 0) ∧ g = F H s a := by
  obtain ⟨g, h0, rfl⟩ := (U_map_subring_top A γ'.two _).ge h
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ'.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs ((graded_piece_characterization γ').1 h0)
  refine ⟨fun i => a i, fun i => (a i).2, fun i b => congrArg Subtype.val (a1 i b), ?_⟩
  show A.subtype.mapMatrix (F H s a) = _
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => map_x_component _ γ'.two i _)
theorem boolean_formula.p_adic_field_data (γ' : hypothesis_structure_nonzero_weights H A) (h : g ∈ p_adic_field_data H Λ A ν) (k : ∀ i, H.wt i ∈ tower_10_pow_100 Λ ν 0 → ∀ a ∈ A, Q i a) : boolean_formula H A Q n g := by
  obtain ⟨s, nd, e, hs⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ ν 0)
  obtain ⟨a, a1, -, rfl⟩ := factorization_via_weight_list γ' nd hs h
  exact (boolean_formula.F fun i b => k i ((hs i).1 b) _ (a1 i)).mono e fun _ _ => id
theorem existence_of_bounded_solution_for_weight_element {ω : commutant_of_J l} (h : ω ∈ transform_submonoid H Λ) : ∃ N, ∀ (R : Type) [CommRing R] (A : Subring R), graded_hopf_algebra_structure H A →
    ∃ (g : sq_matrix n R) (w : integer_vector_equiv l), spanning_communicator_condition H w g ∧ (∀ v, w v = ω v) ∧ boolean_formula H A (Q_nonneg_diagonal H A {i | H.wt i ∈ Λ}) N g := by
  unfold transform_submonoid at h
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨i, j, m, ν, c, h, rfl⟩ := h
    refine ⟨3, fun R _ A γ => ?_⟩
    have hi : H.wt i ≠ 0 := wt_dot_nu_ne_zero_implies_wt_ne_zero (by rw [c.two]; omega)
    obtain ⟨m', _, c', u⟩ := γ.matrix_block_embedding i j hi c.weight_inverse_exists
    obtain ⟨b, p, q⟩ := γ.exists_conjugate_element c (by rwa [c.commutator_identity_algebraic_group_decomposition, ← c'.commutator_identity_algebraic_group_decomposition])
    refine ⟨_, _, q, fun _ => rfl, [(i, 1), (j, b), (i, 1)], le_rfl, ?_, 1, one_mem _, by simp [mul_assoc]⟩
    have r : Q_nonneg_diagonal H A {i | H.wt i ∈ Λ} i 1 := ⟨hi, h, one_mem _⟩
    have r' : Q_nonneg_diagonal H A {i | H.wt i ∈ Λ} j b := ⟨wt_sum_zero_ne_zero c.weight_inverse_exists hi, wt_sum_zero_mem_of_mem c.weight_inverse_exists h, p⟩
    simp [r, r']
  | one => exact ⟨0, fun R _ A _ => ⟨1, _, torus_weight_shifted_refl (one_mem (T H A)), fun _ => rfl, .tor (one_mem _)⟩⟩
  | mul _ _ _ _ a b =>
    obtain ⟨N, a⟩ := a
    obtain ⟨N', b⟩ := b
    refine ⟨N + N', fun R _ A γ => ?_⟩
    obtain ⟨g, w, a1, a2, a3⟩ := a R A γ
    obtain ⟨g', w', bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := b R A γ
    exact ⟨_, _, a1.mul bound_iterated, fun v => by rw [AddEquiv.trans_apply, a2, k_leq_R_bound]; rfl, a3.mul projection_matrix card_le_two_pow_T⟩
variable (H) in
theorem feasible_set_def : ∃ N, ∀ (Λ : lie_algebra_basis_structure l) (R : Type) [CommRing R] [Nontrivial R] (A : Subring R), graded_hopf_algebra_structure H A → ∀ g ∈ def_root_group_frobenius H Λ A,
    boolean_formula H A (Q_nonneg_diagonal H A {i | H.wt i ∈ Λ}) N g := by
  let P : Set (Fin n) × (Fin n → Fin n) → ℕ → Prop := fun p N => ∀ (R : Type) [CommRing R] (A : Subring R), graded_hopf_algebra_structure H A →
    ∃ (g : sq_matrix n R) (w : integer_vector_equiv l), spanning_communicator_condition H w g ∧ (∀ j, H.wt (p.2 j) = w (H.wt j)) ∧ boolean_formula H A (Q_nonneg_diagonal H A p.1) N g
  have : ∀ p, ∃ N, (∃ N, P p N) → P p N := fun p => (em (∃ N, P p N)).elim (fun ⟨N, h⟩ => ⟨N, fun _ => h⟩) fun h => ⟨0, fun z => (h z).elim⟩
  choose M hM using this
  obtain ⟨N, hN⟩ := Finite.exists_le M
  refine ⟨N, fun Λ R _ _ A γ' g ⟨a, w, b, ω, c, d⟩ => ?_⟩
  have γ := γ'.map A.subtype
  choose f hf using b.ex γ.tohypothesis_structure_nonzero_weights a
  obtain ⟨height_bound_implications, h1⟩ := existence_of_bounded_solution_for_weight_element c
  obtain ⟨g_at_base, w_is_grade_zero, p, q, r⟩ := hM ({i | H.wt i ∈ Λ}, f) ⟨height_bound_implications, fun R _ A γ => let ⟨g, w, p, q, r⟩ := h1 R A γ
    ⟨g, w, p, fun j => by rw [q, ← d]; exact (hf j).1, r⟩⟩ R A γ'
  obtain ⟨t, t1, rfl⟩ := γ.ratio_in_torus γ'.two a r.G (fun s t z => b s t (by rwa [← (hf t).1, q])) p
  exact (r.mul projection_matrix (.tor t1)).mono (hN _) fun _ _ => id
theorem unit_twist_commutes_with_F (ν) (ϖ : Rˣ) (s : List (Fin n)) (a : vec_2 n R) :
    H.nat_poly_bound_growth_bound_predicates ν ϖ * F H s a = F H s (fun i => (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a i) * H.nat_poly_bound_growth_bound_predicates ν ϖ := by
  induction s with
  | nil => simp [F]
  | cons i s ih => simp only [F, List.map_cons, List.prod_cons] at ih ⊢; rw [← mul_assoc, group_element_root_vector_commutation, mul_assoc, ih, mul_assoc]
theorem membership_transfer_from_F_entries (γ : hypothesis_structure_nonzero_weights H R) (γ' : hypothesis_structure_nonzero_weights H A) (nd : s.Nodup) (hs : ∀ i, i ∈ s ↔ H.wt i ∈ tower_10_pow_100 Λ ν 0) {a : vec_2 n R} (h : ∀ i, i ∉ s → a i = 0)
    (e : ∀ i j, F H s a i j ∈ A) (i) : a i ∈ A := by
  have p := (γ.monomial_in_augmentation_invertible (cone_closed_under_addition_root_group_frobenius Λ) (fun i => (hs i).1) a).1
  obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := factorization_via_weight_list γ' nd hs (membership_in_group_over_subring γ γ' ((graded_piece_characterization γ).2 p) e)
  rw [(γ.mem_open_map_mul (cone_closed_under_addition_root_group_frobenius Λ) nd hs p).unique ⟨h, rfl⟩ k_leq_R_bound]
  exact bound_iterated i

theorem sigma_limit_implies_bounded_root_factorization (tower_one_lower_bound : prime_field_extension) : bounded_root_element_factorization := fun n l H σ => by
  obtain ⟨c, hc⟩ := projection_inequality_from_dimension_bound tower_one_lower_bound σ
  obtain ⟨N, hN⟩ := feasible_set_def H
  refine ⟨c + N + 5 * n + 1, by omega, fun Λ K _ O ϖ hϖ ok ν k hk h => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.lift_mul_invariance
  have γ := (γ'.map O.toSubring.subtype).tohypothesis_structure_nonzero_weights
  have W : ∀ {Λ g}, g ∈ G H Λ O.toSubring → boolean_formula H O.toSubring (Q_nonneg_diagonal H O.toSubring {i | H.wt i ∈ Λ}) (n + N + (n + 0 + n)) g := fun {Λ g} hg => by
    obtain ⟨u, a1, s, a2, v, a3, t, a_le_t_minus_invR_times_J_with_Q, v', ackermann_bound_by_A, rfl⟩ := γ'.Iwasawa_decomposition_subring (b Λ) (all_ones_satisfies_weight_condition σ) (all_ones_satisfies_weight_condition σ) hg
    have p : ∀ {ν g}, g ∈ p_adic_field_data H Λ O.toSubring ν → boolean_formula H O.toSubring (Q_nonneg_diagonal H O.toSubring {i | H.wt i ∈ Λ}) n g := fun h =>
      .p_adic_field_data γ'.tohypothesis_structure_nonzero_weights h fun i p a q => ⟨filtration_element_nonzero_algebraic_group_decomposition p, p.1, q⟩
    exact ((p a1).mul projection_matrix (hN Λ K _ γ' s a2)).mul projection_matrix (((p a3).mul projection_matrix (.tor a_le_t_minus_invR_times_J_with_Q)).mul projection_matrix (p ackermann_bound_by_A))
  let Q : Fin n → K → Prop := fun i a => H.wt i ≠ 0 ∧ H.wt i ∈ Λ ∧ a ∈ O.toSubring ∧ (ϖ ^ (-(H.wt i ⬝ᵥ ν))).1 * a ∈ O.toSubring
  show boolean_formula H O.toSubring Q _ k
  by_cases z : ϖ⁻¹.1 ∈ O.toSubring
  · exact (W hk).mono (by omega) fun i a q => ⟨q.1, q.2.1, q.2.2,
      mul_mem (zpow_mem (show ϖ ∈ O.toSubring.toSubmonoid.units from ⟨hϖ, z⟩) _).1 q.2.2⟩
  have mod_p_map : ∀ i a, ∀ r ∈ O.toSubring, Q i a → Q i (r * a) := fun i a r p q =>
    ⟨q.1, q.2.1, mul_mem p q.2.2.1, by rw [mul_left_comm]; exact mul_mem p q.2.2.2⟩
  obtain ⟨u, a1, m, a2, u', a3, rfl⟩ := γ'.theta_proportionality (ν := -ν) (b Λ) hk fun s t f r r1 r2 => by
    have := mul_mem (G_entries_in_A γ'.two h s t) r1
    rw [graded_structure.nat_poly_bound_growth_bound_predicates, graded_structure.nat_poly_bound_growth_bound_predicates, mul_diagonal, diagonal_mul, mul_right_comm, mul_assoc _ _ r, r2, mul_one, ← Units.val_mul, ← _root_.zpow_add,
      alt_denominator_iff hϖ z] at this
    rw [sub_dotProduct, dotProduct_neg (H.wt t)] at f
    omega
  have pi := mul_inverse_eq_one (H := H) ν ϖ
  have twist_unit : ∀ v ∈ weight_ker_subgroup Λ (-ν), v ⬝ᵥ ν = 0 := fun v p => neg_eq_zero.1 ((dotProduct_neg _ _).symm.trans (membership_characterization_root_group_frobenius.1 p).2)
  have lo : ∀ {i}, H.wt i ∈ tower_10_pow_100 Λ (-ν) 0 → H.wt i ⬝ᵥ ν ≤ 0 := fun p => by have := p.2; rw [dotProduct_neg] at this; omega
  have h1 : right_divisibility H Λ O.toSubring (m * (u' * H.nat_poly_bound_growth_bound_predicates ν ϖ)) (H.nat_poly_bound_growth_bound_predicates ν ϖ) :=
    ((equiv_torus_element hϖ a3 fun i _ p => ⟨p.1, lo p⟩).mul m).trans ⟨m, G_monotone_in_Lambda inf_le_left a2, commute_orthogonal a2 twist_unit ϖ⟩
  obtain ⟨unit_shift_lemma, pair_four_eq_neg_2, K_difference_in_span⟩ := ((h1.symm γ).mul (H.nat_poly_bound_growth_bound_predicates (-ν) ϖ * u)).trans (c := 1) ⟨_, h, by simp only [mul_assoc, one_mul]⟩
  obtain ⟨s, nd, e, hs⟩ := list_prod_in_group (H := H) (tower_10_pow_100 Λ (- -ν) 0)
  obtain ⟨a, p1, p2, rfl⟩ := factorization_via_weight_list γ'.tohypothesis_structure_nonzero_weights nd hs a1
  rw [unit_twist_commutes_with_F, mul_assoc, mul_eq_one_comm.1 pi, mul_one, one_mul] at K_difference_in_span
  have two_pow_le_ack_three := membership_transfer_from_F_entries γ γ'.tohypothesis_structure_nonzero_weights nd hs (fun i q => by rw [p2 i q, mul_zero]) (K_difference_in_span ▸ G_entries_in_A γ'.two pair_four_eq_neg_2)
  refine ((((boolean_formula.F fun i q => ⟨filtration_element_nonzero_algebraic_group_decomposition ((hs i).1 q), ((hs i).1 q).1, p1 i, dotProduct_neg (H.wt i) ν ▸ two_pow_le_ack_three i⟩).mono e fun _ _ => id).mul mod_p_map
    ((W a2).mono le_rfl fun i a q => ⟨q.1, (membership_characterization_root_group_frobenius.1 q.2.1).1, q.2.2, mul_mem (uniformizer_power_in_A hϖ (by rw [twist_unit _ q.2.1]; omega)) q.2.2⟩)).mul mod_p_map
    (.p_adic_field_data γ'.tohypothesis_structure_nonzero_weights a3 fun i p a q => ⟨filtration_element_nonzero_algebraic_group_decomposition p, p.1, q, mul_mem (uniformizer_power_in_A hϖ (neg_nonneg.2 (lo p))) q⟩)).mono (by omega) fun _ _ => id

end almost_complex_lattice_automorphic.algebraic_group_decomposition.differential_order
