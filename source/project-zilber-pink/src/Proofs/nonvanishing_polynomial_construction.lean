import Proofs.reindex_structure_transfer
import Proofs.bounded_lattice_approximation_2
import Proofs.rational_span_characterization
import Proofs.alg_closure_countability
import Proofs.iterated_power_tower

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.U.nonvanishing_polynomial_construction
open almost_complex_lattice_automorphic MvPolynomial
open approximation_growth_bounds (complex_structure_matrix Le symplectic_structure)
open matrix_quadratic_form_bounds.F (theta_specialization homogeneous_poly_eval_set_irreducible_component_dimension_3 unit_avoidance_subset)
variable {Y Y' κ : Type} {j : ℕ}

section
variable {𝒳 V : Set Y} {θ : Y → κ → ℂ} {𝓕 : Set (Y → ℂ)}
theorem v_subset_x (h : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 𝓕 V) : V ⊆ 𝒳 := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1
theorem product_update_split {τ : Fin j → Y} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : Y} (hx : x ∈ V) (l : Fin j) : Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]
variable (θ)
def nat_poly_bound_growth_bound_predicates (τ : Fin j → Y) (c : Fin j → κ) : ℂ := ∏ i, θ (τ i) (c i)
def nonvanishing_on_set_homogeneous_polynomial_nonvanishing (V : Set Y) (P : MvPolynomial (Fin j → κ) ℂ) : Prop := ∃ τ : Fin j → Y, (∀ i, τ i ∈ V) ∧ eval (nat_poly_bound_growth_bound_predicates θ τ) P ≠ 0
theorem rescaled_function {P : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (τ : Fin j → Y) (i : Fin j) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ ∀ x, eval (θ x) Q = eval (nat_poly_bound_growth_bound_predicates θ (Function.update τ i x)) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, θ (τ l) (c l)) * X (c i)) P, by
    simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x => ?_⟩
  refine (eval₂Hom_bind₁ _ _ _ _).trans (congrArg (eval · P) (funext fun c => ?_))
  change eval (θ x) _ = _
  rw [nat_poly_bound_growth_bound_predicates, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul, eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])
variable {θ}
theorem dimension_bound_from_vanishing {Θ : MvPolynomial (Fin j → κ) ℂ} {k : ℕ} (hΘ : Θ.IsHomogeneous k) (nz : nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ V Θ) {S : Set Y} (s : S ⊆ V)
    (z : ∀ τ : Fin j → Y, (∀ i, τ i ∈ S) → eval (nat_poly_bound_growth_bound_predicates θ τ) Θ = 0) :
    ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous k ∧ (∃ y ∈ V, eval (θ y) Q ≠ 0) ∧ ∀ y ∈ S, eval (θ y) Q = 0 := by
  by_contra hn
  have key : ∀ t : Finset (Fin j), ∃ a : Fin j → Y, (∀ i, a i ∈ V) ∧ eval (nat_poly_bound_growth_bound_predicates θ a) Θ ≠ 0 ∧ ∀ i ∈ t, a i ∈ S := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact nz.imp fun a h => ⟨h.1, h.2, by simp⟩
    | insert i t _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, q_bracket_bound, pm_identity⟩ := rescaled_function θ hΘ a i
      by_contra hc
      refine hn ⟨Q, q_bracket_bound, ⟨a i, a1 i, by rwa [pm_identity, Function.update_eq_self]⟩, fun x hx => by_contra fun x0 =>
        hc ⟨_, product_update_split a1 i (s hx), pm_identity x ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [hx, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  exact a2 (z a fun i => e i (Finset.mem_univ i))
theorem exists_intermediate_subspace_bounded_codim (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (no : matrix_quadratic_form_bounds.F.filter_structure_irreducible_component_dimension_3 𝒳 𝓕) (is_toric_image_set : Set Y → Prop) {W₀ : Set Y} (h : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 𝓕 W₀) (s : W₀ ⊆ V) :
    ∃ W, W₀ ⊆ W ∧ matrix_quadratic_form_bounds.F.is_maximal_irreducible_in 𝒳 𝓕 is_toric_image_set V W ∧ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 𝒳 𝓕 is_toric_image_set W ≤ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 𝒳 𝓕 is_toric_image_set W₀ := by
  have extract_witness_from_existential_bounded_field_degree_framework : BddAbove (matrix_quadratic_form_bounds.F.dim 𝒳 𝓕 '' {W | matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 𝓕 W ∧ W₀ ⊆ W ∧ W ⊆ V ∧ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 𝒳 𝓕 is_toric_image_set W ≤ matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 𝒳 𝓕 is_toric_image_set W₀}) :=
    ⟨matrix_quadratic_form_bounds.F.dim 𝒳 𝓕 V, by rintro _ ⟨W, u, rfl⟩; exact (n1 Y 𝒳 𝓕 no).2.2.2.1 _ _ u.2.2.1⟩
  obtain ⟨W, ⟨w_of_EE_identity, w_of_WEx_identity, W_cubed_zero, W_Ex_zero_if_EE_eigen⟩, e⟩ := Nat.sSup_mem (by exact ⟨_, W₀, ⟨h, subset_rfl, s, le_rfl⟩, rfl⟩) extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨W, w_of_WEx_identity, ⟨w_of_EE_identity, W_cubed_zero, fun W' u v w => lt_of_le_of_lt W_Ex_zero_if_EE_eigen (not_le.1 fun z => ?_)⟩, W_Ex_zero_if_EE_eigen⟩
  exact absurd (((n1 Y 𝒳 𝓕 no).2.2.2.2 W w_of_EE_identity).2 W' u v) (not_lt.2 ((le_csSup extract_witness_from_existential_bounded_field_degree_framework ⟨W', ⟨u, w_of_WEx_identity.trans v.le, w, z⟩, rfl⟩).trans e.ge))
variable (hV : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) V)
include hV
theorem both {P Q : MvPolynomial κ ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) {a b : Y} (ha : a ∈ V) (hb : b ∈ V)
    (pa : eval (θ a) P ≠ 0) (countable_alg_closed : eval (θ b) Q ≠ 0) : ∃ x ∈ V, eval (θ x) P ≠ 0 ∧ eval (θ x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial κ ℂ} {k : ℕ}, P.IsHomogeneous k → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) {τ ∈ 𝒳 | eval (θ τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (θ τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (θ x) P = 0
    · exact Or.inl ⟨v_subset_x hV.1 hx, e⟩
    · exact Or.inr ⟨v_subset_x hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, countable_alg_closed (h hb).2]
theorem nonvanishing_product_nonvanishing_polynomial_construction {P Q : MvPolynomial (Fin j → κ) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ V P)
    (q : nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ V Q) : nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → Y, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (nat_poly_bound_growth_bound_predicates θ a) P ≠ 0 ∧ eval (nat_poly_bound_growth_bound_predicates θ b) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, bound_iterated, k_leq_R_bound⟩ := q
      exact ⟨a, b, a1, bound_iterated, a2, k_leq_R_bound, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, bound_iterated, a2, k_leq_R_bound, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := rescaled_function θ hP a i
      obtain ⟨Q', q_bracket_bound, pm_identity⟩ := rescaled_function θ hQ b i
      obtain ⟨x, hx, x1, c0_prime_bound⟩ := both hV p1 q_bracket_bound (a1 i) (bound_iterated i) (by rwa [p2, Function.update_eq_self]) (by rwa [pm_identity, Function.update_eq_self])
      refine ⟨_, _, product_update_split a1 i hx, product_update_split bound_iterated i hx, p2 x ▸ x1, pm_identity x ▸ c0_prime_bound, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, k_leq_R_bound, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 k_leq_R_bound⟩
theorem existence_vanishing_polynomial_homogeneous_polynomial_nonvanishing (η : Y' → (Fin j → κ) → ℂ) (d : ℕ) (t : Finset (Set Y'))
    (h : ∀ W ∈ t, ∃ P, complex_structure_matrix Set.univ d P ∧ nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ V P ∧ ∀ T ∈ W, eval (η T) P = 0) : ∃ (Θ : MvPolynomial (Fin j → κ) ℂ) (k : ℕ),
      k ≤ t.card * d ∧ Θ.IsHomogeneous k ∧ nonvanishing_on_set_homogeneous_polynomial_nonvanishing θ V Θ ∧ ∀ W ∈ t, ∀ T ∈ W, eval (η T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, bound_iterated, k_leq_R_bound⟩, -⟩, card_le_two_pow_T, block_matrix_assembly⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul k_leq_R_bound,
      nonvanishing_product_nonvanishing_polynomial_construction hV a2 k_leq_R_bound a3 card_le_two_pow_T, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [block_matrix_assembly T hT, mul_zero]
    · rw [a_le_t_minus_invR_times_J_with_Q W' m T hT, zero_mul]
end

theorem growth_bound_by_ackermann (k x : ℕ) : approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, approximation_growth_bounds.tower_succ_recurrence, pow_add]
    have h1 : 2 ^ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness k x = z at h1 ⊢
    omega
theorem bound_A_monotone {k R a : ℕ} (B : growth_param_conditions R) (h : Le k R a) (u : k ≤ R) : a ≤ A 1 R :=
  ((h B).trans (growth_bound_by_ackermann k R)).trans (((ack_mono_right 4 (((show R + k ≤ 2 * R + 3 by omega).trans (ack_two R).ge).trans
    (ack_mono_left R (show 2 ≤ 4 + 1 by norm_num)))).trans (ack_succ_succ 4 R).ge).trans (ack_succ_right_le_ack_succ_left (4 + 1) R))

structure multiplicative_submultiplicative (D : data_bundle_almost_complex_lattice_automorphic) (θ : vec_2 D.n ℝ → κ → ℂ) : Prop where
  mono : ∀ W W', W ⊆ W' → good_dim D θ W ≤ good_dim D θ W'
  al : ∀ U y, D.compatible_tau_lie U y → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) (jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y)) ∧ good_dim D θ (jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y)) = D.product_height U y
  sp : ∀ S, D.is_toric_image_set S ↔ ∃ U y, D.good_sequence_properties U y ∧ S = jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y)
  le : ∀ p ∈ D.X, IsLeast {S | D.is_toric_image_set S ∧ p ∈ S} (D.neighborhood_set_construction p)
variable {D : data_bundle_almost_complex_lattice_automorphic} {θ : vec_2 D.n ℝ → κ → ℂ} {p q : vec_2 D.n ℝ} {W : Set (vec_2 D.n ℝ)} {U : nat_le_mul_class D.n}
theorem good_theta_instance (f : symplectic_structure) (bs : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (alg : almost_complex_lattice_automorphic.master_axioms) (t0 : almost_complex_lattice_automorphic.F.spec_condition_b) [Fintype κ] {𝒯} (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting D.X θ 𝒯)
    (h : ∀ W, transfer_structure_congruence.compatible_subring_structure D 3 W ↔ matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) W) : multiplicative_submultiplicative D θ := by
  obtain ⟨r, θ', hl_bound, b⟩ := bs D 3 three_pos dvd_rfl
  have e : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) = matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ') := funext fun W =>
    propext ((h W).symm.trans (weight_ker_subgroup D 3 _ θ' hl_bound three_pos dvd_rfl b W).symm)
  have d : ∀ W, matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) W = matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ') W := fun W => by simp only [matrix_quadratic_form_bounds.F.dim, matrix_quadratic_form_bounds.F.irreducible_chain_indices, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3, e]
  obtain ⟨t1, t2⟩ := t0 D 3 _ θ' hl_bound three_pos dvd_rfl b rfl
  exact ⟨(f.height_bound_implies_2 _ _ _ (f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1).2.2.2.1, fun U y n => let ⟨u, v⟩ := alg D 3 _ θ' hl_bound three_pos dvd_rfl b U y n
    ⟨(congrFun e _).mpr u.1, (d _).trans v⟩, t1, fun p m => (t2 p m).1⟩
theorem top (h : p ∈ D.X) : D.good_sequence_properties ⊤ p ∧ D.X ⊆ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set ⊤ p) :=
  ⟨⟨h, fun _ _ _ _ => trivial, L.mem_real_span_top⟩, fun _ m => bounded_lattice_approximation.subset_of_saturation _ _ ⟨m, L.mem_real_span_top⟩⟩
variable (s : multiplicative_submultiplicative D θ)
include s
theorem multiplicative_submultiplicative.deriv_analytic (h : p ∈ D.X) : good_dim D θ (D.neighborhood_set_construction p) = D.sd p := (s.al _ p (L.strong_implies_weak_condition (L.projection_satisfies_relation h))).2
theorem multiplicative_submultiplicative.low (h : p ∈ W) (w : W ⊆ D.X) : (D.sd p : ℤ) - good_dim D θ W ≤ relation_monotone_zero_level D θ W := by
  obtain ⟨S, s1, s2, cancellation_mod_three⟩ := Nat.sInf_mem (s := {n | ∃ S, D.is_toric_image_set S ∧ W ⊆ S ∧ matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) S = n})
    ⟨_, _, (s.sp _).2 ⟨_, _, (top (w h)).1, rfl⟩, w.trans (top (w h)).2, rfl⟩
  exact sub_le_sub_right (Nat.cast_le.2 (((s.deriv_analytic (w h)).ge.trans (s.mono _ _ ((s.le p (w h)).2 ⟨s1, s2 h⟩))).trans cancellation_mod_three.le)) _
theorem multiplicative_submultiplicative.up (a : D.good_sequence_properties U p) (w : W ⊆ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U p)) : relation_monotone_zero_level D θ W ≤ D.product_height U p - good_dim D θ W :=
  sub_le_sub_right (Nat.cast_le.2 (Nat.sInf_le (s := {n | ∃ S, D.is_toric_image_set S ∧ W ⊆ S ∧ matrix_quadratic_form_bounds.F.dim D.X (theta_specialization θ) S = n})
    ⟨_, (s.sp _).2 ⟨_, _, a, rfl⟩, w, (s.al _ _ (L.strong_implies_weak_condition a)).2⟩)) _
theorem multiplicative_submultiplicative.sd_bounded_by_dim (h : p ∈ D.X) (h' : q ∈ D.X) (o : p ∈ jet_universe_contains_special_set (D.tag_of 3) {q}) : D.sd p ≤ D.sd q :=
  let ⟨γ, u, _, v, w⟩ := o
  ((s.deriv_analytic h).ge.trans (s.mono _ _ ((s.le p h).2 ⟨(s.le q h').1.1, γ, u, q, bounded_lattice_approximation.y_in h', w.trans (congrArg _ v)⟩))).trans (s.deriv_analytic h').le
theorem multiplicative_submultiplicative.pair_action_identity [Fintype κ] (unit_shift_lemma : matrix_quadratic_form_bounds.F.base_case_prop) (c : matrix_quadratic_form_bounds.F.ring_like_structure_on_relation D.X (theta_specialization θ) W) : ∃ t : Set ℂ, t.Countable ∧ ∀ K : Subfield ℂ, t ⊆ K →
    ∀ S ∈ insert W {S | D.is_toric_image_set S}, ∀ p ∈ S, unit_avoidance_subset D.X θ K p ⊆ S := by
  have : Countable (nat_le_mul_class D.n) := Function.Surjective.countable (f := fun t : Finset (vec_2 D.n ℚ) => Submodule.span ℚ (t : Set (vec_2 D.n ℚ)))
    fun U => IsNoetherian.noetherian U
  choose! t ht using fun S (m : S ∈ insert W {S | D.is_toric_image_set S}) => (((unit_shift_lemma _ κ D.X θ).1 S) (m.elim (fun e => e ▸ c) fun m =>
    let ⟨_, _, a, e⟩ := (s.sp S).1 m; e ▸ (s.al _ _ (L.strong_implies_weak_condition a)).1)).1
  refine ⟨⋃ S ∈ insert W {S | D.is_toric_image_set S}, ↑(t S), Set.Countable.biUnion (Set.Countable.insert _ (Set.Countable.mono (s₁ := {S | D.is_toric_image_set S})
    (fun S m => m.imp fun _ e => e.2.2.symm) (Set.countable_range fun U => jet_universe_contains_special_set (D.tag_of 3) (h_omega_set D.L D.y₀ U)))) fun S _ => (t S).countable_toSet,
    fun K h S m p u x w => ?_⟩
  obtain ⟨T, t1, t2⟩ := ht S m
  refine t2.ge ⟨w.1, fun f v => w.2 f ?_ ((t2.le u).2 f v)⟩
  obtain ⟨k, P, a, b, e⟩ := t1 v
  exact ⟨k, P, a, fun n => Subfield.closure_le.2 ((Set.subset_biUnion_of_mem (u := fun S => (t S : Set ℂ)) m).trans h) (b n), e⟩
omit s

theorem main_result_homogeneous_polynomial_nonvanishing (f : symplectic_structure) (bs : divisibility_base_property) (weight_ker_subgroup : approximate_eigenvector_condition) (alg : almost_complex_lattice_automorphic.master_axioms) (t0 : almost_complex_lattice_automorphic.F.spec_condition_b) (galois_gl_finite_fiber_3 : almost_complex_lattice_automorphic.F.galois_gl_finite_fiber) (lie_algebra_decomp : almost_complex_lattice_automorphic.F.axiom_dimension_formula) (sigma_maps_into_ball : transfer_structural_properties) (up : ultrafilter_limit_structure_probabilistic_independence_bounds_3)
    (low : lub_bound_property) (gen : adjoin_closure_property) : degree_growth_transfer := fun D E j e C perm_cond_apply μ R V Z hR hM hj hV one_point_weighted_sum_probabilistic_independence_bounds h_linear_comb_preserves single_derivation ⟨one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ => by
  classical
  obtain ⟨⟨𝒯, monomial_to_poly⟩, dq, cl, galois_span⟩ := sigma_maps_into_ball D E j e C perm_cond_apply
  have b := (C.base 3 three_pos dvd_rfl).1
  have h_remaining_16 := good_theta_instance f bs weight_ker_subgroup alg t0 b.model fun W => (weight_ker_subgroup D 3 _ _ _ three_pos dvd_rfl b W).symm
  have norm_estimate_quadratic_remainder := good_theta_instance f bs weight_ker_subgroup alg t0 monomial_to_poly cl
  replace up := up D E j e C perm_cond_apply
  replace low := low D E j e C perm_cond_apply
  replace gen := gen D E j e C perm_cond_apply
  have e0 : ∀ p, reindexed_product_function e (C.θ 3) (reindex_family_via_equiv_structure_transfer_via_reindexing e p) = nat_poly_bound_growth_bound_predicates (C.θ 3) p := fun p => funext fun c => by simp only [reindexed_product_function, reindex_family_via_equiv_structure_transfer_via_reindexing, nat_poly_bound_growth_bound_predicates, Equiv.symm_apply_apply]
  have c0 : Fintype.card (Fin j → Fin (C.r 3)) ≤ R := by simpa using hM
  have left_gap_positive_part_langlands_T_sequence_bounds := fun p => (perm_cond_apply.2.1 p).2
  beta_reduce at gen
  generalize reindexed_product_function e (C.θ 3) = η at *
  obtain ⟨t, t1, t2⟩ := norm_estimate_quadratic_remainder.pair_action_identity f.valuation_bounds_3 one_point_weighted_sum_probabilistic_independence_bounds
  obtain ⟨K, K1, K2, base_case_prop⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K ∧ t ⊆ K := by
    have : Countable (Subfield.closure t) := Cardinal.mk_le_aleph0_iff.1
      ((Subfield.cardinalMk_closure_le_max _).trans (max_le t1.le_aleph0 le_rfl))
    exact ⟨_, approximation_growth_bounds.lie_ideal_chart_cover_axioms_bundle.algebraic_closure_countable_algebraic_closure_countability_3 (Subfield.closure t), approximation_growth_bounds.lie_ideal_chart_cover_axioms_bundle.algebraic_closure_is_alg_closed_algebraic_closure_countability_3 _, fun x m =>
      IntermediateField.algebraMap_mem _ (⟨x, Subfield.subset_closure m⟩ : Subfield.closure t)⟩
  have lambda_slope := fun p m => t2 K base_case_prop _ (Or.inr (norm_estimate_quadratic_remainder.le p m).1.1) p (norm_estimate_quadratic_remainder.le p m).1.2
  have sV := v_subset_x hV.1
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ U y, D.compatible_tau_lie U y ∧ V ⊆ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set U y) ∧ D.product_height U y = k :=
    ⟨_, ⊤, x, L.strong_implies_weak_condition (top (sV hx)).1, sV.trans (top (sV hx)).2, rfl⟩
  obtain ⟨U, y₀, n, hl, eval_poly_mv_at⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen (fun _ => V) K K1 K2 fun _ => hV
  have lo := low V p₀ _ hV (fun i => (g1 i).1) (fun U' y a b => Nat.find_min' ex ⟨U', y, a, b, rfl⟩)
    fun τ h => lambda_slope _ (left_gap_positive_part_langlands_T_sequence_bounds p₀ fun i => sV (g1 i).1) (g2 τ h)
  rw [← eval_poly_mv_at] at lo
  obtain ⟨Θ, k, u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := existence_vanishing_polynomial_homogeneous_polynomial_nonvanishing hV η ((R + 2) ^ good_triples_height.A.ceil_t_pow (Fintype.card (Fin j → Fin (C.r 3))))
    (one_le_I_one.toFinset.filter fun W => reindex_family_via_equiv_structure_transfer_via_reindexing e p₀ ∉ W) fun W m => by
    obtain ⟨m1, double_poly_map⟩ := Finset.mem_filter.1 m
    have ad_J_is_idempotent_cubed := one_le_I_one.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := good_triples_height.A.from_degree_bound f monomial_to_poly ad_J_is_idempotent_cubed.1 (Nat.add_le_add_right c0 2) fun c =>
      let ⟨_, P, a, b, ⟨⟨k, u, v⟩, w⟩, z⟩ := positive_definite_preserved_by W ad_J_is_idempotent_cubed c
      ⟨P, b, ⟨⟨k, (u.trans (Nat.cast_le.1 a)).trans le_self_add, v⟩, w⟩, z⟩
    by_contra hc
    exact double_poly_map (c2.superset ⟨left_gap_positive_part_langlands_T_sequence_bounds p₀ fun i => sV (g1 i).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, e0 p₀ ▸ P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity⟩ := dimension_bound_from_vanishing double_submodule_via_product triple_product_of_t_minus_one_is_zero (S := {y | ∃ W, (vector_weight_support D (C.θ 3) W ∧ W ⊆ V ∧ relation_monotone_zero_level D (C.θ 3) W < relation_monotone_zero_level D (C.θ 3) V) ∧ y ∈ W})
    (fun _ ⟨_, a, b⟩ => a.2.1 b) fun τ hτ => by
    choose W hW hτ using hτ
    obtain ⟨p, h1, h2, h3⟩ := gen W K K1 K2 fun i => (hW i).1
    have complex_coeq_id := fun i => (hW i).2.1 (h1 i).1
    have bp := left_gap_positive_part_langlands_T_sequence_bounds p fun i => sV (complex_coeq_id i)
    obtain ⟨W', w_of_WEx_identity, w_of_EE_identity, W_cubed_zero⟩ := exists_intermediate_subspace_bounded_codim f.height_bound_implies_2 (f.dimension_equals_height _ _ _ _ _ monomial_to_poly).1 E.is_toric_image_set ((f.lie_adjoint_bilinear_forms _ _ _ _ _ monomial_to_poly).2 dq K K2 _ bp).1
      (t2 K base_case_prop Z (Or.inl rfl) _ (h_linear_comb_preserves p complex_coeq_id))
    rw [← e0]
    refine u4 W' (Finset.mem_filter.2 ⟨one_le_I_one.mem_toFinset.2 w_of_EE_identity, fun m => ?_⟩) _ (w_of_WEx_identity (h2 τ hτ))
    choose γ height_zero_real q r1 r2 using fun i => hl (complex_coeq_id i)
    have e1 := norm_estimate_quadratic_remainder.sd_bounded_by_dim bp (left_gap_positive_part_langlands_T_sequence_bounds q fun i => (r1 i).1) ((galois_span q p).2 fun i => ⟨γ i, height_zero_real i, _, rfl, r2 i⟩)
    have u := up U y₀ q n r1
    have s1 : ∑ i, (Module.finrank ℂ ↥(D.slice U (q i) ⊓ D.slice (D.minimal_sub_object (q i)) (q i)) + (good_dim D (C.θ 3) V + 1)) ≤
        ∑ i, (good_dim D (C.θ 3) (W i) + D.product_height U y₀) := Finset.sum_le_sum fun i _ => by
      obtain ⟨a1, a2⟩ := (galois_gl_finite_fiber_3 D U y₀ n).1 _ (r1 i)
      obtain ⟨a3, a_le_t_minus_invR_times_J_with_Q⟩ := (lie_algebra_decomp D U (q i)).2 a1
      have a := h_remaining_16.up a3 (W := V) fun y m => let ⟨δ, u, z, v, w⟩ := hl m
        ⟨δ, u, z, ⟨v.1, bounded_lattice_approximation.integral_form_monotone le_sup_left ((bounded_lattice_approximation.equivalence_of_members (r1 i).2).ge v).2⟩, w⟩
      have b := h_remaining_16.low (h1 i).1 ((hW i).2.1.trans sV)
      have c := (hW i).2.2
      have d := h_remaining_16.sd_bounded_by_dim (r1 i).1 (sV (complex_coeq_id i)) ⟨(γ i)⁻¹, inv_mem (height_zero_real i), _, rfl, by rw [r2 i, ← bounded_lattice_approximation.action_composition_group_action_height_bounds_2, inv_mul_cancel, bounded_lattice_approximation.gl_rep_one]⟩
      omega
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_add, mul_one] at s1
    have a := (norm_estimate_quadratic_remainder.low m (v_subset_x w_of_EE_identity.1.1)).trans (W_cubed_zero.trans (norm_estimate_quadratic_remainder.up (L.projection_satisfies_relation bp) (lambda_slope _ bp)))
    have b := single_derivation W' w_of_EE_identity.2.1 w_of_EE_identity.1
    rw [show E.product_height (E.minimal_sub_object (reindex_family_via_equiv_structure_transfer_via_reindexing e p)) (reindex_family_via_equiv_structure_transfer_via_reindexing e p) = E.sd (reindex_family_via_equiv_structure_transfer_via_reindexing e p) from rfl] at a
    omega
  refine ⟨Q, ⟨⟨k, u1.trans (bound_A_monotone (k := 8) hR (Le.mul (Le.le_of_le_R ((Finset.card_filter_le _ _).trans ?_))
    (Le.pow (Le.add (Le.le_of_le_R le_rfl) Le.rational_num_bound) (Le.mul (Le.pow Le.rational_num_bound (Le.mul (Le.add (Le.le_of_le_R c0) Le.rational_num_bound) (Le.add (Le.le_of_le_R c0) Le.rational_num_bound)))
      (Le.pow (Le.add (Le.le_of_le_R c0) Le.rational_num_bound) Le.rational_num_bound)))) (le_trans (by norm_num) hR)), q_bracket_bound⟩, fun _ => trivial⟩, pm_identity,
    fun W a b c y m => ev_negation_identity y ⟨W, ⟨a, b, c⟩, m⟩⟩
  rwa [Nat.cast_le, Set.ncard_eq_toFinset_card _ one_le_I_one] at one_le_two_pow_nat

end fast_growing_bounds_algebraic.U.nonvanishing_polynomial_construction
