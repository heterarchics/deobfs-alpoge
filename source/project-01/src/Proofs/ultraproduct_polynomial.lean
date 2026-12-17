import Proofs.bounded_growth_family
import Proofs.normalized_log_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

namespace height_chain_conjectures.approximation_germ_main
open MvPolynomial Module
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (dual_algebraic_closure_Q hermitian_complex_structure complex_structure_matrix)
open reduction_valuation_roth (weighted_sum_sieve_parameters_and_approximation)
open height_chain_conjectures.frame_data_structures (closure_under_ops_analytic_closure_operations algebraically_closed_in_subfield)
noncomputable section
variable {τ : Type}

theorem almost_everywhere_choice {X : ℕ → Type} [∀ n, Nonempty (X n)] {p : ∀ n, X n → Prop} (h : ∀ᶠ n in germ_filter, ∃ x, p n x) :
    ∃ x : ∀ n, X n, ∀ᶠ n in germ_filter, p n (x n) := ⟨fun n => Classical.epsilon (p n), h.mono fun _ => Classical.epsilon_spec⟩
theorem divisibility_reflects_through_infinite_field_map {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {a b : MvPolynomial τ K}
    (h : map s a ∣ map s b) : a ∣ b := by
  obtain ⟨r, e⟩ := h
  obtain ⟨φ, Φ, var_index_eq, nat_index_eq, pair_two_eq_add⟩ := transfer_to_smaller_field (σ := τ) s one_ne_zero
  refine ⟨C (φ 1)⁻¹ * Φ r, MvPolynomial.funext fun x => ?_⟩
  have : φ (1 * eval (s ∘ x) (map s b)) = φ (eval (s ∘ x) r * eval (s ∘ x) (map s a)) := by
    rw [e, one_mul, map_mul (eval _), mul_comm]
  rw [eval_map_ring_hom_height_chain_conjectures, eval_map_ring_hom_height_chain_conjectures, nat_index_eq, nat_index_eq, ← (pair_two_eq_add r).2.2] at this
  rw [map_mul, map_mul, eval_C, mul_left_comm, mul_comm (eval x a), ← this, inv_mul_cancel_left₀ var_index_eq]
theorem primality_reflects_through_infinite_field_map {K L : Type} [Field K] [Field L] [Infinite K] (s : K →+* L) {q : MvPolynomial τ K}
    (h : Prime (map s q)) : Prime q :=
  ⟨fun z => h.ne_zero (by rw [z, map_zero]), fun u => h.not_unit (u.map _), fun a b d =>
    (h.dvd_or_dvd (by rw [← map_mul]; exact _root_.map_dvd _ d)).imp (divisibility_reflects_through_infinite_field_map s) (divisibility_reflects_through_infinite_field_map s)⟩
theorem periodic_invariant_orbit_reachability {K V : Type} [SMul K V] {Φ : V → V} {Z : V → Prop} {l : ℕ} (integral_operator_analytic : 0 < l) (inv : ∀ y, Z y ↔ Z (Φ^[l] y))
    (sum_is_type_fn : ∀ (c : K) y, Z y → Z (c • y)) (hΦ : ∀ (c : K) y, ∃ c' : K, Φ (c • y) = c' • Φ y) {x y : V} {a b : ℕ} {c : K}
    (hx : Z x) (e : Φ^[a] y = c • Φ^[b] x) : ∃ r < l, Z (Φ^[r] y) := by
  have it : ∀ u y, Z y ↔ Z (Φ^[l * u] y) := fun u y => by
    induction u with
    | zero => rfl
    | succ u ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ← inv, ih]
  have st : ∀ k, ∃ c' : K, Φ^[a + k] y = c' • Φ^[b + k] x := fun k => by
    induction k with
    | zero => exact ⟨c, e⟩
    | succ k ih =>
      obtain ⟨c', ih⟩ := ih
      rw [← add_assoc, ← add_assoc, Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact hΦ _ _
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left b integral_operator_analytic)
  obtain ⟨c', e'⟩ := st k
  refine ⟨(a + k) % l, Nat.mod_lt _ integral_operator_analytic, (it ((a + k) / l) _).2 ?_⟩
  rw [← Function.iterate_add_apply, Nat.div_add_mod, e', ← hk]
  exact sum_is_type_fn _ _ ((it b x).1 hx)

namespace ultrafilter_limit_homomorphism
variable {δ : ℕ} (S : ultrafilter_limit_homomorphism δ)
abbrev element_family_pullback_morphism (n : ℕ) (y : τ → S.algebraic_closure_type) : τ → dual_algebraic_closure_Q := to_int_finsupp n fun i => (y i : Q)
theorem eval_commutes_with_reduction_ae (y : τ → S.algebraic_closure_type) (A : MvPolynomial τ S.algebraic_closure_type) :
    ∀ᶠ n in germ_filter, germ_rep ((eval y A : S.algebraic_closure_type) : Q) n = eval (S.element_family_pullback_morphism n y) (S.lift_mv_poly n A) := by
  rw [S.eval_coe_eq_aeval_coe]; exact S.approx_commutes_with_aeval _ A
theorem vanishing_iff_ae_vanishing {y : τ → S.algebraic_closure_type} {A : MvPolynomial τ S.algebraic_closure_type} : eval y A = 0 ↔ ∀ᶠ n in germ_filter, eval (S.element_family_pullback_morphism n y) (S.lift_mv_poly n A) = 0 := by
  rw [← S.aeval_vanishing_from_eval, ← S.eval_coe_eq_aeval_coe]; exact ZeroMemClass.coe_eq_zero.symm
theorem ultraproduct_point_injectivity {y y' : τ → S.algebraic_closure_type} (h : ∀ᶠ n in germ_filter, S.element_family_pullback_morphism n y = S.element_family_pullback_morphism n y') : y = y' :=
  _root_.funext fun i => Subtype.ext (germ_eq_iff_ae_rep_eq.2 (h.mono fun _ a => congrFun a i))
theorem nonzero_preserved_ae {y : τ → S.algebraic_closure_type} (h : y ≠ 0) : ∀ᶠ n in germ_filter, S.element_family_pullback_morphism n y ≠ 0 :=
  vector_x_one_ne_zero fun z => h (_root_.funext fun i => Subtype.ext (congrFun z i))
theorem lift_component_points_to_ultraproduct [Finite τ] (x : ∀ n, τ → (S.d n).K) : ∃ y : τ → S.algebraic_closure_type, ∀ᶠ n in germ_filter, S.element_family_pullback_morphism n y = (S.d n).σ ∘ x n := by
  obtain ⟨y, h⟩ := germ_finite_surjective fun n => (S.d n).σ ∘ x n
  exact ⟨fun i => ⟨y i, S.eventually_in_range_implies_algebraic_closure (h.mono fun n a => ⟨x n i, (congrFun a i).symm⟩)⟩, h⟩
theorem lin_map_matrix_mul_vec {τ' : Type} [Finite τ'] {F : τ' → MvPolynomial τ S.algebraic_closure_type} {G : ℕ → τ' → MvPolynomial τ dual_algebraic_closure_Q}
    (h : ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (F i) = G n i) (t : τ → S.algebraic_closure_type) :
    ∀ᶠ n in germ_filter, S.element_family_pullback_morphism n (fun i => eval t (F i)) = fun i => eval (S.element_family_pullback_morphism n t) (G n i) := by
  filter_upwards [h, eventually_all.2 fun i => S.eval_commutes_with_reduction_ae t (F i)] with n a b
  exact _root_.funext fun i => (b i).trans (congrArg _ (a i))
theorem scalar_proportionality_from_ae_proportionality {t t' : τ → S.algebraic_closure_type} (t0 : t ≠ 0) (h : ∀ᶠ n in germ_filter, ∃ c : dual_algebraic_closure_Q, S.element_family_pullback_morphism n t' = c • S.element_family_pullback_morphism n t) :
    ∃ c : S.algebraic_closure_type, t' = c • t := by
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun l => ?_⟩
  have : t' l * t i = t' i * t l := Subtype.ext (germ_eq_iff_ae_rep_eq.2 (by
    filter_upwards [h, germ_mul_eventually_mul (t' l : Q) (t i), germ_mul_eventually_mul (t' i : Q) (t l)] with n ⟨c, a⟩ x y
    have u : germ_rep (t' l : Q) n = c * germ_rep (t l : Q) n := congrFun a l
    have v : germ_rep (t' i : Q) n = c * germ_rep (t i : Q) n := congrFun a i
    exact x.trans ((by rw [u, v]; ring : _ = _).trans y.symm)))
  exact ((eq_div_iff i0).2 this).trans (div_mul_eq_mul_div _ _ _).symm
theorem valuation_identity_ae : ∀ᶠ n in germ_filter, ∀ x : finsupp_zmod_p (S.d n).K 1, weighted_sum_sieve_parameters_and_approximation ((S.d n).σ ∘ x) = ht x := by
  obtain ⟨_, E, h, -⟩ := S.fin ∅
  exact h.mono fun n a x => (reduction_valuation_roth.norm_compatible_with_embedding (E n) ((S.d n).σ.codRestrict (E n).F a.1 ∘ x)).trans (normalized_log_height_ring_hom_invariant _ x)
theorem valuation_uniform_small_multiple [Fintype τ] {t : τ → S.algebraic_closure_type} (h : ∀ᶠ n in germ_filter, weighted_sum_sieve_parameters_and_approximation (S.element_family_pullback_morphism n t) ≤ (S.d n).τ) :
    ∃ (c : S.algebraic_closure_type) (y : τ → S.subfield_from_data), t = c • S.subfield_from_data.subtype ∘ y := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, i0⟩ := Function.ne_iff.1 t0
  have k : number_theoretic_transfer (fun n => (S.d n).D) (fun n => (S.d n).τ + (S.d n).U / (δ : ℝ) ^ (S.d n).J) fun i => (t i : Q) :=
    ⟨1, (h.and S.degree_tau_bound_convergence).mono fun n a => by
      rw [Nat.cast_one, one_mul, pow_one]
      exact a.1.trans ((le_add_of_nonneg_right (div_nonneg (zero_le_one.trans (S.d n).one.2) (by positivity))).trans
        (le_mul_of_one_le_left (zero_le_one.trans a.2.2) (Nat.one_le_cast.2 a.2.1)))⟩
  exact ⟨t i, fun l => ⟨t l / t i, Subfield.mem_comap.2 (by rw [map_div₀]; exact (membership_iff_scalar_bounded S.degree_tau_bound_convergence).2 (k.map_div_2 S.degree_tau_bound_convergence l i))⟩,
    _root_.funext fun l => (mul_div_cancel₀ _ i0).symm⟩
theorem index_bound_by_triple_degree (j : ℤ) : ∀ᶠ n in germ_filter, S.tag_of n j < 3 * (S.d n).J := (S.index_shift_eventually j 1).mono fun n h => by omega
theorem index_shift_formula_specialization_and_algebraic_closure_transfer (n j : ℕ) : S.tag_of n j = S.j₀ n + j := by simp only [tag_of]; omega
theorem eventually_decomposition_via_X {j : ℤ} {z : zero_counting_open_domain → S.algebraic_closure_type} (h : z ∈ S.Y j) : ∀ᶠ n in germ_filter, ∃ x ∈ (S.d n).C.X (S.tag_of n j),
    S.element_family_pullback_morphism n (z ∘ .inr) = (S.d n).σ ∘ x ∧ S.element_family_pullback_morphism n (z ∘ .inl) = fun i => eval (S.element_family_pullback_morphism n (z ∘ .inr)) (S.ι n j i) :=
  h.mono fun n ⟨x, a, b⟩ => by
    have k : S.element_family_pullback_morphism n (z ∘ .inr) = (S.d n).σ ∘ x := _root_.funext fun i => congrFun b (.inr i)
    exact ⟨x, a, k, k ▸ _root_.funext fun i => congrFun b (.inl i)⟩
theorem matrix_selector (j : ℤ) (H : ℕ → hermitian_complex_structure dual_algebraic_closure_Q 1) (h : ∀ᶠ n in germ_filter, H n ≠ 0 ∧ ∃ e ≤ n * (S.d n).D, (H n).IsHomogeneous e) :
    ∃ z ∈ S.Y j, ∀ᶠ n in germ_filter, eval (S.element_family_pullback_morphism n (z ∘ .inr)) (H n) ≠ 0 := by
  obtain ⟨x, hx⟩ := almost_everywhere_choice (p := fun n (x : finsupp_zmod_p (S.d n).K 1) => x ∈ (S.d n).C.X (S.tag_of n j) ∧
      eval ((S.d n).σ ∘ x) (H n) ≠ 0) (by
    filter_upwards [h, S.index_bound_by_triple_degree j, germ_filter_cofinite 1] with n ⟨a, e, b, c⟩ l n1
    by_contra z
    refine a (spanning_set_iff_vanishing.1 ((gen_map_ring_hom (S.d n).σ).2 ((S.d n).C.gen _ l.le).1) _ e c (b.trans (Nat.mul_le_mul_left _
      ((Nat.le_mul_of_pos_left _ finrank_pos).trans (Nat.le_self_pow (by omega) _)))) ?_)
    rintro _ ⟨x, u, rfl⟩
    exact by_contra fun v => z ⟨x, u, v⟩)
  obtain ⟨z, hz⟩ := S.lift_component_points_to_ultraproduct fun n => Sum.elim (fun i => eval (x n) (((S.d n).C.C (S.tag_of n j)).ι i)) (x n)
  refine ⟨z, (hx.and hz).mono fun n a => ⟨x n, a.1.1, a.2.trans (_root_.funext fun i => ?_)⟩, (hx.and hz).mono fun n a => ?_⟩
  · cases i
    exacts [(eval_map_ring_hom_height_chain_conjectures _ _ _).symm, rfl]
  · rw [show S.element_family_pullback_morphism n (z ∘ .inr) = (S.d n).σ ∘ x n from _root_.funext fun i => congrFun a.2 (.inr i)]
    exact a.1.2
theorem dense_from_local_complement (rational_point_extension : good_triple_properties) (u : S.unbounded_integral_degree) : eval_separating_set (S.Y 0) := fun G g => by
  obtain ⟨z, a, b⟩ := S.matrix_selector 0 (fun n => bind₁ (S.ι n 0) (S.lift_mv_poly n G)) (by
    filter_upwards [S.nonzero_polynomial_eventually_nonzero_specialization g.1, u.eventually_gt_atTop G.totalDegree, S.index_bound_by_triple_degree 0, germ_filter_cofinite G.totalDegree] with n a b c d
    obtain ⟨nat_index_eq, pair_two_eq_add⟩ := complex_structure_matrix.is_nonzero_homogeneous_intro (S.specialization_preserves_homogeneity g.2 n) a
    have p := S.probability_x n 0
    refine ⟨fun z => b.not_ge ?_, _, (mul_comm _ _).le.trans (Nat.mul_le_mul d ((S.d n).C.le _ c.le)),
      (S.specialization_preserves_homogeneity g.2 n).aeval _ p.hom.1⟩
    rw [← pair_two_eq_add, ← p.hom.2.totalDegree p.prime.ne_zero]
    exact totalDegree_le_of_dvd_of_isDomain (((rational_point_extension _ _ _ _ p).1 _ nat_index_eq).1 z) a)
  refine ⟨z, a, fun e => ((S.vanishing_iff_ae_vanishing.1 e).and ((S.eventually_decomposition_via_X a).and b)).exists.elim fun n ⟨x, ⟨_, _, _, y⟩, w⟩ => w ?_⟩
  rw [eval_bind_one_eq_ev_compose, ← y, x]
theorem exists_nonvanishing_in_Y (j : ℤ) (G : hermitian_complex_structure S.algebraic_closure_type 1) (g : complex_structure_matrix G) : ∃ z ∈ S.Y j, eval (z ∘ .inr) G ≠ 0 := by
  obtain ⟨z, a, b⟩ := S.matrix_selector j (fun n => S.lift_mv_poly n G) (((S.nonzero_polynomial_eventually_nonzero_specialization g.1).and (germ_filter_cofinite G.totalDegree)).mono fun n a =>
    ⟨a.1, _, a.2.trans (Nat.le_mul_of_pos_right _ (S.d n).lam_ge_1), S.specialization_preserves_homogeneity g.2 n⟩)
  exact ⟨z, a, fun e => ((S.vanishing_iff_ae_vanishing.1 e).and b).exists.elim fun n x => x.2 x.1⟩

theorem G_base_constant (j : ℤ) {b : ℕ} (h : ∀ᶠ n in germ_filter, S.m n j ≤ b) : ∃ (m : ℕ) (ι : Fin 3 → hermitian_complex_structure S.algebraic_closure_type 1) (q : hermitian_complex_structure S.algebraic_closure_type 2),
    (m ≤ b ∧ homogeneous_prime_annihilator m ι q) ∧ (∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (ι i) = S.ι n j i) ∧
      ∀ᶠ n in germ_filter, S.lift_mv_poly n q = map (S.d n).σ ((S.d n).C.C (S.tag_of n j)).q := by
  obtain ⟨m, lower_half_digit, hm⟩ := ev_const h
  choose ι hι using fun i => S.lift_mapped_bounded_degree_polynomial_sequence (fun n => ((S.d n).C.C (S.tag_of n j)).ι i)
    (h.mono fun n a => (((S.d n).C.C _).hom.1 i).totalDegree_le.trans a)
  obtain ⟨q, hq⟩ := S.lift_mapped_bounded_degree_polynomial_sequence (fun n => ((S.d n).C.C (S.tag_of n j)).q)
    (h.mono fun n a => ((S.d n).C.C _).hom.2.totalDegree_le.trans a)
  replace hι : ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (ι i) = S.ι n j i := eventually_all.2 hι
  refine ⟨m, ι, q, ⟨lower_half_digit, ⟨fun i => S.homogeneous_of_approx_homogeneous ((hι.and hm).mono fun n a => ?_), S.homogeneous_of_approx_homogeneous ((hq.and hm).mono fun n a => ?_)⟩,
    fun t z => by_contra fun t0 => ?_, primality_reflects_through_infinite_field_map (algebraMap S.algebraic_closure_type Q) (germ_prime_iff_trunc_prime.2 (hq.mono fun n a => ?_)), S.polynomial_equality_iff_eventually_specialization_equality.2 ?_⟩,
    hι, hq⟩
  · rw [a.1, ← a.2]; exact (S.probability_x n j).hom.1 i
  · rw [a.1, ← a.2]; exact (S.probability_x n j).hom.2
  · obtain ⟨n, a, c, d⟩ := ((S.nonzero_preserved_ae t0).and (hι.and (eventually_all.2 fun i => S.vanishing_iff_ae_vanishing.1 (z i)))).exists
    exact a ((S.probability_x n j).nz _ fun i => by rw [← c]; exact d i)
  · change Prime (S.lift_mv_poly n q)
    rw [a]; exact (S.probability_x n j).prime
  · filter_upwards [hι, hq, S.approx_preserves_bind ι q] with n a c d
    rw [d, _root_.funext a, c, (S.probability_x n j).on, lift_mv_poly, map_zero, trunc_zero_is_zero_approximation_germ_main]

theorem frobenius_endomorphism_exists (j : ℤ) : ∃ (φ φ' : E291425.homogeneous_injective_system S.algebraic_closure_type 1) (r : S.algebraic_closure_type), (∀ i, closure_under_ops_analytic_closure_operations S.subfield_from_data (φ'.F i)) ∧ (φ'.F = fun i => C r * φ.F i) ∧
    ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (φ.F i) = map (S.d n).σ (((S.d n).C.φ (S.tag_of n j)).F i) := by
  have st := (S.index_bound_by_triple_degree j).mono fun n => (S.d n).C.step _
  obtain ⟨e, -, he⟩ := ev_const (st.mono fun n a => a.2.1)
  have e0 : 0 < e := (st.and he).exists.elim fun n a => a.2 ▸ Nat.pos_of_mul_pos_right
    (a.1.1 ▸ Nat.mul_pos (zero_lt_two.trans_le S.two) (S.probability_x n j).to_nat_primrec)
  obtain ⟨φ, -, hφ⟩ := S.lift_ideal_generator_with_degree e0 he fun n => (S.d n).C.φ (S.tag_of n j)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : homogeneous_injective_system S.algebraic_closure_type 1 φ.d, ψ.F = φ.F :=
    ⟨⟨φ.F, φ.hom, fun x h => by_contra fun x0 => φ.eval_nonzero x0 (_root_.funext h)⟩, rfl⟩
  have g : field_data (2 * φ.d) ((· ∘ Sum.inr) '' S.Y j : Set (finsupp_zmod_p S.algebraic_closure_type 1)) := spanning_set_iff_vanishing.2 fun G m a _ c => by_contra fun z =>
    (S.exists_nonvanishing_in_Y j G (complex_structure_matrix.is_nonzero_homogeneous_intro a z).1).elim fun y w => w.2 (c _ ⟨y, w.1, rfl⟩)
  obtain ⟨f₁, r, poly_f, hr⟩ := ψ.subset_lemma S.subfield_from_data.subtype (X := {x | ∃ (c : S.algebraic_closure_type) (y : finsupp_zmod_p S.subfield_from_data 1),
      ψ.H_det_one (S.subfield_from_data.subtype ∘ x) = c • S.subfield_from_data.subtype ∘ y}) ((gen_map_ring_hom S.subfield_from_data.subtype).1 (g.smul (by
    rintro _ ⟨z, hz, rfl⟩
    have k : ∀ᶠ n in germ_filter, S.element_family_pullback_morphism n (z ∘ .inr) ≠ 0 ∧ weighted_sum_sieve_parameters_and_approximation (S.element_family_pullback_morphism n (z ∘ .inr)) ≤ (S.d n).τ ∧
        weighted_sum_sieve_parameters_and_approximation (S.element_family_pullback_morphism n fun i => eval (z ∘ .inr) (φ.F i)) ≤ (S.d n).τ := by
      filter_upwards [S.eventually_decomposition_via_X hz, S.index_bound_by_triple_degree j, st, S.valuation_identity_ae, S.lin_map_matrix_mul_vec hφ (z ∘ .inr)] with n ⟨x, a1, a2, _⟩ a3 a_le_t_minus_invR_times_J_with_Q iterated_double_bound_ackermann_five iterate_ack_four_le_ack_six
      obtain ⟨c, c0, hc⟩ := a_le_t_minus_invR_times_J_with_Q.2.2.1 x a1
      have lo := (S.d n).low _ a3.le x a1
      rw [iterate_ack_four_le_ack_six, a2]
      refine ⟨fun w => lo.1 (_root_.funext fun i => (map_eq_zero _).1 (congrFun w i)), (iterated_double_bound_ackermann_five x).trans_le lo.2, ?_⟩
      exact ((congrArg weighted_sum_sieve_parameters_and_approximation (homogeneous_injective_system.matrix_apply_map_commute _ (S.d n).σ x)).trans ((iterated_double_bound_ackermann_five _).trans (normalized_log_height_scalar_invariant _ c0).symm)).trans_le
        ((S.d n).low _ a3 _ hc).2
    obtain ⟨c, y, e1⟩ := S.valuation_uniform_small_multiple (k.mono fun _ a => a.2.1)
    obtain ⟨c', y', e2⟩ := S.valuation_uniform_small_multiple (k.mono fun _ a => a.2.2)
    have c0 : c ≠ 0 := fun w => (k.and (germ_zero_eventually_zero (K := dual_algebraic_closure_Q))).exists.elim fun n a => a.1.1 (by
      rw [e1, w, zero_smul]; exact _root_.funext fun _ => a.2)
    have phi_preserves_sum_condition : S.subfield_from_data.subtype ∘ y = c⁻¹ • (z ∘ .inr) := by rw [e1, inv_smul_smul₀ c0]
    rw [← hψ] at e2
    exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨c⁻¹ ^ φ.d * c', y', by rw [phi_preserves_sum_condition, homogeneous_injective_system.eval_pair_smul, mul_smul, ← e2]; rfl⟩, phi_preserves_sum_condition⟩))) fun _ h => h
  rw [hψ] at hr
  exact ⟨φ, ⟨fun i => C r * φ.F i, φ.d, φ.d_pos, fun i => (φ.hom i).C_mul r, fun y h => φ.factorial_from_nonvanishing y fun i =>
    (mul_eq_zero.1 (by simpa only [map_mul, eval_C] using h i)).resolve_left poly_f⟩, r,
    fun i α => by change (C r * φ.F i).coeff α ∈ _; rw [← hr, coeff_map]; exact Subtype.mem _, rfl, hφ⟩

variable {S} {f : E291425.homogeneous_injective_system S.algebraic_closure_type 2} (hf : S.converges_to_delta f)
include hf
theorem converges_to_delta.hensel_derivative_val_one_factorization (j : ℕ) {ι ι' : Fin 3 → hermitian_complex_structure S.algebraic_closure_type 1} {m : ℕ} (hm : ∀ i, (ι' i).IsHomogeneous m)
    (h : ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (ι i) = S.ι n j i) (h' : ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (ι' i) = S.ι n (j + 1 : ℕ) i) :
    ∃ φ : E291425.homogeneous_injective_system S.algebraic_closure_type 1, (∀ i, closure_under_ops_analytic_closure_operations S.subfield_from_data (φ.F i)) ∧ ∃ c : S.algebraic_closure_type, ∀ i, φ.pull (ι' i) = C c * bind₁ ι (f.F i) := by
  obtain ⟨φ, φ', r, a1, a2, a3⟩ := S.frobenius_endomorphism_exists j
  obtain ⟨c, hc⟩ := almost_everywhere_choice ((S.index_bound_by_triple_degree j).mono fun n a => ((S.d n).C.step _ a).2.2.2)
  obtain ⟨γ, hγ⟩ := S.lift_component_points_to_ultraproduct fun n (_ : Unit) => c n
  refine ⟨φ', a1, r ^ m * γ (), fun i => ?_⟩
  have k : bind₁ φ.F (ι' i) = C (γ ()) * bind₁ ι (f.F i) := S.polynomial_equality_iff_eventually_specialization_equality.2 (by
    filter_upwards [h, h', a3, hc, hγ, hf.2, S.approx_preserves_bind φ.F (ι' i), S.block_matrix_mul_lattice_reduction_congruence (C (γ ())) (bind₁ ι (f.F i)),
      S.approx_preserves_constant_embedding (τ := Fin (1 + 1)) (γ ()), S.approx_preserves_bind ι (f.F i)] with n box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance p_adic_quotient_comp h_bound_le_threshold implies_nine_le nine_le_witness
    have := congrArg (map (S.d n).σ) (complex_expression_le_bound i)
    rw [map_mul, map_bind₁, map_bind₁, map_C] at this
    rw [p_adic_quotient_comp, h_bound_le_threshold, implies_nine_le, nine_le_witness, _root_.funext box_power, box_scalar_multiple, _root_.funext card_le_two_pow_threshold, poly_struct_invariance, show germ_rep (γ () : Q) n = (S.d n).σ (c n) from congrFun bound_le_two_pow_threshold (),
      ultrafilter_limit_homomorphism.ι, show S.tag_of n (j + 1 : ℕ) = S.tag_of n j + 1 by rw [index_shift_formula_specialization_and_algebraic_closure_transfer, index_shift_formula_specialization_and_algebraic_closure_transfer, add_assoc]]
    exact this)
  rw [E291425.homogeneous_injective_system.pull, a2, map_mul, map_pow, mul_assoc, ← k]
  exact E291425.aeval_smul_homogeneous_valuation_ring_hom_properties_8 (hm i) (C r) φ.F
theorem converges_to_delta.precompose_injective {l : ℕ} {Z : Finset (hermitian_complex_structure S.algebraic_closure_type 2)} (integral_operator_analytic : 0 < l) (ne : Z.Nonempty) (G_composition : ∀ G ∈ Z, complex_structure_matrix G)
    (inv : ∀ y, (∀ G ∈ Z, eval y G = 0) ↔ ∀ G ∈ Z, eval ((f.pow l).primrec_fst_of_tuple y) G = 0) : ∀ᶠ n in germ_filter, ∀ x,
      (∀ G ∈ Z, eval x (S.lift_mv_poly n G) = 0) → finite_preimage_x (S.d n).f (S.d n).σ n x := by
  classical
  obtain ⟨G₀, g_at_base⟩ := ne
  obtain ⟨H, h1, h2⟩ : ∃ H, complex_structure_matrix H ∧ ∀ r ∈ Finset.range l, (f.pow r).pull G₀ ∣ H :=
    ⟨_, Finset.prod_induction (fun r => (f.pow r).pull G₀) complex_structure_matrix (fun _ _ => complex_structure_matrix.mul)
      (complex_structure_matrix.is_nonzero_homogeneous_intro (isHomogeneous_one _ _) one_ne_zero).1 fun r _ => ((f.pow r).pull_preserves_irreducibility_and_degree (G_composition _ g_at_base)).1,
      fun r => Finset.dvd_prod_of_mem _⟩
  have ap : ∀ (y : Fin 3 → S.algebraic_closure_type) G, eval y ((f.pow l).pull G) = eval ((f.pow l).primrec_fst_of_tuple y) G := fun y G => (f.pow l).pull_aeval_commute y G
  filter_upwards [S.nonzero_polynomial_eventually_nonzero_specialization h1.1, germ_filter_cofinite H.totalDegree, (eventually_all_finset Z).2 fun G _ => hf.pull l G,
    (eventually_all_finset _).2 fun r (_ : r ∈ Finset.range l) => hf.pull r G₀,
    (eventually_all_finset _).2 fun r s => germ_divisibility_iff_trunc_divisibility.1 (_root_.map_dvd (map (algebraMap S.algebraic_closure_type Q)) (h2 r s)),
    (eventually_all_finset Z).2 fun G s => S.alg_indep_elim (Z := Z) (A := (f.pow l).pull G) fun y h => (ap y G).trans ((inv y).1 h G s),
    (eventually_all_finset Z).2 fun G s => S.alg_indep_elim (Z := Z.image (f.pow l).pull) (A := G) fun y h =>
      (inv y).2 (fun G' s' => (ap y G').symm.trans (h _ (Finset.mem_image_of_mem _ s'))) G s] with n box_power box_scalar_multiple card_le_two_pow_threshold complex_expression_le_bound bound_le_two_pow_threshold poly_struct_invariance p_adic_quotient_comp x hx g
  refine g ⟨_, _, box_power, S.specialization_preserves_homogeneity h1.2 n, box_scalar_multiple, fun y ⟨_, a, b, c, e⟩ nz => nz ?_⟩
  obtain ⟨r, r1, r2⟩ := periodic_invariant_orbit_reachability (Z := fun y => ∀ G ∈ Z, eval y (S.lift_mv_poly n G) = 0) integral_operator_analytic
    (fun y => ⟨fun h G s => (card_le_two_pow_threshold G s y).symm.trans (poly_struct_invariance G s y h), fun h G s => p_adic_quotient_comp G s y
      (Finset.forall_mem_image.2 fun G' s' => (card_le_two_pow_threshold G' s' y).trans (h G' s'))⟩)
    (fun c y h G s => by rw [eval_smul_homogeneous_height_chain_conjectures (S.specialization_preserves_homogeneity (G_composition G s).2 n), h G s, mul_zero])
    (fun c y => ⟨c ^ δ, _root_.funext fun i => by
      have := eval_smul_homogeneous_height_chain_conjectures (((S.d n).f.hom i).map (S.d n).σ) c y
      rw [eval_map, eval_map] at this
      exact this⟩) hx e
  exact zero_dvd_iff.1 (((complex_expression_le_bound r (Finset.mem_range.2 r1) y).trans (r2 _ g_at_base)).symm.dvd.trans
    (_root_.map_dvd (eval y) (bound_le_two_pow_threshold r (Finset.mem_range.2 r1))))
theorem converges_to_delta.one_2 (j : ℤ) {ι : Fin 3 → hermitian_complex_structure S.algebraic_closure_type 1} (h : ∀ᶠ n in germ_filter, ∀ i, S.lift_mv_poly n (ι i) = S.ι n j i) : One f ι := by
  intro l Z integral_operator_analytic ne G_composition inv t t' t0 z
  rcases eq_or_ne t' 0 with rfl | t1
  · exact ⟨0, (zero_smul _ _).symm⟩
  have k : ∀ t : Fin 2 → S.algebraic_closure_type, (∀ G ∈ Z, eval (fun i => eval t (ι i)) G = 0) → ∀ᶠ n in germ_filter,
      finite_preimage_x (S.d n).f (S.d n).σ n (((S.d n).C.C (S.tag_of n j)).scaled_y0 (S.element_family_pullback_morphism n t)) := fun t z => by
    filter_upwards [hf.precompose_injective integral_operator_analytic ne G_composition inv, S.lin_map_matrix_mul_vec h t, (eventually_all_finset Z).2 fun G s => S.vanishing_iff_ae_vanishing.1 (z G s)] with n a b c
    rw [b] at c
    rw [← S.eq_scaled_up]
    exact a _ c
  refine S.scalar_proportionality_from_ae_proportionality t0 ?_
  filter_upwards [S.index_bound_by_triple_degree j, S.nonzero_preserved_ae t0, S.nonzero_preserved_ae t1, k t fun G s => (z G s).1, k t' fun G s => (z G s).2] with n a b c d e
  exact (S.d n).C.one _ a.le _ _ b c d e
end ultrafilter_limit_homomorphism

theorem good_triple_dichotomy_consequence : implication_to_bound_result := fun rational_point_extension fx δ S f hf => by
  refine ⟨S.dense_from_local_complement rational_point_extension, fun u => ?_⟩
  obtain ⟨b, hb⟩ := not_forall.1 (mt tendsto_atTop.2 u)
  choose m ι q a1 a2 a3 using fun j : ℕ => S.G_base_constant j (b := δ * b) (((S.shift_join j).and (germ_filter_complement hb)).mono fun n a => by
    have := (not_le.1 a.2).le
    rw [ultrafilter_limit_homomorphism.m, show S.tag_of n 0 = S.j₀ n from S.index_shift_formula_specialization_and_algebraic_closure_transfer n 0] at this
    rw [ultrafilter_limit_homomorphism.m, S.index_shift_formula_specialization_and_algebraic_closure_transfer]
    exact a.1.2.2.trans (Nat.mul_le_mul_left _ this))
  choose φ box_power box_scalar_multiple using fun j => hf.hensel_derivative_val_one_factorization j (a1 (j + 1)).2.hom.1 (a2 j) (a2 (j + 1))
  refine ⟨δ * b, m, ι, q, φ, ⟨a1, fun j => (box_scalar_multiple j).imp fun c e i => (e i).trans
    (congrArg (fun A => C c * bind₁ (ι j) A) (map_id _).symm)⟩, box_power, fun i j d => ?_, fun j => hf.one_2 j (a2 j),
    fun j => ⟨fun z hz => S.ultraproduct_point_injectivity ?_, S.exists_nonvanishing_in_Y j⟩, fun j => fx δ S f hf j⟩
  · obtain ⟨n, c1, ⟨c2, matrix_divisibility_implies_subspace_preservation⟩, four_element_fin_vector, shifted_cl_index⟩ := ((germ_divisibility_iff_trunc_divisibility.1 (_root_.map_dvd (map (algebraMap S.algebraic_closure_type Q)) d)).and
      (((a3 i).and (a3 j)).and ((S.index_bound_by_triple_degree i).and (S.index_bound_by_triple_degree j)))).exists
    have := (S.d n).C.ne _ four_element_fin_vector.le _ shifted_cl_index.le (divisibility_reflects_through_infinite_field_map (S.d n).σ (by rw [← c2, ← matrix_divisibility_implies_subspace_preservation]; exact c1))
    rw [S.index_shift_formula_specialization_and_algebraic_closure_transfer, S.index_shift_formula_specialization_and_algebraic_closure_transfer] at this
    omega
  · filter_upwards [S.eventually_decomposition_via_X hz, S.lin_map_matrix_mul_vec (a2 j) (z ∘ .inr)] with n ⟨_, _, _, x⟩ y using x.trans y.symm

end
end height_chain_conjectures.approximation_germ_main
