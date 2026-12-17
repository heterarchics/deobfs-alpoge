import Proofs.algebraic_independence_height
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace height_chain_conjectures.K
open MvPolynomial Module
open E291425 (dual_algebraic_closure_Q)
open reduction_valuation_roth (witt_ideal Over value_group_of_family)
open reduction_valuation_roth.D reduction_valuation_roth.zeta_theta_valuation_subring Set
variable {N L W c₀ p₀ : ℕ}
theorem pow_le_pow_of_le_exponent_algebraic_independence_heights_3 (h : 2 ≤ W) {a b : ℕ} (k : a ≤ b) : W ^ a ≤ W ^ b := Nat.pow_le_pow_right (by omega) k
theorem sum_le_exp_ge_two (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a < c ∧ b < c) : x + y ≤ W ^ c := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt k.1)
  have := p.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (Nat.le_of_lt_succ k.1))
  have := q.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (Nat.le_of_lt_succ k.2))
  rw [pow_succ]; nlinarith
theorem submodule_power_mul (h : 2 ≤ W) {x y a b c : ℕ} (p : x ≤ W ^ a) (q : y ≤ W ^ b) (k : a + b ≤ c) : x * y ≤ W ^ c :=
  (Nat.mul_le_mul p q).trans ((pow_add W a b).ge.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h k))
theorem power_le_exp_ge_two (h : 2 ≤ W) {x a b c : ℕ} (p : x ≤ W ^ a) (k : a * b ≤ c) : x ^ b ≤ W ^ c :=
  (Nat.pow_le_pow_left p b).trans ((pow_mul W a b).ge.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h k))
theorem two_le_power (h : 2 ≤ W) {a : ℕ} (k : 1 ≤ a) : 2 ≤ W ^ a := h.trans (Nat.le_self_pow (by omega) W)
namespace parameter_conditions
variable (w : parameter_conditions N L W c₀ p₀) {I : Type} (cc : I → w.μ.X → dual_algebraic_closure_Q) (ε : ℝ)
def fin_measurable (j : ℕ) (t : Fin (w.n j)) : (Fin N → dual_algebraic_closure_Q) → dual_algebraic_closure_Q := commute_with_ring_hom (w.f' j) (w.A j t) (w.m j)
def approx_def (j : ℕ) : clifford_algebra_relations N := fun a b => ∀ t i, w.μ.weight_of_pair (cc i) (w.fin_measurable j t) a b ≤ ε
def approximates_approximation_germ_main (j n : ℕ) : clifford_algebra_relations N := fun a b => (∃ a₀ b₀, w.Dg a₀ b₀ ∧ a = orbit_action w.f 0 a₀ j) ∧ density_condition_good_points_density w.f' j n b ∧
  vector_height (orbit_action w.f' j b n) ≤ w.U + w.U ∧ ∀ i < n, w.approx_def cc ε (j + i) (orbit_action w.f j a i) (orbit_action w.f' j b i)
def injectivity_condition_2 : Prop := ∀ j < L, ∀ a₀ b₀, w.Dg a₀ b₀ → ∀ y y', den (w.f' j) y ≠ 0 → den (w.f' j) y' ≠ 0 →
  H_det_one (w.f' j) y = H_det_one (w.f' j) y' → w.approx_def cc ε j (orbit_action w.f 0 a₀ j) y → w.approx_def cc ε j (orbit_action w.f 0 a₀ j) y' → y = y'
structure indexing_structure [Fintype I] (e : ℕ) : Prop where
  s : construction_data_foundations w.f L W w.U
  s' : construction_data_foundations w.f' L W w.U
  e1 : c₀ + 2 ≤ e
  mem : ∀ i x, cc i x ∈ w.E
  card : W ^ c₀ * Fintype.card I ≤ W ^ e
  T_uniqueness : w.injectivity_condition_2 cc (1 / (W ^ e : ℕ) + 1 / (W ^ e : ℕ))
theorem evaluation_covering (h : 2 ≤ W) {j : ℕ} (hj : j < L) (t) {e : ℕ} (he : c₀ + 2 ≤ e) :
    test_data w.E (W ^ e) (w.fin_measurable j t) (polynomial_hom_add_variable (w.f' j) 0 ^ w.m j) :=
  have d := w.deg j hj
  have k := w.local_ring_lift_condition j hj
  ⟨w.A j t, (k.2.2.2 t).1, pow_mem (S := coeffs_in_subring_algebraic_independence_heights_3 w.E _) (bind_first_poly_irreducible d.2.2.2 0) _, (k.2.2.2 t).2.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)),
    (totalDegree_pow _ _).trans (submodule_power_mul h k.2.1 ((bind_first_poly_degree_bound _ _).trans (d.2.2.1.trans_le d.2.1)) he),
    fun y _ => by rw [map_pow]; exact congrArg (_ / · ^ _) (eval_as_cons _ _ y).symm⟩
theorem threshold_bound_indexing_construction (h : 2 ≤ W) {e : ℕ} (he : c₀ + 1 ≤ e) : w.U + w.U ≤ w.θ * (W ^ e : ℕ) := by
  have t : 0 < w.θ := pos_of_mul_pos_left (one_pos.trans_le (w.hU.1.trans w.hU.2)) (by positivity)
  have : ((W ^ c₀ + W ^ c₀ : ℕ) : ℝ) ≤ (W ^ e : ℕ) := Nat.cast_le.2 (sum_le_exp_ge_two h le_rfl le_rfl ⟨he, he⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left this t.le)
  push_cast; linarith [w.hU.2]
theorem existence_of_indexing_indexing_construction (hq : cubic_height_bound) (conditional_select : vector_non_degeneracy_from_large_set) (inverse_determinant_scalar : mu_valuation_properties) (h : 2 ≤ W) (hp : W ^ c₀ ≤ p₀) :
    ∃ (I : Type) (_ : Fintype I) (cc : I → w.μ.X → dual_algebraic_closure_Q), w.indexing_structure cc (8 * (c₀ + 2)) := by
  haveI := w.fin
  have u := w.threshold_bound_indexing_construction h (e := c₀ + 2) (by omega)
  have u1 := w.hU.1
  have least_value_vanishing : 4 ≤ W ^ (c₀ + 2) := submodule_power_mul h (two_le_power h le_rfl) (two_le_power h le_rfl) (by omega)
  obtain ⟨cc, c1, c2⟩ := existence_of_approximation_coefficients conditional_select inverse_determinant_scalar w.μ w.finrank_conditions.2 N least_value_vanishing (by linarith)
  refine ⟨_, _, cc, ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => ⟨(w.deg j k).1, (w.deg j k).2.1⟩, fun j k a => (w.cr j k a).1⟩,
    ⟨h, u1, fun a => (hq.2.1 N a).1, fun j k => (w.deg j k).2.2.1 ▸ ⟨(w.deg j k).1, (w.deg j k).2.1⟩,
      fun j k a => (w.cr j k a).2⟩, by omega, c1, submodule_power_mul h le_rfl ((Fintype.card_fin _).trans_le (sum_le_exp_ge_two h (submodule_power_mul h
        (two_le_power h le_rfl) (power_le_exp_ge_two h le_rfl le_rfl) le_rfl) (pow_zero W).ge (c := 4 * c₀ + 10) (by omega))) (by omega),
    fun j hj a₀ b₀ d y y' n n' e k k' => ?_⟩
  obtain ⟨-, o, d⟩ := w.dg _ _ d
  obtain ⟨-, -, d1, d2, d3⟩ := d j hj.le
  have o := o j hj
  rw [zero_add] at o
  have le : 1 / ((W ^ (8 * (c₀ + 2)) : ℕ) : ℝ) + 1 / (W ^ (8 * (c₀ + 2)) : ℕ) ≤ 1 / ((W ^ (c₀ + 2) : ℕ) : ℝ) ^ 7 := by
    have p : (4 : ℝ) ≤ (W ^ (c₀ + 2) : ℕ) := by exact_mod_cast least_value_vanishing
    rw [mul_comm 8, pow_mul, Nat.cast_pow _ 8, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), pow_succ _ 7]
    nlinarith [pow_pos (show (0 : ℝ) < (W ^ (c₀ + 2) : ℕ) by linarith) 7]
  obtain ⟨x, hx⟩ := c2 (Fin (w.n j) × Bool) Finset.univ (fun p => w.fin_measurable j p.1) _ _ (fun p => cond p.2 y' y)
    (by simpa using submodule_power_mul h (w.local_ring_lift_condition j hj).1 (two_le_power h le_rfl) (by omega)) d2 fun p _ =>
      ⟨div_mem (eval_preserves_E ((w.local_ring_lift_condition j hj).2.2.2 _).1 fun l => (d1 l).2) (pow_mem ((congrArg (· ∈ w.E) (eval_as_cons _ 0 _)).mp
        (eval_preserves_E (bind_first_poly_irreducible (w.deg j hj).2.2.2 0) fun l => (d1 l).2)) _), div_ne_zero (d3 hj _).1 (pow_ne_zero _ o),
        (d3 hj _).2.trans (by linarith), fun i => le_trans (by rcases p with ⟨t, _ | _⟩; exacts [k t i, k' t i]) le⟩
  exact (w.local_ring_lift_condition j hj).2.2.1 _ (w.μ.nonarchimedean_valuation_sum_bound x) (fun m a b => w.μ.int x m a (b.trans hp)) y y' n n' e fun t =>
    ⟨_, hx (t, false) (Finset.mem_univ _), hx (t, true) (Finset.mem_univ _)⟩
variable {w cc ε} {j n : ℕ} {a b : Fin N → dual_algebraic_closure_Q}
theorem approximates_approximation_germ_main.left (h : w.approximates_approximation_germ_main cc ε j n a b) (k : j + n ≤ L) : density_condition_good_points_density w.f j n a ∧ vector_height (orbit_action w.f j a n) ≤ w.U + w.U := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, -⟩ := h
  obtain ⟨o, -, d⟩ := w.dg _ _ d
  have := o.shift k
  have e := (d _ k).1
  rw [iterate_shift_composition] at e
  rw [zero_add] at this e
  exact ⟨this, by linarith [w.hU.1]⟩
theorem approximates_approximation_germ_main.shift (s : construction_data_foundations w.f' L W w.U) (h : w.approximates_approximation_germ_main cc ε j n a b) (k : j + n ≤ L) {i t : ℕ} (l : i + t ≤ n) :
    w.approximates_approximation_germ_main cc ε (j + i) t (orbit_action w.f j a i) (orbit_action w.f' j b i) := by
  obtain ⟨⟨a₀, b₀, d, rfl⟩, o, e, c⟩ := h
  refine ⟨⟨a₀, b₀, d, by rw [iterate_shift_composition, zero_add]⟩, o.shift l, ?_, fun u hu => ?_⟩
  · rw [← iterate_shift_composition]; exact s.height_bound_at_all_prefixes (zero_le_one.trans s.one) k o e l
  · rw [← iterate_shift_composition (j := j), ← iterate_shift_composition (j := j), add_assoc]; exact c _ (by omega)
theorem approximates_approximation_germ_main.le (s : construction_data_foundations w.f' L W w.U) (h : w.approximates_approximation_germ_main cc ε j n a b) (k : j + n ≤ L) {t : ℕ} (l : t ≤ n) : w.approximates_approximation_germ_main cc ε j t a b :=
  h.shift s k (i := 0) (by omega)
theorem denominator_equality (w : parameter_conditions N L W c₀ p₀) (k : j + n ≤ L) : (iterate_system w.f' j n).d = (iterate_system w.f j n).d :=
  degree_preserved_under_replacement fun i _ => (w.deg _ (by omega)).2.2.1
end parameter_conditions
theorem value_preservation {f : ℕ → E291425.homogeneous_injective_system dual_algebraic_closure_Q N} {j n : ℕ} {b b' : Fin N → dual_algebraic_closure_Q} (e : H_det_one (f j) b = H_det_one (f j) b')
    (d : den (f j) b' ≠ 0) (o : density_condition_good_points_density f j (n + 1) b) : density_condition_good_points_density f j (n + 1) b' ∧ orbit_action f j b' (n + 1) = orbit_action f j b (n + 1) := by
  have k : ∀ t, orbit_action f j b' (t + 1) = orbit_action f j b (t + 1) := fun t => by
    induction t with
    | zero => exact e.symm
    | succ t ih => exact congrArg (H_det_one _) ih
  refine ⟨fun i hi => ?_, k n⟩
  cases i with
  | zero => exact d
  | succ i => rw [k]; exact o _ hi
def inductive_hypothesis (N e n κ m : ℕ) : Prop := ∀ L W c₀ p₀ (w : parameter_conditions N L W c₀ p₀) (I : Type) [Fintype I] (cc : I → w.μ.X → dual_algebraic_closure_Q), w.indexing_structure cc e →
  ∀ j, j + n ≤ L → bounded_height_property_algebraic_independence_heights_3 (divisibility_at_point (w.approximates_approximation_germ_main cc (1 / (W ^ e : ℕ)) j n) (W ^ κ)) m
theorem inductive_step_algebraic_independence_heights_3 (g1 : ideal_dimension_formula) (int : polynomial_transfer_property) (dom : filter_map_eval_ratio) (deg : cocycle_vanishing) (fix : unique_fixed_point_nearby) (precompose_injective : log_determinant_comparison_inequality) {e n κ m : ℕ} (hm : N ≤ m) (hκ : 1 ≤ κ)
    (H : inductive_hypothesis N e n κ (m + 1)) : ∃ n' κ', 1 ≤ κ' ∧ inductive_hypothesis N e n' κ' m := by
  obtain ⟨c₁, g1⟩ := separation_degree_bound g1 N
  obtain ⟨c₂, nb⟩ := main_degree_bound_existence_algebraic_independence_heights_3 deg dom fix N
  obtain ⟨c₃, precompose_injective⟩ := main_diophantine_approximation_algebraic_independence_heights_3 precompose_injective N
  obtain ⟨c₄, co⟩ := main_perturbation_existence int dom N
  obtain ⟨a, a_prime_decomposition⟩ : ∃ a, a = κ * c₂ + 1 := ⟨_, rfl⟩
  obtain ⟨n₁, en⟩ : ∃ a, a = e * c₃ := ⟨_, rfl⟩
  obtain ⟨t, cylinder_indicator⟩ : ∃ t, t = κ + e + 2 * (n₁ + 1) * c₃ + 4 := ⟨_, rfl⟩
  refine ⟨a + n + (n₁ + 1), t * c₄ + t + 2 * a + 1 + κ * c₁ + 1, by omega, fun L W c₀ p₀ w I _ cc B j hj Ω _ _ _ ξ η i o => ?_⟩
  haveI := w.fin
  have h := B.s.two
  have iterated_tower_bounds := two_le_power h hκ
  by_contra! r
  replace r : ((m + 1 : ℕ) : ℕ∞) ≤ rank_in_subset dual_algebraic_closure_Q (Sum.elim ξ η) := Order.add_one_le_of_lt r
  have H := H L W c₀ p₀ w I cc B
  have g_at_base := g1 _ (W ^ (t * c₄ + t + 2 * a + 1)) _ _ Ω ξ η iterated_tower_bounds ((H j (by omega)).top i (o.vanishing_lifting (fun _ _ p => p.le B.s' hj
    (by omega)) (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega))) r) (fun _ _ p => p.le B.s' hj (by omega))
    (o.vanishing_lifting (fun _ _ p => p) (sum_le_exp_ge_two h le_rfl (power_le_exp_ge_two h le_rfl le_rfl) (by omega)))
  obtain ⟨one_le_I1, one_le_two_pow_nat⟩ := g_at_base.domain_membership fun _ _ p => ⟨(p.left hj).1, p.2.1⟩
  have tag_of : ∀ s ≤ a, approximation_existence_algebraic_independence_heights_3 (orbit_action w.f j ξ s) (orbit_action w.f' j η s) (W ^ (t * c₄ + t)) (w.approximates_approximation_germ_main cc _ (j + s) (n + (n₁ + 1))) ∧
      period_lift_condition (orbit_action w.f j ξ s) ∧ ((m + 1 : ℕ) : ℕ∞) ≤ rank_in_subset dual_algebraic_closure_Q (Sum.elim (orbit_action w.f j ξ s) (orbit_action w.f' j η s)) ∧
      Top (divisibility_at_point (w.approximates_approximation_germ_main cc (1 / (W ^ e : ℕ)) (j + s) n) (W ^ κ)) (Sum.elim (orbit_action w.f j ξ s) (orbit_action w.f' j η s)) := fun s hs => by
    have l : s ≤ a + n + (n₁ + 1) := by omega
    have g := approximation_existence_algebraic_independence_heights_3.push (w.denominator_equality (j := j) (n := s) (by omega)) (g_at_base.mono (fun _ _ p => p) (submodule_power_mul h le_rfl (submodule_power_mul h
      (two_le_power h le_rfl) (B.s.product_degree_bounds_product_degree_height_induction (by omega)).2 le_rfl) (a := t * c₄ + t) (by omega))) (one_le_I1.le l).iterate_system.1 (one_le_two_pow_nat.le l).iterate_system.1
      (P' := w.approximates_approximation_germ_main cc _ (j + s) (n + (n₁ + 1))) fun x y p => ⟨((p.left hj).1.le l).iterate_system.1, (p.2.1.le l).iterate_system.1, by
        rw [((p.left hj).1.le l).iterate_system.2, (p.2.1.le l).iterate_system.2]; exact p.shift B.s' hj (by omega)⟩
    rw [(one_le_I1.le l).iterate_system.2, (one_le_two_pow_nat.le l).iterate_system.2] at g
    have i' := degree_eq_iff_fin_N.2 ((degree_eq_iff_fin_N.1 i).trans (degree_monotone_in_range (range_subset_algebraic_closure dom (one_le_I1.le l))))
    have r' := r.trans (degree_monotone_in_range (range_subset_sum_elim (range_subset_algebraic_closure dom (one_le_I1.le l)) (range_subset_algebraic_closure dom (one_le_two_pow_nat.le l))))
    exact ⟨g, i', r', (H _ (by omega)).top i' (g.mono (fun _ _ p => p.le B.s' (by omega) (by omega))
      (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega))).on r'⟩
  obtain ⟨s, hs, η', parameter_y_at_least_one, y2, h_zero_set_cover⟩ := nb _ _ w.f w.f' j a Ω ξ η iterated_tower_bounds (fun _ h => h.1) (one_le_I1.le (by omega)) (one_le_two_pow_nat.le (by omega))
    (tag_of a le_rfl).2.2.2 (lt_of_lt_of_le (by norm_cast; omega) (tag_of a le_rfl).2.2.1)
    ((power_le_exp_ge_two h le_rfl le_rfl).trans_lt ((Nat.pow_lt_pow_right h (by omega)).trans_le (B.s'.product_degree_bounds_product_degree_height_induction (by omega)).1))
  obtain ⟨g, i', -, prod_type_decidable⟩ := tag_of s hs.le
  have h_three_le_two_pow := one_le_two_pow_nat s (by omega)
  have l1 : j + s + (n₁ + 1) ≤ L := by omega
  have sum_type_cardinality_bound : j + s + (n + (n₁ + 1)) ≤ L := by omega
  have H1_pi_plus_terms_le_exp_T : j + s < L := by omega
  replace g := g.mono (fun _ _ p => p.le B.s' sum_type_cardinality_bound (Nat.le_add_left _ n)) le_rfl
  have d := B.s.product_degree_bounds_product_degree_height_induction l1
  have d' := power_le_exp_ge_two h d.2 (b := c₃) le_rfl
  have e1 := B.e1
  have sum_is_type_fn : ∀ x y, w.approximates_approximation_germ_main cc (1 / (W ^ e : ℕ)) (j + s) (n₁ + 1) x y → cost_structure (iterate_system w.f (j + s) (n₁ + 1)) (w.U + w.U) x :=
    fun x y p => B.s.sum_is_type_fn l1 (p.left l1).1 (p.left l1).2
  obtain ⟨q, field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := precompose_injective _ _ _ _ w.μ _ _ Ω _ _ (W ^ e) _ (1 / (W ^ e : ℕ)) (Fin (w.n (j + s)) × I) (fun p => cc p.2)
    (fun p => w.fin_measurable _ p.1) (two_le_power h (by omega)) ((power_le_exp_ge_two h le_rfl (by omega)).trans d.1) (w.denominator_equality l1)
    (w.finrank_conditions.1.trans (Nat.le_self_pow (by omega) W)) (by linarith [w.hU.1]) (w.threshold_bound_indexing_construction h (by omega)) i'
    (fun p => ⟨_, w.evaluation_covering h H1_pi_plus_terms_le_exp_T p.1 e1, by rw [map_pow, eval_as_cons]; exact pow_ne_zero _ h_three_le_two_pow⟩)
    (g.mono (fun x y p => ⟨sum_is_type_fn x y p, B.s'.sum_is_type_fn l1 p.2.1 p.2.2.1, fun u => p.2.2.2 0 (by omega) u.1 u.2⟩)
      (d'.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega))))
  rw [Fintype.card_prod, Fintype.card_fin] at field_extension_valuation_closure
  obtain ⟨ρ, r1, r2, real_inequality_convexity⟩ := co (W ^ t) _ _ Ω _ _ η' q (two_le_power h (by omega)) (fun _ p => p.1.trans (pow_le_pow_of_le_exponent_algebraic_independence_heights_3 h (by omega)))
    (sum_le_exp_ge_two h (field_extension_valuation_closure.trans (submodule_power_mul h ((Nat.mul_le_mul_right _ (w.local_ring_lift_condition _ H1_pi_plus_terms_le_exp_T).1).trans B.card) d' le_rfl))
      (submodule_power_mul h (two_le_power h le_rfl) (B.s'.deg _ H1_pi_plus_terms_le_exp_T).2 le_rfl) (by omega)) prod_type_decidable h_three_le_two_pow parameter_y_at_least_one y2 h_zero_set_cover existence_of_t_and_pi
  obtain ⟨x, y, p, nat_index_eq, pair_two_eq_add⟩ := g ρ (r1.trans (power_le_exp_ge_two h le_rfl (by omega))) r2
  obtain ⟨y', term_one_x, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound_2⟩ := real_inequality_convexity x y nat_index_eq pair_two_eq_add (p.2.1 0 (by omega))
  obtain ⟨value_preservation_2, h_value_pres⟩ := value_preservation convexity_bound_2 four_vector_interleave p.2.1
  have := ev_negation_identity x y' total_scale power_p_minus_one_in_closure (sum_is_type_fn x y p) (B.s'.sum_is_type_fn l1 value_preservation_2 (h_value_pres ▸ p.2.2.1))
  obtain ⟨⟨a₀, b₀, dg, rfl⟩, p1, -, p2⟩ := p
  exact term_one_x (B.T_uniqueness _ H1_pi_plus_terms_le_exp_T a₀ b₀ dg y y' (p1 0 (by omega)) four_vector_interleave convexity_bound_2
    (fun u v => (p2 0 (by omega) u v).trans (le_add_of_nonneg_right (by positivity))) fun u v => this (u, v)).symm
theorem sum_type_cardinality_bound (g1 : ideal_dimension_formula) (int : polynomial_transfer_property) (dom : filter_map_eval_ratio) (deg : cocycle_vanishing) (fix : unique_fixed_point_nearby) (precompose_injective : log_determinant_comparison_inequality) (N e : ℕ) :
    ∃ n κ, 1 ≤ κ ∧ inductive_hypothesis N e n κ N := by
  have : ∀ t ≤ N, ∃ n κ, 1 ≤ κ ∧ inductive_hypothesis N e n κ (N + t) := fun t ht => by
    induction ht using Nat.decreasingInduction with
    | self => exact ⟨0, 1, le_rfl, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ξ η _ _ => by simpa using degree_le_card_index (Sum.elim ξ η)⟩
    | of_succ t _ ih =>
      obtain ⟨n, κ, a, b⟩ := ih
      exact inductive_step_algebraic_independence_heights_3 g1 int dom deg fix precompose_injective (by omega) a b
  exact this 0 N.zero_le

end height_chain_conjectures.K
