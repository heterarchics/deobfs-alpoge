import Proofs.bounded_growth_transcendence
import Proofs.polynomial_growth_valuation_injectivity
import Proofs.ackermann_approximation_bounds

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace fast_growing_bounds_algebraic.bounded_growth_height_transcendence
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H almost_complex_lattice_automorphic.H.countability_and_automorphisms
open approximation_growth_bounds hiding mv_poly_height_bound_mono
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure mvPolynomial_eval_ring_hom mvPolynomial_eval_ring_hom_eq_aeval mvPolynomial_eval_mem_subring

theorem le_add_five_shift {j X a : ℕ} (h : Le j X a) : Le (j + 5) X (scaling_factor_existence a) :=
  (Le.pow (j := j + 3) ((h.add (Le.self_2 (a := 2) (by decide))).mono (by omega)) (Le.self_2 (a := 3) (by decide))).Le_antitone (by
    unfold scaling_factor_existence; nlinarith [Nat.zero_le a, Nat.zero_le (a * a)])
theorem single_index {X a : ℕ} (hX : approximation_growth_bounds.growth_param_conditions X) (h : Le 99 X a := by
    repeat' first
      | exact approximation_growth_bounds.Le.le_of_le_R le_rfl | exact approximation_growth_bounds.Le.le_of_le_R (by assumption) | exact approximation_growth_bounds.Le.self_2 (by decide)
      | with_reducible apply fast_growing_bounds_algebraic.bounded_growth_height_transcendence.le_add_five_shift | with_reducible apply approximation_growth_bounds.Le.pow | with_reducible apply approximation_growth_bounds.Le.mul
      | with_reducible apply approximation_growth_bounds.Le.add | with_reducible apply approximation_growth_bounds.Le.le_factorial | exact approximation_growth_bounds.Le.le_of_le_R (by omega)) : a ≤ E 1 X :=
  le_one_of_le_enum hX h
theorem idempotent_commutes_with_a : E_le_A := fun j R _ h => (E_ackermann5_bound (lt_ack_right 5 R).le j).trans (ack_le_ack (Nat.le_succ 5) (h.trans
  ((E_ackermann5_bound (lt_ack_right 5 R).le 1).trans ((ack_succ_right_le_ack_succ_left 5 (R + 1)).trans (ack_mono_right 6 (lt_ack_right 6 R))))))
theorem bound_A_monotone (k R : ℕ) : R ≤ A k R := Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) k R
theorem A_composition_law_bounded_growth_height_transcendence (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem implies_nine_le {X : ℕ} (h : approximation_growth_bounds.growth_param_conditions X) : 9 ≤ X := le_trans (by norm_num) h

def transcendental_witness (j X : ℕ) (f : ℕ → ℕ) : Prop := ∃ c, Le j X c ∧ polynomial_growth_bound_approximation_growth_bounds c f
namespace transcendental_witness
variable {j j' X a : ℕ} {f f' : ℕ → ℕ}
theorem const (a : ℕ) (h : a ≤ X := by omega) : transcendental_witness 0 X fun _ => a := ⟨a, .le_of_le_R h, .const a⟩
theorem identity_is_polynomial_growth : transcendental_witness 0 X fun P => P := ⟨1, .rational_num_bound, .identity_is_polynomial_growth⟩
theorem mul (h : transcendental_witness j X f) (h' : transcendental_witness j' X f') : transcendental_witness (max j j' + 1) X fun P => f P * f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, (a.mono (le_max_left _ _)).add (c.mono (le_max_right _ _)), b.mul d⟩
theorem add (h : transcendental_witness j X f) (h' : transcendental_witness j' X f') : transcendental_witness (max j j' + 1) X fun P => f P + f' P :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, ((a.mono (le_max_left _ _)).max (c.mono (le_max_right _ _))).add .rational_num_bound, b.add d⟩
theorem pow (h : transcendental_witness j X f) (n : ℕ) (l : n ≤ X := by omega) : transcendental_witness (j + 1) X fun P => f P ^ n :=
  let ⟨_, a, b⟩ := h; ⟨_, a.mul (.le_of_le_R l), b.pow n⟩
theorem scaling_factor_existence (h : transcendental_witness j X f) : transcendental_witness (j + 2) X fun P => polynomial_height_bounds_2.scaling_factor_existence (f P) :=
  let ⟨_, a, b⟩ := h
  ⟨_, ((a.max (.self_2 (a := 2) (by decide))).add .rational_num_bound).mul (.self_2 (a := 3) (by decide)), fun P l => le_trans
    (by unfold polynomial_height_bounds_2.scaling_factor_existence; nlinarith [Nat.zero_le (f P), Nat.zero_le (f P * f P)]) (((b.add (.const 2)).pow 3) P l)⟩
theorem ex (h : transcendental_witness j X f) (hX : approximation_growth_bounds.growth_param_conditions X) (l : j ≤ 99 := by decide) : ∀ P, 2 ≤ P → f P ≤ P ^ E 1 X := fun P p =>
  let ⟨_, a, b⟩ := h; (b P p).trans (Nat.pow_le_pow_right (by omega) (le_one_of_le_enum hX (a.mono l)))
end transcendental_witness

variable {σ τ K L : Type} [Field K] [Field L] {T : σ → L} {a b : L} {X Y : ℕ} {f : MvPolynomial σ ℤ}
theorem mvpoly_zero_in_norm_set : polynomial_height_bounds_2.analytic_path_structure (0 : MvPolynomial σ ℤ) Y := by simpa using mv_poly_const_height_bound (τ := σ) (Nat.zero_le _)
theorem mvpoly_one_in_norm_set : polynomial_height_bounds_2.analytic_path_structure (1 : MvPolynomial σ ℤ) Y := by simpa using mv_poly_const_height_bound (τ := σ) (n := 1) Nat.one_le_two_pow
theorem low_degree_small_coeff {c : ℤ} (h : c.natAbs ≤ Y) : polynomial_height_bounds_2.analytic_path_structure (C c : MvPolynomial σ ℤ) Y := (integer_matrix_properties.C c).mono (Nat.zero_le _) (by
  rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h.trans Nat.lt_two_pow_self.le)
theorem valuation_finsum {ι : Type} {s : Finset ι} {f : ι → MvPolynomial σ ℤ} (h : ∀ i ∈ s, polynomial_height_bounds_2.analytic_path_structure (f i) Y) (c : s.card ≤ 2 ^ X) :
    polynomial_height_bounds_2.analytic_path_structure (∑ i ∈ s, f i) (X + Y) := fun t ρ u v => by
  rw [map_sum]
  refine (norm_sum_le_of_le _ fun i m => h i m t ρ u v).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, pow_add 2, mul_assoc]
  exact mul_le_mul (nat_cast_le_pow_two c) (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u (Nat.le_add_left _ _)) (by positivity))
    (by positivity) (by positivity)
theorem product_card_bound_analytic_combinatorics {ι : Type} {f : ι → MvPolynomial σ ℤ} (s : Finset ι) (h : ∀ i ∈ s, polynomial_height_bounds_2.analytic_path_structure (f i) Y) :
    polynomial_height_bounds_2.analytic_path_structure (∏ i ∈ s, f i) (s.card * Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvpoly_one_in_norm_set (σ := σ) (Y := 0)
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.card_insert_of_notMem m, Nat.succ_mul, add_comm]
    exact mv_poly_height_bound_mul (h i (Finset.mem_insert_self _ _)) (ih fun j n => h j (Finset.mem_insert_of_mem n))
theorem rename_preserves_coeff_bound (e : σ → τ) (h : polynomial_height_bounds_2.analytic_path_structure f Y) : polynomial_height_bounds_2.analytic_path_structure (rename e f) Y := fun t ρ u v => aeval_rename e t f ▸ h _ ρ u fun _ => v _
theorem strong_pred_mul_left {p q : Polynomial (MvPolynomial σ ℤ)} (h : monic_bounded_coeff_condition p X) (h' : monic_bounded_coeff_condition q Y) : monic_bounded_coeff_condition (p * q) (2 * (X + Y)) := by
  have d := Polynomial.natDegree_mul_le.trans (add_le_add h.2.1 h'.2.1)
  refine ⟨h.1.mul h'.1, by omega, fun k => ?_⟩
  obtain l | l := lt_or_ge (X + Y) k
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt l)]; exact mvpoly_zero_in_norm_set
  · rw [Polynomial.coeff_mul, two_mul]
    exact valuation_finsum (fun i _ => mv_poly_height_bound_mul (h.2.2 _) (h'.2.2 _)) (by
      rw [Finset.Nat.card_antidiagonal]; exact (Nat.succ_le_succ l).trans Nat.lt_two_pow_self)
theorem theta_function_properties_trace_identities_and_valuation_bounds.mono (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) (l : X ≤ Y) : theta_function_properties_trace_identities_and_valuation_bounds T a Y := h.imp fun _ h => ⟨bound_monotonicity_diophantine_approximation_valuation_3 h.1 l, h.2⟩
theorem theta_function_properties_trace_identities_and_valuation_bounds.up (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) (k : ℕ) : theta_function_properties_trace_identities_and_valuation_bounds T a (E k X) := h.mono (E_geq_R_monotone_lower_bound k X)
theorem theta_function_properties_trace_identities_and_valuation_bounds.bounded_mem (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) : a ∈ over_element_in_subring T := let ⟨p, u, e⟩ := h; mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨p, u.1, e⟩
theorem ideal_smul_adjoin_characterization (hX : approximation_growth_bounds.growth_param_conditions X) (h : polynomial_height_bounds_2.analytic_path_structure f X) : theta_function_properties_trace_identities_and_valuation_bounds T (aeval T f) X := ⟨Polynomial.X - Polynomial.C f, ⟨Polynomial.monic_X_sub_C f,
  (Polynomial.natDegree_X_sub_C f).le.trans (by have := implies_nine_le hX; omega), fun k => by
    rcases k with _ | _ | k
    · intro t ρ u v; simpa using h t ρ u v
    · simpa using mvpoly_one_in_norm_set (σ := σ) (Y := X)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_zero_in_norm_set (σ := σ) (Y := X)⟩, by simp [eval_ring_hom_transcendence_valuation_bounds_3]⟩
theorem bounded_var (hX : approximation_growth_bounds.growth_param_conditions X) (i : σ) : theta_function_properties_trace_identities_and_valuation_bounds T (T i) X := by
  simpa using ideal_smul_adjoin_characterization (T := T) hX (mv_poly_height_bound_mono (variable_satisfies i) (by have := implies_nine_le hX; omega))
theorem bounded_zero_bounded_growth_height_transcendence (hX : approximation_growth_bounds.growth_param_conditions X) : theta_function_properties_trace_identities_and_valuation_bounds T 0 X := by simpa using ideal_smul_adjoin_characterization (T := T) hX mvpoly_zero_in_norm_set
theorem bounded_nat (hX : approximation_growth_bounds.growth_param_conditions X) {n : ℕ} (h : n ≤ X) : theta_function_properties_trace_identities_and_valuation_bounds T n X := by simpa using ideal_smul_adjoin_characterization (T := T) hX (low_degree_small_coeff (c := n) h)
theorem theta_function_properties_trace_identities_and_valuation_bounds.project_all {T' : τ → L} (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) (e : σ → τ) (r : ∀ i, T' (e i) = T i) : theta_function_properties_trace_identities_and_valuation_bounds T' a X := by
  obtain ⟨p, u, z⟩ := h
  refine ⟨p.map (rename e).toRingHom, ⟨u.1.map _, Polynomial.natDegree_map_le.trans u.2.1, fun k => ?_⟩, ?_⟩
  · rw [Polynomial.coeff_map]; exact rename_preserves_coeff_bound e (u.2.2 k)
  · rw [Polynomial.eval₂_map, ← z]; congr 1
    exact ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [eval_ring_hom_transcendence_valuation_bounds_3, r]
theorem lead (hX : approximation_growth_bounds.growth_param_conditions X) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ X) (h : ∀ k, polynomial_height_bounds_2.analytic_path_structure (q.coeff k) X)
    (e : q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0) : theta_function_properties_trace_identities_and_valuation_bounds T (eval_ring_hom_transcendence_valuation_bounds_3 T q.leadingCoeff * a) (E 1 X) := by
  obtain z | z := Nat.eq_zero_or_pos q.natDegree
  · rw [Polynomial.eq_C_of_natDegree_eq_zero z, Polynomial.eval₂_C] at e
    rw [Polynomial.leadingCoeff, z, e, zero_mul]; exact bounded_zero_bounded_growth_height_transcendence (hX.E 1)
  refine ⟨q.integralNormalization, ⟨Polynomial.monic_integralNormalization (Polynomial.ne_zero_of_natDegree_gt z),
    (Polynomial.natDegree_eq_of_degree_eq Polynomial.degree_integralNormalization).le.trans (d.trans (E_geq_R_monotone_lower_bound 1 X)), fun k => ?_⟩,
    by rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul z, e, mul_zero]⟩
  rw [Polynomial.integralNormalization_coeff]
  split_ifs
  exacts [mvpoly_one_in_norm_set, mv_poly_height_bound_mono (mv_poly_height_bound_mul (h k) (mv_poly_height_bound_pow (h _) _)) (single_index hX)]
theorem exists_root_at_places {p : Polynomial (MvPolynomial σ ℤ)} (h : monic_bounded_coeff_condition p X) (T : σ → L) :
    ∃ R : Finset L, R.card ≤ X ∧ ∀ b, b ∈ R ↔ p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) b = 0 := by
  classical
  exact ⟨(p.map (eval_ring_hom_transcendence_valuation_bounds_3 T)).roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
    (Polynomial.natDegree_map_le.trans h.2.1)), fun b => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots (h.1.map _).ne_zero, Polynomial.IsRoot, Polynomial.eval_map]⟩
theorem exists_annihilating_poly_finite_set (s : Finset L) (h : ∀ a ∈ s, theta_function_properties_trace_identities_and_valuation_bounds T a X) : ∃ p, monic_bounded_coeff_condition p (4 ^ s.card * X) ∧ ∀ a ∈ s, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, ⟨Polynomial.monic_one, by simp, fun k => by rw [Polynomial.coeff_one]; split_ifs; exacts [mvpoly_one_in_norm_set, mvpoly_zero_in_norm_set]⟩, by simp⟩
  | insert a s m ih =>
    obtain ⟨p, u, e⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨q, v, z⟩ := ih fun b n => h b (Finset.mem_insert_of_mem n)
    refine ⟨p * q, bound_monotonicity_diophantine_approximation_valuation_3 (strong_pred_mul_left u v) ?_, (Finset.forall_mem_insert _ _ _).2 ⟨by rw [Polynomial.eval₂_mul, e, zero_mul],
      fun b n => by rw [Polynomial.eval₂_mul, z b n, mul_zero]⟩⟩
    rw [Finset.card_insert_of_notMem m, pow_succ]
    nlinarith [Nat.le_mul_of_pos_left X (pow_pos four_pos s.card)]

variable [Fintype σ] [CharZero K] [IsAlgClosed K] [CharZero L] [IsAlgClosed L]
theorem lift_root_through_transcendence_basis {x : σ → K} (hx : IsTranscendenceBasis ℚ x) (φ : integral_closure_with_rationals x →+* L) {w : τ → K} (hw : ∀ i, w i ∈ integral_closure_with_rationals x)
    {p : Polynomial (MvPolynomial τ ℤ)} (monomial_to_poly : p.Monic) (e : p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 fun i => val φ (w i)) a = 0) :
    ∃ b ∈ integral_closure_with_rationals x, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 w) b = 0 ∧ val φ b = a := by
  obtain ⟨b, h1, h2, h3⟩ := (algebraic_extension_properties.h_nonzero σ K x hx L).2 φ (p.map (eval_ring_hom_transcendence_valuation_bounds_3 w)) a (monomial_to_poly.map _) (map_poly_eval_in_subring _ hw p) (Eq.trans (by
    rw [monomial_to_poly.natDegree_map, Polynomial.eval₂_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.coeff_map]; exact congrArg (· * _) (val_phi_aeval φ hw _)) e)
  exact ⟨b, h1, (Polynomial.eval_map _ _).symm.trans h2, h3⟩
theorem finSuccEquiv_degree_bounded (hT : IsTranscendenceBasis ℚ T) (h : bounded_integral_element_conjecture_hypothesis_coercions T a Y) (d : degree_2 T a ≤ Y) : theta_function_properties_trace_identities_and_valuation_bounds T a ((Y + 1) * Y) := by
  obtain ⟨p, monomial_to_poly, n, e, c⟩ := holds_free_lattice_evaluation.p_gt_three σ L T hT a h.1
  exact ⟨p, ⟨monomial_to_poly, n.le.trans (d.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), fun k => (c Y _ (one_le_pow_two _) h k).mono
    (Nat.mul_le_mul_right _ (by omega)) (by rw [← pow_succ', ← pow_mul]; exact prime_at_least_two (Nat.mul_le_mul_left _ d))⟩,
    by rw [← Polynomial.eval_map, e, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]⟩
theorem trace_divisibility_bound : step_two_vanishing_transfer := by
  intro σ τ L _ _ _ _ _ T w a X ν hX c weight_bound_mul hν hw ⟨q, hq, e⟩
  replace hX : approximation_growth_bounds.growth_param_conditions X := hX
  classical
  obtain ⟨K, _, _, _, x, hx⟩ : ∃ (K : Type) (_ : Field K) (_ : CharZero K) (_ : IsAlgClosed K) (x : σ → K),
      IsTranscendenceBasis ℚ x := by
    obtain ⟨K, _, a, _, x, hx⟩ := algebraic_independent_derivation_extension ℚ (Fintype.card σ)
    have := algebraRat.charZero K
    exact ⟨K, _, this, ‹_›, _, by
      convert (isTranscendenceBasis_equiv (Fintype.equivFin σ)).2 hx using 1; exact Subsingleton.elim _ _⟩
  obtain ⟨φ, hφ⟩ := (algebraic_extension_properties.h_nonzero σ K x hx L).1 T
  choose p hp term_soudpy using hw
  choose u u1 double_submodule_via_product triple_product_of_t_minus_one_is_zero using fun i => lift_root_through_transcendence_basis hx φ (mem_adjoin_of_mem_transcendence_valuation_bounds x) (hp i).1 (a := ν * w i) (by rw [_root_.funext hφ]; exact term_soudpy i)
  have nu : ∀ i, (ν : K) * (u i / ν) = u i := fun i => mul_div_cancel₀ _ (Nat.cast_ne_zero.2 weight_bound_mul.ne')
  have theta_power_homogeneous_poly : ∀ i, u i / ν ∈ integral_closure_with_rationals x := fun i => torsion_free_integral_domain weight_bound_mul (by rw [nu]; exact u1 i)
  obtain ⟨b, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := lift_root_through_transcendence_basis hx φ theta_power_homogeneous_poly hq.1 (a := a) (by
    rwa [show (fun i => val φ (u i / ν)) = w from _root_.funext fun i => mul_left_cancel₀ (Nat.cast_ne_zero.2 weight_bound_mul.ne') (by
      rw [← triple_product_of_t_minus_one_is_zero i, ← val_phi_nat_cast φ, ← val_map_mul φ (natCast_mem _ _) (theta_power_homogeneous_poly i), nu])])
  have z := scaled_root_transcendence_bound hx (bound_monotonicity_diophantine_approximation_valuation_3 hq (identity_le_double_exp X)) weight_bound_mul ((hν.trans (identity_le_double_exp X)).trans Nat.lt_two_pow_self.le) (fun i => by
    rw [nu]
    simpa using scaled_root_transcendence_bound hx (hp i) one_pos Nat.one_le_two_pow (fun i => by
      simpa using (matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.lattice_reindexing_linear_maps.projection_2 i).mono (show 1 ≤ X by omega) (one_le_pow_two X)) (double_submodule_via_product i)) k_leq_R_bound
  choose S s1 s2 using fun i => exists_root_at_places (hp i) x
  obtain ⟨R, r1, r2⟩ := jet_universe_contains_special_set (T := x) (w := fun i => u i / ν) (W := (Finset.univ.biUnion S).image (· / ν)) (fun g i =>
    Finset.mem_image.2 ⟨g (u i), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (s2 i _).2 (by
      have := U.eval_ring_hom_commute_diophantine_approximation_valuation_3 (g : K →+* K) (p := p i) (u := x) (a := u i)
      rwa [double_submodule_via_product, map_zero, show (fun i => (g : K →+* K) (x i)) = x from _root_.funext fun i => g.commutes ⟨_, mem_adjoin_range_T x i⟩] at this)⟩,
      by simp⟩) hq
  have d := (orbit_card_bound hx (a := ν ^ scaling_factor_existence X * b) (R := R.image (ν ^ scaling_factor_existence X * ·)) fun g => Finset.mem_image.2 ⟨_, r2 g b k_leq_R_bound, by simp⟩).trans
    (Finset.card_image_le.trans (r1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Finset.card_image_le.trans
      (Finset.card_biUnion_le_card_mul _ _ X fun i _ => s1 i)) _))))
  rw [Finset.card_univ] at d
  obtain ⟨P, p1, p2⟩ := (finSuccEquiv_degree_bounded hx (height_monotone_in_index z (Nat.le_add_right _ _)) (d.trans (Nat.le_add_left _ _))).mono (single_index hX)
  have := valuation_injectivity_ring_hom.ring_hom_preserves_polynomial_root φ (mem_adjoin_of_mem_transcendence_valuation_bounds x) (subset_transcendence_valuation_bounds z.1) p2
  rw [_root_.funext hφ, val_map_mul φ (pow_mem (natCast_mem _ _) _) bound_iterated, val_map_pow φ (natCast_mem _ _), val_phi_nat_cast, card_le_two_pow_T] at this
  exact ⟨P, p1, this⟩
section
variable (hX : approximation_growth_bounds.growth_param_conditions X)
include hX
theorem theta_function_properties_trace_identities_and_valuation_bounds.transpose_2 [Fintype τ] {w : τ → L} (h : theta_function_properties_trace_identities_and_valuation_bounds w a X) (c : Fintype.card τ ≤ X) (hw : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds T (w i) X) : theta_function_properties_trace_identities_and_valuation_bounds T a (E 1 X) := by
  simpa using trace_divisibility_bound σ τ L T w a X 1 hX c one_pos (by have := implies_nine_le hX; omega) (by simpa using hw) h
theorem iterate_R_ge_two (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) (h' : theta_function_properties_trace_identities_and_valuation_bounds T b X) {f : MvPolynomial Bool ℤ} (p : polynomial_height_bounds_2.analytic_path_structure f X) : theta_function_properties_trace_identities_and_valuation_bounds T (aeval (cond · a b) f) (E 1 X) :=
  (ideal_smul_adjoin_characterization hX p).transpose_2 hX (by have := implies_nine_le hX; rw [Fintype.card_bool]; omega) (Bool.forall_bool.2 ⟨h', h⟩)
theorem theta_function_properties_trace_identities_and_valuation_bounds.mul (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) (h' : theta_function_properties_trace_identities_and_valuation_bounds T b X) : theta_function_properties_trace_identities_and_valuation_bounds T (a * b) (E 1 X) := by
  simpa using iterate_R_ge_two hX h h' (mv_poly_height_bound_mono (mv_poly_height_bound_mul (variable_satisfies true) (variable_satisfies false)) (by have := implies_nine_le hX; omega))
theorem theta_function_properties_trace_identities_and_valuation_bounds.sub_2 (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) (h' : theta_function_properties_trace_identities_and_valuation_bounds T b X) : theta_function_properties_trace_identities_and_valuation_bounds T (a - b) (E 1 X) := by
  simpa using iterate_R_ge_two hX h h' (mv_poly_height_bound_mono (mv_poly_height_bound_sub (variable_satisfies true) (variable_satisfies false)) (by have := implies_nine_le hX; omega))
theorem theta_function_properties_trace_identities_and_valuation_bounds.linear_combination_of_evaluations (h : theta_function_properties_trace_identities_and_valuation_bounds T a X) (h' : theta_function_properties_trace_identities_and_valuation_bounds T b X) (c d : ℤ) (u : c.natAbs ≤ X) (v : d.natAbs ≤ X) : theta_function_properties_trace_identities_and_valuation_bounds T (c * a - d * b) (E 1 (E 1 X)) := by
  simpa using iterate_R_ge_two (hX.E 1) (h.up 1) (h'.up 1) (mv_poly_height_bound_mono (mv_poly_height_bound_sub (mv_poly_height_bound_mul (low_degree_small_coeff u) (variable_satisfies true)) (mv_poly_height_bound_mul (low_degree_small_coeff v) (variable_satisfies false))) (single_index hX))
theorem divisibility_lift_from_elements (s : Finset L) (c : s.card ≤ X) (h : ∀ a ∈ s, theta_function_properties_trace_identities_and_valuation_bounds T a X) :
    ∃ F, F ≠ 0 ∧ polynomial_height_bounds_2.analytic_path_structure F (E 1 X) ∧ ∀ a ∈ s, theta_function_properties_trace_identities_and_valuation_bounds T (eval_ring_hom_transcendence_valuation_bounds_3 T F / a) (E 1 (E 1 X)) := by
  classical
  choose! F ackermann_13 solve_linear_system zmod_two using fun a (m : a ∈ s) => show ∃ F, F ≠ 0 ∧ polynomial_height_bounds_2.analytic_path_structure F X ∧ theta_function_properties_trace_identities_and_valuation_bounds T (eval_ring_hom_transcendence_valuation_bounds_3 T F / a) (E 1 X) by
    obtain rfl | a0 := eq_or_ne a 0
    · exact ⟨1, one_ne_zero, mvpoly_one_in_norm_set, by rw [div_zero]; exact bounded_zero_bounded_growth_height_transcendence (hX.E 1)⟩
    obtain ⟨p, u, e⟩ := h a m
    have := invertibleOfNonzero a0
    have v : ∀ k, polynomial_height_bounds_2.analytic_path_structure (p.reverse.coeff k) X := fun k => by rw [Polynomial.coeff_reverse]; exact u.2.2 _
    exact ⟨_, Polynomial.leadingCoeff_ne_zero.2 (Polynomial.reverse_eq_zero.not.2 u.1.ne_zero), v _, by
      rw [div_eq_mul_inv, ← invOf_eq_inv]
      exact lead hX ((Polynomial.reverse_natDegree_le p).trans u.2.1) v ((Polynomial.eval₂_reverse_eq_zero_iff _ a p).2 e)⟩
  refine ⟨∏ a ∈ s, F a, Finset.prod_ne_zero_iff.2 ackermann_13, mv_poly_height_bound_mono (product_card_bound_analytic_combinatorics s solve_linear_system) (single_index hX), fun a m => ?_⟩
  have := (Finset.card_erase_le (a := a)).trans c
  rw [← Finset.mul_prod_erase s F m, map_mul, mul_div_right_comm]
  exact (zmod_two a m).mul (hX.E 1) (ideal_smul_adjoin_characterization (hX.E 1) (mv_poly_height_bound_mono (product_card_bound_analytic_combinatorics _ fun b n => solve_linear_system b (Finset.mem_of_mem_erase n)) (single_index hX)))
theorem exists_annihilating_poly_finite_family {ι : Type} [Fintype ι] {a : ι → L} (c : Fintype.card ι ≤ X) (h : ∀ i, theta_function_properties_trace_identities_and_valuation_bounds T (a i) X) :
    ∃ p, monic_bounded_coeff_condition p (E 1 X) ∧ ∀ i, p.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (a i) = 0 := by
  classical
  obtain ⟨p, u, e⟩ := exists_annihilating_poly_finite_set (Finset.univ.image a) (Finset.forall_mem_image.2 fun i _ => h i)
  have := (Finset.card_image_le (s := Finset.univ) (f := a)).trans c
  exact ⟨p, bound_monotonicity_diophantine_approximation_valuation_3 u (single_index hX), fun i => e _ (Finset.mem_image_of_mem a (Finset.mem_univ i))⟩
end
theorem p_adic_norm_formula : m_def_14 := fun _ _ _ _ _ _ _ _ hX => ⟨fun _ _ => lead hX, fun s c h =>
  ⟨(exists_annihilating_poly_finite_set s h).imp fun _ u => ⟨bound_monotonicity_diophantine_approximation_valuation_3 u.1 (single_index hX), u.2⟩, divisibility_lift_from_elements hX s c h⟩⟩

end fast_growing_bounds_algebraic.bounded_growth_height_transcendence
