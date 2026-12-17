import Proofs.valuation_invariant_lifts
set_option autoImplicit false

namespace height_chain_conjectures.C
open E291425 MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def comp {N e e' : ℕ} (f : injective_polynomial_tuple K N e) (g : injective_polynomial_tuple K N e') : injective_polynomial_tuple K N (e * e') :=
  ⟨fun i => aeval f.F (g.F i), fun i => (g.hom i).aeval _ f.hom, fun x h => f.lie_module_property x (congrFun
    (g.lie_module_property (fun i => aeval x (f.F i)) fun i => (comp_aeval_apply f.F (aeval x) _).symm.trans (h i)))⟩
theorem C_comp_maps {N e e' : ℕ} {f : injective_polynomial_tuple K N e} {g : injective_polynomial_tuple K N e'} {X Y Z : Set (finsupp_zmod_p K N)} (h : f.adjugate_height_bound X Y)
    (h' : g.adjugate_height_bound Y Z) : (comp f g).adjugate_height_bound X Z := fun x hx => by
  obtain ⟨a, a0, a1⟩ := h x hx
  obtain ⟨b, index_three, box_power⟩ := h' _ a1
  refine ⟨b * a ^ e', mul_ne_zero index_three (pow_ne_zero _ a0), ?_⟩
  convert box_power using 1
  exact _root_.funext fun i => (mul_assoc _ _ _).trans (congrArg (b * ·) ((congrArg (a ^ e' * ·)
    (comp_aeval_apply f.F (aeval x) (g.F i))).trans (aeval_smul_homogeneous_valuation_ring_hom_properties_8 (g.hom i) a (f.base_tag_true x)).symm))

theorem C_height_bound [NumberField K] {σ : Type} [Finite σ] (s₀ : σ) {q n : ℕ} (Y : σ → Set (finsupp_zmod_p K 1)) (d : σ → ℕ)
    (hY : ∀ s, (Y s).Finite ∧ 0 ∉ Y s ∧ span_relation_weighted_sum_generators n (Y s))
    (h : ∀ s, ∃ (s' : σ) (m : ℕ) (ψ : injective_polynomial_tuple K 1 m), 0 < m ∧ m ≤ q ∧ (m = 1 → d s < d s') ∧ ψ.adjugate_height_bound (Y s) (Y s')) :
    ∃ H₀ : ℝ, ∀ T, ∃ C : chain_of_boxes K q n T, ∀ ν ≤ T, main_arithmetic_geometry_results H₀ (C.Y ν) := by
  obtain ⟨B, hB⟩ := (Set.finite_range d).bddAbove
  have iterated_99_composition : ∀ (r : ℕ) s, B < d s + r → ∃ (s' : σ) (m : ℕ) (ψ : injective_polynomial_tuple K 1 m), (2 ≤ m ∧ m ≤ q) ∧ ψ.adjugate_height_bound (Y s) (Y s') := by
    intro r
    induction r with
    | zero => exact fun s e => absurd (hB ⟨s, rfl⟩) e.not_ge
    | succ r ih =>
      intro s e
      obtain ⟨s', m, ψ, a, b, c, p⟩ := h s
      rcases eq_or_ne m 1 with rfl | m1
      · obtain ⟨s'', m', ψ', a', p'⟩ := ih s' (by have := c rfl; omega)
        exact ⟨s'', _, comp ψ ψ', by omega, C_comp_maps p p'⟩
      · exact ⟨s', m, ψ, by omega, p⟩
  choose iterate_99 m ψ a p using fun s => iterated_99_composition (B + 1) s (by omega)
  obtain ⟨H, hH⟩ := ((Set.finite_iUnion fun s => (hY s).1).image ht).bddAbove
  let s : ℕ → σ := fun ν => ν.rec s₀ fun _ => iterate_99
  exact ⟨H, fun T => ⟨⟨fun ν => m (s ν), fun ν => ψ (s ν), fun ν => Y (s ν), fun ν _ => a _, fun ν _ => p _,
    fun ν _ => (hY _).2.2⟩, fun ν _ x hx => ⟨fun e => (hY _).2.1 (e ▸ hx), hH ⟨x, Set.mem_iUnion.2 ⟨_, hx⟩, rfl⟩⟩⟩⟩

theorem C_generic_points_property [Infinite K] {n : ℕ} {Y : Set (finsupp_zmod_p K 1)} (V : Finset K) (hn : n < V.card) (h : ∀ c ∈ V, ![c, 1] ∈ Y) :
    span_relation_weighted_sum_generators n Y := by
  rintro ⟨G, m, degree_bound_s, g1, g2, eta2_over_eta3_cubed⟩
  have ev : ∀ c : K, (aeval ![Polynomial.X, 1] G : Polynomial K).eval c = aeval ![c, 1] G := fun c => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
    exact congrArg (aeval · G) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ V
    (fun c hc => (ev c).trans (by_contra (eta2_over_eta3_cubed _ (h c hc))))
    ((aeval_natDegree_le (n := 1) G (g1.totalDegree_le.trans g2) _ (Fin.forall_fin_two.2 (by simp))).trans_lt (by omega))
  refine mul_ne_zero degree_bound_s (X_ne_zero 1) (MvPolynomial.funext fun y => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, Polynomial.eval_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), aeval_smul_homogeneous_valuation_ring_hom_properties_8 g1] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))

theorem y_cover_transfer {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (G : mv_poly_8_vars k 2) : witt_vector_height_bounds G →
    ∃ (r : ℕ) (C : Fin r → valuation_ring_structure k 2), ∑ i, (C i).e ≤ G.totalDegree ∧ G ∣ ∏ i, (C i).H := by
  induction G using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h.1
  | h₂ x hx => exact fun _ => ⟨0, Fin.elim0, Nat.zero_le _, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro h
    obtain ⟨r, C, h1, h2⟩ := ih (h.val_aeval_dvd (dvd_mul_left _ _))
    obtain ⟨P, h3⟩ := prime_form_has_associated_irreducible (h.val_aeval_dvd (dvd_mul_right _ _)) hp
    refine ⟨r + 1, Fin.cons P C, ?_, ?_⟩
    · rw [Fin.sum_univ_succ, totalDegree_mul_of_isDomain hp.ne_zero ha]
      exact add_le_add (totalDegree_le_of_dvd_of_isDomain h3.dvd hp.ne_zero) h1
    · rw [Fin.prod_univ_succ]
      exact mul_dvd_mul h3.symm.dvd h2

abbrev place_type_measure_minkowski_constructions (K : Type) [Field K] : Type := Projectivization K (Fin 3 → K)
theorem projective_rep_unique (p q : place_type_measure_minkowski_constructions K) (c : alg_closure K) (h : up p.rep = c • up q.rep) : p = q := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 q.rep_nonzero
  rw [← p.mk_rep, ← q.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨p.rep i / q.rep i, _root_.funext fun j => (algebraMap K (alg_closure K)).injective ?_⟩
  have a : algebraMap K (alg_closure K) (p.rep i) = c * algebraMap K _ (q.rep i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact (congrFun h j).symm
theorem eval_map_algebra_map_commutes (x : Fin 3 → K) (A : MvPolynomial (Fin 3) K) :
    eval (up x) (map (algebraMap K (alg_closure K)) A) = algebraMap K _ (eval x A) := (MvPolynomial.map_eval _ x A).symm

section
variable {δ : ℕ} (f : homogeneous_triple_with_trivial_zero K δ)
theorem eval_map_nonzero {x : Fin 3 → K} (h : x ≠ 0) : f.base_tag_true x ≠ 0 := fun e => h (_root_.funext fun i => (map_eq_zero _).1 (congrFun
  (f.lie_module_property (up x) fun j => by rw [aeval_def, ← eval_map, eval_map_algebra_map_commutes, show eval x (f.F j) = 0 from congrFun e j, map_zero]) i))
def lift_nonzero_map (p : place_type_measure_minkowski_constructions K) : place_type_measure_minkowski_constructions K := .mk K _ (eval_map_nonzero f p.rep_nonzero)
theorem cross_level (p : place_type_measure_minkowski_constructions K) (n : ℕ) : ∃ c : K, c ≠ 0 ∧ ((lift_nonzero_map f)^[n] p).rep = c • f.base_tag_true^[n] p.rep := by
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, c0, e⟩ := ih
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K _ (eval_map_nonzero f ((lift_nonzero_map f)^[n] p).rep_nonzero)
    refine ⟨a * c ^ δ, mul_ne_zero a.ne_zero (pow_ne_zero _ c0), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mul_smul]
    refine ha.symm.trans (congrArg (fun u : Fin 3 → K => (a : K) • u) ?_)
    rw [e]
    exact _root_.funext fun i => aeval_smul_homogeneous_valuation_ring_hom_properties_8 (f.hom i) c _
theorem finite_invariant_set_exists_valuation_homogeneous_polynomials_3 (S : Finset (place_type_measure_minkowski_constructions K)) (h : ∀ p ∈ S, f.approx_condition_B p.rep) : ∃ Z : Set (place_type_measure_minkowski_constructions K), Z.Finite ∧ (∀ p ∈ S, p ∈ Z) ∧
    Set.MapsTo (lift_nonzero_map f) Z Z ∧ Set.InjOn (lift_nonzero_map f) Z ∧ ∀ p ∈ Z, f.extended_structure_with_deg_bound p.rep := by
  have h1 : ∀ p ∈ S, ∃ n > 0, Function.IsPeriodicPt (lift_nonzero_map f) n p := fun p hp => by
    obtain ⟨n, c, n0, e⟩ := h p hp
    obtain ⟨a, -, e'⟩ := cross_level f p n
    refine ⟨n, n0, ?_⟩
    change (lift_nonzero_map f)^[n] p = p
    rw [← ((lift_nonzero_map f)^[n] p).mk_rep]
    exact ((Projectivization.mk_eq_mk_iff' K _ _ _ p.rep_nonzero).2 ⟨a * c, by rw [e', e, mul_smul]⟩).trans p.mk_rep
  have h2 : (⋃ p ∈ S, Set.range fun n => (lift_nonzero_map f)^[n] p) ⊆ Function.periodicPts (lift_nonzero_map f) := by
    simp only [Set.iUnion_subset_iff, Set.range_subset_iff]
    exact fun p hp m => (h1 p hp).imp fun n e => ⟨e.1, e.2.apply_iterate m⟩
  refine ⟨⋃ p ∈ S, Set.range fun n => (lift_nonzero_map f)^[n] p, S.finite_toSet.biUnion fun p hp => ?_,
    fun p hp => Set.mem_biUnion hp ⟨0, rfl⟩, fun q hq => ?_,
    (Function.bijOn_periodicPts (lift_nonzero_map f)).injOn.mono h2, fun p hp => ?_⟩
  · obtain ⟨n, n0, e⟩ := h1 p hp
    exact ((Set.finite_lt_nat n).image fun m => (lift_nonzero_map f)^[m] p).subset
      (Set.range_subset_iff.2 fun m => ⟨_, Nat.mod_lt m n0, e.iterate_mod_apply m⟩)
  · obtain ⟨p, hp, m, rfl⟩ := Set.mem_iUnion₂.1 hq
    exact Set.mem_biUnion hp ⟨m + 1, Function.iterate_succ_apply' _ _ _⟩
  · obtain ⟨n, n0, e⟩ := h2 hp
    obtain ⟨a, a0, e'⟩ := cross_level f p n
    rw [e.eq] at e'
    exact ⟨0, n, a⁻¹, n0, (eq_inv_smul_iff₀ a0).2 e'.symm⟩
def map_stab (h : 0 < δ) : E291425.injective_polynomial_tuple (alg_closure K) 2 :=
  ⟨fun i => map (algebraMap K _) (f.F i), δ, h, fun i => (f.hom i).map _, fun y e => f.lie_module_property y fun i => by
    rw [aeval_def, ← eval_map]; exact e i⟩
theorem lift_scalar_relation (h : 0 < δ) (p : place_type_measure_minkowski_constructions K) : ∃ a : alg_closure K, a ≠ 0 ∧ up (lift_nonzero_map f p).rep = a • (map_stab f h).ack_le_add_iter (up p.rep) := by
  obtain ⟨a, a0, e⟩ := cross_level f p 1
  refine ⟨algebraMap K _ a, (map_ne_zero _).2 a0, _root_.funext fun i => ?_⟩
  exact (congrArg (algebraMap K (alg_closure K)) (congrFun e i)).trans ((map_mul _ _ _).trans
    (congrArg (_ * ·) (eval_map_algebra_map_commutes p.rep (f.F i)).symm))
end

def cone_small_valuation (P : valuation_ring_structure (alg_closure K) 2) (v : surjective_valuation_structure (alg_closure K) P.Φ) (p : place_type_measure_minkowski_constructions K) : Prop := stabilizer_of_fixed_point P v ∧ v.special_inverse_set P.y (up p.rep)
theorem cone_small_valuation.eq {P : valuation_ring_structure (alg_closure K) 2} {v : surjective_valuation_structure (alg_closure K) P.Φ} {p q : place_type_measure_minkowski_constructions K} (h : cone_small_valuation P v p) (h' : cone_small_valuation P v q) : p = q :=
  (h'.2.unique_2 h.2).elim (projective_rep_unique p q)

theorem non_density_implies_height_chain_main : non_density_implies_height_chain := by
  intro δ hδ
  refine ⟨δ ^ 2, δ + 7, fun K _ _ f D n S hG hS hc => ?_⟩
  classical
  have δ0 : 0 < δ := by omega
  obtain ⟨Z, derivation_pair_in_closure, total_scale, power_p_minus_one_in_closure, four_vector_interleave, convexity_bound_2⟩ := finite_invariant_set_exists_valuation_homogeneous_polynomials_3 f S hS
  obtain ⟨G, m, degree_bound_s, g1, g2, eta2_over_eta3_cubed⟩ := not_not.1 hG
  obtain ⟨analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result⟩ := witt_vector_height_bounds.is_nonzero_homogeneous_intro (g1.map (algebraMap K (alg_closure K)))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K (alg_closure K)).injective)).2 degree_bound_s)
  have auxiliary_lie_divisor_coefficient_bound : ∀ p ∈ Z, eval (up p.rep) (map (algebraMap K (alg_closure K)) G) = 0 := fun p hp => by
    rw [eval_map_algebra_map_commutes, show eval p.rep G = 0 from by_contra (eta2_over_eta3_cubed _ ⟨p.rep_nonzero, convexity_bound_2 p hp⟩), map_zero]
  obtain ⟨r, C, c1, c2⟩ := y_cover_transfer _ analytic_zeta_polynomial_dependence_result
  generalize map (algebraMap K (alg_closure K)) G = G at analytic_zeta_polynomial_dependence_result integer_null_vector_existence_result auxiliary_lie_divisor_coefficient_bound c1 c2
  have scaled_product_param : ∀ i, (C i).e ≤ D := fun i =>
    (Finset.single_le_sum (f := fun i => (C i).e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have linear_in_derived_param : r ≤ D := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun i => (C i).e) 1 fun i _ => (C i).polynomial_e_positive
    rw [Finset.card_fin, smul_eq_mul, mul_one] at this
    omega
  obtain ⟨N, n1, shift_two, degree_triple⟩ : ∃ N, δ * D * D ≤ N ∧ (2 * D + 3) * D * (n + 1) < N ∧ D * (N + (D ^ 2 + 1)) < S.card := by
    obtain ⟨w, hw⟩ : ∃ w, w = D + n + 1 := ⟨_, rfl⟩
    rw [← hw] at hc
    have a1 : D ≤ w := by omega
    have a2 : 0 < w ^ 3 := pow_pos (by omega) 3
    have a3 : D * D ≤ w ^ 3 := (Nat.mul_le_mul a1 a1).trans (sq w ▸ Nat.pow_le_pow_right (by omega) (by omega))
    have a_le_t_minus_invR_times_J_with_Q : (2 * D + 3) * D * (n + 1) ≤ 3 * w * w * w :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) a1) (by omega)
    refine ⟨(δ + 4) * w ^ 3, by nlinarith, by nlinarith, lt_of_le_of_lt ?_ hc⟩
    calc _ ≤ w * ((δ + 7) * w ^ 3) := Nat.mul_le_mul a1 (by nlinarith)
      _ = (δ + 7) * w ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨full_diophantine_data, h_log_height_bound_10⟩ : ∃ full_diophantine_data : (Σ i, surjective_valuation_structure (alg_closure K) (C i).Φ × place_type_measure_minkowski_constructions K) → Prop, ∀ s, full_diophantine_data s ↔ s.2.2 ∈ Z ∧ cone_small_valuation (C s.1) s.2.1 s.2.2 ∧
    ∃ t : Finset (place_type_measure_minkowski_constructions K), N < t.card ∧ ∀ p ∈ t, p ∈ Z ∧ ∃ v, cone_small_valuation (C s.1) v p := ⟨_, fun _ => Iff.rfl⟩
  have ideal_subset_vanishing_set : ∀ s, full_diophantine_data s → set_closed_under_vanishing_equivalence (C s.1) := fun s h => by
    obtain ⟨-, -, t, a, b⟩ := (h_log_height_bound_10 s).1 h
    exact independent_valuations_exist t (fun p => p.rep) (lt_of_le_of_lt ((Nat.mul_le_mul ((scaled_product_param _).trans (Nat.le_mul_of_pos_left D δ0))
      (scaled_product_param _)).trans n1) a) projective_rep_unique fun p hp => (b p hp).2.imp fun _ e => e.2
  have co : ∀ s, ∃ x, full_diophantine_data s → FiniteDimAlgebraicClosure (C s.1) s.2.1 x ∧
      span_relation_weighted_sum_generators n {y | ∃ c, y = ![c, 1] ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, cone_small_valuation (C s.1) v p ∧ Val (C s.1) x v c} := fun s => by
    by_cases h : full_diophantine_data s
    swap
    · exact ⟨0, fun a => absurd a h⟩
    refine Exists.imp (fun _ a _ => a) ?_
    obtain ⟨-, h1, t, a, b⟩ := (h_log_height_bound_10 s).1 h
    choose v fatou_component using fun p : t.erase s.2.2 => (b p (Finset.mem_of_mem_erase p.2)).2
    have large_exponent_constant : ∀ w ∈ Finset.univ.image v, ∃ p ∈ Z, p ≠ s.2.2 ∧ cone_small_valuation (C s.1) w p := fun w hw => by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hw
      exact ⟨p, (b p (Finset.mem_of_mem_erase p.2)).1, Finset.ne_of_mem_erase p.2, fatou_component p⟩
    have degree_formula_local_embedding_approximation : (2 * (C s.1).e + 3) * (C s.1).e * (n + 1) < (Finset.univ.image v).card := by
      rw [Finset.card_image_of_injective (f := v) _ fun p q e => Subtype.ext ((fatou_component p).eq (e ▸ fatou_component q)), Finset.card_univ,
        Fintype.card_coe]
      have := Finset.pred_card_le_card_erase (s := t) (a := s.2.2)
      have := Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (scaled_product_param s.1)) 3) (scaled_product_param s.1))
      omega
    generalize Finset.univ.image v = T at large_exponent_constant degree_formula_local_embedding_approximation
    have unit_shift_lemma : s.2.1 ∉ T := fun e => let ⟨_, _, a, b⟩ := large_exponent_constant _ e; a (b.eq h1)
    obtain ⟨w, hw⟩ := Finset.card_pos.1 (Nat.zero_lt_of_lt degree_formula_local_embedding_approximation)
    obtain ⟨x₀, l1, q_times_H1_times_exp_le_H1_pi⟩ := valuation_log_sup (C s.1) (ne_of_mem_of_not_mem hw unit_shift_lemma)
    obtain ⟨x, H1_pi_plus_terms_le_exp_T, cp_log_q_times_H1_pi_le_q_times⟩ := coefficient_existence h1.1 l1 q_times_H1_times_exp_le_H1_pi T unit_shift_lemma (lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) degree_formula_local_embedding_approximation)
      fun w hw => let ⟨_, _, _, b⟩ := large_exponent_constant w hw; b.1
    obtain ⟨V, counting_function_upper_bound_choice_cardinality_bounds, height_plus_one_le_two_pow_bit⟩ := H1_pi_plus_terms_le_exp_T.1.from_sum_elim_card_bound cp_log_q_times_H1_pi_le_q_times T unit_shift_lemma degree_formula_local_embedding_approximation
    have bit_length_le_threshold : ∀ c ∈ V, ∃ a, algebraMap K _ a = c ∧ ∃ p ∈ Z, p ≠ s.2.2 ∧ ∃ v, cone_small_valuation (C s.1) v p ∧ Val (C s.1) x v a :=
      fun c hc => by
        obtain ⟨w, hw, e⟩ := height_plus_one_le_two_pow_bit c hc
        obtain ⟨p, p1, p2, two_pow_le_ack_three⟩ := large_exponent_constant w hw
        obtain ⟨a, rfl⟩ := H1_pi_plus_terms_le_exp_T.val (ideal_subset_vanishing_set s h) two_pow_le_ack_three.1 e
        exact ⟨a, rfl, p, p1, p2, w, two_pow_le_ack_three, e⟩
    choose! a a1 a2 using bit_length_le_threshold
    refine ⟨x, H1_pi_plus_terms_le_exp_T, C_generic_points_property (V.image a) ?_ fun c hc => ?_⟩
    · rw [Finset.card_image_of_injOn (f := a) (s := V) fun c hc c' hc' e => by rw [← a1 c hc, e, a1 c' hc']]
      omega
    · obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
      exact ⟨_, rfl, a2 c' hc'⟩
  choose x hx using co
  have iterate_99 : ∀ s, full_diophantine_data s → ∃ (i : Fin r) (o : Over (map_stab f δ0) (C s.1) (C i)),
      (∀ v p, cone_small_valuation (C s.1) v p → cone_small_valuation (C i) (project_2 o.φ v) (lift_nonzero_map f p)) ∧ full_diophantine_data ⟨i, project_2 o.φ s.2.1, lift_nonzero_map f s.2.2⟩ := fun s h => by
    obtain ⟨h0, h1, t, a, b⟩ := (h_log_height_bound_10 s).1 h
    have drop_first_var_aeval := (map_stab f δ0).pull_preserves_homogeneity analytic_zeta_polynomial_dependence_result.2
    have large_exponent_constant := (((C s.1).aeval_pull_iff drop_first_var_aeval).1 (aeval_vanishing_from_many_roots (C s.1) drop_first_var_aeval t (fun p => up p.rep) (lt_of_le_of_lt
      ((Nat.mul_le_mul (Nat.mul_le_mul_left δ (integer_null_vector_existence_result.le.trans g2)) (scaled_product_param _)).trans n1) a) projective_rep_unique fun p hp => ⟨by
        obtain ⟨c, c0, e⟩ := lift_scalar_relation f δ0 p
        have degree_formula_local_embedding_approximation : aeval (up (lift_nonzero_map f p).rep) G = 0 := auxiliary_lie_divisor_coefficient_bound _ (power_p_minus_one_in_closure (b p hp).1)
        rw [e, aeval_smul_homogeneous_valuation_ring_hom_properties_8 analytic_zeta_polynomial_dependence_result.2, mul_eq_zero_iff_left (pow_ne_zero _ c0)] at degree_formula_local_embedding_approximation
        exact ((map_stab f δ0).pull_aeval_commute _ G).trans degree_formula_local_embedding_approximation,
      (b p hp).2.imp fun _ e => e.2⟩)).trans (map_dvd (map_stab f δ0).pull c2)
    rw [map_prod] at large_exponent_constant
    obtain ⟨i, -, degree_formula_local_embedding_approximation⟩ := (C s.1).minimal_poly_prime.exists_mem_finset_dvd large_exponent_constant
    obtain ⟨o⟩ := over_type_nonempty_when_divides _ degree_formula_local_embedding_approximation
    have unit_shift_lemma : ∀ v p, cone_small_valuation (C s.1) v p → cone_small_valuation (C i) (project_2 o.φ v) (lift_nonzero_map f p) := fun v p e => by
      obtain ⟨c, c0, e'⟩ := lift_scalar_relation f δ0 p
      obtain ⟨pair_four_eq_neg, u, pair_five_eq_inv⟩ := o.sequence_term e.2
      refine ⟨e.1.project_2 (fun _ => ⟨_, rfl⟩) o (ideal_subset_vanishing_set s h), ?_⟩
      rw [e']
      refine ⟨smul_ne_zero c0 pair_four_eq_neg, c • u, fun j => ?_⟩
      convert (pair_five_eq_inv j).smul c using 1
      rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]
    refine ⟨i, o, unit_shift_lemma, (h_log_height_bound_10 _).2 ⟨power_p_minus_one_in_closure h0, unit_shift_lemma _ _ h1, t.image (lift_nonzero_map f), ?_, fun q hq => ?_⟩⟩
    · rwa [Finset.card_image_of_injOn (four_vector_interleave.mono fun p hp => (b p hp).1)]
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨power_p_minus_one_in_closure (b p hp).1, (b p hp).2.elim fun v e => ⟨_, unit_shift_lemma v p e⟩⟩
  have ne : ∃ s, full_diophantine_data s := by
    have large_exponent_constant : ∀ p : S, ∃ i, ∃ v : surjective_valuation_structure (alg_closure K) (C i).Φ, v.special_inverse_set (C i).y (up p.1.rep) := fun p => by
      have degree_formula_local_embedding_approximation := map_dvd (eval (up p.1.rep)) c2
      rw [auxiliary_lie_divisor_coefficient_bound _ (total_scale _ p.2), zero_dvd_iff, map_prod, Finset.prod_eq_zero_iff] at degree_formula_local_embedding_approximation
      exact degree_formula_local_embedding_approximation.imp fun i e => (C i).root_yields_valid_vector
        (fun e => p.1.rep_nonzero (_root_.funext fun j => (map_eq_zero _).1 (congrFun e j))) e.2
    choose c v fatou_component using large_exponent_constant
    obtain ⟨i, degree_formula_local_embedding_approximation⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := N + (D ^ 2 + 1)) (by
      rw [Fintype.card_fin, Fintype.card_coe]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ linear_in_derived_param) degree_triple)
    have unit_shift_lemma := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (c · = i)) fun p => ∃ w, cone_small_valuation (C i) w p.1
    have pair_four_eq_neg := cardinality_bound_for_separated_points (C i) ((Finset.univ.filter (c · = i)).filter fun p => ¬ ∃ w, cone_small_valuation (C i) w p.1)
      (fun p => up p.1.rep) (fun p q a e => Subtype.ext (projective_rep_unique _ _ a e)) fun p hp => by
        obtain ⟨a, b⟩ := Finset.mem_filter.1 hp
        obtain rfl := (Finset.mem_filter.1 a).2
        by_contra e
        exact b ⟨v p, unique_valuation_extension_valuation_homogeneous_polynomials_3 (fatou_component p) fun w hw => by_contra fun n => e ⟨w, v p, n, hw, fatou_component p⟩, fatou_component p⟩
    have pair_five_eq_inv := Nat.pow_le_pow_left (scaled_product_param i) 2
    obtain ⟨p, hp⟩ := Finset.card_pos.1
      (show 0 < ((Finset.univ.filter (c · = i)).filter fun p => ∃ w, cone_small_valuation (C i) w p.1).card by omega)
    obtain ⟨w, hw⟩ := (Finset.mem_filter.1 hp).2
    refine ⟨⟨i, w, p⟩, (h_log_height_bound_10 _).2 ⟨total_scale _ p.2, hw, ((Finset.univ.filter (c · = i)).filter
      fun p => ∃ w, cone_small_valuation (C i) w p.1).image Subtype.val, ?_, fun q hq => ?_⟩⟩
    · rw [Finset.card_image_of_injective _ Subtype.val_injective]
      omega
    · obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
      exact ⟨total_scale _ q'.2, (Finset.mem_filter.1 hq').2⟩
  obtain ⟨μ, ⟨s₀, hs₀⟩, hμ⟩ := Int.exists_greatest_of_bdd (P := fun μ => ∃ s, full_diophantine_data s ∧ s.2.1.to_fin_conversion (x s) = μ)
    ⟨0, fun _ ⟨s, a, b⟩ => b ▸ (hx s a).1.1.neg.le⟩ (ne.elim fun s a => ⟨_, s, a, rfl⟩)
  have fin : ∀ i, (⋃ p ∈ Z, {v : surjective_valuation_structure (alg_closure K) (C i).Φ | v.special_inverse_set (C i).y (up p.rep)}).Finite :=
    fun i => derivation_pair_in_closure.biUnion fun p _ => valuation_finite_set _ _
  have : Finite {s // full_diophantine_data s ∧ s.2.1.to_fin_conversion (x s) = μ} := (Set.finite_iUnion fun i => ((fin i).prod derivation_pair_in_closure).image
    (Sigma.mk (β := fun i => surjective_valuation_structure (alg_closure K) (C i).Φ × place_type_measure_minkowski_constructions K) i)).subset fun s h =>
      let ⟨a, b, _⟩ := (h_log_height_bound_10 s).1 h.1
      Set.mem_iUnion.2 ⟨s.1, s.2, ⟨Set.mem_biUnion a b.2, a⟩, rfl⟩
  refine C_height_bound (σ := {s // full_diophantine_data s ∧ s.2.1.to_fin_conversion (x s) = μ}) ⟨s₀, hs₀⟩ _ (fun s => (C s.1.1).e)
    (fun s => ⟨?_, ?_, (hx s.1 s.2.1).2⟩) fun s => ?_
  · refine (((fin s.1.1).biUnion fun v _ => Set.Subsingleton.finite (s := {c | Val (C s.1.1) (x s.1) v c})
      fun c a c' b => (algebraMap K (alg_closure K)).injective (valuation_root_uniqueness a b)).image fun c => ![c, 1]).subset ?_
    rintro _ ⟨c, rfl, p, a, -, v, b, e⟩
    exact ⟨c, Set.mem_biUnion (Set.mem_biUnion a b.2) e, rfl⟩
  · rintro ⟨c, e, -⟩
    exact zero_ne_one (congrFun e 1)
  obtain ⟨s, h, e⟩ := s
  obtain ⟨i, o, large_exponent_constant, degree_formula_local_embedding_approximation⟩ := iterate_99 s h
  have unit_shift_lemma := (hμ _ ⟨_, degree_formula_local_embedding_approximation, rfl⟩).trans e.ge
  obtain ⟨l, ψ, le_E_j, l1, q_times_H1_times_exp_le_H1_pi, -, H1_pi_plus_terms_le_exp_T⟩ := teichmuller_product (fun _ => ⟨_, rfl⟩) o (ideal_subset_vanishing_set s h) (ideal_subset_vanishing_set _ degree_formula_local_embedding_approximation) (hx s h).1 (hx _ degree_formula_local_embedding_approximation).1 unit_shift_lemma
  refine ⟨⟨_, degree_formula_local_embedding_approximation, (unit_shift_lemma.antisymm (borel_step o.φ (hx s h).1.1 (hx _ degree_formula_local_embedding_approximation).1.1).1).trans e⟩, l, ψ, le_E_j, l1.trans o.degree_phi_bounded_by_f_d_squared,
    fun a => ?_, ?_⟩
  · have pair_four_eq_neg : rank_in_subset o.φ * (C i).e = δ * (C s.1).e := o.degree_identity_under_map
    have pair_five_eq_inv := (C s.1).polynomial_e_positive
    rw [q_times_H1_times_exp_le_H1_pi a, one_mul] at pair_four_eq_neg
    change (C s.1).e < (C i).e
    nlinarith
  · rintro _ ⟨c, rfl, p, a, b, v, u, w⟩
    have pair_four_eq_neg : lift_nonzero_map f p ≠ lift_nonzero_map f s.2.2 := fun e => b (four_vector_interleave a ((h_log_height_bound_10 s).1 h).1 e)
    obtain ⟨c', pair_five_eq_inv⟩ := (project_2 o.φ v).valuation_shift_to_positive ((hx _ degree_formula_local_embedding_approximation).1.1.reg _ fun e =>
      pair_four_eq_neg ((large_exponent_constant v p u).eq (e ▸ ((h_log_height_bound_10 _).1 degree_formula_local_embedding_approximation).2.1)))
    obtain ⟨c', rfl⟩ := (hx _ degree_formula_local_embedding_approximation).1.val (ideal_subset_vanishing_set _ degree_formula_local_embedding_approximation) (large_exponent_constant v p u).1 pair_five_eq_inv
    obtain ⟨t, t0, t1⟩ := H1_pi_plus_terms_le_exp_T v c c' w pair_five_eq_inv
    exact ⟨t, t0, c', t1, _, power_p_minus_one_in_closure a, pair_four_eq_neg, _, large_exponent_constant v p u, pair_five_eq_inv⟩

end
end height_chain_conjectures.C
