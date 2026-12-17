import Proofs.integral_closure_level_bounds
import Proofs.polydisc_topology_properties
import Proofs.ackermann_growth_bounds
import Proofs.ackermann_growth_bounds_2

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_hierarchy_tower_growth
open MvPolynomial Finset Filter Topology
variable {s a a' m r n d R : ℕ} {ζ : V s} {ρ : ℝ} {κ κ' : Type} {F : ℕ → ℕ} {S : Set (V a)}

def poly_set_from_zeta (ζ : V s) (κ : Type) : Set (MvPolynomial κ ℂ) := Set.range (Sum.elim (fun i => C (ζ i)) X)
section
variable {Q : MvPolynomial κ ℂ}
theorem valuation_structure_valuation_growth_bounds_2.X (i : κ) : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ κ) n (X i) := .gen ⟨.inr i, rfl⟩
theorem valuation_structure_valuation_growth_bounds_2.degree_2 (h : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ κ) n Q) : Q.totalDegree ≤ 2 ^ n := by
  induction h with
  | gen h => obtain ⟨i | i, rfl⟩ := h <;> simp [Nat.one_le_two_pow]
  | one => simp
  | zero => simp
  | neg _ h => simpa using h
  | add _ _ h k => exact (totalDegree_add _ _).trans (max_le (by omega) (by omega))
  | mul _ _ h k => exact (totalDegree_mul _ _).trans (by omega)
theorem valuation_structure_valuation_growth_bounds_2.over_partial_derivative (h : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ κ) n Q) (o : κ) : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ κ) (2 * n) (pderiv o Q) := by
  classical
  induction h with
  | gen h =>
    obtain ⟨i | i, rfl⟩ := h
    · rw [Sum.elim_inl, pderiv_C]; exact .zero
    · rw [Sum.elim_inr, pderiv_X, Pi.single_apply]; split_ifs; exacts [.one, .zero]
  | one => rw [pderiv_one]; exact .zero
  | zero => rw [map_zero]; exact .zero
  | neg _ h => rw [map_neg]; exact h.neg
  | add _ _ h k => rw [map_add]; exact (h.add k).mono
  | mul p q h k => rw [pderiv_mul]; exact (h.mul q.mono).add (.mul p.mono k)
theorem trace_norm_weight {j : ℕ} (h : n ≤ A j R) : 2 ^ 2 ^ (n + 5) ≤ A (j + 1) R := (N.tower_one_lower_bound n).trans (gl_scaling_invariance.tower_law_A ▸ ack_mono_right 6 h)
theorem sum_deriv_f_eval {j k : ℕ} (h : n ≤ A j R) (l : k ≤ 32 * 2 ^ n) : k ≤ A (j + 1) R ∧ 2 ^ k ≤ A (j + 1) R :=
  have := (Nat.pow_le_pow_right two_pos (show k ≤ 2 ^ (n + 5) by rw [pow_add]; omega)).trans (trace_norm_weight h)
  ⟨k.lt_two_pow_self.le.trans this, this⟩
variable (L : good_growth_bound ζ F)
include L
theorem tower_self_domination (R : ℕ) : R ≤ F R := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer le_rfl).trans (L.to_onnf_abbrev.le R)
theorem poly_set_membership_from_hierarchy (h : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ κ) n Q) (l : n ≤ A 8 R) : is_algebraic_relation ζ (F R) Q := by
  obtain ⟨P, p, e⟩ := h.lift (U := Set.range X)
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨X i, ⟨i, rfl⟩, aeval_X _ i⟩)
  have := sum_deriv_f_eval l (k := 2 ^ n) (by omega)
  exact ⟨P, ⟨p.weight_function_sieve_bilinear_intersection_axioms.1.trans (this.1.trans (L.to_onnf_abbrev.le R)), fun m => (p.weight_function_sieve_bilinear_intersection_axioms.2 m).trans (Nat.cast_le.2 (this.2.trans (L.to_onnf_abbrev.le R)))⟩, e.symm⟩
theorem poly_set_membership_at_tower_level (B : growth_param_conditions R) {Q : MvPolynomial (Option (Fin r)) ℂ} (h : is_algebraic_relation ζ R Q) (l : r ≤ R) : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ _) (A 3 (F R)) Q := by
  obtain ⟨P, p, rfl⟩ := h
  have h0 := tower_self_domination L R
  have h1 := L.up.1.trans (L.to_onnf_abbrev.mono R.zero_le)
  have h2 : s + (R + 1) ≤ A 1 (F R) := (sum_deriv_f_eval (j := 0) le_rfl (by have := (F R).lt_two_pow_self; change _ ≤ 32 * 2 ^ F R; omega)).1
  have h3 := gl_scaling_invariance.nat_poly_bound_growth_bound_predicates (B.trans h0) (le_add_self.trans h2) h2
  have h4 := gl_scaling_invariance.up (k := 1 + 1) h2
  exact ((valuation_structure_valuation_growth_bounds_2.span_inclusion p.1 p.2 (m := s + (R + 1)) (by simpa using l)).matrix_map_ring_hom_nonzero
    (aeval (Sum.elim (fun i => C (ζ i)) X) : MvPolynomial (Fin s ⊕ _) ℤ →ₐ[ℤ] MvPolynomial _ ℂ).toRingHom
    (by rintro _ ⟨i, rfl⟩; exact ⟨i, (aeval_X _ i).symm⟩)).mono
    (sum_deriv_f_eval (j := 1 + 1) le_rfl (by have := (A (1 + 1) (F R)).lt_two_pow_self; omega)).1
end

variable {Q : MvPolynomial (Option (Fin r)) ℂ}
theorem univariate_eval_formula (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) (y : ℂ) : (box_sum_over_finite_set Q p).eval y = eval (fun o => o.elim y p) Q := by
  unfold box_sum_over_finite_set
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem univariate_derivative_formula (Q : MvPolynomial (Option (Fin r)) ℂ) (p : V r) : (box_sum_over_finite_set Q p).derivative = box_sum_over_finite_set (pderiv none Q) p := by
  unfold box_sum_over_finite_set
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp] <;> ring
theorem nonvanishing_on_dense_set_polynomial_hierarchy_tower_growth (h : Q ≠ 0) {x : V r} (hx : x ∈ subspace_data_structure ρ r) : ∃ x ∈ subspace_data_structure ρ r, box_sum_over_finite_set Q x ≠ 0 := by_contra fun c => h (by
  refine mv_poly_vanishes_near_point (x := fun o => o.elim 0 x) ?_
  filter_upwards [(punctured_ball_is_open.preimage (show Continuous fun (y : Option (Fin r) → ℂ) i => y (some i) by fun_prop)).mem_nhds hx] with y hy
  have := univariate_eval_formula Q (fun i => y (some i)) (y none)
  rw [show box_sum_over_finite_set Q (fun i => y (some i)) = 0 from by_contra fun e => c ⟨_, hy, e⟩, Polynomial.eval_zero] at this
  exact (congrArg (eval · Q) (funext fun o => by cases o <;> rfl)).trans this.symm)

def matrix_entrywise_analytic_complex_structure_analytic_matrices (S : Set (V a)) : Subalgebra ℂ (S → ℂ) where
  carrier := {f | ∃ F, AnalyticOnNhd ℂ F S ∧ f = fun x => F x.1}
  mul_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F * G, h.mul k, rfl⟩
  add_mem' := by rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨F + G, h.add k, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticOnNhd_const, rfl⟩
theorem affine_set {x : V a} (hx : x ∈ subspace_data_structure ρ a) : IsDomain (matrix_entrywise_analytic_complex_structure_analytic_matrices (subspace_data_structure ρ a)) := by
  haveI : Nonempty (subspace_data_structure ρ a) := ⟨⟨x, hx⟩⟩
  haveI : NoZeroDivisors (matrix_entrywise_analytic_complex_structure_analytic_matrices (subspace_data_structure ρ a)) := ⟨by
    rintro ⟨_, F, h, rfl⟩ ⟨_, G, k, rfl⟩ e
    refine or_iff_not_imp_left.2 fun c => Subtype.ext (funext fun y => ?_)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 fun e => c (Subtype.ext e)
    exact identity_theorem_zeros punctured_ball_is_open is_preconnected x.2 (h x x.2).continuousAt hx k (fun y hy => congrFun (congrArg Subtype.val e) ⟨y, hy⟩) y y.2⟩
  exact NoZeroDivisors.to_isDomain _
def ev (x : S) : matrix_entrywise_analytic_complex_structure_analytic_matrices S →+* ℂ := (Pi.evalRingHom _ x).comp (matrix_entrywise_analytic_complex_structure_analytic_matrices S).val.toRingHom
def special_theta_set (γ : Fin r → matrix_entrywise_analytic_complex_structure_analytic_matrices S) : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (matrix_entrywise_analytic_complex_structure_analytic_matrices S) :=
  aeval fun o => o.elim Polynomial.X fun i => Polynomial.C (γ i)
theorem mv_to_poly_maps_constant (γ : Fin r → matrix_entrywise_analytic_complex_structure_analytic_matrices S) (c : ℂ) : (special_theta_set γ).toRingHom (C c) = .C (algebraMap ℂ _ c) := by simp [special_theta_set, Polynomial.algebraMap_apply]
theorem mv_to_poly_maps_none_to_X (γ : Fin r → matrix_entrywise_analytic_complex_structure_analytic_matrices S) : (special_theta_set γ).toRingHom (X none) = .X := by simp [special_theta_set]
theorem mv_to_poly_maps_some_to_C (γ : Fin r → matrix_entrywise_analytic_complex_structure_analytic_matrices S) (i : Fin r) : (special_theta_set γ).toRingHom (X (some i)) = .C (γ i) := by simp [special_theta_set]
theorem hasse_deriv_transport_ring_hom (γ : Fin r → matrix_entrywise_analytic_complex_structure_analytic_matrices S) (x : S) (Q : MvPolynomial (Option (Fin r)) ℂ) : (special_theta_set γ Q).map (ev x) = box_sum_over_finite_set Q fun i => ev x (γ i) := by
  unfold box_sum_over_finite_set special_theta_set
  induction Q using MvPolynomial.induction_on with
  | C a => rw [aeval_C, aeval_C, Polynomial.algebraMap_apply, Polynomial.map_C]; rfl
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]
theorem eval_of_eval_eq_eval_of_eval (γ : Fin r → matrix_entrywise_analytic_complex_structure_analytic_matrices S) (x : S) (b : matrix_entrywise_analytic_complex_structure_analytic_matrices S) : ev x ((special_theta_set γ Q).eval b) = (box_sum_over_finite_set Q fun i => ev x (γ i)).eval (ev x b) := by
  rw [← hasse_deriv_transport_ring_hom, Polynomial.eval_map, Polynomial.eval₂_at_apply]
theorem secondary_result {γ : Fin r → matrix_entrywise_analytic_complex_structure_analytic_matrices S} {b : matrix_entrywise_analytic_complex_structure_analytic_matrices S} {U : Set (matrix_entrywise_analytic_complex_structure_analytic_matrices S)} (h : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ _) n Q) (u : ∀ i, algebraMap ℂ _ (ζ i) ∈ U) (v : ∀ i, γ i ∈ U)
    (z : ∀ x, (box_sum_over_finite_set Q fun i => ev x (γ i)).eval (ev x b) = 0) (x : S) (c : (box_sum_over_finite_set Q fun i => ev x (γ i)) ≠ 0) : polynomial_data_structure U (8 * 2 ^ n) b := by
  have := (h.matrix_map_ring_hom_nonzero (special_theta_set γ).toRingHom (W := poly_integral_set U) (by
    rintro _ ⟨i | _ | i, rfl⟩
    exacts [.inr ⟨_, u i, (mv_to_poly_maps_constant γ _).symm⟩, .inl (mv_to_poly_maps_none_to_X γ), .inr ⟨_, v i, (mv_to_poly_maps_some_to_C γ i).symm⟩])).compose_single
  exact ⟨special_theta_set γ Q, fun e => c (by rw [← hasse_deriv_transport_ring_hom, e, Polynomial.map_zero]), this.1.trans (by omega), this.2,
    Subtype.ext (funext fun x => (eval_of_eval_eq_eval_of_eval γ x b).trans (z x))⟩

theorem trace_divisibility_bound : step_two_vanishing_transfer := fun s ζ F R L B a m ρ g h Q la lm hg hh component_x map_int_to_rat z ⟨x, hx, c⟩ => by
  classical
  haveI := affine_set hx
  let ξ : Fin a → matrix_entrywise_analytic_complex_structure_analytic_matrices (subspace_data_structure ρ a) := fun i => ⟨_, (· i), analyticOnNhd_pi_iff.1 analyticOnNhd_id i, rfl⟩
  let γ : Fin m → matrix_entrywise_analytic_complex_structure_analytic_matrices (subspace_data_structure ρ a) := fun i => ⟨_, (g · i), analyticOnNhd_pi_iff.1 hg i, rfl⟩
  let U := Set.range (Sum.elim (fun i => algebraMap ℂ _ (ζ i)) ξ)
  obtain ⟨p, p0, p1, p2, two_pow_le_ack_three⟩ := polynomial_data_structure.sub_fin_succ (U := U) (c := ⟨_, h, hh, rfl⟩) (univ.image γ) _ (forall_mem_image.2 fun i _ => by
      obtain ⟨P, a1, a2, a3⟩ := component_x i
      obtain ⟨y, hy, c⟩ := nonvanishing_on_dense_set_polynomial_hierarchy_tower_growth a2 hx
      exact secondary_result (γ := ξ) (poly_set_membership_at_tower_level L B a1 la) (fun i => ⟨.inl i, rfl⟩) (fun i => ⟨.inr i, rfl⟩)
        (fun x => (univariate_eval_formula _ _ _).trans (a3 x x.2)) ⟨y, hy⟩ c)
    (secondary_result (γ := γ) (poly_set_membership_at_tower_level L B map_int_to_rat lm) (fun i => .inl ⟨.inl i, rfl⟩) (fun i => .inr (mem_image_of_mem γ (mem_univ i)))
      (fun x => z x x.2) ⟨x, hx⟩ c)
  obtain ⟨P, a1, rfl⟩ := (valuation_structure_valuation_growth_bounds_2.A_factorial_bound p1 p2).lift (U := poly_set_from_zeta ζ _) (special_theta_set ξ).toRingHom (by
    rintro _ (rfl | ⟨_, ⟨i | i, rfl⟩, rfl⟩)
    exacts [⟨_, ⟨.inr none, rfl⟩, mv_to_poly_maps_none_to_X ξ⟩, ⟨_, ⟨.inl i, rfl⟩, mv_to_poly_maps_constant ξ _⟩, ⟨_, ⟨.inr (some i), rfl⟩, mv_to_poly_maps_some_to_C ξ i⟩])
  have bound_iterated : (univ.image γ).card ≤ A 3 (F R) := card_image_le.trans (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer (by simpa using lm.trans (tower_self_domination L R)))
  have k_leq_R_bound := (iterated_ack5_le_ack6 _ _).trans ((ack_mono_right 6 (sum_deriv_f_eval (j := 3) (R := F R) le_rfl (k := 8 * 2 ^ A 3 (F R) + 2 * (univ.image γ).card)
    (by have := (A 3 (F R)).lt_two_pow_self; omega)).1).trans_eq gl_scaling_invariance.tower_law_A.symm)
  refine ⟨P, poly_set_membership_from_hierarchy (R := F R) L a1 (gl_scaling_invariance.up (sum_deriv_f_eval k_leq_R_bound ?_).1), fun e => p0 (e ▸ map_zero _), fun x hx => ?_⟩
  · generalize (ack 5)^[_] _ = k
    have := k.lt_two_pow_self; omega
  · exact (univariate_eval_formula _ _ _).symm.trans ((eval_of_eval_eq_eval_of_eval ξ ⟨x, hx⟩ ⟨_, h, hh, rfl⟩).symm.trans ((congrArg _ two_pow_le_ack_three).trans (map_zero _)))

theorem analytic_function_growth_bound_from_polynomial_vanishing (L : good_growth_bound ζ F) (B : growth_param_conditions R) {g : V a → V r} {h : V a → ℂ} (la : a ≤ R) (left_right_mul : r ≤ R) (hg : AnalyticOnNhd ℂ g (subspace_data_structure ρ a))
    (hh : AnalyticOnNhd ℂ h (subspace_data_structure ρ a)) (component_x : ∀ i, is_vanishing_on_set ζ R (subspace_data_structure ρ a) (g · i)) (z : (subspace_data_structure ρ a).Nonempty → ∃ Q, is_algebraic_relation ζ R Q ∧
      (∀ x ∈ subspace_data_structure ρ a, (box_sum_over_finite_set Q (g x)).eval (h x) = 0) ∧ ∃ x ∈ subspace_data_structure ρ a, box_sum_over_finite_set Q (g x) ≠ 0) : is_vanishing_on_set ζ (F (F R)) (subspace_data_structure ρ a) h := by
  rcases (subspace_data_structure ρ a).eq_empty_or_nonempty with e | e
  · exact ⟨1, poly_set_membership_from_hierarchy L .one (Nat.zero_le _), one_ne_zero, by simp [e]⟩
  · obtain ⟨Q, a1, a2, a3⟩ := z e
    exact trace_divisibility_bound s ζ F R L B a r ρ g h Q la left_right_mul hg hh component_x a1 a2 a3

theorem shift {S Y : Set (V r)} (o : IsOpen S) (u : Y ⊆ S) (y : Y.Nonempty) {f : V r → ℂ} (hf : ∀ x ∈ S, ContinuousAt f x)
    (h : valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ _) n Q) (h0 : Q ≠ 0) (z : ∀ x ∈ S, eval (fun o => o.elim (f x) x) Q = 0) :
    ∃ P, valuation_structure_valuation_growth_bounds_2 (poly_set_from_zeta ζ _) (8 * 2 ^ (2 ^ n + 3 + n)) P ∧ (∀ p ∈ Y, (box_sum_over_finite_set P p).eval (f p) = 0) ∧ ∃ p ∈ Y, box_sum_over_finite_set P p ≠ 0 := by
  classical
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ : ∃ w : Option (Fin r) → ℕ, (∀ i, w i ≤ 2 ^ n) ∧ eval (fun i => (w i : ℂ)) Q ≠ 0 := by_contra fun c =>
    h0 (eq_zero_of_eval_zero_at_prod_finset Q (fun _ => (range (2 ^ n + 1)).image Nat.cast) (fun i => by
      rw [card_image_of_injective _ Nat.cast_injective, card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree Q i).trans h.degree_2)) fun v boolean_component_weight => by
      choose w w_of_EE_identity w_of_WEx_identity using fun i => mem_image.1 (boolean_component_weight i)
      exact by_contra fun e => c ⟨w, fun i => Nat.lt_succ_iff.1 (mem_range.1 (w_of_EE_identity i)), by rwa [funext w_of_WEx_identity]⟩)
  let Φ : MvPolynomial (Option (Fin r)) ℂ →ₐ[ℂ] Polynomial (MvPolynomial (Option (Fin r)) ℂ) := aeval fun o =>
    o.elim (.C (X none)) fun i => .C (X (some i)) + .X * ((w (some i) : Polynomial _) - .C (X (some i)))
  have e : ∀ (y : ℂ) (p : V r) (t : ℂ) P, ((Φ P).map (eval fun o => o.elim y p)).eval t =
      eval (fun o => o.elim y fun i => p i + t * (w (some i) - p i)) P := fun y p t P => by
    induction P using MvPolynomial.induction_on with
    | C a => simp [Φ, Polynomial.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp]; cases i <;> simp [Φ]
  have g : ∀ o, ∀ {k}, valuation_structure_valuation_growth_bounds_2 (poly_integral_set (poly_set_from_zeta ζ (Option (Fin r)))) k (.C (X o)) := fun o _ => .gen (.inr ⟨_, ⟨.inr o, rfl⟩, rfl⟩)
  have d := (h.map Φ.toRingHom (W := poly_integral_set (poly_set_from_zeta ζ _)) (m := 2 ^ n + 3) (by
    rintro _ ⟨i | _ | i, rfl⟩
    · exact .gen (.inr ⟨_, ⟨.inl i, rfl⟩, by simp [Φ, Polynomial.algebraMap_apply]⟩)
    · simpa [Φ] using g none
    · simpa [Φ] using (g (some i)).add (.mul (.gen (.inl rfl)) (((valuation_structure_valuation_growth_bounds_2.lift_compat_map_eq _).mono (w_of_EE_identity (some i))).sub_2 (g (some i)))))).compose_single
  have ex : ∃ k, ∃ p ∈ Y, box_sum_over_finite_set ((Φ Q).coeff k) p ≠ 0 := by_contra fun c => w_of_WEx_identity (by
    obtain ⟨p, hp⟩ := y
    have := e (w none) p 1 Q
    rw [show (Φ Q).map _ = 0 from Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, ← univariate_eval_formula, show box_sum_over_finite_set _ p = 0 from by_contra fun e => c ⟨k, p, hp, e⟩]; simp, Polynomial.eval_zero] at this
    exact (congrArg (eval · Q) (funext fun o => by cases o <;> simp)).trans this.symm)
  refine ⟨_, d.2 _, fun p hp => ?_, Nat.find_spec ex⟩
  obtain ⟨W, hW⟩ : ∃ W : Polynomial (MvPolynomial (Option (Fin r)) ℂ), ∀ j, W.coeff j = (Φ Q).coeff (j + Nat.find ex) := by
    induction Nat.find ex with
    | zero => exact ⟨_, fun _ => rfl⟩
    | succ k ih => exact ih.elim fun W h => ⟨W.divX, fun j => by rw [Polynomial.coeff_divX, h, add_right_comm, add_assoc]⟩
  let l : ℂ → V r := fun t i => p i + t * (w (some i) - p i)
  have p_adic_prime_nonzero : l 0 = p := funext fun i => by simp [l]
  have l1 : Continuous l := by fun_prop
  have c1 : ContinuousAt (fun t => (W.map (eval fun o => o.elim (f (l t)) p)).eval t) 0 := by
    simp only [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, ← univariate_eval_formula]
    exact tendsto_finset_sum _ fun j _ => ContinuousAt.mul
      ((Polynomial.continuous _).continuousAt.comp ((hf p (u hp)).comp_of_eq l1.continuousAt p_adic_prime_nonzero)) (by fun_prop)
  have c2 := tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds (x := (0 : ℂ)).congr' (by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((o.preimage l1).mem_nhds (show l 0 ∈ S from p_adic_prime_nonzero ▸ u hp))] with t t0 ht
    have := (e (f (l t)) p t Q).trans (z _ ht)
    rw [show (Φ Q).map _ = .X ^ Nat.find ex * W.map (eval fun o => o.elim (f (l t)) p) from Polynomial.ext fun k => by
      rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_map, Polynomial.coeff_map, hW]
      split_ifs with c
      · rw [Nat.sub_add_cancel c]
      · rw [← univariate_eval_formula, show box_sum_over_finite_set _ p = 0 from by_contra fun e => Nat.find_min ex (not_le.1 c) ⟨p, hp, e⟩, Polynomial.eval_zero],
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at this
    exact ((mul_eq_zero.1 this).resolve_left (pow_ne_zero _ t0)).symm))
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hW, zero_add, p_adic_prime_nonzero, ← univariate_eval_formula] at c2
  exact c2

theorem analytic_composition_bound_from_coordinate_matching [Fintype κ] (u : κ → V a → ℂ) {φ : V a → V r} (lc : Fintype.card κ ≤ R) (la : a ≤ R) (left_right_mul : r ≤ R)
    (analytic : ∀ i, AnalyticOnNhd ℂ (u i) (subspace_data_structure ρ a) ∧ is_vanishing_on_set ζ R (subspace_data_structure ρ a) (u i)) (pl : ∀ m (f : V a → V m), (∀ i, transcendental_witness 1 (subspace_data_structure ρ a) f (u i)) →
      ∀ j i, transcendental_witness R (subspace_data_structure ρ a) f fun x => fderiv ℂ (u i) x (Pi.single j 1)) (e : ∀ k, ∃ i, ∀ x ∈ subspace_data_structure ρ a, φ x k = u i x) : is_good_map ζ R ρ φ :=
  ⟨la, left_right_mul, _, lc, fun x i => u ((Fintype.equivFin κ).symm i) x, .of_exists_and_bound fun i => ⟨(analytic _).1, fun j => pl _ _
    (fun i => .of_eq_projection ⟨Fintype.equivFin κ i, by simp⟩) j _⟩, fun _ => (analytic _).2, fun k => (e k).elim fun i e => ⟨Fintype.equivFin κ i, by simpa using e⟩⟩
theorem exists_witness_bounded_search_witness {f : V a → V m} {f' : V a → V r} {g : V a → ℂ} (n : analytic_with_poly_derivatives R (subspace_data_structure ρ a) f) (h : ∀ i, transcendental_witness 1 (subspace_data_structure ρ a) f' (f · i))
    (k : transcendental_witness 1 (subspace_data_structure ρ a) f g) (j : Fin a) : transcendental_witness (1 + R) (subspace_data_structure ρ a) f' fun x => fderiv ℂ g x (Pi.single j 1) :=
  ((k.shift_deriv punctured_ball_is_open n j).comp h).mono (mul_one _).le

theorem swap_sum_components : composition_compatibility := fun s ζ F R L B a r ρ φ H => by
  have l1 := tower_self_domination L R
  have choice_q_H_pi_bound := l1.trans (tower_self_domination L _)
  have m_divisible_by_three := (tower_self_domination L (F (F R))).trans (tower_self_domination L _)
  have choice_cp_log_q_bound : ∀ k ≤ 32 * 2 ^ A 3 (F R), k ≤ F^[4] R := fun k h => ((gl_scaling_invariance.up (sum_deriv_f_eval le_rfl h).1).trans (L.to_onnf_abbrev.le _)).trans m_divisible_by_three
  have le_H_plus_one_times_pi : R < 2 ^ A 3 (F R) := (gl_scaling_invariance.base_three_property_automorphism_valuation_transfer l1).trans_lt Nat.lt_two_pow_self
  have choice_H_plus_one_le_2_b := (A 3 (F R)).lt_two_pow_self
  have analytic := H.analytic
  have component_x := H.component_x
  refine ⟨analytic, fun _ _ => H.mono, fun a' ρ' ψ K u => ?_, fun r' φ' K => ?_, fun r' left_right_mul h Q recursive_sequence_def q => ?_⟩ <;>
    obtain ⟨la, h_la_bound, m, lm, f, n, g, e⟩ := H
  · have h_gaussian_bound := K.analytic
    have tau_sigma_membership := K.component_x
    obtain ⟨la', -, m', rho_to_e_map, f', n', g', e'⟩ := K
    have c := analyticOnNhd_pi_iff.1 (n.1.comp h_gaussian_bound u)
    refine analytic_composition_bound_from_coordinate_matching (Sum.elim (fun i w => f (ψ w) i) fun i w => f' w i) (choice_cp_log_q_bound _ (by simp; omega)) (choice_cp_log_q_bound _ (by omega)) (choice_cp_log_q_bound _ (by omega))
      ?_ (fun _ f₁ p j => ?_) fun k => (e k).elim fun i e => ⟨.inl i, fun x hx => e _ (u hx)⟩
    · rintro (i | i)
      · refine ⟨c i, analytic_function_growth_bound_from_polynomial_vanishing L (B.trans choice_q_H_pi_bound) (la'.trans choice_q_H_pi_bound) (la.trans choice_q_H_pi_bound) h_gaussian_bound (c i)
          (fun i => (tau_sigma_membership i).mono choice_q_H_pi_bound subset_rfl fun _ _ => rfl) fun y => ?_⟩
        obtain ⟨Q, a1, a2, a3⟩ := g i
        obtain ⟨P, bound_iterated, k_leq_R_bound, _, ⟨x, hx, rfl⟩, card_le_two_pow_T⟩ := shift punctured_ball_is_open u.image_subset (y.image ψ)
          (fun x hx => (analyticOnNhd_pi_iff.1 n.1 i x hx).continuousAt) (poly_set_membership_at_tower_level L B a1 la) a2 a3
        exact ⟨P, poly_set_membership_from_hierarchy L bound_iterated (gl_scaling_invariance.up (sum_deriv_f_eval (sum_deriv_f_eval (j := 3) le_rfl (by omega)).1 (Nat.mul_le_mul_right _ (by omega))).1), fun x hx => k_leq_R_bound _ ⟨x, hx, rfl⟩, x, hx, card_le_two_pow_T⟩
      · exact ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (choice_q_H_pi_bound.trans m_divisible_by_three) subset_rfl fun _ _ => rfl⟩
    · rintro (i | i)
      · refine ((transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 univ fun l _ => (exists_witness_bounded_search_witness n' (fun i => p (.inr i)) (.of_eq_projection (e' l)) j).mul
          (((n.2 i l).pull u).comp fun i => p (.inl i))).mono (choice_cp_log_q_bound _ (by omega))).congr fun x hx => ?_
        have d1 := (n.1 _ (u hx)).differentiableAt
        have d2 := (h_gaussian_bound x hx).differentiableAt
        refine (fderiv_component_analytic_diophantine_approximation (d1.comp x d2) _ i).symm.trans ?_
        rw [fderiv_comp x d1 d2, ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ ψ x (Pi.single j 1)), map_sum,
          Finset.sum_apply]
        exact sum_congr rfl fun l _ => by rw [map_smul, fderiv_component_analytic_diophantine_approximation d2]; rfl
      · exact (exists_witness_bounded_search_witness n' (fun i => p (.inr i)) (.projection_2 i) j).mono (choice_cp_log_q_bound _ (by omega))
  · obtain ⟨-, h_rank_log_bound, m', rho_to_e_map, f', n', g', e'⟩ := K
    refine analytic_composition_bound_from_coordinate_matching (Sum.elim (fun i w => f w i) fun i w => f' w i) (choice_cp_log_q_bound _ (by simp; omega)) (choice_cp_log_q_bound _ (by omega)) (choice_cp_log_q_bound _ (by omega))
      ?_ (fun _ f₁ p j => ?_) (Fin.addCases (fun k => (e k).elim fun i e => ⟨.inl i, by simpa using e⟩)
        fun k => (e' k).elim fun i e => ⟨.inr i, by simpa using e⟩)
    · rintro (i | i)
      exacts [⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (choice_q_H_pi_bound.trans m_divisible_by_three) subset_rfl fun _ _ => rfl⟩,
        ⟨analyticOnNhd_pi_iff.1 n'.1 i, (g' i).mono (choice_q_H_pi_bound.trans m_divisible_by_three) subset_rfl fun _ _ => rfl⟩]
    · rintro (i | i)
      exacts [(exists_witness_bounded_search_witness n (fun i => p (.inl i)) (.projection_2 i) j).mono (choice_cp_log_q_bound _ (by omega)),
        (exists_witness_bounded_search_witness n' (fun i => p (.inr i)) (.projection_2 i) j).mono (choice_cp_log_q_bound _ (by omega))]
  · let w : Fin r' → V a → Option (Fin r) → ℂ := fun i x o => o.elim (h x i) (φ x)
    have h_analytic_on := analyticOnNhd_pi_iff.1 recursive_sequence_def
    have alpha_mul_w_zero : ∀ i, ∀ x ∈ subspace_data_structure ρ a, ∀ o, AnalyticAt ℂ (w i · o) x := fun i x hx o => by
      cases o
      exacts [h_analytic_on i x hx, analyticOnNhd_pi_iff.1 analytic _ x hx]
    have q0 := fun i => poly_set_membership_at_tower_level L B (q i).1 h_la_bound
    have pm_identity : ∀ i, ∀ x ∈ subspace_data_structure ρ a, eval (w i x) (pderiv none (Q i)) ≠ 0 := fun i x hx => by
      have := ((q i).2 x hx).2
      rwa [univariate_derivative_formula, univariate_eval_formula] at this
    have ack_monotone_add : ∀ i, AnalyticOnNhd ℂ (fun x => (eval (w i x) (pderiv none (Q i)))⁻¹) (subspace_data_structure ρ a) := fun i x hx =>
      (analyticAt_eval_mvPolynomial (alpha_mul_w_zero i x hx) _).inv (pm_identity i x hx)
    have transformed_cubic : ∀ i, is_vanishing_on_set ζ (F (F R)) (subspace_data_structure ρ a) (h · i) := fun i => analytic_function_growth_bound_from_polynomial_vanishing L B la h_la_bound analytic (h_analytic_on i) component_x fun ⟨x, hx⟩ =>
      ⟨Q i, (q i).1, fun x hx => ((q i).2 x hx).1, x, hx, fun e => ((q i).2 x hx).2 (by rw [e]; simp)⟩
    have fd := fun i x hx P => chain_rule_eval_mv_poly (fun o => (alpha_mul_w_zero i x hx o).differentiableAt.hasFDerivAt) P
    refine analytic_composition_bound_from_coordinate_matching (Sum.elim (fun i x => f x i) (Sum.elim (fun i x => h x i) fun i x => (eval (w i x) (pderiv none (Q i)))⁻¹))
      (choice_cp_log_q_bound _ (by simp; omega)) (choice_cp_log_q_bound _ (by omega)) (choice_cp_log_q_bound _ (by omega)) ?_ (fun _ f₁ p j => ?_) fun k => ⟨.inr (.inl k), fun _ _ => rfl⟩
    · rintro (i | i | i)
      · exact ⟨analyticOnNhd_pi_iff.1 n.1 i, (g i).mono (choice_q_H_pi_bound.trans m_divisible_by_three) subset_rfl fun _ _ => rfl⟩
      · exact ⟨h_analytic_on i, (transformed_cubic i).mono m_divisible_by_three subset_rfl fun _ _ => rfl⟩
      · have exp_decay_factor : ∀ x y, (box_sum_over_finite_set (X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1)
            fun k => w i x (_root_.finSuccEquiv r k)).eval y = y * eval (w i x) (pderiv none (Q i)) - 1 := fun x y => by
          rw [univariate_eval_formula, map_sub, map_mul, eval_X, eval_rename, map_one]
          exact congrArg (y * eval · _ - 1) (funext fun o => by simp)
        refine ⟨ack_monotone_add i, analytic_function_growth_bound_from_polynomial_vanishing L (B.trans choice_q_H_pi_bound) (g := fun x k => w i x (_root_.finSuccEquiv r k)) (la.trans choice_q_H_pi_bound)
          ((gl_scaling_invariance.up (sum_deriv_f_eval (j := 3) le_rfl (by omega)).1).trans (L.to_onnf_abbrev.le _)) (analyticOnNhd_pi_iff.2 fun k x hx => alpha_mul_w_zero i x hx _) (ack_monotone_add i)
          (fun k => ?_) fun ⟨x, hx⟩ => ⟨X none * rename (fun o => some ((_root_.finSuccEquiv r).symm o)) (pderiv none (Q i)) - 1,
            poly_set_membership_from_hierarchy L (((valuation_structure_valuation_growth_bounds_2.X none).mul (((q0 i).over_partial_derivative none).matrix_map_ring_hom_nonzero
            (rename fun o => some ((_root_.finSuccEquiv r).symm o)).toRingHom ?_)).sub_2 .one)
            (gl_scaling_invariance.up (sum_deriv_f_eval (j := 3) le_rfl (by omega)).1), fun x hx => (exp_decay_factor x _).trans
              (sub_eq_zero.2 (inv_mul_cancel₀ (pm_identity i x hx))), x, hx, fun c => by
                have := (exp_decay_factor x 0).symm.trans (congrArg (Polynomial.eval 0) c)
                simp at this⟩⟩
        · cases _root_.finSuccEquiv r k
          exacts [transformed_cubic i, (component_x _).mono choice_q_H_pi_bound subset_rfl fun _ _ => rfl]
        · rintro _ ⟨i | i, rfl⟩
          exacts [⟨.inl i, by simp⟩, ⟨.inr (some ((_root_.finSuccEquiv r).symm i)), by simp⟩]
    · have nat_poly_bound_growth_bound_predicates : ∀ i o, transcendental_witness 1 (subspace_data_structure ρ a) f₁ (w i · o) := fun i o => by
        cases o
        exacts [p (.inr (.inl i)), (transcendental_witness.of_eq_projection (e _)).comp fun i => p (.inl i)]
      have h_vanishing_factor := fun l => exists_witness_bounded_search_witness n (fun i => p (.inl i)) (.of_eq_projection (e l)) j
      have real_to_complex : ∀ i, transcendental_witness (1 + (2 ^ A 3 (F R) * 1 + (1 + R))) (subspace_data_structure ρ a) f₁ fun x => fderiv ℂ (h · i) x (Pi.single j 1) := fun i =>
        ((p (.inr (.inr i))).mul (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 univ fun l _ => (transcendental_witness.mv_polynomial_eval ((pderiv_total_degree_bound_analytic_diophantine_approximation _ (some l)).trans (q0 i).degree_2) (nat_poly_bound_growth_bound_predicates i)).mul (h_vanishing_factor l))).neg_2.congr
          fun x hx => by
          have := congrArg (· (Pi.single j 1)) ((fd i x hx (Q i)).unique ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
            (mem_of_superset (punctured_ball_is_open.mem_nhds hx) fun y hy => (univariate_eval_formula _ _ _).symm.trans ((q i).2 y hy).1)))
          simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.zero_apply] at this
          rw [← mul_neg]
          exact (eq_inv_mul_iff_mul_eq₀ (pm_identity i x hx)).2 (eq_neg_of_add_eq_zero_left this)
      rintro (i | i | i)
      · exact (exists_witness_bounded_search_witness n (fun i => p (.inl i)) (.projection_2 i) j).mono (choice_cp_log_q_bound _ (by omega))
      · exact (real_to_complex i).mono (choice_cp_log_q_bound _ (by omega))
      · refine ((((p (.inr (.inr i))).pow 2).neg_2.mul (transcendental_witness.height_sum_le_bounded_arithmetic_instances_3 univ fun o _ =>
          (transcendental_witness.mv_polynomial_eval ((pderiv_total_degree_bound_analytic_diophantine_approximation _ o).trans ((pderiv_total_degree_bound_analytic_diophantine_approximation _ none).trans (q0 i).degree_2)) (nat_poly_bound_growth_bound_predicates i)).mul
            (g' := fun x => fderiv ℂ (w i · o) x (Pi.single j 1)) (d' := 1 + (2 ^ A 3 (F R) * 1 + (1 + R))) ?_)).mono
              (choice_cp_log_q_bound _ (by omega))).congr fun x hx => ?_
        · cases o
          exacts [real_to_complex i, (h_vanishing_factor _).mono (by omega)]
        · refine (congrArg (· (Pi.single j 1)) ((hasDerivAt_inv (pm_identity i x hx)).comp_hasFDerivAt x (fd i x hx _)).fderiv).trans ?_
          simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul, Sum.elim_inr, inv_pow]

end fast_growing_bounds_algebraic.analytic_diophantine_approximation.polynomial_hierarchy_tower_growth
