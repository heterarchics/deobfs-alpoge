import Proofs.determinant_height_divisibility
import Proofs.polynomial_vanishing_transfer
import Proofs.zero_locus_orbit_invariance

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transcendence_flatness_framework.E
open Matrix MvPolynomial almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.H
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds (monic_bounded_coeff_condition eval_ring_hom_transcendence_valuation_bounds_3)
open almost_complex_lattice_automorphic.matrix_entrywise_analytic_complex_structure_analytic_matrices.P (symplectic_family_condition)

section
variable {κ S A : Type} [Fintype κ] [CommRing S] [CommRing A] (Φ Ψ : MvPolynomial κ S →+* A) {e : A}
  (hC : Φ.comp C = Ψ.comp C) (hX : ∀ i, Φ (.X i) = e * Ψ (.X i))
include hC hX
theorem has_transition {P : MvPolynomial κ S} {n : ℕ} (h : P.IsHomogeneous n) : Φ P = e ^ n * Ψ P := by
  rw [map_mvPolynomial_eq_eval₂ Φ, map_mvPolynomial_eq_eval₂ Ψ, eval₂_eq', eval₂_eq', Finset.mul_sum, hC]
  refine Finset.sum_congr rfl fun d hd => ?_
  have := h (mem_support_iff.1 hd)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
  simp only [hX, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, show ∑ i, d i = n by simpa using this]
  ring
theorem eval2_scaling_by_power {j : ℕ} {p : Polynomial (MvPolynomial κ S)} (h : homogeneous_scaling_property j p) (y : A) :
    p.eval₂ Φ (e ^ j * y) = e ^ (j * p.natDegree) * p.eval₂ Ψ y := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, l⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hi)
  rw [has_transition Φ Ψ hC hX (h i), l, Nat.add_sub_cancel_left]
  ring
end

theorem top {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} (p0 : P ≠ 0) : ∃ (n : ℕ) (Q : MvPolynomial ι ℂ), Q ≠ 0 ∧
    Q.IsHomogeneous n ∧ ∀ y : ι → ℂ, (∀ s, eval (fun o => s * y o) P = 0) → eval y Q = 0 := by
  obtain ⟨n, a, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero (P.sum_homogeneousComponent.trans_ne p0)
  refine ⟨n, _, b, homogeneousComponent_isHomogeneous n P, fun y h => ?_⟩
  have : ∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval y (homogeneousComponent i P)) = 0 :=
    Polynomial.funext fun s => (map_sum (Polynomial.evalRingHom s) _ _).trans (by
      rw [Polynomial.eval_zero, ← h s, ← congrArg (eval fun o => s * y o) P.sum_homogeneousComponent, map_sum]
      exact Finset.sum_congr rfl fun i _ => (Polynomial.eval_monomial.trans (mul_comm _ _)).trans
        (matrix_quadratic_form_bounds.poly_q.aeval_homogeneous_scaling_rank_dimension_growth (homogeneousComponent_isHomogeneous i P) (RingHom.id ℂ) s y).symm)
  simpa [Polynomial.coeff_monomial, Finset.mem_range_succ_iff.1 a] using congrArg (·.coeff n) this

def polynomially_bounded_polynomial_bounded_homomorphism (f : ℕ → ℕ) : Prop := ∃ c, ∀ q, f q ≤ (q + 2) ^ c
theorem polynomially_bounded_polynomial_bounded_homomorphism.c (a : ℕ) : polynomially_bounded_polynomial_bounded_homomorphism fun _ => a := ⟨a, fun _ => (Nat.lt_pow_self (by omega)).le⟩
theorem polynomially_bounded_polynomial_bounded_homomorphism.identity_is_polynomial_growth : polynomially_bounded_polynomial_bounded_homomorphism fun q => q := ⟨1, fun q => by simp⟩
variable {f g : ℕ → ℕ}
theorem polynomially_bounded_polynomial_bounded_homomorphism.mul (h : polynomially_bounded_polynomial_bounded_homomorphism f) (h' : polynomially_bounded_polynomial_bounded_homomorphism g) : polynomially_bounded_polynomial_bounded_homomorphism fun q => f q * g q :=
  let ⟨a, h⟩ := h; let ⟨b, h'⟩ := h'; ⟨a + b, fun q => (Nat.mul_le_mul (h q) (h' q)).trans_eq (pow_add _ _ _).symm⟩
theorem polynomially_bounded_polynomial_bounded_homomorphism.pow (h : polynomially_bounded_polynomial_bounded_homomorphism f) (k : ℕ) : polynomially_bounded_polynomial_bounded_homomorphism fun q => f q ^ k :=
  let ⟨a, h⟩ := h; ⟨a * k, fun q => (Nat.pow_le_pow_left (h q) k).trans_eq (pow_mul _ _ _).symm⟩
theorem polynomially_bounded_polynomial_bounded_homomorphism.add (h : polynomially_bounded_polynomial_bounded_homomorphism f) (h' : polynomially_bounded_polynomial_bounded_homomorphism g) : polynomially_bounded_polynomial_bounded_homomorphism fun q => f q + g q :=
  let ⟨a, h⟩ := h
  let ⟨b, h'⟩ := h'
  ⟨a + 1 + (b + 1), fun q => by
    have k : ∀ a, (q + 2) ^ a ≤ (q + 2) ^ (a + 1) ∧ 2 ≤ (q + 2) ^ (a + 1) := fun a =>
      ⟨Nat.pow_le_pow_right (by omega) a.le_succ, le_trans (by omega) (Nat.le_self_pow a.succ_ne_zero _)⟩
    exact (add_le_add ((h q).trans (k a).1) ((h' q).trans (k b).1)).trans
      ((Nat.add_le_mul (k a).2 (k b).2).trans_eq (pow_add _ _ _).symm)⟩

theorem property_R_monotone : main_hypothesis_bundle_4 := fun ch _ le_H_plus_one_times_pi good_dim h_algebra_closure_prop cn flat_vanishing_result_flat_vanishing_divisibility rank_condition_gives_homomorphism cos sym main_result_diagonalization_polynomial_relations eval2_hom_from_subring D C c k wt ζ z y eqv_scaling cm => by
  classical
  obtain ⟨A, _, _, R, τ, e, K, c₀, t, dom, loc, e0, fd, poly_size_bound, tt, ⟨I, hI⟩, sz⟩ := eval2_hom_from_subring D C c k wt ζ z y eqv_scaling cm
  replace main_result_diagonalization_polynomial_relations := fun q α (h : diophantine_approx_class D q α) => main_result_diagonalization_polynomial_relations D C c k wt α h.1.1
  obtain ⟨j, hj⟩ : ∃ j, (c.N + 1) * k + 1 = j := ⟨_, rfl⟩
  simp only [hj] at sz main_result_diagonalization_polynomial_relations ⊢
  generalize sign_form C c k = β at sz main_result_diagonalization_polynomial_relations ⊢
  have theta_specialization : ∀ i, D.symplectic_change_of_basis 3 (k * 1) (coefficient_true_branch C i) := fun i => (wt.2 1 _).2 ⟨.X i, isHomogeneous_X _ i, fun x _ => (eval_X (f := C.θ 3 x) i).symm⟩
  let ev : vec_2 D.n ℝ → symplectic_family_condition D →+* ℂ := fun x => (Pi.evalRingHom (fun _ => ℂ) x).comp (symplectic_family_condition D).val.toRingHom
  have trace_sequence : ∀ {κ : Type} (u : κ → Fin (C.r 3)) x, (ev x).comp (aeval (t ∘ u) : MvPolynomial κ ℂ →ₐ[ℂ] _).toRingHom =
      eval fun o => C.θ 3 x (u o) := fun u x => ringHom_ext (fun a => (congrArg (ev x) (aeval_C _ a)).trans (eval_C a).symm)
    fun o => (congrArg (ev x) (aeval_X _ o)).trans ((congrFun (tt _) x).trans (eval_X (f := fun o => C.θ 3 x (u o)) o).symm)
  have hC : ∀ {κ : Type} (u : κ → Fin (C.r 3)), ((aeval fun o => e * τ (t (u o))).toRingHom.comp MvPolynomial.C : ℂ →+* A) =
      (τ.toRingHom.comp (aeval (t ∘ u)).toRingHom).comp MvPolynomial.C := fun u => RingHom.ext fun a => by simp
  have hX : ∀ {κ : Type} (u : κ → Fin (C.r 3)) i, (aeval (R := ℂ) fun o => e * τ (t (u o))).toRingHom (.X i) =
      e * (τ.toRingHom.comp (aeval (R := ℂ) (t ∘ u)).toRingHom) (.X i) := fun u i => by simp
  obtain ⟨c₁, ord⟩ := flat_vanishing_result_flat_vanishing_divisibility A _ R dom loc _ _ I hI fun a => by
    obtain ⟨P, p0, v⟩ := transfer_structure_congruence.polynomial_vanishing_transfer.rel h_algebra_closure_prop good_dim three_pos dvd_rfl (matrix_entrywise_analytic_complex_structure_analytic_matrices.graded_finite_generation.eval_top_equals_cN ch le_H_plus_one_times_pi c)
      (G := fun o => coefficient_true_branch C (o.elim a I)) fun o => theta_specialization _
    obtain ⟨n, Q, q0, h, w⟩ := top p0
    exact ⟨n, Q, q0, h, (has_transition _ _ (hC (Option.elim · a I)) (hX _) h).trans (mul_eq_zero_of_right _ ((poly_size_bound _).2 fun x m =>
      (DFunLike.congr_fun (trace_sequence (Option.elim · a I) x) Q).trans (w _ (v x m))))⟩
  obtain ⟨c₂, rank_condition_gives_homomorphism⟩ := rank_condition_gives_homomorphism K (C.r 3) fd
  have g1 := (((polynomially_bounded_polynomial_bounded_homomorphism.c 3).mul (polynomially_bounded_polynomial_bounded_homomorphism.identity_is_polynomial_growth.pow 3)).pow (D.n ^ 2)).mul (.c (Fintype.card (separating_model_data C c)))
  have g2 := (polynomially_bounded_polynomial_bounded_homomorphism.c c₁).mul (((polynomially_bounded_polynomial_bounded_homomorphism.c j).mul ((polynomially_bounded_polynomial_bounded_homomorphism.c c₂).mul g1)).mul g1)
  refine ((((g2.add (((g2.add .identity_is_polynomial_growth).add (.c 2)).pow c₀)).add (.c j)).add g1).add (.c 2)).pow c₂ |>.imp fun c₃ num q q0 => ?_
  obtain ⟨T, t1, t2, sum_bounded_by_next_growth⟩ := cos D q q0
  let b : ∀ α, diophantine_approx_class D q α → separating_model_data C c → symplectic_family_condition D := fun α h a => ⟨z • β α a, (symplectic_family_condition D).smul_mem (main_result_diagonalization_polynomial_relations q α h a).1 z⟩
  obtain ⟨S, s0, nonconstant_ideal⟩ : ∃ S : Finset (D.X → ℂ), S.card ≤ (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (separating_model_data C c) ∧
      ∀ f, f ∈ S ↔ ∃ α h a, f = D.X.restrict (b α h a).1 := by
    refine ⟨(T ×ˢ Finset.univ).image fun p => D.X.restrict (z • β p.1 p.2), Finset.card_image_le.trans
      ((Finset.card_product _ _).trans_le (Nat.mul_le_mul_right _ t1)), fun f => Finset.mem_image.trans
        ⟨fun ⟨p, a, e⟩ => ⟨p.1, t2 _ (Finset.mem_product.1 a).1, p.2, e.symm⟩, ?_⟩⟩
    rintro ⟨_, h, a, rfl⟩
    obtain ⟨s, m, δ, g, rfl⟩ := (sum_bounded_by_next_growth _ h).1
    exact ⟨(s, a), by simpa using m, funext fun x => congrArg (z • ·) ((main_result_diagonalization_polynomial_relations q s (t2 s m) a).2 δ g x x.2).1.symm⟩
  replace num := num q
  beta_reduce at num
  generalize (3 * q ^ 3) ^ D.n ^ 2 * Fintype.card (separating_model_data C c) = d at num s0
  have sl : ∀ α h a γ g, ∀ x ∈ D.X, matrix_entrywise_analytic_complex_structure_analytic_matrices.fiber_set_bounded_dependence_structure D γ (k * j) (b α h a).1 x = (b _ ((sum_bounded_by_next_growth α h).2 γ g) a).1 x := fun α h a γ g x m =>
    (mul_div_assoc _ _ _).trans (congrArg (z * ·) ((main_result_diagonalization_polynomial_relations q α h a).2 γ g x m).2.symm)
  obtain ⟨p, p1, p2, two_pow_le_ack_three, pow_four_le_two_pow⟩ := sym D 3 k j _ _ S wt fun f m =>
    let ⟨α, h, a, e⟩ := (nonconstant_ideal f).1 m
    ⟨_, (b α h a).2, e, fun γ g => (nonconstant_ideal _).2 ⟨_, (sum_bounded_by_next_growth α h).2 γ g, a, funext fun x => sl α h a γ g x x.2⟩⟩
  obtain ⟨n, p', n0, s1, s2, cancellation_mod_three, existence_bound_nat_param⟩ := rank_condition_gives_homomorphism A _ R ({g // diophantine_approx_class D q g ∧ map_submodule_by_linear D g y = y} × separating_model_data C c) _
    (fun f => e ^ j * τ (b _ f.1.2.1 f.2)) j _ (c₁ * (j * (c₂ * d) * d)) _ p ((sz q _ q0).imp fun _ h => ⟨h.1, h.2.1, fun a m => h.2.2 a
      (m.imp_right fun ⟨f, w⟩ => ⟨⟨_, _, _, f.1.2.1.1, f.1.2.2, rfl⟩, w⟩)⟩) p1 (p2.trans_le s0) two_pow_le_ack_three fun f =>
    (eval2_scaling_by_power _ _ (hC id) (hX id) two_pow_le_ack_three _).trans (mul_eq_zero_of_right _ ((Polynomial.hom_eval₂ p _ τ.toRingHom _).symm.trans
      ((poly_size_bound _).2 fun x m => (Polynomial.hom_eval₂ p _ (ev x) _).trans ((congrArg (p.eval₂ · _) (trace_sequence id x)).trans
        ((pow_four_le_two_pow ⟨x, m⟩ _).trans (Finset.prod_eq_zero ((nonconstant_ideal _).2 ⟨_, f.1.2.1, f.2, rfl⟩) (sub_self _)))))))
  refine ⟨n, p', n0, ⟨s1.1, s1.2.1.trans num, fun i => (s1.2.2 i).mono num (pow_le_pow_right₀ one_le_two num)⟩,
    cancellation_mod_three, fun g h fx a x₀ m₀ => by_contra fun ne => ?_⟩
  let F : symplectic_family_condition D → symplectic_family_condition D := fun f => p'.eval₂ (eval₂Hom (Int.castRingHom _) t) (n * f)
  have lift_upper_half_plane : ∀ f x, (F f).1 x = p'.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (n * f.1 x) := fun f x => (Polynomial.hom_eval₂ p' _ (ev x) _).trans
    (congrArg₂ p'.eval₂ (ringHom_ext' (RingHom.ext_int _ _) fun i => (congrArg (ev x) (eval₂Hom_X' _ _ i)).trans
      ((congrFun (tt i) x).trans (aeval_X _ i).symm)) (by rw [map_mul, map_natCast]; rfl))
  obtain ⟨S', iterated_ack_right_bound, card_le_2⟩ : ∃ S' : Finset (D.X → ℂ), S'.card ≤ S.card ∧
      ∀ f, f ∈ S' ↔ f ≠ 0 ∧ ∃ α h a, f = D.X.restrict (F (b α h a)).1 :=
    ⟨(S.image fun f (x : D.X) => p'.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 (C.θ 3 x)) (n * f x)).erase 0, Finset.card_erase_le.trans Finset.card_image_le,
      fun f => Finset.mem_erase.trans (and_congr_right' (Finset.mem_image.trans ⟨fun ⟨u, m, e⟩ =>
        let ⟨α, h, a, k⟩ := (nonconstant_ideal u).1 m; ⟨α, h, a, e.symm.trans (k ▸ funext fun x => (lift_upper_half_plane _ _).symm)⟩,
        fun ⟨α, h, a, e⟩ => ⟨_, (nonconstant_ideal _).2 ⟨α, h, a, rfl⟩, (e.trans (funext fun x => lift_upper_half_plane _ _)).symm⟩⟩))⟩
  obtain ⟨P, -, lie_adjoint_and_bilinear_forms, gaussian_sum_period_domain, least_value_vanishing⟩ := sym D 3 k (j * p'.natDegree) _ _ S' wt fun f m => by
    obtain ⟨f_i_nonzero, α, h, a, rfl⟩ := (card_le_2 f).1 m
    refine ⟨_, (F _).2, rfl, fun γ g => ?_⟩
    have J : ∀ x ∈ D.X, D.twisted_determinant (matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level D γ) x ≠ 0 := fun x m => (matrix_entrywise_analytic_complex_structure_analytic_matrices.P.vector_x cn (transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property g) m).1
    refine (card_le_2 _).2 ⟨fun k => f_i_nonzero (funext fun x => ?_), _, (sum_bounded_by_next_growth α h).2 γ g, a, funext fun x => ?_⟩
    · obtain ⟨w, m, e⟩ := (transfer_structure_congruence.bounded_finite_fiber_structure.gamma_in_level3_implies_L_property g).2.ge x.2
      exact (congrArg _ e.symm).trans ((div_eq_zero_iff.1 (congrFun k ⟨w, m⟩)).resolve_right (pow_ne_zero _ (J w m)))
    refine (div_eq_iff (pow_ne_zero _ (J x x.2))).2 ?_
    change _ = (F (b (α * int_vec_to_rat γ) ((sum_bounded_by_next_growth α h).2 γ g) a)).1 x * _
    rw [lift_upper_half_plane, lift_upper_half_plane, (div_eq_iff (pow_ne_zero _ (J x x.2))).1 (sl α h a γ g x x.2), pow_mul, pow_mul _ k,
      ← mul_assoc, mul_comm, mul_comm (p'.eval₂ _ _)]
    exact eval2_scaling_by_power _ _ (RingHom.ext_int _ _) (fun i => by simpa [eval_ring_hom_transcendence_valuation_bounds_3, coefficient_true_branch, matrix_entrywise_analytic_complex_structure_analytic_matrices.integer_cast_bound_at_level] using (theta_specialization i).2 γ g x x.2) cancellation_mod_three _
  choose! G hG using fun f (m : f ∈ S') => show ∃ G : symplectic_family_condition D, f = D.X.restrict G.1 from let ⟨_, _, _, e⟩ := ((card_le_2 f).1 m).2; ⟨_, e⟩
  have m := (card_le_2 _).2 ⟨fun k => ne ((lift_upper_half_plane _ _).symm.trans (congrFun k ⟨x₀, m₀⟩)), g, h, a, rfl⟩
  have cartan_element_bracket_action : ∀ f f' : symplectic_family_condition D, (∀ x ∈ D.X, f.1 x = f'.1 x) → τ f = τ f' := fun f f' h =>
    sub_eq_zero.1 ((map_sub τ _ _).symm.trans ((poly_size_bound _).2 fun x m => sub_eq_zero.2 (h x m)))
  have E : aeval (fun i => e * τ (t i)) (P.coeff 0) = ∏ f ∈ S', e ^ (j * p'.natDegree) * -τ (G f) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, ← lie_adjoint_and_bilinear_forms]
    refine (has_transition _ _ (hC id) (hX id) (gaussian_sum_period_domain 0)).trans (congrArg _ ((cartan_element_bracket_action _ (∏ f ∈ S', -G f) fun x m => ?_).trans (by simp)))
    refine (DFunLike.congr_fun (trace_sequence id x) _).trans ((Polynomial.eval₂_at_zero _).symm.trans ((least_value_vanishing ⟨x, m⟩ 0).trans
      (.trans (Finset.prod_congr rfl fun f a => ?_) (map_prod (ev x) _ _).symm)))
    exact (zero_sub _).trans (congrArg _ (congrFun (hG f a) _))
  have fl : R.Flat _ (p'.eval₂ (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o)) (n * (e ^ j * τ (b g h a)))) := existence_bound_nat_param (⟨g, h, fx⟩, a)
  rw [mul_left_comm (n : A), eval2_scaling_by_power (eval₂Hom (Int.castRingHom A) fun o => e * τ (t o))
      (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (e := e) (RingHom.ext_int _ _) (by simp) cancellation_mod_three,
    show p'.eval₂ (τ.toRingHom.comp (eval₂Hom (Int.castRingHom _) t)) (n * τ (b g h a)) = τ (F (b g h a)) from
      .symm ((Polynomial.hom_eval₂ p' _ τ.toRingHom _).trans (by rw [map_mul, map_natCast]; rfl)),
    cartan_element_bracket_action (F (b g h a)) (G (D.X.restrict (F (b g h a)).1)) fun x k => congrFun (hG _ m) ⟨x, k⟩] at fl
  obtain ⟨f, f1, f2⟩ := Finset.prod_eq_zero_iff.1 (E.symm.trans (ord _ _ (gaussian_sum_period_domain 0) fun w l => by
    rw [E, ← Finset.mul_prod_erase _ _ m, mul_neg, neg_mul_comm]
    exact flat_vanishing_divisibility.flat_mul_right fl _ w (l.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ s2)
      (lie_adjoint_and_bilinear_forms.trans_le (iterated_ack_right_bound.trans s0)))))))
  exact ((card_le_2 f).1 f1).1 ((hG f f1).trans (funext fun x => (poly_size_bound _).1 (neg_eq_zero.1
    ((mul_eq_zero.1 f2).resolve_left (pow_ne_zero _ e0))) x x.2))

end almost_complex_lattice_automorphic.transcendence_flatness_framework.E
