import Proofs.lattice_frame_cone
import Proofs.p_adic_valuation_charts
import Proofs.adic_completeness_fixed_point

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
open Matrix almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition modulus_exponent_shifted Filter Topology
open frobenius_lift_framework (graded_structure)

variable {n l m p : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A R R' : Type} [CommRing A] [CommRing R] [CommRing R']
  {a : matrix_inverse_data n m R} {b : matrix_inverse_data n m R'} {I : Ideal A} {π : A} {x x' : R →+* A} {Z : vec_2 n A} {g k Y : sq_matrix n A}
theorem ex_neg_mul_ex_eq_one (G : hypothesis_structure_nonzero_weights H μ A) (t : ad H.L A Z ^ 3 = 0) : ex H (-Z) * ex H Z = 1 := by
  rw [pow_three] at t
  simp only [ex, L.ad_negation_simultaneous_diagonalization_lie, sq, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, neg_mul, mul_neg,
    neg_neg, t, mul_zero, smul_zero, neg_zero, add_zero]
  linear_combination (norm := module) G.iterate_R_ge_two • (ad H.L A Z * ad H.L A Z)
theorem ex_in (G : hypothesis_structure_nonzero_weights H μ A) (t : ad H.L A Z ^ 3 = 0) (z : vector_weight_support H Λ Z) : weight_condition_and_lattice_diff H Λ (ex H Z) := by
  have s : multiplicative_submultiplicative H Λ (ad H.L A Z) := z.ad
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse (ex_neg_mul_ex_eq_one G t)), fun x => ?_⟩,
    ((diagonal_matrix_weight_support (H := H) (S := Λ) Λ.zero_mem _).add s).add (multiplicative_submultiplicative.smul (sq (ad H.L A Z) ▸ s.mul s fun _ s _ t => Λ.add_mem s t) _)⟩
  rw [pow_three] at t
  have e := congrArg (fun M => ad H.L A (M *ᵥ x)) t
  simp only [← mulVec_mulVec, L.ad_antisymmetry_lie_algebra_adjoint_properties, zero_mulVec, L.ad_zero_simultaneous_diagonalization_lie] at e
  simp only [ex, sq, add_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, L.ad_additive_adjoint_structure_constants, L.ad_smul_linear_bilinear_symplectic_bounds, L.ad_antisymmetry_lie_algebra_adjoint_properties]
  generalize ad H.L A Z = a at *
  generalize ad H.L A x = b at *
  have t' : ∀ X, a * (a * (a * X)) = 0 := fun X => by rw [← mul_assoc a a X, ← mul_assoc, t, zero_mul]
  simp only [mul_sub, sub_mul, mul_assoc, t, t', mul_zero] at e
  have e1 : a * (b * (a * a)) = a * (a * (b * a)) := regular_scalar_cancellation G.scaled_matrix_entry_expansion.isRegular (by linear_combination (norm := module) (2 : A) • e)
  simp only [mul_sub, sub_mul, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, t, t', e1,
    mul_zero, smul_zero, smul_sub, smul_add]
  linear_combination (norm := module) G.iterate_R_ge_two • (a * (b * a) - b * (a * a))
theorem double_iterate_property (t : ad H.L A Z ^ 3 = 0) (c : A) : ad H.L A (c • Z) ^ 3 = 0 := by rw [L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, t, smul_zero]
theorem ad_neg_nilpotent (t : ad H.L A Z ^ 3 = 0) : ad H.L A (-Z) ^ 3 = 0 := neg_one_smul A Z ▸ double_iterate_property t _
theorem ad_ring_hom_map {B : Type} [CommRing B] (τ : A →+* B) : ad H.L B (τ ∘ Z) ^ 3 = (ad H.L A Z ^ 3).map τ := by
  rw [map_ad_map]; exact (map_pow τ.mapMatrix _ _).symm
theorem ad_mul_vec_nilpotent (u : weight_condition_and_lattice_diff H Λ k) (t : ad H.L A Z ^ 3 = 0) : ad H.L A (k *ᵥ Z) ^ 3 = 0 := u.1.1.mul_left_eq_zero.1 (by
  rw [← show SemiconjBy k _ _ from SemiconjBy.pow_right (u.1.2 Z) 3, t, mul_zero])
theorem k_mul_ex_commute (u : weight_condition_and_lattice_diff H Λ k) (Z : vec_2 n A) : k * ex H Z = ex H (k *ᵥ Z) * k := by
  simp only [ex, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, u.1.2 Z,
    (SemiconjBy.pow_right (u.1.2 Z) 2).eq]
theorem ex_off_diagonal_divisibility (f : strict_weight_vanishing H μ k) (i j : Fin n) (h : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : π ∣ (ex H (-(π • Z)) * k) i j := by
  rw [← smul_neg]
  simp only [ex, add_mul, one_mul, L.ad_smul_linear_bilinear_symplectic_bounds, smul_pow, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply, f i j h, smul_eq_mul]
  exact dvd_add (dvd_add (dvd_zero _) (dvd_mul_right _ _)) (((dvd_pow_self π two_ne_zero).mul_right _).mul_left _)
theorem unit_factorization (f : strict_weight_vanishing H μ (g * k)) (f' : strict_weight_vanishing H μ (Y * k)) (u : IsUnit Y.det) (v : IsUnit k.det) : strict_weight_vanishing H μ (g * Y⁻¹) := by
  have := relation_mul_limit_integral_valuation f (product_inverse_in_S f' (det_mul Y k ▸ u.mul v))
  rwa [Matrix.mul_inv_rev, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ v] at this
theorem count_in_set (K : hensel_lift_structure p H μ Λ) (o : a.base_change_data p H μ Λ) (d : subspace_data_structure p I π) (x : R →+* A) (u : weight_condition_and_lattice_diff H Λ g)
    (h : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → π ∣ g i j) :
    ∃ x' Y, cell_lifting_data (Ideal.span {π}) x x' ∧ weight_decomposition_data H a I x x' Y ∧ weight_condition_and_lattice_diff H Λ Y ∧ strict_weight_vanishing H μ (g * Y⁻¹) := by
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (K.gl_int_to_matrix_R _ _ a o A I π x d).2 g u h
  obtain ⟨x', ⟨c, Y, y, f'⟩, -⟩ := (K.gl_int_to_matrix_R _ _ a o A I π x d).1 Z z
  have v := ((K.ty _ _ a o A I π x x' d c).2 Y y).1
  exact ⟨x', Y, c, y, v, unit_factorization f f' (bounded_det_F v) (bounded_det_F ((K.h_mu_property A I d.2.2.1 d.2.2.2.1).ex_mul_vec_eq_id (Λ := Λ) fun i e =>
    z i (right_ne_zero_of_mul e)))⟩
theorem prime_power_divisibility_gamma_decomposition_and_transfer (hp : p.Prime) (h3 : 3 < p) (h : p_adic_complete_regular p A) (B : ℕ) : subspace_data_structure p (Ideal.span {(p : A)}) (p ^ (B + 1)) :=
  have m := Ideal.mem_span_singleton_self (p : A)
  teichm_ller_lift_condition hp h.1 (h.1.pow _) h.2 m (Ideal.pow_mem_of_mem _ m _ B.succ_pos) fun j v e =>
    have : 2 * v ≤ j := (Nat.mul_le_mul_right v (by omega)).trans e
    ⟨p ^ (B * j) * p ^ (j - v), Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow m _)), by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (by omega)]; ring⟩

theorem adic_approximation_step (o : a.base_change_data p H μ Λ) (c : (p : A) ∈ I) {k : ℕ} (h : cell_lifting_data I x x') (d : ∀ i, x' (a.t i) - x (a.t i) ∈ I ^ k) (f : R) :
    x' f - (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i))) ∈ I ^ (k + 1) := by
  let q := Ideal.Quotient.mk (I ^ (k + 1))
  let y : R →+* A ⧸ I ^ (k + 1) :=
    { toFun f := q (x f + ∑ i, x (a.d i f) * (x' (a.t i) - x (a.t i)))
      map_one' := by simp
      map_zero' := by simp
      map_add' f g := by simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' f g := (Ideal.Quotient.eq.2 (by
        convert p_adic_quotient_completion.ideal_mul_power_increments (I.sum_mem fun i (_ : i ∈ Finset.univ) => I.mul_mem_left (x (a.d i f)) (h (a.t i)))
          (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (x (a.d i g)) (d i)) using 1
        simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        ring)).symm }
  have e : ∀ z ∈ I, q z ∈ I.map q := fun _ => Ideal.mem_map_of_mem q
  exact Ideal.Quotient.eq.1 (DFunLike.congr_fun ((o.etale_and_subring _ (I.map q) (is_adic_complete_of_le_pow (J := ⊥) (k := k + 1)
    inferInstance bot_le (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 Ideal.mk_ker.ge))
    (map_natCast q p ▸ e _ c) (q.comp x) (fun i => q (x' (a.t i))) fun i => e _ (h _)).unique (y₁ := q.comp x') (y₂ := y)
      ⟨fun f => e _ (h f), fun _ => rfl⟩ ⟨fun f => e (x f + _ - x f) (by
        rw [add_sub_cancel_left]; exact I.sum_mem fun i _ => I.mul_mem_left _ (h _)), fun j => congrArg q (by simp [o.dt])⟩) f)
theorem lift (hp : p.Prime ∧ 3 < p) (o : a.base_change_data p H μ Λ) (o' : b.base_change_data p H μ Λ) {η : R' →+* R} (U : ultrametric_bounded_ultrametric_germ_davenport p η) (h : IsAdicComplete I A)
    (c : (p : A) ∈ I) (x : R →+* A) (y : R' →+* A) (e : cell_lifting_data I (x.comp η) y) : ∃ x', cell_lifting_data I x x' ∧ x'.comp η = y := by
  have mp := Ideal.mem_span_singleton_self (p : R)
  have : ∀ k, ∃ w : Fin m → R, ∀ j, (p : R) ∣ ∑ i, a.d i (η (b.t j)) * w i - (1 : sq_matrix m R) j k := fun k => by
    obtain ⟨y, ⟨one_le_y_x, y2⟩, -⟩ := o'.etale_and_subring _ _ o.pad.1.2 mp η (fun j => η (b.t j) + p * (1 : sq_matrix m R) j k) fun j => by
      rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ mp
    obtain ⟨u, u1, rfl⟩ := U _ _ _ (.id R) y (teichmuller_lift_p_odd_prime hp.1 hp.2 o.pad.1) one_le_y_x
    have q := fun i => Ideal.mem_span_singleton.1 (u1 (a.t i))
    have := box_projection_property o mp u1 (Ideal.span_singleton_pow _ 2).le q
    choose w hw using q
    refine ⟨w, fun j => dvd_sub_comm.1 ?_⟩
    obtain ⟨s, hs⟩ := this (η (b.t j))
    refine ⟨s, o.pad.1.1.left ?_⟩
    rw [show u (η (b.t j)) = _ from y2 j] at hs
    simp only [RingHom.id_apply] at hs hw
    simp only [hw, mul_left_comm _ (p : R), ← Finset.mul_sum] at hs ⊢
    linear_combination hs
  choose w hw using this
  have st : ∀ k (z : {z // cell_lifting_data I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1)}),
      ∃ z' : {z // cell_lifting_data I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1 + 1)}, ∀ i, z'.1 (a.t i) - z.1 (a.t i) ∈ I ^ (k + 1) := by
    rintro k ⟨z, integer_matrix_one, total_scale⟩
    have q : ∀ i, z (a.t i) + ∑ r, z (w r i) * (y (b.t r) - z (η (b.t r))) - z (a.t i) ∈ I ^ (k + 1) := fun i => by
      rw [add_sub_cancel_left]; exact Ideal.sum_mem _ fun r _ => Ideal.mul_mem_left _ _ (total_scale r)
    obtain ⟨u, ⟨u1, double_submodule_via_product⟩, -⟩ := o.etale_and_subring _ I h c z _ fun i => Ideal.pow_le_self k.succ_ne_zero (q i)
    refine ⟨⟨u, congruent_trans integer_matrix_one u1, fun j => ?_⟩, fun i => (double_submodule_via_product i).symm ▸ q i⟩
    have := neg_mem (add_mem (adic_approximation_step o c u1 (fun i => (double_submodule_via_product i).symm ▸ q i) (η (b.t j))) (Ideal.sum_mem _ fun r (_ : r ∈ Finset.univ) =>
      p_adic_quotient_completion.ideal_mul_power_increments (I.mem_of_dvd (map_natCast z p ▸ map_dvd z (hw r j)) c) (total_scale r)))
    convert this using 1
    generalize hδ : (fun r => y (b.t r) - z (η (b.t r))) = δ
    simp only [double_submodule_via_product, add_sub_cancel_left, congrFun hδ, map_sub, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum, mul_assoc, Matrix.one_apply, apply_ite z, map_one, map_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [Finset.sum_comm, ← congrFun hδ j]; ring
  choose s hs using st
  let z : ∀ k, {z // cell_lifting_data I x z ∧ ∀ j, y (b.t j) - z (η (b.t j)) ∈ I ^ (k + 1)} :=
    Nat.rec ⟨x, reflexivity_of_relation x, fun j => (pow_one I).ge (e _)⟩ s
  choose τ hτ using fun i => p_adic_quotient_completion.telescoping_adic_limit h (fun k => (z k).1 (a.t i)) fun k =>
    neg_sub _ ((z k).1 _) ▸ neg_mem (Ideal.pow_le_pow_right k.le_succ (hs k (z k) i))
  obtain ⟨u, ⟨u1, double_submodule_via_product⟩, -⟩ := o.etale_and_subring _ I h c x τ fun i =>
    sub_sub_sub_cancel_left (x (a.t i)) (τ i) _ ▸ sub_mem ((z 1).2.1 _) ((pow_one I).le (hτ i 1))
  refine ⟨u, u1, (o'.etale_and_subring _ I h c (x.comp η) _ fun j => e _).unique ⟨fun f => u1 _, fun j => (sub_eq_zero.1 (krull_intersection_zero h fun k => ?_)).symm⟩
    ⟨e, fun _ => rfl⟩⟩
  have q : ∀ i, (z k).1 (a.t i) - u (a.t i) ∈ I ^ k := fun i => (double_submodule_via_product i).symm ▸ hτ i k
  have := add_mem (Ideal.pow_le_pow_right k.le_succ (add_mem ((z k).2.2 j) (adic_approximation_step o c (congruent_trans (congruent_symm u1) (z k).2.1) q (η (b.t j)))))
    (Ideal.sum_mem _ fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (u (a.d i (η (b.t j)))) (q i))
  convert this using 1
  rw [RingHom.comp_apply]; ring

theorem lift_uniqueness_mod_p {φ : R →+* R} (f : Lift p φ) (s : Function.Surjective φ) (h : p_adic_complete_regular p A) (c : cell_lifting_data (Ideal.span {(p : A)}) x x') : x' = x := by
  have : ∀ k r, (p : A) ^ (k + 1) ∣ x' r - x r := fun k => by
    induction k with
    | zero => exact fun r => (pow_one (p : A)).dvd.trans (Ideal.mem_span_singleton.1 (c r))
    | succ k ih =>
      intro r
      obtain ⟨r, rfl⟩ := s r
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (f r)
      obtain ⟨z, hz⟩ := ih r
      obtain ⟨w, hw⟩ := Polynomial.binomExpansion (.X ^ p) (x r) (p ^ (k + 1) * z)
      obtain ⟨v, boolean_component_weight⟩ := ih y
      refine ⟨v + x r ^ (p - 1) * z + w * p ^ k * z ^ 2, ?_⟩
      simp only [Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hw
      simp only [eq_add_of_sub_eq hy, map_add, map_mul, map_pow, map_natCast, eq_add_of_sub_eq' hz, hw]
      linear_combination p * boolean_component_weight
  exact RingHom.ext fun r => sub_eq_zero.1 (krull_intersection_zero h.2 fun k => by
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact (pow_dvd_pow _ k.le_succ).trans (this k r))
theorem analytic_at_zero_of_mv_power_series {σ : Type} (h : p_adic_complete_regular p A) : p_adic_complete_regular p (MvPowerSeries σ A) := by
  rw [p_adic_complete_regular, ← map_natCast (MvPowerSeries.C : A →+* MvPowerSeries σ A) p]; exact ⟨p_adic_quotient_completion.constant_regular_in_power_series h.1, p_adic_quotient_completion.adic_complete_principal_lift h.2⟩
theorem ev_minus_const_coeff_not_unit {σ : Type} (ev : MvPowerSeries σ A →ₐ[A] A) [Nontrivial A] (G) : ¬ IsUnit (ev G - G.constantCoeff) := fun u => by
  obtain ⟨c, e⟩ := u.exists_left_inv
  have := (MvPowerSeries.isUnit_iff_constantCoeff.2 (show IsUnit (MvPowerSeries.constantCoeff
    (1 - .C c * (G - .C G.constantCoeff))) by simp)).map ev
  simp only [map_sub, map_one, map_mul, show ∀ a, ev (.C a) = a from ev.commutes, e, sub_self] at this
  exact not_isUnit_zero this
theorem eventually_at_top_implies (h : p_adic_complete_regular p A) (c : A) : ∃ ev : PowerSeries A →ₐ[A] A, ev .X = p * c :=
  let ⟨f, u, v⟩ := p_adic_quotient_completion.flat_relation_exists (σ := Unit) h.2 (.id A) (fun _ => p * c) fun _ => Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  ⟨⟨f, u⟩, v ()⟩
theorem minimal_primes_degree_bound [IsDomain A] (h : p_adic_complete_regular p A) {G : PowerSeries A} (z : ∀ ev : PowerSeries A →ₐ[A] A, ev G = 0) : G = 0 := by
  have : ∀ k, PowerSeries.X ^ k ∣ G := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨U, rfl⟩ := ih
      refine pow_succ (PowerSeries.X : PowerSeries A) k ▸ mul_dvd_mul_left _ (PowerSeries.X_dvd_iff.2 (by_contra fun c => ?_))
      obtain ⟨ev, e⟩ := eventually_at_top_implies h U.constantCoeff
      have := z ev
      rw [map_mul, map_pow, e, U.eq_X_mul_shift_add_const, map_add ev, map_mul ev, e, show ev (.C _) = _ from ev.commutes _,
        ← U.eq_X_mul_shift_add_const] at this
      exact (unit_of_one_minus_in_ideal h.2 (z := p * ev _ + 1) (Ideal.mem_span_singleton.2 ⟨_, add_sub_cancel_right _ _⟩)).ne_zero (mul_left_cancel₀ c (by
        linear_combination (exp := 1) (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero h.1.ne_zero c))))
  exact PowerSeries.ext fun k => PowerSeries.X_pow_dvd_iff.1 (this (k + 1)) k k.lt_succ_self
variable (x) in
def good_structure_bundle (d : R →+ A) : Prop := ∀ f g, d (f * g) = x f * d g + x g * d f
def good_structure_bundle.omega_T_property {d : R →+ A} (h : good_structure_bundle x d) : R →+* DualNumber A where
  toFun f := ⟨x f, d f⟩
  map_one' := TrivSqZeroExt.ext (map_one x) (by simpa using h 1 1)
  map_zero' := TrivSqZeroExt.ext (map_zero x) (map_zero d)
  map_add' f g := TrivSqZeroExt.ext (map_add x f g) (map_add d f g)
  map_mul' f g := TrivSqZeroExt.ext (map_mul x f g) ((h f g).trans (congrArg (x f * d g + ·) (mul_comm _ _)))
theorem analytic_at_zero_of_dual_number (h : p_adic_complete_regular p A) : p_adic_complete_regular p (DualNumber A) := by
  have e : ∀ (k : ℕ) (z : DualNumber A), ((p : DualNumber A) ^ k * z).fst = p ^ k * z.fst ∧ ((p : DualNumber A) ^ k * z).snd = p ^ k * z.snd :=
    fun k z => by rw [← Nat.cast_pow, ← nsmul_eq_mul]; simp
  have m : ∀ k (z : DualNumber A), z ∈ Ideal.span {(p : DualNumber A)} ^ k ↔
      z.fst ∈ Ideal.span {(p : A)} ^ k ∧ z.snd ∈ Ideal.span {(p : A)} ^ k := fun k z => by
    simp only [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact ⟨fun ⟨w, q⟩ => q ▸ ⟨⟨_, (e k w).1⟩, _, (e k w).2⟩, fun ⟨⟨u, q⟩, v, r⟩ => ⟨⟨u, v⟩,
      TrivSqZeroExt.ext (q.trans (e k ⟨u, v⟩).1.symm) (r.trans (e k ⟨u, v⟩).2.symm)⟩⟩
  refine ⟨isRegular_iff_eq_zero_of_mul.2 ⟨fun z q => ?_, fun z q => ?_⟩, { haus' := fun z q => ?_, prec' := fun f q => ?_ }⟩
  on_goal 2 => rw [mul_comm] at q
  iterate 2
    have := e 1 z
    rw [pow_one, pow_one, q] at this
    exact TrivSqZeroExt.ext (h.1.left.mul_left_eq_zero_iff.1 this.1.symm) (h.1.left.mul_left_eq_zero_iff.1 this.2.symm)
  · simp only [SModEq.zero, smul_eq_mul, Ideal.mul_top, m] at q
    exact TrivSqZeroExt.ext (krull_intersection_zero h.2 fun k => (q k).1) (krull_intersection_zero h.2 fun k => (q k).2)
  · simp only [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, m] at q ⊢
    obtain ⟨u, hu⟩ := p_adic_quotient_completion.prec' h.2 (fun k => (f k).fst) fun l => (q l).1
    obtain ⟨v, boolean_component_weight⟩ := p_adic_quotient_completion.prec' h.2 (fun k => (f k).snd) fun l => (q l).2
    exact ⟨⟨u, v⟩, fun k => ⟨hu k, boolean_component_weight k⟩⟩
theorem div_p_in_V (h : p_adic_complete_regular p A) {ι : Type} {f : ι → R} (u : (R ⧸ Ideal.span {(p : R)})ˣ)
    (c : u.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)))
    (etale_and_subring : (Subring.closure (insert u⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale)
    {d : R →+ A} (L : good_structure_bundle x d) (z : ∀ j, d (f j) = 0) (r : R) : d r = 0 := krull_intersection_zero h.2 fun k => by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  induction k generalizing d r with
  | zero => simp
  | succ k ih =>
    let q := Ideal.Quotient.mk (Ideal.span {(p : A)})
    have p0 : (p : DualNumber (A ⧸ Ideal.span {(p : A)})) = 0 := (map_natCast ((algebraMap _ _).comp q) p).symm.trans
      ((congrArg (algebraMap _ _) (Ideal.Quotient.mk_singleton_self _)).trans (map_zero _))
    have v : ∀ y : R →+* DualNumber (A ⧸ Ideal.span {(p : A)}), ∀ s ∈ Ideal.span {(p : R)}, y s = 0 := fun y s m => by
      obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 m
      rw [map_mul, map_natCast, p0, zero_mul]
    have L1 : good_structure_bundle (q.comp x) (q.toAddMonoidHom.comp d) := fun f g => (congrArg q (L f g)).trans (by simp)
    have h_zero_smul : good_structure_bundle (q.comp x) 0 := fun f g => by simp
    let one_le_y_x := Ideal.Quotient.lift _ _ (v L1.omega_T_property)
    let y0_in_domain_X := Ideal.Quotient.lift _ _ (v h_zero_smul.omega_T_property)
    have s0 : Set.range (fun j => Ideal.Quotient.mk (Ideal.span {(p : R)}) (f j)) ⊆ one_le_y_x.eqLocus y0_in_domain_X := by
      rintro _ ⟨j, rfl⟩
      exact congrArg (Prod.mk (q (x (f j)))) ((congrArg q (z j)).trans (map_zero q))
    have s1 := Subring.closure_le.2 (Set.insert_subset (congrArg (fun v : (DualNumber _)ˣ => v⁻¹.1) (Units.ext
      (Subring.closure_le.2 s0 c) : Units.map one_le_y_x.toMonoidHom u = Units.map y0_in_domain_X.toMonoidHom u)) s0)
    generalize Subring.closure (insert u⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j))) = S at etale_and_subring s1
    have : Algebra.Etale S (R ⧸ Ideal.span {(p : R)}) := etale_and_subring
    let _ := (y0_in_domain_X.comp S.subtype).toAlgebra
    have := Algebra.FormallyUnramified.ext' (R := S) (TrivSqZeroExt.fstHom ℤ _ _).toRingHom ⟨2, by
      rw [sq, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
      exact fun a (ha : a.fst = 0) b (hb : b.fst = 0) => TrivSqZeroExt.ext (by simp [ha]) (by simp [ha, hb])⟩
      ⟨one_le_y_x, fun s => s1 s.2⟩ ⟨y0_in_domain_X, fun _ => rfl⟩ fun s => by obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s; rfl
    choose d' hd using fun s => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1
      (show q (d s) = 0 from congrArg TrivSqZeroExt.snd (DFunLike.congr_fun this (Ideal.Quotient.mk _ s))))
    rw [hd, pow_succ']
    exact mul_dvd_mul_left _ (ih (d := .mk' d' fun a b => h.1.left (by simp only [mul_add, ← hd, map_add]))
      (fun a b => h.1.left (by simp only [AddMonoidHom.mk'_apply, mul_add, mul_left_comm (p : A), ← hd, L a b]))
      (fun j => h.1.left (by simp only [AddMonoidHom.mk'_apply, ← hd, z, mul_zero])) r)

theorem rel {κ ι : Type} [Algebra ℂ A] (S : Subalgebra ℂ (A × (κ → ℂ))) {ρ : ι → A} {r : κ → ι → ℂ} (h : ∀ j, (ρ j, (r · j)) ∈ S)
    {s : A} {u : κ → ℂ} (k : (s, u) ∈ S) (P : Polynomial (MvPolynomial ι ℂ)) :
    (P.eval₂ (MvPolynomial.aeval ρ).toRingHom s, fun z => P.eval₂ (MvPolynomial.eval (r z)) (u z)) ∈ S := by
  induction P using Polynomial.induction_on with
  | C a =>
    simp only [Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    induction a using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]; exact S.algebraMap_mem a
    | add f g hf hg => simp only [map_add]; exact add_mem hf hg
    | mul_X f j hf => simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X]; exact mul_mem hf (h j)
  | add f g hf hg => simp only [Polynomial.eval₂_add]; exact add_mem hf hg
  | monomial i a ih => simp only [pow_succ, ← mul_assoc, Polynomial.eval₂_mul_X]; exact mul_mem ih k
def hypotheses_structure_linearization_hypotheses : Subalgebra ℂ (PowerSeries ℂ × (ℂ → ℂ)) where
  carrier := {z | power_series_expansion_field_extension_approximation z.2 z.1}
  add_mem' h k := ⟨h.1.add k.1, fun i => by
    rw [Prod.fst_add, map_add, h.2, k.2, ← add_div, Prod.snd_add, iteratedDeriv_add h.1.contDiffAt k.1.contDiffAt]⟩
  mul_mem' h k := ⟨h.1.mul k.1, fun i => by
    rw [Prod.fst_mul, PowerSeries.coeff_mul, Prod.snd_mul, iteratedDeriv_mul h.1.contDiffAt k.1.contDiffAt,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_div]
    refine Finset.sum_congr rfl fun j m => ?_
    rw [h.2, k.2, Nat.cast_choose ℂ (Nat.lt_succ_iff.1 (Finset.mem_range.1 m))]
    have : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
    field_simp⟩
  algebraMap_mem' c := ⟨analyticAt_const, fun i => by
    change PowerSeries.coeff i (.C c) = iteratedDeriv i (fun _ => c) 0 / _
    rw [PowerSeries.coeff_C, iteratedDeriv_const]
    split_ifs with e <;> simp [e]⟩
theorem analytic_at_zero_local_agreement {φ ψ S} (h : power_series_expansion_field_extension_approximation φ S) (e : φ =ᶠ[𝓝 0] ψ) : power_series_expansion_field_extension_approximation ψ S := ⟨h.1.congr e, fun i => by rw [h.2, e.iteratedDeriv_eq]⟩
theorem constant_coeff_equals_value_at_zero {φ S} (h : power_series_expansion_field_extension_approximation φ S) : S.constantCoeff = φ 0 := by simpa using h.2 0
theorem implicit_function_analytic_solution {ι : Type} {ρ : ι → PowerSeries ℂ} {r : ℂ → ι → ℂ} (h : ∀ j, power_series_expansion_field_extension_approximation (r · j) (ρ j)) {φ : ℂ → ℂ} (analytic : AnalyticAt ℂ φ 0)
    {P : Polynomial (MvPolynomial ι ℂ)} (e : ∀ᶠ z in 𝓝 0, P.eval₂ (MvPolynomial.eval (r z)) (φ z) = 0)
    (d : P.derivative.eval₂ (MvPolynomial.eval (r 0)) (φ 0) ≠ 0) {S : PowerSeries ℂ}
    (z : P.eval₂ (MvPolynomial.aeval ρ).toRingHom S = 0) (c : S.constantCoeff = φ 0) : power_series_expansion_field_extension_approximation φ S := by
  have t : power_series_expansion_field_extension_approximation φ (.mk _) := ⟨analytic, fun i => PowerSeries.coeff_mk i _⟩
  refine IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (MvPolynomial.aeval ρ).toRingHom) ?_
    ((Polynomial.eval_map _ _).trans z) ?_ ?_ ▸ t
  · exact (Polynomial.eval_map _ _).trans (PowerSeries.ext fun i => ((analytic_at_zero_local_agreement (rel hypotheses_structure_linearization_hypotheses h t P) e).2 i).trans ((hypotheses_structure_linearization_hypotheses.zero_mem).2 i).symm)
  · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, constant_coeff_equals_value_at_zero t, c, sub_self]; exact not_isUnit_zero
  · rw [PowerSeries.isUnit_iff_constantCoeff, Polynomial.derivative_map, Polynomial.eval_map]
    exact ((constant_coeff_equals_value_at_zero (rel hypotheses_structure_linearization_hypotheses h t P.derivative)).trans_ne d).isUnit
def existence_of_special_jets (V : ValuationSubring ℂ) : Subalgebra ℂ (PowerSeries ℂ × ((PowerSeries V →ₐ[V] V) → ℂ)) where
  carrier := {z | ∃ (c : V) (G : PowerSeries V), c ≠ 0 ∧ .C c.1 * z.1 = G.map V.subtype ∧ ∀ ev, c * z.2 ev = ev G}
  add_mem' := fun ⟨c, G, c0, u, v⟩ ⟨d, F, d0, s, t⟩ => ⟨c * d, .C d * G + .C c * F, mul_ne_zero c0 d0, by
    simp only [map_add, map_mul, PowerSeries.map_C, ← u, ← s, MulMemClass.coe_mul, Prod.fst_add, ValuationSubring.subtype_apply]
    ring, fun ev => by
    simp only [map_add, map_mul, show ∀ a, ev (.C a) = a from ev.commutes, MulMemClass.coe_mul, AddMemClass.coe_add, ← v, ← t,
      Prod.snd_add, Pi.add_apply]
    ring⟩
  mul_mem' := fun ⟨c, G, c0, u, v⟩ ⟨d, F, d0, s, t⟩ => ⟨c * d, G * F, mul_ne_zero c0 d0, by
    simp only [map_mul, ← u, ← s, MulMemClass.coe_mul, Prod.fst_mul]; ring, fun ev => by
    simp only [map_mul, MulMemClass.coe_mul, ← v, ← t, Prod.snd_mul, Pi.mul_apply]; ring⟩
  algebraMap_mem' a := by
    obtain ⟨⟨b, c⟩, e⟩ := IsLocalization.surj (nonZeroDivisors V) a
    exact ⟨c, .C b, nonZeroDivisors.coe_ne_zero c, (map_mul _ _ a).symm.trans ((congrArg _ ((mul_comm _ _).trans e)).trans
      (PowerSeries.map_C _ b).symm), fun ev => ((mul_comm _ _).trans e).trans (congrArg _ (ev.commutes b).symm)⟩
theorem power_series_in_valuation_analytic_subalgebra {V : ValuationSubring ℂ} (G : PowerSeries V) : (G.map V.subtype, fun ev => (ev G).1) ∈ existence_of_special_jets V :=
  ⟨1, G, one_ne_zero, by simp, fun _ => one_mul _⟩
theorem valuation_analytic_power_series_zero_if_evals_zero {V : ValuationSubring ℂ} (h : p_adic_complete_regular p V) {S u} (m : (S, u) ∈ existence_of_special_jets V) (z : ∀ ev, u ev = 0) : S = 0 := by
  obtain ⟨c, G, c0, s, t⟩ := m
  rw [minimal_primes_degree_bound h fun ev => Subtype.ext ((t ev).symm.trans (mul_eq_zero_of_right _ (z ev))), map_zero] at s
  exact (mul_eq_zero.1 s).resolve_left fun e => c0 (Subtype.ext (PowerSeries.C_injective (e.trans (map_zero _).symm)))

end almost_complex_lattice_automorphic.transfer_data_structure_lie_adjugation_intertwining.T
