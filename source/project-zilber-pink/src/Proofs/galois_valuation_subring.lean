import Proofs.polynomial_ring_hom_galois

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.W.extended_structure_polynomial_ring_hom_triangulation
open Polynomial Set Function almost_complex_lattice_automorphic.existence_large_set almost_complex_lattice_automorphic.arithmetic_galois_representation_data
variable {a : galois_representation_data} {k j : ℕ} {h : a.H} {γ : a.G} {S : extended_structure_polynomial_ring_hom_triangulation a k} {x : S.F} {P : S.R} {κ : Type} {Z : κ → a.H} {V : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {e : ℕ} {χ : Finset (κ →₀ ℕ)}

theorem galois_fixes_monomial (u : S.is_valuation_weight_element (k * j) x h) (f : a.j γ ^ (k * j) * a.π γ h = h) (e : P.1 = monomial j x) : S.galois_group_representation γ P = P :=
  Subtype.ext ((S.group_action_monomial_coefficient γ e).trans (by rw [((u.fiber_set_bounded_dependence_structure γ).eq u).1 f, e]))
theorem coeff_in_subgroup_image {A : Subgroup a.G} (f : ∀ γ ∈ A, S.galois_group_representation γ P = P) (i : ℕ) : a.symplectic_change_of_basis A (k * i) ((S.r P).coeff i) := fun γ m =>
  (((coeff_r_is_kth_power P i).fiber_set_bounded_dependence_structure γ).eq (coeff_r_is_kth_power P i)).2 (by
    rw [pow_mul, ← polynomial_ring_hom_coeff_formula]; exact congrArg (fun Q : S.R => Q.1.coeff i) (f γ m))
theorem pi_fixes_ratio {u : S.F} (h : ∀ i, π (V i) * u = V i) (i l : κ) : π (V i / V l) = V i / V l := by
  by_cases z : u = 0
  · simp [show V l = 0 by rw [← h l, z, mul_zero]]
  rw [map_div₀, ← mul_div_mul_right _ _ z, h, h]
theorem is_valuation_weight_element.bounded_div_instance {w : ℕ} {y : S.F} {g : a.H} (u : S.is_valuation_weight_element w x h) (v : S.is_valuation_weight_element w y g) (n : g ≠ 0) : S.ψ (x / y) * S.ι g = S.ι h := by
  rw [u, v, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ (mt v.z.2 n)]
variable (S) in
def valuation_subring_data_valuation_subring_equivalence (y : a.Y) : Subring S.M where
  carrier := {m | ∃ j b g f, S.is_valuation_weight_element (k * j) b g ∧ a.ev y g ≠ 0 ∧ m * S.ι g = S.ι f}
  mul_mem' := by
    rintro _ _ ⟨_, _, _, f, u, n, p⟩ ⟨_, _, _, f', v, n', q⟩
    exact ⟨_, _, _, f * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by rw [map_mul, map_mul, ← p, ← q]; ring⟩
  add_mem' := by
    rintro _ _ ⟨_, _, g, f, u, n, p⟩ ⟨_, _, g', f', v, n', q⟩
    exact ⟨_, _, _, f * g' + g * f', mul_add k _ _ ▸ u.mul v, by simp [n, n'], by simp only [map_mul, map_add, ← p, ← q]; ring⟩
  one_mem' := ⟨0, 1, 1, 1, by simp [is_valuation_weight_element], by simp, one_mul _⟩
  zero_mem' := ⟨0, 1, 1, 0, by simp [is_valuation_weight_element], by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨_, _, _, f, u, n, p⟩
    exact ⟨_, _, _, -f, u, n, by rw [neg_mul, p, map_neg]⟩
theorem vec_in_subring {y : a.Y} {t : Fin a.n → S.M} (h : ∀ b, t b ∈ S.valuation_subring_data_valuation_subring_equivalence y) : S.alternating_bilinear_form_siegel_parabolic_covering t ∈ S.valuation_subring_data_valuation_subring_equivalence y := by
  rw [good_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_bilinear_form_siegel_parabolic_covering, Matrix.det_apply']
  refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun b _ => ?_)
  obtain ⟨_, _, g, f, u, n, p⟩ := h b
  refine ⟨_, _, _, a.d (σ b) f * g - f * a.d (σ b) g, mul_add k _ _ ▸ u.mul u, by simp [n], ?_⟩
  simp only [map_mul, map_sub, ← (S.shift_deriv _).2, ← p, (S.shift_deriv _).1.2, Matrix.of_apply, RingHom.id_apply]
  ring
variable (S) in
def main_hypotheses_bundle_automorphic_transfer_framework_2 (y : a.Y) : Subalgebra algebraic_closure_Q_in_C S.F :=
  { (S.valuation_subring_data_valuation_subring_equivalence y).comap S.ψ with algebraMap_mem' := fun c => ⟨0, 1, 1, _, by simp [is_valuation_weight_element], by simp, by simpa [is_valuation_weight_element] using (S.algebra_map_mul_zero_is_kth_power c).symm⟩ }
theorem unit_avoidance_subset {N : Type} [CommRing N] [Algebra algebraic_closure_Q_in_C N] (y : S.X) (τ : S.R →ₐ[algebraic_closure_Q_in_C] N) (u : ∀ g, ev y g ≠ 0 → IsUnit (τ g)) :
    (∀ c : S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1) ∧
      ∃ θ : S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2 →ₐ[algebraic_closure_Q_in_C] N, ∀ c (f g : S.R), C c.1 * g.1 = f.1 → θ c * τ g = τ f := by
  have q : ∀ c : S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2, ∃ f g : S.R, ev y g ≠ 0 ∧ C c.1 * g.1 = f.1 := fun ⟨c, j, b, g, f, v, n, p⟩ =>
    ⟨is_valuation_weight_element.monomial_two_var (j := j) (x := c * b) (h := f) (by rw [is_valuation_weight_element, ← p, v, map_mul, mul_assoc]), v.monomial_two_var, (eval_monomial_formula_kth_power_subalgebra_galois_action v rfl y).trans_ne
      (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero)), C_mul_monomial⟩
  obtain ⟨θ, t⟩ := ramification_condition_holds (i := S.R.val.toRingHom) Subtype.val_injective (C.comp (S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2).val.toRingHom) τ.toRingHom
    fun c => (q c).imp fun f => .imp fun g w => ⟨u g w.1, w.2⟩
  exact ⟨q, ⟨θ, fun c => by simpa using t (algebraMap algebraic_closure_Q_in_C _ c) (algebraMap algebraic_closure_Q_in_C _ c) 1 (mul_one _)⟩, t⟩
theorem jacobian_determinant_nonzero_kth_power_subalgebra_galois_action (r : ∀ i, S.is_valuation_weight_element (k * 1) (V i) (Z i)) {I : Fin (a.n + 1) → κ} (n : Z (I 0) ≠ 0) : S.is_valuation_weight_element (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.dot_product_eval (fun b => V (I b.succ) / V (I 0)) ^ k) (a.taylor_determinant (Z ∘ I) ^ k) := by
  rw [is_valuation_weight_element, map_pow, S.vandermonde_like_identity (f := Z ∘ I) n fun i => (r (I i)).bounded_div_instance (r _) n, S.delta_det_omega_factorization, comp_apply, r, map_mul, map_pow, map_pow]
  ring
theorem epsilon_difference_divisibility (r : ∀ i, S.is_valuation_weight_element (k * 1) (V i) (Z i)) (y : S.X) {I : Fin (a.n + 1) → κ} (n : a.ev y.2 (Z (I 0)) ≠ 0)
    (n' : a.ev y.2 (a.taylor_determinant (Z ∘ I)) ≠ 0) : ∃! τ : S.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries (Fin a.n) ℂ,
      (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧ τ (r (I 0)).monomial_two_var = .C (ev y (r (I 0)).monomial_two_var) ∧
        ∀ b, τ (r (I b.succ)).monomial_two_var = .C (ev y (r (I b.succ)).monomial_two_var) + .X b := by
  have z0 : Z (I 0) ≠ 0 := fun z => n (by rw [z, map_zero])
  have v0 := mt (r _).z.2 z0
  have w := S.vandermonde_like_identity (f := Z ∘ I) z0 fun i => (r (I i)).bounded_div_instance (r _) z0
  have o := right_ne_zero_of_mul (w.symm.trans_ne (S.spectrum_ncard fun z => n' (by rw [z, map_zero])))
  obtain ⟨D, co⟩ := S.submodule_finite_support_basis S.cof o
  have m : ∀ {j x h}, S.is_valuation_weight_element (k * j) x h → x / V (I 0) ^ j ∈ S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2 := fun {j} _ _ u =>
    have := (mul_one k ▸ r (I 0) :).pow j
    ⟨j, _, _, _, this, by simp [n], u.bounded_div_instance this (pow_ne_zero _ z0)⟩
  have h1 := fun b : Fin a.n => (pow_one (V (I 0)) ▸ m (r (I b.succ)) :)
  have s0 := (eval_monomial_formula_kth_power_subalgebra_galois_action (P := (r (I 0)).monomial_two_var) (r _) rfl y).trans_ne (mul_ne_zero n (pow_ne_zero _ y.1.ne_zero))
  have e1 : ∀ b : Fin a.n, C (V (I b.succ) / V (I 0)) * (r (I 0)).monomial_two_var.1 = (r (I b.succ)).monomial_two_var.1 := fun b =>
    C_mul_monomial.trans (congrArg _ (div_mul_cancel₀ _ v0))
  have e2 : ∀ {j x h} (u : S.is_valuation_weight_element (k * j) x h), C (x / V (I 0) ^ j) * ((r (I 0)).monomial_two_var ^ j).1 = u.monomial_two_var.1 := fun u => by
    simp [is_valuation_weight_element.monomial_two_var, monomial_pow, C_mul_monomial, v0]
  obtain ⟨q, ε, hε⟩ := unit_avoidance_subset y (ev y) fun _ => Ne.isUnit
  obtain ⟨θ, ⟨t0, t1, t2⟩, un⟩ := co.has_deriv_unique_ring_hom_ext (S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2) h1 (fun b c u => by
    have := co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.shift_deriv p).1.1], by simp [(S.shift_deriv p).1.2]⟩) S.ψ.injective
      (update (fun b => V (I b.succ) / V (I 0)) b c)
    rw [show (Matrix.of fun p l => D p (update (fun b => V (I b.succ) / V (I 0)) b c l)) =
      (1 : Matrix _ _ _).updateCol b fun p => D p c from Matrix.ext fun p l => by
        simp only [Matrix.of_apply, update_apply, Matrix.updateCol_apply, apply_ite (D p), co.dt, Matrix.one_apply, eq_comm],
      ← Matrix.cramer_apply, Matrix.cramer_one] at this
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_one.2 S.nonunit_iff_valuation_lt_one.1
    refine (congrArg (· ∈ S.valuation_subring_data_valuation_subring_equivalence y.2) ((inv_mul_eq_iff_eq_mul₀ o).2 this)).mp (mul_mem ⟨_, _, _, Z (I 0) ^ (a.n + 1) *
      a.taylor_determinant (Z ∘ I) ^ l, jacobian_determinant_nonzero_kth_power_subalgebra_galois_action r z0, by simp [n'], ?_⟩ (vec_in_subring fun i => ?_))
    · rw [inv_mul_eq_iff_eq_mul₀ o, congrArg (a.taylor_determinant (Z ∘ I) ^ ·) hl, pow_succ', map_mul, w, map_mul, map_pow _ (Z _), comp_apply]
      ring
    · rw [update_apply]
      split_ifs
      exacts [u, h1 i]) ε (inv_ne_zero s0)
  have key : ∀ τ : S.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries (Fin a.n) ℂ, (∀ f, MvPowerSeries.constantCoeff (τ f) = ev y f) ∧
      τ (r (I 0)).monomial_two_var = .C (ev y (r (I 0)).monomial_two_var) ∧ (∀ b, τ (r (I b.succ)).monomial_two_var = .C (ev y (r (I b.succ)).monomial_two_var) + .X b) →
      ∀ {j x h} (u : S.is_valuation_weight_element (k * j) x h), τ u.monomial_two_var = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).monomial_two_var) ^ j := fun τ ⟨p1, p2, two_pow_le_ack_three⟩ _ _ _ u => by
    obtain ⟨-, θ', t⟩ := unit_avoidance_subset y τ fun g n => MvPowerSeries.isUnit_iff_constantCoeff.2 ((p1 g).trans_ne n).isUnit
    rw [← t ⟨_, m u⟩ _ _ (e2 u), map_pow, p2, ← un θ'.toRingHom ⟨fun c => (θ'.commutes c).trans
      (show algebraMap ℂ _ c.1 = _ from MvPowerSeries.algebraMap_apply), fun c => (q c).elim fun f ⟨g, n, e⟩ => mul_right_cancel₀ n (by
      rw [hε c f g e, ← p1, ← p1, ← map_mul, ← t c f g e]; rfl), fun b => (s0.isUnit.map MvPowerSeries.C).mul_right_cancel (by
      rw [add_mul, mul_right_comm, ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul, ← two_pow_le_ack_three,
        ← p2, ← t ⟨_, h1 b⟩ _ _ (e1 b)]; rfl)⟩]
    rfl
  refine existsUnique_of_exists_of_unique ?_ fun τ τ' u v => AlgHom.ext fun f => by
    rw [fin3_sum_eq_n f, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (key τ u _).trans (key τ' v _).symm
  have upper_triangular_forces_zero_column := map_injective (S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2).val.toRingHom Subtype.val_injective
  obtain ⟨μ, hμ⟩ := bounded_factorial_instance (α := mapRingHom (S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2).val.toRingHom) upper_triangular_forces_zero_column ((scaled_matrix (.id _) (V (I 0))⁻¹).comp S.R.val.toRingHom) fun P =>
    (lifts_iff_coeff_lifts _).2 fun i => ⟨⟨_, m (coeff_r_is_kth_power P i)⟩, ((polynomial_ring_hom_coeff_formula _ _ _ _).trans (by rw [inv_pow, ← div_eq_mul_inv]; rfl)).symm⟩
  obtain ⟨τ, p⟩ : ∃ τ : S.R →+* MvPowerSeries (Fin a.n) ℂ, ∀ {j x h} (u : S.is_valuation_weight_element (k * j) x h),
      τ u.monomial_two_var = θ ⟨_, m u⟩ * .C (ev y (r (I 0)).monomial_two_var) ^ j :=
    ⟨(eval₂RingHom θ (.C (ev y (r (I 0)).monomial_two_var))).comp μ, fun {j} _ _ u => (congrArg (eval₂ _ _) (show μ u.monomial_two_var =
      monomial j ⟨_, m u⟩ from upper_triangular_forces_zero_column ((hμ _).trans ((polynomial_ring_hom_monomial_formula _ _ _ _).trans (by simp [div_eq_mul_inv]))))).trans
        (eval₂_monomial _ _)⟩
  refine ⟨⟨τ, fun c => (p (S.algebra_map_mul_zero_is_kth_power c)).trans ?_⟩, fun f => ?_, (p _).trans ?_, fun b => (p _).trans ?_⟩
  · rw [pow_zero (MvPowerSeries.C _), mul_one]
    exact (congrArg θ (Subtype.ext (by simp))).trans ((t0 c).trans (MvPowerSeries.algebraMap_apply (R := ℂ)).symm)
  · rw [fin3_sum_eq_n f, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (congrArg _ (p _)).trans (by simp [t1, ← hε ⟨_, m (coeff_r_is_kth_power f i)⟩ _ _ (e2 _)])
  · rw [show (⟨_, m (r (I 0))⟩ : S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2) = 1 from Subtype.ext (by simp [v0]), map_one, one_mul, pow_one]
  · rw [show (⟨_, m (r (I b.succ))⟩ : S.main_hypotheses_bundle_automorphic_transfer_framework_2 y.2) = ⟨_, h1 b⟩ from Subtype.ext (by simp), t2, pow_one, add_mul, mul_right_comm,
      ← map_mul, ← map_mul, hε ⟨_, h1 b⟩ _ _ (e1 b), inv_mul_cancel₀ s0, map_one, one_mul]

variable [Fintype κ]
theorem homogeneous_aeval_monomial (r : ∀ i, S.is_valuation_weight_element (k * 1) (V i) (Z i)) {Q : MvPolynomial κ algebraic_closure_Q_in_C} (q : Q.IsHomogeneous j) :
    (MvPolynomial.aeval (fun i => (r i).monomial_two_var) Q).1 = monomial j (MvPolynomial.aeval V Q) := by
  rw [← C_mul_X_pow_eq_monomial, show C (MvPolynomial.aeval V Q) = _ from MvPolynomial.comp_aeval_apply V CAlgHom Q, ← aeval_scaled_homogeneous_subring_filter_adjoin q]
  exact (MvPolynomial.comp_aeval_apply _ S.R.val Q).trans (congrArg (MvPolynomial.aeval · Q)
    (funext fun i => C_mul_X_eq_monomial.symm))
theorem linear_map_aeval_scalar (r : ∀ i, S.is_valuation_weight_element (k * 1) (V i) (Z i)) {Q : MvPolynomial κ ℂ} (q : Q.IsHomogeneous j)
    (u : S.is_valuation_weight_element (k * j) x (MvPolynomial.aeval Z Q)) (Λ : ℂ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) : MvPolynomial.aeval V (compose_single Λ Q) = Λ 1 • x := by
  obtain ⟨L, l⟩ := S.linear_map_lift Λ
  rw [is_valuation_weight_element, homogeneous_polynomial_weight r q, mul_one, mul_left_inj' (pow_ne_zero _ S.omega_ne_zero_x.1)] at u
  rw [← l.mulVec_single_diag, u, ← l, map_one, one_mul]
variable (Γ Z V e χ) in
structure good_point_struct : Prop where
  re : ∀ i, S.is_valuation_weight_element (k * 1) (V i) (Z i)
  op : Γ ∈ a.Op ∧ ∀ A ∈ a.Op, A.relIndex Γ ≠ 0
  theta_specialization : ∀ i, a.symplectic_change_of_basis Γ (k * 1) (Z i)
  full : ∀ j f, a.symplectic_change_of_basis Γ (k * j) f → ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous j ∧ f = MvPolynomial.aeval Z P
  free : ∀ g ∈ Γ, ∀ y : a.Y, g • y = y → g = 1
  embed_to_r_vector : ∀ A ≤ Γ, ∀ y y' : a.Y, (∀ g ∈ A, y' ≠ g • y) → ∃ i f, a.symplectic_change_of_basis A i f ∧ a.ev y' f ≠ 0 ∧ a.ev y f = 0
  wz : ∀ y, ∃ I, a.ev y (Z (I 0)) ≠ 0 ∧ a.ev y (a.taylor_determinant (Z ∘ I)) ≠ 0
  degree_eq_e : 0 < e ∧ ∀ c ∈ χ, c.degree = e
  p1 : ∀ y, ∃ c ∈ χ, ∀ i ∈ c.support, a.ev y (Z i) ≠ 0
  p2 : ∀ w : κ → ℂ, (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) → (∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j →
    MvPolynomial.aeval Z P = 0 → MvPolynomial.aeval w P = 0) → ∃ y : S.X, ∀ i, w i = a.ev y.2 (Z i) * y.1.1 ^ 1
namespace good_point_struct
variable (m : good_point_struct Z V Γ e χ)
include m
theorem span_implies (g : γ ∈ Γ) (i : κ) : S.galois_group_representation γ (m.re i).monomial_two_var = (m.re i).monomial_two_var := galois_fixes_monomial (m.re i) (m.theta_specialization i γ g) rfl
theorem pair_preserves_property_F (f : S.R) : (∀ γ ∈ Γ, S.galois_group_representation γ f = f) ↔ f ∈ Algebra.adjoin algebraic_closure_Q_in_C (range fun i => (m.re i).monomial_two_var) := by
  refine ⟨fun u => ?_, fun u γ g => Algebra.adjoin_le (S := AlgHom.equalizer (S.galois_group_representation γ).toAlgHom (.id _ _))
    (range_subset_iff.2 (m.span_implies g)) u⟩
  obtain ⟨Λ, l⟩ := (Algebra.linearMap algebraic_closure_Q_in_C ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (algebraMap algebraic_closure_Q_in_C ℂ).injective)
  rw [fin3_sum_eq_n f]
  refine sum_mem fun i _ => (m.full i _ (coeff_in_subgroup_image u i)).elim fun Q q => eta_in_adjoin_extension.2 ⟨compose_single Λ Q, Subtype.ext ?_⟩
  rw [homogeneous_aeval_monomial m.re (apply_functional_preserves_homogeneity Λ q.1), linear_map_aeval_scalar m.re q.1 (q.2 ▸ coeff_r_is_kth_power f i), show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul]
  rfl
theorem inst_mem_setOf {A : Subgroup a.G} (o : A ∈ a.Op) (l : A ≤ Γ) (y y' : S.X) (u : ∀ f, (∀ γ ∈ A, S.galois_group_representation γ f = f) → ev y' f = ev y f) :
    ∃ g ∈ A, y' = g • y := by
  obtain ⟨g, b, p⟩ : ∃ g ∈ A, y'.2 = g • y.2 := by_contra fun n => by
    obtain ⟨i, f, f1, f2, l_fixes_vector_c⟩ := m.embed_to_r_vector A l _ _ fun g b p => n ⟨g, b, p⟩
    obtain ⟨_, c, x, h, q, w⟩ := S.weight_element_decomposition_galois_invariant o (mul_comm i k ▸ power_of_bounded_function_q_submodule_and_formal_series f1 k)
    have : ∀ y : S.X, a.ev y.2 f ^ k * y.1.1 ^ i = ∑ l, c l * ev y (q l).1.monomial_two_var := fun y => by
      simp only [← map_pow, w, map_sum, map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc, fun l => eval_monomial_formula_kth_power_subalgebra_galois_action (q l).1
        (P := (q l).1.monomial_two_var) rfl y]
    refine mul_ne_zero (pow_ne_zero k f2) (pow_ne_zero i y'.1.ne_zero) ?_
    rw [this, Finset.sum_congr rfl fun l _ => congrArg _ (u _ fun γ g => Subtype.ext ((S.group_action_monomial_coefficient γ rfl).trans
      (congrArg _ ((q l).2 γ g)))), ← this, l_fixes_vector_c, zero_pow S.nonunit_iff_valuation_lt_one.1.ne', zero_mul]
  obtain ⟨I, n, -⟩ := m.wz y'.2
  have := (u _ fun γ g => m.span_implies (l g) (I 0)).trans (S.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g _ y).symm
  rw [m.span_implies (l b), eval_monomial_formula_kth_power_subalgebra_galois_action (m.re _) rfl, eval_monomial_formula_kth_power_subalgebra_galois_action (m.re _) rfl, pow_one, pow_one] at this
  exact ⟨g, b, Prod.ext (Units.ext (mul_left_cancel₀ n (this.trans (congrArg (a.ev · _ * _) p.symm)))) p⟩
theorem special_mu_set (w : κ → ℂ) : (∃ y, w = fun i => ev y (m.re i).monomial_two_var) ↔ (∃ c ∈ χ, ∀ i ∈ c.support, w i ≠ 0) ∧
    ∀ P : MvPolynomial κ algebraic_closure_Q_in_C, MvPolynomial.aeval (fun i => (m.re i).monomial_two_var) P = 0 → MvPolynomial.aeval w P = 0 := by
  refine ⟨?_, fun ⟨c, u⟩ => (m.p2 w c fun j P p z => by_contra fun n => (nonvanishing_witnessed_by_coefficient_functional n).elim fun Λ t => t (u _ (Subtype.ext ?_))).imp
    fun y t => funext fun i => (t i).trans (eval_monomial_formula_kth_power_subalgebra_galois_action (m.re i) rfl y).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(m.p1 y.2).imp fun c u => ⟨u.1, fun i v => (eval_monomial_formula_kth_power_subalgebra_galois_action (m.re i) rfl y).trans_ne (mul_ne_zero (u.2 i v)
      (pow_ne_zero _ y.1.ne_zero))⟩, fun P p => (MvPolynomial.comp_aeval_apply _ (ev y) P).symm.trans (by rw [p, map_zero])⟩
  · rw [homogeneous_aeval_monomial m.re (apply_functional_preserves_homogeneity Λ p), linear_map_aeval_scalar m.re p (x := 0) (by simp [is_valuation_weight_element, z]), smul_zero, map_zero]
    rfl
theorem jacobian_element_exists (I : Fin (a.n + 1) → κ) : ∃ h, S.is_valuation_weight_element (k * (k * (a.n + 1) + 1))
    (V (I 0) ^ (k * (a.n + 1)) * S.dot_product_eval (fun b => V (I b.succ) / V (I 0)) ^ k) h := by
  by_cases z : Z (I 0) = 0
  exacts [⟨0, by simp [is_valuation_weight_element, (m.re _).z.1 z, S.nonunit_iff_valuation_lt_one.1.ne']⟩, ⟨_, jacobian_determinant_nonzero_kth_power_subalgebra_galois_action m.re z⟩]
theorem gamma_fixes_jacobian_element (I : Fin (a.n + 1) → κ) (g : γ ∈ Γ) : S.galois_group_representation γ (m.jacobian_element_exists I).choose_spec.monomial_two_var = (m.jacobian_element_exists I).choose_spec.monomial_two_var := by
  have u := fun i => (((m.re i).fiber_set_bounded_dependence_structure γ).eq (m.re i)).1 (m.theta_specialization i γ g)
  have := S.discriminant_ring_hom_identity (S.π γ) fun b => V (I b.succ) / V (I 0)
  simp only [pi_fixes_ratio u] at this
  refine Subtype.ext ((S.group_action_monomial_coefficient γ rfl).trans (congrArg _ (Eq.trans ?_ (congrArg₂ (· ^ _ * · ^ k) (u (I 0)) this.symm))))
  simp only [map_mul, map_pow]
  ring
def product_height : S.T.main_structure_graded_algebra_evaluation_complex where
  κ := κ
  z i := (m.re i).monomial_two_var
  integer_matrix_one i := digit_weighted_with_piecewise_gamma.2 ⟨_, _, m.re i, rfl⟩
  Γ := Γ
  op := m.op
  full := m.pair_preserves_property_F
  free g b x _ h := m.free g b x.2 (congrArg Prod.snd h)
  sep _ := m.inst_mem_setOf
  e := e
  χ := χ
  degree_eq_e := m.degree_eq_e
  special_mu_set := m.special_mu_set
  J I := (m.jacobian_element_exists I).choose_spec.monomial_two_var
  jac I t h := by
    obtain rfl : t = fun b => V (I b.succ) / V (I 0) := funext fun b => (S.e.comp C).injective ((h b).trans (S.ratio_of_monomials_via_C 1 _ _))
    refine Eq.trans ?_ (congrArg (S.e (monomial 1 (V (I 0))) ^ (k * (a.n + 1)) * ·) (S.atom_2 _).symm)
    simp only [← map_pow, ← map_mul, monomial_pow, monomial_mul_monomial, one_mul]
    rfl
  congruence_vanishing_with_moment_data I _ := m.gamma_fixes_jacobian_element I
  derivative_injectivity y := (m.wz y.2).imp fun I n => ⟨(map_mul (ev y) _ _).trans_ne (mul_ne_zero ((eval_monomial_formula_kth_power_subalgebra_galois_action (m.re _) rfl y).trans_ne
    (mul_ne_zero n.1 (pow_ne_zero _ y.1.ne_zero))) ((eval_monomial_formula_kth_power_subalgebra_galois_action (jacobian_determinant_nonzero_kth_power_subalgebra_galois_action m.re fun z => n.1 (by rw [z, map_zero])) rfl y).trans_ne
    (mul_ne_zero (by simp [n.2]) (pow_ne_zero _ y.1.ne_zero)))), epsilon_difference_divisibility m.re y n.1 n.2⟩
theorem constructed_degree_eq_e : m.product_height.e = e := rfl
end good_point_struct

end almost_complex_lattice_automorphic.galois_analytic_division_framework.W.extended_structure_polynomial_ring_hom_triangulation
