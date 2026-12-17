import Proofs.approximation_homogeneous

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.W
open Polynomial Set Function almost_complex_lattice_automorphic.existence_large_set almost_complex_lattice_automorphic.arithmetic_galois_representation_data
variable {a : galois_representation_data} {k j : ℕ} {h : a.H} {γ : a.G}

def scaled_matrix {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) : F[X] →+* M[X] :=
  (compRingHom (C u * X)).comp (mapRingHom π)
theorem polynomial_ring_hom_coeff_formula {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (P : F[X]) (i : ℕ) :
    (scaled_matrix π u P).coeff i = π (P.coeff i) * u ^ i := by simp [scaled_matrix]
theorem polynomial_ring_hom_monomial_formula {F M : Type} [CommRing F] [CommRing M] (π : F →+* M) (u : M) (x : F) (i : ℕ) :
    scaled_matrix π u (monomial i x) = monomial i (π x * u ^ i) := Polynomial.ext fun l => by
  rw [polynomial_ring_hom_coeff_formula, coeff_monomial, coeff_monomial]
  split_ifs with e <;> simp [e]
theorem smul_zero_is_zero {Q : a.H[X]} (h : ∀ y (s : ℂˣ), Q.eval₂ (a.ev y).toRingHom s = 0) : Q = 0 := Polynomial.ext fun i => eval_constant_coeff fun y => by
  simpa using congrArg (fun p : ℂ[X] => p.coeff i) (eq_zero_of_infinite_isRoot (Q.map (a.ev y).toRingHom)
    ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s v => (eval_map _ _).trans (h y (Units.mk0 s v))))

namespace extended_structure_polynomial_ring_hom_triangulation
variable (S : extended_structure_polynomial_ring_hom_triangulation a k)
theorem algebra_map_mul_zero_is_kth_power (c : algebraic_closure_Q_in_C) : S.is_valuation_weight_element (k * 0) (algebraMap algebraic_closure_Q_in_C _ c) (algebraMap ℂ _ c.1) := by
  rw [is_valuation_weight_element, mul_zero, pow_zero, mul_one, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]; rfl
def R : Subalgebra algebraic_closure_Q_in_C S.F[X] :=
  { (mapRingHom S.ι).range.comap (scaled_matrix S.ψ (S.ω ^ k)) with
    algebraMap_mem' := fun c => ⟨C (algebraMap ℂ _ c.1), (map_C _).trans ((congrArg C ((S.algebra_map_mul_zero_is_kth_power c).trans (by
      rw [pow_mul]))).trans (polynomial_ring_hom_monomial_formula _ _ _ 0).symm)⟩ }
theorem exists_ring_hom_R_to_H : ∃ r : S.R →+* a.H[X], ∀ P, (r P).map S.ι = scaled_matrix S.ψ (S.ω ^ k) P.1 :=
  bounded_factorial_instance (α := mapRingHom S.ι) (map_injective _ S.inj) ((scaled_matrix S.ψ (S.ω ^ k)).comp S.R.val.toRingHom) fun P => P.2
def r : S.R →+* a.H[X] := S.exists_ring_hom_R_to_H.choose
variable {S} {x : S.F} {P : S.R} {π π' : S.F →+* S.F}
theorem mem_R_iff {P : S.F[X]} : P ∈ S.R ↔ ∀ i, ∃ h, S.is_valuation_weight_element (k * i) (P.coeff i) h :=
  (lifts_iff_coeff_lifts (f := S.ι) _).trans (forall_congr' fun i => by rw [polynomial_ring_hom_coeff_formula, ← pow_mul]; rfl)
theorem coeff_r_is_kth_power (P : S.R) (i : ℕ) : S.is_valuation_weight_element (k * i) (P.1.coeff i) ((S.r P).coeff i) := by
  rw [is_valuation_weight_element, ← coeff_map, pow_mul, ← polynomial_ring_hom_coeff_formula]; exact congrArg (·.coeff i) (S.exists_ring_hom_R_to_H.choose_spec P)
theorem is_valuation_weight_element.co (u : S.is_valuation_weight_element (k * j) x h) (i : ℕ) : S.is_valuation_weight_element (k * i) ((monomial j x).coeff i) ((monomial j h).coeff i) := by
  rw [coeff_monomial, coeff_monomial]
  split_ifs with e
  exacts [e ▸ u, by simp [is_valuation_weight_element]]
def is_valuation_weight_element.monomial_two_var (u : S.is_valuation_weight_element (k * j) x h) : S.R := ⟨monomial j x, mem_R_iff.2 fun i => ⟨_, u.co i⟩⟩
theorem fin3_sum_eq_n (P : S.R) : P = ∑ i ∈ Finset.range (P.1.natDegree + 1), (coeff_r_is_kth_power P i).monomial_two_var :=
  Subtype.ext (P.1.as_sum_range.trans (map_sum S.R.val (fun i => (coeff_r_is_kth_power P i).monomial_two_var) _).symm)
theorem integral_implies_mem_R {P : S.F[X]} (h : IsIntegral S.R P) : P ∈ S.R := mem_R_iff.2 fun i => by
  let := Polynomial.algebra a.H S.M
  have := (h.map_of_comp_eq S.r (scaled_matrix S.ψ (S.ω ^ k)) (RingHom.ext S.exists_ring_hom_R_to_H.choose_spec)).coeff i
  rw [polynomial_ring_hom_coeff_formula, ← pow_mul] at this
  exact IsIntegrallyClosed.isIntegral_iff.1 this
theorem exists_denominator_in_R (P : S.F[X]) : ∃ g : S.R, g.1 ≠ 0 ∧ P * g ∈ S.R := by
  induction P using Polynomial.induction_on' with
  | add _ _ u v =>
    obtain ⟨g, g_at_base, u⟩ := u
    obtain ⟨f, f_i_nonzero, v⟩ := v
    exact ⟨g * f, mul_ne_zero g_at_base f_i_nonzero, by
      convert add_mem (mul_mem u f.2) (mul_mem v g.2) using 1
      rw [MulMemClass.coe_mul]; ring⟩
  | monomial j x =>
    obtain ⟨-, -, -, y, h, y0_in_domain_X, r, -⟩ := S.nonunit_iff_valuation_lt_one
    obtain ⟨i, b, index_three, ⟨_, u⟩, _, v⟩ := S.bottom_product_avoidance (x / y ^ j)
    refine ⟨u.monomial_two_var, (monomial_eq_zero_iff _ _).not.2 index_three, ?_⟩
    convert mul_mem (r.pow j).monomial_two_var.2 v.monomial_two_var.2 using 1
    simp only [is_valuation_weight_element.monomial_two_var, monomial_mul_monomial, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero j y0_in_domain_X)]
variable (S)
def X (_ : extended_structure_polynomial_ring_hom_triangulation a k) : Type := ℂˣ × a.Y
def pair_well_formed (γ : a.G) (y : a.Y) : ℂˣ := Units.mk0 _ (jacobian_nonzero_on_domain S.cocycle_property γ (γ • y)) ^ k
instance : MulAction ℂˣ S.X where
  smul s x := (s * x.1, x.2)
  one_smul _ := Prod.ext (one_mul _) rfl
  mul_smul _ _ _ := Prod.ext (mul_assoc _ _ _) rfl
theorem product_closed_in (γ β : a.G) (y : a.Y) : S.pair_well_formed (γ * β) y = S.pair_well_formed β y * S.pair_well_formed γ (β • y) := Units.ext (by
  simp [pair_well_formed, S.cocycle_property.2, mul_smul, a.h_eval_equivariant, mul_pow, mul_comm])
instance : MulAction a.G S.X where
  smul γ x := (x.1 / S.pair_well_formed γ x.2, γ • x.2)
  one_smul _ := Prod.ext (div_eq_self.2 (Units.ext (by simp [pair_well_formed, S.cocycle_property.1]))) (one_smul _ _)
  mul_smul _ _ _ := Prod.ext ((congrArg _ (S.product_closed_in _ _ _)).trans (div_div _ _ _).symm) (mul_smul _ _ _)
variable {S}
theorem monomial_eval_substitution (u : S.is_valuation_weight_element (k * j) x h) (e : P.1 = monomial j x) : S.r P = monomial j h :=
  Polynomial.ext fun i => ((coeff_r_is_kth_power P i).eq (u.co i)).2 (congrArg (·.coeff i) e)
def ev (y : S.X) : S.R →ₐ[algebraic_closure_Q_in_C] ℂ := ⟨(eval₂RingHom (a.ev y.2).toRingHom y.1.1).comp S.r, fun c =>
  (congrArg (eval₂ _ _) (monomial_eval_substitution (S.algebra_map_mul_zero_is_kth_power c) rfl)).trans ((eval₂_C _ _).trans ((a.ev y.2).commutes _))⟩
theorem eval_monomial_formula_kth_power_subalgebra_galois_action (u : S.is_valuation_weight_element (k * j) x h) (e : P.1 = monomial j x) (y : S.X) : ev y P = a.ev y.2 h * y.1.1 ^ j :=
  (congrArg (eval₂ _ _) (monomial_eval_substitution u e)).trans (eval₂_monomial _ _)
theorem digit_weighted_with_piecewise_gamma : parabolic_automorphism_structure j (ev · P) ↔ ∃ x h, S.is_valuation_weight_element (k * j) x h ∧ P.1 = monomial j x := by
  refine ⟨fun u => ⟨_, _, coeff_r_is_kth_power P j, Polynomial.ext fun i => ?_⟩, fun ⟨x, h, u, e⟩ s y => ?_⟩
  · have := sub_eq_zero.1 (smul_zero_is_zero (Q := S.r P - monomial j ((S.r P).eval 1)) fun y s => by
      rw [eval₂_sub, eval₂_monomial, ← eval₂_at_one, mul_comm, sub_eq_zero]
      exact (congrArg (fun t : ℂˣ => eval₂ _ t.1 _) (mul_one s).symm).trans (u s (1, y)))
    rw [coeff_monomial]
    split_ifs with e
    exacts [e ▸ rfl, (coeff_r_is_kth_power P i).z.1 (by rw [this, coeff_monomial, if_neg e])]
  · simp only [eval_monomial_formula_kth_power_subalgebra_galois_action u e]
    exact (congrArg _ (mul_pow _ _ _)).trans (mul_left_comm _ _ _)
theorem lift_equiv (s : Set S.R) (h : LinearIndepOn algebraic_closure_Q_in_C id s) : LinearIndepOn ℂ (fun f x => ev x f) s :=
  linearIndepOn_iff'.2 fun t c u e i m => (Module.forall_dual_apply_eq_zero_iff algebraic_closure_Q_in_C _).1 fun Λ => by
    have := smul_zero_is_zero (Q := ∑ b ∈ t, C (algebraMap ℂ _ (c b)) * S.r b) fun y s => by
      rw [eval₂_finsetSum]
      refine (Finset.sum_congr rfl fun b _ => ?_).trans ((Finset.sum_apply (show S.X from (s, y)) t _).symm.trans (congrFun e _))
      rw [eval₂_mul, eval₂_C]
      exact congrArg (· * _) ((a.ev y).commutes _)
    refine linearIndepOn_iff'.1 h t (fun b => Λ (c b)) u (Subtype.ext (Polynomial.ext fun l => ?_)) i m
    simpa using closure_implies_universe_membership (fun b => coeff_r_is_kth_power b l) (s := t) (c := c) (by
      simpa [Algebra.smul_def] using congrArg (·.coeff l) this) Λ
abbrev iterated_power_tower_bounded_height_finiteness (π : S.F →+* S.F) : S.F[X] →+* S.F[X] := scaled_matrix π (S.twisted_discriminant π ^ k)
theorem polynomial_ring_hom_composition {sieve_param_2 : S.F →+* S.F} (e : ∀ x, π (π' x) = sieve_param_2 x) (P : S.F[X]) : iterated_power_tower_bounded_height_finiteness π (iterated_power_tower_bounded_height_finiteness π' P) = iterated_power_tower_bounded_height_finiteness sieve_param_2 P :=
  Polynomial.ext fun i => by
    rw [polynomial_ring_hom_coeff_formula, polynomial_ring_hom_coeff_formula, polynomial_ring_hom_coeff_formula, show S.twisted_discriminant sieve_param_2 = S.twisted_discriminant π * π (S.twisted_discriminant π') by simp only [twisted_discriminant, ← e]; exact S.discriminant_ring_hom_identity π _, ← e]
    simp only [map_mul, map_pow]
    ring
theorem polynomial_ring_hom_fixes_coefficients {P : S.F[X]} (e : ∀ b, π (S.t b) = S.t b) (e' : ∀ i, π (P.coeff i) = P.coeff i) : iterated_power_tower_bounded_height_finiteness π P = P :=
  Polynomial.ext fun i => by simp [polynomial_ring_hom_coeff_formula, S.twisted_discriminant_trivial e, e']
def gamma_in_level3_implies_L_property (e : ∀ x, π (π' x) = x) (e' : ∀ x, π' (π x) = x) (m : ∀ P ∈ S.R, iterated_power_tower_bounded_height_finiteness π P ∈ S.R) (m' : ∀ P ∈ S.R, iterated_power_tower_bounded_height_finiteness π' P ∈ S.R) :
    S.R ≃+* S.R := .ofRingHom ((iterated_power_tower_bounded_height_finiteness π).restrict _ _ m) ((iterated_power_tower_bounded_height_finiteness π').restrict _ _ m')
  (RingHom.ext fun P => Subtype.ext ((polynomial_ring_hom_composition (sieve_param_2 := .id _) e P.1).trans (polynomial_ring_hom_fixes_coefficients (fun _ => rfl) fun _ => rfl)))
  (RingHom.ext fun P => Subtype.ext ((polynomial_ring_hom_composition (sieve_param_2 := .id _) e' P.1).trans (polynomial_ring_hom_fixes_coefficients (fun _ => rfl) fun _ => rfl)))
theorem pi_mul_action (γ β : a.G) (x : S.F) : S.π γ (S.π β x) = S.π (γ * β) x := S.ψ.injective (by simp [S.psi_equivariant])
theorem pi_one_is_identity (x : S.F) : S.π 1 x = x := S.ψ.injective (by simp [S.psi_equivariant])
theorem pi_fixes_algebra_map (γ : a.G) (c : algebraic_closure_Q_in_C) : S.π γ (algebraMap algebraic_closure_Q_in_C _ c) = algebraMap algebraic_closure_Q_in_C _ c := S.ψ.injective (by
  rw [S.psi_equivariant, ← IsScalarTower.algebraMap_apply]; exact (S.ρ γ).commutes c.1)
theorem pi_preserves_subring (γ : a.G) : ∀ P ∈ S.R, iterated_power_tower_bounded_height_finiteness (S.π γ) P ∈ S.R := fun P u => mem_R_iff.2 fun i => ⟨_, by
  rw [polynomial_ring_hom_coeff_formula, ← pow_mul]; exact (coeff_r_is_kth_power ⟨P, u⟩ i).fiber_set_bounded_dependence_structure γ⟩
theorem pi_maps_constant_polynomial (c : algebraic_closure_Q_in_C) : iterated_power_tower_bounded_height_finiteness π (algebraMap algebraic_closure_Q_in_C _ c) = C (π (algebraMap algebraic_closure_Q_in_C _ c)) := (polynomial_ring_hom_monomial_formula _ _ _ 0).trans (by simp)
theorem pi_fixes_invariant_element {A : Subgroup a.G} {w : ℕ} {f g : a.H} (u : a.symplectic_change_of_basis A w f) (v : a.symplectic_change_of_basis A w g) (n : g ≠ 0) (e : S.ψ x * S.ι g = S.ι f)
    (m : γ ∈ A) : S.π γ x = x := S.ψ.injective (mul_right_cancel₀ (S.spectrum_ncard n) (by
  rw [e, ← u γ m, ← v γ m, map_mul, map_mul, ← S.rho_commutes_algebra_map, ← S.rho_commutes_algebra_map, ← e, map_mul, S.psi_equivariant, mul_left_comm]))
variable (S)
def galois_group_representation : a.G →* (S.R ≃ₐ[algebraic_closure_Q_in_C] S.R) := .mk' (fun γ => .ofRingEquiv (f := gamma_in_level3_implies_L_property (fun x => by rw [pi_mul_action, mul_inv_cancel, pi_one_is_identity])
  (fun x => by rw [pi_mul_action, inv_mul_cancel, pi_one_is_identity]) (pi_preserves_subring γ) (pi_preserves_subring γ⁻¹)) fun c => Subtype.ext ((pi_maps_constant_polynomial c).trans
    (congrArg C (pi_fixes_algebra_map γ c)))) fun γ β => AlgEquiv.ext fun P => Subtype.ext (polynomial_ring_hom_composition (pi_mul_action γ β) P.1).symm
theorem group_action_monomial_coefficient (γ : a.G) (e : P.1 = monomial j x) : (S.galois_group_representation γ P).1 = monomial j (S.π γ x * S.twisted_discriminant (S.π γ) ^ (k * j)) :=
  (congrArg (iterated_power_tower_bounded_height_finiteness (S.π γ)) e).trans (by rw [polynomial_ring_hom_monomial_formula, pow_mul])
theorem evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action (γ : a.G) (P : S.R) (y : S.X) : ev (γ • y) (S.galois_group_representation γ P) = ev y P := by
  rw [fin3_sum_eq_n P, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_monomial_formula_kth_power_subalgebra_galois_action ((coeff_r_is_kth_power P i).fiber_set_bounded_dependence_structure γ) (S.group_action_monomial_coefficient γ rfl), eval_monomial_formula_kth_power_subalgebra_galois_action (coeff_r_is_kth_power P i) rfl]
  show a.ev (γ • y.2) _ * (y.1 / S.pair_well_formed γ y.2).1 ^ i = _
  have := jacobian_nonzero_on_domain S.cocycle_property γ (γ • y.2)
  simp only [map_mul, map_pow, a.h_eval_equivariant, pair_well_formed, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_mk0, div_pow, ← pow_mul]
  field_simp
theorem cocycle_ray_open (P : S.R) : ∃ A ∈ a.Op, ∀ γ ∈ A, S.galois_group_representation γ P = P := by
  obtain ⟨A, w, g, u, h⟩ := S.den (Sum.elim S.t fun i => P.1.coeff i) (Finset.univ.disjSum P.1.support)
  have q := fun γ (m : γ ∈ A) i v => (h i v).elim fun f e => pi_fixes_invariant_element e.1.2.1 u.2.1 u.2.2 e.2 m
  refine ⟨A, u.1, fun γ m => Subtype.ext (polynomial_ring_hom_fixes_coefficients (P := P.1) (fun b => q γ m (.inl b) (by simp)) fun i => ?_)⟩
  by_cases z : P.1.coeff i = 0
  exacts [by rw [z, map_zero], q γ m (.inr i) (by simpa using z)]
abbrev Ω := FractionRing S.F[X]
abbrev e : S.F[X] →+* S.Ω := algebraMap _ _
theorem e_nonzero_on_nonzero {P : S.F[X]} (h : P ≠ 0) : S.e P ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 h
theorem uniform_ratio_holds : IsFractionRing S.R S.Ω := .of_field _ _ fun z => by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective S.F[X] z
  obtain ⟨f, f_i_nonzero, u⟩ := exists_denominator_in_R p
  obtain ⟨g, g_at_base, v⟩ := exists_denominator_in_R q
  refine ⟨⟨_, mul_mem u g.2⟩, ⟨_, mul_mem v f.2⟩, ?_⟩
  show _ = S.e (p * f * g) / S.e (q * g * f)
  rw [mul_assoc, mul_assoc, mul_comm g.1, map_mul, map_mul _ q, mul_div_mul_right _ _ (S.e_nonzero_on_nonzero (mul_ne_zero f_i_nonzero g_at_base))]
theorem p_adic_norm_formula : IsIntegrallyClosed S.R := by
  have := S.uniform_ratio_holds
  refine (isIntegrallyClosed_iff S.Ω).2 fun {z} u => ?_
  obtain ⟨P, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (u.tower_top (A := S.F[X]))
  exact ⟨⟨P, integral_implies_mem_R (isIntegral_algebraMap_iff.1 u)⟩, rfl⟩
theorem ratio_of_monomials_via_C (j : ℕ) (x y : S.F) : S.e (monomial j x) / S.e (monomial j y) = (S.e.comp C) (x / y) := by
  rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_mul,
    mul_div_mul_right _ _ (S.e_nonzero_on_nonzero (pow_ne_zero _ X_ne_zero)), map_div₀]
  rfl
theorem range_characterization_of_embedding (z : S.Ω) : z ∈ (S.e.comp C).range ↔ ∃ (j : ℕ) (f g : S.R), parabolic_automorphism_structure j (ev · f) ∧ parabolic_automorphism_structure j (ev · g) ∧ z = S.e f / S.e g := by
  refine ⟨?_, fun ⟨j, f, g, u, v, e⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨j, b, index_three, ⟨_, u⟩, _, v⟩ := S.bottom_product_avoidance x
    exact ⟨j, v.monomial_two_var, u.monomial_two_var, digit_weighted_with_piecewise_gamma.2 ⟨_, _, v, rfl⟩, digit_weighted_with_piecewise_gamma.2 ⟨_, _, u, rfl⟩, ((S.ratio_of_monomials_via_C j _ b).trans (by
      rw [mul_div_cancel_right₀ _ index_three])).symm⟩
  obtain ⟨x, -, -, u⟩ := digit_weighted_with_piecewise_gamma.1 u
  obtain ⟨y, -, -, v⟩ := digit_weighted_with_piecewise_gamma.1 v
  exact ⟨x / y, by rw [e, u, v, ratio_of_monomials_via_C]⟩
theorem ext_galois_basis : ∃ d : Module.Basis (Fin a.n) S.F (Derivation ℤ S.F S.F), ∀ p y, d p y = S.D p y := by
  let d : Fin a.n → Derivation ℤ S.F S.F := fun p => .mk' (AddMonoidHom.mk' _ (S.co.shift_deriv p).1).toIntLinearMap
    fun x y => ((S.co.shift_deriv p).2 x y).trans (congrArg _ (mul_comm _ _))
  have s : ∀ (c : Fin a.n → S.F) y, (∑ p, c p • d p) y = ∑ p, c p * S.D p y := fun c y =>
    (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun p => c p • d p) _) y).trans (Finset.sum_apply _ _ _)
  exact ⟨.mk (v := d) (Fintype.linearIndependent_iff.2 fun c e b => by simpa [e, S.co.dt] using (s c (S.t b)).symm)
    fun δ _ => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun b => δ (S.t b), Derivation.ext fun y => (s _ y).trans
      (S.co.error_bound_for_injective_evaluation (i := .id _) ⟨by simp, by simp [mul_comm]⟩ injective_id y).symm⟩,
    fun p y => by rw [Module.Basis.mk_apply]; rfl⟩
theorem unit_and_element_exist_for_X : ∃ q : S.R × S.Fˣ, parabolic_automorphism_structure 1 (ev · q.1) ∧ q.1.1 * C q.2.1 = .X := by
  obtain ⟨-, -, -, y, h, y0_in_domain_X, r, -⟩ := S.nonunit_iff_valuation_lt_one
  exact ⟨((r.pow 1).monomial_two_var, (Units.mk0 y y0_in_domain_X)⁻¹), digit_weighted_with_piecewise_gamma.2 ⟨_, _, r.pow 1, rfl⟩, by simp [is_valuation_weight_element.monomial_two_var, monomial_mul_C, y0_in_domain_X]; rfl⟩
def T : structure_equiv_lift where
  X := S.X
  R := S.R
  p_adic_norm_formula := S.p_adic_norm_formula
  ev := ev
  to_onnf_abbrev f := ⟨_, _, fun i => digit_weighted_with_piecewise_gamma.2 ⟨_, _, coeff_r_is_kth_power f i, rfl⟩, fin3_sum_eq_n f⟩
  ind := lift_equiv
  Ω := S.Ω
  uniform_ratio_holds := S.uniform_ratio_holds
  F := S.F
  φ := S.e.comp C
  range_characterization_of_embedding := S.range_characterization_of_embedding
  G := a.G
  mapped_G_satisfies_condition _ _ _ := Prod.ext (mul_div_assoc _ _ _) rfl
  ρ := S.galois_group_representation
  evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action := S.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action
  Op := a.Op
  up := a.up
  cocycle_ray_open := S.cocycle_ray_open
  n := a.n
  k := k
  kpos := S.nonunit_iff_valuation_lt_one.1
  d := S.ext_galois_basis.choose
  ν := S.unit_and_element_exist_for_X.choose.1
  nu_nonzero_parabolic := ⟨fun z => X_ne_zero (S.unit_and_element_exist_for_X.choose_spec.2.symm.trans (by rw [z]; exact zero_mul _)), S.unit_and_element_exist_for_X.choose_spec.1⟩
  h := S.unit_and_element_exist_for_X.choose.2
theorem atom_2 (y : Fin a.n → S.F) : S.T.atom_2 y = S.e (monomial 1 (S.dot_product_eval y ^ k)) := by
  show S.e S.unit_and_element_exist_for_X.choose.1.1 * S.e (C (S.unit_and_element_exist_for_X.choose.2.1 * (Matrix.of fun p b => S.ext_galois_basis.choose p (y b)).det ^ k)) = _
  rw [← map_mul, C_mul, ← mul_assoc, S.unit_and_element_exist_for_X.choose_spec.2, mul_comm, C_mul_X_eq_monomial]
  simp only [S.ext_galois_basis.choose_spec, dot_product_eval]
theorem epsilon_lift_satisfies_predicate {σ : ℂ ≃+* ℂ} {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = iterated_power_tower_bounded_height_finiteness π P.1)
    (c : ∀ c : algebraic_closure_Q_in_C, ∃ c' : algebraic_closure_Q_in_C, c'.1 = σ c ∧ π (algebraMap algebraic_closure_Q_in_C _ c) = algebraMap algebraic_closure_Q_in_C _ c') : S.T.approximation_property_teichmuller_lift_congruence σ Φ := by
  have := S.uniform_ratio_holds
  have q : ∀ P, IsFractionRing.ringEquivOfRingEquiv Φ (S.e P) = S.e (iterated_power_tower_bounded_height_finiteness π P) := fun P => by
    obtain ⟨g, g_at_base, u⟩ := exists_denominator_in_R P
    have i : ∀ f : S.R, IsFractionRing.ringEquivOfRingEquiv Φ (S.e f) = S.e (iterated_power_tower_bounded_height_finiteness π f) := fun f =>
      (IsFractionRing.ringEquivOfRingEquiv_algebraMap Φ f).trans (congrArg S.e (h f))
    have := i ⟨_, u⟩
    rw [map_mul, map_mul, map_mul, map_mul, ← i] at this
    exact mul_right_cancel₀ ((_root_.map_ne_zero _).2 (S.e_nonzero_on_nonzero g_at_base)) this
  refine ⟨fun b y => (c b).elim fun b' u => ((congrArg (ev y) (Subtype.ext ((h _).trans ((pi_maps_constant_polynomial b).trans
    (congrArg C u.2))))).trans ((ev y).commutes b')).trans u.1, fun j (f : S.R) u => ?_, fun (y y' : Fin a.n → S.F) u => ?_⟩
  · obtain ⟨x, -, -, u⟩ := digit_weighted_with_piecewise_gamma.1 u
    have e := (h f).trans ((congrArg _ u).trans (polynomial_ring_hom_monomial_formula _ _ _ _))
    exact digit_weighted_with_piecewise_gamma.2 ⟨_, _, coeff_r_is_kth_power (Φ f) j, e.trans (congrArg _ ((congrArg (·.coeff j) e).trans (coeff_monomial_same _ _)).symm)⟩
  obtain rfl : y' = fun b => π (y b) := funext fun b => (S.e.comp C).injective ((u b).trans ((q _).trans
    (congrArg S.e ((polynomial_ring_hom_monomial_formula _ _ _ 0).trans (by simp)))))
  refine (S.atom_2 _).trans (Eq.trans ?_ ((congrArg _ (S.atom_2 y)).trans (q _)).symm)
  rw [polynomial_ring_hom_monomial_formula, discriminant_ring_hom_identity, mul_pow, map_pow, pow_one, mul_comm]
end extended_structure_polynomial_ring_hom_triangulation

end almost_complex_lattice_automorphic.galois_analytic_division_framework.W
