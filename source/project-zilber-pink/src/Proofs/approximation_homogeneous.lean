import Proofs.galois_wronskian_integrality
import Proofs.homogeneous_poly_decomposition

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace almost_complex_lattice_automorphic.galois_analytic_division_framework.W
open MvPolynomial Set Function Matrix almost_complex_lattice_automorphic.existence_large_set almost_complex_lattice_automorphic.arithmetic_galois_representation_data
variable {a : galois_representation_data} {A B : Subgroup a.G} {w w' k j : ℕ} {f g f' g' h : a.H} {κ : Type} {θ : κ → a.H} {γ : a.G}

scoped instance : IsAlgClosed algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem eval_constant_coeff (h : ∀ y, a.ev y f = 0) : f = 0 := a.den f fun y _ => h y
theorem space_nonempty (a : galois_representation_data) : Nonempty a.Y := by_contra fun n => one_ne_zero (eval_constant_coeff (f := 1) fun y => (n ⟨y⟩).elim)
theorem bounded_fn_mul (u : a.symplectic_change_of_basis A w f) (v : a.symplectic_change_of_basis A w' g) : a.symplectic_change_of_basis A (w + w') (f * g) := fun γ m => by
  rw [pow_add, map_mul, mul_mul_mul_comm, u γ m, v γ m]
theorem power_of_bounded_function_q_submodule_and_formal_series (u : a.symplectic_change_of_basis A w f) (n : ℕ) : a.symplectic_change_of_basis A (w * n) (f ^ n) := fun γ m => by rw [pow_mul, map_pow, ← mul_pow, u γ m]
theorem approx_restrict (u : a.symplectic_change_of_basis A w f) (l : B ≤ A) : a.symplectic_change_of_basis B w f := fun γ m => u γ (l m)
theorem approx_homogeneous_eval [Finite κ] (u : ∀ i, a.symplectic_change_of_basis A w (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    a.symplectic_change_of_basis A (w * j) (aeval θ P) := fun γ m => by
  rw [pow_mul, mul_comm, show a.π γ (aeval θ P) = _ from comp_aeval_apply θ (a.π γ).toAlgHom P, ← aeval_scaled_homogeneous_subring_filter_adjoin p]
  exact congrArg (aeval · P) (_root_.funext fun i => (mul_comm _ _).trans (u i γ m))
theorem approx_component (b : a.cartan_matrix_condition A w θ) (i : κ) : a.symplectic_change_of_basis A w (θ i) :=
  mul_one w ▸ (b.full 1 _).2 ⟨X i, isHomogeneous_X ℂ i, (aeval_X θ i).symm⟩
def equivariance_data (A : Subgroup a.G) (w : ℕ) (f g : a.H) : Prop :=
  (A ∈ a.Op ∧ a.symplectic_change_of_basis A w g ∧ g ≠ 0) ∧ a.symplectic_change_of_basis A w f ∧ ∀ y ∈ a.cm, a.ev y f / a.ev y g ∈ algebraic_closure_Q_in_C
theorem equivariance_data.mul (u : equivariance_data A w f g) (v : equivariance_data B w' f' g') : equivariance_data (A ⊓ B) (w + w') (f * f') (g * g') :=
  ⟨⟨(a.up A u.1.1).2.1 B v.1.1, bounded_fn_mul (approx_restrict u.1.2.1 inf_le_left) (approx_restrict v.1.2.1 inf_le_right), mul_ne_zero u.1.2.2 v.1.2.2⟩,
    bounded_fn_mul (approx_restrict u.2.1 inf_le_left) (approx_restrict v.2.1 inf_le_right), fun y m => by
      rw [map_mul, map_mul, mul_div_mul_comm]; exact mul_mem (u.2.2 y m) (v.2.2 y m)⟩
theorem bounded_ratio_refl (u : A ∈ a.Op ∧ a.symplectic_change_of_basis A w g ∧ g ≠ 0) : equivariance_data A w g g := ⟨u, u.2.1, fun y _ => by
  by_cases z : a.ev y g = 0 <;> simp [z]⟩
theorem equivariance_data.add (u : equivariance_data A w f g) (v : equivariance_data A w f' g) : equivariance_data A w (f + f') g := ⟨u.1, fun γ m => by
  rw [map_add, mul_add, u.2.1 γ m, v.2.1 γ m], fun y m => by rw [map_add, add_div]; exact add_mem (u.2.2 y m) (v.2.2 y m)⟩
structure good_tuple_structure_polynomial_representation_and_determinant_solvers (a : galois_representation_data) where
  M : Type
  [quadratic_form_expr : Field M]
  [aH : Algebra a.H M]
  [fr : IsFractionRing a.H M]
  [embed_right_real : Algebra ℂ M]
  [t1 : IsScalarTower ℂ a.H M]
  F : Type
  [main_upper_bound_expression : Field F]
  [bound_A_by_F : Algebra algebraic_closure_Q_in_C F]
  [matrix_M_is_positive : Algebra F M]
  [t2 : IsScalarTower algebraic_closure_Q_in_C F M]
  mem : ∀ x, x ∈ (algebraMap F M).range ↔ ∃ A w f g, equivariance_data A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f
  δ : Fin a.n → M → M
  shift_deriv : ∀ p, is_derivation_subring_filter_adjoin (RingHom.id M) (δ p) ∧ ∀ f, δ p (algebraMap a.H M f) = algebraMap a.H M (a.d p f)
  ρ : a.G →* (M ≃ₐ[ℂ] M)
  rho_commutes_algebra_map : ∀ γ f, ρ γ (algebraMap a.H M f) = algebraMap a.H M (a.π γ f)
attribute [instance] good_tuple_structure_polynomial_representation_and_determinant_solvers.quadratic_form_expr good_tuple_structure_polynomial_representation_and_determinant_solvers.aH good_tuple_structure_polynomial_representation_and_determinant_solvers.fr good_tuple_structure_polynomial_representation_and_determinant_solvers.embed_right_real good_tuple_structure_polynomial_representation_and_determinant_solvers.t1 good_tuple_structure_polynomial_representation_and_determinant_solvers.main_upper_bound_expression good_tuple_structure_polynomial_representation_and_determinant_solvers.bound_A_by_F good_tuple_structure_polynomial_representation_and_determinant_solvers.matrix_M_is_positive good_tuple_structure_polynomial_representation_and_determinant_solvers.t2
theorem auxiliary_data_exists (o : A ∈ a.Op) : Nonempty (good_tuple_structure_polynomial_representation_and_determinant_solvers a) := by
  let M := FractionRing a.H
  have n := IsFractionRing.injective a.H M
  have := charZero_of_injective_algebraMap (algebraMap ℂ M).injective
  choose ψ e using fun p => is_derivation_subring_filter_adjoin.hom (i := algebraMap a.H M) (δ := fun f => algebraMap a.H M (a.d p f))
    ⟨by simp, by simp [mul_comm]⟩
  choose δ d1 d2 using fun p => ring_hom_extension_integral n (ψ p) fun f => (e p f).1
  let F : Subalgebra algebraic_closure_Q_in_C M :=
    { carrier := {x | ∃ A w f g, equivariance_data A w f g ∧ x * algebraMap a.H M g = algebraMap a.H M f}
      mul_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, u.mul v, by rw [map_mul, map_mul, ← p, ← q]; ring⟩
      add_mem' := by
        rintro _ _ ⟨_, _, _, _, u, p⟩ ⟨_, _, _, _, v, q⟩
        exact ⟨_, _, _, _, (u.mul (bounded_ratio_refl v.1)).add ((bounded_ratio_refl u.1).mul v), by simp only [map_add, map_mul, ← p, ← q]; ring⟩
      algebraMap_mem' := fun c => ⟨A, 0, algebraMap ℂ _ c.1, 1, ⟨⟨o, fun _ _ => by simp, one_ne_zero⟩, fun _ _ => by simp,
        fun _ _ => by simp⟩, by rw [map_one, mul_one]; rfl⟩ }
  refine ⟨⟨M, F.toIntermediateField fun x ⟨A, w, f, g, u, p⟩ => ?_, fun x => ⟨by rintro ⟨y, rfl⟩; exact y.2,
    fun u => ⟨⟨x, u⟩, rfl⟩⟩,
    δ, fun p => ⟨d1 p, fun f => (d2 p f).trans (e p f).2⟩, (IsFractionRing.fieldEquivOfAlgEquivHom ℂ M).comp a.π,
    fun γ f => IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ M M _ f⟩⟩
  by_cases z : x = 0
  · rw [z, _root_.inv_zero]
    exact zero_mem F
  exact ⟨A, w, g, f, ⟨⟨u.1.1, u.2.1, (map_ne_zero_iff _ n).1 (p ▸ mul_ne_zero z ((map_ne_zero_iff _ n).2 u.1.2.2))⟩, u.1.2.1,
    fun y m => inv_div (a.ev y f) _ ▸ inv_mem (u.2.2 y m)⟩, by rw [← p, inv_mul_cancel_left₀ z]⟩

namespace good_tuple_structure_polynomial_representation_and_determinant_solvers
variable (S : good_tuple_structure_polynomial_representation_and_determinant_solvers a)
abbrev ι : a.H →+* S.M := algebraMap _ _
abbrev ψ : S.F →+* S.M := algebraMap _ _
theorem inj : Injective S.ι := IsFractionRing.injective _ _
theorem spectrum_ncard (h : f ≠ 0) : S.ι f ≠ 0 := (map_ne_zero_iff _ S.inj).2 h
instance : CharZero S.F := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_in_C S.F).injective
theorem den (x : κ → S.F) (s : Finset κ) : ∃ A w g, (A ∈ a.Op ∧ a.symplectic_change_of_basis A w g ∧ g ≠ 0) ∧
    ∀ i ∈ s, ∃ f, equivariance_data A w f g ∧ S.ψ (x i) * S.ι g = S.ι f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact let ⟨A, w, _, g, u, _⟩ := (S.mem 1).1 (one_mem _); ⟨A, w, g, u.1, nofun⟩
  | insert i s _ ih =>
    obtain ⟨A, w, g, u, h⟩ := ih
    obtain ⟨B, w', f', g', v, e⟩ := (S.mem _).1 ⟨x i, rfl⟩
    exact ⟨_, _, _, ((bounded_ratio_refl u).mul v).1, (Finset.forall_mem_insert ..).2 ⟨⟨_, (bounded_ratio_refl u).mul v, by
      rw [map_mul, map_mul, ← e, mul_left_comm]⟩, fun l m => (h l m).elim fun f p => ⟨_, p.1.mul (bounded_ratio_refl v.1), by
        rw [map_mul, map_mul, ← p.2, mul_assoc]⟩⟩⟩
theorem embedding_complex_smul (c : ℂ) (f : a.H) : S.ι (c • f) = algebraMap ℂ S.M c * S.ι f :=
  (map_smul (IsScalarTower.toAlgHom ℂ a.H S.M) c f).trans (Algebra.smul_def _ _)
theorem psi_smul_rat (c : algebraic_closure_Q_in_C) (x : S.F) : S.ψ (c • x) = algebraMap ℂ S.M c.1 * S.ψ x :=
  (map_smul (IsScalarTower.toAlgHom algebraic_closure_Q_in_C S.F S.M) c x).trans (Algebra.smul_def _ _)
theorem linear_map_lift (Λ : ℂ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) : ∃ L : S.M →ₗ[S.F] S.F, good_pair_structure_good_pair_approximation Λ L := proj (fun _ s c x e Λ => by
  obtain ⟨A, w, g, u, h⟩ := S.den x s
  choose! f q p using h
  have r : ∀ c : _ → ℂ, S.ι (∑ i ∈ s, c i • f i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (x i)) * S.ι g := fun c => by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i m => by rw [S.embedding_complex_smul, ← p i m, mul_assoc]
  have z := S.inj ((r c).trans ((mul_eq_zero_of_left e _).trans (map_zero _).symm))
  have := (mul_eq_zero_iff_left u.2.2).1 (a.den (g * ∑ i ∈ s, (Λ (c i)).1 • f i) fun y m => (map_mul _ _ _).trans
    (mul_eq_zero.2 (or_iff_not_imp_left.2 fun n => by
      choose! v boolean_component_weight using fun i (b : i ∈ s) => show ∃ v : algebraic_closure_Q_in_C, a.ev y (f i) = v * a.ev y g from
        ⟨⟨_, (q i b).2.2 y m⟩, (div_mul_cancel₀ _ n).symm⟩
      have t : ∀ c : _ → ℂ, a.ev y (∑ i ∈ s, c i • f i) = (∑ i ∈ s, v i • c i) * a.ev y g := fun c => by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i b => by rw [map_smul, boolean_component_weight i b]; exact (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm
      have := congrArg Λ ((mul_eq_zero_iff_right n).1 ((t c).symm.trans (by rw [z, map_zero])))
      simp only [map_sum, map_smul, map_zero] at this
      exact (t _).trans (mul_eq_zero_of_left (by simpa [IntermediateField.smul_def] using congrArg Subtype.val this) _))))
  refine S.ψ.injective ((mul_left_inj' (S.spectrum_ncard u.2.2)).1 ?_)
  simp only [map_sum, psi_smul_rat, ← r, this, map_zero, zero_mul]) Λ
theorem embedding_aeval_commute (θ : κ → a.H) (P : MvPolynomial κ ℂ) : S.ι (aeval θ P) = aeval (fun i => S.ι (θ i)) P :=
  comp_aeval_apply θ (IsScalarTower.toAlgHom ℂ a.H S.M) P
theorem exp_lower_bound_H (c : a.admissible_subgroup_condition k) (x : Fin (a.n + 1) → S.F) : ¬ AlgebraicIndependent algebraic_closure_Q_in_C x := fun i => by
  obtain ⟨A, w, g, u, h⟩ := S.den x Finset.univ
  choose f q p using fun i => h i (Finset.mem_univ i)
  obtain ⟨j, P, p0, p1, p2⟩ := (c.2 A u.1).2 w (fun o => o.elim g f) (Option.rec u.2.1 fun i => (q i).2.1)
  obtain ⟨Λ, n⟩ := nonvanishing_witnessed_by_coefficient_functional (k := algebraic_closure_Q_in_C) ((aeval_X_left_apply P).trans_ne p0)
  obtain ⟨L, l⟩ := S.linear_map_lift Λ
  refine eval_option_to_var (apply_functional_preserves_homogeneity Λ p1) (fun z => n (by rw [z, map_zero])) (algebraicIndependent_iff.1 i _ ?_)
  rw [comp_aeval_apply, ← l.mulVec_single_diag, (mul_eq_zero_iff_right (pow_ne_zero j (S.spectrum_ncard u.2.2))).1 ((aeval_scaled_homogeneous_subring_filter_adjoin p1 _ _).symm.trans
    (Eq.trans (congrArg (aeval · P) (_root_.funext (Option.rec (by simp) fun i => by simp [p])))
      ((S.embedding_aeval_commute _ P).symm.trans ((congrArg _ p2).trans (map_zero _))))), map_zero]
def alternating_bilinear_form_siegel_parabolic_covering (t : Fin a.n → S.M) : S.M := (of fun p b => S.δ p (t b)).det
theorem submodule_finite_support_basis (c : a.admissible_subgroup_condition k) {t : Fin a.n → S.F} (h : S.alternating_bilinear_form_siegel_parabolic_covering (fun b => S.ψ (t b)) ≠ 0) : ∃ D, derivation_basis_structure algebraic_closure_Q_in_C t D := by
  have i : AlgebraicIndependent algebraic_closure_Q_in_C t := .of_comp (IsScalarTower.toAlgHom algebraic_closure_Q_in_C S.F S.M) (pair_is_configuration
    (D := fun b y => ∑ p, (of fun p b => S.δ p (S.ψ (t b)))⁻¹ b p * S.δ p y) (fun b => ⟨fun _ _ => by
      simp only [(S.shift_deriv _).1.1, mul_add, Finset.sum_add_distrib], fun _ _ => by
      simp only [(S.shift_deriv _).1.2, mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc, mul_left_comm]⟩)
    (fun _ c => Finset.sum_eq_zero fun p _ => mul_eq_zero_of_right _ ((congrArg _ (IsScalarTower.algebraMap_apply ℂ a.H S.M
      c.1)).trans (((S.shift_deriv p).2 _).trans (by simp)))) fun b c => (congrFun₂ (nonsing_inv_mul _ h.isUnit) b c).trans (by
        simp only [one_apply, eq_comm]))
  choose ψ e using fun b => is_derivation_subring_filter_adjoin.hom (i := (aeval (R := algebraic_closure_Q_in_C) t).toRingHom) (δ := fun p => aeval t (pderiv b p))
    ⟨by simp, by simp [mul_comm]⟩
  choose D d1 d2 using fun b => ring_hom_extension_integral (i := (aeval (R := algebraic_closure_Q_in_C) t).toRingHom) i (ψ b) fun p => (e b p).1
  exact ⟨D, fun y => by_contra fun n => S.exp_lower_bound_H c _ (((i.option_iff_transcendental y).2 n).comp _
    (_root_.finSuccEquiv a.n).injective), d1, fun b c => by
      simpa [e, pderiv_X, Pi.single_apply, apply_ite (aeval t)] using d2 b (X c)⟩
theorem delta_det_equivariance (γ : a.G) (t : Fin a.n → S.M) : S.alternating_bilinear_form_siegel_parabolic_covering (fun b => S.ρ γ (t b)) = S.ι (a.j γ) * S.ρ γ (S.alternating_bilinear_form_siegel_parabolic_covering t) := by
  obtain ⟨B, e, h⟩ := a.ch γ
  have := charZero_of_injective_algebraMap (algebraMap ℂ a.H).injective
  rw [alternating_bilinear_form_siegel_parabolic_covering, alternating_bilinear_form_siegel_parabolic_covering, ← e, RingHom.map_det, AlgEquiv.map_det, ← det_mul]
  exact congrArg _ (Matrix.ext fun p b => sub_eq_zero.1 (is_derivation_subring_filter_adjoin.integrality_transfer_through_injective_map (A := a.H) (i := (S.ρ γ).toRingEquiv.toRingHom)
    (δ := fun x => S.δ p (S.ρ γ x) - ∑ q, S.ι (B p q) * S.ρ γ (S.δ q x)) ⟨fun _ _ => by
      simp only [map_add, (S.shift_deriv _).1.1, mul_add, Finset.sum_add_distrib]; ring, fun _ _ => by
      simp [(S.shift_deriv _).1.2, mul_add, Finset.sum_add_distrib, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc,
        mul_left_comm (S.ι _)]
      ring⟩ (S.ρ γ).injective (fun f => by simp [S.rho_commutes_algebra_map, (S.shift_deriv _).2, h])
    ((IsLocalization.isAlgebraic S.M (nonZeroDivisors a.H)).1 _)))
theorem vandermonde_like_identity {f : Fin (a.n + 1) → a.H} (n : f 0 ≠ 0) {u : Fin (a.n + 1) → S.F} (h : ∀ i, S.ψ (u i) * S.ι (f 0) = S.ι (f i)) :
    S.ι (a.taylor_determinant f) = S.ι (f 0) ^ (a.n + 1) * S.alternating_bilinear_form_siegel_parabolic_covering fun b => S.ψ (u b.succ) := by
  rw [alternating_bilinear_form_siegel_parabolic_covering, ← det_bordered_scaling S.δ (fun p => (S.shift_deriv p).1) (fun i => S.ψ (u i)) ((mul_eq_right₀ (S.spectrum_ncard n)).1 (h 0)), galois_representation_data.taylor_determinant, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i l => by cases l using Fin.cases <;> simp [h, (S.shift_deriv _).2])
theorem proportional_entries_from (b : a.cartan_matrix_condition A w θ) {l : κ} (n : θ l ≠ 0) (i : κ) : ∃ u, S.ψ u * S.ι (θ l) = S.ι (θ i) :=
  ((S.mem (S.ι (θ i) / S.ι (θ l))).2 ⟨A, w, _, _, ⟨⟨b.op.1, approx_component b l, n⟩, approx_component b i, fun y m => b.alg y m i l⟩,
    div_mul_cancel₀ _ (S.spectrum_ncard n)⟩).imp fun u e => by rw [e, div_mul_cancel₀ _ (S.spectrum_ncard n)]
end good_tuple_structure_polynomial_representation_and_determinant_solvers

structure extended_structure_polynomial_ring_hom_triangulation (a : galois_representation_data) (k : ℕ) extends good_tuple_structure_polynomial_representation_and_determinant_solvers a where
  cof : a.admissible_subgroup_condition k
  t : Fin a.n → F
  D : Fin a.n → F → F
  co : derivation_basis_structure algebraic_closure_Q_in_C t D
  ω : M
  omega_ne_zero_x : ω ≠ 0 ∧ ω = togood_tuple_structure_polynomial_representation_and_determinant_solvers.alternating_bilinear_form_siegel_parabolic_covering fun b => togood_tuple_structure_polynomial_representation_and_determinant_solvers.ψ (t b)
  cocycle_property : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')
  π : a.G → F →+* F
  psi_equivariant : ∀ γ x, togood_tuple_structure_polynomial_representation_and_determinant_solvers.ψ (π γ x) = ρ γ (togood_tuple_structure_polynomial_representation_and_determinant_solvers.ψ x)
theorem exists_nonvanishing_composition_polynomial_ring_hom_triangulation (b : a.cartan_matrix_condition A w θ) : ∃ I, θ (I 0) ≠ 0 ∧ a.taylor_determinant (θ ∘ I) ≠ 0 := (space_nonempty a).elim fun y => (b.wz y).imp fun _ n =>
  mul_ne_zero_iff.1 fun z => n (by rw [z, map_zero])
theorem jacobian_nonzero_on_domain (c : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ')) (γ : a.G) (y : a.Y) : a.ev y (a.j γ) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (by rw [← map_mul, ← c.2 γ γ⁻¹, mul_inv_cancel, c.1, map_one])
theorem evaluation_group_action (γ : a.G) (f : a.H) (y : a.Y) : a.ev y (a.π γ f) = a.ev (γ⁻¹ • y) f := by rw [← a.h_eval_equivariant γ f, smul_inv_smul]
theorem nonempty_extended_structure (c : a.admissible_subgroup_condition k) : Nonempty (extended_structure_polynomial_ring_hom_triangulation a k) := by
  obtain ⟨Γ, w, r, e, θ, b, -⟩ := c.1
  obtain ⟨S⟩ := auxiliary_data_exists b.op.1
  obtain ⟨I, n, n'⟩ := exists_nonvanishing_composition_polynomial_ring_hom_triangulation b
  choose u hu using S.proportional_entries_from b n
  have o := right_ne_zero_of_mul ((S.vandermonde_like_identity (f := θ ∘ I) n fun i => hu (I i)).symm.trans_ne (S.spectrum_ncard n'))
  obtain ⟨D, co⟩ := S.submodule_finite_support_basis c o
  have q : a.j 1 = 1 ∧ ∀ γ γ', a.j (γ * γ') = a.j γ * a.π γ (a.j γ') := ⟨S.inj (mul_right_cancel₀ o (by
    simpa using (S.delta_det_equivariance 1 _).symm)), fun γ γ' => S.inj (mul_right_cancel₀ ((map_ne_zero (S.ρ (γ * γ'))).2 o) (by
      rw [← S.delta_det_equivariance, map_mul S.ρ, map_mul, ← S.rho_commutes_algebra_map, AlgEquiv.mul_apply, mul_assoc, ← map_mul (S.ρ γ), ← S.delta_det_equivariance, ← S.delta_det_equivariance]
      rfl))⟩
  have s : ∀ γ A w f, a.symplectic_change_of_basis A w f → a.symplectic_change_of_basis (A.map (MulAut.conj γ).toMonoidHom) w (a.j γ ^ w * a.π γ f) := by
    rintro γ A w f h _ ⟨β, m, rfl⟩
    rw [map_mul, map_pow, ← mul_assoc, ← mul_pow, ← q.2, ← AlgEquiv.mul_apply, ← map_mul a.π,
      show (MulAut.conj γ).toMonoidHom β * γ = γ * β from inv_mul_cancel_right _ _, q.2, map_mul a.π, AlgEquiv.mul_apply,
      mul_pow, mul_assoc, ← map_pow, ← map_mul, h β m]
  choose π p using fun γ => bounded_factorial_instance S.ψ.injective ((S.ρ γ).toRingEquiv.toRingHom.comp S.ψ) fun x => by
    obtain ⟨A, w, f, g, v, e⟩ := (S.mem _).1 ⟨x, rfl⟩
    refine (S.mem _).2 ⟨_, w, _, _, ⟨⟨(a.up A v.1.1).2.2 γ, s γ A w g v.1.2.1, mul_ne_zero (pow_ne_zero _ fun z =>
      (space_nonempty a).elim fun y => jacobian_nonzero_on_domain q γ y (by rw [z, map_zero])) ((map_ne_zero_iff _ (a.π γ).injective).2 v.1.2.2)⟩,
      s γ A w f v.2.1, fun y m => ?_⟩, ?_⟩
    · rw [map_mul, map_mul, map_pow, mul_div_mul_left _ _ (pow_ne_zero _ (jacobian_nonzero_on_domain q γ y)), evaluation_group_action, evaluation_group_action]
      exact v.2.2 _ (a.galois_stability _ y m)
    · rw [map_mul, map_mul, ← S.rho_commutes_algebra_map, ← S.rho_commutes_algebra_map, ← e, map_mul, mul_left_comm]
      rfl
  exact ⟨⟨S, c, _, D, co, _, ⟨o, rfl⟩, q, π, p⟩⟩

namespace extended_structure_polynomial_ring_hom_triangulation
variable (S : extended_structure_polynomial_ring_hom_triangulation a k)
def dot_product_eval (y : Fin a.n → S.F) : S.F := (of fun p b => S.D p (y b)).det
def twisted_discriminant (π : S.F →+* S.F) : S.F := S.dot_product_eval fun b => π (S.t b)
theorem discriminant_ring_hom_identity (π : S.F →+* S.F) (y : Fin a.n → S.F) : S.dot_product_eval (fun b => π (y b)) = S.twisted_discriminant π * π (S.dot_product_eval y) :=
  S.co.det (δ := fun p y => S.D p (π y)) (fun p => ⟨by simp [(S.co.shift_deriv p).1], by simp [(S.co.shift_deriv p).2]⟩) π.injective y
theorem twisted_discriminant_trivial {π : S.F →+* S.F} (h : ∀ b, π (S.t b) = S.t b) : S.twisted_discriminant π = 1 :=
  (congrArg det (Matrix.ext fun p b => by simp [h, S.co.dt, one_apply, eq_comm])).trans det_one
theorem delta_det_omega_factorization (y : Fin a.n → S.F) : S.alternating_bilinear_form_siegel_parabolic_covering (fun b => S.ψ (y b)) = S.ω * S.ψ (S.dot_product_eval y) := S.omega_ne_zero_x.2 ▸
  S.co.det (δ := fun p y => S.δ p (S.ψ y)) (fun p => ⟨by simp [(S.shift_deriv p).1.1], by simp [(S.shift_deriv p).1.2]⟩) S.ψ.injective y
def is_valuation_weight_element (w : ℕ) (x : S.F) (h : a.H) : Prop := S.ι h = S.ψ x * S.ω ^ w
variable {S} {x x' : S.F} {v : κ → S.F}
theorem is_valuation_weight_element.mul (u : S.is_valuation_weight_element w x f) (v : S.is_valuation_weight_element w' x' g) : S.is_valuation_weight_element (w + w') (x * x') (f * g) := by
  rw [is_valuation_weight_element, map_mul, map_mul, u, v]; ring
theorem is_valuation_weight_element.pow (u : S.is_valuation_weight_element w x f) (n : ℕ) : S.is_valuation_weight_element (w * n) (x ^ n) (f ^ n) := by rw [is_valuation_weight_element, map_pow, map_pow, u]; ring
theorem is_valuation_weight_element.sub_2 (u : S.is_valuation_weight_element w x f) (v : S.is_valuation_weight_element w x' g) : S.is_valuation_weight_element w (x - x') (f - g) := by rw [is_valuation_weight_element, map_sub, map_sub, u, v, sub_mul]
theorem is_valuation_weight_element.eq (u : S.is_valuation_weight_element w x f) (v : S.is_valuation_weight_element w x' g) : f = g ↔ x = x' := by
  rw [← S.inj.eq_iff, u, v, mul_left_inj' (pow_ne_zero _ S.omega_ne_zero_x.1), S.ψ.injective.eq_iff]
theorem is_valuation_weight_element.z (u : S.is_valuation_weight_element w x f) : f = 0 ↔ x = 0 := u.eq (by simp [is_valuation_weight_element])
theorem linear_combination_weight_kth_power_subalgebra_galois_action (u : ∀ i, S.is_valuation_weight_element w (v i) (θ i)) (s : Finset κ) (c : κ → ℂ) :
    S.ι (∑ i ∈ s, c i • θ i) = (∑ i ∈ s, algebraMap ℂ S.M (c i) * S.ψ (v i)) * S.ω ^ w := by
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [S.embedding_complex_smul, u, mul_assoc]
theorem linear_combination_weight_element (u : ∀ i, S.is_valuation_weight_element w (v i) (θ i)) (s : Finset κ) (c : κ → algebraic_closure_Q_in_C) :
    S.is_valuation_weight_element w (∑ i ∈ s, c i • v i) (∑ i ∈ s, algebraMap algebraic_closure_Q_in_C ℂ (c i) • θ i) := (linear_combination_weight_kth_power_subalgebra_galois_action u s _).trans (by
  simp only [map_sum, S.psi_smul_rat]; rfl)
theorem homogeneous_polynomial_weight [Finite κ] (u : ∀ i, S.is_valuation_weight_element w (v i) (θ i)) {P : MvPolynomial κ ℂ} (p : P.IsHomogeneous j) :
    S.ι (aeval θ P) = aeval (fun i => S.ψ (v i)) P * S.ω ^ (w * j) := by
  rw [S.embedding_aeval_commute, pow_mul, ← aeval_scaled_homogeneous_subring_filter_adjoin p]
  exact congrArg (aeval · P) (_root_.funext u)
theorem aeval_map_psi_commutes (v : κ → S.F) (Q : MvPolynomial κ algebraic_closure_Q_in_C) : aeval (fun i => S.ψ (v i)) (map (algebraMap algebraic_closure_Q_in_C ℂ) Q) = S.ψ (aeval v Q) :=
  (aeval_map_algebraMap ℂ _ Q).trans (comp_aeval_apply v (IsScalarTower.toAlgHom algebraic_closure_Q_in_C S.F S.M) Q).symm
theorem is_valuation_weight_element.fiber_set_bounded_dependence_structure (u : S.is_valuation_weight_element w x f) (γ : a.G) : S.is_valuation_weight_element w (S.π γ x * S.twisted_discriminant (S.π γ) ^ w) (a.j γ ^ w * a.π γ f) := by
  have := S.delta_det_equivariance γ fun b => S.ψ (S.t b)
  simp only [← S.psi_equivariant, S.delta_det_omega_factorization fun b => S.π γ (S.t b), ← S.omega_ne_zero_x.2] at this
  rw [is_valuation_weight_element, map_mul, map_pow, ← S.rho_commutes_algebra_map, u, map_mul, map_pow, mul_left_comm, ← mul_pow, ← this, map_mul, map_pow, S.psi_equivariant, twisted_discriminant]
  ring
theorem closure_implies_universe_membership (u : ∀ i, S.is_valuation_weight_element w (v i) (θ i)) {s : Finset κ} {c : κ → ℂ} (h : ∑ i ∈ s, c i • θ i = 0) (Λ : ℂ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) :
    ∑ i ∈ s, Λ (c i) • v i = 0 := by
  obtain ⟨L, l⟩ := S.linear_map_lift Λ
  simpa only [map_sum, l _ _, map_zero] using congrArg L ((mul_eq_zero_iff_right (pow_ne_zero w S.omega_ne_zero_x.1)).1
    ((linear_combination_weight_kth_power_subalgebra_galois_action u s c).symm.trans (by rw [h, map_zero])))
variable (S)
theorem base_three_property_automorphism_valuation_transfer [Finite κ] (b : a.cartan_matrix_condition A w θ) : ∃ v : κ → S.F, (∀ i, S.is_valuation_weight_element w (v i) (θ i)) ∧ ∃ E : Finset algebraic_closure_Q_in_C, ∀ π : S.F →+* S.F,
    (∀ c ∈ E, π (algebraMap algebraic_closure_Q_in_C _ c) = algebraMap algebraic_closure_Q_in_C _ c) → (∀ i l u, θ l ≠ 0 → S.ψ u * S.ι (θ l) = S.ι (θ i) → π u = u) →
      ∀ i, π (v i) * S.twisted_discriminant π ^ w = v i := by
  obtain ⟨I, n, n'⟩ := exists_nonvanishing_composition_polynomial_ring_hom_triangulation b
  choose u hu using S.proportional_entries_from b n
  obtain ⟨Q, q, e⟩ := b.theta_power_homogeneous_poly I
  have e1 : _ = S.ι (θ (I 0)) ^ _ * _ := S.vandermonde_like_identity (f := θ ∘ I) n fun i => hu (I i)
  have e2 := congrArg S.ι e
  rw [S.embedding_aeval_commute, ← _root_.funext hu, aeval_scaled_homogeneous_subring_filter_adjoin (q.map _), aeval_map_psi_commutes, map_pow] at e2
  have q0 := left_ne_zero_of_mul (e2.symm.trans_ne (pow_ne_zero _ (S.spectrum_ncard n')))
  rw [e1, S.delta_det_omega_factorization, mul_pow, ← pow_mul, pow_succ, mul_left_comm, mul_right_inj' (pow_ne_zero _ (S.spectrum_ncard n))] at e2
  refine ⟨fun i => u i / aeval u Q * S.dot_product_eval (fun b => u (I b.succ)) ^ w, fun i => ?_, Q.coeffs, fun π c r i => ?_⟩
  · rw [is_valuation_weight_element, map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm _ S.ω, e2, map_div₀, ← mul_assoc, div_mul_cancel₀ _ q0, hu]
  have p := fun i => r i _ _ n (hu i)
  rw [map_mul, map_pow, mul_assoc, ← mul_pow, mul_comm (π _) (S.twisted_discriminant π), ← S.discriminant_ring_hom_identity, map_div₀, aeval_def, eval₂_eq, map_sum,
    Finset.sum_congr rfl fun d m => by rw [map_mul, c _ (coeff_mem_coeffs d (mem_support_iff.1 m))]]
  simp only [p, map_prod, map_pow]
theorem nonunit_iff_valuation_lt_one : 0 < k ∧ ∃ Γ ∈ a.Op, ∃ x h, x ≠ 0 ∧ S.is_valuation_weight_element k x h ∧ a.symplectic_change_of_basis Γ k h := by
  obtain ⟨Γ, w, r, e, θ, b, rfl⟩ := S.cof.1
  obtain ⟨v, u, -⟩ := S.base_three_property_automorphism_valuation_transfer b
  obtain ⟨I, n, -⟩ := exists_nonvanishing_composition_polynomial_ring_hom_triangulation b
  exact ⟨mul_pos b.op.2 e.succ_pos, Γ, b.op.1, _, _, pow_ne_zero _ (mt (u _).z.2 n), (u _).pow _, power_of_bounded_function_q_submodule_and_formal_series (approx_component b _) _⟩
theorem swap_sum_components (o : A ∈ a.Op) (m : a.symplectic_change_of_basis A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.is_valuation_weight_element (k * j) (x i) (h i)) ∧ f = ∑ i, c i • h i := by
  obtain ⟨-, Γ, o', x, h, x0, r, m'⟩ := S.nonunit_iff_valuation_lt_one
  obtain ⟨B, l, w, n, θ, b⟩ := (S.cof.2 _ ((a.up A o).2.1 Γ o')).1
  obtain ⟨v, u, -⟩ := S.base_three_property_automorphism_valuation_transfer b
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have m := approx_restrict m (l.trans inf_le_left)
  obtain ⟨P, p, e⟩ := (b.full (k * j) _).1 (mul_comm (k * j) _ ▸ power_of_bounded_function_q_submodule_and_formal_series m (w + 1))
  obtain ⟨P', p', e'⟩ := (b.full (k * j) (f * h ^ (w * j))).1 (by
    convert bounded_fn_mul m (power_of_bounded_function_q_submodule_and_formal_series (approx_restrict m' (l.trans inf_le_right)) (w * j)) using 1; ring)
  have omega_ne_zero_x := S.omega_ne_zero_x.1
  have := gcd_in_span_bound S.linear_map_lift (G := {x | ∃ h, S.is_valuation_weight_element (k * j) x h}) (m := S.ι f / S.ω ^ (k * j)) (N := w + 1) (by
    have x1 := (map_ne_zero S.ψ).2 x0
    have := (congrArg S.ι e').trans (homogeneous_polynomial_weight u p')
    rw [map_mul, map_pow, r] at this
    rw [show S.ι f / S.ω ^ (k * j) = aeval (fun i => S.ψ (v i)) P' * S.ψ (x ^ (w * j))⁻¹ by
      rw [map_inv₀, map_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ omega_ne_zero_x) (pow_ne_zero _ x1)]
      refine mul_right_cancel₀ (pow_ne_zero (k * (w * j)) omega_ne_zero_x) ?_
      linear_combination this, aeval_def, eval₂_eq, Finset.sum_mul]
    refine sum_mem fun d _ => ?_
    rw [mul_assoc, ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨(∏ i ∈ d.support, v i ^ d i) * (x ^ (w * j))⁻¹, by simp⟩) fun Λ L q y z => by
      rw [div_pow, ← map_pow, e, homogeneous_polynomial_weight u p, ← pow_mul, mul_comm (k * j), mul_div_cancel_right₀ _ (pow_ne_zero _ omega_ne_zero_x), q.mulVec_single_diag] at z
      refine IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow w.succ_pos ?_
      rw [mul_pow, ← map_pow, z, ← pow_mul, mul_comm (k * j), ← aeval_map_psi_commutes, ← homogeneous_polynomial_weight u ((apply_functional_preserves_homogeneity Λ p).map _)]
      exact isIntegral_algebraMap
  obtain ⟨l, c, y, z⟩ := Submodule.mem_span_set'.1 this
  choose x q q' using fun i => (y i).2
  choose h q using q
  refine ⟨l, c, x, h, q, S.inj ?_⟩
  rw [linear_combination_weight_kth_power_subalgebra_galois_action q, ← div_eq_iff (pow_ne_zero _ omega_ne_zero_x), ← z]
  simp only [q', Algebra.smul_def]
theorem weight_element_decomposition_galois_invariant (o : A ∈ a.Op) (m : a.symplectic_change_of_basis A (k * j) f) : ∃ (l : ℕ) (c : Fin l → ℂ) (x : Fin l → S.F) (h : Fin l → a.H),
    (∀ i, S.is_valuation_weight_element (k * j) (x i) (h i) ∧ ∀ γ ∈ A, S.π γ (x i) * S.twisted_discriminant (S.π γ) ^ (k * j) = x i) ∧ f = ∑ i, c i • h i := by
  obtain ⟨l, c, x, h, q, rfl⟩ := S.swap_sum_components o m
  obtain ⟨l', c', y, z⟩ := Submodule.mem_span_set'.1 (singletons_iInf (k := algebraic_closure_Q_in_C) Finset.univ c h)
  choose Λ e using fun i => (y i).2
  refine ⟨l', c', _, _, fun i => ⟨linear_combination_weight_element q Finset.univ fun l => Λ i (c l), fun γ u => (((linear_combination_weight_element q _ _).fiber_set_bounded_dependence_structure γ).eq
    (linear_combination_weight_element q _ _)).1 (sub_eq_zero.1 ?_)⟩, by simp only [e, z]⟩
  have r := fun l => ((q l).fiber_set_bounded_dependence_structure γ).sub_2 (q l)
  simpa [smul_sub, Finset.mul_sum, -algebraMap_smul, -IntermediateField.algebraMap_apply] using (linear_combination_weight_element r _ _).z.2
    (closure_implies_universe_membership r (s := Finset.univ) (c := c) (by simpa [smul_sub, Finset.mul_sum, sub_eq_zero] using m γ u) (Λ i))
theorem bottom_product_avoidance (x : S.F) : ∃ j b, b ≠ 0 ∧ (∃ h, S.is_valuation_weight_element (k * j) b h) ∧ ∃ h, S.is_valuation_weight_element (k * j) (x * b) h := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 S.nonunit_iff_valuation_lt_one.1
  obtain ⟨l, c, y, h, q, z⟩ := S.swap_sum_components u.1.1 (j := w) (mul_comm w _ ▸ power_of_bounded_function_q_submodule_and_formal_series u.1.2.1 (k + 1))
  obtain ⟨l', c', y', h', q', z'⟩ := S.swap_sum_components u.1.1 (j := w) (f := f * g ^ k) (by
    convert bounded_fn_mul u.2.1 (power_of_bounded_function_q_submodule_and_formal_series u.1.2.1 k) using 1; ring)
  obtain ⟨Λ, n⟩ := nonzero_combination_witnessed_by_functional (k := algebraic_closure_Q_in_C) (z.symm.trans_ne (pow_ne_zero _ u.1.2.2))
  obtain ⟨L, p⟩ := S.linear_map_lift Λ
  refine ⟨w, _, mt (linear_combination_weight_element q _ _).z.2 n, ⟨_, linear_combination_weight_element q _ _⟩, _, (congrArg (S.is_valuation_weight_element _ · _) ?_).mp (linear_combination_weight_element q' .univ fun i => Λ (c' i))⟩
  simp only [← p _ _, ← map_sum]
  rw [← smul_eq_mul x, ← map_smul, Algebra.smul_def]
  refine congrArg L (mul_right_cancel₀ (pow_ne_zero ((k + 1) * w) S.omega_ne_zero_x.1) ?_)
  rw [mul_assoc, ← linear_combination_weight_kth_power_subalgebra_galois_action q, ← linear_combination_weight_kth_power_subalgebra_galois_action q', ← z, ← z', map_mul, ← e, pow_succ', map_mul, mul_assoc]
end extended_structure_polynomial_ring_hom_triangulation

end almost_complex_lattice_automorphic.galois_analytic_division_framework.W
