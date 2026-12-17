import Proofs.galois_invariant_polynomial
import Proofs.graded_algebra_evaluation

set_option autoImplicit false

noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.dc_condition
open Polynomial almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift

variable {T : structure_equiv_lift}
structure evaluation_structure_derivation_wronskian_galois_invariance (m : T.main_structure_graded_algebra_evaluation_complex) where
  H : Type
  [ring : CommRing H]
  [dom : IsDomain H]
  [alg : Algebra ℂ H]
  [p_adic_norm_formula : IsIntegrallyClosed H]
  ev : T.X → H →ₐ[ℂ] ℂ
  inj : ∀ f g, (∀ x, ev x f = ev x g) → f = g
  to_onnf_abbrev : ∀ f, ∃ (N : ℕ) (g : ℕ → H), (∀ j, parabolic_automorphism_structure j (ev · (g j))) ∧ f = ∑ j ∈ Finset.range N, g j
  inc : ∀ f, ∃ F, ∀ x, ev x F = T.ev x f
  co_exp_ad_eq_xi : ∀ (g : T.G) f, ∃ F, ∀ x, ev x F = ev (g⁻¹ • x) f
  full : ∀ j f, parabolic_automorphism_structure j (ev · f) → (∀ g ∈ m.Γ, ∀ x, ev (g • x) f = ev x f) →
    ∃ (l : ℕ) (c : Fin l → ℂ) (b : Fin l → T.R), ∀ x, ev x f = ∑ i, c i * T.ev x (b i)
  embed_to_r_vector : ∀ A ≤ m.Γ, ∀ x, ∀ g ∈ m.Γ, g ∉ A → ∃ f, (∀ a ∈ A, ∀ y, ev (a • y) f = ev y f) ∧ ev (g • x) f ≠ ev x f
attribute [instance] evaluation_structure_derivation_wronskian_galois_invariance.ring evaluation_structure_derivation_wronskian_galois_invariance.dom evaluation_structure_derivation_wronskian_galois_invariance.alg evaluation_structure_derivation_wronskian_galois_invariance.p_adic_norm_formula
namespace evaluation_structure_derivation_wronskian_galois_invariance
variable {m : T.main_structure_graded_algebra_evaluation_complex} (h : evaluation_structure_derivation_wronskian_galois_invariance m)

theorem ring_hom_from_evaluation_structure : ∃ i : T.R →+* h.H, ∀ f x, h.ev x (i f) = T.ev x f := by
  choose i e using h.inc
  exact ⟨⟨⟨⟨i, h.inj _ _ (by simp [e])⟩, fun a b => h.inj _ _ (by simp [e])⟩, h.inj _ _ (by simp [e]),
    fun a b => h.inj _ _ (by simp [e])⟩, e⟩

theorem exists_mul_semiring_action_ev_compat : ∃ _ : MulSemiringAction T.G h.H, ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := by
  choose i e using h.co_exp_ad_eq_xi
  let _ : SMul T.G h.H := ⟨i⟩
  replace e : ∀ (g : T.G) f x, h.ev x (g • f) = h.ev (g⁻¹ • x) f := e
  exact ⟨{ one_smul f := h.inj _ _ (by simp [e]), mul_smul a b f := h.inj _ _ (by simp [e, mul_smul])
           smul_zero g := h.inj _ _ (by simp [e]), smul_add g a b := h.inj _ _ (by simp [e])
           smul_one g := h.inj _ _ (by simp [e]), smul_mul g a b := h.inj _ _ (by simp [e]) }, e⟩

instance : Algebra T.R h.H := h.ring_hom_from_evaluation_structure.choose.toAlgebra
instance : MulSemiringAction T.G h.H := h.exists_mul_semiring_action_ev_compat.choose

theorem ev_algebraMap_eq_ev (f : T.R) (x : T.X) : h.ev x (algebraMap T.R h.H f) = T.ev x f :=
  h.ring_hom_from_evaluation_structure.choose_spec f x

theorem ev_smul_eq_mul_valuation_integral_closure_galois (g : T.G) (f : h.H) (x : T.X) : h.ev x (g • f) = h.ev (g⁻¹ • x) f :=
  h.exists_mul_semiring_action_ev_compat.choose_spec g f x

instance : IsScalarTower algebraic_closure_Q_in_C T.R h.H := .of_algebraMap_eq fun c => h.inj _ _ fun x =>
  ((h.ev x).commutes c.1).trans (((T.ev x).commutes c).symm.trans (h.ev_algebraMap_eq_ev _ x).symm)
instance : SMulCommClass T.G ℂ h.H := ⟨fun g c f => h.inj _ _ fun x => by simp [ev_smul_eq_mul_valuation_integral_closure_galois]⟩
instance : FaithfulSMul T.R h.H := (faithfulSMul_iff_algebraMap_injective ..).2 fun a b e => ev_eq_implies_f_eq_f fun x => by
  rw [← h.ev_algebraMap_eq_ev, e, h.ev_algebraMap_eq_ev]

theorem smul_algebraMap_eq_algebraMap_rho (g : T.G) (f : T.R) : g • algebraMap T.R h.H f = algebraMap T.R h.H (T.ρ g f) :=
  h.inj _ _ fun x => by rw [ev_smul_eq_mul_valuation_integral_closure_galois, ev_algebraMap_eq_ev, ev_algebraMap_eq_ev, rho_ev_commute]

theorem poly_eq_of_eval_eq_on_units_evaluation_algebra_structure {P Q : h.H[X]} (e : ∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = Q.eval₂ (h.ev x : h.H →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => h.inj _ _ fun x => by
    have := eq_of_infinite_eval_eq (P.map (h.ev x : h.H →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((e x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this

theorem indicator_nnreal_module_map_teichmuller : ∃ γ : h.H →+* h.H[X], (∀ j f, parabolic_automorphism_structure j (h.ev · f) → γ f = monomial j f) ∧ (∀ f, γ (algebraMap T.R _ f) =
    (T.indicator_nnreal_module_map_teichmuller f).map (algebraMap T.R _)) ∧ ∀ f, (∀ g : T.G, γ (g • f) = g • γ f) ∧ (∀ j, parabolic_automorphism_structure j (h.ev · ((γ f).coeff j))) ∧
      f = ∑ j ∈ Finset.range ((γ f).natDegree + 1), (γ f).coeff j := by
  have : ∀ f, ∃ P : h.H[X], (∀ x (s : ℂˣ), P.eval₂ (h.ev x : h.H →+* ℂ) s.1 = h.ev (s • x) f) ∧ ∀ j, parabolic_automorphism_structure j (h.ev · (P.coeff j)) :=
    fun f => by
      obtain ⟨N, g, a, rfl⟩ := h.to_onnf_abbrev f
      refine ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => ?_, fun j => ?_⟩
      · simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl
      · simp only [finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
        split_ifs
        exacts [a j, fun _ _ => by simp]
  choose γ e d using this
  refine ⟨⟨⟨⟨γ, h.poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e]⟩, fun a b => h.poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e]⟩, h.poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e],
    fun a b => h.poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e]⟩, fun j f k => h.poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => (e f x s).trans ?_,
    fun f => h.poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => (e _ x s).trans ?_, fun f => ⟨fun g => h.poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => (e _ x s).trans ?_, d f, h.inj _ _ fun x => ?_⟩⟩
  · rw [eval₂_monomial, mul_comm]; exact k s x
  · rw [ev_algebraMap_eq_ev, eval₂_map, ← graded_map_eval_spec, show (h.ev x : h.H →+* ℂ).comp (algebraMap T.R h.H) = T.ev x from RingHom.ext (h.ev_algebraMap_eq_ev · x)]
  · rw [ev_smul_eq_mul_valuation_integral_closure_galois, T.mapped_G_satisfies_condition, ← e, smul_eq_map, eval₂_map, show (h.ev x : h.H →+* ℂ).comp (MulSemiringAction.toRingHom T.G h.H g) =
      h.ev (g⁻¹ • x) from RingHom.ext (h.ev_smul_eq_mul_valuation_integral_closure_galois g · x)]
    rfl
  · simpa [eval₂_eq_sum_range] using (e f x 1).symm

theorem g_invariant_mem_span_algebraMap {f : h.H} (k : ∀ g : m.Γ, g • f = f) : f ∈ Submodule.span ℂ (Set.range (algebraMap T.R h.H)) := by
  obtain ⟨γ, -, -, e⟩ := h.indicator_nnreal_module_map_teichmuller
  rw [(e f).2.2]
  refine sum_mem fun j _ => ?_
  obtain ⟨l, c, b, q⟩ := h.full j _ ((e f).2.1 j) fun g a x => by
    rw [← inv_inv g, ← ev_smul_eq_mul_valuation_integral_closure_galois, ← coeff_smul, ← (e f).1, show g⁻¹ • f = f from k ⟨_, inv_mem a⟩]
  rw [h.inj ((γ f).coeff j) (∑ i, c i • algebraMap T.R h.H (b i)) fun x => by simp [q, ev_algebraMap_eq_ev]]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

abbrev lie_algebra_data := integralClosure T.R h.H
instance : MulSemiringAction T.G h.lie_algebra_data where
  smul g f := ⟨g • f.1, IsIntegral.map_of_comp_eq (T.ρ g : T.R →+* T.R) (MulSemiringAction.toRingHom T.G h.H g)
    (RingHom.ext fun a => (h.smul_algebraMap_eq_algebraMap_rho g a).symm) f.2⟩
  one_smul f := Subtype.ext (one_smul T.G f.1)
  mul_smul a b f := Subtype.ext (mul_smul a b f.1)
  smul_zero g := Subtype.ext (smul_zero g)
  smul_add g a b := Subtype.ext (smul_add g a.1 b.1)
  smul_one g := Subtype.ext (smul_one g)
  smul_mul g a b := Subtype.ext (smul_mul' g a.1 b.1)
instance : SMulCommClass T.G algebraic_closure_Q_in_C h.lie_algebra_data := ⟨fun g c f => Subtype.ext (smul_comm g c.1 f.1)⟩
instance : IsIntegrallyClosed h.lie_algebra_data := .of_isIntegrallyClosed_of_isIntegrallyClosedIn _ h.H
def snd_2 : h.lie_algebra_data →ₐ[algebraic_closure_Q_in_C] h.H := h.lie_algebra_data.val.restrictScalars algebraic_closure_Q_in_C
def evaluation_map_composed (x : T.X) : h.lie_algebra_data →ₐ[algebraic_closure_Q_in_C] ℂ := ((h.ev x).restrictScalars algebraic_closure_Q_in_C).comp h.snd_2

theorem ideal_equals_truncation_under_degree_bound (f : h.lie_algebra_data) : IsIntegral (m.A ⊤ ⊤) f.1 :=
  have : Algebra.IsIntegral (m.A ⊤ ⊤) T.R := ⟨m.all_elements_integral⟩
  isIntegral_trans _ f.2

theorem jet_universe_contains_special_set (f : h.lie_algebra_data) : (MulAction.orbit m.Γ f.1).Finite := by
  obtain ⟨P, p1, p2⟩ := h.ideal_equals_truncation_under_degree_bound f
  refine (P.rootSet_finite h.H).subset fun _ ⟨g, e⟩ => e ▸ p1.mem_rootSet.2 ?_
  have := hom_eval₂ P (algebraMap _ _) (MulSemiringAction.toRingHom T.G h.H g.1) f.1
  rw [p2, map_zero, show RingHom.comp _ _ = algebraMap (m.A ⊤ ⊤) h.H from RingHom.ext fun a =>
    (h.smul_algebraMap_eq_algebraMap_rho g.1 a.1).trans (congrArg _ (m.integral_closure_K_mem_Galois a.2 _ g.2))] at this
  exact this.symm

theorem space_nonempty (T : structure_equiv_lift) : Nonempty T.X :=
  by_contra fun n => T.nu_nonzero_parabolic.1 (injective_eventually fun x => (n ⟨x⟩).elim)

theorem den {f : h.lie_algebra_data} (k : ∀ x, m.rational_point_def algebraic_closure_Q_in_C x → h.evaluation_map_composed x f = 0) : f = 0 := by_contra fun n => by
  obtain ⟨a, a0, b, e⟩ := (h.ideal_equals_truncation_under_degree_bound f).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero fun z => n (Subtype.ext z))
  obtain ⟨P, p⟩ := (Algebra.adjoin_range_eq_range_aeval algebraic_closure_Q_in_C m.z).le ((m.full _).1 (m.integral_closure_K_mem_Galois a.2))
  obtain ⟨x₀⟩ := space_nonempty T
  obtain ⟨c, hc, u⟩ := ((m.special_mu_set _).1 ⟨x₀, rfl⟩).1
  obtain ⟨w, w_of_EE_identity, w_of_WEx_identity⟩ := nonvanishing_specialization_derivation_wronskian_galois_invariance m.z (P := P * ∏ i ∈ c.support, .X i) (by
    rw [map_mul, map_prod]
    exact mul_ne_zero (fun z => a0 (Subtype.ext (p.symm.trans z))) (Finset.prod_ne_zero_iff.2 fun i hi z => u i hi (by
      rw [MvPolynomial.aeval_X] at z; simp [z])))
  have action_preserves_C : ∀ Q : MvPolynomial m.κ algebraic_closure_Q_in_C, MvPolynomial.aeval (fun i => (w i : ℂ)) Q = algebraMap algebraic_closure_Q_in_C ℂ (MvPolynomial.aeval w Q) :=
    MvPolynomial.aeval_algebraMap_apply ℂ w
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at w_of_EE_identity
  obtain ⟨x, hx⟩ := (m.special_mu_set fun i => (w i : ℂ)).2 ⟨⟨c, hc, fun i hi => by simpa using w_of_EE_identity.2 i hi⟩, fun Q q => by rw [action_preserves_C, w_of_WEx_identity Q q, map_zero]⟩
  have z : h.ev x f.1 = 0 := k x fun i => congrFun hx i ▸ (w i).2
  refine w_of_EE_identity.1 ((map_eq_zero (algebraMap algebraic_closure_Q_in_C ℂ)).1 ?_)
  rw [← action_preserves_C, hx, ← MvPolynomial.comp_aeval_apply, show MvPolynomial.aeval m.z P = a.1 from p, ← h.ev_algebraMap_eq_ev,
    show algebraMap T.R h.H a.1 = _ from e, map_mul, z, zero_mul]

theorem closure_implies_universe_membership (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.lie_algebra_data) (e : ∑ i ∈ s, c i • h.snd_2 (y i) = 0) (Λ : ℂ →ₗ[algebraic_closure_Q_in_C] algebraic_closure_Q_in_C) :
    ∑ i ∈ s, Λ (c i) • y i = 0 := h.den fun x k => by
  have l : m.A ⊤ ⊤ ≤ algebraic_closure_Q_in_C.toSubalgebra.toSubring.comap (T.ev x : T.R →+* ℂ) :=
    m.infl_bound_via_A (fun c _ => ((T.ev x).commutes c).symm.subst (motive := (· ∈ algebraic_closure_Q_in_C)) c.2) k
  have v : ∀ f, ∃ a : algebraic_closure_Q_in_C, h.evaluation_map_composed x f = a := fun f => ⟨⟨_, mem_algebraicClosure_iff.2 ((IsIntegral.map_of_comp_eq (T := algebraic_closure_Q_in_C)
    (((T.ev x : T.R →+* ℂ).comp (m.A ⊤ ⊤).subtype).codRestrict algebraic_closure_Q_in_C fun a => l a.2) (h.ev x : h.H →+* ℂ)
    (RingHom.ext fun a => (h.ev_algebraMap_eq_ev a.1 x).symm) (h.ideal_equals_truncation_under_degree_bound f)).isAlgebraic.restrictScalars ℚ)⟩, rfl⟩
  choose v boolean_component_weight using v
  have z : ∑ i ∈ s, v (y i) • c i = 0 := by
    have := congrArg (h.ev x) e
    rw [map_sum, map_zero] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_smul, show h.ev x (h.snd_2 _) = _ from boolean_component_weight _]; exact mul_comm _ _).trans this
  rw [map_sum, ← show algebraMap algebraic_closure_Q_in_C ℂ (Λ (∑ i ∈ s, v (y i) • c i)) = 0 by rw [z, map_zero, map_zero], map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, boolean_component_weight, smul_eq_mul, map_mul, mul_comm]; rfl

theorem invariant_element_in_range {f : h.lie_algebra_data} (k : ∀ g : m.Γ, g • f = f) : f ∈ Set.range (algebraMap T.R h.lie_algebra_data) := by
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (h.g_invariant_mem_span_algebraMap (f := f.1) fun g => congrArg Subtype.val (k g))
  obtain ⟨Λ, l⟩ := (Algebra.linearMap algebraic_closure_Q_in_C ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  have := h.closure_implies_universe_membership _ c.support.insertNone (·.elim 1 c) (·.elim (-f) (algebraMap T.R h.lie_algebra_data)) (by
    rw [Finset.sum_insertNone]; exact (congrArg₂ (· + ·) (one_smul _ _) e).trans (neg_add_cancel _)) Λ
  rw [Finset.sum_insertNone, Option.elim_none, show Λ 1 = 1 from LinearMap.congr_fun l 1, one_smul, Option.elim_none,
    neg_add_eq_zero] at this
  exact ⟨∑ a ∈ c.support, Λ (c a) • a, ((map_sum (IsScalarTower.toAlgHom algebraic_closure_Q_in_C T.R h.lie_algebra_data) _ _).trans
    (Finset.sum_congr rfl fun a _ => map_smul _ _ _)).trans this.symm⟩

def growth_bound_structure : Set (Subgroup T.G) := {A | ∃ B ∈ T.Op, ∃ E : Finset h.lie_algebra_data, B ⊓ ⨅ f : E, MulAction.stabilizer T.G f.1 ≤ A}
variable {A : Subgroup T.G}

theorem property_R_monotone_with_params (o : A ∈ h.growth_bound_structure) : A.relIndex m.Γ ≠ 0 := fun z => by
  obtain ⟨B, b, E, l⟩ := o
  refine Subgroup.relIndex_inf_ne_zero (m.op.2 B b) (Subgroup.relIndex_iInf_ne_zero fun f : E => ?_)
    (Subgroup.relIndex_eq_zero_of_le_left l z)
  rw [Subgroup.relIndex, show (MulAction.stabilizer T.G f.1).subgroupOf m.Γ = MulAction.stabilizer m.Γ f.1.1 from
    Subgroup.ext fun g => Subtype.ext_iff (a1 := g.1 • f.1) (a2 := f.1), MulAction.index_stabilizer]
  exact Set.ncard_ne_zero_of_mem (MulAction.mem_orbit_self _) (h.jet_universe_contains_special_set _)

theorem gen (o : A ∈ h.growth_bound_structure) {W : Type} [AddCommGroup W] [Module algebraic_closure_Q_in_C W] (e : h.lie_algebra_data →ₗ[algebraic_closure_Q_in_C] W) (k : ∀ g ∈ m.Γ, g ∉ A →
    ∃ v, (∀ a ∈ A ⊓ m.Γ, a • v = v) ∧ e (g • v) ≠ e v) : ∃ v : h.lie_algebra_data, (∀ g : m.Γ, g.1 ∈ A → g • v = v) ∧
      ∀ g : m.Γ, e (g • v) = e v → g.1 ∈ A :=
  have : (A.subgroupOf m.Γ).FiniteIndex := ⟨h.property_R_monotone_with_params o⟩
  finite_index_separating_vector ((DistribMulAction.toModuleEnd algebraic_closure_Q_in_C h.lie_algebra_data).comp m.Γ.subtype) (A.subgroupOf m.Γ) e fun g n =>
    (k g g.2 n).imp fun _ t => ⟨fun a b => t.1 a ⟨b, a.2⟩, t.2⟩

theorem algebraic_fixed_point (o : A ∈ h.growth_bound_structure) : ∃ v : h.lie_algebra_data, ∀ g : m.Γ, g • v = v → g.1 ∈ A := by
  obtain ⟨B, b, E, l⟩ := o
  refine (h.gen ⟨B, b, E, le_rfl⟩ .id fun g a n => by_contra fun k => n ?_).imp fun v t g e => l (t.2 g e)
  push Not at k
  obtain ⟨x⟩ := space_nonempty T
  refine Subgroup.mem_inf.2 ⟨B.inv_mem_iff.1 (m.stabilizer_implies_membership_in_A ((T.up B b).2.1 _ m.op.1) inf_le_right (inv_mem a) (x := x) fun f q => ?_).1,
    Subgroup.mem_iInf.2 fun f => k _ fun a t => Subgroup.mem_iInf.1 t.1.2 f⟩
  rw [← h.ev_algebraMap_eq_ev, ← h.ev_algebraMap_eq_ev, ← ev_smul_eq_mul_valuation_integral_closure_galois]
  exact congrArg (h.evaluation_map_composed x) (k (algebraMap T.R h.lie_algebra_data f) fun a t => Subtype.ext ((h.smul_algebraMap_eq_algebraMap_rho a f).trans (congrArg _ (q a ⟨t.1.1, t.2⟩))))

theorem invariant_element_span (o : A ∈ h.growth_bound_structure) {f : h.H} (k : ∀ a ∈ A, a • f = f) : ∃ (ι : Type) (s : Finset ι) (c : ι → ℂ) (y : ι → h.lie_algebra_data),
    f = ∑ i ∈ s, c i • h.snd_2 (y i) := by
  obtain ⟨θ, t⟩ := h.algebraic_fixed_point o
  obtain ⟨P, -, -, -, p1, p2, two_pow_le_ack_three⟩ := nodal_derivative_expansion (h.jet_universe_contains_special_set θ)
  obtain ⟨Q, q_bracket_bound, pm_identity, -⟩ := two_pow_le_ack_three f fun g e => k _ (t g (Subtype.ext e))
  have fin : (MulAction.orbit m.Γ f).Finite := Set.finite_of_ncard_ne_zero (by
    rw [← MulAction.index_stabilizer]
    exact fun z => h.property_R_monotone_with_params o (Nat.eq_zero_of_zero_dvd (z ▸ Subgroup.index_dvd_of_le fun g a => k _ a)))
  obtain ⟨M, m1, double_poly_map, ad_J_is_idempotent_cubed, -⟩ := nodal_derivative_expansion fin
  have sp : ∀ (N : h.H[X]), (∀ g : m.Γ, g • N = N) → ∀ i (b : h.lie_algebra_data), N.coeff i * b.1 ∈ Submodule.span ℂ (Set.range h.snd_2) :=
    fun N n i b => (Submodule.span_le (p := (Submodule.span ℂ (Set.range h.snd_2)).comap (LinearMap.mulRight ℂ b.1))).2
      (by rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨algebraMap T.R h.lie_algebra_data a * b, rfl⟩)
      (h.g_invariant_mem_span_algebraMap fun g => congrArg (coeff · i) (n g))
  obtain ⟨c, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (spec h.snd_2 h.closure_implies_universe_membership
    (D := ⟨_, (p2 h.lie_algebra_data.toSubring fun g => (g • θ).2).1⟩) (p1 _ (RingHom.id _) fun _ => id)
    (((mul_comm _ _).trans pm_identity.symm).symm.subst (motive := (· ∈ Submodule.span ℂ (Set.range h.snd_2))) (by
      rw [eval_eq_sum_range]; exact sum_mem fun i _ => sp Q q_bracket_bound i (θ ^ i))) m1 (fun i => mul_one (M.coeff i) ▸ sp M double_poly_map i 1) ad_J_is_idempotent_cubed)
  exact ⟨_, _, _, id, e.symm⟩

theorem invariant_element_special_span (o : A ∈ h.growth_bound_structure) {f : h.H} (k : ∀ a ∈ A, a • f = f) : f ∈ Submodule.span ℂ (h.snd_2 '' {y | ∀ (L : h.H →ₗ[ℂ] h.H)
    (L' : h.lie_algebra_data →ₗ[algebraic_closure_Q_in_C] h.lie_algebra_data), (∀ b, h.snd_2 (L' b) = L (h.snd_2 b)) → L f = f → L' y = y}) := by
  obtain ⟨ι, s, c, y, e⟩ := h.invariant_element_span o k
  refine Submodule.span_mono ?_ (e.symm.subst (motive := (· ∈ Submodule.span ℂ _)) (existence_large_set.singletons_iInf (k := algebraic_closure_Q_in_C) s c fun i => h.snd_2 (y i)))
  rintro _ ⟨Λ, rfl⟩
  refine ⟨∑ i ∈ s, Λ (c i) • y i, fun L L' l q => ?_, by simp only [map_sum, map_smul, algebraMap_smul]⟩
  have := h.closure_implies_universe_membership ι s c (fun i => L' (y i) - y i) (by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, l, ← map_smul L, ← map_sum L, ← e, q, sub_self]) Λ
  simpa only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero, map_sum, map_smul] using this

theorem inst_mem_setOf (o : A ∈ h.growth_bound_structure) (l : A ≤ m.Γ) {g : T.G} (a : g ∈ m.Γ) (x : T.X)
    (k : ∀ v : h.lie_algebra_data, (∀ a ∈ A, a • v = v) → h.evaluation_map_composed (g • x) v = h.evaluation_map_composed x v) : g ∈ A := by_contra fun n => by
  obtain ⟨f, f1, f2⟩ := h.embed_to_r_vector A l x g a n
  have q : ∀ a ∈ A, a • f = f := fun a b => h.inj _ _ fun y => (h.ev_smul_eq_mul_valuation_integral_closure_galois ..).trans (f1 _ (inv_mem b) y)
  refine f2 ((Submodule.span_le (p := LinearMap.eqLocus (h.ev (g • x)).toLinearMap (h.ev x).toLinearMap)).2 ?_ (h.invariant_element_special_span o q))
  rintro _ ⟨y, t, rfl⟩
  exact k y fun a b => t (DistribMulAction.toModuleEnd ℂ h.H a) (DistribMulAction.toModuleEnd algebraic_closure_Q_in_C h.lie_algebra_data a) (fun _ => rfl) (q a b)

theorem unit_avoidance_subset (x : T.X) (a b : h.lie_algebra_data) : ∃ θ : h.lie_algebra_data, (∃ P : T.R[X], aeval θ P = 0 ∧ (h.evaluation_map_composed x : h.lie_algebra_data →+* ℂ) (aeval θ P.derivative) ≠ 0) ∧
    a ∈ covering_condition_weight_decomposition_proximity (R := T.R) (h.evaluation_map_composed x : h.lie_algebra_data →+* ℂ) θ ∧ b ∈ covering_condition_weight_decomposition_proximity (R := T.R) (h.evaluation_map_composed x : h.lie_algebra_data →+* ℂ) θ := by
  classical
  have o : _ ∈ h.growth_bound_structure := ⟨m.Γ, m.op.1, {a, b}, le_rfl⟩
  obtain ⟨θ, t1, t2⟩ := h.gen o (h.evaluation_map_composed x).toLinearMap fun g c n => by_contra fun k => n (inv_mem_iff.1
    (h.inst_mem_setOf o inf_le_left (inv_mem c) x fun v q => (h.ev_smul_eq_mul_valuation_integral_closure_galois g v.1 x).symm.trans (by_contra fun z => k ⟨v, fun a t => q a t.1, z⟩)))
  obtain ⟨P, -, p1, p2, two_pow_le_ack_three, -, pow_four_le_two_pow⟩ := nodal_derivative_expansion (G := m.Γ) (θ := θ) (((h.jet_universe_contains_special_set θ).preimage Subtype.val_injective.injOn).subset
    fun _ ⟨g, e⟩ => ⟨g, congrArg Subtype.val e⟩)
  have p_lifts_to_ring : ∀ N : h.lie_algebra_data[X], (∀ g : m.Γ, g • N = N) → ∃ N₀ : T.R[X], N₀.map (algebraMap _ _) = N := fun N n =>
    (lifts_iff_coeff_lifts _).2 fun i => h.invariant_element_in_range fun g => congrArg (coeff · i) (n g)
  obtain ⟨P, rfl⟩ := p_lifts_to_ring P p1
  simp only [derivative_map, eval_map_algebraMap] at p2 two_pow_le_ack_three pow_four_le_two_pow
  have u := two_pow_le_ack_three ℂ (h.evaluation_map_composed x : h.lie_algebra_data →+* ℂ) fun g e => t1 g (t2 g e)
  have k : ∀ f ∈ ({a, b} : Finset h.lie_algebra_data), f ∈ covering_condition_weight_decomposition_proximity (R := T.R) (h.evaluation_map_composed x : h.lie_algebra_data →+* ℂ) θ := fun f c => by
    obtain ⟨Q, q_bracket_bound, pm_identity, -⟩ := pow_four_le_two_pow f fun g e => Subgroup.mem_iInf.1 (t2 g (congrArg _ e)).2 ⟨f, c⟩
    obtain ⟨Q, rfl⟩ := p_lifts_to_ring Q q_bracket_bound
    exact ⟨_, Q, u, pm_identity.symm.trans (eval_map_algebraMap _ _)⟩
  exact ⟨θ, ⟨P, p2, u⟩, k a (by simp), k b (by simp)⟩

end evaluation_structure_derivation_wronskian_galois_invariance
end almost_complex_lattice_automorphic.valuation_frobenius_approximation.dc_condition
