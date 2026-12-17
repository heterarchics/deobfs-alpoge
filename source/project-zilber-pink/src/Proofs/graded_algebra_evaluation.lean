import Proofs.arithmetic_galois_repr
import Proofs.valuation_subring_galois_descent
import Proofs.galois_descent_etale

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
open Polynomial almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {f : T.R} {g : T.G} {j : ℕ} {A : Subgroup T.G}

instance : CharZero T.R := charZero_of_injective_algebraMap (algebraMap algebraic_closure_Q_in_C T.R).injective
theorem local_inclusion_map_is_injective_graded_algebra_evaluation_complex : Function.Injective T.ι := IsFractionRing.injective _ _
instance : CharZero T.Ω := charZero_of_injective_algebraMap (R := T.R) local_inclusion_map_is_injective_graded_algebra_evaluation_complex
instance : IsAlgClosed algebraic_closure_Q_in_C := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem exists_algHom_to_complex (L : Type) [Field L] [Algebra algebraic_closure_Q_in_C L] [Algebra.IsIntegral algebraic_closure_Q_in_C L] : Nonempty (L →ₐ[algebraic_closure_Q_in_C] ℂ) := ⟨IsAlgClosed.lift⟩
theorem injective_eventually (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem ev_eq_implies_f_eq_f {f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := sub_eq_zero.1 (injective_eventually fun x => by rw [map_sub, h, sub_self])
theorem rho_ev_commute (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by rw [← T.evaluation_invariant_under_group_action_kth_power_subalgebra_galois_action g f (g⁻¹ • x), smul_inv_smul]
theorem rho_mul_graded_algebra_evaluation_complex (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem rho_inv (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← rho_mul_graded_algebra_evaluation_complex, mul_inv_cancel, map_one]; rfl
theorem ext_iota_commutes (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem rho_invariant (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.cyclic_vector_property_cartan_subalgebra_spectral j (T.ρ g f) := fun s x => by simp only [rho_ev_commute, T.mapped_G_satisfies_condition]; exact h s _
theorem mul_reverses_order {f' : T.R} {j' : ℕ} (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (h' : T.cyclic_vector_property_cartan_subalgebra_spectral j' f') : T.cyclic_vector_property_cartan_subalgebra_spectral (j + j') (f * f') := fun s x => by
  simp only [map_mul, h s x, h' s x]; ring
theorem trace_power_mul_index (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (n : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral (j * n) (f ^ n) := fun s x => by simp only [map_pow, h s x]; ring
theorem graded_component_zero_of_algebra_map (c : algebraic_closure_Q_in_C) : T.cyclic_vector_property_cartan_subalgebra_spectral 0 (algebraMap algebraic_closure_Q_in_C T.R c) := fun s x => by simp
theorem poly_eq_of_eval_eq_on_units_evaluation_algebra_structure {P Q : T.R[X]} (h : ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = Q.eval₂ (T.ev x : T.R →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => ev_eq_implies_f_eq_f fun x => by
    have := eq_of_infinite_eval_eq (P.map (T.ev x : T.R →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((h x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this
theorem exists_graded_algebra_equiv (T : structure_equiv_lift) : ∃ γ : T.R →ₐ[algebraic_closure_Q_in_C] T.R[X], ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := by
  have : ∀ f, ∃ P : T.R[X], ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
    exact ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => by
      simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl⟩
  choose γ e using this
  exact ⟨⟨⟨⟨⟨γ, poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e]⟩, fun a b => poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e]⟩, poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e],
    fun a b => poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e]⟩, fun c => poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by simp [e]⟩, e⟩
def indicator_nnreal_module_map_teichmuller (T : structure_equiv_lift) : T.R →ₐ[algebraic_closure_Q_in_C] T.R[X] := (exists_graded_algebra_equiv T).choose
theorem graded_map_eval_spec (f : T.R) (x : T.X) (s : ℂˣ) : (T.indicator_nnreal_module_map_teichmuller f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := (exists_graded_algebra_equiv T).choose_spec f x s
theorem graded_map_of_graded_component (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.indicator_nnreal_module_map_teichmuller f = monomial j f := poly_eq_of_eval_eq_on_units_evaluation_algebra_structure fun x s => by
  rw [graded_map_eval_spec, eval₂_monomial, mul_comm]; exact h s x
theorem graded_map_eval_one (f : T.R) : (T.indicator_nnreal_module_map_teichmuller f).eval 1 = f := ev_eq_implies_f_eq_f fun x => by
  simpa using (eval₂_at_one (T.ev x : T.R →+* ℂ)).symm.trans (graded_map_eval_spec f x 1)
theorem graded_map_ring_hom_compat (Φ : T.R →+* T.R) (h : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.cyclic_vector_property_cartan_subalgebra_spectral j (Φ f)) (f : T.R) : T.indicator_nnreal_module_map_teichmuller (Φ f) = (T.indicator_nnreal_module_map_teichmuller f).map Φ := by
  obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
  simp only [map_sum, Polynomial.map_sum, fun j => graded_map_of_graded_component (a j), fun j => graded_map_of_graded_component (h j _ (a j)), map_monomial]
theorem graded_map_coeff_is_graded (f : T.R) (j : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral j ((T.indicator_nnreal_module_map_teichmuller f).coeff j) := by
  obtain ⟨N, g, a, rfl⟩ := T.to_onnf_abbrev f
  simp only [map_sum, fun j => graded_map_of_graded_component (a j), finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs
  exacts [a j, fun s x => by simp]
theorem graded_map_coeff_in_subring (h : f ∈ T.span_implies A) (j : ℕ) : (T.indicator_nnreal_module_map_teichmuller f).coeff j ∈ T.span_implies A := fun g m =>
  (coeff_map (T.ρ g : T.R →+* T.R) j).symm.trans (by rw [← graded_map_ring_hom_compat _ fun _ _ => rho_invariant]; exact congrArg (fun a => (T.indicator_nnreal_module_map_teichmuller a).coeff j) (h g m))
def symplectic_structure (A : Subgroup T.G) : Subalgebra algebraic_closure_Q_in_C T.R where
  carrier := T.span_implies A
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  algebraMap_mem' c g _ := (T.ρ g).commutes c

namespace main_structure_graded_algebra_evaluation_complex
variable (m : T.main_structure_graded_algebra_evaluation_complex) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ}
theorem z_in_gamma_invariant (i : m.κ) : m.z i ∈ T.span_implies m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem z_in_A_V_K (i : m.κ) : m.z i ∈ m.A V K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem le_A_V_K : T.ring_hom_agreement_on_vanishing_elements V K ≤ m.A V K := fun _ h => Subring.subset_closure (.inl h)
theorem aeval_monomial_in_V (c : m.κ →₀ ℕ) : m.monomial_two_var c ∈ m.A V K := prod_mem fun i _ => pow_mem (m.z_in_A_V_K V i) _
variable {V}
theorem coeq_mem_span {c : algebraic_closure_Q_in_C} (h : (c : ℂ) ∈ V) : algebraMap algebraic_closure_Q_in_C T.R c ∈ m.A V ⊤ := m.le_A_V_K V ⟨c, ⟨h, trivial⟩, rfl⟩
theorem infl_bound_via_A {S : Subring T.R} (c : ∀ c : algebraic_closure_Q_in_C, (c : ℂ) ∈ V → algebraMap algebraic_closure_Q_in_C T.R c ∈ S) (z : ∀ i, m.z i ∈ S) : m.A V K ≤ S :=
  Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
theorem integral_closure_K_le_top : m.A V K ≤ m.A V ⊤ := m.infl_bound_via_A (fun _ => m.coeq_mem_span) (m.z_in_A_V_K V)
theorem integral_closure_K_mem_Galois (h : f ∈ m.A V K) : f ∈ T.span_implies m.Γ :=
  m.infl_bound_via_A (S := (symplectic_structure m.Γ).toSubring) (fun c _ => (symplectic_structure m.Γ).algebraMap_mem c) m.z_in_gamma_invariant h
theorem mem_B_iff_mem_Galois_and_integral : f ∈ m.B V A ↔ f ∈ T.span_implies A ∧ IsIntegral (m.A V ⊤) f :=
  ⟨fun h => (Subring.closure_le (t := (symplectic_structure A).toSubring ⊓ (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ => id) h,
    fun h => Subring.subset_closure h⟩
theorem integral_closure_top_le_B (l : A ≤ m.Γ) : m.A V ⊤ ≤ m.B V A := fun f h =>
  m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g a => m.integral_closure_K_mem_Galois h g (l a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem valuation_ring_preserves_integrality_valuation_integral_closure_galois {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (h : ∀ a ∈ m.A V K, ψ a ∈ O)
    (i : IsIntegral (m.A V K) f) : ψ f ∈ O :=
  integral_element_in_valuation_subring_valuation_galois_descent (R := O) (i.map_of_comp_eq ((ψ.comp (m.A V K).subtype).codRestrict O fun a => h a a.2) ψ rfl) O fun a => a.2
theorem ev_preserves_valuation_on_integral_closure {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∀ a ∈ m.A V K, T.ev x a ∈ V :=
  m.infl_bound_via_A (S := V.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c a => show T.ev x _ ∈ V by rw [AlgHom.commutes]; exact a) h
theorem integral_maps_forward {m' : T.main_structure_graded_algebra_evaluation_complex} (Φ : T.R →+* T.R) (h : ∀ a ∈ m.A V K, IsIntegral (m'.A V K) (Φ a)) (i : IsIntegral (m.A V K) f) :
    IsIntegral (m'.A V K) (Φ f) := isIntegral_trans (A := integralClosure (m'.A V K) T.R) _
  (i.map_of_comp_eq ((Φ.comp (m.A V K).subtype).codRestrict (integralClosure (m'.A V K) T.R) fun a => h a a.2) Φ rfl)
theorem galois_action_preserves_integrality (a : g ∈ m.Γ) (i : IsIntegral (m.A V K) f) : IsIntegral (m.A V K) (T.ρ g f) :=
  i.map_of_comp_eq (.id _) (T.ρ g : T.R →+* T.R) (RingHom.ext fun b => (m.integral_closure_K_mem_Galois b.2 g a).symm)
theorem integral_element_coeffs_in_integral_closure (h : f ∈ m.A V ⊤) (j : ℕ) : (T.indicator_nnreal_module_map_teichmuller f).coeff j ∈ m.A V ⊤ := by
  obtain ⟨P, e⟩ := m.infl_bound_via_A (S := (mapRingHom (m.A V ⊤).subtype).range.comap (T.indicator_nnreal_module_map_teichmuller : T.R →+* T.R[X]))
    (fun c a => ⟨monomial 0 ⟨_, m.coeq_mem_span a⟩, (map_monomial _).trans (graded_map_of_graded_component (graded_component_zero_of_algebra_map c)).symm⟩)
    (fun i => ⟨monomial 1 ⟨_, m.z_in_A_V_K V i⟩, (map_monomial _).trans (graded_map_of_graded_component (m.integer_matrix_one i)).symm⟩) h
  exact (congrArg (coeff · j) e).symm.trans (coeff_map _ j) ▸ (P.coeff j).2
theorem degree_valuation_property (c : m.κ →₀ ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral c.degree (m.monomial_two_var c) := fun s x => by
  simp only [monomial_two_var, Finsupp.prod, map_prod, map_pow, fun i => m.integer_matrix_one i s x, mul_pow, pow_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]; rfl

structure OpSubgroupStructure (A : Subgroup T.G) : Prop where
  op : A ∈ T.Op
  le : A ≤ m.Γ
  p_adic_norm_formula : (A.subgroupOf m.Γ).Normal
abbrev quotient_Galois_by_subgroup (A : Subgroup T.G) := m.Γ ⧸ A.subgroupOf m.Γ
theorem quotient_Galois_finite (h : A ∈ T.Op) : Finite (m.quotient_Galois_by_subgroup A) :=
  haveI : (A.subgroupOf m.Γ).FiniteIndex := ⟨m.op.2 A h⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem infimum_of_op_subgroups_is_op {ι : Type} [Finite ι] (B : ι → Subgroup T.G) (h : ∀ i, B i ∈ T.Op) : m.Γ ⊓ ⨅ i, B i ∈ T.Op := by
  haveI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, m.Γ ⊓ s.inf B ∈ T.Op by simpa only [Finset.inf_univ_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using m.op.1
  | cons i s _ a => rw [Finset.inf_cons, inf_left_comm]; exact (T.up _ (h i)).2.1 _ a
theorem mem_filter_decreasing (h : A ∈ T.Op) : ∃ B ≤ A, m.OpSubgroupStructure B := by
  haveI := m.quotient_Galois_finite h
  refine ⟨(A.subgroupOf m.Γ).normalCore.map m.Γ.subtype, ?_, (T.up _ (m.infimum_of_op_subgroups_is_op (fun q : m.quotient_Galois_by_subgroup A => A.map (MulAut.conj q.out.1).toMonoidHom)
    fun q => (T.up A h).2.2 _)).1 _ fun g a => ⟨⟨g, a.1⟩, fun b => ?_, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  · rintro _ ⟨g, a, rfl⟩; exact Subgroup.normalCore_le (A.subgroupOf m.Γ) a
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) b⁻¹
    obtain ⟨u, c, rfl⟩ := Subgroup.mem_iInf.1 a.2 (b⁻¹ : m.Γ)
    simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using A.mul_mem t.2 (A.mul_mem c (A.inv_mem t.2))
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective]; infer_instance
theorem congruence_subset {ι : Type} [Finite ι] (f : ι → T.R) : ∃ A, m.OpSubgroupStructure A ∧ ∀ i, f i ∈ T.span_implies A := by
  choose B a b using fun i => T.cocycle_ray_open (f i)
  obtain ⟨A, l, h⟩ := m.mem_filter_decreasing (m.infimum_of_op_subgroups_is_op B a)
  exact ⟨A, h, fun i g k => b i g (Subgroup.mem_iInf.1 (l k).2 i)⟩
theorem norm (P : T.R[X]) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → m.Γ), (∃ i, P.map (T.ρ (g i) : T.R →+* T.R) = P) ∧
    ∀ n, (∏ i, P.map (T.ρ (g i) : T.R →+* T.R)).coeff n ∈ T.span_implies m.Γ := by
  obtain ⟨A, l, h⟩ := m.congruence_subset fun n : P.support => P.coeff n
  haveI := m.quotient_Galois_finite l.op
  haveI := Fintype.ofFinite (m.quotient_Galois_by_subgroup A)
  have o : ∀ g : m.Γ, P.map (T.ρ (g : m.quotient_Galois_by_subgroup A).out : T.R →+* T.R) = P.map (T.ρ g : T.R →+* T.R) := fun g => Polynomial.ext fun n => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) g
    by_cases c : n ∈ P.support
    · simp only [coeff_map, e]; exact (rho_mul_graded_algebra_evaluation_complex _ _ _).trans (congrArg _ (h ⟨n, c⟩ _ t.2))
    · simp only [coeff_map, notMem_support_iff.1 c, map_zero]
  refine ⟨m.quotient_Galois_by_subgroup A, inferInstance, Quotient.out, ⟨_, (o 1).trans (Polynomial.ext fun n => by simp)⟩, fun n g a =>
    (coeff_map (T.ρ g : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)⟩
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨g, a⟩ : m.Γ)) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, o, Polynomial.map_map]
  exact congrArg P.map (RingHom.ext fun f => (rho_mul_graded_algebra_evaluation_complex _ _ f).symm)
theorem exists_nonindep_polynomial (f : T.R) : ∃ P : T.R[X], P.Monic ∧ P.eval f = 0 ∧ ∀ n, P.coeff n ∈ T.span_implies m.Γ ∧
    ∀ S : Subring T.R, (∀ g ∈ m.Γ, T.ρ g f ∈ S) → P.coeff n ∈ S := by
  obtain ⟨ι, _, g, ⟨i, e⟩, h⟩ := m.norm (Polynomial.X - C f)
  refine ⟨_, monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C f).map _, ?_, fun n => ⟨h n, fun S k => ?_⟩⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])]
  · have : (∏ i, (Polynomial.X - C (⟨_, k _ (g i).2⟩ : S))).map S.subtype = ∏ i, (Polynomial.X - C f).map (T.ρ (g i) : T.R →+* T.R) := by
      simp [Polynomial.map_prod]
    exact this ▸ coeff_map S.subtype n ▸ Subtype.property _
theorem root_space_is_top (h : f ∈ T.span_implies m.Γ) : f ∈ m.A ⊤ ⊤ := by
  induction (m.full f).1 h using Algebra.adjoin_induction with
  | mem x a => exact Subring.subset_closure (.inr a)
  | algebraMap c => exact m.coeq_mem_span trivial
  | add a b i j p q => exact add_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
  | mul a b i j p q => exact mul_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
theorem all_elements_integral (f : T.R) : IsIntegral (m.A ⊤ ⊤) f := let ⟨_, a, b, c⟩ := m.exists_nonindep_polynomial f; monic_root_in_subring_is_integral _ a (fun n => m.root_space_is_top (c n).1) b

variable {m} (l : m.OpSubgroupStructure A) (V)
include l
theorem OpSubgroupStructure.lift_matrix_invariance (a : g ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ g f ∈ m.B V A := m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun t k => by
  have := (m.mem_B_iff_mem_Galois_and_integral.1 h).1 _ (l.p_adic_norm_formula.conj_mem' ⟨t, l.le k⟩ k ⟨g, a⟩)
  rw [← rho_inv g (T.ρ t _), ← rho_mul_graded_algebra_evaluation_complex g⁻¹, ← rho_mul_graded_algebra_evaluation_complex (g⁻¹ * t)]; exact congrArg _ this, m.galois_action_preserves_integrality a (m.mem_B_iff_mem_Galois_and_integral.1 h).2⟩
@[reducible] def OpSubgroupStructure.six_zero_instance : Group (m.quotient_Galois_by_subgroup A) := haveI := l.p_adic_norm_formula; inferInstance
@[reducible] def OpSubgroupStructure.multiplicative_action_instance : letI := l.six_zero_instance; MulSemiringAction (m.quotient_Galois_by_subgroup A) (m.B V A) :=
  haveI := l.p_adic_norm_formula
  .compHom _ (QuotientGroup.lift (A.subgroupOf m.Γ) (⟨⟨fun g => (T.ρ g : T.R →+* T.R).restrict _ _ fun _ => l.lift_matrix_invariance V g.2,
    RingHom.ext fun f => Subtype.ext (by simp)⟩, fun g g' => RingHom.ext fun f => Subtype.ext (rho_mul_graded_algebra_evaluation_complex _ _ _)⟩ :
      m.Γ →* (m.B V A →+* m.B V A)) fun g a => RingHom.ext fun f => Subtype.ext ((m.mem_B_iff_mem_Galois_and_integral.1 f.2).1 _ a))
theorem OpSubgroupStructure.diophantine_union : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (q : m.Γ →* G),
    Function.Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧
      ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.lift_matrix_invariance V g.2 b.2⟩ :=
  haveI := l.p_adic_norm_formula; haveI := m.quotient_Galois_finite l.op
  ⟨_, l.six_zero_instance, .ofFinite _, l.multiplicative_action_instance V, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, rfl, fun _ _ => rfl⟩
theorem OpSubgroupStructure.conj {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (i : S →+* m.B V A) (φ : m.B V A →+* k) (ψ : S →+* k)
    (z : ∀ s, i s = 0 → ψ s = 0) (h : ∀ b : m.B V A, b.1 ∈ T.span_implies m.Γ → ∃ s, i s = b ∧ ψ s = φ b) :
    ∃ g, ∃ a : g ∈ m.Γ, ∀ s, ψ s = φ ⟨_, l.lift_matrix_invariance V a (i s).2⟩ := by
  letI := l.six_zero_instance; letI := l.multiplicative_action_instance V; haveI := m.quotient_Galois_finite l.op
  obtain ⟨q, e⟩ := cell_lifting_data.T.conj (G := m.quotient_Galois_by_subgroup A) i φ ψ z fun b k => h b fun g a => congrArg Subtype.val (k (⟨g, a⟩ : m.Γ))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, g.2, e⟩
omit l
variable (m)
theorem exists_shift_adjusting {S : Type} [CommRing S] [Algebra algebraic_closure_Q_in_C S] (i : S →ₐ[algebraic_closure_Q_in_C] T.R) (ψ : S →ₐ[algebraic_closure_Q_in_C] ℂ) (o : A ∈ T.Op) (a : ∀ s, i s ∈ T.span_implies A)
    (z : ∀ s, i s = 0 → ψ s = 0) (y : m.κ → S) (e : ∀ k, i (y k) = m.z k) (c : ∃ c ∈ m.χ, ∀ k ∈ c.support, ψ (y k) ≠ 0) :
    ∃ x, ∀ s, ψ s = T.ev x (i s) := by
  have e' : ∀ P, i (MvPolynomial.aeval y P) = MvPolynomial.aeval m.z P := fun P => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [e]
  obtain ⟨x, hx⟩ := (m.special_mu_set fun k => ψ (y k)).2 ⟨c, fun P h => (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (z _ ((e' P).trans h))⟩
  obtain ⟨B, b, l⟩ := m.mem_filter_decreasing o
  obtain ⟨g, r, h⟩ := l.conj ⊤ (i.toRingHom.codRestrict _ fun s => m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g k => a s g (b k), m.all_elements_integral _⟩)
    ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) ψ.toRingHom (fun s h => z s (congrArg Subtype.val h)) fun f h => by
      obtain ⟨P, q⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 h)
      refine ⟨_, Subtype.ext ((e' P).trans q), (MvPolynomial.comp_aeval_apply _ _ _).trans (.trans ?_ (congrArg (T.ev x) q))⟩
      rw [hx]; exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  exact ⟨g⁻¹ • x, fun s => (h s).trans (rho_ev_commute g x _)⟩
include m in
theorem rational_theta_series (I : Ideal T.R) (h : f ∉ I.radical) : ∃ ψ : T.R →ₐ[algebraic_closure_Q_in_C] ℂ, ψ f ≠ 0 ∧ ∀ a ∈ I, ψ a = 0 := by
  have i : (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).toRingHom.IsIntegral := fun a => by
    obtain ⟨P, p, q, r⟩ := m.exists_nonindep_polynomial a
    obtain ⟨Q, rfl, -, k⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).toRingHom) P).2
      fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
    exact ⟨Q, k, (eval_map _ _).symm.trans q⟩
  haveI := isJacobsonRing_of_isIntegral' _ i
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨a, b⟩, c⟩ := h
  haveI := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i M
  haveI : Algebra.IsIntegral algebraic_closure_Q_in_C (T.R ⧸ M) := ⟨by
    letI := Ideal.Quotient.field (M.comap (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).toRingHom)
    haveI := finite_of_finite_type_of_isJacobsonRing algebraic_closure_Q_in_C (_ ⧸ M.comap (MvPolynomial.aeval (R := algebraic_closure_Q_in_C) m.z).toRingHom)
    have := ((algebraMap_isIntegral_iff (R := algebraic_closure_Q_in_C)).2 inferInstance).trans _ _ (i.quotient (I := M))
    rwa [show RingHom.comp _ _ = algebraMap algebraic_closure_Q_in_C (T.R ⧸ M) from RingHom.ext fun c =>
      congrArg (Ideal.Quotient.mk M) ((MvPolynomial.aeval m.z).commutes c)] at this⟩
  letI := Ideal.Quotient.field M
  obtain ⟨φ⟩ := exists_algHom_to_complex (T.R ⧸ M)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ algebraic_closure_Q_in_C M), (map_ne_zero φ).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 c), fun x k =>
    (map_eq_zero φ).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a k))⟩
theorem monomial_nonvanishing_analytic {L : Type} [Field L] (ψ : T.R →+* L) {c : m.κ →₀ ℕ} : ψ (m.monomial_two_var c) ≠ 0 ↔ ∀ i ∈ c.support, ψ (m.z i) ≠ 0 := by
  rw [monomial_two_var, Finsupp.prod, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i a => by rw [map_pow, pow_ne_zero_iff (Finsupp.mem_support_iff.1 a)]
theorem max_distance (o : A ∈ T.Op) (s : Set T.R) (a : s ⊆ T.span_implies A) (b : f ∈ T.span_implies A) (h : ∀ x, (∀ u ∈ s, T.ev x u = 0) → T.ev x f = 0)
    {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : m.monomial_two_var c * f ∈ (Ideal.span s).radical := by_contra fun n => by
  obtain ⟨ψ, p, q⟩ := m.rational_theta_series _ n
  rw [map_mul, mul_ne_zero_iff] at p
  obtain ⟨x, e⟩ := m.exists_shift_adjusting (symplectic_structure (A ⊓ m.Γ)).val (ψ.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg ψ z).trans (map_zero ψ)) (fun i => ⟨_, fun g r => m.z_in_gamma_invariant i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.monomial_nonvanishing_analytic ψ.toRingHom).1 p.1⟩
  exact p.2 ((e ⟨f, fun g r => b g r.1⟩).trans (h x fun u r => (e ⟨u, fun g t => a r g t.1⟩).symm.trans (q u (Ideal.subset_span r))))
theorem stabilizer_implies_membership_in_A (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) {x : T.X} (h : ∀ f ∈ T.span_implies A, T.ev (g • x) f = T.ev x f) : g ∈ A := by
  obtain ⟨t, b, e⟩ := m.sep A o le x _ h
  rwa [← inv_mul_eq_one.1 (m.free (t⁻¹ * g) (mul_mem (inv_mem (le b)) a) x 1 (by rw [mul_smul, e, inv_smul_smul, one_smul]))]

end main_structure_graded_algebra_evaluation_complex
end almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift
