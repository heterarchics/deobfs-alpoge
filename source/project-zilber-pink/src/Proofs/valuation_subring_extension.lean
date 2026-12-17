import Proofs.frobenius_valuation_filtration
import Proofs.formally_unramified_derivations
import Proofs.galois_descent_theta_functions
import Proofs.complex_automorphism_extension
import Proofs.countable_field_automorphism
import Proofs.integral_closure_valuation_subring

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}

theorem tower_10_pow_100 (h : OpSubgroupStructure m A) : m.OpSubgroupStructure A := ⟨h.1, h.2.1, h.2.2⟩
theorem smul_linear_map (h : m.OpSubgroupStructure A) : OpSubgroupStructure m A := ⟨h.op, h.le, h.p_adic_norm_formula⟩
theorem fixed_point_in_span {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ T.span_implies B) : f ∈ T.span_implies A := fun g k => a g (h k)
theorem mem_BV_of_le {B : Subgroup T.G} (h : A ≤ B) {f : T.R} (a : f ∈ m.B V B) : f ∈ m.B V A := m.mem_B_iff_mem_Galois_and_integral.2 ((m.mem_B_iff_mem_Galois_and_integral.1 a).imp_left (fixed_point_in_span h))
theorem ring_hom_extension_valuation_bound_substitution (l : m.OpSubgroupStructure A) {B : Subgroup T.G} (le : B ≤ m.Γ) {k : Type} [CommRing k] [IsDomain k] (φ ψ : m.B V A →+* k)
    (h : ∀ b : m.B V A, b.1 ∈ T.span_implies B → ψ b = φ b) : ∃ g, ∃ a : g ∈ B, ∀ b, ψ b = φ ⟨_, l.lift_matrix_invariance V (le a) b.2⟩ := by
  letI := l.six_zero_instance; letI := l.multiplicative_action_instance V; haveI := m.quotient_Galois_finite l.op; haveI := l.p_adic_norm_formula
  obtain ⟨⟨_, g, a, rfl⟩, e⟩ := cell_lifting_data.T.conj (G := (B.subgroupOf m.Γ).map (QuotientGroup.mk' (A.subgroupOf m.Γ))) (.id _) φ ψ
    (by rintro _ rfl; simp) fun b k => ⟨b, rfl, h b fun g a => congrArg Subtype.val (k ⟨_, ⟨g, le a⟩, a, rfl⟩)⟩
  exact ⟨g, a, e⟩
theorem agreement_and_evaluation_property_holds_valuation_bound_substitution : compatibility_of_orbit_translations := fun T m A o => ⟨fun L _ _ a b B le h => by
  obtain ⟨A', i, l⟩ := m.mem_filter_decreasing o
  obtain ⟨g, r, e⟩ := ring_hom_extension_valuation_bound_substitution (V := ⊤) l le (b.comp (Subring.subtype _)) (a.comp (Subring.subtype _)) fun f => h f.1
  exact ⟨g, r, fun f k => e ⟨f, valuation_top_membership (fixed_point_in_span i k)⟩⟩, fun a ⟨c, k, n⟩ => by
  obtain ⟨x, e⟩ := m.exists_shift_adjusting (symplectic_structure (A ⊓ m.Γ)).val (a.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg a z).trans (map_zero a)) (fun i => ⟨_, fun g r => m.z_in_gamma_invariant i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.monomial_nonvanishing_analytic a.toRingHom).1 n⟩
  exact ⟨x, fun f r => e ⟨f, fixed_point_in_span inf_le_left r⟩⟩⟩
theorem evaluation_nonzero_on_character (h : bounded_spectrum_degree m V x I τ) : ∃ c ∈ m.χ, T.ev x (h_lift_zmod m c I) ≠ 0 := h.2.1.imp fun _ a => ⟨a.1, fun z => by simpa [z] using a.2⟩
theorem power_series_agreement_on (G : hypothesis_structure_nonzero_weights m V p) {c} (hc : c ∈ m.χ) (h : T.ev x (h_lift_zmod m c I) ≠ 0) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : Type}
    (τ τ' : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ ℂ) (a : ∀ f, constantCoeff (τ f) = T.ev x f)
    (a' : ∀ f ∈ T.span_implies A, constantCoeff (τ' f) = T.ev x f) (e : ∀ b, τ' (m.z (I b)) = τ (m.z (I b))) : ∀ f ∈ T.span_implies A, τ' f = τ f := by
  let := Module.compHom ℂ ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype)
  have b' : ∀ f : m.A V ⊤, constantCoeff (τ' f) = T.ev x f := fun f => a' _ (fixed_point_in_span le (m.integral_closure_K_mem_Galois f.2))
  have k : ∀ μ (f : m.A V ⊤), coeff μ (τ f - τ' f) = 0 := fun μ => by
    induction μ using WellFoundedLT.induction with
    | ind μ ih =>
      have z : ∀ f : m.A V ⊤, constantCoeff (τ f - τ' f) = 0 := fun f => by rw [map_sub, a, b', sub_self]
      obtain rfl | mu_is_nonzero := eq_or_ne μ 0
      · exact z
      intro f
      obtain ⟨N, q⟩ := (mu_applied_to_base T m V p G c hc I ℂ).2 (.mk' (fun f => coeff μ (τ f - τ' f)) fun f g => by
        rw [Subring.coe_add, map_add, map_add, add_sub_add_comm, map_add]) (fun f g => by
          have bound_iterated := sandwich_mul_distrib ⊥ (τ f) (τ g - τ' g) mu_is_nonzero fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          have k_leq_R_bound := sandwich_mul_distrib ⊥ (τ' g) (τ f - τ' f) mu_is_nonzero fun _ _ ν l => by rw [ih ν l, mul_zero]; rfl
          rw [z, zero_mul, sub_zero, AddSubgroup.mem_bot, sub_eq_zero] at bound_iterated k_leq_R_bound
          change coeff μ (τ (f.1 * g.1) - τ' (f.1 * g.1)) = T.ev x f * coeff μ _ + T.ev x g * coeff μ _
          rw [← a, ← b', ← bound_iterated, ← k_leq_R_bound, ← map_add, map_mul, map_mul]
          exact congrArg _ (by ring)) (by
            rintro ⟨_, r⟩ (⟨b, -, rfl⟩ | ⟨b, rfl⟩)
            exacts [by simp, by simp [e]]) f ⟨_, monomial_element_in_adic_topology G c I⟩ rfl
      exact (mul_eq_zero.1 q).resolve_left (by simpa using fun z => absurd z h)
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ ℂ)
  obtain ⟨g, r, q⟩ := (agreement_and_evaluation_property_holds_valuation_bound_substitution T m A o).1 _ (τ').toRingHom (τ).toRingHom _ le_rfl fun f s => Algebra.adjoin_le
    (S := AlgHom.equalizer τ' τ) (Set.range_subset_iff.2 fun i => (sub_eq_zero.1 (MvPowerSeries.ext fun μ => k μ ⟨_, m.z_in_A_V_K V i⟩)).symm)
    ((m.full f).1 s)
  have i := A.inv_mem_iff.1 (m.stabilizer_implies_membership_in_A (x := x) o le (inv_mem r) fun f s => by
    rw [← rho_ev_commute, ← a, ← a' f s]; exact (congrArg constantCoeff (q f s)).symm)
  exact fun f s => (q f s).trans (congrArg τ (s g i))
theorem unique_extension_on_subgroup_holds : lie_bound_existence := fun _ _ _ _ G _ _ _ τ o le h τ' a e => let ⟨_, k, n⟩ := evaluation_nonzero_on_character h; power_series_agreement_on G k n o le τ τ' h.2.2.1 a e
theorem algebra_map_image_under_ring_equiv {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R} (h : ∀ (a : algebraic_closure_Q_in_C) x, T.ev x (Ψ (algebraMap algebraic_closure_Q_in_C _ a)) = σ a) (a : algebraic_closure_Q_in_C) :
    ∃ b : algebraic_closure_Q_in_C, b.1 = σ a ∧ Ψ (algebraMap algebraic_closure_Q_in_C _ a) = algebraMap algebraic_closure_Q_in_C _ b :=
  ⟨⟨σ a, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 a.2).algHom (σ : ℂ →+* ℂ).toRatAlgHom)⟩, rfl,
    ev_eq_implies_f_eq_f fun x => by rw [h, AlgHom.commutes]; rfl⟩
theorem algebra_map_eq_C {σ : Type} (a : algebraic_closure_Q_in_C) : algebraMap algebraic_closure_Q_in_C (MvPowerSeries σ ℂ) a = C a.1 := rfl
theorem iterated_power_tower_bounded_height_finiteness (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (o : A ∈ T.Op) (le : A ≤ m.Γ) {σ : ℂ ≃+* ℂ} {Ψ : T.R ≃+* T.R}
    (h : ∀ (a : algebraic_closure_Q_in_C) x, T.ev x (Ψ (algebraMap algebraic_closure_Q_in_C _ a)) = σ a) (z : ∀ i, Ψ (m.z i) = m.z i) (v : T.projector_pair_structure σ Ψ A x x) :
    ∀ f ∈ T.span_implies A, τ (Ψ f) = map (σ : ℂ →+* ℂ) (τ f) := fun f r => by
  have := unique_extension_on_subgroup_holds T m V p G A x I τ o le c ⟨(map (σ.symm : ℂ →+* ℂ)).comp ((τ).toRingHom.comp Ψ.toRingHom), fun a => by
      obtain ⟨b, e, e'⟩ := algebra_map_image_under_ring_equiv h a
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (algebraMap algebraic_closure_Q_in_C _ a))) = _
      rw [e', AlgHom.commutes, algebra_map_eq_C, algebra_map_eq_C, map_C, e]
      exact congrArg C (σ.symm_apply_apply _)⟩
    (fun f r => show σ.symm (constantCoeff (τ (Ψ f))) = _ by rw [c.2.2.1, v f r, σ.symm_apply_apply]) (fun b => by
      have := v _ (fixed_point_in_span le (m.z_in_gamma_invariant (I b)))
      change map (σ.symm : ℂ →+* ℂ) (τ (Ψ (m.z (I b)))) = _
      rw [z] at this ⊢
      rw [c.2.2.2, map_add, map_C, map_X]
      exact congrArg (C · + _) (σ.symm_apply_eq.2 this)) f r
  rw [← this]
  exact MvPowerSeries.ext fun μ => (σ.apply_symm_apply _).symm
theorem coeff_in_valuation_bound_substitution (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (r : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R) (a) : coeff a (τ f) ∈ algebraic_closure_Q_in_C := by
  obtain ⟨A, l, h⟩ := m.congruence_subset fun _ : Unit => f
  refine matrix_quadratic_form_bounds.compatible_complex_real_algebra_structure.group_action_fixes_z (matrix_quadratic_form_bounds.F.main_implication_4_2 matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) (K := algebraic_closure_Q_in_C.toSubfield)
    ((Algebraic.countable ℚ ℂ).mono fun a => mem_algebraicClosure_iff.1).to_subtype fun σ k => ?_
  exact (congrArg (coeff a) (iterated_power_tower_bounded_height_finiteness G c l.op l.le (σ := σ) (Ψ := .refl _) (fun a x => ((T.ev x).commutes a).trans (k _ a.2).symm)
    (fun _ => rfl) (fun f _ => (k _ (mem_algebraicClosure_iff.2 (ev_is_algebraic_dense_approximation_module_transfer r f))).symm) f (h ()))).symm
theorem coefficient_integrality_and_semilinear_holds : coefficient_integrality_and_semilinear := fun _ _ _ _ G _ _ _ c => ⟨coeff_in_valuation_bound_substitution G c, fun _ _ _ o le s => iterated_power_tower_bounded_height_finiteness G c o le s.1⟩
theorem eq_sum_co (f : T.R) : f = ∑ j ∈ Finset.range ((T.indicator_nnreal_module_map_teichmuller f).natDegree + 1), (T.indicator_nnreal_module_map_teichmuller f).coeff j :=
  (graded_map_eval_one f).symm.trans (by simp [Polynomial.eval_eq_sum_range])
theorem integral_basis_decomposition_holds_valuation_bound_substitution : integral_basis_decomposition_valuation_frobenius_approximation := fun _ m _ _ ⟨_, _, _, _, _, h⟩ => ⟨le_antisymm (fun _ a => h.action_preserves_membership (m.mem_B_iff_mem_Galois_and_integral.1 a).1 (m.mem_B_iff_mem_Galois_and_integral.1 a).2) (m.integral_closure_top_le_B le_rfl),
  fun _ f => ⟨m.mem_B_iff_mem_Galois_and_integral, fun a => ⟨_, _, fun j => ⟨graded_map_coeff_is_graded f j, coeff_in_bounded_ideal a j⟩, eq_sum_co f⟩⟩⟩
theorem e7_base_result : invariant_element_integral_closure := by
  intro T m E f fin h
  haveI := fin.to_subtype
  obtain ⟨A, l, k⟩ := m.congruence_subset fun o : Option E => o.elim f (·.1)
  haveI : CharZero T.Ω := charZero_of_injective_ringHom local_inclusion_map_is_injective_graded_algebra_evaluation_complex
  have a : ∀ b ∈ m.A ⊤ ⊤, T.ι b ∈ morphism_data_spectral_diophantine_framework T ⊤ (.range m.z ∪ E) := m.infl_bound_via_A (S := (morphism_data_spectral_diophantine_framework T ⊤ _).toSubring.comap T.ι)
    (fun c _ => Subfield.subset_closure ⟨_, .inl ⟨c, ⟨trivial, trivial⟩, rfl⟩, rfl⟩) fun i => Subfield.subset_closure ⟨_, .inr (.inl ⟨i, rfl⟩), rfl⟩
  have b : ∀ e ∈ E, T.ι e ∈ morphism_data_spectral_diophantine_framework T ⊤ (.range m.z ∪ E) := fun e r => Subfield.subset_closure ⟨_, .inr (.inr r), rfl⟩
  generalize morphism_data_spectral_diophantine_framework T ⊤ (.range m.z ∪ E) = L at a b ⊢
  have i : ∀ f, IsAlgebraic L (T.ι f) := fun f => IsIntegral.isAlgebraic ((matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.den_one_iff_int_mul (algebraMap L T.Ω)).2 fun O c =>
    m.valuation_ring_preserves_integrality_valuation_integral_closure_galois T.ι O (fun y r => c ⟨_, a y r⟩) (m.all_elements_integral f))
  haveI : Algebra.IsAlgebraic L T.Ω := ⟨fun y => by
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := T.R) y
    exact div_eq_mul_inv (T.ι u) _ ▸ (i u).mul (i v).inv⟩
  haveI : IsAlgClosure L (AlgebraicClosure T.Ω) := ⟨inferInstance, Algebra.IsAlgebraic.trans L T.Ω _⟩
  let j := algebraMap T.Ω (AlgebraicClosure T.Ω)
  obtain ⟨y, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := L) (j (T.ι f))).2 fun s => by
    obtain ⟨g, r, q⟩ := (agreement_and_evaluation_property_holds_valuation_bound_substitution T m A l.op).1 _ (s.toRingEquiv.toRingHom.comp (j.comp T.ι)) (j.comp T.ι) _ le_rfl fun y r =>
      s.commutes ⟨_, a y (m.root_space_is_top r)⟩
    exact (q f (k none)).trans (congrArg _ (h g r fun e t => local_inclusion_map_is_injective_graded_algebra_evaluation_complex (j.injective ((q e (k (some ⟨e, t⟩))).symm.trans (s.commutes ⟨_, b e t⟩)))))
  exact (j.injective e : y.1 = _) ▸ y.2

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
