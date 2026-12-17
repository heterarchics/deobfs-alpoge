import Proofs.killing_form_commutativity
import Proofs.pderiv_valuation_descent

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.cell_lifting_data.T almost_complex_lattice_automorphic.derivations_valuations_frobenius MvPowerSeries
variable {σ : Type} {V : ValuationSubring ℂ} {p : ℕ}

local instance {k : Type} [Field k] : IsDomain (MvPowerSeries σ k) := NoZeroDivisors.to_isDomain _
abbrev root_set_union (σ : Type) := Algebra.adjoin ℤ (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ ℂ))
theorem matrix_injectivity {O k : Type} [CommRing O] [CommRing k] {j : O →+* k} (i : Function.Injective j) : Function.Injective (map (σ := σ) j) :=
  fun _ _ q => MvPowerSeries.ext fun m => i (congrArg (coeff m) q)
theorem algebraic_power_series_coefficients_fixed_by_galois (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) {φ : MvPowerSeries σ ℂ} (h : IsAlgebraic (root_set_union σ) φ) : (∀ a, IsAlgebraic ℚ (coeff a φ)) ∧
    ∃ s : Finset ℂ, ∀ g : ℂ ≃+* ℂ, (∀ a ∈ s, IsAlgebraic ℚ a → g a = a) → ∀ a, g (coeff a φ) = coeff a φ := by
  classical
  obtain ⟨P, p0, e⟩ := h
  have scaling_factor_existence : ∀ g : ℂ ≃+* ℂ, map g.toRingHom φ ∈ P.rootSet (MvPowerSeries σ ℂ) := fun g => by
    have c : ∀ a ∈ root_set_union σ, map g.toRingHom a = a := fun a q => by
      induction q using Algebra.adjoin_induction with
      | mem a q => obtain ⟨i, rfl⟩ := q; exact map_X _ i
      | algebraMap n => simp
      | add a b _ _ i j => rw [map_add, i, j]
      | mul a b _ _ i j => rw [map_mul, i, j]
    refine Polynomial.mem_rootSet'.2 ⟨(Polynomial.map_ne_zero_iff Subtype.val_injective).2 p0, ?_⟩
    have := congrArg (map g.toRingHom) e
    rwa [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, show (map g.toRingHom).comp (algebraMap (root_set_union σ) _) = algebraMap (root_set_union σ) _ from
      RingHom.ext fun a => c a a.2] at this
  have proper_subgroup_existence := P.rootSet_finite (MvPowerSeries σ ℂ)
  have al : ∀ a, IsAlgebraic ℚ (coeff a φ) := fun a => secondary_result property_N (proper_subgroup_existence.image (coeff a)).countable fun g _ => ⟨_, scaling_factor_existence g, coeff_map _ a φ⟩
  choose d hd using fun ψ : MvPowerSeries σ ℂ => show ∃ d, coeff d ψ = coeff d φ → ψ = φ by
    by_contra! c; exact (c 0).2 (MvPowerSeries.ext fun d => (c d).1)
  exact ⟨al, proper_subgroup_existence.toFinset.image fun ψ => coeff (d ψ) φ, fun g f a => (coeff_map g.toRingHom a φ).symm.trans (congrArg (coeff a)
    (hd _ ((coeff_map _ _ φ).trans (f _ (Finset.mem_image_of_mem (fun ψ => coeff (d ψ) φ) (proper_subgroup_existence.mem_toFinset.2 (scaling_factor_existence g))) (al _)))))⟩
theorem gcd_in_span_bound (hp : p.Prime) (h : V.valuation p < 1) (k : IntermediateField ℚ ℂ) [NumberField k] : ∃ π ∈ k, π ≠ 0 ∧ V.valuation π < 1 ∧
    ∀ a, IsAlgebraic ℚ a → (∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a) → V.valuation a < 1 → V.valuation a ≤ V.valuation π := by
  obtain ⟨π, conditional_select, p0, p1, hπ⟩ := equiv_extension_preserves_injectivity hp V h k
  refine ⟨π, conditional_select, p0, p1, fun a al f lt => not_lt.1 fun c => ?_⟩
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  obtain ⟨g, i, -, ne⟩ := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.div_p_in_V k (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.unit_norm_lift matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main) V hp.ne_zero h al fun b m e => by
    obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
    rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
    rw [← e, e', ← not_le] at c
    exact c (by simpa using zpow_le_zpow_right_of_le_one₀ z p1.le (show 1 ≤ t from lt))
  exact ne (f g i)
theorem finite_selection_bound (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hp : p.Prime) (h : V.valuation p < 1) {R : Type} [CommRing R] [Algebra algebraic_closure_Q_in_C R]
    (τ τ' : R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ ℂ) (y : ∀ i, ∃ y, τ y = .X i ∧ τ' y = .X i)
    (al : ∀ b, IsAlgebraic (root_set_union σ) (τ b) ∧ IsAlgebraic (root_set_union σ) (τ' b)) (iterated_f_final_property : ∀ b, lifting_data_pade_approximation_main V (τ b) → lifting_data_pade_approximation_main V (τ' b) → theta_function_properties_trace_identities_and_valuation_bounds V (τ' b - τ b))
    (b : R) (i : lifting_data_pade_approximation_main V (τ b)) (i' : lifting_data_pade_approximation_main V (τ' b)) : τ' b = τ b := by
  classical
  obtain ⟨a1, s, f⟩ := algebraic_power_series_coefficients_fixed_by_galois property_N (al b).1
  obtain ⟨a2, s', f'⟩ := algebraic_power_series_coefficients_fixed_by_galois property_N (al b).2
  obtain ⟨k, _, hk⟩ := pair_action_identity (s ∪ s')
  obtain ⟨π, conditional_select, p0, p1, hπ⟩ := gcd_in_span_bound hp h k
  have pa := matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.elements_of_k_are_algebraic k conditional_select
  obtain ⟨Λ, mem⟩ : ∃ Λ : Subfield ℂ, ∀ a, a ∈ Λ ↔ IsAlgebraic ℚ a ∧ ∀ g : ℂ ≃+* ℂ, (∀ b ∈ k, g b = b) → g a = a :=
    ⟨algebraic_closure_Q_in_C.toSubfield ⊓ ⨅ g : {g : ℂ ≃+* ℂ // ∀ b ∈ k, g b = b}, g.1.toRingHom.eqLocusField (.id ℂ), fun a =>
      and_congr mem_algebraicClosure_iff (Subfield.mem_iInf.trans Subtype.forall)⟩
  let O := V.toSubring ⊓ Λ.toSubring
  let ρ := (IsLocalRing.residue V).comp (O.subtype.codRestrict V fun a => a.2.1)
  have height_zero_real : ∀ a, ρ a = 0 ↔ V.valuation a.1 < 1 := fun a => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have pl := (mem π).2 ⟨pa, fun g q => q π conditional_select⟩
  haveI := Fact.mk hp
  haveI := (CharP.charP_iff_prime_eq_zero hp).2 ((map_natCast ρ p).symm.trans ((height_zero_real _).2 h))
  have nat_log_eval := matrix_injectivity (σ := σ) O.subtype_injective
  have key := fun N => fderiv_norm_bound (p := p) ρ (π := ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩) (fun z => p0 (congrArg Subtype.val z))
    (fun a => (height_zero_real a).trans ⟨fun l => ⟨⟨a / π, (V.valuation_le_one_iff _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (hπ a ((mem _).1 a.2.2).1 ((mem _).1 a.2.2).2 l) zero_le), Λ.div_mem a.2.2 pl⟩,
      Subtype.ext (mul_div_cancel₀ _ p0).symm⟩, by
        rintro ⟨c, rfl⟩
        exact (map_mul V.valuation π c).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left zero_le p1 ((V.valuation_le_one_iff _).2 c.2.1))⟩)
    ((τ.toRingHom.prod τ'.toRingHom).range.comap ((map O.subtype).prodMap (map O.subtype)))
    (fun i => (y i).imp fun _ e => Prod.ext (e.1.trans (map_X O.subtype i).symm) (e.2.trans (map_X O.subtype i).symm)) (fun a b ⟨c, e⟩ => by
      have k : ∀ (t : R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ ℂ) a, t c = map O.subtype (C ⟨π, (V.valuation_le_one_iff _).1 p1.le, pl⟩ * a) →
          t ((⟨π, mem_algebraicClosure_iff.2 pa⟩ : algebraic_closure_Q_in_C)⁻¹ • c) = map O.subtype a := fun t a e => by
        rw [map_smul, inv_smul_eq_iff₀ fun z => p0 (congrArg Subtype.val z), e, map_mul, map_C, Algebra.smul_def]; rfl
      exact ⟨_, Prod.ext (k τ a (congrArg Prod.fst e)) (k τ' b (congrArg Prod.snd e))⟩) (fun t ⟨c, e⟩ => by
      have e1 : τ c = map O.subtype t.1 := congrArg Prod.fst e
      have e2 : τ' c = map O.subtype t.2 := congrArg Prod.snd e
      have := iterated_f_final_property c (fun a => e1 ▸ (coeff a t.1).2.1) fun a => e2 ▸ (coeff a t.2).2.1
      rw [e1, e2, ← map_sub] at this
      rw [← sub_eq_zero, ← map_sub]
      exact MvPowerSeries.ext fun a => (height_zero_real _).2 (this a)) (fun t ⟨c, e⟩ => by
      by_contra! q
      exact (AlgebraicIndependent.option_iff.1 (algebraicIndependent_iff.2 fun f z => by_contra fun n => q f n (nat_log_eval (by
        rw [mvps_map_aeval_elim_commute, map_zero, ← show τ c = map O.subtype t.1 from congrArg Prod.fst e]; exact z)))).2 (al c).1) N
    (fun a => ⟨_, i a, (mem _).2 ⟨a1 a, fun g q => f g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩,
      fun a => ⟨_, i' a, (mem _).2 ⟨a2 a, fun g q => f' g (fun x t => (hk g).1 q x (by simp [t])) a⟩⟩) ⟨b, rfl⟩
  refine MvPowerSeries.ext fun a => by_contra fun n => ?_
  obtain ⟨N, l⟩ := valuation_power_decay hp V h ((a2 a).sub (a1 a)) pa (sub_ne_zero.2 n) p1
  obtain ⟨η, e⟩ := key N
  rw [← map_pow] at e
  rw [show coeff a (τ' b) - coeff a (τ b) = π ^ N * (coeff a η).1 from congrArg Subtype.val ((congrArg (coeff a) e).trans
    (coeff_C_mul a η _)), map_mul, map_pow] at l
  exact l.not_ge (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 (coeff a η).2.1))

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {K : IntermediateField ℚ ℂ} {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {A : Subgroup T.G} {x : T.X}
  {I : Fin (T.n + 1) → m.κ} {τ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries (Fin T.n) ℂ}
theorem iff_exists_scaled (φ : MvPowerSeries σ V) : map (IsLocalRing.residue V) φ = 0 ↔ theta_function_properties_trace_identities_and_valuation_bounds V (map V.subtype φ) :=
  MvPowerSeries.ext_iff.trans (forall_congr' fun _ => (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _))
theorem existence_of_compatible_valuation_subring (V : ValuationSubring ℂ) (τ : T.R →ₐ[algebraic_closure_Q_in_C] MvPowerSeries σ ℂ) : ∃ w : ValuationSubring T.Ω, ∀ f, lifting_data_pade_approximation_main V (τ f) →
    T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ theta_function_properties_trace_identities_and_valuation_bounds V (τ f)) := by
  obtain ⟨t, e⟩ := ring_hom_lift_through_injective (matrix_injectivity V.subtype_injective) (τ.toRingHom.comp ((map V.subtype).range.comap τ.toRingHom).subtype) fun a => a.2
  haveI := RingHom.ker_isPrime ((map (IsLocalRing.residue V)).comp t)
  obtain ⟨w, u⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent (f := T.ι.comp ((map V.subtype).range.comap τ.toRingHom).subtype) (local_inclusion_map_is_injective_graded_algebra_evaluation_complex.comp Subtype.val_injective)
    (RingHom.ker ((map (IsLocalRing.residue V)).comp t))
  exact ⟨w, fun f i => (u ⟨f, fun a => ⟨_, i a⟩, rfl⟩).imp_right (·.trans ((iff_exists_scaled _).trans (by rw [e]; rfl)))⟩
theorem polynomial_sum_of_coefficients (f : T.R) : f = ∑ j ∈ Finset.range ((T.indicator_nnreal_module_map_teichmuller f).natDegree + 1), (T.indicator_nnreal_module_map_teichmuller f).coeff j := by
  simpa [Polynomial.eval_eq_sum_range] using (graded_map_eval_one f).symm
variable (h : m.good_function_structure_probabilistic_independence_bounds V K π s p) (c : m.triplet_structure V x) (u : V.valuation (T.ev x (m.z (I 0) * m.J I)) = 1)
  (ty : T.power_series_expansion_field_extension_approximation x (m.z (I 0)) (fun b => m.z (I b.succ)) τ)
include h c u
theorem existence_of_etale_localization : ∃ a : m.A V ⊤, V.valuation (T.ev x a.1) = 1 ∧ ((algebraMap (m.A V ⊤) (Localization.Away a)).comp
    (MvPolynomial.eval₂Hom (Subring.inclusion (m.le_A_V_K V)) fun b => ⟨_, m.z_in_A_V_K V (I b)⟩)).Etale :=
  let ⟨d, k, v⟩ := c.2
  ⟨⟨_, mul_mem (m.aeval_monomial_in_V V d) (mul_mem (m.z_in_A_V_K V _) (m.integral_closure_K_le_top (h.gen.1 I)))⟩, by rw [map_mul, map_mul V.valuation, v, u, one_mul],
    h.etale_and_subring ⊤ le_top d k I _ _ _ rfl fun _ => rfl⟩
theorem valuation_of_z_at_zero_equals_one : V.valuation (T.ev x (m.z (I 0))) = 1 := (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_power_ratio_eq_one _ ((V.valuation_le_one_iff _).2 (c.1 _))
  ((V.valuation_le_one_iff _).2 (m.ev_preserves_valuation_on_integral_closure c.1 _ (h.gen.1 I))) (map_mul (T.ev x) _ _ ▸ u)).1
include ty
theorem algebraicity_of_tau_f (r : m.rational_point_def algebraic_closure_Q_in_C x) (f : T.R) : IsAlgebraic (root_set_union (Fin T.n)) (τ f) := by
  obtain ⟨a, v, e⟩ := existence_of_etale_localization h c u
  let U := Subalgebra.algebraicClosure (root_set_union (Fin T.n)) (MvPowerSeries (Fin T.n) ℂ)
  haveI := charZero_of_injective_ringHom (C_injective (σ := Fin T.n) (R := ℂ))
  have k : ∀ a ∈ algebraic_closure_Q_in_C, C a ∈ U := fun a q => show IsAlgebraic (root_set_union (Fin T.n)) (algebraMap ℂ (MvPowerSeries (Fin T.n) ℂ) a) from
    ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (mem_algebraicClosure_iff.1 q)).algebraMap.extendScalars (RingHom.injective_int _)
  have k' : ∀ a : algebraic_closure_Q_in_C, τ (algebraMap algebraic_closure_Q_in_C T.R a) ∈ U := fun a => by rw [AlgHom.commutes]; exact k a a.2
  have := is_algebraic_transfer (S₀ := root_set_union (Fin T.n)) e (τ.toRingHom.comp (m.A V ⊤).subtype) (fun z => by
    rw [← ty.1, show τ a.1 = 0 from z] at v; simp at v) fun P => show _ ∈ U by
      induction P using MvPolynomial.induction_on with
      | C a => obtain ⟨_, a, q, rfl⟩ := a; rw [MvPolynomial.eval₂Hom_C]; exact k' a
      | add a b i j => simpa only [map_add] using add_mem i j
      | mul_X a i j =>
        rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X']
        refine mul_mem j (show τ (m.z (I i)) ∈ U from i.cases (ty.2.1 ▸ k _ (r _)) fun b => ?_)
        rw [ty.2.2 b]
        exact add_mem (k _ (r _)) (U.algebraMap_mem ⟨_, Algebra.subset_adjoin ⟨b, rfl⟩⟩)
  haveI ia := (Subalgebra.isAlgebraic_iff U).1 fun _ => id
  exact ((m.all_elements_integral f).map_of_comp_eq (T := U) ((τ.toRingHom.comp (m.A ⊤ ⊤).subtype).codRestrict U fun a => m.infl_bound_via_A
    (S := U.toSubring.comap τ.toRingHom) (fun a _ => k' a) (fun i => this ⟨_, m.z_in_A_V_K V i⟩) a.2) τ.toRingHom rfl).trans_isAlgebraic _
theorem existence_of_valuation_subring_for_basis (hp : p.Prime) (le : A ≤ m.Γ) (pair_relation_preserves_integrality : ∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (τ f)) : ∃ w, m.height_bound_system V w ∧ ∀ b ∈ m.B V A,
    w.valuation (T.ι b) < 1 ↔ ∀ j, theta_function_properties_trace_identities_and_valuation_bounds V (τ ((T.indicator_nnreal_module_map_teichmuller b).coeff j)) := by
  obtain ⟨a, v, e⟩ := existence_of_etale_localization h c u
  obtain ⟨t, etale_and_subring⟩ := ring_hom_lift_through_injective (matrix_injectivity V.subtype_injective) (τ.toRingHom.comp (m.B V A).subtype) fun b => ⟨fun a => ⟨_, pair_relation_preserves_integrality _ b.2 a⟩, rfl⟩
  obtain ⟨γ, eg⟩ := ring_hom_lift_through_injective (j := Polynomial.mapRingHom (m.B V A).subtype) (Polynomial.map_injective _ Subtype.val_injective)
    ((T.indicator_nnreal_module_map_teichmuller : T.R →+* _).comp (m.B V A).subtype) fun b => (Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨_, coeff_in_bounded_ideal b.2 j⟩, rfl⟩
  obtain ⟨χ, e_map_i_idempotent⟩ : ∃ χ : m.B V A →+* Polynomial (MvPowerSeries (Fin T.n) (IsLocalRing.ResidueField V)), ∀ b j β,
      map V.subtype β = τ ((T.indicator_nnreal_module_map_teichmuller b.1).coeff j) → (χ b).coeff j = map (IsLocalRing.residue V) β :=
    ⟨(Polynomial.mapRingHom ((map (IsLocalRing.residue V)).comp t)).comp γ, fun b j β q => (Polynomial.coeff_map _ j).trans (congrArg
      (map (IsLocalRing.residue V)) (matrix_injectivity V.subtype_injective ((etale_and_subring _).trans ((congrArg τ ((Polynomial.coeff_map _ j).symm.trans
        (congrArg (·.coeff j) (eg b)))).trans q.symm))))⟩
  have kappa_injective : ∀ b, χ b = 0 ↔ ∀ j, theta_function_properties_trace_identities_and_valuation_bounds V (τ ((T.indicator_nnreal_module_map_teichmuller b.1).coeff j)) := fun b => Polynomial.ext_iff.trans (forall_congr' fun j => by
    rw [e_map_i_idempotent b j _ (etale_and_subring ⟨_, coeff_in_bounded_ideal b.2 j⟩), Polynomial.coeff_zero, iff_exists_scaled, etale_and_subring]; rfl)
  have matrix_right_inverse : ∀ b q j β, T.cyclic_vector_property_cartan_subalgebra_spectral j b → map V.subtype β = τ b → χ ⟨b, q⟩ = .monomial j (map (IsLocalRing.residue V) β) := fun b q j β d e =>
    Polynomial.ext fun i => by
      rw [Polynomial.coeff_monomial, e_map_i_idempotent _ i (if j = i then β else 0) (by rw [graded_map_of_graded_component d, Polynomial.coeff_monomial]; split_ifs <;> simp [e])]
      split_ifs <;> simp
  let ψ := χ.comp (Subring.inclusion (m.integral_closure_top_le_B le))
  have matrix_left_inverse : ∀ a, ψ a = χ ⟨a.1, m.integral_closure_top_le_B le a.2⟩ := fun a => congrArg χ (increment_as_rel _ a)
  haveI := RingHom.ker_isPrime χ
  haveI := RingHom.ker_isPrime ψ
  haveI := h.p_prime_in_ring
  let φ := ((T.ev x : T.R →+* ℂ).comp (T.ring_hom_agreement_on_vanishing_elements V ⊤).subtype).codRestrict V fun a => m.ev_preserves_valuation_on_integral_closure c.1 _ (m.le_A_V_K V a.2)
  have height_zero_real : ∀ a : V, IsLocalRing.residue V a = 0 ↔ V.valuation a.1 < 1 := fun a =>
    (IsLocalRing.residue_eq_zero_iff _).trans (V.valuation_lt_one_iff _)
  have q := neg_j_times_tau e (m.closure_transfer_across_spans V ⊤) (RingHom.ker ψ) (h.span_le_of_mem hp _ (by
      rw [RingHom.mem_ker, map_natCast, ← map_natCast ((Polynomial.C.comp C).comp (IsLocalRing.residue V)), RingHom.comp_apply,
        (height_zero_real p).2 h.div_p_in_V.1, map_zero])) (fun z => by
      rw [polynomial_sum_of_coefficients a.1, map_sum] at v
      exact (Valuation.map_sum_lt _ one_ne_zero fun j _ => ty.1 _ ▸ (kappa_injective _).1 ((matrix_left_inverse a).symm.trans z) j 0).ne v) fun P z => by
    rw [P.as_sum, map_sum]
    refine sum_mem fun d _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial]
    have := (height_zero_real _).1 (coeff_vanishes_under_specialized_map ((IsLocalRing.residue V).comp φ) (fun b => IsLocalRing.residue V ⟨_, c.1 (I b)⟩)
      (mt (height_zero_real _).1 (valuation_of_z_at_zero_equals_one h c u).not_lt) (ψ.comp _) (by
        rintro ⟨_, a, q, rfl⟩
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, increment_as_rel, matrix_left_inverse, matrix_right_inverse _ _ 0 (C (φ ⟨_, a, q, rfl⟩)) (graded_component_zero_of_algebra_map a) (by
          rw [map_C, AlgHom.commutes]; exact congrArg C ((T.ev x).commutes a)), map_C]; rfl)
      (by rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', matrix_left_inverse, matrix_right_inverse _ _ 1 (C ⟨_, c.1 (I 0)⟩) (m.integer_matrix_one _) (by rw [map_C, ty.2.1]; rfl), map_C])
      (fun b => by
        rw [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', matrix_left_inverse, matrix_right_inverse _ _ 1 (C ⟨_, c.1 (I b.succ)⟩ + .X b) (m.integer_matrix_one _) (by
          rw [map_add, map_C, map_X, ty.2.2 b]; rfl), map_add, map_C, map_X]) z d)
    generalize P.coeff d = y at this
    obtain ⟨_, a, q, rfl⟩ := y
    exact Ideal.mul_mem_right _ _ (valuation_lt_one_membership_valuation_integral_closure_galois ((congrArg V.valuation ((T.ev x).commutes a)).symm.trans_lt this) _ rfl)
  obtain ⟨w, o⟩ := valuation_subring_exists_for_prime (RingHom.ker χ)
  exact ⟨w, fun a => (o ⟨_, m.integral_closure_top_le_B le a.2⟩).imp_right (·.trans (by rw [← q, RingHom.mem_ker, RingHom.mem_ker, matrix_left_inverse])),
    fun b t => (o ⟨b, t⟩).2.trans (kappa_injective _)⟩
theorem property_m_holds (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) (hp : p.Prime) (l : m.OpSubgroupStructure A) (r : m.rational_point_def algebraic_closure_Q_in_C x) (pair_relation_preserves_integrality : ∀ f ∈ m.B V A, lifting_data_pade_approximation_main V (τ f)) : m.frame_structure_pade_approximation_main V A := by
  obtain ⟨w, g1, g2⟩ := existence_of_valuation_subring_for_basis h c u ty hp l.le pair_relation_preserves_integrality
  obtain ⟨v, boolean_component_weight⟩ := existence_of_compatible_valuation_subring V τ
  have q_one_identity_bound := fun b (t : b ∈ m.B V A) j => boolean_component_weight _ (pair_relation_preserves_integrality _ (coeff_in_bounded_ideal t j))
  replace g2 : ∀ b ∈ m.B V A, w.valuation (T.ι b) < 1 ↔ ∀ j, v.valuation (T.ι ((T.indicator_nnreal_module_map_teichmuller b).coeff j)) < 1 := fun b t =>
    (g2 b t).trans (forall_congr' fun j => (q_one_identity_bound b t j).2.symm)
  have weight_div_mul_left : ∀ {a b}, v.valuation a < 1 → b ∈ v → v.valuation (a * b) < 1 := fun i j => (map_mul _ _ _).trans_lt
    (mul_lt_one_of_nonneg_of_lt_one_left zero_le i ((v.valuation_le_one_iff _).2 j))
  suffices key : ∀ g ∈ m.Γ, (∀ b ∈ m.B V A, w.valuation (T.ι (T.ρ g b - b)) < 1) → g ∈ A by
    refine h.valuation_criterion_for_membership hp l fun g a w' u' i => ?_
    letI := integrality_transfer_through_injective_map V l.le
    obtain ⟨G, _, _, _, _, _, _, κ, trace_zero_sl2_subalgebra, -, -, submatrix_2⟩ := l.p_adic_main_theorem fun _ => h.action_preserves_membership
    obtain ⟨q, _, e⟩ := g1.exists_commute A
    obtain ⟨q', _, e'⟩ := u'.exists_commute A
    obtain ⟨t, k⟩ := teichmuller_downward (G := G) (A := m.A V ⊤) q' q fun a z =>
      (ideal_algebra_instance_let l.le).2 ((e _).2 ((g1 a).2.2 ((u' a).2.1 ((e' _).1 ((ideal_algebra_instance_let l.le).1 z)))))
    obtain ⟨t, rfl⟩ := trace_zero_sl2_subalgebra t
    have := key (t * g * t.1⁻¹) (mul_mem (mul_mem t.2 a) (inv_mem t.2)) fun b o => by
      have o' := l.lift_matrix_invariance V (inv_mem t.2) o
      have := (e _).1 (k ⟨_, sub_mem (l.lift_matrix_invariance V a o') o'⟩ ((e' _).2 (i _ o')))
      rw [submatrix_2] at this
      replace this : w.valuation (T.ι (T.ρ t (T.ρ g (T.ρ t.1⁻¹ b) - T.ρ t.1⁻¹ b))) < 1 := this
      rwa [map_sub (T.ρ t), rho_inv, ← rho_mul_graded_algebra_evaluation_complex, ← rho_mul_graded_algebra_evaluation_complex] at this
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using l.p_adic_norm_formula.conj_mem' ⟨_, l.le this⟩ this t
  intro g a i
  replace i : ∀ b ∈ m.B V A, v.valuation (T.ι (T.ρ g b - b)) < 1 := fun b t => by
    rw [polynomial_sum_of_coefficients (T.ρ g b - b), map_sum]
    exact Valuation.map_sum_lt _ one_ne_zero fun j _ => (g2 _ (sub_mem (l.lift_matrix_invariance V a t) t)).1 (i b t) j
  have hom : ∀ j, ∀ b ∈ T.span_implies A, T.cyclic_vector_property_cartan_subalgebra_spectral j b → T.ι b ∈ v → T.ι (T.ρ g b) ∈ v → v.valuation (T.ι (T.ρ g b - b)) < 1 := fun j b t d o o' => by
    have place_log_bound : T.ι b / T.ι 1 ∈ w := by
      rw [map_one, div_one]
      by_contra n
      obtain ⟨s, s1, y, one_le_y_x, e, q⟩ := h.unit_avoidance_subset l.le g1 (symplectic_structure A).one_mem t (fun z => n (by simp [z])) (by
        simpa using (w.mem_or_inv_mem _).resolve_left n)
      obtain rfl : s = y * b := (mul_one s).symm.trans q
      have y2 := (g2 y one_le_y_x).1 (not_not.1 fun z => n (by
        rw [map_mul, map_mul, (unit_mul_mem_iff w (g1.int (m.mem_B_iff_mem_Galois_and_integral.1 one_le_y_x).2)).2 z, one_mul] at e
        exact (w.valuation_le_one_iff _).1 e.le))
      refine ((g2 _ s1).2 fun n => ?_).ne e
      rw [map_mul, graded_map_of_graded_component d, Polynomial.coeff_mul, map_sum]
      refine Valuation.map_sum_lt _ one_ne_zero fun z _ => ?_
      rw [map_mul, Polynomial.coeff_monomial]
      exact weight_div_mul_left (y2 _) (by split_ifs; exacts [o, by simp])
    obtain ⟨s, s1, y, one_le_y_x, e, q⟩ := h.unit_avoidance_subset l.le g1 t (symplectic_structure A).one_mem one_ne_zero place_log_bound
    obtain ⟨n, z⟩ := not_forall.1 (mt (g2 s s1).2 e.not_lt)
    have q' := congrArg (fun y => (T.indicator_nnreal_module_map_teichmuller y).coeff (n + j)) q
    simp only [mul_one, map_mul, graded_map_of_graded_component d, Polynomial.coeff_mul_monomial] at q'
    have := Valuation.map_sub_lt _ (i _ (coeff_in_bounded_ideal one_le_y_x (n + j))) (weight_div_mul_left (i _ (coeff_in_bounded_ideal s1 n)) o')
    rwa [← q', ← map_mul, ← map_sub, map_mul (T.ρ g), show ∀ a a' b b' : T.R, a' * b' - a * b - (a' - a) * b' = a * (b' - b) from
      fun _ _ _ _ => by ring, map_mul, map_mul, (unit_mul_mem_iff v (q_one_identity_bound s s1 n).1).2 z, one_mul] at this
  have z0 : (⟨_, r (I 0)⟩ : algebraic_closure_Q_in_C) ≠ 0 := fun z => by simpa [show T.ev x _ = 0 from congrArg Subtype.val z] using valuation_of_z_at_zero_equals_one h c u
  have vector_x := fun i t (k : t ∈ A) => m.z_in_gamma_invariant i t (l.le k)
  have eq := finite_selection_bound property_N hp h.div_p_in_V.1 (τ.comp (symplectic_structure A).val) ((τ.comp (T.ρ g).toAlgHom).comp (symplectic_structure A).val) (fun b =>
    ⟨⟨_, vector_x (I b.succ)⟩ - algebraMap algebraic_closure_Q_in_C _ ⟨_, r (I b.succ)⟩, by
      simp only [map_sub, AlgHom.commutes]
      exact ⟨sub_eq_of_eq_add' (ty.2.2 b), sub_eq_of_eq_add' ((congrArg τ (m.z_in_gamma_invariant _ g a)).trans (ty.2.2 b))⟩⟩)
    (fun b => ⟨algebraicity_of_tau_f h c u ty r _, algebraicity_of_tau_f h c u ty r _⟩) fun ⟨b, t⟩ o o' => by
      replace o : lifting_data_pade_approximation_main V (τ b) := o
      replace o' : lifting_data_pade_approximation_main V (τ (T.ρ g b)) := o'
      let z := (⟨_, r (I 0)⟩ : algebraic_closure_Q_in_C)⁻¹ • m.z (I 0)
      let b' := ∑ j ∈ Finset.range ((T.indicator_nnreal_module_map_teichmuller b).natDegree + 1), (T.indicator_nnreal_module_map_teichmuller b).coeff j * z ^ ((T.indicator_nnreal_module_map_teichmuller b).natDegree - j)
      have e : ∀ t ∈ m.Γ, τ (T.ρ t b') = τ (T.ρ t b) := fun t k => by
        have : τ (T.ρ t z) = 1 := by
          rw [map_smul, map_smul, m.z_in_gamma_invariant _ t k, inv_smul_eq_iff₀ z0, ty.2.1, Algebra.smul_def, mul_one]; rfl
        conv_rhs => rw [polynomial_sum_of_coefficients b]
        simp only [b', map_sum, map_mul, map_pow, this, one_pow, mul_one]
      have e1 : τ b' = τ b := by simpa using e 1 (one_mem _)
      rw [← e1] at o
      rw [← e g a] at o'
      change theta_function_properties_trace_identities_and_valuation_bounds V (τ (T.ρ g b) - τ b)
      rw [← e1, ← e g a, ← map_sub]
      refine (boolean_component_weight _ fun d => by rw [map_sub, map_sub]; exact sub_mem (o' d) (o d)).2.1 (hom (T.indicator_nnreal_module_map_teichmuller b).natDegree b' ((symplectic_structure A).sum_mem fun j _ =>
        mul_mem (graded_map_coeff_in_subring t j) (pow_mem ((symplectic_structure A).smul_mem (vector_x _) _) _)) (fun s y => ?_) (boolean_component_weight _ o).1 (boolean_component_weight _ o').1)
      simp only [b', map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j q => ?_
      have := mul_reverses_order (graded_map_coeff_is_graded b j) (trace_power_mul_index (f := z) (j := 1) (fun s y => by simp [z, ev_smul_eq_mul_valuation_integral_closure_galois]) ((T.indicator_nnreal_module_map_teichmuller b).natDegree - j)) s y
      rwa [one_mul, Nat.add_sub_cancel' (Nat.le_of_lt_succ (Finset.mem_range.1 q))] at this
  refine A.inv_mem_iff.1 (m.stabilizer_implies_membership_in_A (x := x) l.op l.le (inv_mem a) fun f t => ?_)
  obtain ⟨n, q⟩ := h.power_times_element_in_B hp t
  have : τ (T.ρ g (p ^ n * f)) = τ (p ^ n * f) := eq ⟨_, (m.mem_B_iff_mem_Galois_and_integral.1 q).1⟩ (pair_relation_preserves_integrality _ q) (pair_relation_preserves_integrality _ (l.lift_matrix_invariance V a q))
  have := (ty.1 _).symm.trans ((congrArg constantCoeff this).trans (ty.1 _))
  rw [rho_ev_commute] at this
  simpa [hp.ne_zero] using this
omit h c u ty
theorem nondegenerate_implies_pure (property_N : matrix_quadratic_form_bounds.F.countable_subfield_galois_property_irreducible_component_dimension_3) : normal_subgroup_transfer_statement := fun _ _ _ _ _ _ _ hp _ h _ o le n k => k.elim (h.to_witness hp ⟨o, le, n⟩)
  fun ⟨_, _, _, c, r, u, ty, pair_relation_preserves_integrality⟩ => property_m_holds h c u ty property_N hp ⟨o, le, n⟩ r pair_relation_preserves_integrality

end almost_complex_lattice_automorphic.measurable_bounded_measurable_bounded_integrability
