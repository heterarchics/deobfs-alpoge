import Proofs.saturation_subring
import Proofs.frobenius_valuation_index

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data IsLocalRing
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

section
variable {σ : Type} (V : ValuationSubring ℂ) {F G : MvPowerSeries σ ℂ}
def iterated_lift_data (σ : Type) : Subring (MvPowerSeries σ ℂ) := (map V.subtype).range
def residue_ring_hom_on_subring : iterated_lift_data V σ →+* MvPowerSeries σ (ResidueField V) := (map (residue V)).comp (RingEquiv.ofBijective (map V.subtype).rangeRestrict
  ⟨fun _ _ e => ext fun a => Subtype.ext (congrArg (coeff a) (congrArg Subtype.val e)), RingHom.rangeRestrict_surjective _⟩).symm.toRingHom
variable {V}
theorem integral_iff_mem_range_map : lifting_data_pade_approximation_main V F ↔ F ∈ iterated_lift_data V σ := ⟨fun h => ⟨fun a => ⟨_, h a⟩, rfl⟩, fun ⟨G, e⟩ a => e ▸ (coeff a G).2⟩
theorem residue_hom_computes_on_lifted_element (F : MvPowerSeries σ V) : residue_ring_hom_on_subring V ⟨map V.subtype F, F, rfl⟩ = map (residue V) F :=
  congrArg (map (residue V)) (RingEquiv.symm_apply_apply _ F)
theorem iff_exists_scaled (F : iterated_lift_data V σ) : theta_function_properties_trace_identities_and_valuation_bounds V F.1 ↔ residue_ring_hom_on_subring V F = 0 := by
  obtain ⟨_, F, rfl⟩ := F
  rw [residue_hom_computes_on_lifted_element, MvPowerSeries.ext_iff]
  exact forall_congr' fun a => (kernel_map_equality_iff (coeff a F)).symm
theorem valuation_subring_mul_closed (h : lifting_data_pade_approximation_main V F) (h' : lifting_data_pade_approximation_main V G) : lifting_data_pade_approximation_main V (F * G) := integral_iff_mem_range_map.2 (mul_mem (integral_iff_mem_range_map.1 h) (integral_iff_mem_range_map.1 h'))
theorem subst_preserves_integrality (h : lifting_data_pade_approximation_main V F) (h' : lifting_data_pade_approximation_main V G) : lifting_data_pade_approximation_main V (F - G) := fun a => sub_mem (h a) (h' a)
theorem constant_series_convergent {c : ℂ} (h : c ∈ V) : lifting_data_pade_approximation_main V (C c : MvPowerSeries σ ℂ) := integral_iff_mem_range_map.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem pred_of_strong (h : theta_function_properties_trace_identities_and_valuation_bounds V F) : lifting_data_pade_approximation_main V F := fun a => image_membership_equiv (h a)
theorem strong_pred_add (h : theta_function_properties_trace_identities_and_valuation_bounds V F) (h' : theta_function_properties_trace_identities_and_valuation_bounds V G) : theta_function_properties_trace_identities_and_valuation_bounds V (F + G) := fun a => V.valuation.map_add_lt (h a) (h' a)
theorem strong_pred_sub (h : theta_function_properties_trace_identities_and_valuation_bounds V F) (h' : theta_function_properties_trace_identities_and_valuation_bounds V G) : theta_function_properties_trace_identities_and_valuation_bounds V (F - G) := fun a => V.valuation.map_sub_lt (h a) (h' a)
theorem strong_pred_mul_iff (h : lifting_data_pade_approximation_main V F) (h' : lifting_data_pade_approximation_main V G) : theta_function_properties_trace_identities_and_valuation_bounds V (F * G) ↔ theta_function_properties_trace_identities_and_valuation_bounds V F ∨ theta_function_properties_trace_identities_and_valuation_bounds V G := by
  have := iff_exists_scaled ((⟨F, integral_iff_mem_range_map.1 h⟩ : iterated_lift_data V σ) * ⟨G, integral_iff_mem_range_map.1 h'⟩)
  rwa [map_mul, mul_eq_zero, ← iff_exists_scaled, ← iff_exists_scaled] at this
theorem strong_pred_mul_left (h : theta_function_properties_trace_identities_and_valuation_bounds V F) (h' : lifting_data_pade_approximation_main V G) : theta_function_properties_trace_identities_and_valuation_bounds V (F * G) := (strong_pred_mul_iff (pred_of_strong h) h').2 (.inl h)
theorem pred_subst {σ' : Type} {a : σ → MvPowerSeries σ' ℂ} (s : HasSubst a) (h : ∀ i, lifting_data_pade_approximation_main V (a i)) :
    (lifting_data_pade_approximation_main V F → lifting_data_pade_approximation_main V (subst a F)) ∧ (theta_function_properties_trace_identities_and_valuation_bounds V F → theta_function_properties_trace_identities_and_valuation_bounds V (subst a F)) := by
  have k : ∀ d : σ →₀ ℕ, lifting_data_pade_approximation_main V (d.prod fun s e => a s ^ e) := fun d => integral_iff_mem_range_map.2 (prod_mem fun i _ => pow_mem (integral_iff_mem_range_map.1 (h i)) _)
  refine ⟨fun f μ => ?_, fun f μ => ?_⟩ <;> rw [coeff_subst s]
  · exact finsum_induction (· ∈ V) (zero_mem _) (fun _ _ => add_mem) fun d => mul_mem (f d) (k d μ)
  · exact finsum_induction (V.valuation · < 1) (by simp) (fun _ _ => V.valuation.map_add_lt) fun d => small (f d) (k d μ)
end

variable {T : structure_equiv_lift} {m m' : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : separating_model_data m} {x : T.X}
theorem pderiv_const_add_X {σ R : Type} [CommRing R] [DecidableEq σ] (i b : σ) (a : R) :
    pderiv i (C a + X b : MvPowerSeries σ R) = if b = i then 1 else 0 := by
  obtain rfl | n := eq_or_ne b i
  · simp
  · first | simp [n, n.symm] | simp [n, pderiv_X_of_ne n] | simp [n, pderiv_X_of_ne n.symm]
theorem coprime_val_eq_one {L ι : Type} [Field L] {O : ValuationSubring L} {s : Finset ι} {a b : ι → L} (h : ∀ i, a i ∈ O ∧ b i ∈ O)
    (e : O.valuation (∑ i ∈ s, a i * b i) = 1) : ∃ i ∈ s, O.valuation (b i) = 1 := by_contra fun n =>
  (O.valuation.map_sum_lt one_ne_zero fun i k => mul_comm (b i) _ ▸ small (unit_p_adic_valuation_lt_one (h i).2 fun z => n ⟨i, k, z⟩) (h i).1).ne e
theorem p_adic_lift_bound (G : hypothesis_structure_nonzero_weights m V p) {L : Type} [Field L] (ψ : m.A V ⊤ →+* L) {O : ValuationSubring L} (h : ∀ a, ψ a ∈ O) :
    (∀ c ∈ m.χ, O.valuation (ψ ⟨_, m.aeval_monomial_in_V V c⟩) = 1 → ∃ I, O.valuation (ψ ⟨_, monomial_element_in_adic_topology G c I⟩) = 1) ∧
    ∀ i, m.integrality_expansion V → O.valuation (ψ (one_point_measure_def m V i)) = 1 → ∃ c ∈ m.χ, O.valuation (ψ ⟨_, m.aeval_monomial_in_V V c⟩) = 1 := by
  refine ⟨fun c hc e => ?_, fun i k e => ?_⟩
  · obtain ⟨K, π, s, -, g⟩ := G.2
    obtain ⟨N, a, q⟩ := g.gen.2 c hc
    obtain ⟨I, -, u⟩ := coprime_val_eq_one (s := .univ) (a := fun I => ψ ⟨_, m.integral_closure_K_le_top (a I).2⟩)
      (b := fun I => ψ ⟨_, mul_mem (m.z_in_A_V_K V (I 0)) (ideal_j_in_adic_topology G I)⟩) (fun _ => ⟨h _, h _⟩) (by
        simp only [← map_mul, ← map_sum]
        exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa using q.symm)))).trans
          (show O.valuation (ψ (⟨_, m.aeval_monomial_in_V V c⟩ ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))
    exact ⟨I, (congrArg O.valuation (map_mul ψ ⟨_, m.aeval_monomial_in_V V c⟩ ⟨_, mul_mem (m.z_in_A_V_K V (I 0)) (ideal_j_in_adic_topology G I)⟩)).trans (by
      rw [map_mul, e, u, mul_one])⟩
  · obtain ⟨N, a, q⟩ := k i
    exact coprime_val_eq_one (a := fun c => ψ (a c)) (fun _ => ⟨h _, h _⟩) (by
      simp only [← map_mul, ← map_sum]
      exact (congrArg _ (congrArg ψ (Subtype.ext (by simpa [one_point_measure_def] using q.symm)))).trans
        (show O.valuation (ψ (one_point_measure_def m V i ^ N)) = 1 by rw [map_pow, map_pow, e, one_pow]))

theorem kernel_nonzero (h : V.valuation (T.ev x (h_lift_zmod m c I)) = 1) : T.ev x (h_lift_zmod m c I) ≠ 0 ∧ h_lift_zmod m c I ≠ 0 :=
  ⟨(unit_mul_mem_iff.1 h).1, fun e => (unit_mul_mem_iff.1 h).1 (by rw [e, map_zero])⟩

theorem ev_coeff_compat (G : hypothesis_structure_nonzero_weights m V p) (hc : c ∈ m.χ) (h : T.ev x (h_lift_zmod m c I) ≠ 0) {Θ τ} (t : section_retraction_structure m V c I Θ) (k : tau_condition m x I τ) (f : T.R) (a) (h' g : T.R)
    (e : T.ι h' * coeff a (Θ (T.ι f)) = T.ι g) : T.ev x h' * coeff a (τ f) = T.ev x g := by
  obtain ⟨τ', k', q⟩ := t.ev x h
  rw [zmod_multiplication_identity G hc h τ τ' k.1 k'.1 fun b => (k.2 b).trans (k'.2 b).symm]
  exact q f a h' g e

theorem inj (ge : adjoin_closure_property) : good_point_characterization_derivations_valuations_frobenius := by
  intro T m V p G x
  refine ⟨fun h => ?_, fun I τ ⟨h, ⟨c, hc, u⟩, t⟩ => ?_⟩
  · obtain ⟨c, hc, u⟩ := h.2
    obtain ⟨I, u⟩ := (p_adic_lift_bound G ((T.ev x : T.R →+* ℂ).comp (m.A V ⊤).subtype) fun a => m.ev_preserves_valuation_on_integral_closure h.1 a a.2).1 c hc u
    obtain ⟨Θ, t⟩ := coefficient_true_branch T m V p G c hc I (kernel_nonzero u).2
    exact ⟨I, (t.ev x (kernel_nonzero u).1).imp fun τ a => ⟨h, ⟨c, hc, u⟩, a.1⟩⟩
  obtain ⟨Θ, θ⟩ := coefficient_true_branch T m V p G c hc I (kernel_nonzero u).2
  have pair_relation_preserves_integrality : ∀ a : m.A V ⊤, lifting_data_pade_approximation_main V (τ a.1) := fun a μ => by
    obtain ⟨N, g, e, b⟩ := θ.reg a μ
    have := congrArg V.valuation (ev_coeff_compat G hc (kernel_nonzero u).1 θ t _ _ _ _ e)
    rw [map_mul, map_pow, map_pow, u, one_pow, one_mul] at this
    exact (V.valuation_le_one_iff _).1 (this ▸ r_le_f_r (m.ev_preserves_valuation_on_integral_closure h.1 g (b a.2)))
  let ρ := (residue_ring_hom_on_subring V).comp (((τ : T.R →+* analytic_path_structure T ℂ).comp (m.A V ⊤).subtype).codRestrict _ fun a => integral_iff_mem_range_map.1 (pair_relation_preserves_integrality a))
  have e : ∀ a, theta_function_properties_trace_identities_and_valuation_bounds V (τ a.1) ↔ ρ a = 0 := fun a => iff_exists_scaled ⟨_, integral_iff_mem_range_map.1 (pair_relation_preserves_integrality a)⟩
  have sp : m.closure_transfer_across_spans V ⊤ ≤ RingHom.ker ρ := Ideal.span_le.2 fun a ⟨b, l, q⟩ => (e a).1 fun μ => by
    classical
    rw [q, AlgHom.commutes, algebra_map_mv_power_series_eq_C, coeff_C]
    split_ifs
    exacts [l, by simp]
  have i := IsFractionRing.injective (analytic_path_structure T (ResidueField V)) (FractionRing (analytic_path_structure T (ResidueField V)))
  refine fun a => ⟨pair_relation_preserves_integrality a, (e a).trans ⟨fun z => ge T m V p G _ ((algebraMap _ (FractionRing (analytic_path_structure T (ResidueField V)))).comp ρ)
    (one_point_measure_def m V ∘ I) I (fun _ => rfl)
    (fun a b => (congrArg _ (sp b)).trans (map_zero _)) (fun P q μ => ?_) a ((congrArg _ z).trans (map_zero _)), fun b => sp b⟩⟩
  obtain ⟨hp, K, π, s, -, g⟩ := G
  have := Fact.mk hp
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom hp g.div_p_in_V.1
  let χ := MvPolynomial.eval₂Hom ((C (σ := Fin (T.n + 1))).comp (ZMod.castHom dvd_rfl (ResidueField V))) fun b => ρ (one_point_measure_def m V (I b))
  have y : ∀ b, ρ (one_point_measure_def m V (I b)) = C (residue V ⟨_, h.1 (I b)⟩) + X b := fun b =>
    (congrArg (residue_ring_hom_on_subring V) (Subtype.ext ((t.2 b).trans (by simp)))).trans ((residue_hom_computes_on_lifted_element (C ⟨_, h.1 (I b)⟩ + X b)).trans (by simp))
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      have : χ (MvPolynomial.pderiv j (.X l)) = pderiv j (χ (.X l)) := by
        rw [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite χ, map_one, map_zero, MvPolynomial.eval₂Hom_X', y, pderiv_const_add_X]
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a, this]
  have := MvPolynomial.ext_iff.1 (prime_ideal_closed_under_pderiv_is_zero (RingHom.ker χ) ⟨RingHom.ker_ne_top χ, fun h => mul_eq_zero.1
    ((map_mul χ _ _).symm.trans h)⟩ (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun
      (f := χ.comp (MvPolynomial.map _)) (g := ρ.comp (MvPolynomial.aeval (one_point_measure_def m V ∘ I)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) (i (q.trans (map_zero _).symm)))) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this

theorem uniform_ratio_holds {κ : Type} [Field κ] {r : m.A V ⊤ →+* κ} (h : divisibility_structure r) (b : κ) : ∃ a a', r a' ≠ 0 ∧ b * r a' = r a := by
  obtain ⟨a, a', rfl⟩ := h.2 b
  by_cases z : r a' = 0
  · exact ⟨0, 1, by simp, by simp [z]⟩
  · exact ⟨a, a', z, div_mul_cancel₀ _ z⟩

theorem error_bound_for_injective_evaluation (G : hypothesis_structure_nonzero_weights m' V p) {s g Φ I' τ'} {τ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ} (b : rho_structure s g Φ) (t : ∀ f, constantCoeff (τ f) = T.ev x f)
    (k : bounded_spectrum_degree m' V (s • g • x) I' τ') (h : ∀ j, lifting_data_pade_approximation_main V (τ (Φ (m'.z j)))) (f : T.R) :
    (lifting_data_pade_approximation_main V (τ' f) → lifting_data_pade_approximation_main V (τ (Φ f))) ∧ (theta_function_properties_trace_identities_and_valuation_bounds V (τ' f) → theta_function_properties_trace_identities_and_valuation_bounds V (τ (Φ f))) := by
  obtain ⟨k, ⟨c, hc, u⟩, t'⟩ := k
  have e : ∀ f, constantCoeff (τ (Φ f)) = T.ev (s • g • x) f := fun f => (t _).trans (b x f)
  rw [show τ (Φ f) = _ from sub_2 T m' V p G c hc _ I' τ' (kernel_nonzero u).1 t' _ (τ.comp Φ) e f]
  exact pred_subst (hasSubst_of_constantCoeff_zero fun j => by simp [e]) fun j => subst_preserves_integrality (h _) (constant_series_convergent (k.1 _))

theorem swap_sum_components (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) : composition_compatibility := by
  intro T m m' V p κ κ' _ _ r r' G G' R R' m'' type_var _ r'' s g Φ φ x I τ Φ' φ' I' τ' b k c k' c' a''
  have ch := error_bound_for_injective_evaluation G' b k.2.2.1 k' fun j => (c (one_point_measure_def m' V j)).1
  have i := (nat_log_eval T m V p G x).2 I τ k
  have u := (ch _).1 (c' a'').1
  refine ⟨u, fun a b e => ?_⟩
  obtain ⟨a₁, b₁, z₁, e₁⟩ := uniform_ratio_holds R' (φ' (r'' a''))
  obtain ⟨a₂, d, z₂, e₂⟩ := uniform_ratio_holds R (φ (r' a₁))
  obtain ⟨b₂, d', z₃, e₃⟩ := uniform_ratio_holds R (φ (r' b₁))
  have s0 := (i (a₂ * b * d' - a * b₂ * d)).2.2 ((R.1 _).1 (by
    simp only [map_sub, map_mul, ← e₂, ← e₃, ← e₁, ← e, RingHom.comp_apply]; ring))
  refine ((strong_pred_mul_iff (i (b₂ * d)).1 (by rw [map_sub, map_mul]; exact subst_preserves_integrality (valuation_subring_mul_closed u (i b).1) (i a).1)).1 ?_).resolve_left
    fun z => mul_ne_zero (e₃ ▸ mul_ne_zero ((map_ne_zero φ).2 z₁) z₃) z₂ ((map_mul r _ _).symm.trans ((R.1 _).2 ((i _).2.1 z)))
  convert strong_pred_add (strong_pred_sub (strong_pred_add (strong_pred_mul_left ((ch _).2 ((c' a'').2 _ _ e₁)) (i (d * d' * b)).1) (strong_pred_mul_left ((c a₁).2 _ _ e₂) (i (d' * b)).1))
    (strong_pred_mul_left ((c b₁).2 _ _ e₃) (valuation_subring_mul_closed u (i (d * b)).1))) s0 using 1
  simp only [map_sub, map_mul, Subring.coe_mul, AddSubgroupClass.coe_sub, AlgEquiv.trans_apply]
  ring

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
