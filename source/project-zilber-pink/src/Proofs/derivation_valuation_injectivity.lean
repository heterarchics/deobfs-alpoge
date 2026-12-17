import Proofs.valuation_subring_extension
import Proofs.valuation_power_series_residue

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
open MvPowerSeries almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift.main_structure_graded_algebra_evaluation_complex almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.cell_lifting_data.T
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {A : Subgroup T.G} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}

theorem main_injectivity_result (inj : good_point_characterization_derivations_valuations_frobenius) : existence_of_special_element_valuation_frobenius_approximation := by
  intro T m V p G x I τ c
  haveI := NoZeroDivisors.to_isDomain (analytic_path_structure T (IsLocalRing.ResidueField V))
  let r := (truncated_composition_in_kernel V _).comp (τ.toRingHom.restrict ((power_series_subring_of_valuation V _).comap τ.toRingHom) (power_series_subring_of_valuation V _) fun _ h => h)
  haveI := RingHom.ker_isPrime r
  obtain ⟨w, h⟩ := valuation_subring_from_prime_ideal_valuation_galois_descent (f := T.ι.comp (Subring.subtype _)) (local_inclusion_map_is_injective_graded_algebra_evaluation_complex.comp Subtype.val_injective) (RingHom.ker r)
  have k : ∀ f, lifting_data_pade_approximation_main V (τ f) → T.ι f ∈ w ∧ (w.valuation (T.ι f) < 1 ↔ theta_function_properties_trace_identities_and_valuation_bounds V (τ f)) := fun f a =>
    (h ⟨f, mem_power_series_subring_iff.2 a⟩).imp_right fun e => e.trans (reduction_eq_zero_iff _)
  exact ⟨w, fun a => have := (inj T m V p G x).2 I τ c a; (k _ this.1).imp_right fun e => e.trans this.2, k⟩
section
variable {R B L : Type} [CommRing R] [CommRing B] [CommRing L] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
include h
theorem derivation_power_membership (W : Subring L) (φ : B →+* L) (k : ∀ b, φ b ∈ W) (δ : B →+ L) (l : ∀ x y, δ (x * y) - (φ x * δ y + φ y * δ x) ∈ W)
    (z : ∀ x, δ (f x) ∈ W) (b : B) : ∃ N : ℕ, φ (f s ^ N) * δ b ∈ W := by
  let := Module.compHom (L ⧸ (1 : Submodule W L)) (φ.codRestrict W k)
  have e : ∀ y : L, y ∈ (1 : Submodule W L) ↔ y ∈ W := fun y => Submodule.mem_one.trans ⟨fun ⟨t, q⟩ => q ▸ t.2, fun q => ⟨⟨y, q⟩, rfl⟩⟩
  exact (div_p_in_V f _ (etale_composition_from_away_map h).formallyUnramified ((1 : Submodule W L).mkQ.toAddMonoidHom.comp δ)
    (fun x y => (Submodule.Quotient.eq _).2 ((e _).2 (l x y))) (fun x => (Submodule.Quotient.mk_eq_zero _).2 ((e _).2 (z x))) b).imp
    fun N q => (e _).1 ((Submodule.Quotient.mk_eq_zero _).1 q)
theorem ring_hom_agreement_mod_ideal [IsDomain L] {𝔪 : Ideal L} (n : 𝔪 ≠ ⊤) {a b : B →+* L} (e : ∀ y, a (f y) = b (f y)) (u1 : IsUnit (a (f s)))
    (d : ∀ y, a y - b y ∈ 𝔪) : a = b := by
  have double_submodule_via_product : IsUnit (b (f s)) := e s ▸ u1
  have := injectivity_via_ideal_separation (etale_composition_from_away_map h) _ n (IsLocalization.Away.lift (f s) u1) (IsLocalization.Away.lift (f s) double_submodule_via_product) (by
      rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext e) fun y => Ideal.Quotient.eq.1 (RingHom.congr_fun (IsLocalization.ringHom_ext
        (j := (Ideal.Quotient.mk _).comp _) (k := (Ideal.Quotient.mk _).comp _) (.powers (f s)) (by
      rw [RingHom.comp_assoc, RingHom.comp_assoc, IsLocalization.Away.lift_comp, IsLocalization.Away.lift_comp]
      exact RingHom.ext fun y => Ideal.Quotient.eq.2 (d y))) y)
  rw [← IsLocalization.Away.lift_comp (S := Localization.Away (f s)) (f s) u1, this, IsLocalization.Away.lift_comp]
end
theorem power_series_coeff_in_valuation {R B σ : Type} [CommRing R] [CommRing B] {f : R →+* B} {s : R} (h : (Localization.awayMap f s).Etale)
    (τ : B →+* MvPowerSeries σ ℂ) (k : ∀ b, constantCoeff (τ b) ∈ V) (u : V.valuation (constantCoeff (τ (f s))) = 1)
    (z : ∀ a, lifting_data_pade_approximation_main V (τ (f a))) (b : B) (μ : σ →₀ ℕ) : coeff μ (τ b) ∈ V := by
  induction μ using WellFoundedLT.induction generalizing b with
  | ind μ ih =>
    obtain rfl | mu_is_nonzero := eq_or_ne μ 0
    · exact k b
    obtain ⟨N, q⟩ := derivation_power_membership h V.toSubring (constantCoeff.comp τ) k (.mk' (fun f => coeff μ (τ f)) fun f g => by rw [map_add, map_add])
      (fun f g => by
        have := sandwich_mul_distrib V.toSubring.toAddSubgroup (τ f) (τ g) mu_is_nonzero fun a s b t => V.toSubring.mul_mem (ih a s f) (ih b t g)
        rwa [← map_mul, sub_sub] at this) (fun a => z a μ) b
    rw [map_pow] at q
    replace q : constantCoeff (τ (f s)) ^ N * coeff μ (τ b) ∈ V := q
    rwa [← V.valuation_le_one_iff, map_mul, map_pow, u, one_pow, one_mul, V.valuation_le_one_iff] at q
theorem increment_as_rel {R : Type} [CommRing R] {S S' : Subring R} (l : S ≤ S') (a : S) : (Subring.inclusion l a).1 = a.1 := rfl
theorem valuation_of_tau_image (inj : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (e : m.frame_structure_pade_approximation_main V A) (c : bounded_spectrum_degree m V x I τ) {f : T.R} (r : f ∈ m.B V A) : lifting_data_pade_approximation_main V (τ f) := by
  obtain ⟨l, e⟩ := e
  obtain ⟨d, k, u⟩ := c.1.2
  obtain ⟨θ, q⟩ : ∃ θ : m.B V A →+* analytic_path_structure T ℂ, ∀ b, θ b = τ b.1 := ⟨τ.toRingHom.comp (m.B V A).subtype, fun _ => rfl⟩
  have := power_series_coeff_in_valuation (e d k ⟨_, m.aeval_monomial_in_V V d⟩ rfl).1 θ (fun b => by rw [q, c.2.2.1]; exact ev_maps_into_valuation c.1.1 b.2)
    (by rw [q, c.2.2.1, increment_as_rel]; exact u) (fun a => by rw [q, increment_as_rel]; exact ((inj T m V p G x).2 I τ c a).1) ⟨f, r⟩
  rwa [q] at this
theorem secondary_main_result_valuation_bound_substitution (inj : good_point_characterization_derivations_valuations_frobenius) : subgroup_homomorphism_uniqueness := by
  refine fun T m V p G A _ _ e => ⟨fun x I τ c f r => valuation_of_tau_image inj G e c r, ?_⟩
  rintro L _ _ 𝔪 a b n h ⟨c, k, u⟩ d
  obtain ⟨l, e⟩ := e
  exact ring_hom_agreement_mod_ideal (e c k ⟨_, m.aeval_monomial_in_V V c⟩ rfl).1 n (fun y => h _ (by rw [increment_as_rel]; exact y.2)) (u _ (increment_as_rel l _)) d
def p_is_unit (A : Subgroup T.G) : Subring (T.G → T.R) where
  carrier := {φ | ∃ (ι : Type) (_ : Fintype ι) (d : ι → ℕ) (a b : ι → T.R), (∀ i, a i ∈ T.span_implies A ∧ b i ∈ T.span_implies A ∧ T.cyclic_vector_property_cartan_subalgebra_spectral (d i) (a i)) ∧
    ∀ γ, ∑ i, a i * T.ρ γ (b i) = φ γ}
  mul_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι × ι', inferInstance, fun i => d i.1 + d' i.2,
    fun i => a i.1 * a' i.2, fun i => b i.1 * b' i.2, fun i => ⟨(symplectic_structure A).mul_mem (h _).1 (h' _).1, (symplectic_structure A).mul_mem (h _).2.1 (h' _).2.1,
      mul_reverses_order (h _).2.2 (h' _).2.2⟩, fun γ => by
      rw [Pi.mul_apply, ← e, ← e', Finset.sum_mul_sum, Fintype.sum_prod_type]
      simp only [map_mul, mul_mul_mul_comm]⟩
  one_mem' := ⟨Unit, inferInstance, 0, 1, 1, fun _ => ⟨(symplectic_structure A).one_mem, (symplectic_structure A).one_mem, fun _ _ => by simp⟩, by simp⟩
  add_mem' := fun ⟨ι, _, d, a, b, h, e⟩ ⟨ι', _, d', a', b', h', e'⟩ => ⟨ι ⊕ ι', inferInstance, Sum.elim d d', Sum.elim a a',
    Sum.elim b b', Sum.forall.2 ⟨h, h'⟩, fun γ => by simp [e, e']⟩
  zero_mem' := ⟨Empty, inferInstance, 0, 0, 0, (·.elim), by simp⟩
  neg_mem' := fun ⟨ι, _, d, a, b, h, e⟩ => ⟨ι, inferInstance, d, a, -b, fun i => ⟨(h i).1, (symplectic_structure A).neg_mem (h i).2.1, (h i).2.2⟩,
    fun γ => by simp [← e]⟩
theorem exists_galois_intermediate_field : group_ring_decomposition := by
  intro T m A l c k
  replace l := tower_10_pow_100 l
  have c1 : ∀ a ∈ T.span_implies A, (fun _ => a) ∈ p_is_unit A := fun a h => ⟨Fin ((T.indicator_nnreal_module_map_teichmuller a).natDegree + 1), inferInstance, (·.1), ((T.indicator_nnreal_module_map_teichmuller a).coeff ·.1),
    1, fun i => ⟨graded_map_coeff_in_subring h _, (symplectic_structure A).one_mem, graded_map_coeff_is_graded _ _⟩, fun γ => by
      simp only [Pi.one_apply, map_one, mul_one]; rw [Fin.sum_univ_eq_sum_range, ← eq_sum_co]⟩
  have c2 : ∀ b ∈ T.span_implies A, (T.ρ · b) ∈ p_is_unit A := fun b h =>
    ⟨Unit, inferInstance, 0, 1, fun _ => b, fun _ => ⟨(symplectic_structure A).one_mem, h, fun _ _ => by simp⟩, by simp⟩
  have key : ∀ g : m.Γ, ∃ t ∈ p_is_unit A, ∃ N : ℕ, t 1 = m.monomial_two_var c ^ N ∧ (g.1 ∉ A → t g = 0) := fun g => by
    by_cases n : g.1 ∈ A
    · exact ⟨1, one_mem _, 0, by simp, fun h => absurd n h⟩
    let J : Ideal (m.B ⊤ A) := ⟨⟨⟨{b | ∃ t ∈ p_is_unit A, t 1 = b.1 ∧ t g = 0}, fun ⟨t, a, b, c⟩ ⟨t', a', b', c'⟩ =>
      ⟨t + t', add_mem a a', by simp [b, b'], by simp [c, c']⟩⟩, 0, zero_mem _, rfl, rfl⟩, fun y _ ⟨t, a, b, c⟩ =>
      ⟨_, mul_mem (c1 _ (m.mem_B_iff_mem_Galois_and_integral.1 y.2).1) a, by simp [b], by simp [c]⟩⟩
    obtain ⟨N, t, a, b, d⟩ : ⟨_, m.integral_closure_top_le_B l.le (m.aeval_monomial_in_V ⊤ c)⟩ ∈ J.radical := by
      rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.2 fun {q} ⟨i, _⟩ => ?_
      obtain ⟨w, u⟩ := valuation_subring_exists_for_prime q
      obtain ⟨Q, _, j⟩ := sequence_term T.ι w fun f => m.valuation_ring_preserves_integrality_valuation_integral_closure_galois T.ι w (fun a b => (u ⟨a, m.integral_closure_top_le_B l.le b⟩).1) (m.all_elements_integral f)
      refine (u _).2.1 ((j _).1 (l.of_card_le_r g.2 n k Q fun b r => (j _).2 ((u ((⟨_, l.lift_matrix_invariance ⊤ g.2 (valuation_top_membership r)⟩ : m.B ⊤ A) - ⟨b, valuation_top_membership r⟩)).2.2 (i
        ⟨_, sub_mem (c1 _ (m.mem_B_iff_mem_Galois_and_integral.1 (l.lift_matrix_invariance ⊤ g.2 (valuation_top_membership r))).1) (c2 b r), by simp, by simp⟩))))
    exact ⟨t, a, N, b, fun _ => d⟩
  choose t t0 N t1 t2 using key
  haveI := m.quotient_Galois_finite l.op
  haveI := Fintype.ofFinite (m.quotient_Galois_by_subgroup A)
  have inv : ∀ s ∈ p_is_unit A, ∀ γ, ∀ a ∈ A, s (γ * a) = s γ := fun s ⟨_, _, _, _, _, h, e⟩ γ a r => by
    rw [← e, ← e]; exact Finset.sum_congr rfl fun i _ => by rw [rho_mul_graded_algebra_evaluation_complex, (h i).2.1 a r]
  obtain ⟨ι, _, d, a, b, h, e⟩ := prod_mem (t := Finset.univ) fun (q : m.quotient_Galois_by_subgroup A) _ => t0 q.out
  let E := (Fintype.equivFin ι).symm
  refine ⟨∑ q : m.quotient_Galois_by_subgroup A, N q.out, _, d ∘ E, a ∘ E, b ∘ E, fun i => h _, fun γ r => (E.sum_comp fun i => a i * T.ρ γ (b i)).trans ?_⟩
  rw [e, Finset.prod_apply]
  split_ifs with s
  · rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun q _ => by rw [← t1, ← inv _ (t0 _) 1 γ s, one_mul]
  · obtain ⟨y, q⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) ⟨γ, r⟩
    refine Finset.prod_eq_zero (Finset.mem_univ ((⟨γ, r⟩ : m.Γ) : m.quotient_Galois_by_subgroup A)) ?_
    rw [q, ← inv _ (t0 _) γ y.1.1 y.2]
    exact t2 _ fun z => s ((A.mul_mem_cancel_right y.2).1 z)

end almost_complex_lattice_automorphic.valuation_frobenius_approximation.P
