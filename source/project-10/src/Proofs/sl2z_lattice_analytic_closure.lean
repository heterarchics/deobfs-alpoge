module
public import Proofs.cusp_form_integral_decay
public import Proofs.lattice_countability
public import Proofs.cusp_form_zero_countable
public import Proofs.modular_fundamental_domain
public import Proofs.ultrafilter_modular_tendsto
public import Proofs.iterate_polynomial_bounds

@[expose] public section

namespace valuation_height_bounds_4

open diophantine_approximation_height_bounds Real MeasureTheory UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm ENNReal

private lemma sl2z_action_continuous_valuation_height_bounds_5_2 (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

private lemma lattice_coset_countable (L : PeriodPair) (x : ℂ) :
    {w : ℂ | x - w ∈ L.lattice}.Countable := by
  refine Set.Countable.mono ?_ ((lattice_countable_valuation_height_bounds_5_4 L).image fun l => x - l)
  intro w hw
  exact ⟨x - w, hw, by ring⟩

theorem analytic_properties_implies_countable_closure : hypothesis_a_implies_countable_closure := by
  intro hE M f a c L hM hc ha hf hP
  have : NeZero M := ⟨by omega⟩
  obtain ⟨-, homogeneous_poly_deriv_at_zero, -, hlim⟩ := hE M f a hM hf
  have hΦ : ∀ τ : ℍ, HasDerivAt (fun z : ℂ => period_function a (ofComplex z))
      (2 * π * Complex.I * (f : ℍ → ℂ) τ) τ := by
    intro τ
    simpa using homogeneous_poly_deriv_at_zero 1 τ
  have hcont : Continuous (period_function a) := holomorphic_implies_continuous_valuation_height_bounds_5 hΦ
  choose l hl using hlim
  have morphism_evaluation_at_points : {τ : ℍ | f τ = 0}.Countable := cusp_form_zero_set_countable_valuation_height_bounds_5_2 f a hf ha
  have : Fintype (SL(2, ℤ) ⧸ Gamma0 M) := Subgroup.fintypeQuotientOfFiniteIndex
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
  refine ⟨(⋃ q : SL(2, ℤ) ⧸ Gamma0 M, {w | (c : ℂ) * l (q.out⁻¹) - w ∈ L.lattice}) ∪
    ⋃ z ∈ {τ : ℍ | f τ = 0}, {w | (c : ℂ) * period_function a z - w ∈ L.lattice}, ?_, ?_⟩
  · exact (Set.countable_iUnion fun q => lattice_coset_countable L _).union
      (morphism_evaluation_at_points.biUnion fun z _ => lattice_coset_countable L _)
  intro k w hw
  by_contra hcon
  obtain ⟨U, hSU, h_u_first⟩ := mem_closure_iff_ultrafilter.1 hw
  have hxw : Tendsto (fun x : ℂ => x) (U : Filter ℂ) (𝓝 w) := tendsto_id'.2 h_u_first
  have hwit : ∀ x ∈ {w | distinct_orbit_condition M a c L k w}, ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ),
      (∀ i, ρ i ∈ ModularGroup.fd) ∧ (∀ i, (c : ℂ) * period_function a ((q i).out⁻¹ • ρ i) - x ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j :=
    fun x hx => modular_fundamental_domain_existence hP hx
  choose! q ρ wit_remaining h_rho h_galois_injective using hwit
  have hq : ∀ i, ∃ q₀, ∀ᶠ x in (U : Filter ℂ), q x i = q₀ := by
    intro i
    obtain ⟨q₀, hq₀⟩ := (U.map fun x => q x i).eq_pure_of_finite
    refine ⟨q₀, ?_⟩
    have hmem : ({q₀} : Set _) ∈ U.map fun x => q x i := by
      rw [hq₀]
      exact Ultrafilter.mem_pure.2 rfl
    exact Ultrafilter.mem_map.1 hmem
  choose q₀ hq₀ using hq
  have cone_satisfaction : ∀ᶠ x in (U : Filter ℂ), x ∈ {w | distinct_orbit_condition M a c L k w} ∧ ∀ i, q x i = q₀ i :=
    (show ∀ᶠ x in (U : Filter ℂ), x ∈ {w | distinct_orbit_condition M a c L k w} from hSU).and
      (Filter.eventually_all.2 hq₀)
  have h_tendsto_exists : ∀ i, ∃ τ₀ : ℍ, Tendsto (fun x => ρ x i) (U : Filter ℂ) (𝓝 τ₀) := by
    intro i
    rcases ultrafilter_modular_tendsto U (ρ := fun x => ρ x i)
        (cone_satisfaction.mono fun x hx => wit_remaining x hx.1 i) with h | h
    · exact h
    · exfalso
      have h1 : Tendsto (fun x => (c : ℂ) * period_function a ((q₀ i).out⁻¹ • ρ x i) - x) (U : Filter ℂ)
          (𝓝 ((c : ℂ) * l (q₀ i).out⁻¹ - w)) :=
        (((hl _).comp h).const_mul _).sub hxw
      have h2 : (c : ℂ) * l (q₀ i).out⁻¹ - w ∈ (L.lattice : Set ℂ) :=
        L.isClosed_lattice.mem_of_tendsto h1 (cone_satisfaction.mono fun x hx => by
          simpa [hx.2 i] using h_rho x hx.1 i)
      exact hcon (Or.inl (Or.inl (Set.mem_iUnion.2 ⟨q₀ i, h2⟩)))
  choose τ₀ h_tau0_nonneg using h_tendsto_exists
  have h_tendsto_scalar : ∀ i, Tendsto (fun x => (q x i).out⁻¹ • ρ x i) (U : Filter ℂ)
      (𝓝 ((q₀ i).out⁻¹ • τ₀ i)) := by
    intro i
    refine ((sl2z_action_continuous_valuation_height_bounds_5_2 _).continuousAt.tendsto.comp (h_tau0_nonneg i)).congr' ?_
    exact cone_satisfaction.mono fun x hx => by simp [hx.2 i]
  have last_component : ∀ i, (c : ℂ) * period_function a ((q₀ i).out⁻¹ • τ₀ i) - w ∈ L.lattice := by
    intro i
    exact L.isClosed_lattice.mem_of_tendsto
      ((((hcont.tendsto _).comp (h_tendsto_scalar i)).const_mul (c : ℂ)).sub hxw)
      (cone_satisfaction.mono fun x hx => h_rho x hx.1 i)
  refine hcon (Or.inr ⟨fun i => (q₀ i).out⁻¹ • τ₀ i, last_component, ?_⟩)
  intro i j γ hγ gamma_entry_decomp
  by_cases hz : f ((q₀ j).out⁻¹ • τ₀ j) = 0
  · exact (hcon (Or.inl (Or.inr (Set.mem_biUnion (show _ ∈ {τ : ℍ | f τ = 0} from hz)
      (show w ∈ {w | (c : ℂ) * period_function a _ - w ∈ L.lattice} from last_component j))))).elim
  obtain ⟨V, hV, hinj⟩ := nonvanishing_derivative_locally_injective hΦ
    (τ₀ := (q₀ j).out⁻¹ • τ₀ j)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))
      Complex.I_ne_zero) hz)
  have tendsto_scaled_rho : Tendsto (fun x => γ • ((q x i).out⁻¹ • ρ x i)) (U : Filter ℂ)
      (𝓝 ((q₀ j).out⁻¹ • τ₀ j)) := by
    have scalar_action_eq : γ • ((q₀ i).out⁻¹ • τ₀ i) = (q₀ j).out⁻¹ • τ₀ j := gamma_entry_decomp
    have := (sl2z_action_continuous_valuation_height_bounds_5_2 γ).continuousAt.tendsto.comp (h_tendsto_scalar i)
    rw [scalar_action_eq] at this
    exact this
  have hd : ∀ᶠ x in (U : Filter ℂ), (c : ℂ) * period_function a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * period_function a ((q x j).out⁻¹ • ρ x j) ∈ L.lattice := cone_satisfaction.mono fun x hx => by
    have h1 := hP γ hγ ((q x i).out⁻¹ • ρ x i)
    have h2 := h_rho x hx.1 i
    have h3 := h_rho x hx.1 j
    have := L.lattice.sub_mem (L.lattice.add_mem h1 h2) h3
    convert this using 1
    ring
  have h_tendsto_3 : Tendsto (fun x => (c : ℂ) * period_function a (γ • ((q x i).out⁻¹ • ρ x i)) -
      (c : ℂ) * period_function a ((q x j).out⁻¹ • ρ x j)) (U : Filter ℂ) (𝓝 0) := by
    have := (((hcont.tendsto _).comp tendsto_scaled_rho).const_mul (c : ℂ)).sub
      (((hcont.tendsto _).comp (h_tendsto_scalar j)).const_mul (c : ℂ))
    simpa using this
  have h0 := lattice_points_tending_to_zero_are_eventually_zero L hd h_tendsto_3
  obtain ⟨x, hx, h0x, v_continuous_on, h_pullback_ideal⟩ := (cone_satisfaction.and (h0.and ((tendsto_scaled_rho.eventually_mem hV).and ((h_tendsto_scalar j).eventually_mem hV)))).exists
  have heq : γ • ((q x i).out⁻¹ • ρ x i) = (q x j).out⁻¹ • ρ x j :=
    hinj v_continuous_on h_pullback_ideal (mul_left_cancel₀ hc0 (sub_eq_zero.1 h0x))
  exact h_galois_injective x hx.1 i j γ hγ heq

end valuation_height_bounds_4
