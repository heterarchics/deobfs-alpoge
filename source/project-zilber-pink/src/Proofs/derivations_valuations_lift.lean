import Proofs.valuation_arithmetic_laws

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data Matrix MvPowerSeries IsLocalRing Finset
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext

theorem nonzero_derivation_exists {κ : Type} [Field κ] {p N : ℕ} [Fact p.Prime] [CharP κ p] {E : Subfield κ} (d : filtered_ring_structure_witt_verschiebung_filtration E ⊤ N) (h : ∀ y, y ^ p ∈ E)
    (n : ¬ ∀ y, y ∈ E) : ∃ δ : Derivation E κ κ, δ ≠ 0 := by
  obtain ⟨-, b, hb⟩ := d
  have : Module.Finite E κ := ⟨top_le_iff.1 (show ⊤ ≤ Submodule.span E (Set.range b) from fun y _ => hb y trivial) ▸
    Submodule.fg_span (Set.finite_range b)⟩
  by_contra! H
  have : Algebra.FormallyUnramified E κ := ⟨subsingleton_of_forall_eq 0 fun ω => (Module.forall_dual_apply_eq_zero_iff κ ω).1 fun f => by
    rw [show f = 0 from (KaehlerDifferential.linearMapEquivDerivation E κ).injective ((H _).trans (H _).symm)]; rfl⟩
  have := Algebra.FormallyUnramified.isSeparable E κ
  have : IsPurelyInseparable E κ := (isPurelyInseparable_iff_pow_mem E p).2 fun y => ⟨1, ⟨_, h y⟩, by rw [pow_one]; rfl⟩
  exact n fun y => (IsPurelyInseparable.surjective_algebraMap_of_isSeparable E κ y).elim fun a e => e ▸ a.2

theorem degree_multiplicative_composition {κ : Type} [Field κ] {φ φ' : κ →+* κ} {N N' : ℕ} (d : filtered_ring_structure_witt_verschiebung_filtration φ.fieldRange ⊤ N) (d' : filtered_ring_structure_witt_verschiebung_filtration φ'.fieldRange ⊤ N') :
    filtered_ring_structure_witt_verschiebung_filtration (φ * φ').fieldRange ⊤ (N * N') := by
  obtain ⟨⟨-, b, hb⟩, -, b', hb'⟩ := d, d'
  refine ⟨le_top, fun i => φ (b' (finProdFinEquiv.symm i).2) * b (finProdFinEquiv.symm i).1, fun y _ => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hb y trivial)
  refine sum_mem fun i _ => ?_
  obtain ⟨_, a, rfl⟩ := c i
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hb' a trivial)
  change φ _ * _ ∈ _
  rw [map_sum, sum_mul]
  refine sum_mem fun j _ => ?_
  obtain ⟨_, a, rfl⟩ := c j
  change φ (φ' a * _) * _ ∈ _
  rw [map_mul, mul_assoc]
  exact Submodule.smul_mem _ (⟨_, a, rfl⟩ : (φ * φ').fieldRange) (Submodule.subset_span ⟨finProdFinEquiv (i, j), by simp⟩)

theorem of_entries {n : ℕ} {V : ValuationSubring ℂ} {P : sq_matrix (n + 1) ℂ} (P0 : P.det ≠ 0) (u : V.valuation (P 0 0) = 1) {M : Fin n → sq_matrix (n + 1) ℂ}
    {l : Fin n → Fin (n + 1) → ℂ} (h : ∀ j, P * M j = diagonal (l j) * P) (h1 : ∀ j i, i ≠ j.succ → V.valuation (l j i) = 1)
    (h2 : ∀ j, V.valuation (l j j.succ) < 1) : V.valuation (∑ j, adjugate (M j) + vecMulVec (Pi.single 0 1) (P 0)).det = 1 := by
  have a : ∀ j, P * adjugate (M j) = diagonal (fun i => ∏ k ∈ univ.erase i, l j k) * P := fun j => by
    have := congrArg (fun A => P * adjugate A * P) (h j)
    simp only [adjugate_mul_distrib, adjugate_diagonal] at this
    rw [mul_assoc, mul_assoc, adjugate_mul, ← mul_assoc P (adjugate P), mul_adjugate, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul, mul_one, one_mul] at this
    exact smul_right_injective _ P0 this
  have b : P * (∑ j, adjugate (M j) + vecMulVec (Pi.single 0 1) (P 0)) = (∑ j, diagonal (fun i => ∏ k ∈ univ.erase i, l j k) +
      vecMulVec (P *ᵥ Pi.single 0 1) (Pi.single 0 1)) * P := by
    simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, a, mul_vecMulVec, vecMulVec_mul, single_one_vecMul]
    rfl
  replace b := congrArg det b
  rw [det_mul, det_mul, mul_comm, mul_left_inj' P0] at b
  have s : ∀ j i, i ≠ j.succ → V.valuation (∏ k ∈ univ.erase i, l j k) < 1 := fun j i e => by
    rw [← mul_prod_erase _ _ (mem_erase.2 ⟨e.symm, mem_univ _⟩)]
    exact small (h2 j) (prod_mem fun k a => (unit_mul_mem_iff.1 (h1 j k (mem_erase.1 a).1)).2.1)
  rw [b, det_of_lowerTriangular _ fun i j (e : i < j) => by
    simp [Matrix.sum_apply, vecMulVec_apply, e.ne, (Fin.pos_iff_ne_zero.1 ((Fin.zero_le i).trans_lt e))], map_prod]
  refine prod_eq_one fun i _ => ?_
  simp only [Matrix.add_apply, Matrix.sum_apply, diagonal_apply_eq, vecMulVec_apply, mulVec_single_one]
  refine i.cases (Z_satisfies_relation u ?_) fun i => Z_satisfies_relation (a := ∏ k ∈ univ.erase i.succ, l i k)
    ((map_prod _ _ _).trans (prod_eq_one fun k a => h1 i k (mem_erase.1 a).1)) ?_
  · simpa using V.valuation.map_sum_lt (s := univ) one_ne_zero fun j _ => s j 0 j.succ_ne_zero.symm
  · rw [Pi.single_eq_of_ne i.succ_ne_zero, mul_zero, add_zero, ← sum_erase_eq_sub (mem_univ i)]
    exact V.valuation.map_sum_lt one_ne_zero fun j a => s j _ fun e => (mem_erase.1 a).1 (Fin.succ_injective _ e).symm

theorem det_pgpg_one_minus_p_ring_hom {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (MvPowerSeries.map f F) = MvPowerSeries.map f (pderiv i F) := MvPowerSeries.ext fun μ => by simp [coeff_pderiv]
theorem mv_power_series_map_injective {σ : Type} (V : ValuationSubring ℂ) : Function.Injective (MvPowerSeries.map (σ := σ) V.subtype) :=
  fun _ _ e => MvPowerSeries.ext fun a => Subtype.ext (congrArg (coeff a) e)
theorem lift {σ B : Type} [CommRing B] {V : ValuationSubring ℂ} (f : B →+* MvPowerSeries σ ℂ) (h : ∀ b, lifting_data_pade_approximation_main V (f b)) :
    ∃ g : B →+* MvPowerSeries σ V, ∀ b, MvPowerSeries.map V.subtype (g b) = f b := by
  choose g e using fun b => integral_iff_mem_range_map.1 (h b)
  exact ⟨⟨⟨⟨g, mv_power_series_map_injective V (by simp only [e, map_one])⟩, fun a b => mv_power_series_map_injective V (by simp only [e, map_mul])⟩,
    mv_power_series_map_injective V (by simp only [e, map_zero]), fun a b => mv_power_series_map_injective V (by simp only [e, map_add])⟩, e⟩
theorem inv_sq (σ : Type) (V : ValuationSubring ℂ) : ∃ (L : Type) (_ : Field L) (η : MvPowerSeries σ V →+* L),
    (∀ F, η F = 0 ↔ theta_function_properties_trace_identities_and_valuation_bounds V (MvPowerSeries.map V.subtype F)) ∧ ∀ i F, η F = 0 → η (pderiv i F) = 0 := by
  have i := IsFractionRing.injective (MvPowerSeries σ (ResidueField V)) (FractionRing (MvPowerSeries σ (ResidueField V)))
  exact ⟨_, _, (algebraMap _ _).comp (MvPowerSeries.map (residue V)), fun F => (map_eq_zero_iff _ i).trans
    ((iff_of_eq (congrArg (· = 0) (residue_hom_computes_on_lifted_element F))).symm.trans (iff_exists_scaled ⟨_, F, rfl⟩).symm), fun j F z => (map_eq_zero_iff _ i).2
      ((det_pgpg_one_minus_p_ring_hom (residue V) j F).symm.trans ((congrArg (pderiv j) ((map_eq_zero_iff _ i).1 z)).trans (map_zero _)))⟩

variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p : ℕ} {c : m.κ →₀ ℕ} {I : separating_model_data m} {x : T.X} {τ : T.R →ₐ[algebraic_closure_Q_in_C] analytic_path_structure T ℂ}
theorem derivation_formula_via_partial_derivatives_derivations_and_valuations (G : hypothesis_structure_nonzero_weights m V p) (hc : c ∈ m.χ) (h : T.ev x (h_lift_zmod m c I) ≠ 0) (t : tau_condition m x I τ) (v : T.R →+ ℂ)
    (l : ∀ f g, v (f * g) = T.ev x f * v g + T.ev x g * v f) (z : ∀ a, v (algebraMap algebraic_closure_Q_in_C T.R a) = 0) (f : T.R) :
    v f = ∑ i, v (m.z (I i)) * constantCoeff (pderiv i (τ f)) := by
  obtain ⟨N, e⟩ := @And.left _ _ (mu_applied_to_base T m V p G c hc I ℂ) (Module.compHom ℂ (T.ev x : T.R →+* ℂ))
    (.mk' (fun f => v f - ∑ i, v (m.z (I i)) * constantCoeff (pderiv i (τ f))) fun a b => by
      simp only [map_add, mul_add, sum_add_distrib]; ring) (fun a b => by
      change _ - _ = T.ev x a * (_ - _) + T.ev x b * (_ - _)
      simp only [l, map_mul, map_add, Derivation.leibniz, smul_eq_mul, mul_add, sum_add_distrib, t.1, mul_left_comm (v _),
        ← Finset.mul_sum]; ring) (fun a => by simp [z, algebra_map_mv_power_series_eq_C]) (fun b => by
      simp only [AddMonoidHom.mk'_apply, t.2, pderiv_const_add_X, apply_ite constantCoeff, map_one, map_zero]; simp) f
  exact sub_eq_zero.1 ((mul_eq_zero.1 e).resolve_left ((map_pow (T.ev x) _ N).trans_ne (pow_ne_zero N h)))
theorem exp_formula_for_cube_neg_self (G : hypothesis_structure_nonzero_weights m V p) (hc : c ∈ m.χ) (h : T.ev x (h_lift_zmod m c I) ≠ 0) (t : tau_condition m x I τ) {f : T.R} (d : T.cyclic_vector_property_cartan_subalgebra_spectral 1 f) :
    T.ev x f = ∑ i, T.ev x (m.z (I i)) * constantCoeff (pderiv i (τ f)) := by
  simpa [graded_map_of_graded_component d, graded_map_of_graded_component (m.integer_matrix_one _)] using derivation_formula_via_partial_derivatives_derivations_and_valuations G hc h t (.mk' (fun f => T.ev x ((T.indicator_nnreal_module_map_teichmuller f).derivative.eval 1)) fun a b => by simp)
    (fun a b => by simp [graded_map_eval_one]; ring) (fun a => by simp) f

end almost_complex_lattice_automorphic.derivations_valuations_frobenius.P
