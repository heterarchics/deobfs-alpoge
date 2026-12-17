import Proofs.valuation_ring_properties_2

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.valuation_integral_closure_convergence
open MvPowerSeries IsLocalRing almost_complex_lattice_automorphic.arithmetic_galois_representation_data almost_complex_lattice_automorphic.derivations_valuations_frobenius almost_complex_lattice_automorphic.derivations_valuations_frobenius.P almost_complex_lattice_automorphic.valuation_frobenius_approximation
open almost_complex_lattice_automorphic.arithmetic_galois_representation_data.structure_equiv_lift hiding X ext
open complex_matrix_G (integral_inverse_pair)

theorem det_pgpg_one_minus_p_ring_hom {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (i : σ) (F : MvPowerSeries σ R) :
    pderiv i (map f F) = map f (pderiv i F) := MvPowerSeries.ext fun a => by simp [coeff_pderiv]
theorem coeff_divisible_by_prime {σ k : Type} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p] (c : σ → k) (P : MvPolynomial σ ℤ)
    (h : MvPolynomial.aeval (fun b => (C (c b) + X b : MvPowerSeries σ k)) P = 0) (μ : σ →₀ ℕ) : (p : ℤ) ∣ P.coeff μ := by
  classical
  have := Fact.mk hp
  have := NoZeroDivisors.to_isDomain (MvPowerSeries σ k)
  let χ := MvPolynomial.eval₂Hom ((C (σ := σ)).comp (ZMod.castHom (dvd_refl p) k)) fun b => C (c b) + X b
  have d : ∀ j Q, χ (MvPolynomial.pderiv j Q) = pderiv j (χ Q) := fun j Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simp [χ]
    | add P Q a b => simp only [map_add, a, b]
    | mul_X P l a =>
      simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, a]
      congr 2
      by_cases e : l = j <;> simp [χ, e]
  have := MvPolynomial.ext_iff.1 (prime_ideal_closed_under_pderiv_is_zero (RingHom.ker χ) (RingHom.ker_isPrime χ) (fun j Q b => by
    rw [RingHom.mem_ker, d, b, map_zero]) (P.map (Int.castRingHom _)) (.trans (RingHom.congr_fun (f := χ.comp (MvPolynomial.map _))
      (g := (MvPolynomial.aeval fun b => (C (c b) + X b : MvPowerSeries σ k)).toRingHom)
        (MvPolynomial.ringHom_ext (by simp) (by simp [χ])) P) h)) μ
  replace this := this.trans (show _ = 0 by simp)
  rwa [MvPolynomial.coeff_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
variable {T : structure_equiv_lift} {m : T.main_structure_graded_algebra_evaluation_complex} {V : ValuationSubring ℂ} {p j : ℕ} {f : T.R} {w w' : ValuationSubring T.Ω} {A : Subgroup T.G} {g γ : T.G}
  {s s' : ℂˣ} {Φ Φ' : fixed_weight_structure T} {x : T.X} {I : separating_model_data m} {τ : root_system_parameters T}
theorem map_subtype_zero_iff {σ : Type} (F : MvPowerSeries σ V) : theta_function_properties_trace_identities_and_valuation_bounds V (map V.subtype F) ↔ map (residue V) F = 0 :=
  (iff_exists_scaled ⟨_, F, rfl⟩).trans (by rw [residue_hom_computes_on_lifted_element])
theorem pderiv_preserves_convergence {σ : Type} {F : MvPowerSeries σ ℂ} (h : lifting_data_pade_approximation_main V F) (i : σ) : lifting_data_pade_approximation_main V (pderiv i F) := fun a => by
  rw [coeff_pderiv]; exact mul_mem (h _) (add_mem (natCast_mem _ _) (one_mem _))
theorem zero_is_algebraic_bounded {σ : Type} : theta_function_properties_trace_identities_and_valuation_bounds V (0 : MvPowerSeries σ ℂ) := fun a => by simp
theorem constant_series_small_valuation {σ : Type} {c : ℂ} (h : V.valuation c < 1) : theta_function_properties_trace_identities_and_valuation_bounds V (C c : MvPowerSeries σ ℂ) := fun a => by
  classical
  rw [coeff_C]; split_ifs; exacts [h, by simp]
variable (V) in
def integral_power_series_subring (σ : Type) : Subring (MvPowerSeries σ ℂ) where
  carrier := {F | lifting_data_pade_approximation_main V F ∧ ∀ b, theta_function_properties_trace_identities_and_valuation_bounds V (pderiv b F)}
  mul_mem' a b := ⟨valuation_subring_mul_closed a.1 b.1, fun i => by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact strong_pred_add (by rw [mul_comm]; exact strong_pred_mul_left (b.2 i) a.1) (by rw [mul_comm]; exact strong_pred_mul_left (a.2 i) b.1)⟩
  one_mem' := ⟨integral_iff_mem_range_map.2 (one_mem _), fun i => by simpa using zero_is_algebraic_bounded⟩
  add_mem' a b := ⟨fun i => add_mem (a.1 i) (b.1 i), fun i => by rw [map_add]; exact strong_pred_add (a.2 i) (b.2 i)⟩
  zero_mem' := ⟨integral_iff_mem_range_map.2 (zero_mem _), fun i => by simpa using zero_is_algebraic_bounded⟩
  neg_mem' a := ⟨fun i => neg_mem (a.1 i), fun i => by simpa using strong_pred_sub zero_is_algebraic_bounded (a.2 i)⟩
theorem constant_in_integral_subring {σ : Type} {c : ℂ} (h : c ∈ V) : C c ∈ integral_power_series_subring V σ := ⟨constant_series_convergent h, fun i => by simpa using zero_is_algebraic_bounded⟩
theorem integral_implies_in_subring {σ : Type} {F : MvPowerSeries σ ℂ} (h : theta_function_properties_trace_identities_and_valuation_bounds V F) : F ∈ integral_power_series_subring V σ := ⟨pred_of_strong h, fun i a => by
  rw [coeff_pderiv]; exact small (h _) (add_mem (natCast_mem _ _) (one_mem _))⟩
theorem power_is_integral {σ : Type} {F : MvPowerSeries σ ℂ} (l : V.valuation p < 1) (h : lifting_data_pade_approximation_main V F) : F ^ p ∈ integral_power_series_subring V σ :=
  ⟨integral_iff_mem_range_map.2 (pow_mem (integral_iff_mem_range_map.1 h) p), fun i => by
    rw [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, ← map_natCast C]
    exact strong_pred_mul_left (constant_series_small_valuation l) (valuation_subring_mul_closed (integral_iff_mem_range_map.2 (pow_mem (integral_iff_mem_range_map.1 h) _)) (pderiv_preserves_convergence h i))⟩
theorem valuation_lt_one_valuation_integral_closure_convergence (G : hypothesis_structure_nonzero_weights m V p) : V.valuation p < 1 := G.2.elim fun _ ⟨_, _, h⟩ => h.2.div_p_in_V.1
theorem ev_z_eval_one (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) : V.valuation (T.ev x (m.z (I 0))) = 1 := by
  obtain ⟨a, -, u⟩ := c.2.1
  have e := m.ev_preserves_valuation_on_integral_closure (K := ⊤) c.1.1
  simp only [h_lift_zmod, map_mul (T.ev x)] at u
  exact (additive_weight_support_and_adic_conditions (c.1.1 _) (e _ (ideal_j_in_adic_topology G I)) (additive_weight_support_and_adic_conditions (e _ (m.aeval_monomial_in_V V a)) (mul_mem (c.1.1 _) (e _ (ideal_j_in_adic_topology G I))) u).2).1
def basis_product (I : separating_model_data m) (a : Fin T.n → Fin p) : T.R := ∏ b, m.z (I 0) ^ (p - a b) * m.z (I b.succ) ^ (a b).1
theorem basis_product_integral_bounded (a : Fin T.n → Fin p) : basis_product I a ∈ m.A V ⊤ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral (∑ _ : Fin T.n, p) (basis_product I a) :=
  ⟨prod_mem fun _ _ => mul_mem (pow_mem (m.z_in_A_V_K V _) _) (pow_mem (m.z_in_A_V_K V _) _), vanishing_prod _ fun b _ => by
    simpa using mul_reverses_order (integral_closure_power_mem (I 0) (p - a b)) (integral_closure_power_mem (I b.succ) (a b))⟩
theorem coefficient_valuation_bound_valuation_integral_closure_convergence (G : hypothesis_structure_nonzero_weights m V p) (c : bounded_spectrum_degree m V x I τ) (F : (Fin T.n → Fin p) → analytic_path_structure T ℂ) (h : ∀ a, F a ∈ integral_power_series_subring V _)
    (e : theta_function_properties_trace_identities_and_valuation_bounds V (∑ a, F a * τ (basis_product I a))) (a) : theta_function_properties_trace_identities_and_valuation_bounds V (F a) := by
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom G.1 (valuation_lt_one_valuation_integral_closure_convergence G)
  choose F' r using fun a => integral_iff_mem_range_map.1 (h a).1
  let t : Fin (T.n + 1) → analytic_path_structure T (ResidueField V) := fun b => C (residue V ⟨_, c.1.1 (I b)⟩) + X b
  have e : ∑ a, map (residue V) (F' a) * (∏ b, t 0 ^ (p - a b)) * ∏ b, t b.succ ^ (a b).1 = 0 := by
    have := (map_subtype_zero_iff (∑ a, F' a * ∏ b, (C ⟨_, c.1.1 (I 0)⟩ + X 0) ^ (p - a b) * (C ⟨_, c.1.1 (I b.succ)⟩ + X b.succ) ^ (a b).1)).1
      (by simpa [basis_product, r, c.2.2.2] using e)
    simpa [t, Finset.prod_mul_distrib, mul_assoc] using this
  have := derivation_poly_independence_multi p (fun k l n => by
    rw [← map_natCast C]
    exact (IsUnit.mk0 _ fun z => l.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero n) ((CharP.cast_eq_zero_iff _ p k).1 z))).map _) T.n
    (fun i => pderiv i.succ) (fun i => t i.succ) (fun i l => by simp [t, pderiv_X, Pi.single_apply, eq_comm]) _ (fun i a => by
      rw [Derivation.leibniz, det_pgpg_one_minus_p_ring_hom, (map_subtype_zero_iff (pderiv _ _)).1 (by rw [← det_pgpg_one_minus_p_ring_hom, r]; exact (h a).2 _), Finset.prod_pow_eq_pow_sum, Derivation.leibniz_pow]
      simp [t, pderiv_X, Pi.single_apply, (Fin.succ_ne_zero i).symm]) e a
  rw [← r, map_subtype_zero_iff]
  refine (mul_eq_zero.1 this).resolve_right (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ fun z => ?_)
  exact ((kernel_map_equality_iff ⟨_, c.1.1 (I 0)⟩).1 (by simpa [t] using congrArg constantCoeff z)).ne (ev_z_eval_one G c)

variable (m V p) in
def good_valuation_subring_valuation_integral_closure_convergence (Φ : fixed_weight_structure T) (w : ValuationSubring T.Ω) : Prop := m.height_bound_system V w ∧ m.height_bound_system V (make_tuple Φ w) ∧ ∃ (d : ℕ) (μ : (Fin T.n → Fin p) → T.R), (∀ a, μ a ∈ m.A V ⊤ ∧ T.cyclic_vector_property_cartan_subalgebra_spectral d (μ a)) ∧
  ∀ k (c : _ → m.A V ⊤), (∀ a, T.cyclic_vector_property_cartan_subalgebra_spectral k (c a).1) → w.valuation (T.ι (∑ a, Φ (c a).1 * μ a)) < 1 → ∀ a, c a ∈ m.closure_transfer_across_spans V ⊤
variable (p Φ) in
abbrev congr_pred (i l : m.κ) : T.R := Φ (m.z i) * m.z l ^ p - Φ (m.z l) * m.z i ^ p
variable (m V p) in
structure frobenius_good_structure (Φ : fixed_weight_structure T) (w : ValuationSubring T.Ω) : Prop where
  log2_color_count : m.height_bound_system V w
  mem : ∀ i, T.ι (Φ (m.z i)) ∈ w
  one : ∃ i, w.valuation (T.ι (Φ (m.z i))) = 1
  fr : ∀ i l : m.κ, w.valuation (T.ι (congr_pred p Φ i l)) < 1
variable (m V A w) in
def structure_block_decomposition : Prop := ∀ γ ∈ m.Γ, (∀ j, ∀ f ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f → w.valuation (T.ι (T.ρ γ f)) < 1 → w.valuation (T.ι f) < 1) → γ ∈ A
theorem mem_pullback_iff : T.ι f ∈ make_tuple Φ w ↔ T.ι (Φ f) ∈ w := iff_of_eq (congrArg (· ∈ w) (ext_iota_commutes _ f))
theorem iota_dual_valuation_equiv : (make_tuple Φ w).valuation (T.ι f) < 1 ↔ w.valuation (T.ι (Φ f)) < 1 :=
  (cell_lifting_data.T.valuation_lt_one_iff_comap_valuation_lt_one _ _ _).trans (iff_of_eq (congrArg (w.valuation · < 1) (ext_iota_commutes _ f)))
theorem rho_preserves_integrality_valuation_integral_closure_convergence (u : m.height_bound_system V w) (a : γ ∈ m.Γ) : m.height_bound_system V (make_tuple (T.ρ γ) w) := u.preimage_2 a
theorem frobenius_diff_bounded_and_in_ideal (b : rho_structure s g Φ) (i l : m.κ) : T.cyclic_vector_property_cartan_subalgebra_spectral (1 + p) (congr_pred p Φ i l) ∧ congr_pred p Φ i l ∈ T.span_implies (m.Γ ⊓ matrix_conjugate g m.Γ) :=
  have z := fun i => fixed_point_in_span (H := m.Γ) (A := m.Γ ⊓ matrix_conjugate g m.Γ) inf_le_left (m.z_in_gamma_invariant i)
  ⟨mvpoly_sub_total_degree_bound (mul_reverses_order ((degree_preservation_under_phi b).2 (m.integer_matrix_one i)) (integral_closure_power_mem l p)) (mul_reverses_order ((degree_preservation_under_phi b).2 (m.integer_matrix_one l)) (integral_closure_power_mem i p)), (symplectic_structure _).sub_mem
    ((symplectic_structure _).mul_mem (fixes_f_under_conj b (m.z_in_gamma_invariant i)) ((symplectic_structure _).pow_mem (z l) p)) ((symplectic_structure _).mul_mem (fixes_f_under_conj b (m.z_in_gamma_invariant l)) ((symplectic_structure _).pow_mem (z i) p))⟩
theorem z_in_valuation_subring (u : m.height_bound_system V w) (i : m.κ) : T.ι (m.z i) ∈ w := (u (one_point_measure_def m V i)).1
theorem exists_unit_valuation_z (G : hypothesis_structure_nonzero_weights m V p) (u : m.height_bound_system V w) : ∃ i, w.valuation (T.ι (m.z i)) = 1 := by
  obtain ⟨-, _, _, _, -, G⟩ := G
  obtain ⟨c, k, e⟩ := G.exists_chi_unit_valuation u
  exact (main_structure_graded_algebra_evaluation_complex.support_function_set k).imp fun i => (main_structure_graded_algebra_evaluation_complex.valuation_of_monomial_product_valuation_integral_closure_galois T.ι w (z_in_valuation_subring u) c).1 e i
theorem frobenius_good_structure.frobenius_good_unit_preserved (F : frobenius_good_structure m V p Φ w) {l : m.κ} (h : w.valuation (T.ι (m.z l)) = 1) : w.valuation (T.ι (Φ (m.z l))) = 1 := by
  obtain ⟨i, e⟩ := F.one
  have := F.fr l i
  simp only [map_sub, map_mul T.ι, map_pow T.ι] at this
  exact (additive_weight_support_and_adic_conditions (F.mem l) (pow_mem (z_in_valuation_subring F.log2_color_count i) p) (Z_satisfies_relation (by simp [e, h]) this)).1
theorem frobenius_good_structure.A_j_le_F (F : frobenius_good_structure m V p Φ w) : ∀ a ∈ m.A V ⊤, T.ι (Φ a) ∈ w := m.infl_bound_via_A (S := w.toSubring.comap (T.ι.comp (Φ : T.R →+* T.R)))
  (fun c a => show T.ι (Φ _) ∈ w by rw [AlgEquiv.commutes]; exact (F.log2_color_count.ring_hom_agreement_on_vanishing_elements c).2 a) F.mem
theorem frobenius_good_structure.triple_iteration_growth (ge : adjoin_closure_property) (nat_log_eval : good_point_characterization_derivations_valuations_frobenius) (G : hypothesis_structure_nonzero_weights m V p) (b : rho_structure s g Φ) (F : frobenius_good_structure m V p Φ w) : good_valuation_subring_valuation_integral_closure_convergence m V p Φ w := by
  obtain ⟨x, k⟩ : ∃ x, m.triplet_structure V x := G.2.elim fun _ ⟨_, _, h⟩ => h.2.Z_F_family
  obtain ⟨I, τ, c⟩ := (nat_log_eval T m V p G x).1 k
  replace nat_log_eval := (nat_log_eval T m V p G x).2 I τ c
  have u0 : w.valuation (T.ι (m.z (I 0))) = 1 := F.log2_color_count.lift_mul_invariance (a := one_point_measure_def m V _) fun h => (main_structure_graded_algebra_evaluation_complex.mv_to_univariate_eval_pointwise k.1 h).ne (ev_z_eval_one G c)
  have u1 := F.frobenius_good_unit_preserved u0
  let ν := T.ι (m.z (I 0)) ^ p / T.ι (Φ (m.z (I 0)))
  have double_submodule_via_product : w.valuation ν = 1 := by simp [ν, u0, u1]
  let ψ := iterated_power_tower_bounded_height_finiteness (T.ι.comp (Φ : T.R →+* T.R)) ν
  have d : ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → ψ f = ν ^ j * T.ι (Φ f) := fun j f d => (eval_comp_inclusion_on_integral_element _ _ d).trans (mul_comm _ _)
  have z : ∀ i, w.valuation (ψ (m.z i) - T.ι (m.z i ^ p)) < 1 := fun i => by
    have : T.ι (Φ (m.z (I 0))) ≠ 0 := (unit_mul_mem_iff.1 u1).1
    rw [← valuation_mul_unit_left u1, d 1 _ (m.integer_matrix_one i)]
    convert F.fr i (I 0) using 2
    simp only [ν, map_sub, map_mul, map_pow]; field_simp
  have ack_bound_by_iterate : ∀ a ∈ m.A V ⊤, ψ a ∈ w := m.infl_bound_via_A (S := w.toSubring.comap ψ) (fun c a => show ψ _ ∈ w by
    rw [d 0 _ (graded_component_zero_of_algebra_map c)]; exact mul_mem (pow_mem (valuation_one_implies_integral double_submodule_via_product) 0) (F.A_j_le_F _ (m.coeq_mem_span a))) fun i => show ψ _ ∈ w by
    rw [d 1 _ (m.integer_matrix_one i)]; exact mul_mem (pow_mem (valuation_one_implies_integral double_submodule_via_product) 1) (F.mem i)
  let r : ∀ φ : T.R →+* T.Ω, (∀ a ∈ m.A V ⊤, φ a ∈ w) → m.A V ⊤ →+* ResidueField w := fun φ h =>
    (residue w).comp ((φ.comp (m.A V ⊤).subtype).codRestrict w fun a => h a a.2)
  have height_zero_real : ∀ φ h a, r φ h a = 0 ↔ w.valuation (φ a.1) < 1 := fun φ h a => kernel_map_equality_iff _
  have r1 : ∀ a a', r ψ ack_bound_by_iterate a = r T.ι (fun a h => (F.log2_color_count ⟨a, h⟩).1) a' ↔ w.valuation (ψ a.1 - T.ι a'.1) < 1 := fun a a' =>
    sub_eq_zero.symm.trans ((iff_of_eq (congrArg (· = 0) (map_sub (residue w) _ _).symm)).trans (kernel_map_equality_iff _))
  have sp : m.closure_transfer_across_spans V ⊤ ≤ RingHom.ker (r (T.ι.comp (Φ : T.R →+* T.R)) F.A_j_le_F) := Ideal.span_le.2 fun a ⟨e, l, q⟩ => (height_zero_real _ _ a).2 (by
    rw [q]; show w.valuation (T.ι (Φ _)) < 1; rw [AlgEquiv.commutes]; exact (F.log2_color_count.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap e).2 l)
  have gb : m.height_bound_system V (make_tuple Φ w) := fun a => ⟨mem_pullback_iff.2 (F.A_j_le_F a a.2), iota_dual_valuation_equiv.trans ((height_zero_real _ F.A_j_le_F a).symm.trans ⟨ge T m V p G _ _ (one_point_measure_def m V ∘ I) I
      (fun _ => rfl) sp (fun P q => ?_) a, fun h => sp h⟩)⟩
  · let S := (((integral_power_series_subring V _).comap ((τ : T.R →+* analytic_path_structure T ℂ).comp (m.A V ⊤).subtype)).map (r T.ι fun a h => (F.log2_color_count ⟨a, h⟩).1)).comap (r ψ ack_bound_by_iterate)
    have S1 : m.A V ⊤ ≤ S.map (m.A V ⊤).subtype := m.infl_bound_via_A (fun e a => ⟨⟨_, m.coeq_mem_span a⟩, ⟨⟨_, m.coeq_mem_span a⟩, show τ (algebraMap _ _ e) ∈ integral_power_series_subring V _ by
      rw [AlgHom.commutes]; exact constant_in_integral_subring a, ((r1 _ _).2 (by simp [d 0 _ (graded_component_zero_of_algebra_map e)])).symm⟩, rfl⟩) fun i => ⟨one_point_measure_def m V i, ⟨one_point_measure_def m V i ^ p,
        show τ (m.z i ^ p) ∈ integral_power_series_subring V _ by rw [map_pow]; exact power_is_integral (valuation_lt_one_valuation_integral_closure_convergence G) (nat_log_eval (one_point_measure_def m V i)).1, ((r1 _ _).2 (z i)).symm⟩, rfl⟩
    refine ⟨F.log2_color_count, gb, _, basis_product I, basis_product_integral_bounded, fun j a h e i => (gb _).2.1 (iota_dual_valuation_equiv.2 ?_)⟩
    choose a' a1 a2 using fun i => show ∃ a' : m.A V ⊤, τ a'.1 ∈ integral_power_series_subring V _ ∧ w.valuation (ψ (a i).1 - T.ι a'.1) < 1 by
      obtain ⟨_, ⟨a', a1, a2⟩, a3⟩ := S1 (a i).2
      exact ⟨a', a1, (r1 _ _).1 (Subtype.ext a3 ▸ a2.symm)⟩
    have triple_product_of_t_minus_one_is_zero : w.valuation (ν ^ j) = 1 := by simp [double_submodule_via_product]
    have := coefficient_valuation_bound_valuation_integral_closure_convergence G c _ a1 (by
      have := (nat_log_eval _).2.2 ((F.log2_color_count (∑ i, a' i * ⟨_, (basis_product_integral_bounded (I := I) i).1⟩)).2.1 (by
        rw [← valuation_mul_unit_left triple_product_of_t_minus_one_is_zero] at e
        convert w.valuation.map_sub_lt e (w.valuation.map_sum_lt (s := Finset.univ) one_ne_zero fun i _ =>
          small (a2 i) (F.log2_color_count ⟨_, (basis_product_integral_bounded (I := I) i).1⟩).1) using 2
        simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, map_sum, map_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, d j _ (h _)]
        exact Finset.sum_congr rfl fun _ _ => by ring))
      simpa using this) i
    rw [← valuation_mul_unit_left triple_product_of_t_minus_one_is_zero, ← d j _ (h i), ← sub_add_cancel (ψ _) (T.ι (a' i).1)]
    exact w.valuation.map_add_lt (a2 i) ((F.log2_color_count _).2.2 ((nat_log_eval _).2.1 this))
  have := Fact.mk G.1
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom G.1 (show w.valuation p < 1 by simpa using (F.log2_color_count.valuation_lt_one_algebra_map_iff_valuation_integral_element_comap p).2 (by simpa using valuation_lt_one_valuation_integral_closure_convergence G))
  have := residue_zero_iff_valuation_lt_one_etale_ring_hom G.1 (valuation_lt_one_valuation_integral_closure_convergence G)
  set a := MvPolynomial.aeval (one_point_measure_def m V ∘ I) P with ha
  have e : r ψ ack_bound_by_iterate a = 0 := (height_zero_real _ _ a).2 (valuation_map_lt_one_of_coeffs ψ fun k => by
    rw [d k _ (graded_map_coeff_is_graded _ k), ← co_commutes_with_phi b]
    exact valuation_mul_lt_one_of_mem_valuation_integral_closure_convergence (pow_mem (valuation_one_implies_integral double_submodule_via_product) k) (valuation_lt_one_preserved_under_co_v2 (f := Φ a.1) G F.log2_color_count (fun k => by rw [co_commutes_with_phi b]; exact F.A_j_le_F _ (m.integral_element_coeffs_in_integral_closure a.2 k)) ((height_zero_real _ F.A_j_le_F a).1 q) k))
  have := RingHom.congr_fun (f := (r ψ ack_bound_by_iterate).comp (MvPolynomial.aeval (one_point_measure_def m V ∘ I)).toRingHom) (g := (frobenius _ p).comp
    ((r T.ι fun a h => (F.log2_color_count ⟨a, h⟩).1).comp (MvPolynomial.aeval (one_point_measure_def m V ∘ I)).toRingHom)) (MvPolynomial.ringHom_ext (by simp) fun i => by
      simpa [frobenius_def] using (r1 (one_point_measure_def m V (I i)) (one_point_measure_def m V (I i) ^ p)).2 (z _)) P
  have := (nat_log_eval a).2.2 ((F.log2_color_count a).2.1 ((height_zero_real T.ι (fun a h => (F.log2_color_count ⟨a, h⟩).1) a).1 (frobenius_inj _ p ((this.symm.trans e).trans (map_zero _).symm))))
  refine coeff_divisible_by_prime G.1 (fun i => residue V ⟨_, k.1 (I i)⟩) P (.trans ?_ ((map_subtype_zero_iff (MvPolynomial.aeval (fun i => C ⟨_, k.1 (I i)⟩ + X i) P)).1 ?_))
  · exact RingHom.congr_fun (f := (MvPolynomial.aeval _).toRingHom) (g := (map (residue V)).comp (MvPolynomial.aeval _).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) (by simp)) P
  · exact RingHom.congr_fun (f := ((τ : T.R →+* analytic_path_structure T ℂ).comp (m.A V ⊤).subtype).comp (MvPolynomial.aeval (one_point_measure_def m V ∘ I)).toRingHom)
      (g := (map V.subtype).comp (MvPolynomial.aeval fun i => C ⟨_, k.1 (I i)⟩ + X i).toRingHom)
      (MvPolynomial.ringHom_ext (by simp) fun i => by simpa [one_point_measure_def] using c.2.2.2 i) P ▸ this

end almost_complex_lattice_automorphic.valuation_integral_closure_convergence
