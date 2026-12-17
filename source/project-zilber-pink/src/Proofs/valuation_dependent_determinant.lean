import Proofs.integral_extn_automorphism
import Proofs.integral_closure_localization
import Proofs.approximation_homomorphism_valuation

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.span_of_pair
open almost_complex_lattice_automorphic.matrix_degree_bounded arithmetic_data_bundle_integral_extension_automorphism Subring
open arithmetic_galois_representation_data (structure_equiv_lift arithmetic_data_structure_arithmetic_galois_representation_data Is)
open arithmetic_galois_representation_data.structure_equiv_lift (local_inclusion_map_is_injective_graded_algebra_evaluation_complex ext_iota_commutes rho_ev_commute rho_mul_graded_algebra_evaluation_complex rho_inv mul_reverses_order trace_power_mul_index rho_invariant graded_component_zero_of_algebra_map graded_map_coeff_is_graded graded_map_of_graded_component graded_map_eval_one injective_eventually ev_eq_implies_f_eq_f symplectic_structure)
open evaluation_subspace (Val)
open measurable_bounded_measurable_bounded_integrability (filtration_pair)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {T : structure_equiv_lift} {o : arithmetic_data_structure_arithmetic_galois_representation_data T D} {m : T.main_structure_graded_algebra_evaluation_complex} {ε : m.κ ≃ Fin (C.r 3)} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : vec_2 D.n ℝ}

theorem additive_zmod_telemetry_and_teichmuller_units (h : T.cyclic_vector_property_cartan_subalgebra_spectral j f) (h' : T.cyclic_vector_property_cartan_subalgebra_spectral j f') : T.cyclic_vector_property_cartan_subalgebra_spectral j (f + f') := fun s x => by simp only [map_add, h s x, h' s x, mul_add]
theorem conj_one_eq_one : T.cyclic_vector_property_cartan_subalgebra_spectral 0 1 := fun s x => by simp
theorem valuation_zero_valuation_dependent_determinant : T.cyclic_vector_property_cartan_subalgebra_spectral j 0 := fun s x => by simp
theorem integral_closure_power_mem (h : T.cyclic_vector_property_cartan_subalgebra_spectral 1 z) (n : ℕ) : T.cyclic_vector_property_cartan_subalgebra_spectral n (z ^ n) := by have := trace_power_mul_index h n; rwa [one_mul] at this
theorem val_div_cancel (n : f' ≠ 0) (h' : T.cyclic_vector_property_cartan_subalgebra_spectral j' f') (h : T.cyclic_vector_property_cartan_subalgebra_spectral (j + j') (f * f')) : T.cyclic_vector_property_cartan_subalgebra_spectral j f := by
  have e : T.indicator_nnreal_module_map_teichmuller f = Polynomial.monomial j f := mul_right_cancel₀ (b := Polynomial.monomial j' f') (by simpa using n) (by
    rw [Polynomial.monomial_mul_monomial, ← graded_map_of_graded_component h, map_mul, graded_map_of_graded_component h'])
  have := graded_map_coeff_is_graded f j
  rwa [e, Polynomial.coeff_monomial_same] at this
theorem inclusion_map_nonzero_preserved (n : f ≠ 0) : T.ι f ≠ 0 := (map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex).2 n
theorem eval_nonzero_implies_nonzero (n : T.ev x f ≠ 0) : f ≠ 0 := fun e => n (by rw [e, map_zero])
theorem mem_bot_2 (f : T.R) : f ∈ T.span_implies ⊥ := fun g m => by rw [Subgroup.mem_bot.1 m, map_one]; rfl
theorem uniform_ratio_holds (a : T.F) : ∃ j p q, T.cyclic_vector_property_cartan_subalgebra_spectral j p ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j q ∧ q ≠ 0 ∧ T.φ a * T.ι q = T.ι p := by
  obtain ⟨j, p, q, u, v, w⟩ := (T.range_characterization_of_embedding _).1 ⟨a, rfl⟩
  by_cases c : q = 0
  · exact ⟨0, 0, 1, valuation_zero_valuation_dependent_determinant, conj_one_eq_one, one_ne_zero, by simp [w, c]⟩
  · exact ⟨j, p, q, u, v, c, by rw [w, div_mul_cancel₀ _ (inclusion_map_nonzero_preserved c)]⟩
theorem of_constant_weight {S : Subring T.R} (co : ∀ f ∈ S, ∀ j, (T.indicator_nnreal_module_map_teichmuller f).coeff j ∈ S) (z : S) (integer_matrix_one : T.cyclic_vector_property_cartan_subalgebra_spectral 1 z.1) (b : S) :
    ∃ (N : ℕ) (b' : S), T.cyclic_vector_property_cartan_subalgebra_spectral N b'.1 ∧ ∀ (X : Type) [CommRing X] (v : S →+* X), v z = 1 → v b' = v b := by
  have e : ∑ j ∈ Finset.range ((T.indicator_nnreal_module_map_teichmuller b.1).natDegree + 1), (⟨_, co _ b.2 j⟩ : S) = b := Subtype.ext (by
    simpa [Polynomial.eval_eq_sum_range] using graded_map_eval_one b.1)
  refine ⟨(T.indicator_nnreal_module_map_teichmuller b.1).natDegree, ∑ j ∈ Finset.range ((T.indicator_nnreal_module_map_teichmuller b.1).natDegree + 1), ⟨_, co _ b.2 j⟩ * z ^ ((T.indicator_nnreal_module_map_teichmuller b.1).natDegree - j),
    Finset.sum_induction _ (fun c : S => T.cyclic_vector_property_cartan_subalgebra_spectral _ c.1) (fun _ _ => additive_zmod_telemetry_and_teichmuller_units) valuation_zero_valuation_dependent_determinant fun j k => ?_, fun X _ v u => .trans ?_ (congrArg v e)⟩
  · have := mul_reverses_order (graded_map_coeff_is_graded b.1 j) (integral_closure_power_mem integer_matrix_one ((T.indicator_nnreal_module_map_teichmuller b.1).natDegree - j))
    rwa [Nat.add_sub_cancel' (Finset.mem_range_succ_iff.1 k)] at this
  · simp only [map_sum, map_mul, map_pow, u, one_pow, mul_one]
theorem matrix_map_surjectivity_onto_rational_element {d : ℕ} {α : sq_matrix D.n ℚ} (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (h : multiplier_structure D D d α) : ∃ g, o.mat g = α := (o.inj.2 α).2 ⟨d, h⟩
theorem membership_iff_matrix_equals_embedding (L : filtration_pair (D' := D) o 1 M A) : g ∈ A ↔ ∃ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1 := by
  simpa only [Matrix.one_mul, Matrix.mul_one] using L g
theorem bounded_rel_index_implies_property (L : filtration_pair (D' := D) o 1 M A) {γ : gl_int D.n} (h : γ ∈ D.tag_of M) : ∃ g ∈ A, o.mat g = map_int_to_rat γ.1 :=
  let ⟨g, u⟩ := matrix_map_surjectivity_onto_rational_element o (unit_for h); ⟨g, (membership_iff_matrix_equals_embedding L).2 ⟨γ, h, u⟩, u⟩
theorem fixed_subspace_iff_matrix_action (L : filtration_pair (D' := D) o 1 M A) : a ∈ W.OpSubgroupStructure M ↔ ∀ g ∈ A, W.π (o.mat g) a = a := invariant_characterization.trans
  ⟨fun h _ k => let ⟨γ, u, v⟩ := (membership_iff_matrix_equals_embedding L).1 k; v ▸ h γ u, fun h _ k => let ⟨g, u, v⟩ := bounded_rel_index_implies_property L k; v ▸ h g u⟩
theorem set_A_contained_in_gamma_subgroup (h : Is o 1 C 3 m) (v : chain_threshold_structure M) (L : filtration_pair (D' := D) o 1 M A) : A ≤ m.Γ := fun _ k =>
  let ⟨γ, u, w⟩ := (membership_iff_matrix_equals_embedding L).1 k; (membership_iff_matrix_equals_embedding h.tag_of).2 ⟨γ, set_antitone_in_M v.2 u, w⟩
theorem set_A_satisfies_good_parameters (h : Is o 1 C 3 m) (v : chain_threshold_structure M) (L : filtration_pair (D' := D) o 1 M A) : m.OpSubgroupStructure A :=
  ⟨(o.op A).2 ⟨M, v.1, fun _ γ u w => (membership_iff_matrix_equals_embedding L).2 ⟨γ, u, w⟩⟩, set_A_contained_in_gamma_subgroup h v L, ⟨fun g k c => by
    obtain ⟨γ, u, w⟩ := (membership_iff_matrix_equals_embedding L).1 k
    obtain ⟨δ, u', w'⟩ := (membership_iff_matrix_equals_embedding h.tag_of).1 c.2
    obtain ⟨γ', p, q⟩ := exists_conjugating_element_integral_extension_automorphism (M := M) (unit_for u') (δ := γ) (by simpa using u)
    refine (membership_iff_matrix_equals_embedding (g := c.1 * g.1 * c.1⁻¹) L).2 ⟨γ', p, ?_⟩
    rw [← w, ← w'] at q
    rw [map_mul, map_mul]
    exact (congrArg (· * o.mat c.1⁻¹) q).trans (by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])⟩⟩
theorem exists_subgroup_for_N (o : arithmetic_data_structure_arithmetic_galois_representation_data T D) (M : ℕ) : ∃ A, filtration_pair (D' := D) o 1 M A :=
  ⟨⟨⟨⟨{g | ∃ γ ∈ D.tag_of M, o.mat g = map_int_to_rat γ.1}, fun ⟨γ, u, w⟩ ⟨δ, u', w'⟩ => ⟨γ * δ, mul_mem u u', by rw [map_mul, w, w', character_mul_homomorphism]⟩⟩,
    1, one_mem _, (map_one _).trans norm_one_integral_extension_automorphism.symm⟩, fun ⟨γ, u, w⟩ => ⟨γ⁻¹, inv_mem u, by
      rw [← is_unit_inverse, ← w]; exact (Matrix.inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel, map_one])).symm⟩⟩,
    fun g => by simp only [Matrix.one_mul, Matrix.mul_one]; rfl⟩
theorem inj (ψ : W.F ≃+* T.F) (h : T.φ (ψ a) = T.φ (ψ b)) : a = b := ψ.injective (T.φ.injective h)
def valuation_ratio_condition_valuation_dependent_determinant (ψ : W.F ≃+* T.F) (z : T.R) (e : T.R →+* W.F) : Prop := z ≠ 0 ∧ ∀ j f, T.cyclic_vector_property_cartan_subalgebra_spectral j f → T.φ (ψ (e f)) = T.ι f / T.ι z ^ j
theorem valuation_ratio_condition_valuation_dependent_determinant.iff (h : valuation_ratio_condition_valuation_dependent_determinant ψ z e) (d : T.cyclic_vector_property_cartan_subalgebra_spectral j f) : T.φ (ψ a) * T.ι z ^ j = T.ι f ↔ e f = a := by
  rw [← eq_div_iff (pow_ne_zero _ (inclusion_map_nonzero_preserved h.1)), ← h.2 j f d]
  exact ⟨fun u => (inj ψ u).symm, fun u => u ▸ rfl⟩
theorem valuation_ratio_condition_valuation_dependent_determinant.one_2 (h : valuation_ratio_condition_valuation_dependent_determinant ψ z e) (d : T.cyclic_vector_property_cartan_subalgebra_spectral 1 z) : e z = 1 := (h.iff d).1 (by simp)

variable (t : auxiliary_data_weight_decomposition_proximity o m ε W ψ)
include t
theorem twist_unit (g g' : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ (o.mat g') i)) =
    T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (T.ρ g'⁻¹ (m.z (ε.symm i))) := by
  rw [map_div₀, map_div₀, ← t.main_bounded_result, ← t.main_bounded_result, mul_div_mul_right _ _ (inclusion_map_nonzero_preserved T.nu_nonzero_parabolic.1)]
theorem integer_matrix_one (g : T.G) (l i) : T.φ (ψ (W.ζ (o.mat g) l / W.ζ 1 i)) = T.ι (T.ρ g⁻¹ (m.z (ε.symm l))) / T.ι (m.z (ε.symm i)) := by
  have := twist_unit t g 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem d_dx2 (i l) : T.φ (ψ (W.f i l)) = T.ι (m.z (ε.symm l)) / T.ι (m.z (ε.symm i)) := by
  have := integer_matrix_one t 1 l i
  rwa [map_one o.mat, inv_one, map_one T.ρ] at this
theorem zeta_nonzero_iff_z_ne_zero : W.ζ 1 i ≠ 0 ↔ m.z (ε.symm i) ≠ 0 := by
  have := t.main_bounded_result 1 i
  rw [map_one o.mat, inv_one, map_one T.ρ, AlgEquiv.one_apply] at this
  rw [← map_ne_zero_iff _ local_inclusion_map_is_injective_graded_algebra_evaluation_complex (x := m.z _), ← this]
  simp [T.nu_nonzero_parabolic.1]
theorem unit_sum_mod_p (n : W.ζ 1 i ≠ 0) : ∃ e, valuation_ratio_condition_valuation_dependent_determinant ψ (m.z (ε.symm i)) e :=
  let ⟨e, h⟩ := arithmetic_galois_representation_data.structure_equiv_lift.unit_sum_mod_p (m.integer_matrix_one _) ((zeta_nonzero_iff_z_ne_zero t).1 n)
  ⟨ψ.symm.toRingHom.comp e, h.1, fun j f d => (congrArg T.φ (ψ.apply_symm_apply _)).trans (h.2 j f d)⟩
theorem equiv_action_compatibility_valuation_dependent_determinant (u : T.φ (ψ a) * T.ι f' = T.ι f) (g : T.G) : T.φ (ψ (W.π (o.mat g) a)) * T.ι (T.ρ g⁻¹ f') = T.ι (T.ρ g⁻¹ f) := by
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) u
  rwa [map_mul, ext_iota_commutes, ext_iota_commutes, ← t.pi] at this
variable (h : valuation_ratio_condition_valuation_dependent_determinant ψ (m.z (ε.symm i)) e)
include h
theorem e_preserves_algebra_map (c : algebraic_closure_Q_in_C) : e (algebraMap _ _ c) = algebraMap _ _ c := (h.iff (graded_component_zero_of_algebra_map c)).1 (by rw [t.cs, pow_zero, mul_one])
theorem e_of_z_symm_eq_f (l) : e (m.z (ε.symm l)) = W.f i l := inj ψ (by rw [h.2 1 _ (m.integer_matrix_one _), d_dx2 t, pow_one])
theorem e_maps_integral_closure_into_Z : ∀ f ∈ m.A V ⊤, e f ∈ W.Z V.toSubring i := m.infl_bound_via_A (S := (W.Z V.toSubring i).comap e)
  (fun c u => show e _ ∈ _ from (e_preserves_algebra_map t h c).symm ▸ le_sup_left (a := ring_hom_agreement_on_vanishing_elements _ _) (coeq_mem_span u))
  fun k => show e (m.z k) ∈ W.Z _ i by rw [← ε.symm_apply_apply k, e_of_z_symm_eq_f t h]; exact f_i_l_in_Z_O_i _
theorem e_maps_integral_element_into_integral_closure (u : IsIntegral (m.A V ⊤) f) : e f ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i) := u.map_of_comp_eq (e.restrict _ _ (e_maps_integral_closure_into_Z t h)) e rfl
theorem e_of_sub_via_swap (k : g ∈ m.Γ) (f : T.R) : W.π (o.mat g) (e f) = e (T.ρ g⁻¹ f) := by
  obtain ⟨N, c, u, rfl⟩ := T.to_onnf_abbrev f
  simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ((h.iff (rho_invariant (u j))).1 ?_).symm
  have := equiv_action_compatibility_valuation_dependent_determinant t ((congrArg _ (map_pow T.ι _ j)).trans ((h.iff (u j)).2 rfl)) g
  rwa [map_pow, m.z_in_gamma_invariant _ _ (inv_mem k), map_pow] at this
theorem e_maps_integral_closure_B_into_B (v : chain_threshold_structure M) (L : filtration_pair (D' := D) o 1 M A) : ∀ f ∈ m.B V A, e f ∈ W.B V.toSubring M i := fun f u =>
  ⟨(fixed_subspace_iff_matrix_action L).2 fun g k => by rw [e_of_sub_via_swap t h (set_A_contained_in_gamma_subgroup t.is.1 v L k), (m.mem_B_iff_mem_Galois_and_integral.1 u).1 _ (inv_mem k)], e_maps_integral_element_into_integral_closure t h (m.mem_B_iff_mem_Galois_and_integral.1 u).2⟩
theorem Z_element_has_preimage (u : a ∈ W.Z V.toSubring i) : ∃ j, ∃ f ∈ m.A V ⊤, T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ e f = a := by
  obtain ⟨f, k, rfl⟩ := Z_O_i_le_S (S := (m.A V ⊤).map e) (integral_closure_le_of_mem fun c v => ⟨_, m.coeq_mem_span v, e_preserves_algebra_map t h c⟩) (fun l => ⟨_, m.z_in_A_V_K V _, e_of_z_symm_eq_f t h l⟩) u
  obtain ⟨N, b, p, q⟩ := of_constant_weight (fun _ => m.integral_element_coeffs_in_integral_closure) ⟨_, m.z_in_A_V_K V (ε.symm i)⟩ (m.integer_matrix_one _) ⟨f, k⟩
  exact ⟨N, b, b.2, p, q _ (e.comp (Subring.subtype _)) (h.one_2 (m.integer_matrix_one _))⟩
theorem integral_Z_element_has_integral_preimage (u : a ∈ W.integral_closure_subring_valuation_subring_equivalence_2 (W.Z V.toSubring i)) : ∃ j f, IsIntegral (m.A V ⊤) f ∧ T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ e f = a := by
  obtain ⟨n, v⟩ := integral_clearing_denominator_integral_extension_automorphism (S := (m.A V ⊤).map T.ι) ⟨_, m.z_in_A_V_K V (ε.symm i), rfl⟩ (is_integral_map (T.φ.comp ψ.toRingHom) (fun s k => integral_implies_mem_R (by
    obtain ⟨j, f, p, q, r⟩ := Z_element_has_preimage t h k
    exact ⟨j, f, p, ((mul_comm _ _).trans ((h.iff q).2 r)).symm⟩)) u)
  have v' : IsIntegral (m.A V ⊤) (T.ι (m.z (ε.symm i)) ^ n * T.φ (ψ a)) :=
    v.map_of_comp_eq ((m.A V ⊤).equivMapOfInjective T.ι local_inclusion_map_is_injective_graded_algebra_evaluation_complex).symm.toRingHom (.id _) (RingHom.ext fun b =>
      congrArg Subtype.val (((m.A V ⊤).equivMapOfInjective T.ι local_inclusion_map_is_injective_graded_algebra_evaluation_complex).apply_symm_apply b))
  obtain ⟨f, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (v'.tower_top (A := T.R))
  obtain ⟨j, p, q, dp, dq, q0, w⟩ := uniform_ratio_holds (ψ a)
  have d : T.cyclic_vector_property_cartan_subalgebra_spectral n f := val_div_cancel q0 dq (by
    rw [show f * q = m.z (ε.symm i) ^ n * p from local_inclusion_map_is_injective_graded_algebra_evaluation_complex (by rw [map_mul, map_mul, r, mul_assoc, w, map_pow])]
    exact mul_reverses_order (integral_closure_power_mem (m.integer_matrix_one _) n) dp)
  exact ⟨n, f, isIntegral_algebraMap_iff.1 (r.symm ▸ v'), d, (h.iff d).1 ((mul_comm _ _).trans r.symm)⟩
theorem B_element_has_preimage (v : chain_threshold_structure M) (L : filtration_pair (D' := D) o 1 M A) (u : a ∈ W.B V.toSubring M i) : ∃ j, ∃ f ∈ m.B V A, T.cyclic_vector_property_cartan_subalgebra_spectral j f ∧ e f = a := by
  obtain ⟨j, f, p, q, rfl⟩ := integral_Z_element_has_integral_preimage t h u.2
  refine ⟨j, f, m.mem_B_iff_mem_Galois_and_integral.2 ⟨fun g k => local_inclusion_map_is_injective_graded_algebra_evaluation_complex (((h.iff (rho_invariant q)).2 ?_).symm.trans ((h.iff q).2 rfl)), p⟩, q, rfl⟩
  rw [← (fixed_subspace_iff_matrix_action L).1 u.1 _ (inv_mem k), e_of_sub_via_swap t h (set_A_contained_in_gamma_subgroup t.is.1 v L (inv_mem k)), inv_inv]
omit t h
theorem from_a : submodule_correspondence_property := fun _ _ _ _ _ _ m _ _ _ _ _ _ t _ _ n _ =>
  let ⟨_, h⟩ := unit_sum_mod_p t n
  ⟨⟨fun u => let ⟨j, f, p, q, r⟩ := Z_element_has_preimage t h u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ e_maps_integral_closure_into_Z t h f p⟩,
    ⟨fun u => let ⟨j, f, p, q, r⟩ := integral_Z_element_has_integral_preimage t h u; ⟨j, f, m.mem_B_iff_mem_Galois_and_integral.2 ⟨mem_bot_2 f, p⟩, q, (h.iff q).2 r⟩,
      fun ⟨_, _, p, q, r⟩ => (h.iff q).1 r ▸ e_maps_integral_element_into_integral_closure t h (m.mem_B_iff_mem_Galois_and_integral.1 p).2⟩, fun _ _ v L =>
    ⟨fun u => let ⟨j, f, p, q, r⟩ := B_element_has_preimage t h v L u; ⟨j, f, p, q, (h.iff q).2 r⟩, fun ⟨_, f, p, q, r⟩ => (h.iff q).1 r ▸ e_maps_integral_closure_B_into_B t h v L f p⟩⟩

end almost_complex_lattice_automorphic.integral_extension_automorphism.span_of_pair
