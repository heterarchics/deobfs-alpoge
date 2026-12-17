import Proofs.diophantine_approximation_11
import Proofs.factorial_valuation_bounds

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.transcendence_basis_automorphism
section
open MvPolynomial almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : AuxiliaryDataStructure C ζ m l Y} {I : index_data_structure C m'} {p : vec_2 D.n ℝ} {Ψ h_val_order : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.max_bound_bounded_arithmetic_instances_3_2 (S : good_tuple_structure_polynomial_representation_and_determinant_solvers Λ I.c₀ p Ψ t N e M ν a i J T u V) (field_automorphism_transfer_instance : field_automorphism_transfer) (to_witness : primitive_root_conjugation) (pu : h_polynomial_valuation_bound) (automorphism_power_factorization_height_bound_galois_descent : almost_complex_lattice_automorphic.N.automorphism_power_factorization_analytic_structural_axioms)
    {x} {k : vector_field_and_frame_conditions} [NumberField k] {y : Fin m' → k} {v} {P NF j : ℕ} (loc : shift_le_x I ζ x fun i => y i)
    (eval_shift_hom : automorphic_transfer_framework.finite_type_cartan_matrix C (x false) v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (measurable_option_wrap : ∀ i, (y i : ℂ) ∈ O)
    (col_defect_vanishes : ∀ ψ ∈ Ψ, a ψ ≤ P ∧ O.valuation (y (s ψ)) = O.valuation (y I.z) ^ a ψ) {π : k} (h_step_2 : O.valuation π < 1)
    (max_bound_bounded_arithmetic_instances_3_2 : ∀ z ∈ k, O.valuation z < 1 → O.valuation z ≤ O.valuation π) (indicator_index : O.valuation (y I.z) = O.valuation π ^ j) (auxiliary_approximation_existence_transcendence_valuation_bounds : ¬ l ∣ j)
    (fr : ∀ O : ValuationSubring ℂ, O.valuation (NF : ℂ) = 1 → (∀ c, proportional_entries_from (C.θ 3) I.c₀ p c ∈ O) →
      (∃ T ∈ C.𝒯 3, O.valuation (∏ c ∈ T, proportional_entries_from (C.θ 3) I.c₀ p c) = 1) →
      ∀ ω ω', (∀ a, O.valuation (Λ.U I.c₀ p (a, ω) - Λ.U I.c₀ p (a, ω')) < 1) → ω = ω')
    (u1 : O.valuation ((N * M * ν * NF : ℕ) : ℂ) = 1) (double_submodule_via_product : O.valuation ((e * Nat.card Λ.G : ℕ) : ℂ) = 1)
    (triple_product_of_t_minus_one_is_zero : O.valuation ((N * (e * Nat.card Λ.G * P).factorial : ℕ) : ℂ) = 1)
    (top : ∀ x x', V x ≠ V x' → ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (ν * (V x - V x')) = 0 ∧
      μ.degree = (Q.coeff 0).totalDegree ∧ O.valuation (((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs : ℂ) = 1)
    {ξ : Fin m' → F} (G : TransferData Λ F) (ev : over_element_in_subring ξ →+* ℂ) (gt : G.compat_2 I (val ev) x) (hy : ∀ i, val ev (ξ i) = y i) (mU : ∀ x, G.U false x ∈ over_element_in_subring ξ)
    (φ : over_element_in_subring T →+* F) (g : Λ.G) (f_i_nonzero : ∀ x, φ x ∈ over_element_in_subring ξ) (f1 : val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z)
    (f2 : ∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) (l_fixes_vector_c : ∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ))
    (bracket_mul_vec_commute_phi : ∀ x, val φ (ν * V x) = ν * Λ.iterated_power_tower_bounded_height_finiteness g (G.U false) x) : ∃ s : Finset (over_element_in_subring ξ), ∀ (τ : F ≃+* F) g, (∀ i, τ (ξ i) = ξ i) →
      (∀ a ∈ s, O.valuation (val ev (τ a - a)) < 1) → (∀ a, τ (G.U false a) = Λ.iterated_power_tower_bounded_height_finiteness g (G.U false) a) → main_structure_valuation_subgroup_factorization Λ (gamma_existence_2 l v) g := by
  classical
  have nz : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → (r : ℂ) ≠ 0 := fun h => O.valuation.ne_zero_iff.1 (h.trans_ne one_ne_zero)
  have h_indep_pair_17 := divisor_valuation_is_unit (dvd_mul_right _ _) triple_product_of_t_minus_one_is_zero
  have weight_bound_mul := nz (divisor_valuation_is_unit (a := ν) ⟨N * M * NF, by ring⟩ u1)
  have ring_int_embedding : j ≠ 0 := by rintro rfl; exact auxiliary_approximation_existence_transcendence_valuation_bounds (dvd_zero l)
  obtain ⟨q, hq⟩ : ∃ q : over_element_in_subring T →+* ℂ, ∀ b ∈ over_element_in_subring T, val q b = val ev (val φ b) := ⟨ev.comp (φ.codRestrict _ f_i_nonzero), fun b h => by
    rw [for_all_F_S _ h, for_all_F_S φ h, for_all_F_S ev (f_i_nonzero _)]; rfl⟩
  have q_maps_into_valuation_subring : ∀ (O : ValuationSubring ℂ), (∀ i, (y i : ℂ) ∈ O) → ∀ b : over_element_in_subring T, q b ∈ O := fun O h b => by
    rw [← val_finite_eq_eval, hq _ b.2, val_finite_eq_eval]
    exact mem_iff_valuation_subring_transcendence_valuation_bounds_2.1 (ring_hom_preserves_integral_dependence ev (T_i_in ξ) (f_i_nonzero b) (f_i_nonzero b)) O fun i => hy i ▸ h i
  have semiconj_map : ∀ b : over_element_in_subring T, IsAlgebraic ℚ (q b) := fun b => IsIntegral.isAlgebraic ((den_one_iff_int_mul (algebraMap ℚ ℂ)).2 fun O h => q_maps_into_valuation_subring O (fun i =>
    (den_one_iff_int_mul (algebraMap ℚ ℂ)).1 ((Algebra.IsIntegral.isIntegral (R := ℚ) (y i)).map k.val) O h) b)
  have q_bracket_bound : val q (T (.inl 0)) ^ (e * Nat.card Λ.G) = y I.z := by
    rw [hq _ (T_i_in T _), ← hy, ← f1, for_all_F_S φ (T_i_in T _), val_map_pow ev (f_i_nonzero _)]
  have t0 : val q (T (.inl 0)) ≠ 0 := fun h => z0 (by rw [← q_bracket_bound, h, zero_pow S.e0.ne'])
  have ev_negation_identity : ∀ ψ ∈ Ψ, val q (N * i ψ) = N * y (s ψ) := fun ψ h => by
    rw [hq _ (S.N_times_i_psi_in_ring h), l_fixes_vector_c ψ h, val_map_mul ev (natCast_mem _ _) (T_i_in ξ _), val_phi_nat_cast, hy]
  have aeval_sum_elim_2 : ∀ z, val ev (ν * G.U false z) = ν * Λ.U I.c₀ (x false) z := fun z => by
    rw [val_map_mul ev (natCast_mem _ _) (mU z), val_phi_nat_cast, gt]
  have four_arg_typed_product : ∀ z, val q (ν * V z) = ν * Λ.iterated_power_tower_bounded_height_finiteness g (Λ.U I.c₀ (x false)) z := fun z => by rw [hq _ (S.evaluation_tuple_selector z).2, bracket_mul_vec_commute_phi]; exact aeval_sum_elim_2 _
  obtain ⟨W, hW⟩ := affine_set (over_element_in_subring T).subtype Subtype.val_injective q O (q_maps_into_valuation_subring O measurable_option_wrap)
  have lt : ∀ b ∈ over_element_in_subring T, W.valuation b < 1 ↔ O.valuation (val q b) < 1 := fun b h => for_all_F_S q h ▸ (hW ⟨b, h⟩).2
  have un : ∀ {r : ℕ}, O.valuation (r : ℂ) = 1 → W.valuation (r : L) = 1 := fun {r} h =>
    ((W.valuation_le_one_iff _).2 (natCast_mem W r)).eq_or_lt.resolve_right fun l =>
      (val_phi_nat_cast q r ▸ (lt _ (natCast_mem _ r)).1 l).ne h
  have hψ := (S.tow.2.2.2 L i).2 _ T (.inl 0) .inr O q W P _ S.bas Nat.card_pos (fun r => ⟨nofun, S.mon r⟩)
    (fun b => ⟨q_maps_into_valuation_subring O measurable_option_wrap b, hW b⟩) t0 ((pow_lt_one_iff_of_nonneg zero_le' S.e0.ne').1 (by
      rw [← map_pow, q_bracket_bound, indicator_index]; exact pow_lt_one₀ zero_le' h_step_2 ring_int_embedding)) triple_product_of_t_minus_one_is_zero fun ψ h => ⟨(col_defect_vanishes ψ h).1, by
        rw [ev_negation_identity ψ h, map_mul, h_indep_pair_17, one_mul, (col_defect_vanishes ψ h).2, ← q_bracket_bound, map_pow, ← pow_mul]⟩
  have cyc := fun y z => S.perm_constant_on_fibers (y := y) (z := z) pu (fun r => (hW ⟨_, T_i_in T r⟩).1)
    (S.div_p_in_V automorphism_power_factorization_height_bound_galois_descent (fun O h ψ b => ⟨_, hψ O h ψ b⟩) fr (un u1)) (un double_submodule_via_product) fun z z' h => (top z z' h).imp fun Q h => h.imp fun μ h =>
      ⟨h.1, h.2.1, fun l => l.ne (by
        have := un h.2.2
        generalize (_ * _ : ℤ) = c at this ⊢
        obtain ⟨c, rfl | rfl⟩ := c.eq_nat_or_neg <;> simpa using this)⟩
  have fix : ∀ ι : L ≃ₐ[kernel_sub (up T (e * Nat.card Λ.G))] L, (∀ ψ ∈ Ψ, val q (ι (N * i ψ)) = val q (N * i ψ)) → ∀ ψ ∈ Ψ, ι (i ψ) = i ψ :=
    fun ι h => S.automorphism_fixes_i_psi ι (S.automorphism_fixes_i_t ι (alg_equiv_fixes_T ι)) (val q · = 0) (fun b c d f h => by rw [val_map_mul q c f, h, zero_mul])
      (fun ψ b => (val_map_sub q (automorphism_preserves_original_ring S.e0 ι _ (S.N_times_i_psi_in_ring b)) (S.N_times_i_psi_in_ring b)).trans (sub_eq_zero.2 (h ψ b))) fun ψ b => by
        rw [val_map_mul q (natCast_mem _ _) (S.N_times_i_psi_in_ring b), val_phi_nat_cast, ev_negation_identity ψ b]
        exact mul_ne_zero (nz h_indep_pair_17) (mul_ne_zero (nz h_indep_pair_17) (O.valuation.ne_zero_iff.1
          ((col_defect_vanishes ψ b).2.trans_ne (pow_ne_zero _ (O.valuation.ne_zero_iff.2 z0)))))
  have scaled_ker_projection : ∀ (ι : L ≃ₐ[kernel_sub (up T (e * Nat.card Λ.G))] L) γ h, (∀ z, ι (V z) = Λ.iterated_power_tower_bounded_height_finiteness γ V z) →
      (∀ z, val q (ι (ν * V z)) = ν * Λ.iterated_power_tower_bounded_height_finiteness (h * g) (Λ.U I.c₀ (x false)) z) → g * γ * g⁻¹ = h := fun ι γ h b c =>
    mul_inv_eq_iff_eq_mul.2 (Subtype.ext (Equiv.ext fun ω => U_injective_in_second_arg Λ (loc.2 false).1 (loc.2 false).2.1 fun d =>
      mul_left_cancel₀ weight_bound_mul ((four_arg_typed_product (d, γ.1 ω)).symm.trans (.trans (by rw [map_mul, map_natCast, b]; rfl) (c (d, ω))))))
  obtain ⟨σ, s1, s2, cancellation_mod_three⟩ := to_witness k O _ π _ l _ j lp S.e0 (y I.z).2 π.2 (fun h => by
    rw [h, map_zero, zero_pow ring_int_embedding] at indicator_index; exact z0 (O.valuation.zero_iff.1 indicator_index)) h_step_2 max_bound_bounded_arithmetic_instances_3_2 indicator_index auxiliary_approximation_existence_transcendence_valuation_bounds double_submodule_via_product q_bracket_bound
  obtain ⟨ι₀, h₀⟩ := matrix_conjugate S.e0 S.bas q σ.toRingHom fun r => (f2 r).elim fun c h => by
    rw [hq _ (up_shift_preserves_ring r), h, hy]; exact s2 _ (y c).2
  obtain ⟨γ₀, a₀⟩ := S.multiplicative_action_instance (ι₀ : L →+* L) (fix ι₀ fun ψ b => (h₀ _ (S.N_times_i_psi_in_ring b)).symm.trans (by
    rw [ev_negation_identity ψ b]; exact s2 _ (mul_mem (natCast_mem k N) (y _).2)))
  have h_loc_nested : σ ζ = ζ := loc.1 ▸ s2 _ (y _).2
  obtain ⟨w, mk⟩ := field_automorphism_transfer_instance D C ζ S.hz σ I.c₀ _ (loc.2 false).1 _ (loc.2 false).1 (loc.2 false).2.1 h_loc_nested fun c =>
    (loc.2 false).2.2 c ▸ s2 _ (y _).2
  obtain ⟨h, r1, r2⟩ := Λ.p_adic_main_theorem σ _ _ w h_loc_nested mk
  have e₀ := scaled_ker_projection ι₀ γ₀ h a₀ fun z => (h₀ _ (S.evaluation_tuple_selector z).2).symm.trans (by
    rw [four_arg_typed_product, map_mul, map_natCast]; exact congrArg _ (r2 _ _ _))
  have m₀ : (ι₀, γ₀) ∈ S.H W := ⟨fun b c => (lt _ (sub_mem (automorphism_preserves_original_ring S.e0 ι₀ b c) c)).2 (by
    rw [val_map_sub q (automorphism_preserves_original_ring S.e0 ι₀ b c) c, ← h₀ b c, for_all_F_S q c]; exact s1 _ (semiconj_map _) (q_maps_into_valuation_subring O measurable_option_wrap _)), a₀⟩
  obtain ⟨r, E, lE, hE⟩ := Nat.exists_eq_pow_mul_and_not_dvd S.e0.ne' l lp.ne_one
  have good : ∀ z ∈ S.H W, main_structure_valuation_subgroup_factorization Λ (gamma_existence_2 l v) (g * z.2 * g⁻¹) := fun z hz => by
    have spectral_sum_mul_e := fun ι => adjoin_power_root (T := T) S.e0 (S.unit_sum_mod_p ι ▸ one_mem _)
    have one := ((val_map_pow q (spectral_sum_mul_e z.1) _).symm.trans (congrArg _ (S.unit_sum_mod_p z.1))).trans (val_phi_one q)
    obtain ⟨c, hc⟩ := cancellation_mod_three (val q (z.1 (T (.inl 0)) / T (.inl 0)) ^ E) r (by rw [pow_right_comm, one, one_pow])
      (by rw [← pow_mul, mul_comm E, ← hE, one])
    have : val q (ι₀ (T (.inl 0)) / T (.inl 0)) = σ (val q (T (.inl 0))) / val q (T (.inl 0)) := eq_div_of_mul_eq t0 (by
      rw [← val_map_mul q (spectral_sum_mul_e ι₀) (T_i_in T _), div_mul_cancel₀ _ (S.bas.1.ne_zero _)]; exact (h₀ _ (T_i_in T _)).symm)
    have := cyc _ _ hz m₀ (k := E) (s := c) ((lt _ (sub_mem (pow_mem (spectral_sum_mul_e _) _) (pow_mem (spectral_sum_mul_e _) _))).2 (by
      rw [val_map_sub q (pow_mem (spectral_sum_mul_e _) _) (pow_mem (spectral_sum_mul_e _) _), val_map_pow q (spectral_sum_mul_e _), val_map_pow q (spectral_sum_mul_e _), hc, this, sub_self, map_zero]
      exact zero_lt_one))
    exact ⟨E, lE, by
      rw [← map_pow, conj_pow, this, ← conj_pow, e₀, map_pow, r1]
      exact (commute_from_l_commutation (eval_shift_hom σ w mk l lp.pos)).pow_left c⟩
  have := (up_shift_is_transcendence_basis S.e0 S.bas).isAlgebraic_field
  have := almost_complex_lattice_automorphic.N.extension_is_galois (K := kernel_sub (up T (e * Nat.card Λ.G))) (L := L)
  obtain ⟨B, hB⟩ := (⟨locally_constant_galois_orbit (K := kernel_sub (up T (e * Nat.card Λ.G))) V
    {f | ∃ γ, (∀ z, f z = Λ.iterated_power_tower_bounded_height_finiteness γ V z) ∧ ¬ main_structure_valuation_subgroup_factorization Λ (gamma_existence_2 l v) (g * γ * g⁻¹)}ᶜ⟩ :
    IsClosed {ι : L ≃ₐ[kernel_sub (up T (e * Nat.card Λ.G))] L | ∃ γ, (∀ z, ι (V z) = Λ.iterated_power_tower_bounded_height_finiteness γ V z) ∧ ¬ main_structure_valuation_subgroup_factorization Λ (gamma_existence_2 l v) (g * γ * g⁻¹)}).isCompact.elim_finite_subcover
    (fun b : over_element_in_subring T => {ι | ¬ W.valuation (ι b - b) < 1}) (fun b => almost_complex_lattice_automorphic.N.ev_const b.1 {z | ¬ W.valuation (z - b) < 1})
    fun ι ⟨γ, b, c⟩ => by_contra fun d => c (good (ι, γ) ⟨fun z hz => not_not.1 fun f => d (Set.mem_iUnion.2 ⟨⟨z, hz⟩, f⟩), b⟩)
  refine ⟨B.image fun b => ⟨φ b, f_i_nonzero b⟩, fun τ γ b c d => by_contra fun option_condition => ?_⟩
  obtain ⟨ι, hι⟩ := matrix_conjugate S.e0 S.bas φ τ.toRingHom fun r => (f2 r).elim fun c h => h ▸ b c
  replace hι : ∀ z ∈ over_element_in_subring T, val φ (ι z) = τ (val φ z) := fun z h => (hι z h).symm
  obtain ⟨γ', a'⟩ := S.multiplicative_action_instance (ι : L →+* L) (fix ι fun ψ h => by
    rw [hq _ (automorphism_preserves_original_ring S.e0 ι _ (S.N_times_i_psi_in_ring h)), hq _ (S.N_times_i_psi_in_ring h), hι _ (S.N_times_i_psi_in_ring h), l_fixes_vector_c ψ h, map_mul, map_natCast, b])
  have e' := scaled_ker_projection ι γ' γ a' fun z => by
    rw [hq _ (automorphism_preserves_original_ring S.e0 ι _ (S.evaluation_tuple_selector z).2), hι _ (S.evaluation_tuple_selector z).2, bracket_mul_vec_commute_phi, map_mul, map_natCast, AuxiliaryDataStructure.iterated_power_tower_bounded_height_finiteness, d]; exact aeval_sum_elim_2 _
  obtain ⟨z, hz, f⟩ := Set.mem_iUnion₂.1 (hB (a := ι) ⟨γ', a', e' ▸ option_condition⟩)
  have lifting_with_ring_hom := automorphism_preserves_original_ring S.e0 ι _ z.2
  refine f ((lt _ (sub_mem lifting_with_ring_hom z.2)).2 ?_)
  rw [hq _ (sub_mem lifting_with_ring_hom z.2), val_map_sub φ lifting_with_ring_hom z.2, hι _ z.2, val_finite_eq_eval]
  exact c _ (Finset.mem_image_of_mem _ hz)
end
open MvPolynomial matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds.polynomial_height_bounds_2 almost_complex_lattice_automorphic.H.countability_and_automorphisms almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic
open matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds hiding rho_structure
open matrix_quadratic_form_bounds.F (proportional_entries_from)

theorem orbit_embedding {k : vector_field_and_frame_conditions} {O O' : ValuationSubring ℂ} (h : O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ)) {N : ℕ}
    (e : O.valuation (N : ℂ) = 1) : O'.valuation (N : ℂ) = 1 := by
  have := (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence O (algebraMap k ℂ) (N : k) 1).2 (by simpa using e)
  rw [← h, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence] at this
  simpa using this

open Classical in
theorem _root_.automorphic_transfer_framework.R.jacobson_property_holds (field_automorphism_transfer_instance : field_automorphism_transfer) (hm : h_linear_dependence_transfer) (free : h_injectivity_bound) (to_witness : primitive_root_conjugation) (pu : h_polynomial_valuation_bound) (automorphism_power_factorization_height_bound_galois_descent : almost_complex_lattice_automorphic.N.automorphism_power_factorization_analytic_structural_axioms) : automorphic_transfer_framework.R.bounded_degree_bound_property_equivariant_pair_congruence := by
  intro D C ζ hz m₀ n N e M K _ _ _ j Ψ t b c₀ p hp triangular_action_conditions e0 M0 p0 ht
  generalize hΨ : insert (0 : K) Ψ = h_val_order
  intro hb
  have h0 : Ψ ⊆ h_val_order := hΨ ▸ @Finset.subset_insert _ (_) _ _
  have h1 : ∀ o, b o = 0 ∨ b o ∈ Ψ := fun o => (@Finset.mem_insert _ (_) _ _ _).1 (hΨ ▸ (hb o).1)
  by_cases hψ : ∀ ψ ∈ Ψ, N * ψ ∈ over_element_in_subring t
  swap
  · exact ⟨0, fun _ _ _ _ _ _ _ _ _ _ _ tow => (hψ tow.2.2.1).elim⟩
  obtain ⟨q, c1, hq, eq⟩ := exists_b_matching_v (T := t) (a := fun c => N * b (some c)) fun c =>
    (h1 _).elim (fun h => by rw [h, mul_zero]; exact zero_mem _) (hψ _)
  obtain ⟨𝓖, h_cover_8⟩ := IsNoetherian.noetherian (RingHom.ker (eval_ring_hom_transcendence_valuation_bounds_3 (Subtype.val : h_val_order → K)))
  choose sz log_height_upper_bound_height_bounds_and_monotonicity using exists_integer_polynomial_relation (τ := h_val_order)
  obtain ⟨abs_le_one_cases, fr⟩ := free D C ζ hz m₀
  have x1 := (polynomial_height_bounds_2.rho_structure.const e).mul polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth
  have c0_prime_bound := x1.mul polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth
  have one_le_y_x := (c0_prime_bound.add polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth).add (polynomial_height_bounds_2.rho_structure.const (c1 + N * M + 1))
  have integer_matrix_one := ((property_preserved_under_composition_polynomial_height_bounds_8 (property_preserved_under_composition_polynomial_height_bounds_8 one_le_y_x)).add (polynomial_height_bounds_2.rho_structure.const 1)).add (polynomial_growth_power 2 ((polynomial_growth_power (Fintype.card (Fin (C.r 3)))
    ((polynomial_height_bounds_2.rho_structure.const (n ^ n)).mul one_le_y_x)).mul one_le_y_x))
  have n0_times_c0_cubed_bound := (polynomial_height_bounds_2.rho_structure.const m₀).mul polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth
  obtain ⟨main_result_step_three, h4⟩ := (((polynomial_height_bounds_2.rho_structure.const (N * M)).add (polynomial_growth_power abs_le_one_cases polynomial_height_bounds_2.rho_structure.identity_is_polynomial_growth)).add (x1.add (c0_prime_bound.mul c0_prime_bound))).add
    ((n0_times_c0_cubed_bound.mul n0_times_c0_cubed_bound).mul (((integer_matrix_one.mul integer_matrix_one).mul (integer_matrix_one.mul integer_matrix_one)).add ((integer_matrix_one.add (polynomial_height_bounds_2.rho_structure.const 1)).mul integer_matrix_one)))
  refine ⟨main_result_step_three + 𝓖.sup sz + M + 3, fun a m I s s' x k _ y P 𝒬 tow hI ht' loc countable_polynomial z0 r1 r2 minimum_exponential_sum_implies_zero_derivative hQ =>
    ⟨fun O h => ?_, fun l Y Λ lp Pl homogeneous_valuation_norm_bounds => ?_⟩⟩
  · obtain ⟨c, -, π, i, i0, -, d, -, f⟩ := hQ O h
    exact ⟨c, (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_comap_iff O (algebraMap k ℂ) _).1 (f ▸ pow_lt_one₀ zero_le' d i0.ne')⟩
  by_cases ha : ∀ ψ ∈ Ψ, a ψ < P
  swap
  · exact ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨0, fun O _ h => (ha fun ψ b => ((hQ O h).2.1 ψ b).1).elim⟩⟩
  subst hI
  replace h4 := h4 (P + Y) (by omega)
  dsimp only at h4
  obtain ⟨L, _, _, _, i, J, T, hT, left_kernel_of_one_minus_eps, mon, tr⟩ := p_adic_lift_bound ht j fun r => e * Nat.card Λ.G * a (t r)
  have bounded_by_rho : (M : L) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  have hu : ∀ o, M * (i (b o) / M) = i (b o) := fun o => mul_div_cancel₀ _ bounded_by_rho
  have ju : ∀ o, J (i (b o) / M) = root_of_unity_or_theta C ζ I.c₀ p o := fun o => by
    rw [map_div₀, left_kernel_of_one_minus_eps, (hb o).2, map_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 M0.ne')]
  obtain ⟨q', V, hq', hV⟩ := algebraically_closed_root_existence Λ hp p0 J fun c => ju (some c)
  have variable_inl : Nat.card Λ.G ≤ P + Y := Λ.card.2.trans (Nat.le_add_left _ _)
  have teichmuller_lift_zero_teichmuller_lift_aggregation : ∀ {c}, c ≤ P → e * Nat.card Λ.G * c ≤ e * (P + Y) * (P + Y) := fun h =>
    Nat.mul_le_mul (Nat.mul_le_mul_left e variable_inl) (h.trans (Nat.le_add_right _ _))
  obtain ⟨R, fin24_to_fin4_integer_table, etale_lifting_2⟩ := two_polynomial_root_structure hT (t := fun r => i (t r)) (Y := e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1))
    (bound_monotonicity_diophantine_approximation_valuation_3 hq' (by omega)) (bound_monotonicity_diophantine_approximation_valuation_3 hq (by omega)) (mul_pos triangular_action_conditions M0) (up_integer_matrix_bound Nat.lt_two_pow_self.le (by omega)) (fun r => by
      rw [mon]
      exact ⟨(((lattice_reindexing_linear_maps.projection_2 _).pow _).mul (lattice_reindexing_linear_maps.projection_2 _)).mono (by have := teichmuller_lift_zero_teichmuller_lift_aggregation (ha _ (tow.2.1 r)).le; omega) (by simpa using one_le_pow_two _),
        mul_mem (pow_mem (mem_adjoin_range_T T _) _) (mem_adjoin_range_T T _)⟩) (u := fun c => i (b (some c)) / M) fun c => by
      rw [Nat.cast_mul, mul_assoc, hu, ← map_natCast i, ← map_mul,
        show eval_ring_hom_transcendence_valuation_bounds_3 (fun r => i (t r)) = i.comp (eval_ring_hom_transcendence_valuation_bounds_3 t) from RingHom.ext fun f => (ring_hom_commutes_aeval_valuation_injectivity_ring_hom i t f).symm, ← Polynomial.hom_eval₂, eq, map_zero]
  generalize e * (P + Y) * (P + Y) + (P + Y) + (c1 + N * M + 1) = Y' at h4 fin24_to_fin4_integer_table etale_lifting_2
  generalize one_point_weighted_sum_probabilistic_independence_bounds : scaling_factor_existence (scaling_factor_existence Y') + 1 + ((n ^ n * Y') ^ Fintype.card (Fin (C.r 3)) * Y') ^ 2 = Z at h4
  rw [← Nat.cast_pow] at etale_lifting_2
  have S : good_tuple_structure_polynomial_representation_and_determinant_solvers Λ I.c₀ p Ψ t N e M ((N * M) ^ scaling_factor_existence Y') a i J T (fun o => i (b o) / M) V := ⟨hm, hz, hp, p0, tow, hT, mon, M0,
    mul_pos e0 Nat.card_pos, fun o => ⟨ju o, (h1 o).imp (fun h => by rw [h, map_zero, zero_div]) fun h => ⟨_, h, hu o⟩⟩,
    fun z => ⟨(hV z).1, (etale_lifting_2 _ (hV z).2).1⟩⟩
  have key : ∀ z : Λ.A × Λ.A, ∃ N' : ℕ, 0 < N' ∧ N' ≤ 2 ^ (Z * Z * (Z * Z) + (Z + 1) * Z) ∧ (V z.1 ≠ V z.2 →
      ∃ (Q : Polynomial (MvPolynomial _ ℤ)) (μ : _ →₀ ℕ), Q.eval₂ (eval_ring_hom_transcendence_valuation_bounds_3 T) (((N * M) ^ scaling_factor_existence Y' : ℕ) * (V z.1 - V z.2)) = 0 ∧
        μ.degree = (Q.coeff 0).totalDegree ∧ N' = ((∏ i, (μ i).factorial : ℕ) * (Q.coeff 0).coeff μ).natAbs) := fun z => by
    by_cases h : V z.1 = V z.2
    · exact ⟨1, one_pos, Nat.one_le_two_pow, fun a => (a h).elim⟩
    have := (etale_lifting_2 _ (hV z.1).2).2 _ (hV z.2).2
    obtain ⟨Q, μ, N', a1, a2, a3, a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A⟩ := bounded_coefficient_multivariate_polynomial_existence hT (Z := Z) (mul_ne_zero (Nat.cast_ne_zero.2 (pow_pos (mul_pos triangular_action_conditions M0) _).ne')
      (sub_ne_zero.2 h)) (height_monotone_in_index this.1 (by omega)) ((orbit_card_bound hT this.2).trans (by omega))
    exact ⟨N', a_le_t_minus_invR_times_J_with_Q, ackermann_bound_by_A, fun _ => ⟨Q, μ, a1, a2, a3⟩⟩
  choose N' n0 n1 shift_two using key
  obtain ⟨NF, f_i_nonzero, f1, f2⟩ := fr l Y Λ homogeneous_valuation_norm_bounds
  have kX := Nat.mul_le_mul_left m₀ (Λ.card.1.trans (Nat.le_add_left Y P))
  refine ⟨N * M * NF * (e * Nat.card Λ.G * (e * Nat.card Λ.G * P).factorial) * ∏ z, N' z,
    mul_pos (mul_pos (mul_pos (mul_pos triangular_action_conditions M0) f_i_nonzero) (mul_pos S.e0 (Nat.factorial_pos _))) (Finset.prod_pos fun z _ => n0 z),
    up_integer_matrix_bound (product_of_powers_of_two_bound (product_of_powers_of_two_bound (product_of_powers_of_two_bound Nat.lt_two_pow_self.le (up_integer_matrix_bound f1 (Nat.pow_le_pow_left (Nat.le_add_left Y P) abs_le_one_cases)))
      (product_of_powers_of_two_bound (up_integer_matrix_bound Nat.lt_two_pow_self.le (Nat.mul_le_mul_left e variable_inl)) (factorial_exponential_bound (teichmuller_lift_zero_teichmuller_lift_aggregation le_rfl))))
      (up_integer_matrix_bound (product_bound_by_power_valuation_injectivity_ring_hom n1) (Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul kX kX))))
      (h4.trans (Nat.pow_le_pow_right (by omega) (by omega))), fun v eval_shift_hom => ⟨0, fun h_valuation_subring_4 O h _ nd hO => ?_⟩⟩
  obtain ⟨w_of_WEx_identity, W_cubed_zero, π, j', ring_int_embedding, left_comp_is_lie_hom, W_Ex_zero_if_EE_eigen, h_val_eq_max, extended_weight_root_height_bounds_3⟩ := hQ h_valuation_subring_4 h
  rw [← hO] at w_of_WEx_identity W_cubed_zero W_Ex_zero_if_EE_eigen h_val_eq_max extended_weight_root_height_bounds_3
  rw [Bool.eq_false_iff.2 ht']
  intro F _ _ _ ξ G ev ok gt hy submatrix_2
  replace submatrix_2 : ∀ f, analytic_path_structure f P → aeval y f = 0 → aeval ξ f = 0 := fun f a c =>
    submatrix_2 f a ((ring_hom_commutes_aeval_valuation_injectivity_ring_hom (algebraMap k ℂ) y f).symm.trans (by rw [c, map_zero]))
  have u := orbit_embedding hO nd
  have twisted_action_on_triple := divisor_valuation_is_unit (dvd_mul_right _ _) u
  have ub := divisor_valuation_is_unit (dvd_mul_right _ _) twisted_action_on_triple
  have nonunit_shift_preserves_nonunit := divisor_valuation_is_unit (dvd_mul_left _ _) twisted_action_on_triple
  have is_unit_det_of_is_unit := divisor_valuation_is_unit (dvd_mul_right _ _) ub
  have integer_matrix_one : (y I.z : ℂ) ≠ 0 := fun h => z0 (Subtype.ext h)
  have nat_poly_bound_growth_bound_predicates : ∀ {c d : k} {r : ℕ}, (O.comap (algebraMap k ℂ)).valuation c = (O.comap (algebraMap k ℂ)).valuation d ^ r →
      O.valuation c = O.valuation d ^ r := fun h => by
    rw [← map_pow, matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.comap_valuation_eq_iff_valuation_gauss_sum_transcendence, map_pow, map_pow] at h; exact h
  have matrix_right_inverse : ∀ f : MvPolynomial h_val_order ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0 :=
    (fun f hf => (Ideal.span_le (I := RingHom.ker (eval_ring_hom_transcendence_valuation_bounds_3 fun ψ : h_val_order => ξ (s ψ)))).2 (fun f hf => (aeval_rename _ _ _).symm.trans
      (submatrix_2 (rename (fun ψ : h_val_order => s ψ) f) (fun t ρ a c => aeval_rename (fun ψ : h_val_order => s ψ) t f ▸ mv_poly_height_bound_mono (log_height_upper_bound_height_bounds_and_monotonicity f)
        ((Finset.le_sup hf).trans (by omega)) _ ρ a fun _ => c _) ((aeval_rename _ _ _).trans (r1 f (h_cover_8.le (Ideal.subset_span hf))))))
      (h_cover_8.ge hf))
  have matrix_left_inverse : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false)) := (fun o => by
      simpa [sub_eq_zero] using submatrix_2 _ (mv_poly_height_bound_mono (mv_poly_height_bound_sub (mv_poly_height_bound_mono (variable_satisfies (s (b o))) (Nat.le_add_left 1 M)) (mv_poly_height_bound_mul
        (mv_poly_const_height_bound (n := M) Nat.lt_two_pow_self.le) (variable_satisfies (o.elim I.ζ (I.u false))))) (by omega)) (by simp [r2]))
  have unit_shift_lemma : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r) := fun r => by
      simpa [sub_eq_zero] using submatrix_2 _ ((((integer_matrix_properties.X (s (t r))).mono (by omega) le_rfl).sub_2 ((((integer_matrix_properties.X I.z).pow (a (t r))).mul
        (integer_matrix_properties.X (s' r))).mono (by have := ha _ (tow.2.1 r); omega) (B' := 1) (by simp))).mono le_rfl
        (by simpa [one_add_one_eq_two] using prime_at_least_two (a := 1) (b := P) (by omega))) (by simp [minimum_exponential_sum_implies_zero_derivative])
  have pair_four_eq_neg_2 : ∀ z, V z ∈ over_element_in_subring fun o => i (b o) / M := fun z => adjoin_membership_transfer (.id L)
    (fun c => T_i_in (fun o => i (b o) / M) (some c)) (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨q', hq'.1, (hV z).2⟩)
  have K_difference_in_span : ξ I.z ≠ 0 := fun h => integer_matrix_one ((hy _).symm.trans (by rw [h, val_phi_zero]))
  obtain ⟨φ, g, g_at_base, g1, g2, eta2_over_eta3_cubed, analytic_zeta_polynomial_dependence_result⟩ := S.scaled_y0 tr h0 (fun o => ⟨(hb o).1, hu o⟩) pair_four_eq_neg_2 G ok K_difference_in_span matrix_right_inverse matrix_left_inverse unit_shift_lemma
  obtain ⟨q'', V', hq'', hV'⟩ := algebraically_closed_root_existence Λ (ok.1.2 false).1 (ok.1.2 false).2.1 G.j (ok.1.2 false).2.2
  refine S.max_bound_bounded_arithmetic_instances_3_2 field_automorphism_transfer_instance to_witness pu automorphism_power_factorization_height_bound_galois_descent loc eval_shift_hom lp integer_matrix_one w_of_WEx_identity (fun ψ h => ⟨(W_cubed_zero ψ h).1.le, nat_poly_bound_growth_bound_predicates (W_cubed_zero ψ h).2⟩) ((matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_comap_iff O _ _).1 W_Ex_zero_if_EE_eigen)
    (fun z h c => (matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_le_comap_iff O _ _ _).1 (h_val_eq_max ⟨z, h⟩ ((matrix_quadratic_form_bounds.valuation_gauss_sum_transcendence.valuation_lt_one_comap_iff O _ _).2 c))) (nat_poly_bound_growth_bound_predicates extended_weight_root_height_bounds_3)
    (Nat.not_dvd_of_pos_of_lt ring_int_embedding (by omega)) (fun O => f2 p hp _ O p0) ?_ (divisor_valuation_is_unit (dvd_mul_right _ _) nonunit_shift_preserves_nonunit) ?_
    (fun z z' h => ?_) G ev gt hy (fun z => ?_) φ g g_at_base g1 g2 eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result
  · rw [mul_right_comm, Nat.cast_mul, map_mul, ub, Nat.cast_pow, map_pow, is_unit_det_of_is_unit, one_pow, one_mul]
  · rw [Nat.cast_mul, map_mul, divisor_valuation_is_unit (dvd_mul_right _ _) is_unit_det_of_is_unit, divisor_valuation_is_unit (dvd_mul_left _ _) nonunit_shift_preserves_nonunit, one_mul]
  · obtain ⟨Q, μ, a1, a2, a3⟩ := shift_two (z, z') h
    exact ⟨Q, μ, a1, a2, a3 ▸ divisor_valuation_is_unit ((Finset.dvd_prod_of_mem N' (Finset.mem_univ (z, z'))).mul_left _) u⟩
  · rw [← G.j.injective ((hV' z).1.trans (ok.2 false z).symm)]
    exact adjoin_membership_transfer (.id F) (fun c => T_i_in ξ _) (mem_adjoin_iff_isIntegral_transcendence_valuation_bounds.2 ⟨q'', hq''.1, (hV' z).2⟩)

end almost_complex_lattice_automorphic.H.transcendence_basis_automorphism
