import Proofs.transcendence_basis_automorphism

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.H.transcendence_basis_automorphism
open MvPolynomial almost_complex_lattice_automorphic.H.valuation_injectivity_ring_hom almost_complex_lattice_automorphic.H.galois_vanishing_ratios almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open matrix_quadratic_form_bounds.F (proportional_entries_from)
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {ζ : ℂ} {m m' l Y n : ℕ} {K L F : Type} [Field K] [CharZero K] [Field L] [CharZero L] [IsAlgClosed L]
  [Field F] [CharZero F] [IsAlgClosed F] {Λ : AuxiliaryDataStructure C ζ m l Y} {I : index_data_structure C m'} {p : vec_2 D.n ℝ} {Ψ h_val_order : Finset K} {t : Fin n → K}
  {N e M ν : ℕ} {a : K → ℕ} {i : K →+* L} {J : L →+* ℂ} {T : Fin 1 ⊕ Fin n → L} {u : Option (Fin (C.r 3)) → L} {V : Λ.A → L}
  {s : K → Fin m'} {s' : Fin n → Fin m'} {b : Option (Fin (C.r 3)) → K}

theorem commute_from_l_commutation {k : ℕ} {A B : sq_matrix k ℤ} (h : congruent_mod_n l (A * B) (B * A)) : Commute (gamma_existence_2 l A) (gamma_existence_2 l B) := by
  show (Int.castRingHom (ZMod l)).mapMatrix A * (Int.castRingHom (ZMod l)).mapMatrix B =
    (Int.castRingHom (ZMod l)).mapMatrix B * (Int.castRingHom (ZMod l)).mapMatrix A
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 (h i j)

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.scaled_y0 (S : good_tuple_structure_polynomial_representation_and_determinant_solvers Λ I.c₀ p Ψ t N e M ν a i J T u V) (tr : ∀ P : Polynomial K, P.eval₂ i (T (.inl 0)) = 0 → P = 0) (h0 : Ψ ⊆ h_val_order)
    (hb : ∀ o, b o ∈ h_val_order ∧ M * u o = i (b o)) (hV : ∀ x, V x ∈ over_element_in_subring u) {ξ : Fin m' → F} (G : TransferData Λ F) (ok : G.base_change_data I ξ) (z0 : ξ I.z ≠ 0)
    (r1 : ∀ f : MvPolynomial h_val_order ℤ, aeval Subtype.val f = 0 → aeval (fun ψ => ξ (s ψ.1)) f = 0)
    (r2 : ∀ o, ξ (s (b o)) = M * ξ (o.elim I.ζ (I.u false))) (minimum_exponential_sum_implies_zero_derivative : ∀ r, ξ (s (t r)) = ξ I.z ^ a (t r) * ξ (s' r)) :
    ∃ (φ : over_element_in_subring T →+* F) (g : Λ.G), (∀ x, φ x ∈ over_element_in_subring ξ) ∧ val φ (T (.inl 0)) ^ (e * Nat.card Λ.G) = ξ I.z ∧
      (∀ r, ∃ k, val φ (up T (e * Nat.card Λ.G) r) = ξ k) ∧ (∀ ψ ∈ Ψ, val φ (N * i ψ) = N * ξ (s ψ)) ∧
      ∀ x, val φ (ν * V x) = ν * Λ.iterated_power_tower_bounded_height_finiteness g (G.U false) x := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (ξ I.z) S.e0
  have h_intro_56 : τ ≠ 0 := fun h => z0 (by rw [← hτ, h, zero_pow S.e0.ne'])
  obtain ⟨w, hw⟩ : ∃ w : h_val_order ⊕ Option (Fin (C.r 3)) ⊕ Fin 1 ⊕ Fin n → L, w = Sum.elim (fun ψ : h_val_order => i ψ) (Sum.elim u T) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := flat_ring_hom_lifts_to_tensor (Polynomial.eval₂RingHom (i.comp (eval_ring_hom_transcendence_valuation_bounds_3 (Subtype.val : h_val_order → K))) (T (.inl 0)))
    (Polynomial.eval₂RingHom (eval_ring_hom_transcendence_valuation_bounds_3 fun ψ : h_val_order => ξ (s ψ)) τ) (fun f h => by
      have := tr (f.map (eval_ring_hom_transcendence_valuation_bounds_3 Subtype.val)) ((Polynomial.eval₂_map _ _ _).trans h)
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range]
      exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (r1 _ ((Polynomial.coeff_map (eval_ring_hom_transcendence_valuation_bounds_3 _) k).symm.trans
        (congrArg (·.coeff k) this))) _) (w := w)
    (w' := Sum.elim (fun ψ : h_val_order => ξ (s ψ)) (Sum.elim (fun o => ξ (o.elim I.ζ (I.u false))) (Sum.elim (fun _ => τ) fun r => ξ (s' r)))) (by
      subst hw
      rintro (ψ | o | r | r)
      · exact ⟨1, .C (X ψ), by simp [eval_ring_hom_transcendence_valuation_bounds_3]⟩
      · exact ⟨M, .C (X ⟨_, (hb o).1⟩), by simp [eval_ring_hom_transcendence_valuation_bounds_3, S.M0.ne', (hb o).2, r2]⟩
      · exact ⟨1, .X, by simp [Subsingleton.elim r 0]⟩
      · exact ⟨.X ^ (e * Nat.card Λ.G * a (t r)), .C (X ⟨_, h0 (S.tow.2.1 r)⟩), by simp [h_intro_56], by simp [eval_ring_hom_transcendence_valuation_bounds_3, S.mon r],
          by simp only [map_pow, pow_mul _ _ (a (t r))]; simp [eval_ring_hom_transcendence_valuation_bounds_3, minimum_exponential_sum_implies_zero_derivative, ← hτ]⟩)
  have poly_size_bound := T_i_in w
  have m1 : ∀ ψ ∈ Ψ, i ψ ∈ over_element_in_subring w ∧ val φ (i ψ) = ξ (s ψ) := fun ψ h => by
    subst hw; exact ⟨poly_size_bound (.inl ⟨ψ, h0 h⟩), hφ (.inl ⟨ψ, h0 h⟩)⟩
  have double_poly_map : ∀ o, u o ∈ over_element_in_subring w ∧ val φ (u o) = ξ (o.elim I.ζ (I.u false)) := fun o => by
    subst hw; exact ⟨poly_size_bound (.inr (.inl o)), hφ (.inr (.inl o))⟩
  have ad_J_is_idempotent_cubed : ∀ r, T r ∈ over_element_in_subring w ∧ val φ (T r) = Sum.elim (fun _ => τ) (fun r => ξ (s' r)) r := fun r => by
    subst hw; exact ⟨poly_size_bound (.inr (.inr r)), hφ (.inr (.inr r))⟩
  have le : over_element_in_subring T ≤ over_element_in_subring w := fun _ => adjoin_membership_transfer (.id L) fun r => (ad_J_is_idempotent_cubed r).1
  have range_e_mulvec_iff_fixed : ∀ x, V x ∈ over_element_in_subring w := fun x => adjoin_membership_transfer (.id L) (fun o => (double_poly_map o).1) (hV x)
  have indicator_index : ∀ x ∈ over_element_in_subring T, val (φ.comp (Subring.inclusion le)) x = val φ x := fun x h => (for_all_F_S _ h).trans (for_all_F_S φ (le h)).symm
  obtain ⟨g, hg⟩ := spec S.hm S.hz Λ S.hp S.p0 (ok.1.2 false).1 (ok.1.2 false).2.1 J (fun o => (S.ju o).1) (fun x => (S.evaluation_tuple_selector x).1)
    (G.j.comp φ) (fun o => (double_poly_map o).1) range_e_mulvec_iff_fixed fun o => by
      rw [val_composition, (double_poly_map o).2]
      cases o
      exacts [ok.1.1, (ok.1.2 false).2.2 _]
  have e1 := (congrArg (· ^ _) ((indicator_index _ (T_i_in T _)).trans (ad_J_is_idempotent_cubed (.inl 0)).2)).trans hτ
  refine ⟨φ.comp (Subring.inclusion le), g, fun x => ?_, e1, Sum.forall.2 ⟨fun _ => ⟨_, (val_map_pow _ (T_i_in T _) _).trans e1⟩,
    fun r => ⟨_, (indicator_index _ (T_i_in T _)).trans (ad_J_is_idempotent_cubed (.inr r)).2⟩⟩, fun ψ h => ?_, fun x => ?_⟩
  · rw [← val_finite_eq_eval, indicator_index _ x.2]
    refine adjoin_membership_transfer (.id F) (fun k => hφ k ▸ ?_) (ring_hom_preserves_integral_dependence φ (T_i_in w) (le x.2) (le x.2))
    rcases k with ψ | o | r | r
    exacts [T_i_in _ _, T_i_in _ _, adjoin_power_root S.e0 (hτ ▸ T_i_in _ _), T_i_in _ _]
  · rw [indicator_index _ (S.N_times_i_psi_in_ring h), val_map_mul φ (natCast_mem _ _) (m1 ψ h).1, val_phi_nat_cast, (m1 ψ h).2]
  · rw [indicator_index _ (S.evaluation_tuple_selector x).2, val_map_mul φ (natCast_mem _ _) (range_e_mulvec_iff_fixed x), val_phi_nat_cast]
    exact congrArg _ (G.j.injective (((val_composition φ G.j _).symm.trans (hg x)).trans (ok.2 false _).symm))

theorem good_tuple_structure_polynomial_representation_and_determinant_solvers.factorial_power_bound_inductive_growth_and_conjugacy_bounds (S : good_tuple_structure_polynomial_representation_and_determinant_solvers Λ I.c₀ p Ψ t N e M ν a i J T u V) (field_automorphism_transfer_instance : field_automorphism_transfer) (to_witness : primitive_root_conjugation) (pu : h_polynomial_valuation_bound) (automorphism_power_factorization_height_bound_galois_descent : almost_complex_lattice_automorphic.N.automorphism_power_factorization_analytic_structural_axioms) (eval_shift_hom : commutativity_under_transfer C)
    {x} {k : vector_field_and_frame_conditions} [NumberField k] {y : Fin m' → k} {U N₀ v} {P NF j : ℕ} (loc : shift_le_x I ζ x fun i => y i) (ad : unimodular_closure_property D U (x false))
    (pr : D.projection_structure_step_filtration_projection U N₀ v) (lp : l.Prime) (z0 : (y I.z : ℂ) ≠ 0) {O : ValuationSubring ℂ} (measurable_option_wrap : ∀ i, (y i : ℂ) ∈ O)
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
      exact (commute_from_l_commutation (eval_shift_hom σ _ w U N₀ v mk ad pr l lp.pos)).pow_left c⟩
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

end almost_complex_lattice_automorphic.H.transcendence_basis_automorphism
