import Proofs.diophantine_height_equidistribution
import Proofs.triangular_lie_ideal
import Proofs.height_theta_series_approximation

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
open Matrix Module almost_complex_lattice_automorphic almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.data_bundle_almost_complex_lattice_automorphic almost_complex_lattice_automorphic.transfer_structure_congruence
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions scaling_factor_existence ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition inner_derivation_mod valuation_ring_contraction compatible_data flat_instance_indexed_norm_entropy_fiber quotient_ker_one_minus_sigma_mod_range)

def algebraic_integer_galois_stability_diophantine_height_equidistribution_3 : Prop := ∀ ζ : ℂ, IsAlgebraic ℚ ζ → ∃ N : ℕ, 0 < N ∧ ∀ O σ, valuation_ring_contraction O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ

section
variable {k : vector_field_and_frame_conditions} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ}
theorem wt_monotone (h : p_adic_condition k P s) (a : ∀ O, Q O → P O) (e : s ≤ s') : p_adic_condition k Q s' := fun S hS =>
  (h S fun v boolean_component_weight => (hS v boolean_component_weight).imp fun O c => ⟨a O c.1, c.2⟩).trans (mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _))
theorem valuation_subring_additive (wt : flat_instance_indexed_norm_entropy_fiber) (h : p_adic_condition k P s) (h' : p_adic_condition k P' s') (a : ∀ O, Q O → P O ∨ P' O) : p_adic_condition k Q (s + s') := by
  have := (wt k).1 Bool Finset.univ (fun i => cond i P P') (fun i => cond i s s') Q (by rintro (_ | _) -; exacts [h', h])
    fun O _ c => (a O c).elim (fun c => ⟨true, Finset.mem_univ _, c⟩) fun c => ⟨false, Finset.mem_univ _, c⟩
  simpa using this
theorem subfield_degree_bound {k' : vector_field_and_frame_conditions} (h : k' ≤ k) : ∃ _ : NumberField k', finrank ℚ k' ≤ finrank ℚ k :=
  have i := IntermediateField.inclusion_injective h
  have := FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap i
  ⟨NumberField.of_module_finite ℚ _, LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion h).toLinearMap) i⟩
theorem height_nonneg_diophantine_height_equidistribution : 0 ≤ normalized_log_discriminant_height_bounds_and_theta_series_approximation k := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
theorem height_of_finite_family_nonneg {κ : Type} [Fintype κ] (ξ : κ → k) : 0 ≤ ht ξ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
end

theorem rational_num_bound {r c c' W q A A' B L H d n t : ℝ} (height_zero_real : 0 ≤ r) (c0 : 0 ≤ c) (h_obtained_2 : 0 ≤ c') (q_bracket_bound : 1 ≤ q) (A1 : 1 ≤ A) (e_base_sequence : 0 ≤ B)
    (h_zero_smul : 0 ≤ L) (t0 : 0 ≤ t) (d1 : 1 ≤ d) (n0 : 0 ≤ n) (w : 2 * r * c + 2 + c' + n ≤ W) (hA : W * q ^ 3 * A ≤ A')
    (ht : t = r * H / A' + B) (h : H ≤ c * (L + (c' + 1) * (d * q) ^ 2 + q * t)) :
    q ^ 3 * t + n ≤ L / A + W * q ^ 3 * (d ^ 2 + B) := by
  have rc : 0 ≤ r * c := mul_nonneg height_zero_real c0
  have pm_identity : q ^ 2 ≤ q ^ 3 := pow_le_pow_right₀ q_bracket_bound (by omega)
  have ev_negation_identity : q ≤ q ^ 3 := le_self_pow₀ q_bracket_bound (by omega)
  have d2 : 1 ≤ d ^ 2 := one_le_pow₀ d1
  have rho_image_in_adjoin : q ^ 3 ≤ q ^ 3 * A := le_mul_of_one_le_right (by positivity) A1
  have a0 : 0 < A' := lt_of_lt_of_le (mul_pos (mul_pos (by linarith) (by positivity)) (by linarith)) hA
  obtain ⟨e, he⟩ : ∃ e, e = r * c / A' := ⟨_, rfl⟩
  have e0 : 0 ≤ e := he ▸ div_nonneg rc a0.le
  have e1 : 2 * e * (q ^ 3 * A) ≤ 1 := by
    rw [he, show 2 * (r * c / A') * (q ^ 3 * A) = 2 * r * c * (q ^ 3 * A) / A' by ring, div_le_one a0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((mul_assoc W _ _).ge.trans hA)
  obtain ⟨F, hF⟩ : ∃ F, F = (c' + 1) * (d * q) ^ 2 := ⟨_, rfl⟩
  have ackermann_13 : 0 ≤ F := by rw [hF]; positivity
  have solve_linear_system : F ≤ (c' + 1) * (q ^ 3 * d ^ 2) := by
    rw [hF, mul_pow, mul_comm (d ^ 2)]; gcongr
  rw [← hF] at h
  have h1 : t ≤ e * (L + F + q * t) + B := by
    refine ht.trans_le (add_le_add ?_ le_rfl)
    rw [he, div_mul_eq_mul_div, mul_assoc]; gcongr
  have e2 : 2 * e * q ≤ 1 := (mul_le_mul_of_nonneg_left (ev_negation_identity.trans rho_image_in_adjoin) (by positivity)).trans e1
  have g_inverse_lipschitz : 2 * e * q ^ 3 ≤ 1 := (mul_le_mul_of_nonneg_left rho_image_in_adjoin (by positivity)).trans e1
  have h2 : t ≤ 2 * e * (L + F) + 2 * B := by nlinarith [mul_le_mul_of_nonneg_right e2 t0]
  have h3 : 2 * e * q ^ 3 * L ≤ L / A := by
    rw [le_div_iff₀ (by linarith)]; nlinarith [mul_le_mul_of_nonneg_right e1 h_zero_smul]
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ q ^ 3 by positivity)
  have h5 := mul_le_mul_of_nonneg_right g_inverse_lipschitz ackermann_13
  have g : 1 ≤ q ^ 3 * d ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith) d2
  have reduction_coordinate_height_dichotomy := mul_le_mul_of_nonneg_right (show c' + 1 + n ≤ W by linarith) (show 0 ≤ q ^ 3 * d ^ 2 by positivity)
  have h7 := mul_le_mul_of_nonneg_right (show 2 ≤ W by linarith) (show 0 ≤ q ^ 3 * B by positivity)
  nlinarith [mul_le_mul_of_nonneg_left g n0]

theorem last_active_index (wt : flat_instance_indexed_norm_entropy_fiber) (h0 : quotient_ker_one_minus_sigma_mod_range) (f1 : bilinear_form_shift_operator.solve_linear_system) (un : algebraic_integer_galois_stability_diophantine_height_equidistribution_3) (matrix_conjugate : lie_lattice_transfer_property_matrix_quadratic_form_bounds) (m0 : galois_analytic_division_framework) (hK : K) (mk_indexed_function : relation_preservation_under_U) (inverse_determinant_scalar : global_height_bound_automorphic_transfer_framework) {S : zeta_measure_structure}
    (sz : satisfies_height_growth_bound S) (D : data_bundle_almost_complex_lattice_automorphic) : ∃ W : ℕ, ∀ y y' x (k₀ k : vector_field_and_frame_conditions) [NumberField k₀] [NumberField k] b (Q : Finset (vec_2 D.n ℝ))
      (A A' B q : ℝ), (S.C D).monotone_predicate_le k₀ y → k₀ ≤ k → (S.C D).monotone_predicate_le k y' → D.stewart_theorem_identity b x → y ∈ D.shifted_set b x →
      (∀ σ u, (S.C D).is_Galois_equivariant_pair σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).is_Galois_equivariant_pair σ x x' v) →
      (∀ x' (k : vector_field_and_frame_conditions) [NumberField k] ξ, conjugate_root_condition (S.C D) x k ξ → (S.C D).monotone_predicate_le k x' → p_adic_condition k (fun O => H.diophantine_triple_conditions (S.C D) x O ∨
        (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 x)) (scaling_factor_existence ((S.C D).θ 3 x')) O ∧ x' ∉ jet_universe_contains_special_set (D.tag_of 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ jet_universe_contains_special_set (D.tag_of 3) (D.shifted_set b x) ∨
        p_adic_condition k (inner_derivation_mod (scaling_factor_existence ((S.C D).θ 3 y)) (scaling_factor_existence ((S.C D).θ 3 y'))) (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  obtain ⟨c₂, sz⟩ := sz D
  obtain ⟨c₃, inverse_determinant_scalar⟩ := inverse_determinant_scalar
  have iterate_f_bound := @valuation_comap_le D
  set C := S.C D with hC
  obtain ⟨cartan_matrix_condition, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨N, triangular_action_conditions, un⟩ := un _ hζ
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have height_zero_real : 0 ≤ r := by rw [hr]; positivity
  refine ⟨⌈2 * r * |c₂| + 2 + |c₃| + Real.log N⌉₊, fun y y' x k₀ k _ _ b Q A A' B q i₀ ceil_t_pow i' commutator_defect_with_ab hy hQ max_distance A1 mem_A_zero_iff e_base_sequence hq hA => ?_⟩
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := commutator_defect_with_ab.1.1
  let ρ := fun z => scaling_factor_existence (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := fixed_element_existence m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, theta3_sigma_compatibility h m'⟩
  have germ_at_zero : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have h_main_conjunction : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((germ_at_zero σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ h_main_conjunction
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, vec_val_fin_to_nat_valued⟩ := subfield_degree_bound (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : vector_field_and_frame_conditions) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.monotone_predicate_le E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg height_zero_real (height_of_finite_family_nonneg _)) mem_A_zero_iff) e_base_sequence
  have R : ∀ (E : vector_field_and_frame_conditions) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      p_adic_condition E (fun O => H.diophantine_triple_conditions C x O ∨ inner_derivation_mod (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine wt_monotone (max_distance z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((theta3_eq_iff_orbit hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (cartan_matrix_condition.model.ne x hx) fun _ => rfl).2.trans ?_) mem_A_zero_iff) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (cartan_matrix_condition.model.ne x hx) fun _ => rfl).1 height_zero_real
  have int_to_rat_coe : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast vec_val_fin_to_nat_valued.trans d₁) (mul_le_mul (Nat.cast_le.2 (subfield_degree_bound ceil_t_pow).2) ((le_add_of_nonneg_right zero_le_one).trans int_to_rat_coe)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := inverse_determinant_scalar k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ compatible_data k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ h_main_conjunction σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := germ_at_zero σ a
    rw [← e] at h ne ⊢
    exact wt_monotone (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (wt_monotone (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have g_inverse_lipschitz : ht ξ ≤ |c₂| * (normalized_log_discriminant_height_bounds_and_theta_series_approximation k₀ + (|c₃| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg height_nonneg_diophantine_height_equidistribution t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self c₃) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ compatible_data k₀ (ρ x) \ {ρ x}))) le_rfl).trans int_to_rat_coe) t0
    linarith
  let pure_shimura_bounds_composite_structure : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, c_k_in_T, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, pure_shimura_bounds_composite_structure σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, pure_shimura_bounds_composite_structure σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨integer_matrix_one, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (integer_matrix_one.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have eventually_property_c_at_top := (wt k).1 _ (T.filter fun η => ∃ σ, pure_shimura_bounds_composite_structure σ ∧ η = fun i => σ (ρ x i)) (fun η => inner_derivation_mod (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, valuation_ring_contraction O σ ∧ pure_shimura_bounds_composite_structure σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := theta3_sigma_compatibility s.1 m
      obtain ⟨E, _, l, lifted_point_value, E_in_algebra⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨h_main_conjunction τ fun a ha => h a (ceil_t_pow ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (lifted_point_value.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le c_k_in_T)))))) (wt_monotone (R E (ceil_t_pow.trans l)
          (fun i => E_in_algebra (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => E_in_algebra (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := fixed_element_existence m0 s.1 hx hx (o.symm.trans e)
      exact iterate_f_bound matrix_conjugate m0 hK mk_indexed_function commutator_defect_with_ab hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine wt_monotone (valuation_subring_additive wt eventually_property_c_at_top ((wt k).2.1 N triangular_action_conditions) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (rational_num_bound height_zero_real (abs_nonneg _) (abs_nonneg _) (by linarith) A1 e_base_sequence height_nonneg_diophantine_height_equidistribution t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) (Nat.le_ceil _) hA ht' g_inverse_lipschitz))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans c_k_in_T)).trans_eq (by ring)
end automorphic_transfer_framework.presentation_data_closed_sub_lattice_presentation
