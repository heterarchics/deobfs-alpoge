import Proofs.height_bound_tower_inequality

set_option autoImplicit false
noncomputable section
namespace good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
open matrix_quadratic_form_bounds theta_series_lie_algebra matrix_quadratic_form_bounds.linear_recurrence_and_polynomial_bounds
open approximation_growth_bounds (growth_param_conditions iterated_power_tower_bounded_height_finiteness E Le)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation (vector_field_and_frame_conditions ht normalized_log_discriminant_height_bounds_and_theta_series_approximation p_adic_condition)
open theta_series_lie_algebra.height_bounds_and_theta_series_approximation.ultrametric_germ_davenport

section
variable {γ γ' ν Φ F : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype Φ] [Field F] {X Y Y' : ℕ} {κ : γ → F} {x : ν → F}
theorem height_monotone_in_lattice {κ' : γ' → F} (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') : param_growth Y' κ' x ≤ param_growth Y κ x :=
  fun _ h => mem_set_precompose_generalized h l hκ id
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem nat_literal_bound (κ : γ → F) (η : γ' → F) : Set.range κ ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inl i, e⟩
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem threshold_count (κ : γ → F) (η : γ' → F) : Set.range η ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inr i, e⟩
theorem finrank_invariance_under_extension [CharZero F] {y : Φ → F} (h : good_tuple_structure_polynomial_representation_and_determinant_solvers X Y (Sum.elim κ (Sum.elim x y)))
    (inj : ∀ φ, Sum.elim (0 : ν → F) φ ∈ param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ (Sum.elim x y) → φ = 0) :
    Module.finrank F (param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ (Sum.elim x y)) = Module.finrank F (param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x) := by
  have r : ∀ v ∈ param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ (Sum.elim x y), v ∘ .inl ∈ param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x := fun v h => by
    have := mem_set_precompose_generalized h le_rfl subset_rfl Sum.inl
    rwa [Sum.elim_comp_inl] at this
  let f : param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ (Sum.elim x y) →ₗ[F] param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ x :=
    ⟨⟨fun v => ⟨v.1 ∘ .inl, r _ v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => ?_, fun w => ?_⟩).finrank_eq
  · have e' : v.1 = Sum.elim (0 : ν → F) (v.1 ∘ .inr) := funext (Sum.rec (congrFun (congrArg Subtype.val e)) fun _ => rfl)
    exact Subtype.ext (e'.trans (by rw [inj (v.1 ∘ .inr) (by rw [← e']; exact v.2)]; exact Sum.elim_zero_zero))
  · obtain ⟨φ, a⟩ := h.extension_height_bounds_and_homogenization w.2
    exact ⟨⟨_, height_monotone_in_lattice h.le subset_rfl a⟩, rfl⟩
end

theorem fourteen_over_lo_bound {X K j K' : ℕ} {h S B : ℝ} (hX : growth_param_conditions X) (a : h ≤ iterated_power_tower_bounded_height_finiteness K (iterated_power_tower_bounded_height_finiteness j X) * S) (b : S ≤ iterated_power_tower_bounded_height_finiteness 3 X * B) (e_base_sequence : 0 ≤ B)
    (l : K + j + 4 ≤ K') : h ≤ iterated_power_tower_bounded_height_finiteness K' X * B := by
  have : iterated_power_tower_bounded_height_finiteness K (iterated_power_tower_bounded_height_finiteness j X) * iterated_power_tower_bounded_height_finiteness 3 X ≤ iterated_power_tower_bounded_height_finiteness K' X := ((Le.mul (j := K + j + 3) (fun _ => (approximation_growth_bounds.polynomial_ring_hom_composition _ _ _).trans_le
    (approximation_growth_bounds.iterated_op_monotone (by omega) X)) fun _ => approximation_growth_bounds.iterated_op_monotone (by omega) X) hX).trans (approximation_growth_bounds.iterated_op_monotone l X)
  refine (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) e_base_sequence

theorem vanishing_on_complement_implies_zero_height_bounds_and_homogenization {g r M n : ℕ} {k : vector_field_and_frame_conditions} {X α : Type} [Fintype X] {D : bound_predicate g r M k X α} {W : Submodule k (D.combined_index_type_admissible_pair_data_bundle → k)}
    {d : Fin n → D.combined_index_type_admissible_pair_data_bundle → k} (hn : n = Module.finrank k W) (hd : ∀ i, d i ∈ W) (b : D.analytic_set_structure d) {u} (hu : u ∈ W)
    (h0 : ∀ p, u (D.c₀, .inl p) = 0) : u = 0 := by
  obtain ⟨I, hI⟩ := b
  let f : W →ₗ[k] Fin n → k := ⟨⟨fun v j => D.saturation_set v (I j), fun _ _ => funext fun j => by
    simp [bound_predicate.saturation_set, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun j => by
      simp [bound_predicate.saturation_set, Finset.mul_sum, mul_left_comm]⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by rw [← hn, Module.finrank_fin_fun])).2
    fun w => ⟨∑ i, w i • ⟨d i, hd i⟩, funext fun j => by
      have : ∀ i, f ⟨d i, hd i⟩ j = (1 : Matrix _ _ k) j i := congrFun (congrFun hI j)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, this]
      simp [Matrix.one_apply]⟩
  exact congrArg Subtype.val ((injective_iff_map_eq_zero f).1 this ⟨u, hu⟩ (funext fun j => by simp [f, bound_predicate.saturation_set, h0]))

attribute [local irreducible] approximation_growth_bounds.E approximation_growth_bounds.iterated_power_tower_bounded_height_finiteness in
theorem index_type_constructor (neg_j_times_tau : H.number_field_height_bound_height_growth_bounds_2 (iterated_power_tower_bounded_height_finiteness 20)) (t0 : torus_eigenvalue_factorization_condition) (inv_gamma_mul_eq_one : closure_under_extension) (t2 : logarithmic_derivative_formula) (en : uniqueness_claim) (property_B_monotone_in_R : spectral_character_approximation) (block_extract_lower_right : galois_orbit_coverage) : reduction_and_galois_descent := by
  intro g r M k _ X α _ _ _ _ D N _ ok _ t hW
  obtain ⟨p1, p2, -⟩ := height_module_rank_nonneg k hW
  have two_pow_le_ack_three : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hN := ok.tower_one_lower_bound
  have c0 := ok.card
  have c1 : Fintype.card D.Φ ≤ Fintype.card D.combined_index_type_admissible_pair_data_bundle :=
    Fintype.card_le_of_injective (Prod.map id .inr) (Function.injective_id.prodMap Sum.inr_injective)
  have c2 : Fintype.card (coefficient_sum_type g r M) + Fintype.card X ≤ Fintype.card D.combined_index_type_admissible_pair_data_bundle :=
    Fintype.card_sum.ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective D.c₀))
  have abs_le_one_cases : Fintype.card (α ⊕ Option (Fin 4 × separating_model_data g M)) ≤ Fintype.card (α ⊕ has_base_supp g r M X) := Fintype.card_le_of_injective
    (Sum.map id fun j => .inl (none, true, j)) (Function.injective_id.sumMap fun _ _ e => by simpa using e)
  obtain ⟨n, hn⟩ : ∃ n, n = iterated_power_tower_bounded_height_finiteness 9 N := ⟨_, rfl⟩
  have exists_le_A_k_R : N ≤ n := hn ▸ approximation_growth_bounds.iterate_extensive 9 N
  have to_onnf_abbrev : ∀ {X : ℕ} {a b B : ℝ}, n ≤ X → a + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k) ≤ B → 0 ≤ B → b ≤ iterated_power_tower_bounded_height_finiteness 9 N * B →
      a + b + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k) ≤ iterated_power_tower_bounded_height_finiteness 3 X * B := fun {X a b B} l h1 h2 h3 => by
    have : ((1 + n : ℕ) : ℝ) ≤ iterated_power_tower_bounded_height_finiteness 3 X := Nat.cast_le.2 ((show Le 3 X (1 + n) by with_reducible_and_instances repeat' first | exact .le_of_le_R le_rfl | exact .le_of_le_R ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .self_2 (by omega)) ((hN.mono exists_le_A_k_R).mono l))
    rw [← hn] at h3
    push_cast at this
    nlinarith
  have key : ∀ ρ (γ : Type) [Fintype γ] (κ : γ → k) P, Set.range D.int_matrix_to_ring_hom ⊆ Set.range κ → Fintype.card γ + ρ * (2 * N) ≤ n →
      n ≤ P → Module.finrank k (param_growth P κ D.x) < ρ →
      ht D.x ≤ iterated_power_tower_bounded_height_finiteness (iterated_power_tower_bounded_height_finiteness (99 * ρ) n) P * (ht κ + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k)) := by
    intro ρ
    induction ρ with
    | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ ρ ih =>
    intro γ _ κ P hκ h_left_kernel_2 prime_count_in_interval rk
    rw [Nat.succ_mul] at h_left_kernel_2
    have le_add_dup := approximation_growth_bounds.iterate_extensive (99 * ρ) n
    rw [mul_add 99, mul_one, add_comm _ 99, ← approximation_growth_bounds.polynomial_ring_hom_composition]
    generalize iterated_power_tower_bounded_height_finiteness (99 * ρ) n = a at ih le_add_dup ⊢
    generalize ρ * (2 * N) = m at ih h_left_kernel_2
    have fin : ∀ (γ : Type) [Fintype γ] (κ : γ → k) P (W : Submodule k _) δ Δ φ₀, Set.range D.int_matrix_to_ring_hom ⊆ Set.range κ →
        Set.range (D.saturation_set δ) ∪ Set.range (D.commutation_with δ φ₀ D.c₀) ⊆ Set.range κ → Fintype.card γ + m + N ≤ n → n ≤ P →
        Module.finrank k W < ρ + 1 → param_growth P κ D.x ≤ W → δ ∈ W → δ ≠ 0 → D.topologically_nilpotent_approx δ Δ →
        (∀ φ, Sum.elim δ φ ∈ param_growth P κ (Sum.elim D.x (D.d_dx2 δ)) → φ = φ₀) →
        ht D.x ≤ iterated_power_tower_bounded_height_finiteness (a + 4 + 44 * 2 ^ n) P * (ht κ + (normalized_log_discriminant_height_bounds_and_theta_series_approximation k + t + Module.finrank ℚ k)) := by
      intro γ _ κ P W δ Δ φ₀ h1 h2 h3 h4 h5 reduction_coordinate_height_dichotomy h7 z_sub_x_ne_zero h_sub_ne_zero un
      have cc : Fintype.card (γ ⊕ D.combined_index_type_admissible_pair_data_bundle ⊕ D.Φ) ≤ n := by rw [Fintype.card_sum, Fintype.card_sum]; omega
      obtain ⟨X, x1, c0_prime_bound, s⟩ := approx_star (Sum.elim κ (Sum.elim D.x (D.d_dx2 δ))) 0 ((hN.mono exists_le_A_k_R).mono h4) (cc.trans h4)
      have l := x1.trans (approximation_growth_bounds.iterate_extensive 4 X)
      rcases ((height_monotone_in_lattice l subset_rfl).trans reduction_coordinate_height_dichotomy).eq_or_lt with e | e
      · obtain ⟨φ, b⟩ := s.extension_height_bounds_and_homogenization (e.ge h7)
        obtain rfl := un φ (height_monotone_in_lattice l subset_rfl b)
        exact absurd (en _ _ _ k _ _ _ D N κ ok h1 X _ δ Δ φ (hn ▸ h4.trans x1) s h_sub_ne_zero h2 b) z_sub_x_ne_zero
      · have := Submodule.finrank_lt_finrank_of_lt e
        refine (ih γ κ _ h1 (by omega) (h4.trans l) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
          (by linarith [height_of_finite_family_nonneg κ]))
        rw [approximation_growth_bounds.polynomial_ring_hom_composition, ← approximation_growth_bounds.polynomial_ring_hom_composition (a + 4)]
        exact approximation_growth_bounds.mono_right_2 _ (c0_prime_bound.trans (approximation_growth_bounds.iterated_op_monotone (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos cc)) P))
    obtain ⟨b, hb⟩ : ∃ b, b = (a + 4 + 44 * 2 ^ n + 8 + 99) * (2 ^ n + 1) := ⟨_, rfl⟩
    have ad_orthogonality : a + 4 + 44 * 2 ^ n + 8 + 99 ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have main_result_step_three : Fintype.card (γ ⊕ D.combined_index_type_admissible_pair_data_bundle) ≤ n := by rw [Fintype.card_sum]; omega
    refine (height_bound_injection neg_j_times_tau hW (κ := κ) (x := D.x) id (K := b + 17) ((hN.mono exists_le_A_k_R).mono prime_count_in_interval) main_result_step_three prime_count_in_interval
      (fun v _ e => by simpa using e) fun X Y B x1 s fr hB => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (approximation_growth_bounds.iterated_op_monotone ((show Le 99 a _ by rw [hb]; with_reducible_and_instances repeat' first | exact .le_of_le_R le_rfl | exact .le_of_le_R ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .self_2 (by omega)) ((hN.mono exists_le_A_k_R).mono le_add_dup)) P)) (by linarith [height_of_finite_family_nonneg κ]))
    have w_field_2 := prime_count_in_interval.trans x1
    have l := approximation_growth_bounds.iterate_extensive 4 X
    have germ_valuation_axioms : ht κ + 1 ≤ B := by linarith
    have e_base_sequence : 0 ≤ B := by linarith [height_of_finite_family_nonneg κ]
    replace rk := (Submodule.finrank_mono (height_monotone_in_lattice (x := D.x) (x1.trans l) (subset_refl (Set.range κ)))).trans_lt rk
    have mk_indexed_function := t0 _ _ _ k _ _ _ D N κ ok hκ X Y (exists_le_A_k_R.trans w_field_2) s
    by_cases z : param_growth (iterated_power_tower_bounded_height_finiteness 4 X) κ D.x = ⊥
    · refine ((ht_submultiplicative_embedding (Sum.elim κ D.x) Sum.inr_injective).trans (s.ht .inl fun v boolean_component_weight e => ?_)).trans (mul_le_mul
        (Nat.cast_le.2 (approximation_growth_bounds.iterated_op_monotone (by omega) X)) germ_valuation_axioms (by linarith [height_of_finite_family_nonneg (Sum.elim κ D.x ∘ .inl)]) (Nat.cast_nonneg _))
      have e' : v = Sum.elim (0 : γ → k) (v ∘ .inr) := funext (Sum.rec (congrFun e) fun _ => rfl)
      rw [e', show v ∘ .inr = 0 from z.le (membership_via_inclusion.2 (by rw [← e']; exact mem_set_monotone s.le boolean_component_weight))]
      exact Sum.elim_zero_zero
    rcases property_B_monotone_in_R _ _ _ k _ _ _ D N κ ok hκ _ B z mk_indexed_function fr germ_valuation_axioms with ⟨δ, d1, d2, d3, D4_vec_mul_injective, complex_sum_bounded_by⟩ | ⟨q, d, d1, d2, d3, D4_vec_mul_injective⟩
    · obtain ⟨Δ, hΔ⟩ := mk_indexed_function δ d1
      have z0 : (0 : k) ∈ Set.range (Sum.elim κ (D.d_dx2 δ)) := nat_literal_bound _ _ (hκ ⟨.inr (some (2, D.c₀.1 none)), rfl⟩)
      refine fourteen_over_lo_bound s.tower_one_lower_bound (fin _ (Sum.elim κ (D.d_dx2 δ)) _ _ δ Δ 0 (hκ.trans (nat_literal_bound _ _)) (by
        rw [d3, D4_vec_mul_injective]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact z0) (by rw [Fintype.card_sum]; omega) (w_field_2.trans l) rk
        (height_monotone_in_lattice le_rfl (nat_literal_bound _ _)) d1 d2 hΔ fun φ h => funext fun j => ?_) (by rw [ht_additive]; exact to_onnf_abbrev w_field_2 hB e_base_sequence complex_sum_bounded_by) e_base_sequence (by omega)
      have := h _ ((strong_pred_sub (.inr (.inr j)) (.inl (.inr j))).mono (le_trans (by norm_num) (s.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness 4))) (by simp)
      rw [det_divisible_sub, derivation_sum_on_variable, derivation_sum_on_variable] at this
      exact (sub_zero _).symm.trans this
    choose Δ hΔ using fun i => mk_indexed_function _ (d2 i)
    have matrix_left_inverse := hκ.trans (nat_literal_bound κ (D.saturation_set (d 0)))
    have inj : ∀ φ, Sum.elim (0 : D.combined_index_type_admissible_pair_data_bundle → k) φ ∈ param_growth (iterated_power_tower_bounded_height_finiteness 9 (iterated_power_tower_bounded_height_finiteness 4 X)) (Sum.elim κ (D.saturation_set (d 0))) (Sum.elim D.x (D.d_dx2 (d 0))) →
        φ = 0 := fun φ h => funext fun j => (mul_eq_zero.1 (congrFun (vanishing_on_complement_implies_zero_height_bounds_and_homogenization d1 d2 d3 (inv_gamma_mul_eq_one _ _ _ k _ _ _ D N κ ok hκ _ _ _ _ _ φ
          ((exists_le_A_k_R.trans w_field_2).trans l) (by omega) (d2 0) (hΔ 0) (Set.union_subset (nat_literal_bound _ _) (threshold_count _ _)) h) fun _ => rfl)
          (j.1, .inr j.2))).resolve_left fun e => Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (j.1.2 o))
            ((ok.x j.1 (.inr j.2)).symm.trans (congrArg Subtype.val e))
    rw [approximation_growth_bounds.polynomial_ring_hom_composition] at inj
    have choice_q_H_pi_bound := w_field_2.trans (approximation_growth_bounds.iterate_extensive (9 + 4) X)
    have cc : Fintype.card ((γ ⊕ coefficient_sum_type g r M) ⊕ D.combined_index_type_admissible_pair_data_bundle ⊕ D.Φ) ≤ n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
    refine fourteen_over_lo_bound s.tower_one_lower_bound (height_bound_injection neg_j_times_tau hW (κ := Sum.elim κ (D.saturation_set (d 0))) (x := Sum.elim D.x (D.d_dx2 (d 0))) .inl
      (K := a + 4 + 44 * 2 ^ n + 8) (s.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness (9 + 4)) cc choice_q_H_pi_bound
      (fun v boolean_component_weight e => ?_) fun X' Y' B' one_le_y_x s' fr' hB' => ?_)
      (by rw [ht_additive]; exact to_onnf_abbrev w_field_2 hB e_base_sequence D4_vec_mul_injective) e_base_sequence (by omega)
    · have e' : v = Sum.elim (0 : γ ⊕ coefficient_sum_type g r M → k) (Sum.elim (0 : D.combined_index_type_admissible_pair_data_bundle → k) (v ∘ .inr ∘ .inr)) :=
        funext (Sum.rec (fun i => congrFun e (.inl i)) (Sum.rec (fun i => congrFun e (.inr i)) fun _ => rfl))
      rw [e', inj (v ∘ .inr ∘ .inr) (membership_via_inclusion.2 (by rw [← e']; exact boolean_component_weight)), Sum.elim_zero_zero, Sum.elim_zero_zero]
    have m_divisible_by_three := one_le_y_x.trans (approximation_growth_bounds.iterate_extensive 4 X')
    have le := height_monotone_in_lattice (x := D.x) ((approximation_growth_bounds.iterated_op_monotone (by norm_num : 4 ≤ 9 + 4) X).trans m_divisible_by_three) (nat_literal_bound κ (D.saturation_set (d 0)))
    have h_c_prime : 0 ≤ B' := by linarith [height_of_finite_family_nonneg (Sum.elim κ (D.saturation_set (d 0)))]
    rcases le.eq_or_lt with e | e
    · choose φ hφ using fun i => s'.extension_height_bounds_and_homogenization (e.ge (d2 i))
      replace hφ := fun i => height_monotone_in_lattice s'.le subset_rfl (hφ i)
      obtain ⟨S, -, hS⟩ := t2 _ _ _ k _ _ _ D N _ ok matrix_left_inverse _ _ _ (hΔ 0) (threshold_count _ _) (height_monotone_in_lattice (hn ▸ choice_q_H_pi_bound.trans m_divisible_by_three) subset_rfl (hφ 0))
      have hγ := block_extract_lower_right _ _ _ k _ _ _ D N _ ok matrix_left_inverse _ B' q d φ (by
        rw [finrank_invariance_under_extension s' fun φ h => inj φ (height_monotone_in_lattice m_divisible_by_three subset_rfl h), e, d1]) (fun i => ⟨hφ i, _, hΔ i⟩) d3 (threshold_count _ _)
        (fun c => funext fun χ => Subtype.ext ((hS c χ).trans (hS _ χ).symm)) fr' (by linarith)
      refine fourteen_over_lo_bound s'.tower_one_lower_bound (fin _ (Sum.elim (Sum.elim κ (D.saturation_set (d 0))) (D.commutation_with (d 0) (φ 0) D.c₀)) _ _ _ _ (φ 0)
        (matrix_left_inverse.trans (nat_literal_bound _ _)) (Set.union_subset ((threshold_count _ _).trans (nat_literal_bound _ _)) (threshold_count _ _))
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (choice_q_H_pi_bound.trans m_divisible_by_three) rk ((height_monotone_in_lattice le_rfl (nat_literal_bound _ _)).trans le) (d2 0)
        (fun e => by obtain ⟨I, hI⟩ := d3; simpa [e, bound_predicate.saturation_set] using congrFun (congrFun hI 0) 0) (hΔ 0)
        fun ψ h => sub_eq_zero.1 (inj _ ?_)) (by rw [ht_additive]; exact to_onnf_abbrev (choice_q_H_pi_bound.trans one_le_y_x) hB' h_c_prime hγ) h_c_prime le_rfl
      convert height_monotone_in_lattice m_divisible_by_three subset_rfl (sub_mem (height_monotone_in_lattice le_rfl (nat_literal_bound _ _) h) (hφ 0)) using 1
      exact funext (Sum.rec (fun _ => (sub_self _).symm) fun _ => rfl)
    · have := Submodule.finrank_lt_finrank_of_lt e
      exact fourteen_over_lo_bound s'.tower_one_lower_bound (ih _ _ _ matrix_left_inverse (by rw [Fintype.card_sum]; omega) (choice_q_H_pi_bound.trans m_divisible_by_three) (by omega))
        (hB'.trans (le_mul_of_one_le_left h_c_prime (Nat.one_le_cast.2 (le_trans (by norm_num) (s'.tower_one_lower_bound.iterated_power_tower_bounded_height_finiteness 3))))) h_c_prime (by omega)
  have b : 65536 ≤ N := hN
  have bound_iterated : Fintype.card (α ⊕ Option (Fin 4 × separating_model_data g M)) ≤ N := by omega
  have k_leq_R_bound : Fintype.card D.combined_index_type_admissible_pair_data_bundle + 1 ≤ N := by omega
  have card_le_two_pow_T : iterated_power_tower_bounded_height_finiteness (99 * (Fintype.card D.combined_index_type_admissible_pair_data_bundle + 1)) n ≤ E 2 N := by
    rw [hn, approximation_growth_bounds.polynomial_ring_hom_composition]
    exact (approximation_growth_bounds.iterated_op_monotone (by omega) N).trans (approximation_growth_bounds.ultrafilter_prod hN (show Fintype.card D.combined_index_type_admissible_pair_data_bundle + 2 ≤ N by omega))
  refine (key (Fintype.card D.combined_index_type_admissible_pair_data_bundle + 1) _ D.int_matrix_to_ring_hom n subset_rfl (((show Le 9 N _ from .add (.le_of_le_R bound_iterated) (.mul (.le_of_le_R k_leq_R_bound)
    (.mul .rational_num_bound (.le_of_le_R le_rfl)))) hN).trans hn.ge) le_rfl (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq
    (Module.finrank_fintype_fun_eq_card k)))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith [height_of_finite_family_nonneg D.int_matrix_to_ring_hom]))
  exact ((approximation_growth_bounds.iterated_op_monotone card_le_two_pow_T n).trans (approximation_growth_bounds.mono_right_2 _ ((approximation_growth_bounds.iterate_extensive _ n).trans card_le_two_pow_T))).trans_eq (approximation_growth_bounds.E_succ_eq 2 N).symm

end good_triples_height.matrix_entry_bound_diophantine_approximation_bounds_7
