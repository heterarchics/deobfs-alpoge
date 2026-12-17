import Proofs.equiv_polynomial_axioms
import Proofs.height_reduction_main
import Proofs.bounded_galois_extension
import Proofs.field_tower_height_bounds

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems.E
open MvPolynomial NumberField Module
open derivation_frame_existence (bounded_growth_embeddings size_bound_class)
open derivation_frame_existence.primcodable_structure (mollified_bound)
open derivation_frame_existence.approximation_valuation_bounds (comap_valuation_eq_one valuation_mul_eq_one_iff_polynomial_growth_valuation)


theorem main_implication_chain_main_implication_chain_5_4 : auxiliary_data_spectral_sl2_analytic → environment_bundle → gl_matrix_coefficient_bound → algebra_extension_valuation_bound → matrix_action_coefficient_bound → e_lattice_reduction_existence := by
  intro o option_elim_commutes_with_ring_hom ⟨c₃, k₃, h3⟩ ⟨c₄, k₄, h4⟩ ⟨c₆, h_coord_height, reduction_coordinate_height_dichotomy⟩
  obtain ⟨h_witness_38, h5_witness, h5⟩ := option_elim_commutes_with_ring_hom.galois_approx_prop
  have lower_half_digit := o.matrix_substitution_polynomial
  have sh := o.height_bound_14
  have gl_integral_lift := o.h_invariance_props
  have trace_ball := option_elim_commutes_with_ring_hom.computable_height_bound_3
  have A := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((option_elim_commutes_with_ring_hom.closure_under_arithmetic_2 f g).2 a b).1
  have P := fun {f g : ℕ → ℕ} (a : Computable f) (b : Computable g) => ((option_elim_commutes_with_ring_hom.closure_under_arithmetic_2 f g).2 a b).2.1
  refine ⟨fun σ => c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_witness_38 σ + (σ + σ + 4)) +
      ((8 + 2 * (σ * (σ * σ))) * c₆ σ + 1),
    A (A (A (P k₃ (A (P .id .id) (.const 1))) (P k₄ (A .id (.const 1)))) (A (A (A h_coord_height h_coord_height) h5_witness) (A (A .id .id) (.const 4))))
      (A (P (A (.const 8) (P (.const 2) (P .id (P .id .id)))) h_coord_height) (.const 1)), ?_⟩
  intro σ s N n d a b K _ _ F hσ ha hF M H hM H1 hG ⟨L, _, _, _, g, hL, hS⟩
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hY := one_le_mul_of_one_le_of_one_le a1 a2
  have hX := one_le_mul_of_one_le_of_one_le hY H1
  have l1 : H ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_left (zero_le_one.trans H1) hY
  have sum_type_cardinality_bound : (M : ℝ) * |(discr K : ℝ)| ≤ (M : ℝ) * |(discr K : ℝ)| * H := le_mul_of_one_le_right (zero_le_one.trans hY) H1
  beta_reduce
  generalize (M : ℝ) * |(discr K : ℝ)| * H = X₀ at hX l1 sum_type_cardinality_bound ⊢
  generalize hC : c₃ σ * (σ * σ + 1) + c₄ σ * (σ + 1) + (c₆ σ + c₆ σ + h_witness_38 σ + (σ + σ + 4)) = homogeneous_dynamical_system
  have equiv_fin_to_finsupp := fun {c : ℕ} (l : c ≤ homogeneous_dynamical_system) {x : ℝ} (p : 1 ≤ x) (q : x ≤ X₀) => (trace_ball c _ _ _ 0 x _ r1 p).2.2.1 l le_rfl q
  have natural_transform_pullback_morphism := fun {c : ℕ} (l : c ≤ homogeneous_dynamical_system) => (trace_ball 0 0 _ 0 c _ 0 r1 hX).2.1.trans (equiv_fin_to_finsupp l hX le_rfl)
  have C0prime_lower_bound : (2 : ℝ) ≤ mollified_bound homogeneous_dynamical_system (finrank ℚ K) X₀ := Nat.cast_ofNat.symm.trans_le (natural_transform_pullback_morphism (c := 2) (by omega))
  have x1 := one_le_two.trans C0prime_lower_bound
  have H2 : (1 : ℝ) ≤ mollified_bound (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ := hX.trans (trace_ball _ 0 _ 0 0 _ 0 r1 hX).1
  have H1_pi_plus_terms_le_exp_T : c₆ σ * H ^ c₆ σ ≤ mollified_bound (c₆ σ + (0 + c₆ σ) + 1) (finrank ℚ K) X₀ :=
    (mul_le_mul (trace_ball 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1 ((pow_le_pow_left₀ (zero_le_one.trans H1) (l1.trans (trace_ball 0 0 _ 0 0 _ 0 r1 hX).1) _).trans
      (trace_ball 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.2.2.2.1) (pow_nonneg (zero_le_one.trans H1) _)
      ((Nat.cast_nonneg _).trans (trace_ball 0 0 _ 0 (c₆ σ) _ 0 r1 hX).2.1)).trans (trace_ball _ _ _ 0 0 _ 0 r1 hX).2.2.2.1
  have h_norm_bound_6 : good_polynomial_structure_ideal_saturation_main_theorems n d a b (map (algebraMap K L) F) := ((gl_integral_lift s N n d a b K F).2 L _).2 hF
  have block_map := fun w => (((gl_integral_lift s N n d a b L _).1 h_norm_bound_6).1 w).1
  obtain ⟨t, ht, -, hT⟩ := (reduction_coordinate_height_dichotomy σ s N n d a b L _ hσ ha (block_map g) H H1).2 hS
  have hb' : (t : L) ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  rw [← ((lower_half_digit s N L _).2.2.2.1 d h_norm_bound_6.additive_map_vanishes_on_closure).2.1] at hT
  obtain ⟨h, algebra_extension_property_valuation_approximation_main⟩ : ∃ h : GL (Fin N) L, h.val = (t : L) • g.val := ⟨⟨(t : L) • g.val, (t : L)⁻¹ • (g⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩, rfl⟩
  rw [← algebra_extension_property_valuation_approximation_main] at hT
  replace hT := fun α => height_bounds_reduction.mono (hT α) H1_pi_plus_terms_le_exp_T
  obtain ⟨D, hD, h_divisor_exists_2, hW⟩ := h4 σ s N n d a b L _ hσ ha (block_map h) _ H2 hT
  obtain ⟨L', _, _, _, l_prime_exists, hL'⟩ := derivation_frame_existence.valuation_ring_units.ratio_in_field _ L le_rfl
  let _ : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L L' := .of_algebraMap_eq fun _ => rfl
  have : Module.Finite K L := Module.Finite.right ℚ K L
  have := Fintype.ofFinite (L →ₐ[K] L')
  obtain ⟨d1, d2⟩ := field_tower_bounds.card (L' := L') (N := N) hL (by omega)
  let ι := IsScalarTower.toAlgHom K L L'
  have z : ∀ p : (L →ₐ[K] L') × Fin N × Fin N,
      size_bound_class (mollified_bound homogeneous_dynamical_system (finrank ℚ K) X₀) (∑ k, ι ((h⁻¹).val p.2.1 k) * p.1 (h.val k p.2.2)) := by
    rintro ⟨τ, i, j⟩
    obtain ⟨E, _, _, _, _, ι', τ', e1, e2, hE⟩ := field_tower_bounds.computable_binary_composition_computable_function_closure_5 ι τ
    have q := ((sh E _).2.2 L' _).1.2 (field_tower_bounds.coefficient_bound_via_inverses lower_half_digit ι' τ' h F H2 hT (fun w => h3 σ s N n d a b E _ hσ ha
      (((gl_integral_lift s N n d a b L _).2 E _).2 (block_map h)) w _ H2) i j)
    simp only [map_sum, map_mul, e1, e2] at q
    have le := ((trace_ball (c₃ σ) (c₆ σ + (0 + c₆ σ) + 1) _ (finrank ℚ E) (σ * σ) _ 0 r1 hX).2.2.2.2.2.2.1 (by
      rw [← field_tower_bounds.is_scalar_tower_map K E, mul_comm]
      exact Nat.mul_le_mul_right _ (hE.trans (Nat.mul_le_mul d1 d1)))).1.trans (equiv_fin_to_finsupp (by omega) hX le_rfl)
    exact ⟨q.1.imp fun _ k => ⟨k.1, k.2.1.trans le, k.2.2⟩, fun e => (q.2 e).trans le⟩
  obtain ⟨u, u0, u1, primrec_snd_unpair⟩ := height_bounds_reduction.den d2 (zero_le_one.trans x1) z
  have hF' : good_polynomial_structure_ideal_saturation_main_theorems n d a b (map (algebraMap K L') F) := ((gl_integral_lift s N n d a b K F).2 L' _).2 hF
  let h' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (ι : L →+* L') h
  have phi_preserves_sum_condition : map (algebraMap L L') (matrix_substitution_polynomial h.val (map (algebraMap K L) F)) = matrix_substitution_polynomial h'.val (map (algebraMap K L') F) :=
    field_tower_bounds.map_subst_x lower_half_digit ι h.val F
  obtain ⟨γ, hγ⟩ := h5 σ N (by omega) K L' h' u (M * D) _ u0 (Nat.mul_pos hM hD)
    (fun w i j => ⟨primrec_snd_unpair ((w : L' →ₐ[K] L').comp ι, i, j), (z ((w : L' →ₐ[K] L').comp ι, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := valuation_mul_eq_one_iff_polynomial_growth_valuation O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := o.growth_implies_bound.1 L' O
    exact (o.unit_gl_preservation s N n d a b L' O _ 1 h' ha hF.pos hF'.additive_map_vanishes_on_closure (((o.stable_form_prop s N n d a b K _ F hF.additive_map_vanishes_on_closure).2.2
      (hG _ (comap_valuation_eq_one O _ _ (by rw [map_natCast]; exact v1)))).2.2 L' O rfl)
      (by rw [Units.val_one, C_1, one_mul, ← phi_preserves_sum_condition]; exact hW L' O v2)).2 rfl)
  obtain ⟨box_power, box_scalar_multiple⟩ := (trace_ball (c₄ σ) (c₆ σ + (0 + c₆ σ) + 1) _ _ _ _ 0 r1 hX).2.2.2.2.2.2.1 hL
  have period_matrix_col0 := field_tower_bounds.le_of_le_default C0prime_lower_bound (abs_nonneg (discr K : ℝ)) (equiv_fin_to_finsupp (c := h_witness_38 σ) (by omega) le_rfl hX)
    ((Nat.cast_le.2 hL').trans (box_scalar_multiple.trans (equiv_fin_to_finsupp (by omega) hX le_rfl))) u1 (h_divisor_exists_2.trans (box_power.trans (equiv_fin_to_finsupp (by omega) hX le_rfl)))
    (sum_type_cardinality_bound.trans (trace_ball homogeneous_dynamical_system 0 _ 0 0 _ 0 r1 hX).1)
  have period_matrix_col1 : mollified_bound homogeneous_dynamical_system (finrank ℚ K) X₀ ≤ mollified_bound homogeneous_dynamical_system (finrank ℚ K) X₀ ^ (8 + 2 * (σ * (σ * σ))) := le_self_pow₀ x1 (by omega)
  refine ⟨γ, fun α => ((sh K _).2.2 L' _).2.1 ?_⟩
  rw [← coeff_map, ((lower_half_digit s N K F).2.2.2.2.2.1 L' (algebraMap K L')).1, ← height_bounds_reduction.form_invariance_under_GL_change lower_half_digit h']
  refine height_bounds_reduction.mono ((reduction_coordinate_height_dichotomy σ s N n d a b L' _ hσ ha (((gl_integral_lift s N n d a b L' _).1 hF').1 h').1 _ (x1.trans period_matrix_col1)).1 _ (fun β => ?_)
    (fun i j => height_bounds_reduction.mono (hγ i j) period_matrix_col0) α) (le_trans ?_ (trace_ball homogeneous_dynamical_system 0 _ 0 _ _ 0 r1 hX).2.2.2.2.1)
  · rw [← phi_preserves_sum_condition, coeff_map]
    exact height_bounds_reduction.mono (field_tower_bounds.up (hT β) _) ((equiv_fin_to_finsupp (by omega) hX le_rfl).trans period_matrix_col1)
  · rw [← pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_right (natural_transform_pullback_morphism (by omega)) (pow_nonneg (zero_le_one.trans x1) _)

end ideal_saturation_main_theorems.E
