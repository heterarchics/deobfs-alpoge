module

public import Proofs.foldl_distance_bound
public import Proofs.galois_valuation_combining
public import Proofs.modular_approximation_bounds
public import Proofs.modular_approximation_decomp
public import Proofs.cone_distance_bound
public import Proofs.perm_group_action_commutes
public import Proofs.basis_projection_commutation

@[expose] public section

open scoped NNReal BigOperators NumberField

noncomputable section

namespace spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds

open additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem main_approximation_theorem_sieve_cone_convolution_main_constructions (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (h7 : 7 ≤ (P : ℕ)) {n r : ℕ} [NeZero ((P : ℕ) ^ n)]
    {ν Θ : Type} [Fintype ν] [DecidableEq ν] [Fintype Θ] {S : ℝ} (hS : 100 ≤ S) {q₁ : ℕ} [NeZero q₁]
    (hq₁ : ((P : ℕ) : ℝ) ^ n * S ^ 80 ≤ q₁)
    (hcard : (Fintype.card ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S)
    (X : Fin (r + 1) × ν → product_finite_type → vec_mod_q w.D q₁) {T : product_finite_type → Θ} (hU : uniform_random_variable (shifted_pair (fun o x => X x o) T))
    (hH : H (shifted_pair (fun o x => X x o) T) ≤ S ^ 2) (B : Fin (r + 1) → partition_block)
    (hB : ∀ l, (B l).Is (shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o))
    (hoff : ∀ l, (B l).is_compatible_with fun o (x : {x : Fin (r + 1) × ν // l ≤ x.1}) => X x o) :
    ∃ (F : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
      (Q : Fin (r + 1) × ν → product_finite_type → w.D → Fin (q₁ / (P : ℕ) ^ n)),
      w.evasion_condition_field_sieve_construction_2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁) F (fun x => w.twisted_module_map 1 (X x)) ∧
      uniform_random_variable (shifted_pair (shifted_pair (fun o i => F i o) fun o x => Q x o) T) ∧
      ∀ (A : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0), (∀ i, decreasing_truncated_sequence_prop n (A i)) →
      ∀ ϱ : ℝ≥0, (ϱ : ℝ) ≤ S → (∀ i, ∀ μ ∈ entropy_decomposition_determinant.module_map_teichmuller.open_interval_one_to_p (P : ℕ), A i 0 μ ≤ ϱ) →
      ∀ (u : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ)
        (φ : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → Θ → ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n)) →
          (Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)) → ZMod ((P : ℕ) ^ n)),
        (∀ i t (Y Y' : (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n))
          (R R' : Fin (r + 1) × ν → w.D → Fin (q₁ / (P : ℕ) ^ n)),
          (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → R x = R' x) → φ i t Y R = φ i t Y' R') →
        dist (foldl_step_construction (w.A.res P) B ϱ (w.omega_is_good.cone_module_from_family P n A fun i o =>
            (u i : ZMod ((P : ℕ) ^ n)) * F i o + φ i (T o) (fun j => F j o) fun x => Q x o))
          (w.omega_is_good.cone_module_from_family P n A F) ≤ 6 * (r + 1) * S ^ (-13 : ℝ) := by
  classical
  haveI := (w.core P).dense
  set m : ℕ := (P : ℕ) ^ n with hm
  have h_pow_bound_34 : (1 : ℝ) ≤ S ^ 80 := one_le_pow₀ (by linarith)
  have integrality_iff_real_cast : m ≤ q₁ := by
    have h : (m : ℝ) ≤ q₁ := by
      calc (m : ℝ) = ((P : ℕ) : ℝ) ^ n := by simp [hm]
        _ ≤ ((P : ℕ) : ℝ) ^ n * S ^ 80 := le_mul_of_one_le_right (by positivity) h_pow_bound_34
        _ ≤ q₁ := hq₁
    exact_mod_cast h
  obtain ⟨F₀, Q, affine_theta_formula, hX⟩ := modular_approximation_decomposition (ι := Fin (r + 1) × ν) (D := w.D) (m := m) integrality_iff_real_cast hU
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.basis_poly_term 1) poly_ring) := w.bijectivity_of_composed_map hP n
  let obtain_divisibility : vec_mod_q w.D m ≃ ((L ≃ₐ[ℚ] L) → ZMod m) := Equiv.ofBijective _ hb
  refine ⟨fun i o => obtain_divisibility (F₀ i.1 o) i.2, Q, ⟨?_, ?_⟩, ?_, ?_⟩
  · convert bijective_basis_map_preserves_surjectivity (w.basis_poly_term 1) poly_ring hb affine_theta_formula.fst_2.fst_2 using 1 <;> first | rfl | exact Subsingleton.elim _ _ | skip
  · intro α τ'
    have hrd : ∀ a, w.sieve_map_definition P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP]; rfl
    have hsub : ∀ o, obtain_divisibility (F₀ α o) τ' ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X α) o) →
        ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠ (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ) := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have y_in_orbit : F₀ α o = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        have h := congrArg (fun z : ℤ => (z : ZMod m)) (hc j)
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val] at h
        rw [Int.cast_natCast]
        exact h.symm
      show basis_evaluation_map (w.basis_poly_term 1) poly_ring (F₀ α o) τ' = _
      rw [y_in_orbit, hrd]
      simp only [basis_evaluation_map, poly_ring, main_construction_data_additive_combinatorics_sieve.twisted_module_map, additive_combinatorics_sieve.Field.lift_vec_to_O, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc probability_x (fun o => obtain_divisibility (F₀ α o) τ' ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X α) o))
        ≤ probability_x (fun o => ∃ j : w.D, (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) :=
          MeasureTheory.measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, probability_x (fun o => (((X α o j).val : ℕ) : ℤ) ≠
            (((F₀ α o j).val : ℕ) : ℤ) + (m : ℤ) * ((Q α o j : ℕ) : ℤ)) := outer_measure_subadditivity.outer_measure_subadditivity_2 _
      _ ≤ ∑ _j : w.D, (m : ℝ) / q₁ := Finset.sum_le_sum fun j _ => hX α j
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q₁ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · let lift_upper_half_plane : (Fin (r + 1) × ν → vec_mod_q w.D m) ≃ ((Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m) :=
      (Equiv.piCongrRight fun _ => obtain_divisibility).trans (Equiv.curry _ _ _).symm
    have h := independent_family_measure.indep_equiv_map affine_theta_formula ((lift_upper_half_plane.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _))
    convert h using 1 <;> first | exact Subsingleton.elim _ _ | (funext o; rfl) | rfl
  · intro A hA ϱ h_coe_to_nnreal_le h_kernel_cond u φ hφ
    have g_lt_encard : ∀ E : product_finite_type → (Fin (r + 1) × ν) × (L ≃ₐ[ℚ] L) → ZMod m,
        w.omega_is_good.cone_module_from_family P n A (fun i o => E o i) = (w.omega_is_good.core P).core_morphism_map (additive_combinatorics_sieve.Cone.cone_module_from_family (w.omega_is_good.sys P h7) n A E) := by
      intro E
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.cone_module_from_family, additive_combinatorics_sieve.Cone.cone_module_from_family, additive_combinatorics_sieve.core_linear_map]
      congr 1
      funext i
      simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
    have hL : ∀ l : Fin (r + 1), Loc (shifted_pair T fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => X x o) :=
      fun l => hU.1.comp (fun z : (Fin (r + 1) × ν → vec_mod_q w.D q₁) × Θ =>
        (z.2, fun x : {x : Fin (r + 1) × ν // x.1 < l} => z.1 x.1))
    have e1 := g_lt_encard fun o i =>
      (u i : ZMod m) * obtain_divisibility (F₀ i.1 o) i.2 + φ i (T o) (fun j => obtain_divisibility (F₀ j.1 o) j.2) fun x => Q x o
    have e2 := g_lt_encard fun o i => obtain_divisibility (F₀ i.1 o) i.2
    simp only [] at e1 e2 ⊢
    rw [e1, e2]
    erw [← basis_projection_commutation.commutation_of_multi_basis_projection (w.omega_is_good.core P) B hB hL, (w.omega_is_good.core P).core_map_is_isometry.dist_eq]
    exact cone_distance_bound_sieve_cone_convolution_main_constructions_2 (w.omega_is_good.sys P h7) hS hq₁ hcard X hU hH B hB hoff F₀ Q affine_theta_formula hX obtain_divisibility A hA ϱ h_coe_to_nnreal_le h_kernel_cond u φ hφ

end spectral_character_approximation.is_rat_approximation_projection_norm_quasirandom_bounds
