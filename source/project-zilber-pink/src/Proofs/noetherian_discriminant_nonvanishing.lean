module
public import Proofs.filtered_submodule_degree_2
public import Proofs.gaussian_theta_good_pair

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open Matrix Complex

variable {g : ℕ}

open bounded_height_framework.ring_localization_derivation

private theorem noether_normalization_denominator {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] {ι : Type*} (w : ι → A)
    (hint : ∀ a : A, ∃ ν : Polynomial (MvPolynomial ι ℂ), ν.Monic ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom a ν = 0) :
    ∃ y D : A, D ≠ 0 ∧ D ∈ Algebra.adjoin ℂ (Set.range w) ∧
      ∀ F : A, ∃ k : ℕ, D ^ k * F ∈ Algebra.adjoin ℂ (insert y (Set.range w)) := by
  classical
  let L := FractionRing A
  let K : IntermediateField ℂ L := IntermediateField.adjoin ℂ (Set.range (algebraMap A L ∘ w))
  have h_alg_map_in_e : ∀ r : ℂ, ∀ E : IntermediateField K L, algebraMap ℂ L r ∈ E := fun r E => by
    rw [IsScalarTower.algebraMap_apply ℂ K L]
    exact E.algebraMap_mem _
  have all_integral : ∀ a : A, IsIntegral K (algebraMap A L a) := by
    intro a
    obtain ⟨ν, hm, hν⟩ := hint a
    let ρ : MvPolynomial ι ℂ →+* K := (MvPolynomial.aeval fun i =>
      (⟨algebraMap A L (w i), IntermediateField.subset_adjoin ℂ _ ⟨i, rfl⟩⟩ : K)).toRingHom
    refine ⟨ν.map ρ, hm.map ρ, ?_⟩
    have hcomp : (algebraMap K L).comp ρ = (algebraMap A L).comp (MvPolynomial.aeval w).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_C, ρ]
        rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      · simp [ρ]
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, hν, map_zero]
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  have mem_adjoin : ∀ a : A, a ∈ Algebra.adjoin ℂ (s : Set A) := fun a => hs ▸ Algebra.mem_top
  let S : Set L := algebraMap A L '' (s : Set A)
  have cubic_diophantine_bound_for_helper_fn : ∀ a : A, algebraMap A L a ∈ IntermediateField.adjoin K S := by
    intro a
    induction mem_adjoin a using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin K _ ⟨x, hx, rfl⟩
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply]
      exact h_alg_map_in_e r _
    | add x z _ _ hx hz => rw [map_add]; exact add_mem hx hz
    | mul x z _ _ hx hz => rw [map_mul]; exact mul_mem hx hz
  have htop : IntermediateField.adjoin K S = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact div_mem (cubic_diophantine_bound_for_helper_fn a) (cubic_diophantine_bound_for_helper_fn b)
  have h_finite_6 : Finite S := (s.finite_toSet.image _).to_subtype
  have hfin : FiniteDimensional K L := by
    have := IntermediateField.finiteDimensional_adjoin (K := K) (S := S)
      (by rintro _ ⟨a, _, rfl⟩; exact all_integral a)
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have h_char_zero : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have h_char_zero_2 : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have h_finite_int_field : Finite (IntermediateField K L) :=
    Field.finite_intermediateField_of_exists_primitive_element K L (Field.exists_primitive_element K L)
  have aeval_scaling_homogeneous_norm_and_integral_dependence : ∀ (c : ℂ) (a : A), algebraMap A L (c • a) = algebraMap ℂ L c * algebraMap A L a := by
    intro c a
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have step : ∀ y a : A, ∃ c : ℂ, algebraMap A L y ∈ IntermediateField.adjoin K {algebraMap A L (y + c • a)} ∧
      algebraMap A L a ∈ IntermediateField.adjoin K {algebraMap A L (y + c • a)} := by
    intro y a
    obtain ⟨c, c', kernel_nonzero, heq⟩ := Finite.exists_ne_map_eq_of_infinite
      (fun c : ℂ => IntermediateField.adjoin K {algebraMap A L (y + c • a)})
    set E := IntermediateField.adjoin K {algebraMap A L (y + c • a)}
    have h1 : algebraMap A L (y + c • a) ∈ E := IntermediateField.mem_adjoin_simple_self K _
    have h2 : algebraMap A L (y + c' • a) ∈ E := by
      rw [heq]
      exact IntermediateField.mem_adjoin_simple_self K _
    have ha : algebraMap A L a ∈ E := by
      have hc : (c - c' : ℂ) ≠ 0 := sub_ne_zero.2 kernel_nonzero
      have : algebraMap A L a = algebraMap ℂ L (c - c')⁻¹ *
          (algebraMap A L (y + c • a) - algebraMap A L (y + c' • a)) := by
        rw [map_add, map_add, aeval_scaling_homogeneous_norm_and_integral_dependence, aeval_scaling_homogeneous_norm_and_integral_dependence, add_sub_add_left_eq_sub, ← sub_mul, ← map_sub, ← mul_assoc,
          ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
      rw [this]
      exact mul_mem (h_alg_map_in_e _ E) (sub_mem h1 h2)
    refine ⟨c, ?_, ha⟩
    have : algebraMap A L y = algebraMap A L (y + c • a) - algebraMap ℂ L c * algebraMap A L a := by
      rw [map_add, aeval_scaling_homogeneous_norm_and_integral_dependence, add_sub_cancel_right]
    rw [this]
    exact sub_mem h1 (mul_mem (h_alg_map_in_e c E) ha)
  have hgen : ∀ t : Finset A, ∃ y : A, ∀ a ∈ t,
      algebraMap A L a ∈ IntermediateField.adjoin K {algebraMap A L y} := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | insert b t _ ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨c, h1, h2⟩ := step y b
      refine ⟨y + c • b, fun a ha => ?_⟩
      rcases Finset.mem_insert.1 ha with rfl | ha
      · exact h2
      · exact (IntermediateField.adjoin_simple_le_iff.2 h1) (hy a ha)
  obtain ⟨y, hy⟩ := hgen s
  set Y := algebraMap A L y
  have hY : ∀ z : L, z ∈ Algebra.adjoin K {Y} := by
    intro z
    have hle : IntermediateField.adjoin K S ≤ IntermediateField.adjoin K {Y} := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact hy a ha
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (all_integral y).isAlgebraic]
    exact hle (htop ▸ IntermediateField.mem_top)
  let T : Subalgebra ℂ L := Algebra.adjoin ℂ (Set.range (algebraMap A L ∘ w))
  let U : Subalgebra ℂ L := Algebra.adjoin ℂ (insert Y (Set.range (algebraMap A L ∘ w)))
  have hTU : T ≤ U := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hQ : ∀ z ∈ Algebra.adjoin K {Y}, ∃ d ∈ T, d ≠ 0 ∧ d * z ∈ U := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, one_mem _, one_ne_zero, by rw [one_mul]; exact Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    | algebraMap k =>
      obtain ⟨r, hr, t, ht, hk⟩ := IntermediateField.mem_adjoin_iff_div.1 k.2
      by_cases height_of_finite_family_nonneg : t = 0
      · refine ⟨1, one_mem _, one_ne_zero, ?_⟩
        rw [IntermediateField.algebraMap_apply, hk, height_of_finite_family_nonneg, div_zero, mul_zero]
        exact zero_mem _
      · refine ⟨t, ht, height_of_finite_family_nonneg, ?_⟩
        rw [IntermediateField.algebraMap_apply, hk, mul_div_cancel₀ _ height_of_finite_family_nonneg]
        exact hTU hr
    | add x z _ _ hx hz =>
      obtain ⟨d₁, hd₁, hd_one, h₁⟩ := hx
      obtain ⟨d₂, hd₂, h_dvd_result, h₂⟩ := hz
      refine ⟨d₁ * d₂, mul_mem hd₁ hd₂, mul_ne_zero hd_one h_dvd_result, ?_⟩
      rw [show d₁ * d₂ * (x + z) = d₂ * (d₁ * x) + d₁ * (d₂ * z) by ring]
      exact add_mem (mul_mem (hTU hd₂) h₁) (mul_mem (hTU hd₁) h₂)
    | mul x z _ _ hx hz =>
      obtain ⟨d₁, hd₁, hd_one, h₁⟩ := hx
      obtain ⟨d₂, hd₂, h_dvd_result, h₂⟩ := hz
      refine ⟨d₁ * d₂, mul_mem hd₁ hd₂, mul_ne_zero hd_one h_dvd_result, ?_⟩
      rw [show d₁ * d₂ * (x * z) = (d₁ * x) * (d₂ * z) by ring]
      exact mul_mem h₁ h₂
  let j := IsScalarTower.toAlgHom ℂ A L
  have hj : ∀ a, j a = algebraMap A L a := fun _ => rfl
  have h_t_eq_2 : T = (Algebra.adjoin ℂ (Set.range w)).map j := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have eq_adjoin_map : U = (Algebra.adjoin ℂ (insert y (Set.range w))).map j := by
    rw [AlgHom.map_adjoin, Set.image_insert_eq, ← Set.range_comp]
    rfl
  have hA : ∀ F : A, ∃ d ∈ Algebra.adjoin ℂ (Set.range w), d ≠ 0 ∧
      d * F ∈ Algebra.adjoin ℂ (insert y (Set.range w)) := by
    intro F
    obtain ⟨d, hd, moller_character_formula, hdU⟩ := hQ _ (hY (algebraMap A L F))
    rw [h_t_eq_2] at hd
    rw [eq_adjoin_map] at hdU
    obtain ⟨d', hd', rfl⟩ := Subalgebra.mem_map.1 hd
    obtain ⟨u, hu, hu'⟩ := Subalgebra.mem_map.1 hdU
    refine ⟨d', hd', fun h0 => moller_character_formula (by rw [h0, map_zero]), ?_⟩
    have : d' * F = u := IsFractionRing.injective A L (by rw [map_mul, ← hj, ← hj u, hu'])
    exact this ▸ hu
  choose d h_moller_2 moller_character_formula hdU using hA
  set D := ∏ a ∈ s, d a
  have h_d_in_adjoin : D ∈ Algebra.adjoin ℂ (Set.range w) := prod_mem fun a _ => h_moller_2 a
  have hWU : Algebra.adjoin ℂ (Set.range w) ≤ Algebra.adjoin ℂ (insert y (Set.range w)) :=
    Algebra.adjoin_mono (Set.subset_insert _ _)
  refine ⟨y, D, Finset.prod_ne_zero_iff.2 fun a _ => moller_character_formula a, h_d_in_adjoin, fun F => ?_⟩
  induction mem_adjoin F using Algebra.adjoin_induction with
  | mem a ha =>
    refine ⟨1, ?_⟩
    show (∏ b ∈ s, d b) ^ 1 * a ∈ _
    rw [pow_one, ← Finset.mul_prod_erase s d ha, mul_comm (d a), mul_assoc]
    exact mul_mem (hWU (prod_mem fun b _ => h_moller_2 b)) (hdU a)
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm⟩ := hz
    refine ⟨k + m, ?_⟩
    rw [show D ^ (k + m) * (x + z) = D ^ m * (D ^ k * x) + D ^ k * (D ^ m * z) by ring]
    exact add_mem (mul_mem (pow_mem (hWU h_d_in_adjoin) _) hk) (mul_mem (pow_mem (hWU h_d_in_adjoin) _) hm)
  | mul x z _ _ hx hz =>
    obtain ⟨k, hk⟩ := hx
    obtain ⟨m, hm⟩ := hz
    refine ⟨k + m, ?_⟩
    rw [show D ^ (k + m) * (x * z) = (D ^ k * x) * (D ^ m * z) by ring]
    exact mul_mem hk hm

theorem nonvanishing_discriminant_evaluation {g M : ℕ} {c : ℝ} (hL : good_pair_condition_gaussian_theta_transformations_3 g c M) :
    ∃ δ : adjoin_theta_series_subalgebra g M, δ ≠ 0 ∧ ∀ φ : adjoin_theta_series_subalgebra g M →ₐ[ℂ] ℂ, φ δ ≠ 0 →
      ∃ x : invertible_matrix_opens g, x.1 none ≠ 0 ∧ ∀ F : adjoin_theta_series_subalgebra g M, φ F = F.1.1 x := by
  have := finite_type_main hL
  obtain ⟨N⟩ := nonempty_integral_frame hL
  have boolean_component_weight := integral_frame_structure.existence_of_monic_vanishing_polynomial hL N
  have group_convolution_form : ∀ i, N.four_point_cayley_matrix i ∈ adjoin_theta_series_subalgebra g M := fun i =>
    Subalgebra.sum_mem _ fun a _ =>
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (eisenstein_series_in_lattice M a)) _
  let w : extended_domain_as_option g → adjoin_theta_series_subalgebra g M := fun i => ⟨N.four_point_cayley_matrix i, group_convolution_form i⟩
  have h_aeval_eq_submodule : ∀ p, ((MvPolynomial.aeval w p : adjoin_theta_series_subalgebra g M) : localized_ring_gaussian_theta_transformations g) = MvPolynomial.aeval N.four_point_cayley_matrix p :=
    fun p => DFunLike.congr_fun (MvPolynomial.comp_aeval w (adjoin_theta_series_subalgebra g M).val) p
  have h_exists_poly : ∀ a : adjoin_theta_series_subalgebra g M, ∃ (ν : Polynomial (MvPolynomial (extended_domain_as_option g) ℂ))
      (δ : MvPolynomial (extended_domain_as_option g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
      Polynomial.eval₂ (MvPolynomial.aeval w).toRingHom a ν = 0 ∧
      ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
        ∃ x : invertible_matrix_opens g, (∀ i, (N.four_point_cayley_matrix i).1 x = w₀ i) ∧ a.1.1 x = y₀ := by
    intro a
    obtain ⟨ν, δ, hm, hδ, hν, hx⟩ := boolean_component_weight a.1 a.2
    refine ⟨ν, δ, hm, hδ, Subtype.val_injective ?_, hx⟩
    have hc : ((adjoin_theta_series_subalgebra g M).val : adjoin_theta_series_subalgebra g M →+* localized_ring_gaussian_theta_transformations g).comp
        (MvPolynomial.aeval w).toRingHom = (MvPolynomial.aeval N.four_point_cayley_matrix).toRingHom :=
      RingHom.ext fun p => h_aeval_eq_submodule p
    have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval w).toRingHom
      ((adjoin_theta_series_subalgebra g M).val : adjoin_theta_series_subalgebra g M →+* localized_ring_gaussian_theta_transformations g) a
    rw [hc] at this
    exact this.trans (hν.trans (ZeroMemClass.coe_zero _).symm)
  obtain ⟨y, D, hD0, h_denominator_bound, hk⟩ := noether_normalization_denominator w fun a =>
    let ⟨ν, _, hm, _, hν, _⟩ := h_exists_poly a
    ⟨ν, hm, hν⟩
  obtain ⟨ν, h_nu_bound_2, -, h_nu_exists, h_last_bound_5, last_component_5⟩ := h_exists_poly y
  have hN : AlgebraicIndependent ℂ N.four_point_cayley_matrix := N.pi_z_algebraically_independent
  have h_aeval_ne_zero_8 : MvPolynomial.aeval w h_nu_bound_2 ≠ 0 := fun h0 =>
    h_nu_exists (hN (by rw [← h_aeval_eq_submodule, h0, map_zero, ZeroMemClass.coe_zero]))
  have h_w_ne_zero : w none ≠ 0 := fun h0 => hN.ne_zero none (congrArg Subtype.val h0)
  refine ⟨D * MvPolynomial.aeval w h_nu_bound_2 * w none, mul_ne_zero (mul_ne_zero hD0 h_aeval_ne_zero_8) h_w_ne_zero, fun φ hφ => ?_⟩
  rw [map_mul, map_mul] at hφ
  have h_phi_d_ne_zero : φ D ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have h_phi_ne_zero_2 : φ (MvPolynomial.aeval w h_nu_bound_2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hφ)
  have hφw : φ (w none) ≠ 0 := right_ne_zero_of_mul hφ
  set w₀ : extended_domain_as_option g → ℂ := fun i => φ (w i)
  have homogeneous_form_eval_diophantine_approximation_main_2 : ∀ p, φ (MvPolynomial.aeval w p) = MvPolynomial.eval w₀ p := fun p => by
    rw [← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have bounded_integral_power_and_root : (ν.map (MvPolynomial.eval w₀)).eval (φ y) = 0 := by
    have hc : (φ : adjoin_theta_series_subalgebra g M →+* ℂ).comp (MvPolynomial.aeval w).toRingHom = MvPolynomial.eval w₀ :=
      RingHom.ext fun p => homogeneous_form_eval_diophantine_approximation_main_2 p
    rw [Polynomial.eval_map, ← hc, show φ y = (φ : adjoin_theta_series_subalgebra g M →+* ℂ) y from rfl, ← Polynomial.hom_eval₂]
    change φ _ = 0
    rw [h_last_bound_5, map_zero]
  obtain ⟨x, hxw, hxy⟩ := last_component_5 w₀ (by rwa [← homogeneous_form_eval_diophantine_approximation_main_2]) (φ y) bounded_integral_power_and_root
  let ev : adjoin_theta_series_subalgebra g M →ₐ[ℂ] ℂ := (smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x).comp (adjoin_theta_series_subalgebra g M).val
  have hU : Algebra.adjoin ℂ (insert y (Set.range w)) ≤ AlgHom.equalizer φ ev := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact (AlgHom.mem_equalizer _ _ _).2 hxy.symm
    · exact (AlgHom.mem_equalizer _ _ _).2 (hxw i).symm
  refine ⟨x, fun hx0 => hφw ?_, fun F => ?_⟩
  · rw [show φ (w none) = smooth_function_subalgebra_ring_localization_derivation.tensor_table_evaluate x (N.four_point_cayley_matrix none) from (hxw none).symm, integral_frame_structure.four_point_cayley_matrix,
      map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_smul]
    change _ • (scaled_matrix_function M a).1 x = 0
    rw [eval_of_single_coefficient, hx0, zero_mul, smul_zero]
  · obtain ⟨k, hk'⟩ := hk F
    have h1 := (AlgHom.mem_equalizer _ _ _).1 (hU hk')
    have h2 := (AlgHom.mem_equalizer _ _ _).1 (hU (Algebra.adjoin_mono (Set.subset_insert _ _) h_denominator_bound))
    rw [map_mul, map_mul, map_pow, map_pow, h2] at h1
    exact mul_left_cancel₀ (pow_ne_zero _ (h2 ▸ h_phi_d_ne_zero)) h1

theorem eventual_nonvanishing_discriminant (h : global_uniform_bound_gaussian_theta_transformations) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M →
    ∃ δ : adjoin_theta_series_subalgebra g M, δ ≠ 0 ∧ ∀ φ : adjoin_theta_series_subalgebra g M →ₐ[ℂ] ℂ, φ δ ≠ 0 →
      ∃ x : invertible_matrix_opens g, x.1 none ≠ 0 ∧ ∀ F : adjoin_theta_series_subalgebra g M, φ F = F.1.1 x := by
  obtain ⟨c, M₀, hM⟩ := prop_holds_for_divisible_M h g
  exact ⟨M₀, fun M hM₁ omega1_relation h4 => nonvanishing_discriminant_evaluation (hM M hM₁ omega1_relation h4)⟩

end bounded_height_framework.gaussian_theta_transformations
