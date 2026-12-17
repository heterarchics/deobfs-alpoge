module
public import Proofs.alg_indep_adjoin_ratios
public import Proofs.alg_closure_adjoin_field
public import Proofs.derivation_valuation_bound
public import Proofs.alg_indep_under_embedding

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
open bounded_height_framework_2.gaussian_theta_transformations.smooth_frame_approximation_height_bounds bounded_height_framework_2.gaussian_theta_transformations.Dual bounded_height_framework_2.gaussian_theta_transformations.valuation_independence_main_theorems NumberField Polynomial IntermediateField algebraic_closure_adjoin_properties
open scoped NNReal ENNReal
theorem algebraic_closure_adjoin_properties.schmidt_subspace_bound_valuation_extension_main_theorems (hk : verification_structure_A) (h_theta_transform_3 : auxiliary_system_monotonicity) (h_poly_comb_prop : valuation_filter_properties) (auxiliary_inequality_main_result : dual_uniqueness_and_galois)
    (h_intro_var_70 : countable_subfield_closure_and_independence) (h_product_bound_4 : ratio_field_dependence) (abs_fp_eq_fp : valuation_preserving_algebraic_independent_embedding) (hAdd : derivation_bound_on_ratios) [Algebra dual_algebraic_closure_Q ℂ]
    {K : intermediate_field_Q_abelian_variety_classification} [NumberField K] {A : proper_integral_group_scheme K} {L : intermediate_field_Q_abelian_variety_classification} [NumberField L] {W ι : Type} [AddCommGroup W]
    [Fintype ι] {G δ n : ℕ} (𝒞 : abelian_variety_data A L W ι G δ n) {g : ℕ} {φ : A.function_field_adjoin} {x : Fin g → A.function_field_adjoin}
    {F : Type} [Field F] [Algebra dual_algebraic_closure_Q F] {ψ : A.function_field_adjoin →+* F} {s : ultrametric_data}
    (hψ : proper_flat_pullback_cover_structure (algebraMap K dual_algebraic_closure_Q) ψ) (hx : dual_tangent_basis_schmidt_evertse_ferretti_toolkit_2 K x) (hT : derivation_sum_condition A φ x) (w : Valuation ℂ ℝ≥0)
    (b : W) (χ : A.function_field_adjoin →+* ℂ) (E : Fin G → Derivation dual_algebraic_closure_Q ℂ ℂ) (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent dual_algebraic_closure_Q (image_of_e_as_finset 𝒞.p 𝒞.f b)) (hχ : prime_avoids_spec_image (𝒞.down b) χ)
    (hw : ∀ c, w (algebraMap dual_algebraic_closure_Q ℂ c) = s.v c)
    (hwu : ∀ y, algebraic_over_adjoined (image_of_e_as_finset 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c)
    (hn : ∀ i, s.v n * w (boltzmann_factor 𝒞.p 𝒞.f b i) ≤ 1)
    (hE : ∀ i j, E i (image_of_e_as_finset 𝒞.p 𝒞.f b j) = if i = j then 1 else 0)
    (v : Valuation F ℝ≥0) (t : ℝ≥0) (hN : dual_form_representable s v (eval_2 dual_algebraic_closure_Q (ψ φ) (ψ ∘ x)) t) :
    s.v n ^ (4 * g) * t ≤ Finset.univ.sup fun I : Fin g → Fin G => w (pullback_section_to_ring φ x χ (E ∘ I)) := by
  classical
  set u := image_of_e_as_finset 𝒞.p 𝒞.f b with h_u_exists_2
  obtain ⟨⟨T, ψ', h_continuous_6, group_convolution_form, h_conj_result⟩, -⟩ := (hk.dual_prop_1 F s v g).2 _ t hN
  have hbase : ∀ (M : IntermediateField dual_algebraic_closure_Q ℂ) e, lift_to_extended_index L e ∈ M := fun M e => M.algebraMap_mem _
  set q_expansion_image_ball : IntermediateField dual_algebraic_closure_Q ℂ := adjoin dual_algebraic_closure_Q (Set.range fun e : ι × ι => 𝒞.p b e.1 / 𝒞.p b e.2) with h_extra_bound_3
  have h_countable_3 : Countable q_expansion_image_ball := adjoin_finset_countable _
  have h_separated_poly : ∀ y ∈ q_expansion_image_ball, algebraic_over_adjoined u y := adjoin_ratios_in_field 𝒞 hb hu
  have h_ratio_in_image : ∀ i j, 𝒞.p b i / 𝒞.p b j ∈ q_expansion_image_ball := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have h_in_ball_3 : ∀ i, u i ∈ q_expansion_image_ball := fun i => h_ratio_in_image _ _
  have chi_in_image_ball : ∀ y, χ y ∈ q_expansion_image_ball := fun y =>
    ((h_intro_var_70 K A L W ι G δ n 𝒞).1 q_expansion_image_ball.toSubfield h_countable_3 (fun e => hbase q_expansion_image_ball e)).1 b χ hχ (fun i j => h_ratio_in_image i j) y
  obtain ⟨a, w', h_20, h_fourth, q_expansion_remainder⟩ := abs_fp_eq_fp F s v g T q_expansion_image_ball w h_continuous_6 h_countable_3 hw fun y hy => hwu y (h_separated_poly y hy)
  set h_ring_hom_3 : A.function_field_adjoin →+* ℂ := (a : F →+* ℂ).comp ψ with h_chi_3
  have h_comp_eq_lift_2 : h_ring_hom_3.comp (algebraMap K A.function_field_adjoin) = lift_to_extended_index K := by
    rw [h_chi_3, RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
  obtain ⟨valuation_derivation_degree, hPa, -⟩ := (hk.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).1 h_ring_hom_3 h_comp_eq_lift_2
  set c := b - 𝒞.up valuation_derivation_degree with hc
  have hdc : 𝒞.down c = 𝒞.down b - valuation_derivation_degree := by rw [hc, map_sub, 𝒞.down_up]
  set centralizer_extension : IntermediateField dual_algebraic_closure_Q ℂ := adjoin dual_algebraic_closure_Q (Set.range fun e : ι × ι => 𝒞.p c e.1 / 𝒞.p c e.2) with hBc
  have h_countable_6 : Countable centralizer_extension := adjoin_finset_countable _
  have h_ratio_prox : ∀ i j, 𝒞.p c i / 𝒞.p c j ∈ centralizer_extension := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have sep_poly_existence : ∀ y, algebraic_over_adjoined (a ∘ T) (h_ring_hom_3 y) := fun y => algebraic_under_algebra_map h_continuous_6.frame.basis a (ψ y)
  obtain ⟨h_alg_indep_result, h_alg_indep_under_embedding⟩ := alg_indep_and_algebraic_under_embedding hx h_ring_hom_3 h_comp_eq_lift_2
  have alg_indep_union_2 : AlgebraicIndependent dual_algebraic_closure_Q (Sum.elim u (a ∘ T)) := alg_indep_union_over_base hu q_expansion_image_ball h_in_ball_3 h_20
  have h_alg_independent_4 : AlgebraicIndependent q_expansion_image_ball (h_ring_hom_3 ∘ x) :=
    (h_poly_comb_prop (Fin G) (Fin g) u (a ∘ T) q_expansion_image_ball alg_indep_union_2).1 h_separated_poly (Fin g) (h_ring_hom_3 ∘ x) h_alg_indep_result fun j => sep_poly_existence (x j)
  have alg_indep_union : AlgebraicIndependent dual_algebraic_closure_Q (Sum.elim u (h_ring_hom_3 ∘ x)) := alg_indep_union_over_base hu q_expansion_image_ball h_in_ball_3 h_alg_independent_4
  have log_height_rational_bound : ∀ (t : Fin g → ℂ), (∀ y, algebraic_over_adjoined t (h_ring_hom_3 y)) →
      ∀ i, IsAlgebraic (adjoin centralizer_extension (Set.range t)) (u i) := by
    intro t ht i
    have alg_closure_adjoin := (h_intro_var_70 K A L W ι G δ n 𝒞).1 (alg_closure_adjoin_base_range centralizer_extension t) (adjoined_subfield_countable centralizer_extension t)
      fun e => base_field_in_adjoined_closure t (hbase centralizer_extension e)
    have homogeneous_poly_norm_bound_variety_ideal_tools : number_field_p_adic_transfer 𝒞.p (alg_closure_adjoin_base_range centralizer_extension t) (𝒞.up valuation_derivation_degree) :=
      alg_closure_adjoin.2.1 valuation_derivation_degree h_ring_hom_3 hPa fun y => pred_field_in_adjoined_closure centralizer_extension (ht y)
    have hcM : number_field_p_adic_transfer 𝒞.p (alg_closure_adjoin_base_range centralizer_extension t) c := fun i j => base_field_in_adjoined_closure t (h_ratio_prox i j)
    have bm_def : number_field_p_adic_transfer 𝒞.p (alg_closure_adjoin_base_range centralizer_extension t) b := by
      have h := alg_closure_adjoin.2.2 _ _ homogeneous_poly_norm_bound_variety_ideal_tools (alg_closure_adjoin.2.2 _ _ (alg_closure_adjoin.2.2 _ _ hcM hcM) hcM)
      rwa [show 𝒞.up valuation_derivation_degree - ((c - c) - c) = b by rw [hc]; abel] at h
    exact mem_alg_closure_adjoin_base_iff.1 (bm_def _ _)
  have hdim : ∀ z : Option (Fin G) → centralizer_extension, ¬AlgebraicIndependent dual_algebraic_closure_Q z := h_product_bound_4 W ι 𝒞.p G c 𝒞.dependent
  have h_alg_indep_2 : AlgebraicIndependent centralizer_extension (a ∘ T) := (h_poly_comb_prop (Fin G) (Fin g) u (a ∘ T) centralizer_extension alg_indep_union_2).2 hdim (log_height_rational_bound _ sep_poly_existence)
  have alg_indep_transfer : AlgebraicIndependent centralizer_extension (h_ring_hom_3 ∘ x) :=
    (h_poly_comb_prop (Fin G) (Fin g) u (h_ring_hom_3 ∘ x) centralizer_extension alg_indep_union).2 hdim (log_height_rational_bound _ h_alg_indep_under_embedding)
  have hD : ∀ k : Fin g, ∃ D : Derivation dual_algebraic_closure_Q ℂ ℂ, (∀ y ∈ centralizer_extension, D y = 0) ∧
      ∀ j, D ((a ∘ T) j) = if k = j then 1 else 0 := fun k => (h_theta_transform_3 (Fin g) (a ∘ T)).1 centralizer_extension _ h_alg_indep_2
  choose D hdc_2 h_d_in_adjoin using hD
  obtain ⟨val_der_bound, h_derivation_degree, h_val_cond_2⟩ := hT.1 valuation_derivation_degree h_ring_hom_3 hPa
  have h_comp_eq_lift : val_der_bound.comp (algebraMap K A.function_field_adjoin) = lift_to_extended_index K := ((hk.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.1 _ _ h_derivation_degree).1
  have alg_closure_mem : ∀ y, algebraic_over_adjoined (a ∘ T) (val_der_bound y) := fun y => mem_alg_closure_adjoin_iff_algebraic_closure_adjoin_properties.1 <|
    (adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact mem_alg_closure_adjoin_iff_algebraic_closure_adjoin_properties.2 (sep_poly_existence z))) (h_val_cond_2 y)
  have h_alg_indep_14 : AlgebraicIndependent q_expansion_image_ball (val_der_bound ∘ x) := (h_poly_comb_prop (Fin G) (Fin g) u (a ∘ T) q_expansion_image_ball alg_indep_union_2).1 h_separated_poly (Fin g) (val_der_bound ∘ x)
    (alg_indep_and_algebraic_under_embedding hx val_der_bound h_comp_eq_lift).1 fun j => alg_closure_mem (x j)
  obtain ⟨ht_result_2, h_valuation_bound_24, -, -⟩ := hT.2 (-valuation_derivation_degree) (𝒞.down b) val_der_bound χ q_expansion_image_ball h_derivation_degree hχ chi_in_image_ball h_alg_indep_14
  have h_schneider_height : prime_avoids_spec_image (𝒞.down c) ht_result_2 := by rw [hdc, sub_eq_neg_add]; exact h_valuation_bound_24
  have h_proximity_decomposition : ∀ y, ht_result_2 y ∈ centralizer_extension := fun y =>
    ((h_intro_var_70 K A L W ι G δ n 𝒞).1 centralizer_extension.toSubfield h_countable_6 (fun e => hbase centralizer_extension e)).1 c ht_result_2 h_schneider_height (fun i j => h_ratio_prox i j) y
  obtain ⟨ζ, hζ, -, h_zeta_d_ne_zero⟩ := hT.2 valuation_derivation_degree (𝒞.down c) h_ring_hom_3 ht_result_2 centralizer_extension hPa h_schneider_height h_proximity_decomposition alg_indep_transfer
  have h_root_lifting : ζ = χ := by
    rw [show valuation_derivation_degree + 𝒞.down c = 𝒞.down b by rw [hdc]; abel] at hζ
    exact ((hk.embedding_structure_valuation_independence_properties K ℂ A (lift_to_extended_index K)).2.1 _ _ hχ).2 ζ hζ
  have bounded_dep_constant := h_zeta_d_ne_zero D fun k y => hdc_2 k _ (h_proximity_decomposition y)
  rw [h_root_lifting] at bounded_dep_constant
  have h_det_bound_3 := ((auxiliary_inequality_main_result dual_algebraic_closure_Q F g (ψ φ) (ψ ∘ x) (a : F →+* ℂ) D w' 1).1 fun k e => by simp).1 ψ' T group_convolution_form
  have det_bound_divisibility : pullback_section_to_ring ψ' T (a : F →+* ℂ) D = a ψ' := by
    have h1 : (Matrix.of fun k j => D k (a (T j))) = 1 := by
      ext k j
      simpa [Matrix.one_apply] using h_d_in_adjoin k j
    simp [pullback_section_to_ring, h1]
  have tensor_eval_eq : w' (pullback_section_to_ring φ x χ D) = t := by
    have h : pullback_section_to_ring φ x h_ring_hom_3 D = a ψ' := h_det_bound_3.trans det_bound_divisibility
    rcases bounded_dep_constant with h' | h' <;> rw [h', h] <;> simp [h_fourth, h_conj_result]
  have integrality_under_hasse_derivative_property : s.v n ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 𝒞.ne)
  have w_prime_eval_eq : w' (n : ℂ) = s.v n := by
    rw [← map_natCast (algebraMap dual_algebraic_closure_Q ℂ) n, q_expansion_remainder _ (q_expansion_image_ball.algebraMap_mem _), hw]
  have h3 : ∀ i, w' n * w' (𝒞.p b i) ≤ w' (𝒞.p b (𝒞.f none)) := by
    intro i
    have hr : 𝒞.p b i = boltzmann_factor 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := (div_mul_cancel₀ _ hb).symm
    rw [hr, map_mul, ← mul_assoc, w_prime_eval_eq, q_expansion_remainder (boltzmann_factor 𝒞.p 𝒞.f b i) (h_ratio_in_image i _)]
    calc s.v n * w (boltzmann_factor 𝒞.p 𝒞.f b i) * w' (𝒞.p b (𝒞.f none)) ≤ 1 * w' (𝒞.p b (𝒞.f none)) := by
          gcongr; exact hn i
      _ = _ := one_mul _
  set galois_orbit_integer_forms : Subfield ℂ := (a : F →+* ℂ).fieldRange ⊓ alg_closure_adjoin_base_range q_expansion_image_ball (a ∘ T) with h_sq_eq
  have h_countable_4 : Countable galois_orbit_integer_forms := by
    have := adjoined_subfield_countable q_expansion_image_ball (a ∘ T)
    exact Function.Injective.countable (f := fun z : galois_orbit_integer_forms => (⟨z.1, (Subfield.mem_inf.1 z.2).2⟩ : alg_closure_adjoin_base_range q_expansion_image_ball (a ∘ T)))
      fun z z' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have h_subfield_inf_mem := ((h_intro_var_70 K A L W ι G δ n 𝒞).1 galois_orbit_integer_forms h_countable_4 fun e => Subfield.mem_inf.2
    ⟨⟨algebraMap dual_algebraic_closure_Q F (algebraMap L dual_algebraic_closure_Q e), by simp⟩, base_field_in_adjoined_closure _ (hbase q_expansion_image_ball e)⟩).2.1 valuation_derivation_degree h_ring_hom_3 hPa
    fun y => Subfield.mem_inf.2 ⟨⟨ψ y, rfl⟩, pred_field_in_adjoined_closure q_expansion_image_ball (sep_poly_existence y)⟩
  have hsum : 𝒞.up valuation_derivation_degree + c = b := by rw [hc]; abel
  have height_sum_bound_root_of_unity_height : ∀ k i, w' n ^ 4 * w' (D k (u i)) ≤ 1 := by
    intro k i
    have h := hAdd W ι 𝒞.p n (𝒞.up valuation_derivation_degree) c (𝒞.f none) w' (D k) 𝒞.period_matrix_algebraicity_bound_instance 𝒞.ne (𝒞.p_ne_zero_padic_valuation_properties _) (𝒞.p_ne_zero_padic_valuation_properties _)
      (fun i j hij => by
        obtain ⟨y, hy⟩ := (Subfield.mem_inf.1 (h_subfield_inf_mem i j)).1
        rw [← hy] at hij ⊢
        refine derivation_valuation_bound_algebraic_closure_adjoin_properties h_continuous_6.frame a w' h_fourth (D k) (fun j => ?_) y (by simpa [h_fourth] using hij)
        rw [show a (T j) = (a ∘ T) j from rfl, h_d_in_adjoin k j]
        split_ifs <;> simp)
      (fun i j => hdc_2 k _ (h_ratio_prox i j)) (by rw [hsum]; exact h3) (𝒞.f (some i))
    rw [hsum] at h
    exact h
  set β : ℝ≥0 := (s.v n ^ 4)⁻¹ with hβ
  have hcc : ∀ k i, w' (D k (u i)) ≤ β := by
    intro k i
    have h := height_sum_bound_root_of_unity_height k i
    rw [w_prime_eval_eq] at h
    rw [hβ, NNReal.le_inv_iff_mul_le (pow_ne_zero _ integrality_under_hasse_derivative_property), mul_comm]
    exact h
  have hchain : ∀ k j, D k (χ (x j)) = ∑ i, D k (u i) * E i (χ (x j)) := by
    intro k j
    have h0 := ((h_theta_transform_3 (Fin G) u).2 (D k - ∑ i, D k (u i) • E i) _ (h_separated_poly _ (chi_in_image_ball (x j)))).1 fun j' => by
      simp [hE, Finset.sum_ite_eq']
    simpa [sub_eq_zero] using h0
  have aux_ineq_result := (auxiliary_inequality_main_result K A.function_field_adjoin g φ x χ D w' β).2 G E (fun k i => D k (u i)) hcc hchain
  have h_in_ball : ∀ i y, E i (χ y) ∈ q_expansion_image_ball := fun i y =>
    ((h_theta_transform_3 (Fin G) u).2 (E i) (χ y) (h_separated_poly _ (chi_in_image_ball y))).2 q_expansion_image_ball
      (fun j => ⟨h_in_ball_3 j, by rw [hE]; split_ifs; exacts [one_mem _, zero_mem _]⟩) (chi_in_image_ball y)
  have tensor_eval_in_ball : ∀ I : Fin g → Fin G, pullback_section_to_ring φ x χ (E ∘ I) ∈ q_expansion_image_ball := by
    intro I
    refine mul_mem (chi_in_image_ball φ) ?_
    have h : (Matrix.of fun k j => (E ∘ I) k (χ (x j))) =
        (algebraMap q_expansion_image_ball ℂ).mapMatrix (Matrix.of fun k j => (⟨_, h_in_ball (I k) (x j)⟩ : q_expansion_image_ball)) := by
      ext; rfl
    rw [h, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have hsup : (Finset.univ.sup fun I : Fin g → Fin G => w' (pullback_section_to_ring φ x χ (E ∘ I))) =
      Finset.univ.sup fun I : Fin g → Fin G => w (pullback_section_to_ring φ x χ (E ∘ I)) :=
    Finset.sup_congr rfl fun I _ => q_expansion_remainder _ (tensor_eval_in_ball I)
  rw [tensor_eval_eq, hsup] at aux_ineq_result
  calc s.v n ^ (4 * g) * t ≤ s.v n ^ (4 * g) * (β ^ g * _) := by gcongr
    _ = _ := by rw [← mul_assoc, hβ, inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ integrality_under_hasse_derivative_property), one_mul]

theorem main_theorem_implication_valuation_extension_main_theorems : verification_structure_A → auxiliary_system_monotonicity → valuation_filter_properties → dual_uniqueness_and_galois → countable_subfield_closure_and_independence → ratio_field_dependence → valuation_preserving_algebraic_independent_embedding →
    derivation_bound_on_ratios → trivial_square_zero_spec := by
  intro hk h_theta_transform_3 h_poly_comb_prop auxiliary_inequality_main_result h_intro_var_70 h_product_bound_4 abs_fp_eq_fp hAdd
  unfold trivial_square_zero_spec reduction_to_base_case universal_property_over_all_data
  intro _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _ ψ s hψ hx hT w b χ E hb hu hχ hw hwu hn hE
  rw [dual_supremum_level, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hN => ?_
  exact_mod_cast algebraic_closure_adjoin_properties.schmidt_subspace_bound_valuation_extension_main_theorems hk h_theta_transform_3 h_poly_comb_prop auxiliary_inequality_main_result h_intro_var_70 h_product_bound_4 abs_fp_eq_fp hAdd 𝒞 hψ hx hT w b χ E hb hu hχ hw hwu hn hE v t hN

end bounded_height_framework_2.gaussian_theta_transformations.field_jacobian_criterion_main
