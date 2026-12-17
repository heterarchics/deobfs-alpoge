module
public import Proofs.integral_lift_descent_bounds
public import Proofs.bivariate_eval_deriv
public import Proofs.height_growth_bounds_3
public import Proofs.valuation_ring_hom_props_2

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.heights_valuations_kahler
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_4.matrix_filtration_data
open height_growth_bounds_2 valuation_ring_hom_properties_3


private lemma primitive_poly_vanishing_lemma (h_approximation : ultrafilter_limit_field_axioms) (formally_smooth : basis_properties_conjecture) (h_lower_bound_7 : schanuel_bounded_degree_condition g_cubed_times_twelve)
    {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (𝓑 : witt_polynomial_data F K) (y : K) (H : ℝ)
    (q : 𝓑.witt_polynomial_data_index_type → upper_range_set F K) (M : Type) [DecidableEq M] (P : derivation_extension_data 𝓑.D (𝓑.witt_polynomial_data_index_type ⊕ M))
    (j : 𝓑.witt_polynomial_data_index_type ↪ M) (o : M) (a₀ a₁ : 𝓑.witt_polynomial_data_index_type) (x : M → upper_range_set F K) (z : valuation_data_diophantine_approximation_framework_2 P.L F) (i₀ : M)
    (hK : transcendental_extension_with_trivial_residues_heights_valuations_kahler F K) (aeval_homogeneous_scaling_span_integrality_transcendence : 𝓑.basis_twist_valuation_condition) (hi₀ : i₀ ∉ insert o (Set.range j))
    (intertwining_structured_decomposition_partition_3 : ∀ i, witt_vector_construction 𝓑 y H (x i)) (hz : derivation_valuation_ring P z (Sum.elim q x))
    (det_bound_divisibility : (Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b)).det ≠ 0)
    (le_mul_of_one : ∀ a, z.val (matrix_vector_product_heights_valuations_kahler P j a o) ≠ 0)
    (cone_satisfaction : ∀ i ∉ insert o (Set.range j),
      z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ≠ 0 ∧ z.val (ratio_mod_p P j o a₀ a₁ i) ≠ 0) :
    ∃ (gaussian_summability_and_fourier_approximation : F[X][X]) (s_component Y_sum_component : K) (e : ℕ) (eqv : Fin (kaehler_differential_rank F K) ≃ 𝓑.witt_polynomial_data_index_type),
      e ≤ g_cubed_times_twelve (kaehler_differential_rank F K) ∧
      entropy_axioms_full gaussian_summability_and_fourier_approximation s_component Y_sum_component ∧ bounded_bivariate_polynomial gaussian_summability_and_fourier_approximation (g_cubed_times_twelve (kaehler_differential_rank F K)) ∧ gaussian_summability_and_fourier_approximation.IsPrimitive ∧
      ∀ i ∉ insert o (Set.range j), gaussian_summability_and_fourier_approximation.evalEval (z.val (ratio_def P j o a₀ a₁ i))
        (∑ a : Fin (kaehler_differential_rank F K), (e : F) ^ (a : ℕ) *
          (z.val (ratio_mod_p P j o a₀ a₁ i₀) / z.val (ratio_mod_p P j o a₀ a₁ i) *
            z.val (ratio_def P j o a₀ (eqv a) i))) = 0 := by
  classical
  have hφ : ∀ i, ∃ φ : (x i).1 →+* F, (∀ f : (x i).1, φ f = valuation_apply_x (x i) f) ∧
      (∀ c : F, valuation_apply_x (x i) (algebraMap F K c) = c) ∧ ∀ f, valuation_apply_x (x i) f ≠ 0 → f⁻¹ ∈ (x i).1 :=
    fun i => (h_approximation F K).1 (x i)
  choose φ h_phi_eq_sum hφc h_phi using hφ
  obtain ⟨h_s_bound, -, -, hgen, hbij⟩ := formally_smooth F K 𝓑
  have h_le_add : kaehler_differential_rank F K = Fintype.card 𝓑.witt_polynomial_data_index_type := hgen aeval_homogeneous_scaling_span_integrality_transcendence
  have h_kaehler_deriv : ∀ g : K, KaehlerDifferential.D F K g = 𝓑.D g • KaehlerDifferential.D F K 𝓑.t :=
      fun g => by
    obtain ⟨h, hh⟩ := hbij.2 (KaehlerDifferential.D F K g)
    have := congrArg 𝓑.D.liftKaehlerDifferential hh
    simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, 𝓑.det_t_eq_one, smul_eq_mul,
      mul_one] at this
    rw [← hh, this]
  have ht_mem : ∀ i, 𝓑.t ∈ (x i).1 := fun i => ((intertwining_structured_decomposition_partition_3 i).2.2 𝓑.t (Or.inl rfl)).1
  have hs_mem : ∀ i b, 𝓑.s b ∈ (x i).1 := fun i b =>
    mul_mem (pow_mem (ht_mem i) _) ((intertwining_structured_decomposition_partition_3 i).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have h_partition_mem : ∀ i b, 𝓑.D (𝓑.s b) ∈ (x i).1 := fun i b => (intertwining_structured_decomposition_partition_3 i).1 _ (hs_mem i b)
  have h_alg_map_mem_3 : ∀ i (c : F), algebraMap F K c ∈ (x i).1 := fun i c => (x i).2.1 c
  have discrete_gaussian_lattice : ∀ i b, P.x (.inr i) (𝓑.s b) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.s b)) = valuation_apply_x (x i) (𝓑.s b) :=
    fun i b => hz.mem (.inr i) _ (hs_mem i b)
  have h_in_z_and : ∀ i b, P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A ∧
      z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) = valuation_apply_x (x i) (𝓑.D (𝓑.s b)) :=
    fun i b => hz.mem (.inr i) _ (h_partition_mem i b)
  set V : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type F := Matrix.of fun b c => valuation_apply_x (x (j c)) (𝓑.s b) with hV
  have hγ : ∀ a b, matrix_entry_inverse P j a b ∈ z.A ∧ z.val (matrix_entry_inverse P j a b) = V⁻¹ a b := by
    intro a b
    let poincare_section_data : Matrix 𝓑.witt_polynomial_data_index_type 𝓑.witt_polynomial_data_index_type z.A := fun b' c => ⟨one_point_coords P (.inr (j c)) b', (discrete_gaussian_lattice (j c) b').1⟩
    have h2 : z.φ.mapMatrix poincare_section_data = V := by
      ext b' c
      change z.φ ⟨_, (discrete_gaussian_lattice (j c) b').1⟩ = valuation_apply_x (x (j c)) (𝓑.s b')
      rw [← val_eq_phi_on_A_valuation_ring_hom_properties_2 z (discrete_gaussian_lattice (j c) b').1]
      exact (discrete_gaussian_lattice (j c) b').2
    have h_forall_k_j : z.val (poincare_section_data.det : P.L) = V.det := by
      rw [val_eq_phi_on_A_valuation_ring_hom_properties_2 z poincare_section_data.det.2, ← h2, ← RingHom.map_det]
    have hinv : (poincare_section_data.det : P.L)⁻¹ ∈ z.A := hz.inv _ poincare_section_data.det.2 (by rw [h_forall_k_j]; exact det_bound_divisibility)
    have hdc : matrix_entry_inverse P j a b = (poincare_section_data.det : P.L)⁻¹ * (poincare_section_data.adjugate a b : P.L) := by
      have h1 : (Matrix.of fun b' c => one_point_coords P (.inr (j c)) b') = z.A.subtype.mapMatrix poincare_section_data := rfl
      simp only [matrix_entry_inverse, h1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
        Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
      rfl
    rw [hdc]
    refine ⟨mul_mem hinv (poincare_section_data.adjugate a b).2, ?_⟩
    rw [val_mul_on_A_valuation_ring_hom_properties_2 z hinv (poincare_section_data.adjugate a b).2,
      val_inv_valuation_ring_hom_properties_2 z poincare_section_data.det.2 hinv (by rw [h_forall_k_j]; exact det_bound_divisibility), h_forall_k_j,
      val_eq_phi_on_A_valuation_ring_hom_properties_2 z (poincare_section_data.adjugate a b).2, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply,
      smul_eq_mul, ← h2, ← RingHom.map_adjugate]
    rfl
  have h_derivative : ∀ a i, matrix_vector_product_heights_valuations_kahler P j a i ∈ z.A ∧
      z.val (matrix_vector_product_heights_valuations_kahler P j a i) = ∑ b, V⁻¹ a b * valuation_apply_x (x i) (𝓑.s b) := by
    intro a i
    have h := val_finset_sum_valuation_ring_hom_properties_2 z Finset.univ (fun b => matrix_entry_inverse P j a b * one_point_coords P (.inr i) b)
      (fun b _ => mul_mem (hγ a b).1 (discrete_gaussian_lattice i b).1)
    refine ⟨h.1, ?_⟩
    rw [matrix_vector_product_heights_valuations_kahler, h.2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [val_mul_on_A_valuation_ring_hom_properties_2 z (b := one_point_coords P (.inr i) b) (hγ a b).1 (discrete_gaussian_lattice i b).1, (hγ a b).2]
    exact congrArg (V⁻¹ a b * ·) (discrete_gaussian_lattice i b).2
  have pd_val_in_z_a : ∀ a, ∀ i ∉ Set.range j, P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a i) ∈ z.A ∧
      z.val (P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a i)) = ∑ b, V⁻¹ a b * valuation_apply_x (x i) (𝓑.D (𝓑.s b)) := by
    intro a i hi
    rw [bivariate_eval_derivation.pd_inr_diagonal_expansion P j hi]
    have h := val_finset_sum_valuation_ring_hom_properties_2 z Finset.univ (fun b => matrix_entry_inverse P j a b * P.x (.inr i) (𝓑.D (𝓑.s b)))
      (fun b _ => mul_mem (hγ a b).1 (h_in_z_and i b).1)
    refine ⟨h.1, h.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    rw [val_mul_on_A_valuation_ring_hom_properties_2 z (hγ a b).1 (h_in_z_and i b).1, (hγ a b).2, (h_in_z_and i b).2]
  let l : 𝓑.witt_polynomial_data_index_type → K := fun a => ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.s b
  have hl : ∀ a i, l a ∈ (x i).1 ∧ valuation_apply_x (x i) (l a) = z.val (matrix_vector_product_heights_valuations_kahler P j a i) := by
    intro a i
    have h := val_finset_sum_alt (h_phi_eq_sum i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.s b)
      (fun b _ => mul_mem (h_alg_map_mem_3 i _) (hs_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(h_derivative a i).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) (h_alg_map_mem_3 i _) (hs_mem i b), hφc]
  have h_basis_expand : ∀ a, 𝓑.D (l a) = ∑ b, algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b) := by
    intro a
    simp only [l, map_sum, Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
      add_zero]
  have h_analytic_2 : ∀ a, ∀ i ∉ Set.range j, 𝓑.D (l a) ∈ (x i).1 ∧
      valuation_apply_x (x i) (𝓑.D (l a)) = z.val (P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a i)) := by
    intro a i hi
    rw [h_basis_expand]
    have h := val_finset_sum_alt (h_phi_eq_sum i) Finset.univ (fun b => algebraMap F K (V⁻¹ a b) * 𝓑.D (𝓑.s b))
      (fun b _ => mul_mem (h_alg_map_mem_3 i _) (h_partition_mem i b))
    refine ⟨h.1, h.2.trans ?_⟩
    rw [(pd_val_in_z_a a i hi).2]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) (h_alg_map_mem_3 i _) (h_partition_mem i b), hφc]
  have h_inverse_in_z : ∀ a i, z.val (matrix_vector_product_heights_valuations_kahler P j a i) ≠ 0 → (matrix_vector_product_heights_valuations_kahler P j a i)⁻¹ ∈ z.A ∧
      z.val (matrix_vector_product_heights_valuations_kahler P j a i)⁻¹ = (z.val (matrix_vector_product_heights_valuations_kahler P j a i))⁻¹ := fun a i h =>
    ⟨hz.inv _ (h_derivative a i).1 h, val_inv_valuation_ring_hom_properties_2 z (h_derivative a i).1 (hz.inv _ (h_derivative a i).1 h) h⟩
  have log_height_rational_bound : ∀ a i, z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ≠ 0 → ratio_def P j o a₀ a i ∈ z.A ∧
      z.val (ratio_def P j o a₀ a i) = z.val (matrix_vector_product_heights_valuations_kahler P j a i) / z.val (matrix_vector_product_heights_valuations_kahler P j a o) /
        (z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) / z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o)) := by
    intro a i hi
    obtain ⟨m1, v1⟩ := h_inverse_in_z a o (le_mul_of_one a)
    obtain ⟨double_poly_map, v2⟩ := h_inverse_in_z a₀ o (le_mul_of_one a₀)
    have implication_chain_3 : matrix_vector_product_heights_valuations_kahler P j a₀ i * (matrix_vector_product_heights_valuations_kahler P j a₀ o)⁻¹ ∈ z.A := mul_mem (h_derivative a₀ i).1 double_poly_map
    have v3 : z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i * (matrix_vector_product_heights_valuations_kahler P j a₀ o)⁻¹) ≠ 0 := by
      rw [val_mul_on_A_valuation_ring_hom_properties_2 z (h_derivative a₀ i).1 double_poly_map, v2]
      exact mul_ne_zero hi (inv_ne_zero (le_mul_of_one a₀))
    have galois_division_valuation := hz.inv _ implication_chain_3 v3
    have e : ratio_def P j o a₀ a i = matrix_vector_product_heights_valuations_kahler P j a i * (matrix_vector_product_heights_valuations_kahler P j a o)⁻¹ *
        (matrix_vector_product_heights_valuations_kahler P j a₀ i * (matrix_vector_product_heights_valuations_kahler P j a₀ o)⁻¹)⁻¹ := by
      simp only [ratio_def, div_eq_mul_inv]
    rw [e]
    refine ⟨mul_mem (mul_mem (h_derivative a i).1 m1) galois_division_valuation, ?_⟩
    rw [val_mul_on_A_valuation_ring_hom_properties_2 z (mul_mem (h_derivative a i).1 m1) galois_division_valuation, val_mul_on_A_valuation_ring_hom_properties_2 z (h_derivative a i).1 m1, val_inv_valuation_ring_hom_properties_2 z implication_chain_3 galois_division_valuation v3,
      val_mul_on_A_valuation_ring_hom_properties_2 z (h_derivative a₀ i).1 double_poly_map, v1, v2]
    simp only [div_eq_mul_inv]
  have nonzero_valuation : ∀ i, i ≠ o → i ∉ Set.range j → matrix_vector_product_heights_valuations_kahler P j a₀ i ≠ 0 →
      matrix_vector_product_heights_valuations_kahler P j a₁ o ≠ 0 → matrix_vector_product_heights_valuations_kahler P j a₀ o ≠ 0 →
      ratio_mod_p P j o a₀ a₁ i * matrix_vector_product_heights_valuations_kahler P j a₀ i ^ 3 * matrix_vector_product_heights_valuations_kahler P j a₁ o =
        matrix_vector_product_heights_valuations_kahler P j a₀ o * (P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₁ i) * matrix_vector_product_heights_valuations_kahler P j a₀ i -
          matrix_vector_product_heights_valuations_kahler P j a₁ i * P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₀ i)) := by
    intro i fiber_card_bound_2 hi h0 h1 h2
    have hr : ratio_def P j o a₀ a₁ i =
        matrix_vector_product_heights_valuations_kahler P j a₀ o / matrix_vector_product_heights_valuations_kahler P j a₁ o * matrix_vector_product_heights_valuations_kahler P j a₁ i / matrix_vector_product_heights_valuations_kahler P j a₀ i := by
      simp only [ratio_def, div_eq_mul_inv, mul_inv, inv_inv]
      ring
    have hκ : P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₀ o / matrix_vector_product_heights_valuations_kahler P j a₁ o) = 0 := by
      simp [Derivation.leibniz_div, bivariate_eval_derivation.pd_inr_off_diagonal_zero P j hi fiber_card_bound_2]
    rw [ratio_mod_p, hr, Derivation.leibniz_div, Derivation.leibniz, hκ]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have degree_preservation : ∀ i ∉ insert o (Set.range j), i ≠ o ∧ i ∉ Set.range j := fun i hi =>
    ⟨fun h => hi (h ▸ Set.mem_insert _ _), fun h => hi (Set.mem_insert_of_mem _ h)⟩
  have eventually_near_zero_2 : ∀ i ∉ insert o (Set.range j), ratio_mod_p P j o a₀ a₁ i ∈ z.A ∧
      z.val (ratio_mod_p P j o a₀ a₁ i) * z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ^ 3 * z.val (matrix_vector_product_heights_valuations_kahler P j a₁ o) =
        z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o) * (z.val (P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₁ i)) *
          z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) - z.val (matrix_vector_product_heights_valuations_kahler P j a₁ i) *
            z.val (P.pd (.inr i) (matrix_vector_product_heights_valuations_kahler P j a₀ i))) := by
    intro i hi
    obtain ⟨fiber_card_bound_2, hij⟩ := degree_preservation i hi
    have h0 := (cone_satisfaction i hi).1
    have mem_iterated_kernel_iff := (log_height_rational_bound a₁ i h0).1
    have sigma_fst_is_nat_fn := (h_inverse_in_z a₀ i h0).1
    have ms : ratio_mod_p P j o a₀ a₁ i ∈ z.A := by
      rw [ratio_mod_p, div_eq_mul_inv]
      exact mul_mem (hz.upper_range_set_is_closed _ _ mem_iterated_kernel_iff) sigma_fst_is_nat_fn
    refine ⟨ms, ?_⟩
    have e := congrArg z.val (nonzero_valuation i fiber_card_bound_2 hij (val_ne_zero_imp_ne_zero z h0)
      (val_ne_zero_imp_ne_zero z (le_mul_of_one a₁))
      (val_ne_zero_imp_ne_zero z (le_mul_of_one a₀)))
    have m0 := (h_derivative a₀ i).1
    have m1 := (h_derivative a₁ i).1
    have p0 := (pd_val_in_z_a a₀ i hij).1
    have p1 := (pd_val_in_z_a a₁ i hij).1
    rwa [val_mul_on_A_valuation_ring_hom_properties_2 z (mul_mem ms (pow_mem m0 3)) (h_derivative a₁ o).1, val_mul_on_A_valuation_ring_hom_properties_2 z ms (pow_mem m0 3),
      val_pow_valuation_ring_hom_properties_2 z m0, val_mul_on_A_valuation_ring_hom_properties_2 z (h_derivative a₀ o).1 (sub_mem (mul_mem p1 m0) (mul_mem m1 p0)),
      val_sub_valuation_ring_hom_properties_2 z (mul_mem p1 m0) (mul_mem m1 p0), val_mul_on_A_valuation_ring_hom_properties_2 z p1 m0, val_mul_on_A_valuation_ring_hom_properties_2 z m1 p0] at e
  set κ : F := z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o) / z.val (matrix_vector_product_heights_valuations_kahler P j a₁ o) with hκ
  set s_component : K := algebraMap F K κ * l a₁ / l a₀ with height_one_spectrum_of_maximal
  have h_last_bound : ∀ i ∉ insert o (Set.range j), valuation_apply_x (x i) (l a₀) ≠ 0 := fun i hi => by
    rw [(hl a₀ i).2]
    exact (cone_satisfaction i hi).1
  have h_z : l a₀ ≠ 0 := val_ne_zero_imp_ne_zero_alt (h_phi_eq_sum i₀) (h_last_bound i₀ hi₀)
  have h_third_component_3 : ∀ i ∉ insert o (Set.range j), (l a₀)⁻¹ ∈ (x i).1 ∧
      valuation_apply_x (x i) (l a₀)⁻¹ = (valuation_apply_x (x i) (l a₀))⁻¹ := fun i hi =>
    ⟨h_phi i _ (h_last_bound i hi), val_inv_alt (h_phi_eq_sum i) (hl a₀ i).1 (h_phi i _ (h_last_bound i hi)) (h_last_bound i hi)⟩
  have s_component_mem_s : ∀ i ∉ insert o (Set.range j), s_component ∈ (x i).1 ∧
      valuation_apply_x (x i) s_component = z.val (ratio_def P j o a₀ a₁ i) := by
    intro i hi
    have e : s_component = algebraMap F K κ * l a₁ * (l a₀)⁻¹ := by rw [height_one_spectrum_of_maximal, div_eq_mul_inv]
    rw [e]
    have m := mul_mem (h_alg_map_mem_3 i κ) (hl a₁ i).1
    refine ⟨mul_mem m (h_third_component_3 i hi).1, ?_⟩
    rw [val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) m (h_third_component_3 i hi).1, val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) (h_alg_map_mem_3 i κ) (hl a₁ i).1, hφc,
      (h_third_component_3 i hi).2, (hl a₁ i).2, (hl a₀ i).2, (log_height_rational_bound a₁ i (cone_satisfaction i hi).1).2, hκ]
    have := le_mul_of_one a₀
    have := le_mul_of_one a₁
    have := (cone_satisfaction i hi).1
    field_simp
  have disc_component_eq : 𝓑.D s_component * l a₀ ^ 2 =
      algebraMap F K κ * (𝓑.D (l a₁) * l a₀ - l a₁ * 𝓑.D (l a₀)) := by
    rw [height_one_spectrum_of_maximal, Derivation.leibniz_div, Derivation.leibniz, Derivation.map_algebraMap]
    simp only [smul_eq_mul, mul_zero, add_zero]
    field_simp
  have h_component_weight : ∀ i ∉ insert o (Set.range j), 𝓑.D s_component ∈ (x i).1 ∧
      valuation_apply_x (x i) (𝓑.D s_component) = z.val (ratio_mod_p P j o a₀ a₁ i) * z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) := by
    intro i hi
    obtain ⟨fiber_card_bound_2, hij⟩ := degree_preservation i hi
    have squared_base_times_linear_param := (intertwining_structured_decomposition_partition_3 i).1 _ (s_component_mem_s i hi).1
    refine ⟨squared_base_times_linear_param, ?_⟩
    have e := congrArg (valuation_apply_x (x i)) disc_component_eq
    obtain ⟨m0, v0⟩ := hl a₀ i
    obtain ⟨m1, v1⟩ := hl a₁ i
    obtain ⟨d0, kronecker_delta_index⟩ := h_analytic_2 a₀ i hij
    obtain ⟨d1, period_matrix_col0⟩ := h_analytic_2 a₁ i hij
    rw [val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) squared_base_times_linear_param (pow_mem m0 2), valuation_pow_valuation_ring_hom_properties_2 (h_phi_eq_sum i) m0,
      val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) (h_alg_map_mem_3 i κ) (sub_mem (mul_mem d1 m0) (mul_mem m1 d0)), hφc,
      val_sub_alt (h_phi_eq_sum i) (mul_mem d1 m0) (mul_mem m1 d0), val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) d1 m0,
      val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) m1 d0, v0, v1, kronecker_delta_index, period_matrix_col0] at e
    have hs := (eventually_near_zero_2 i hi).2
    have h0 := (cone_satisfaction i hi).1
    have h1 := le_mul_of_one a₁
    have h2 := le_mul_of_one a₀
    rw [hκ] at e
    have key : (valuation_apply_x (x i) (𝓑.D s_component) - z.val (ratio_mod_p P j o a₀ a₁ i) * z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i)) *
        (z.val (matrix_vector_product_heights_valuations_kahler P j a₀ i) ^ 2 * z.val (matrix_vector_product_heights_valuations_kahler P j a₁ o)) = 0 := by
      field_simp at e
      linear_combination e - hs
    exact sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (mul_ne_zero (pow_ne_zero _ h0) h1))
  have h_component_ne_zero : 𝓑.D s_component ≠ 0 := val_ne_zero_imp_ne_zero_alt (h_phi_eq_sum i₀) (by
    rw [(h_component_weight i₀ hi₀).2]
    exact mul_ne_zero (cone_satisfaction i₀ hi₀).2 (cone_satisfaction i₀ hi₀).1)
  have pred_trace : Transcendental F s_component := fun halg => by
    obtain ⟨c, hc⟩ := hK.2 _ halg
    exact h_component_ne_zero (by rw [← hc]; exact 𝓑.D.map_algebraMap c)
  have hreg : ∀ (c : F) (a : 𝓑.witt_polynomial_data_index_type),
      (algebraMap F K c * l a) • KaehlerDifferential.D F K 𝓑.t ∈ kaehler_differential_submodule_heights_valuations_kahler F K := by
    intro c a
    simp only [l, Finset.mul_sum, Finset.sum_smul]
    refine Submodule.sum_mem _ fun b _ => ?_
    rw [← mul_assoc, ← map_mul, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ _ (aeval_homogeneous_scaling_span_integrality_transcendence b)
  have mul_eq_algebra_map : ∀ (f : K) (c : F) (a : 𝓑.witt_polynomial_data_index_type), f * 𝓑.D s_component = algebraMap F K c * l a →
      kaehler_differential_condition_heights_valuations_kahler F s_component f := fun f c a hf => by
    unfold kaehler_differential_condition_heights_valuations_kahler
    rw [h_kaehler_deriv s_component, smul_smul, hf]
    exact hreg c a
  set s : K := l a₀ / 𝓑.D s_component with h_s_def
  have hs0 : s ≠ 0 := div_ne_zero h_z h_component_ne_zero
  have ceil_bound_2 : kaehler_differential_condition_heights_valuations_kahler F s_component s :=
    mul_eq_algebra_map s 1 a₀ (by rw [h_s_def, div_mul_cancel₀ _ h_component_ne_zero, map_one, one_mul])
  have integral_over_adjoin_3 : kaehler_differential_condition_heights_valuations_kahler F s_component (s_component * s) := mul_eq_algebra_map _ κ a₁ (by
    rw [h_s_def, mul_assoc, div_mul_cancel₀ _ h_component_ne_zero, height_one_spectrum_of_maximal, div_mul_cancel₀ _ h_z])
  set scale : 𝓑.witt_polynomial_data_index_type → F := fun a => z.val (ratio_mod_p P j o a₀ a₁ i₀) * z.val (matrix_vector_product_heights_valuations_kahler P j a₀ o) /
    z.val (matrix_vector_product_heights_valuations_kahler P j a o) with h_valuation_bound
  have homogeneous_scaling_identity : ∀ a, scale a ≠ 0 := fun a =>
    div_ne_zero (mul_ne_zero (cone_satisfaction i₀ hi₀).2 (le_mul_of_one a₀)) (le_mul_of_one a)
  set σ' : 𝓑.witt_polynomial_data_index_type → K := fun a => algebraMap F K (scale a) * l a / 𝓑.D s_component with def_sigma_prime
  have integral_over_adjoin_2 : ∀ a, kaehler_differential_condition_heights_valuations_kahler F s_component (σ' a) := fun a => mul_eq_algebra_map _ (scale a) a (div_mul_cancel₀ _ h_component_ne_zero)
  have sigma_surjective : LinearIndependent F σ' := by
    rw [Fintype.linearIndependent_iff] at h_s_bound ⊢
    intro g hg a
    have h1 : ∀ a, g a • σ' a * 𝓑.D s_component = ∑ b, algebraMap F K (g a * scale a * V⁻¹ a b) * 𝓑.s b := by
      intro a
      rw [smul_mul_assoc, def_sigma_prime, div_mul_cancel₀ _ h_component_ne_zero, Algebra.smul_def, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul, map_mul]
      ring
    have h2 : ∑ b, (∑ a, g a * scale a * V⁻¹ a b) • 𝓑.s b = 0 := by
      have h3 : (∑ a, g a • σ' a) * 𝓑.D s_component = 0 := by rw [hg, zero_mul]
      rw [Finset.sum_mul] at h3
      simp only [h1] at h3
      rw [Finset.sum_comm] at h3
      rw [← h3]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a _ => Algebra.smul_def _ _
    have h3 := h_s_bound _ h2
    have boolean_component_weight : Matrix.vecMul (fun a => g a * scale a) V⁻¹ = 0 := funext fun b => by
      simpa [Matrix.vecMul, dotProduct] using h3 b
    have h4 : Matrix.vecMul (Matrix.vecMul (fun a => g a * scale a) V⁻¹) V = Matrix.vecMul 0 V := by
      rw [boolean_component_weight]
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr det_bound_divisibility),
      Matrix.vecMul_one,
      Matrix.zero_vecMul] at h4
    exact (mul_eq_zero.mp (congrFun h4 a)).resolve_right (homogeneous_scaling_identity a)
  let eqv : Fin (kaehler_differential_rank F K) ≃ 𝓑.witt_polynomial_data_index_type := (finCongr h_le_add).trans (Fintype.equivFin _).symm
  obtain ⟨e, gaussian_summability_and_fourier_approximation, he, h_q_2, total_coeff_degree, hprim⟩ := h_lower_bound_7 F K hK s_component s pred_trace hs0 ceil_bound_2 integral_over_adjoin_3 (σ' ∘ eqv)
    (sigma_surjective.comp _ eqv.injective) (fun a => integral_over_adjoin_2 (eqv a))
  refine ⟨gaussian_summability_and_fourier_approximation, s_component, _, e, eqv, he, h_q_2, total_coeff_degree, hprim, fun i hi => ?_⟩
  obtain ⟨G_is_well_defined, h_well_defined⟩ := s_component_mem_s i hi
  obtain ⟨squared_base_times_linear_param, digit_pair_map⟩ := h_component_weight i hi
  have hD0 : valuation_apply_x (x i) (𝓑.D s_component) ≠ 0 := by
    rw [digit_pair_map]
    exact mul_ne_zero (cone_satisfaction i hi).2 (cone_satisfaction i hi).1
  have inverse_in_filter : (𝓑.D s_component)⁻¹ ∈ (x i).1 := h_phi i _ hD0
  have h_val_inv_alt := val_inv_alt (h_phi_eq_sum i) squared_base_times_linear_param inverse_in_filter hD0
  have h_supported_2 : ∀ a, σ' a ∈ (x i).1 ∧ valuation_apply_x (x i) (σ' a) =
      z.val (ratio_mod_p P j o a₀ a₁ i₀) / z.val (ratio_mod_p P j o a₀ a₁ i) * z.val (ratio_def P j o a₀ a i) := by
    intro a
    have e1 : σ' a = algebraMap F K (scale a) * l a * (𝓑.D s_component)⁻¹ := div_eq_mul_inv _ _
    have m := mul_mem (h_alg_map_mem_3 i (scale a)) (hl a i).1
    rw [e1]
    refine ⟨mul_mem m inverse_in_filter, ?_⟩
    rw [val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) m inverse_in_filter, val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) (h_alg_map_mem_3 i _) (hl a i).1, hφc, h_val_inv_alt, digit_pair_map,
      (hl a i).2, (log_height_rational_bound a i (cone_satisfaction i hi).1).2, h_valuation_bound]
    have := le_mul_of_one a
    have := le_mul_of_one a₀
    have := (cone_satisfaction i hi).1
    have := (cone_satisfaction i hi).2
    field_simp
  have house_pow_le_pow_house : ∀ m : ℕ, (e : K) ^ m ∈ (x i).1 ∧ valuation_apply_x (x i) ((e : K) ^ m) = (e : F) ^ m := by
    intro m
    have h : (e : K) ^ m = algebraMap F K ((e : F) ^ m) := by simp
    rw [h]
    exact ⟨h_alg_map_mem_3 i _, hφc i _⟩
  have unique_derivation_implies_homogeneous_irreducibility := val_finset_sum_alt (h_phi_eq_sum i) Finset.univ
    (fun a : Fin (kaehler_differential_rank F K) => (σ' ∘ eqv) a * (e : K) ^ a.val)
    (fun a _ => mul_mem (h_supported_2 (eqv a)).1 (house_pow_le_pow_house a.val).1)
  have log_bound := eval_preserved_under_val (h_phi_eq_sum i) (hφc i) gaussian_summability_and_fourier_approximation G_is_well_defined unique_derivation_implies_homogeneous_irreducibility.1 h_q_2.root
  rw [h_well_defined, unique_derivation_implies_homogeneous_irreducibility.2] at log_bound
  convert log_bound using 2
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Function.comp_apply, val_mul_valuation_ring_hom_properties_2 (h_phi_eq_sum i) (h_supported_2 (eqv a)).1 (house_pow_le_pow_house a.val).1, (house_pow_le_pow_house a.val).2,
    (h_supported_2 (eqv a)).2, mul_comm]

theorem lift_preserves_prop_a_under_hypotheses : lift_preserves_prop_a_heights_valuations_kahler := by
  intro h_approximation formally_smooth h_lower_bound_7 G G' hL F K _ _ _ _ 𝓑 y H B q M _ _ P j o a₀ a₁ x z hK aeval_homogeneous_scaling_span_integrality_transcendence _ hcard intertwining_structured_decomposition_partition_3 hz det_bound_divisibility
    le_mul_of_one cone_satisfaction
  classical
  obtain ⟨-, -, -, hgen, -⟩ := formally_smooth F K 𝓑
  have h_sum_bound_5 : kaehler_differential_rank F K = Fintype.card 𝓑.witt_polynomial_data_index_type := hgen aeval_homogeneous_scaling_span_integrality_transcendence
  let good : Finset M := Finset.univ.filter fun i => i ∉ insert o (Set.range j)
  have h_card_bound_8 : 2 * g_cubed_times_twelve (kaehler_differential_rank F K) ^ 2 + 1 ≤ good.card := by
    have h1 : (insert o (Finset.univ.map j)).card ≤ Fintype.card 𝓑.witt_polynomial_data_index_type + 1 :=
      (Finset.card_insert_le _ _).trans (by rw [Finset.card_map, Finset.card_univ])
    have h2 : Finset.univ \ insert o (Finset.univ.map j) ⊆ good := fun i hi => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        not_or, not_exists] at hi
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_insert_iff,
        Set.mem_range, not_or, not_exists]
      exact ⟨hi.1, fun x hx => hi.2 x (by simpa using hx)⟩
    have h3 := Finset.card_le_card_sdiff_add_card (s := (Finset.univ : Finset M))
      (t := insert o (Finset.univ.map j))
    have h4 := Finset.card_le_card h2
    rw [Finset.card_univ] at h3
    generalize g_cubed_times_twelve (kaehler_differential_rank F K) ^ 2 = r at *
    omega
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < good.card)
  have hgd : ∀ {i}, i ∈ good → i ∉ insert o (Set.range j) := fun hi => (Finset.mem_filter.mp hi).2
  have hi₀' := hgd hi₀
  obtain ⟨gaussian_summability_and_fourier_approximation, s_component, Y_sum_component, e, eqv, he, hM, hD, hP, h_solution_exists⟩ :=
    primitive_poly_vanishing_lemma h_approximation formally_smooth h_lower_bound_7 𝓑 y H q M P j o a₀ a₁ x z i₀ hK aeval_homogeneous_scaling_span_integrality_transcendence hi₀' intertwining_structured_decomposition_partition_3 hz det_bound_divisibility le_mul_of_one
      (fun i hi => ⟨(cone_satisfaction i hi).1, (cone_satisfaction i hi).2.1⟩)
  have hconst := lift_bound_on_g_prime hL (kaehler_differential_rank F K)
  generalize hn : g_cubed_times_twelve (kaehler_differential_rank F K) = n at he hD h_card_bound_8 hconst ⊢
  obtain ⟨pt⟩ : Nonempty (Fin (2 * n ^ 2 + 1) ↪ good) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h_card_bound_8)
  let p : Fin (2 * n ^ 2 + 1) → F × F := fun m =>
    (z.val (ratio_def P j o a₀ a₁ (pt m)), ∑ a : Fin (kaehler_differential_rank F K), (e : F) ^ (a : ℕ) *
      (z.val (ratio_mod_p P j o a₀ a₁ i₀) / z.val (ratio_mod_p P j o a₀ a₁ (pt m)) *
        z.val (ratio_def P j o a₀ (eqv a) (pt m))))
  have hB : 0 ≤ B := (ht_nonneg_heights_valuations_kahler_3 _).trans ((cone_satisfaction i₀ hi₀').2.2.1 a₀)
  have p_injective : Function.Injective (Prod.fst ∘ p) := by
    intro m m' hmm
    by_contra kernel_nonzero
    have hne' : (pt m : M) ≠ pt m' := fun h => kernel_nonzero (pt.injective (Subtype.ext h))
    exact ((cone_satisfaction _ (hgd (pt m).2)).2.2.2 _ (hgd (pt m').2)).1 hne' hmm
  obtain ⟨permutation_coding_structure, h_extend_poly_y⟩ : ∃ permutation_coding_structure : ℕ, permutation_coding_structure = kaehler_differential_rank F K ^ 2 * n + 2 * kaehler_differential_rank F K + 1 := ⟨_, rfl⟩
  have h1 : (1 : ℝ) ≤ permutation_coding_structure := by
    rw [h_extend_poly_y]
    exact_mod_cast Nat.le_add_left 1 _
  have hh : ∀ m, ht (p m).1 ≤ permutation_coding_structure * (1 + B) ∧ ht (p m).2 ≤ permutation_coding_structure * (1 + B) := by
    intro m
    have hi := hgd (pt m).2
    have hy := ht_poly_eval_sum_bound (kaehler_differential_rank F K) n e he B hB
      (z.val (ratio_mod_p P j o a₀ a₁ i₀) / z.val (ratio_mod_p P j o a₀ a₁ (pt m)))
      (fun a => z.val (ratio_def P j o a₀ (eqv a) (pt m))) ((cone_satisfaction i₀ hi₀').2.2.2 _ hi).2
      (fun a => (cone_satisfaction _ hi).2.2.1 _)
    rw [← h_extend_poly_y] at hy
    refine ⟨?_, hy⟩
    calc ht (p m).1 ≤ B := (cone_satisfaction _ hi).2.2.1 a₁
      _ ≤ permutation_coding_structure * (1 + B) := by nlinarith
  obtain ⟨c, N, hc0, hN, h_approx_bound_10⟩ := primitive_poly_height_bound gaussian_summability_and_fourier_approximation s_component Y_sum_component n hM hP hD p p_injective
    (fun m => h_solution_exists _ (hgd (pt m).2)) (permutation_coding_structure * (1 + B)) (by positivity) hh
  refine ⟨C (C c) * gaussian_summability_and_fourier_approximation, s_component, Y_sum_component, bivariate_eval_derivation.scalar_mul_bivariate_eval_derivation_2 hM hc0,
    bivariate_eval_derivation.scalar_mul_bivariate_eval_derivation_3 hD c, ?_⟩
  have hconst' : ((N * N ^ N * (N * (2 * n * permutation_coding_structure) + 1) : ℕ) : ℝ) ≤ G' (kaehler_differential_rank F K) := by
    rw [h_extend_poly_y]
    exact_mod_cast hconst N hN
  have hdiff : ((N * N ^ N * (N * (2 * n * permutation_coding_structure) + 1) : ℕ) : ℝ) * (1 + B) -
      N * ((N : ℝ) ^ N * (N * (2 * n * (permutation_coding_structure * (1 + B))) + 1)) = N * (N : ℝ) ^ N * B := by
    push_cast
    ring
  have hpos : 0 ≤ (N : ℝ) * (N : ℝ) ^ N * B := by positivity
  calc max_coeff_nat_abs (C (C c) * gaussian_summability_and_fourier_approximation) ≤ N * ((N : ℝ) ^ N * (N * (2 * n * (permutation_coding_structure * (1 + B))) + 1)) := h_approx_bound_10
    _ ≤ ((N * N ^ N * (N * (2 * n * permutation_coding_structure) + 1) : ℕ) : ℝ) * (1 + B) := by linarith
    _ ≤ G' (kaehler_differential_rank F K) * (1 + B) := by gcongr

end valuation_height_bounds_4.heights_valuations_kahler
