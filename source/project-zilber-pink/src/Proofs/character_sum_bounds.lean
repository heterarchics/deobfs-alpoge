import Mathlib
import Proofs.analytic_closure_props
set_option autoImplicit false

noncomputable section
namespace bilinear_form_shift_operator
open Matrix Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private lemma character_trivial_on_integers (z : ℤ) : exp_decay_factor z = 1 := by
  rw [exp_decay_factor, show 2 * (Real.pi : ℂ) * I * ((z : ℝ) : ℂ) = z * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I z

private lemma unit_circle_char_power_rule (t : ℝ) (q : ℕ) : exp_decay_factor t ^ q = exp_decay_factor (q * t) := by
  rw [exp_decay_factor, exp_decay_factor, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma q_param_norm_formula (t : ℝ) : ‖exp_decay_factor t‖ = 1 := by
  rw [exp_decay_factor, show 2 * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq ι] in
private lemma quadratic_form_scalar_multiplication (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) (c : ℝ) (x : ι → ℝ) :
    norm_sq_of_bounded_degree E J (c • x) = c ^ 2 * norm_sq_of_bounded_degree E J x := by
  simp only [norm_sq_of_bounded_degree, alternating_bilinear_form_siegel_parabolic_covering, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

omit [DecidableEq ι] in
private lemma character_sum_is_root_of_unity_phase (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    ∃ ζ : ℂ, ζ ^ (2 * N ^ 2) = 1 ∧ structure_morphism_data E (apply_group_element_at_index N a) θ (apply_group_element_at_index N b) = ζ * θ (apply_group_element_at_index N (a + b)) := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hfr : ∀ c : ι → ℤ, apply_group_element_at_index N c = (1 / (N : ℝ)) • evaluate_over_D c := by
    intro c; funext i; simp only [apply_group_element_at_index, evaluate_over_D, Pi.smul_apply, smul_eq_mul]; ring
  have hint : evaluate_over_D a ⬝ᵥ (E.map (Int.cast : ℤ → ℝ)) *ᵥ evaluate_over_D b = ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    simp [evaluate_over_D, dotProduct, mulVec, Int.cast_sum, Int.cast_mul]
  have hom : alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) = (1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) := by
    rw [alternating_bilinear_form_siegel_parabolic_covering, hfr, hfr, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hint, smul_eq_mul,
      smul_eq_mul]
    ring
  refine ⟨exp_decay_factor (alternating_bilinear_form_siegel_parabolic_covering E (apply_group_element_at_index N a) (apply_group_element_at_index N b) / 2), ?_, ?_⟩
  · rw [unit_circle_char_power_rule, hom, show ((2 * N ^ 2 : ℕ) : ℝ) * ((1 / (N : ℝ)) ^ 2 * ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) / 2) =
      ((a ⬝ᵥ E *ᵥ b : ℤ) : ℝ) by push_cast; field_simp, character_trivial_on_integers]
  · rw [structure_morphism_data, add_comm (apply_group_element_at_index N b)]
    congr 2
    funext i
    simp only [apply_group_element_at_index, Pi.add_apply]
    push_cast
    ring

omit [DecidableEq ι] in
private lemma character_sum_norm_exponential_bound {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ}
    (hD : structure_ambient_group_axioms k θ η) (y x : ι → ℝ) : ‖structure_morphism_data E y θ x‖ ≤ Real.exp η := by
  rw [structure_morphism_data, norm_mul, q_param_norm_formula, one_mul]
  exact hD.sup _

omit [DecidableEq ι] in
private lemma character_sum_is_integral_over_integers {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : structure_ambient_group_axioms k θ η) {N : ℕ} (hN : 0 < N) (a b : ι → ℤ) :
    IsIntegral ℤ (structure_morphism_data E (apply_group_element_at_index N a) θ (apply_group_element_at_index N b)) := by
  obtain ⟨ζ, hζ, he⟩ := character_sum_is_root_of_unity_phase E θ hN a b
  rw [he]
  refine IsIntegral.mul (IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_) (hD.int N _ hN)
  rw [hζ]
  exact isIntegral_one

omit [DecidableEq ι] in
private lemma galois_automorphism_exp_bound {E : Matrix ι ι ℤ} {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ}
    {η : ℝ} (hD : structure_ambient_group_axioms k θ η) {N : ℕ} (hN : 0 < N) (σ : ℂ ≃+* ℂ) (a b : ι → ℤ) :
    ‖σ (structure_morphism_data E (apply_group_element_at_index N a) θ (apply_group_element_at_index N b))‖ ≤ Real.exp η := by
  obtain ⟨ζ, hζ, he⟩ := character_sum_is_root_of_unity_phase E θ hN a b
  have h1 : ‖σ ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) (by positivity)
  rw [he, map_mul, norm_mul, h1, one_mul]
  exact hD.conj σ N _ hN

private lemma galois_degree_subgroup_bound (k K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K]
    [IsGalois ℚ K] (h_log_le_sub_one_2 : k ≤ K) (H : Subgroup (K ≃ₐ[ℚ] K))
    (hH : ∀ σ : K ≃ₐ[ℚ] K, (∀ x : K, (x : ℂ) ∈ k → σ x = x) → σ ∈ H) :
    Module.finrank ℚ K ≤ Module.finrank ℚ k * Nat.card H := by
  have := AlgEquiv.fintype ℚ K
  set k' : IntermediateField ℚ K := IntermediateField.restrict h_log_le_sub_one_2
  have hk' : Module.finrank ℚ k' = Module.finrank ℚ k :=
    (IntermediateField.restrictAlgEquiv h_log_le_sub_one_2).toLinearEquiv.finrank_eq.symm
  have hfix : k'.fixingSubgroup ≤ H := fun σ hσ =>
    hH σ fun x hx => hσ ⟨x, (IntermediateField.mem_restrict h_log_le_sub_one_2 x).mpr hx⟩
  rw [← Module.finrank_mul_finrank ℚ k' K, hk', ← IsGalois.card_fixingSubgroup_eq_finrank k']
  exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hfix)

private lemma vanishing_implies_small_exponential_sum (hA1 : tree_edge) (coeff_map_3 : coeff_map_ideal_image) {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
    {θ : (ι → ℝ) → ℂ} {k : IntermediateField ℚ ℂ} {η : ℝ} (height_product_bound : section_retraction_structure E J θ) (hD : structure_ambient_group_axioms k θ η)
    {r : ℕ} (Y : Fin r → ι → ℝ) (ξ : Fin r → ℂ) (p w : ι → ℝ) (hw : 0 < norm_sq_of_bounded_degree E J w)
    (h0 : ∀ j : ℤ, ∑ i, ξ i * structure_morphism_data E (Y i) θ (p + (j : ℝ) • w) = 0) (t : ℝ) :
    ‖∑ i, ξ i * structure_morphism_data E (Y i) θ (p + t • w)‖ ≤
      3 * Real.exp (-1 / (90 * norm_sq_of_bounded_degree E J w)) * (Real.exp η * ∑ i, ‖ξ i‖) := by
  obtain ⟨-, h_symplectic_invariance, hsum⟩ := hA1 ι E J
  have hf : smooth_decay_condition E J fun x => ∑ i, ξ i * structure_morphism_data E (Y i) θ x :=
    hsum r ξ (fun i => structure_morphism_data E (Y i) θ) fun i => h_symplectic_invariance (Y i) θ height_product_bound.jet_implies
  have hβ : ∀ x, ‖∑ i, ξ i * structure_morphism_data E (Y i) θ x‖ ≤ Real.exp η * ∑ i, ‖ξ i‖ := by
    intro x
    calc ‖∑ i, ξ i * structure_morphism_data E (Y i) θ x‖ ≤ ∑ i, ‖ξ i * structure_morphism_data E (Y i) θ x‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖ξ i‖ * Real.exp η := Finset.sum_le_sum fun i _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (character_sum_norm_exponential_bound hD _ _) (norm_nonneg _)
      _ = Real.exp η * ∑ i, ‖ξ i‖ := by rw [Finset.mul_sum]; simp_rw [mul_comm]
  calc ‖∑ i, ξ i * structure_morphism_data E (Y i) θ (p + t • w)‖
      ≤ 3 * (Real.exp η * ∑ i, ‖ξ i‖) * Real.exp (-1 / (90 * norm_sq_of_bounded_degree E J w)) :=
        coeff_map_3 ι E J (fun x => ∑ i, ξ i * structure_morphism_data E (Y i) θ x) _ p w hf hβ hw h0 t
    _ = _ := by ring

omit [Fintype ι] [DecidableEq ι] in
private lemma reduction_additive (N : ℕ) (a b : ι → ℤ) : truncated_composition_in_kernel N (a + b) = truncated_composition_in_kernel N a + truncated_composition_in_kernel N b := by
  funext i; simp [truncated_composition_in_kernel]

omit [Fintype ι] [DecidableEq ι] in
private lemma int_smul (N : ℕ) (z : ℤ) (a : ι → ℤ) : truncated_composition_in_kernel N (z • a) = z • truncated_composition_in_kernel N a := by
  funext i; simp [truncated_composition_in_kernel]

omit [Fintype ι] [DecidableEq ι] in
private lemma nat_smul (N c : ℕ) (a : ι → ℤ) : truncated_composition_in_kernel N (c • a) = c • truncated_composition_in_kernel N a := by
  funext i; simp [truncated_composition_in_kernel]

omit [Fintype ι] [DecidableEq ι] in
private lemma round_trip_zmod (N : ℕ) [NeZero (2 * N ^ 2)] (q : ι → ZMod (2 * N ^ 2)) :
    truncated_composition_in_kernel N (fun i => ((q i).val : ℤ)) = q := by
  funext i; simp [truncated_composition_in_kernel]

theorem period_domain_main_implication_chain : tree_edge → coeff_map_ideal_image → completion_graph_closure → zero_sum_existence → connected_component_subgroup → galois_module_decomposition → lattice_fundamental_domain_bound → main_rank_bound := by
  intro hA1 coeff_map_3 chain_link spectrum_map_comp_3 edge_to_component monotone_growth_cond lattice_domain_bound ι _ _ E J θ k _ η L N' M ω y height_product_bound hD hN' hL hω h_orthogonal_nilpotent l_prime_exists hM
    hy hineq n
  obtain ⟨scaled_bound, hshift, h_matrix_identity_3⟩ := edge_to_component ι E J θ height_product_bound
  obtain ⟨N, card_def_2⟩ : ∃ N : ℕ, N = 2 ^ (n + 1) * M * N' := ⟨_, rfl⟩
  have hN : 0 < N := by rw [card_def_2]; positivity
  have : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨m, h_m_def_2⟩ : ∃ m : ℕ, m = 2 ^ (n + 1) * N' := ⟨_, rfl⟩
  have h_even_n : Even N := ⟨2 ^ n * M * N', by rw [card_def_2]; ring⟩
  have h_reduction_bound : (N : ℝ) = 2 ^ (n + 1) * M * N' := by rw [card_def_2]; push_cast; ring
  have h_abs_m_eq : (m : ℝ) = 2 ^ (n + 1) * N' := by rw [h_m_def_2]; push_cast; ring
  have h_integral : (0 : ℝ) < M := by exact_mod_cast hM
  have n_prime_pos : (0 : ℝ) < N' := by exact_mod_cast hN'
  set V : Set ℂ := Set.range (fun ad_orthogonality : (ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) =>
    epsilon_lift E θ N ad_orthogonality.1 ad_orthogonality.2) ∪ {exp_decay_factor (1 / (2 * N ^ 2))} with hV
  have finite_dim : V.Finite := (Set.finite_range _).union (Set.finite_singleton _)
  have h_is_integral_8 : ∀ x ∈ V, IsIntegral ℚ x := by
    rintro x (⟨⟨a, b⟩, rfl⟩ | hx)
    · exact (character_sum_is_integral_over_integers (E := E) hD hN _ _).tower_top
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (n := 2 * N ^ 2) (by positivity) ?_
      have h1 : ((2 * N ^ 2 : ℕ) : ℝ) * (1 / (2 * (N : ℝ) ^ 2)) = ((1 : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [unit_circle_char_power_rule, h1, character_trivial_on_integers]
      exact isIntegral_one
  obtain ⟨K, h_field_ext_7, group_morphism_k, h_log_le_sub_one_2, hVK, ring_hom_ext_via_adic_hausdorff⟩ := spectrum_map_comp_3 k V finite_dim h_is_integral_8
  have := h_field_ext_7
  have := group_morphism_k
  have h_aux_in_k : ∀ a b, epsilon_lift E θ N a b ∈ K := fun a b => hVK (Or.inl ⟨(a, b), rfl⟩)
  have h_partial_diag_in_k : exp_decay_factor (1 / (2 * N ^ 2)) ∈ K := hVK (Or.inr rfl)
  obtain ⟨𝒢, group_action_exists, h𝒢⟩ := monotone_growth_cond ι E J θ k K η N m L h_aux_in_k height_product_bound hD hN h_even_n h_log_le_sub_one_2 h_partial_diag_in_k ring_hom_ext_via_adic_hausdorff l_prime_exists
  let _ : DistribMulAction ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2)))
      (ι → ZMod (2 * N ^ 2)) := LinearEquiv.applyDistribMulAction
  let _ : DistribMulAction 𝒢 (ι → ZMod (2 * N ^ 2)) :=
    DistribMulAction.compHom _ ((MonoidHom.snd _ _).comp 𝒢.subtype)
  let existence_positive_bound_from_hypotheses : (ι → ℤ) →+ (ι → ZMod (2 * N ^ 2)) :=
    { toFun := fun a => truncated_composition_in_kernel N (m • a)
      map_zero' := by funext i; simp [truncated_composition_in_kernel]
      map_add' := fun a b => by rw [smul_add, reduction_additive] }
  let S₀ : AddSubgroup (ι → ZMod (2 * N ^ 2)) := L.map existence_positive_bound_from_hypotheses
  let w : ι → ZMod (2 * N ^ 2) := truncated_composition_in_kernel N ((2 * N') • ω)
  let Φ : (ι → ZMod (2 * N ^ 2)) → (ι → ZMod (2 * N ^ 2)) → K := fun a b => ⟨epsilon_lift E θ N a b, h_aux_in_k a b⟩
  have hΦ : ∀ a c : ι → ℤ, (Φ (truncated_composition_in_kernel N a) (truncated_composition_in_kernel N c) : ℂ) = structure_morphism_data E (apply_group_element_at_index N a) θ (apply_group_element_at_index N c) :=
    fun a c => scaled_bound N hN a c
  choose b hb using fun i => h_matrix_identity_3 L N' (y i) hN' hL (hy i)
  let y' : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2) :=
    fun i => truncated_composition_in_kernel N ((2 ^ (n + 1) * M) • b i)
  have hy' : ∀ i c, (Φ (y' i) (truncated_composition_in_kernel N c) : ℂ) = structure_morphism_data E (y i) θ (apply_group_element_at_index N c) := by
    intro i c
    rw [hΦ, hb i]
    congr 1
    funext l
    simp only [apply_group_element_at_index, Pi.smul_apply, nsmul_eq_mul]
    rw [h_reduction_bound]; push_cast; field_simp
  let ω' : ι → ℝ := (1 / M : ℝ) • evaluate_over_D ω
  have h_omega_ge_half : 0 < norm_sq_of_bounded_degree E J ω' := by
    rw [quadratic_form_scalar_multiplication]
    refine mul_pos (by positivity) (height_product_bound.to_mvpolynomial.pos _ fun h => h_orthogonal_nilpotent ?_)
    funext l; simpa [evaluate_over_D] using congr_fun h l
  let ε : ℝ := 3 * Real.exp (-1 / (90 * norm_sq_of_bounded_degree E J ω'))
  have hstab : ∀ γ : 𝒢, ∀ x ∈ S₀, γ • x ∈ S₀ := by
    rintro γ x ⟨a, ha, rfl⟩
    obtain ⟨a', ha', he⟩ := (h𝒢 γ γ.2).1 a ha
    exact ⟨a', ha', he.symm⟩
  have hw : 2 ^ n • w ∈ S₀ := by
    refine ⟨ω, hω, ?_⟩
    show truncated_composition_in_kernel N (m • ω) = 2 ^ n • truncated_composition_in_kernel N ((2 * N') • ω)
    rw [nat_smul, nat_smul, smul_smul, h_m_def_2]
    congr 1; ring
  have total_coeff_degree : Module.finrank ℚ K ≤
      Module.finrank ℚ k * Nat.card ((MonoidHom.fst _ _).comp 𝒢.subtype).range := by
    refine galois_degree_subgroup_bound k K h_log_le_sub_one_2 _ fun σ hσ => ?_
    obtain ⟨u, hu⟩ := group_action_exists σ hσ
    exact ⟨⟨(σ, u), hu⟩, rfl⟩
  have hint : ∀ a b, IsIntegral ℤ (Φ a b) := by
    intro a b
    have h := character_sum_is_integral_over_integers (E := E) hD hN (fun l => ((a l).val : ℤ)) (fun l => ((b l).val : ℤ))
    exact (isIntegral_algHom_iff (K.val.restrictScalars ℤ) Subtype.val_injective).mp h
  have hconj : ∀ (σ : K ≃ₐ[ℚ] K) a b, ‖(σ (Φ a b) : ℂ)‖ ≤ Real.exp η := by
    intro σ a b
    obtain ⟨σ', hσ'⟩ := ring_hom_ext_via_adic_hausdorff σ
    rw [← hσ']
    exact galois_automorphism_exp_bound hD hN σ' _ _
  have h_extra_46 : ∀ (γ : 𝒢) a, ∃ (a' : ι → ZMod (2 * N ^ 2)) (c : ℂ), ‖c‖ = 1 ∧
      ∀ b, (((MonoidHom.fst _ _).comp 𝒢.subtype) γ (Φ a b) : ℂ) = c * Φ a' (γ • b) :=
    fun γ a => (h𝒢 γ γ.2).2 a
  have house_zero_eq_zero_house_function_and_theta_polynomials : ∀ (a : Fin (2 * M ^ Fintype.card ι + 1) → ι → ZMod (2 * N ^ 2))
      (ξ : Fin (2 * M ^ Fintype.card ι + 1) → ℂ) (q : ι → ZMod (2 * N ^ 2)) (j : ℤ),
      (∀ x ∈ S₀, ∑ i, ξ i * Φ (a i) (q + x) = 0) →
        ‖∑ i, ξ i * Φ (a i) (q + j • w)‖ ≤ ε * (Real.exp η * ∑ i, ‖ξ i‖) := by
    intro a ξ q j h
    have key : ∀ c : ι → ℤ, ∑ i, ξ i * (Φ (a i) (q + truncated_composition_in_kernel N c) : ℂ) =
        ∑ i, ξ i * structure_morphism_data E (apply_group_element_at_index N fun l => ((a i l).val : ℤ)) θ (apply_group_element_at_index N ((fun l => ((q l).val : ℤ)) + c)) := by
      intro c
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hΦ, reduction_additive, round_trip_zmod, round_trip_zmod]
    have h0 : ∀ j' : ℤ, ∑ i, ξ i * structure_morphism_data E (apply_group_element_at_index N fun l => ((a i l).val : ℤ)) θ
        (apply_group_element_at_index N (fun l => ((q l).val : ℤ)) + (j' : ℝ) • ω') = 0 := by
      intro j'
      have := h (truncated_composition_in_kernel N (m • (j' • ω))) ⟨j' • ω, zsmul_mem hω j', rfl⟩
      rw [key] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      funext l
      simp only [apply_group_element_at_index, evaluate_over_D, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
      push_cast; simp only [h_reduction_bound, h_abs_m_eq]; field_simp
    have hbound := vanishing_implies_small_exponential_sum hA1 coeff_map_3 height_product_bound hD (fun i => apply_group_element_at_index N fun l => ((a i l).val : ℤ)) ξ
      (apply_group_element_at_index N fun l => ((q l).val : ℤ)) ω' h_omega_ge_half h0 ((j : ℝ) / 2 ^ n)
    have hq : q + j • w = q + truncated_composition_in_kernel N ((j * (2 * N' : ℕ)) • ω) := by
      show q + j • truncated_composition_in_kernel N ((2 * N') • ω) = _
      rw [int_smul, nat_smul, ← natCast_zsmul, ← mul_smul]
    have existence_special_eigenvector : apply_group_element_at_index N ((fun l => ((q l).val : ℤ)) + (j * (2 * N' : ℕ)) • ω) =
        apply_group_element_at_index N (fun l => ((q l).val : ℤ)) + ((j : ℝ) / 2 ^ n) • ω' := by
      funext l
      simp only [apply_group_element_at_index, evaluate_over_D, ω', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast; simp only [h_reduction_bound]; field_simp; ring
    rw [hq, key, existence_special_eigenvector]
    exact hbound
  have hP : ∃ P : Finset (ι → ZMod (2 * N ^ 2)), P.card ≤ M ^ Fintype.card ι ∧ ∀ x ∈ S₀,
      ∃ p ∈ P, ∃ c : ℂ, ∀ i, (Φ (y' i) x : ℂ) = c * Φ (y' i) p := by
    obtain ⟨P₀, h_exists_p, hP₀⟩ := (lattice_domain_bound ι).1 L M hM
    refine ⟨P₀.image existence_positive_bound_from_hypotheses, Finset.card_image_le.trans h_exists_p, ?_⟩
    rintro x ⟨a, ha, rfl⟩
    obtain ⟨p, hp, b', hb', rfl⟩ := hP₀ a ha
    obtain ⟨c, hc⟩ := hshift L (apply_group_element_at_index N (m • p)) b' hb'
    refine ⟨existence_positive_bound_from_hypotheses p, Finset.mem_image_of_mem _ hp, c, fun i => ?_⟩
    show (Φ (y' i) (truncated_composition_in_kernel N (m • (p + M • b'))) : ℂ) = c * Φ (y' i) (truncated_composition_in_kernel N (m • p))
    rw [hy', hy', ← hc (y i) (hy i)]
    congr 1
    funext l
    simp only [apply_group_element_at_index, evaluate_over_D, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    push_cast; simp only [h_reduction_bound, h_abs_m_eq]; field_simp
  have nonvanishing_log_representation : 2 * ((2 ^ Fintype.card ι : ℕ) : ℝ) * (Module.finrank ℚ k : ℝ) *
      Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) < -Real.log ε := by
    have hs : 0 < norm_sq_of_bounded_degree E J (evaluate_over_D ω) := by
      have h := h_omega_ge_half
      rw [quadratic_form_scalar_multiplication] at h
      exact pos_of_mul_pos_right h (by positivity)
    have e1 : Real.log ((2 * ((M ^ Fintype.card ι : ℕ) : ℝ) + 1) * Real.exp η) =
        Real.log (2 * (M : ℝ) ^ Fintype.card ι + 1) + η := by
      rw [Real.log_mul (by positivity) (Real.exp_pos η).ne', Real.log_exp]
      push_cast
      ring
    have e2 : -Real.log ε = (M : ℝ) ^ 2 / (90 * norm_sq_of_bounded_degree E J (evaluate_over_D ω)) - Real.log 3 := by
      show -Real.log (3 * Real.exp (-1 / (90 * norm_sq_of_bounded_degree E J ((1 / M : ℝ) • evaluate_over_D ω)))) = _
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, quadratic_form_scalar_multiplication]
      field_simp
      ring
    rw [e1, e2]
    push_cast
    linarith
  have : Finite (K ≃ₐ[ℚ] K) := by
    have := AlgEquiv.fintype ℚ K
    infer_instance
  have : Finite ((ι → ZMod (2 * N ^ 2)) ≃ₗ[ℤ] (ι → ZMod (2 * N ^ 2))) :=
    Finite.of_injective (fun e => (e : (ι → ZMod (2 * N ^ 2)) → ι → ZMod (2 * N ^ 2)))
      fun _ _ h => LinearEquiv.ext (congr_fun h)
  obtain ⟨ξ, xi_ne_zero, hξ⟩ := chain_link K (ι → ZMod (2 * N ^ 2)) 𝒢 (ι → ZMod (2 * N ^ 2))
    ((MonoidHom.fst _ _).comp 𝒢.subtype) S₀ w n (2 ^ Fintype.card ι) (Module.finrank ℚ k)
    (M ^ Fintype.card ι) Φ (Real.exp η) ε y' hstab hw ((lattice_domain_bound ι).2 N hN) total_coeff_degree
    (Real.one_le_exp hD.nonneg) (by positivity) hint hconj h_extra_46 house_zero_eq_zero_house_function_and_theta_polynomials hP nonvanishing_log_representation
  refine ⟨ξ, xi_ne_zero, fun j a ha => ?_⟩
  have h := hξ (existence_positive_bound_from_hypotheses (M • a)) ⟨M • a, nsmul_mem ha M, rfl⟩ (j * M)
  have hx : existence_positive_bound_from_hypotheses (M • a) + (j * M) • w = truncated_composition_in_kernel N (m • M • a + (j * M * (2 * N' : ℕ)) • ω) := by
    show truncated_composition_in_kernel N (m • M • a) + (j * M) • truncated_composition_in_kernel N ((2 * N') • ω) = _
    rw [reduction_additive]
    congr 1
    rw [int_smul, nat_smul, ← natCast_zsmul, ← mul_smul]
  rw [hx] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy']
  congr 2
  funext l
  simp only [apply_group_element_at_index, evaluate_over_D, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
  push_cast; simp only [h_reduction_bound, h_abs_m_eq]; field_simp; ring

end bilinear_form_shift_operator
