module

public import Proofs.automorphism_energy
public import Proofs.reduction_approximation
public import Proofs.cone_shift_invariance
public import Proofs.independence_decomposition
public import Proofs.reduction_modulo_prime_power
public import Proofs.projection_contraction_props
public import Proofs.outer_measure_properties
public import Proofs.perm_group_action_commutes

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace spectral_character_approximation.sieve_data_structure_spectral_character_approximation.shift_map_rank_additivity
open entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space additive_combinatorics_sieve additive_combinatorics_sieve.Field additive_combinatorics_sieve.Field.field_galois_approximation

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section section_name_7
open entropy_decomposition_determinant.module_map_teichmuller
variable {p : ℕ} [Fact p.Prime] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} [W.IsDense] {D : dense_data_structure W} (S : entropy_decomposition_determinant.module_map_teichmuller.zeta_measure_structure D) {n : ℕ}

theorem cone_shift_invariance_cone_shift_convolution_transfer {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, decreasing_truncated_sequence_prop n (a α)) {ϱ : ℝ≥0} (h1 : ∀ α, ∀ μ ∈ open_interval_one_to_p p, a α 0 μ ≤ ϱ) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : product_finite_type → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : product_finite_type → σ → ZMod (p ^ n)} (hE : uniform_random_variable E)
    (hi : Indep E Z) :
    Cone.cone_module_from_family S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ ϱ • kernel_quotient_path_construction W Z =
      Cone.cone_module_from_family S n a E ⊞₂ ϱ • kernel_quotient_path_construction W Z := by
  classical
  obtain ⟨h_k_exists_2, hi'⟩ := hi.rel_update hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := le_implies_shift_invariance (Cone.transform_preserves_validity S ha).eqv (Cone.cone_bounded_by_scalar_cone_evaluation_decomposition_2 S ha h1) h_k_exists_2 hi' fun d α => κ α d
  have hypothesis_name_2 : ∀ α, uniform_random_variable fun ω => E ω α := fun α =>
    hE.comp (surjective_add_hom_is_measurable (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have g_lt_encard : Cone.cone_module_from_family S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.cone_module_from_family S n a E :=
    finset_sum_congr_modular_pair_constructions fun α _ => Cone.cone_unit_scalar_invariance S (ha α) (u α) (hypothesis_name_2 α)
  rw [g_lt_encard] at key
  exact key

end section_name_7

theorem existence_independent_modular_map (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hP : P ∈ w.multiplicative_submultiplicative) (n : ℕ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {q : ν → ℕ} [∀ α, NeZero (q α)] (h_pow_bound_8 : ∀ α, (P : ℕ) ^ n ≤ q α)
    {X : ∀ α, product_finite_type → vec_mod_q w.D (q α)} (hX : uniform_random_variable fun o α => X α o) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {ε₀ : ℝ}
    (hε₀ : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q α ≤ ε₀) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n),
      w.evasion_condition_field_sieve_construction_2 P n ε₀ E (fun α => w.twisted_module_map 1 (X α)) ∧ Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  obtain ⟨F, shifted_polynomial_power, affine_theta_formula, h_ae_linear, hpr⟩ := multi_basis_approximation_mod_m (σ := ν) (m := m) (fun _ => w.basis_poly_term 1)
    (q := q) (X := X) hX one_point_weighted_sum_probabilistic_independence_bounds hXZ h_pow_bound_8
  let e2 : ((α : ν) → vec_mod_q w.D m × (w.D → Fin (q α / m))) ≃
      (ν → vec_mod_q w.D m) × ((α : ν) → (w.D → Fin (q α / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have zmod_two_2 := entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_equiv_map affine_theta_formula e2
  have hF : uniform_random_variable fun o (u : ν) => F u o :=
    entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_fst (E' := fun o (u : ν) => shifted_polynomial_power u o) zmod_two_2
  let poly_ring : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.ring_hom_map P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (basis_evaluation_map (w.basis_poly_term 1) poly_ring) := w.bijectivity_of_composed_map hP n
  refine ⟨fun i o => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert bijective_basis_map_preserves_surjectivity (w.basis_poly_term 1) poly_ring hb hF
  · have hrd : ∀ a, w.sieve_map_definition P n a = w.ring_hom_map P hP n a := fun a => by rw [main_construction_data_additive_combinatorics_sieve.sieve_map_definition, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.sieve_map_definition P n (τ' • a) = poly_ring τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, lift_vec_to_O (w.basis_poly_term 1) (X α o) =
        lift_vec_to_O (w.basis_poly_term 1) (F α o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power α o j : ℕ) : ℤ) • w.basis_poly_term 1 j →
        basis_evaluation_map (w.basis_poly_term 1) poly_ring (F α o) τ' = w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X α) o) := by
      intro o ho
      rw [hg, main_construction_data_additive_combinatorics_sieve.twisted_module_map, ho, map_add, map_zsmul, ring_hom_map_basis_expansion]
      simp only [basis_evaluation_map, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc probability_x (fun o => basis_evaluation_map (w.basis_poly_term 1) poly_ring (F α o) τ' ≠ w.sieve_map_definition P n (τ' • w.twisted_module_map 1 (X α) o))
        ≤ probability_x (fun o => lift_vec_to_O (w.basis_poly_term 1) (X α o) ≠
            lift_vec_to_O (w.basis_poly_term 1) (F α o) + (m : ℤ) • ∑ j, ((shifted_polynomial_power α o j : ℕ) : ℤ) • w.basis_poly_term 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q α := hpr α
      _ ≤ ε₀ := hε₀ α
  · refine Indep.mono h_ae_linear (fun ω ω' h => ?_) (entropy_decomposition_determinant.probabilistic_independence_bounds.independent_family_measure.indep_self Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem cone_convolution_transfer (w : main_construction_data_additive_combinatorics_sieve L) {P : Nat.Primes} (hSp : P ∈ w.multiplicative_submultiplicative) (h7 : 7 ≤ (P : ℕ)) (n : ℕ)
    [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν] [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, decreasing_truncated_sequence_prop n (A i)) {ϱ : ℝ≥0} (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → product_finite_type → 𝓞 L} {Δ : Type}
    [Fintype Δ] {Z : product_finite_type → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (ε : ν → 𝓞 L) (hfix : ∀ α (σ : L ≃ₐ[ℚ] L), σ • ε α = ε α)
    (u : ν → (ZMod ((P : ℕ) ^ n))ˣ) (hu : ∀ α, (u α : ZMod ((P : ℕ) ^ n)) = w.sieve_map_definition P n (ε α))
    (infinite_place_coefficient_data : ν → Δ → 𝓞 L) {τ₀ τ₁ : ℝ} (E₀ : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n))
    (h_disjoint_surj_4 : w.evasion_condition_field_sieve_construction_2 P n τ₀ E₀ V) (h_indep_29 : Indep (fun t i => E₀ i t) Z)
    (hV : ∀ α, probability_x (fun o => V' α o ≠ ε α * V α o + infinite_place_coefficient_data α (Z o)) ≤ τ₁) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n), w.evasion_condition_field_sieve_construction_2 P n (τ₀ + τ₁) E V' ∧
      (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P n (A i) (E i)) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z =
        (span_of_finset_pairwise Finset.univ fun i => w.omega_is_good.parallel_set P n (A i) (E₀ i)) ⊞₂ ϱ • kernel_quotient_path_construction (w.A.res P) Z := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨trunc_error_bound, h_proper_analytic_38⟩ := h_disjoint_surj_4
  set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n) := fun i c => w.sieve_map_definition P n (i.2 • infinite_place_coefficient_data i.1 c) with hκ'
  set U : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ := fun i => u i.1 with hU
  set E : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ n) :=
    fun i o => (U i : ZMod ((P : ℕ) ^ n)) * E₀ i o + κ' i (Z o) with hE
  have hs₁ := Indep.rel_update trunc_error_bound h_indep_29 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (U i)
  have hs₂ := Indep.rel_update hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
  have h_transfer_witness : uniform_random_variable (fun o i => E i o) := hs₂.1
  refine ⟨E, ⟨h_transfer_witness, fun α σ => ?_⟩, ?_⟩
  · have hb := entropy_decomposition_determinant.probabilistic_independence_bounds.sieve_projection_bounds.measure_subadditivity_union (h_proper_analytic_38 α σ) (hV α) (A := fun o =>
      E (α, σ) o ≠ w.sieve_map_definition P n (σ • V' α o)) (fun o h₁ h₂ => by
        simp only [not_not, ne_eq] at h₁ h₂ ⊢
        rw [h₂, smul_add, smul_mul', hfix, map_add, w.reduction_multiplicative_field_sieve_construction hSp, ← hu, ← h₁]
        try rfl)
    linarith
  · have key := cone_shift_invariance_cone_shift_convolution_transfer (w.sys P h7) hs (fun i μ _ => h1 i μ) U κ' trunc_error_bound h_indep_29
    have F_a_relation := congrArg (w.core P).core_morphism_map key
    erw [(w.core P).additive_probabilistic_independence_bounds, (w.core P).additive_probabilistic_independence_bounds, (w.core P).nnonneg_smul,
      (w.core P).localized_construction one_point_weighted_sum_probabilistic_independence_bounds] at F_a_relation
    simp only [Cone.cone_module_from_family, additive_combinatorics_sieve.core_linear_map] at F_a_relation
    simp only [additive_combinatorics_sieve.main_construction_data_additive_combinatorics_sieve.parallel_set, dif_pos h7]
    exact F_a_relation

theorem density_and_size_bound (w : main_construction_data_additive_combinatorics_sieve L) {sc : sieve_parameter_context} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m q : ℕ} {a : bounded_measurable_function L}
    (ha : chain_and_tails_property w sc c B m a) (hq : is_admissible_packing w sc m q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * ((P : ℕ) ^ m : ℕ) / q ≤ 7 / 8 * sc.τ ∧ (P : ℕ) ^ m ≤ q := by
  obtain ⟨-, -, g, ⟨⟨⟨-, term_dkpmwk⟩, hW⟩, -, -, supported_by_k_3⟩, -, -⟩ := ha
  obtain ⟨-, -, h_bound_122, term_rcuemq, -⟩ := hW
  have moller_column_decomposition : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_D_at_least_one
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supported_by_K_only := w.card_D_le_bound
  have hT := sc.sc_T_lower_bound
  have hτ := sc.tau_positive_2
  have hc1 : 1 ≤ w.supported_by_K_only := moller_column_decomposition.trans hdc
  have h_final_bound_2 : w.supported_by_K_only ^ 2 ≤ w.supported_by_K_only ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have c_lt_two_pow : 2 * w.supported_by_K_only ≤ sc.T + 1 := by nlinarith [sq_nonneg (w.supported_by_K_only - 1)]
  have h_continuous_3 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := h_continuous_3.trans h_bound_122
  have prime_factor_result : 0 < g.β := by linarith
  have h_product_ge_one : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_product_ge_one (by omega)).trans term_rcuemq
  have h_beta_tau_ge_one : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left term_dkpmwk prime_factor_result.le
    rwa [mul_inv_cancel₀ prime_factor_result.ne'] at this
  obtain ⟨-, h_diag⟩ := sc.scaled_component_has P hP
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have p_eq_maximal_ideal : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_diag m
  have pow_nonneg_y : 0 ≤ sc.Y ^ m := (pow_nonneg hP0 m).trans p_eq_maximal_ideal
  have h_root_exists_2 : sc.Y ^ m * sc.lo ≤ q := hq.1
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.2.one_lt.le)
  have of_target_result : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right pow_nonneg_y (by linarith)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    push_cast
    have s1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m :=
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
            mul_le_mul_of_nonneg_left p_eq_maximal_ideal (by linarith)
        _ ≤ (7 / 8 * sc.T) * sc.Y ^ m := mul_le_mul_of_nonneg_right (by linarith) pow_nonneg_y
    have s2 : (7 / 8 * sc.T) * sc.Y ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) pow_nonneg_y) h_beta_tau_ge_one
    have main_theorem_chain_2_main_implication_chains : 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) ≤ 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo pow_nonneg_y) (by linarith)
    have main_theorem_chain_3_main_implication_chains : 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) ≤ 7 / 8 * sc.τ * q :=
      mul_le_mul_of_nonneg_left h_root_exists_2 (by linarith)
    have e1 : (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) = 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    linarith
  · have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this

theorem distance_bound_cone_shift (w : main_construction_data_additive_combinatorics_sieve L) {sd : sieve_parameter_context} (hc : w.supported_by_K_only ≤ sd.T) (opaque_X_property_from_group_data : w.tendsto_to_zero_transverse_tendsto sd.ω) {ν : Type} [Fintype ν]
    [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, decreasing_truncated_sequence_prop sd.n (A i)) {ϱ : ℝ≥0}
    (h_kernel_cond : ϱ ≤ 1) (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → product_finite_type → 𝓞 L} {x x' : w.W.M.F}
    (hx' : w.good_reduction_element sd A V' x') (hx : w.good_reduction_element sd A V x) {Δ : Type} [Fintype Δ] {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : Loc Z) (hH : H Z ≤ sd.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sd.lo ∧ ε i = k) (infinite_place_coefficient_data : ν → Δ → 𝓞 L)
    (hV : ∀ i, probability_x (fun o => V' i o ≠ ε i * V i o + infinite_place_coefficient_data i (Z o)) ≤ sd.τ / 8)
    (hE : ∀ P ∈ sd.ω.S, ∃ E₀ : ν × (L ≃ₐ[ℚ] L) → product_finite_type → ZMod ((P : ℕ) ^ sd.n),
      w.evasion_condition_field_sieve_construction_2 P sd.n (7 / 8 * sd.τ) E₀ V ∧ Indep (fun t i => E₀ i t) Z) :
    dist (x' ⊞₂ ϱ • kernel_quotient_path_construction w.W Z) (x ⊞₂ ϱ • kernel_quotient_path_construction w.W Z) ≤ sd.e * sd.T ^ 2 := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ := sd.tau_positive_2
  have key := distance_bound_via_reduction hc opaque_X_property_from_group_data hx' hx one_point_weighted_sum_probabilistic_independence_bounds one_point_weighted_sum_probabilistic_independence_bounds hH hH h_kernel_cond h_kernel_cond (η := 0) fun P hP => by
    have hSp : P ∈ w.multiplicative_submultiplicative := opaque_X_property_from_group_data hP
    have h7 : 7 ≤ (P : ℕ) := sd.ω.prime_lower_bound_2 P hP
    have h_exists_bounded : sd.lo ≤ (P : ℝ) := (sd.scaled_component_has P hP).1
    obtain ⟨E₀, h_disjoint_surj_4, h_e_exists_2⟩ := hE P hP
    have hunit : ∀ i, ∃ u : (ZMod ((P : ℕ) ^ sd.n))ˣ, (u : ZMod ((P : ℕ) ^ sd.n)) = w.sieve_map_definition P sd.n (ε i) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ • ε i = ε i := by
      intro i
      rcases hε i with h | h | ⟨k, transition_matrix_existence, h_transition, h⟩ <;> rw [h]
      · exact ⟨1, (w.reduction_preserves_one hSp _).symm, fun σ => by
          first | simp | exact map_one (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)⟩
      · refine ⟨-1, ?_, fun σ => by simp⟩
        rw [map_neg, w.reduction_preserves_one hSp]
        simp
      · have build_W_prime_M_F_from_E : k < (P : ℕ) := by exact_mod_cast h_transition.trans_le h_exists_bounded
        have hcop : Nat.Coprime k ((P     : ℕ) ^ sd.n) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
            ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt transition_matrix_existence build_W_prime_M_F_from_E)))
        refine ⟨ZMod.unitOfCoprime k hcop, by rw [ZMod.coe_unitOfCoprime, w.reduction_of_nat_cast hSp], fun σ => ?_⟩
        first
          | (rw [← nsmul_one, smul_comm,  smul_one])
          | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) k
    choose u hu hfix using hunit
    obtain ⟨E, span_eps_eq_span_h, hcone⟩ := cone_convolution_transfer w hSp h7 sd.n hs h1 one_point_weighted_sum_probabilistic_independence_bounds ε hfix u hu infinite_place_coefficient_data E₀ h_disjoint_surj_4 h_e_exists_2 hV
    refine ⟨E, E₀, ⟨span_eps_eq_span_h.1, fun α σ => (span_eps_eq_span_h.2 α σ).trans (by linarith)⟩,
      ⟨h_disjoint_surj_4.1, fun α σ => (h_disjoint_surj_4.2 α σ).trans (by linarith)⟩, ?_⟩
    rw [w.projection_commutes_with_limit hSp one_point_weighted_sum_probabilistic_independence_bounds]
    exact ((congrArg (fun y => dist y _) hcone).trans (dist_self _)).le
  linarith

end spectral_character_approximation.sieve_data_structure_spectral_character_approximation.shift_map_rank_additivity
