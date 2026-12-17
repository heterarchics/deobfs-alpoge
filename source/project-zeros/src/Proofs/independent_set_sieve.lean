module

public import Proofs.parameter_construction_bounds
public import Proofs.covering_set_approximation

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace spectral_character_approximation.independent_set_frobenius_density

open additive_combinatorics_sieve additive_combinatorics_sieve.Field entropy_decomposition_determinant entropy_decomposition_determinant.probabilistic_independence_bounds normed_smul_metric_space

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def independent_set_existence_property (h : masking_structure L) (supported_by_K_only c : ℝ) (cp : ext_group_action_structure h.toExt) : Prop :=
  ∀ (p : place_type_measure_minkowski_constructions L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
    1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
    (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
    (∀ i, norm_from_origin (proj_onto_set (ℓ i).1) ≤ o ∧ norm_from_origin (proj_onto_set (ℓ i).2) ≤ o) →
    (∀ i, norm_from_origin (ℓ i).1 ≤ ρ / 2 ∧ norm_from_origin (ℓ i).2 ≤ ρ / 2) →
    2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
    (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → supported_by_K_only ≤ Real.exp E →
    ∃ S : dense_embedding_data h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (perturbed_pair_set h.toExt ℓ o) A ρ (c * supported_by_K_only * ρ ^ 2 * o)

theorem exists_uniform_exponent (hR : main_independence_existence L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : masking_structure L) (supported_by_K_only : ℝ) (m0 : ℕ),
    entropy_admissibility h supported_by_K_only m0 → ∃ cp : ext_group_action_structure h.toExt, independent_set_existence_property h supported_by_K_only c cp := hR

theorem indep_subset_monotone {h : masking_structure L} {cp : ext_group_action_structure h.toExt} {p : place_type_measure_minkowski_constructions L} {S : dense_embedding_data h cp p}
    {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hI : Indep S 𝒢 A ρ γ) (hsub : 𝒢' ⊆ 𝒢)
    (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (0 : ℝ) ≤ A := A.2
  have h_sl2_decomp : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ hA
  refine ⟨fun y u hy => hI.size y u (hsub hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hy z hz hap m hm hd
    linarith [hI.sup y u (hsub hy) z hz hap m hm hd]
  · intro y u hy z hz hap o ho hr
    linarith [hI.main_inequality_decay y u (hsub hy) z hz hap o ho hr]
  · intro y u hy z v hz boolean_component_weight hap
    exact (hI.birkhoff_bounded_difference y u (hsub hy) z v hz boolean_component_weight hap).trans h_sl2_decomp
  · intro y u hy z v hz boolean_component_weight hap
    exact (hI.drop y u (hsub hy) z v hz boolean_component_weight hap).trans h_sl2_decomp
  · intro y u hy z v hz boolean_component_weight hap
    linarith [hI.sub y u (hsub hy) z v hz boolean_component_weight hap]
  · intro y u hy z v hz boolean_component_weight hap o ho hr
    linarith [hI.strip y u (hsub hy) z v hz boolean_component_weight hap o ho hr]

theorem independent_set_nonempty_independent_set_frobenius_density {h : masking_structure L} {supported_by_K_only c : ℝ} {cp : ext_group_action_structure h.toExt} (hs : independent_set_existence_property h supported_by_K_only c cp) (p : place_type_measure_minkowski_constructions L) :
    Nonempty (dense_embedding_data h cp p) := by
  have implies_euclidean_plane : (2 : ℝ) ≤ max 2 supported_by_K_only + 2 := by have := le_max_left (2 : ℝ) supported_by_K_only; linarith
  have h_e_eq_zero : (0 : ℝ) ≤ max 2 supported_by_K_only + 2 := by linarith
  have exp_nilpotent_intertiner : max 2 supported_by_K_only + 2 + 1 ≤ Real.exp (max 2 supported_by_K_only + 2) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.exp (max 2 supported_by_K_only + 2) := Real.one_le_exp h_e_eq_zero
  obtain ⟨S, -, -⟩ := hs p Empty (fun i => i.elim) 1 0 0 2 (1 / 2) (max 2 supported_by_K_only + 2) le_rfl le_rfl
    (by norm_num) (by norm_num) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) implies_euclidean_plane
    (by rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le)
    (Real.exp_pos _).le (Real.exp_pos _).le (by exact_mod_cast h1) (by linarith)
    (by rw [one_div, inv_inv]; linarith) (by linarith [le_max_right (2 : ℝ) supported_by_K_only])
  exact ⟨S⟩

theorem independent_set_from_sieve {w : additive_combinatorics_sieve.Field.field_galois_approximation.main_construction_data_additive_combinatorics_sieve L} {sc : sieve_parameter_context} {nat_matrix_to_real : ℕ} {B' : ℝ} (ℛ : sieve_data_structure_spectral_character_approximation w sc nat_matrix_to_real B') {c : ℝ}
    (hc : 1 ≤ c) {cp : ext_group_action_structure w.toExt} (hs : independent_set_existence_property w.tomasking_structure w.supported_by_K_only c cp) (p : place_type_measure_minkowski_constructions L) (g : Parameters) (Z : ℝ)
    (hcR : 4 ≤ nat_matrix_to_real) (h_lower_bound_45 : (nat_matrix_to_real : ℝ) ≤ sc.T) (he : sc.e = (sc.T ^ nat_matrix_to_real)⁻¹) (hY : sc.lo ≤ sc.Y)
    (hg : w.full_approximation_property_field_sieve_construction nat_matrix_to_real sc g) (hB : g.β * sc.T ≤ B') (hA : 1 ≤ g.β * Z) (h_le_sup_left : g.β * Z ≤ Real.exp (sc.T ^ 5))
    (hG : sc.G ≤ Real.exp (sc.T ^ 5)) (supported_by_k_3 : w.supported_by_K_only ≤ Real.exp (sc.T ^ 5)) :
    ∃ S : dense_embedding_data w.tomasking_structure cp p, S.len ≤ Real.exp ((sc.T ^ 5) ^ c * c) ∧
      Indep S (pair_set_spectral_character_approximation ℛ g) (g.β * Z).toNNReal sc.T (c * max w.supported_by_K_only 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2))) := by
  obtain ⟨ι, hι, ℓ, hcard, hℓ, hmem⟩ :=
    spectral_character_approximation.sieve_data_structure_spectral_character_approximation.existence_of_small_covering_set ℛ g (by omega) (by omega) he.ge hY hg hB
  have hT : (100 : ℝ) ≤ sc.T := sc.sc_T_lower_bound
  have valuation_subring_integral : (0 : ℝ) < sc.T := by linarith
  have analytic_approx : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.chain_edge_lengths_positive
  have hq_inv : (0 : ℝ) < sc.T ^ nat_matrix_to_real := by positivity
  have he1 : sc.e * sc.T ^ nat_matrix_to_real = 1 := by rw [he]; exact inv_mul_cancel₀ hq_inv.ne'
  have h4 : sc.T ^ 4 ≤ sc.T ^ nat_matrix_to_real := pow_le_pow_right₀ analytic_approx hcR
  have hP : 10 * sc.T ^ 3 ≤ sc.T ^ nat_matrix_to_real := by
    have h_t_pow : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hT (pow_pos valuation_subring_integral 3).le
    nlinarith [pow_pos valuation_subring_integral 3]
  have field_descent_to_polynomial : sc.T ≤ sc.T ^ 5 := le_self_pow₀ analytic_approx (by norm_num)
  have h_pow_le_pow_4 : sc.T ^ 4 ≤ sc.T ^ 5 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_pow_le_pow_64 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ analytic_approx (by norm_num)
  have h_exp_bound_19 : sc.T ^ 5 + 1 ≤ Real.exp (sc.T ^ 5) := Real.add_one_le_exp _
  have ho : 0 < 10 * (sc.e * sc.T ^ 2) := by positivity
  have h_bound_127 : 10 * (sc.e * sc.T ^ 2) ≤ sc.T⁻¹ := by
    rw [← one_div, le_div_iff₀ valuation_subring_integral]
    calc 10 * (sc.e * sc.T ^ 2) * sc.T = sc.e * (10 * sc.T ^ 3) := by ring
      _ ≤ sc.e * sc.T ^ nat_matrix_to_real := mul_le_mul_of_nonneg_left hP he0.le
      _ = 1 := he1
  have h_exp_bound_4 : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ Real.exp (sc.T ^ 5) := by
    have iterated_tower_bounds_2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ analytic_approx
    have hinv : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ sc.T ^ nat_matrix_to_real := by
      rw [inv_le_comm₀ ho hq_inv, ← he]
      nlinarith [mul_le_mul_of_nonneg_left iterated_tower_bounds_2 he0.le]
    have exp_le_bound : sc.T ^ nat_matrix_to_real ≤ Real.exp (sc.T ^ 5) := by
      have h_one_le_t_pow_2 : sc.T ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
      calc sc.T ^ nat_matrix_to_real ≤ Real.exp sc.T ^ nat_matrix_to_real := pow_le_pow_left₀ valuation_subring_integral.le h_one_le_t_pow_2 nat_matrix_to_real
        _ = Real.exp (nat_matrix_to_real * sc.T) := (Real.exp_nat_mul sc.T nat_matrix_to_real).symm
        _ ≤ Real.exp (sc.T ^ 5) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right h_lower_bound_45 valuation_subring_integral.le
          nlinarith
    exact hinv.trans exp_le_bound
  have h_fixed_in_group : ((g.β * Z).toNNReal : ℝ) = g.β * Z := Real.coe_toNNReal _ (by linarith)
  obtain ⟨S, hlen, hI⟩ := hs p ι ℓ (g.β * Z).toNNReal sc.G sc.G sc.T (10 * (sc.e * sc.T ^ 2)) (sc.T ^ 5)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, h_fixed_in_group]; exact hA) (by linarith) ho h_bound_127
    (fun i => ⟨(hℓ i).1, (hℓ i).2.1⟩) (fun i => ⟨(hℓ i).2.2.2.2.1, (hℓ i).2.2.2.2.2⟩)
    (fun i => ⟨(hℓ i).2.2.1, (hℓ i).2.2.2.1⟩) (by nlinarith)
    (hcard.trans (Real.exp_le_exp.mpr h_pow_le_pow_4)) hG hG (by rw [h_fixed_in_group]; exact h_le_sup_left) (by linarith) h_exp_bound_4 supported_by_k_3
  have hsub : pair_set_spectral_character_approximation ℛ g ⊆ perturbed_pair_set w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
    intro y hy
    obtain ⟨m, q, hq, a, a', X, hm1, hmn, ha, ha', hadm, hX, rfl⟩ := hy
    exact @hmem m q hq a a' X hm1 hmn ha ha' hadm hX
  have hγ : c * w.supported_by_K_only * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) ≤
      c * max w.supported_by_K_only 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (by positivity)) ho.le
  exact ⟨S, hlen, indep_subset_monotone hI hsub hγ⟩

end spectral_character_approximation.independent_set_frobenius_density
