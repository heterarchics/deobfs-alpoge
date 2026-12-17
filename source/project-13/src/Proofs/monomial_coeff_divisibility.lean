import Proofs.supported_ideal_elements
import Proofs.frobenius_lift_filtration
import Proofs.degree_shift_injectivity
import Proofs.witt_vector_variables
import Proofs.witt_vector_evaluation

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

namespace monomial_coeff_divisibility

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def aeval_X_plus_C : computable_with_exp_bound K dep →ₐ[K] MvPolynomial (tree_node_tree_pullback_submodule dep) (computable_with_exp_bound K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem aeval_X_plus_C_coeff_zero (F : computable_with_exp_bound K dep) : (aeval_X_plus_C F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [aeval_X_plus_C]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [aeval_X_plus_C]

theorem supported_group_homomorphism_eval {G : computable_with_exp_bound K dep} (hG : G ∈ supported K {v : tree_node_tree_pullback_submodule dep | v.1.2 = 0}) :
    frobenius_composition p dep K G = aeval_X_plus_C G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : tree_node_tree_pullback_submodule dep | v.1.2 = 0} → tree_node_tree_pullback_submodule dep)).range by
        rwa [← supported_eq_range_rename])
  suffices e : (frobenius_composition p dep K).comp (rename Subtype.val) = aeval_X_plus_C.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, boolean_component_weight⟩ := v
  have hv' : v.1.2 = 0 := boolean_component_weight
  have hu := variable_filtration_witt_coefficient.witt_polynomial_coeff (p := p) (K := K) v
  have hu' := variable_filtration_witt_coefficient.witt_polynomial_coeff (p := p) (K := computable_with_exp_bound K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, variable_filtration_witt_coefficient.frobenius_on_variable_variable_filtration_witt_coefficient, hv',
      WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', aeval_X_plus_C, aeval_X]

omit [Fact p.Prime] in
theorem monomial_coeff_le_and_eq_one (β : grid_index_type dep) :
    (∀ j, (aeval_X_plus_C (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧
        (aeval_X_plus_C (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : grid_index_type dep) (a : tree_node_tree_pullback_submodule dep),
      ((∀ j, (aeval_X_plus_C (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧
          (aeval_X_plus_C (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (aeval_X_plus_C (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (aeval_X_plus_C (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (aeval_X_plus_C (monomial (γ + single a 1) (1 : K))).coeff j =
        (aeval_X_plus_C (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (aeval_X_plus_C (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, aeval_X_plus_C, aeval_X, ← aeval_X_plus_C, mul_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (aeval_X_plus_C (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem mv_poly_coeff_mul_divisibility {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β =
        P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk kernel_nonzero
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) kernel_nonzero
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, boolean_component_weight⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero boolean_component_weight) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem monomial_support_divisibility_monomial_coeff_divisibility_3 [CharP K p] (i : ℕ) (b : grid_index_type dep) (c : K) {k : grid_index_type dep}
    (hk : k ∈ (aeval_X_plus_C (monomial (weighted_degree_support.up id (fun _ => p ^ i) b) c)).support)
    (v : tree_node_tree_pullback_submodule dep) :
    p ^ i ∣ k v := by
  let φK : computable_with_exp_bound K dep →ₐ[K] computable_with_exp_bound K dep := aeval fun v => X v ^ p ^ i
  let alg_hom_map : MvPolynomial (tree_node_tree_pullback_submodule dep) (computable_with_exp_bound K dep) →ₐ[computable_with_exp_bound K dep] MvPolynomial (tree_node_tree_pullback_submodule dep) (computable_with_exp_bound K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : computable_with_exp_bound K dep →ₐ[K] MvPolynomial (tree_node_tree_pullback_submodule dep) (computable_with_exp_bound K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (weighted_degree_support.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (weighted_degree_support.alg_hom_sends_monomial_general (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : aeval_X_plus_C.comp φK = (alg_hom_map.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, alg_hom_map, χ, aeval_X, map_pow,
        aeval_X_plus_C, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := weighted_degree_support.support_of_image_bounded (f := id) (e := fun _ => p ^ i) (φ := alg_hom_map)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, weighted_degree_support.up_apply_at_image Function.injective_id]
  exact dvd_mul_right _ _

def mod_range_map (q : ℕ) (a : grid_index_type dep) : grid_index_type dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem mod_range_le (q : ℕ) (a : grid_index_type dep) : mod_range_map q a ≤ a := fun v => by
  simp only [mod_range_map, mapRange_apply]
  exact Nat.mod_le _ _

theorem monomial_coeff_decomposition [Finite ι] [CharP K p] {m : ℕ} {β : grid_index_type dep} (hβ : ∀ v, β v < p ^ m)
    (a : grid_index_type dep) (c : K) :
    (aeval_X_plus_C (monomial a c)).coeff β =
      (aeval_X_plus_C (monomial (mod_range_map (p ^ m) a) (1 : K))).coeff β * monomial
          (a - mod_range_map (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := weighted_degree_support.up_surjective_onto_divisible (f := id) (e := fun _ => p ^ m)
      (b := a - mod_range_map (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, mod_range_map, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (mod_range_map (p ^ m) a) (1 : K) * monomial
      (a - mod_range_map (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (mod_range_le _ a), one_mul]
  rw [hm, map_mul, ← hb, mv_poly_coeff_mul_divisibility hβ _ _ fun k hk v =>
      monomial_support_divisibility_monomial_coeff_divisibility_3 m b c hk v,
    aeval_X_plus_C_coeff_zero]

end monomial_coeff_divisibility

open monomial_coeff_divisibility in
theorem convert_to_univariate : derivative_decomposition_homogeneous := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have zero_character_bounded_denominator : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have ideal_restriction_norm_bound : ∀ a ∈ G.support, ∀ w : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs
        (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, analytic_section_result, h_maximal⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (mod_range_map (p ^ m)))
  obtain ⟨a₀, ha₀, h_mem_image⟩ := Finset.mem_image.1 analytic_section_result
  have beta_lt_pow : ∀ v, β v < p ^ m := fun v => by
    rw [← h_mem_image]
    simp only [mod_range_map, mapRange_apply]
    exact Nat.mod_lt _ zero_character_bounded_denominator
  have mod_range_le_2 : ∀ {a}, mod_range_map (p ^ m) a = β → β ≤ a := fun h => h ▸ mod_range_le _ _
  set H := ∑ a ∈ G.support.filter (fun a => mod_range_map (p ^ m) a = β),
      monomial (a - β) (G.coeff a) with h_height_def
  have hD : D p K β G = H := by
    rw [D_eq_coeff, supported_group_homomorphism_eval hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, h_height_def, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [monomial_coeff_decomposition beta_lt_pow]
    split_ifs with h
    · rw [h, (monomial_coeff_le_and_eq_one β).2, one_mul]
    · rw [by_contra fun h' => h ((h_maximal (Finset.mem_image_of_mem _ ha)
          ((monomial_coeff_le_and_eq_one _).1 β h')).antisymm
        ((monomial_coeff_le_and_eq_one _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, mod_range_map (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have h_alg_indep_apply : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [h_height_def, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha kernel_nonzero
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => kernel_nonzero ?_)
        rw [← tsub_add_cancel_of_le (mod_range_le_2 (Finset.mem_filter.1 ha).2), he,
            tsub_add_cancel_of_le (mod_range_le_2 h_mem_image)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, h_mem_image⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ const_fin_fun r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have scaled_eval_bound : ∀ l, map_stab p (const_fin_fun r (m + 1)) K (X l) =
      X (weighted_degree_support.app_bot h0 l) ^ (fun l => p ^ (const_fin_fun r (m + 1) l - 1)) l := fun l => by
    rw [map_stab, aeval_X, ← weighted_degree_support.witt_polynomial_coeff (p := p) (weighted_degree_support.app_bot h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := weighted_degree_support.preimage_under_monomial_hom scaled_eval_bound (R := H) fun b hb => by
    obtain ⟨a, ha, integrality_from_condition, rfl⟩ := hHs b hb
    refine weighted_degree_support.up_surjective_onto_divisible (fun l l' hl =>
        congrArg (fun w : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, ideal_restriction_norm_bound a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← integrality_from_condition]
      simp only [const_fin_fun, Nat.add_sub_cancel, mod_range_map, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have total_coeff_degree : ∀ b ∈ H.support, degree_2 p 1 b = γ - degree_2 p 1 β := fun b hb => by
    obtain ⟨a, ha, integrality_from_condition, rfl⟩ := hHs b hb
    have e : degree_2 p 1 a = degree_2 p 1 (a - β) + degree_2 p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (mod_range_le_2 integrality_from_condition)]
      exact map_add _ _ _
    have := mem_valuation_set_iff_val_eq.1 hγ a ha
    linarith
  have h_weight_eq_gamma_minus_pairing : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - degree_2 p 1 β :=
      fun a ha => by
    rw [← weighted_degree_support.weight_of_unit_exponent_embedding_image (p := p) h0]
    exact total_coeff_degree _ (hsupp a ha)
  have kernel_nonzero : h ≠ 0 := by
    rintro rfl
    exact h_alg_indep_apply (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 kernel_nonzero
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, kernel_nonzero, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have h_support_zero : ∀ v ∈ β.support, v.1.2 = 0 := fun v boolean_component_weight => by_contra fun h =>
      Finsupp.mem_support_iff.1 boolean_component_weight (Nat.eq_zero_of_le_zero
          ((mod_range_le_2 h_mem_image v).trans (ideal_restriction_norm_bound a₀ ha₀ v h).le))
    have log_height_bound : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * monomial_weight p v) ≤ 1 := fun v boolean_component_weight => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (beta_lt_pow v).le
      simp only [Pi.one_apply, one_mul, monomial_weight, h_support_zero v boolean_component_weight, zero_add, pow_one, const_fin_fun]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v boolean_component_weight v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [h_support_zero v (Finset.mem_coe.1 boolean_component_weight), h_support_zero v' (Finset.mem_coe.1 hv')]
    calc degree_2 p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * monomial_weight p v) := by
          rw [degree_2, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum log_height_bound
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (h_weight_eq_gamma_minus_pairing b (MvPolynomial.mem_support_iff.2 hb)).trans (h_weight_eq_gamma_minus_pairing a₁ ha₁).symm
  · rw [h_weight_eq_gamma_minus_pairing a₁ ha₁]
    linarith [weighted_degree_support.weight_one_nonneg (p := p) β]

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private def succ_index_pair_zero_zero (m : ℕ) : tree_node_tree_pullback_submodule (const_fin_fun 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem unique_element_with_zero_second_component {m : ℕ} {v : tree_node_tree_pullback_submodule (const_fin_fun 1 (m + 1))} (h : v.1.2 = 0) : v = succ_index_pair_zero_zero m := by
  obtain ⟨⟨l, j⟩, boolean_component_weight⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem aeval_X_coeff_eq_poly_coeff {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (succ_index_pair_zero_zero m) : computable_with_exp_bound K (const_fin_fun 1 (m + 1))) g).coeff (single (succ_index_pair_zero_zero m) k) =
        g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg,
        Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem p_adic_valuation_of_single (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    degree_2 p 1 (single (succ_index_pair_zero_zero m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [degree_2, weight_single, monomial_weight, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [succ_index_pair_zero_zero, const_fin_fun, zero_add, pow_succ]
  field_simp

theorem low_degree_vanishing_main_result : low_degree_vanishing_condition_weighted_degree_support := by
  intro p _ K _ _ m B θ R hB hθ hR total_coeff_degree hind
  set v0 := succ_index_pair_zero_zero m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with h_def_f
  have h_mem_span : Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) :
          computable_with_exp_bound K (const_fin_fun 1 (m + 1)) →ₐ[K] computable_with_exp_bound K (const_fin_fun 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [h_def_f] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [unique_element_with_zero_second_component hi']
      simp [v0]
  by_contra kernel_nonzero
  have hf : f ≠ 0 := fun h => kernel_nonzero (by rw [← h_mem_span, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have nat_degree_bound : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← h_mem_span, aeval_X_coeff_eq_poly_coeff]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 total_coeff_degree) hmem
    rw [Set.mem_ofPred_eq, p_adic_valuation_of_single, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with k_def_2
  have hk : (p : ℝ) ^ m * θ < k := by rw [k_def_2, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ =>
        ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [comap_submodule_graded_ideal_witt_constructions, Submodule.mem_comap] at hi
    have pred_trace : sqrt_eight_lambda_eta _ K (int_to_witt_vector p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← h_mem_span, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (int_to_witt_vector p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [int_to_witt_vector]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [sqrt_eight_lambda_eta, ev, aeval_X]
      change ((tree_lift_data.map (C : K →+* computable_with_exp_bound K (const_fin_fun 1 (m + 1))) (int_to_witt_vector p K fun _ => ((i : ℕ) : ℤ)) +
        teichm_ller_lift p (const_fin_fun 1 (m + 1)) K : tree_lift_data p (Fin 1) (computable_with_exp_bound K (const_fin_fun 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, tree_lift_data.map, WittVector.map_coeff, hc,
          Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, pred_trace] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have h_nonzero_conductor : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : computable_with_exp_bound K (const_fin_fun 1 (m + 1)))
              (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, aeval_X_coeff_eq_poly_coeff]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, p_adic_valuation_of_single, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ h_nonzero_conductor).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have H_product_rule : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C
        (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd H_product_rule hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have h_nonneg_product_3 : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end bounded_height_framework.weighted_degree_support

end

end
