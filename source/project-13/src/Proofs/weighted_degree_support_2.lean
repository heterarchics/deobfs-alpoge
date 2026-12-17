import Proofs.supported_ideal_elements
import Proofs.auxiliary_polynomial_filtration
import Proofs.witt_vector_evaluation
import Proofs.weighted_homogeneous_derivative

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.variable_filtration_witt_coefficient

private abbrev supported_subalgebra_range (K : Type) [Field K] {r n : ℕ} (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))) :
    Subalgebra K (computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun r n)) (const_fin_fun r n)) :=
  (MvPolynomial.mapAlgHom (σ := tree_node_tree_pullback_submodule (const_fin_fun r n)) (supported K S).val).range

private theorem eval_mem_weighted_degree_support (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {r n : ℕ}
    {S : Set (tree_node_tree_pullback_submodule (const_fin_fun r n))}
    (hS : hasse_deriv_condition S) {u : tree_node_tree_pullback_submodule (const_fin_fun r n)} (hu : u ∈ S) :
    frobenius_composition p (const_fin_fun r n) K (X u) ∈ supported_subalgebra_range K S := by
  have hC : ∀ t ∈ S, C (X t) ∈ supported_subalgebra_range K S := fun t ht =>
    ⟨C ⟨X t, mv_polynomial_var_supported ht⟩, by simp⟩
  have hX : ∀ t, (X t : computable_with_exp_bound (computable_with_exp_bound K (const_fin_fun r n)) (const_fin_fun r n)) ∈ supported_subalgebra_range K S :=
      fun t => ⟨X t, by simp⟩
  have hc : auxiliary_polynomial_variable_filtration_witt_coefficient p K u ∈ supported_subalgebra_range K S :=
    auxiliary_poly_in_subring u (supported_subalgebra_range K S).toSubring
      (fun t ht => hC t (hS u hu t ht.1 ht.2.le)) fun t _ => hX t
  have h : frobenius_composition p (const_fin_fun r n) K (X u) = auxiliary_polynomial_variable_filtration_witt_coefficient p K u + C (X u) + X u := by rw [auxiliary_polynomial_variable_filtration_witt_coefficient]; ring
  rw [h]
  exact add_mem (add_mem hc (hC u hu)) (hX u)

theorem derivations_preserve_downward_closed_support : derivations_preserve_support := by
  intro p _ K _ r n S hS I F hF
  have hle : supported K S ≤ (supported_subalgebra_range K S).comap (frobenius_composition p (const_fin_fun r n) K) :=
    Algebra.adjoin_le (by rintro _ ⟨u, hu, rfl⟩; exact eval_mem_weighted_degree_support p K hS hu)
  obtain ⟨G, hG⟩ := hle hF
  have hG' : MvPolynomial.mapAlgHom (supported K S).val G = frobenius_composition p (const_fin_fun r n) K F := hG
  change ((frobenius_composition p (const_fin_fun r n) K) F).coeff I ∈ supported K S
  rw [← hG']
  simp [MvPolynomial.mapAlgHom]

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem kill_compl_coeff_map_weighted_degree_support_3 {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial,
          coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have kernel_nonzero : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [kernel_nonzero]
  | add G H hG hH => simp [hG, hH]

private theorem weight_map_domain_formula {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem weight_as_sum_of_digits (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    (a : grid_index_type dep) :
    weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a = ∑ l, level_weight p a l := by
  simp only [level_weight, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_additive_on_digits (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {a b c : grid_index_type dep}
    (h : level_weight p b = level_weight p a + level_weight p c) :
    weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) b =
      weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a + weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) c := by
  rw [weight_as_sum_of_digits, weight_as_sum_of_digits, weight_as_sum_of_digits, h, ← Finset.sum_add_distrib]
  rfl

private theorem digit_power_bound (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : grid_index_type dep}
    {u : tree_node_tree_pullback_submodule dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ level_weight p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : tree_node_tree_pullback_submodule dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [level_weight] using h

private theorem map_single_ideal (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) (l : ι) :
    level_weight p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [level_weight, weight_single]

private theorem single_digit_decomposition {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type}
    [Field K]
    {I a : grid_index_type dep} {v : tree_node_tree_pullback_submodule dep} (ha : a ∈ (D p K I (X v)).support) :
    level_weight p (Finsupp.single v 1) = level_weight p a + level_weight p I := by
  obtain ⟨b, hb, e⟩ := hasse_derivative_support_weight_bound ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def kill_compl_alg_hom (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (tree_node_tree_pullback_submodule dep)) :
    computable_with_exp_bound K dep →ₐ[K] MvPolynomial {v // v ∉ S} (computable_with_exp_bound K dep) :=
  ((killCompl (R := computable_with_exp_bound K dep) Subtype.val_injective).restrictScalars K).comp (frobenius_composition p dep K)

private theorem kill_complement_coefficient_formula {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (tree_node_tree_pullback_submodule dep)) (Q : computable_with_exp_bound K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (kill_compl_alg_hom p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  kill_compl_coeff_map_weighted_degree_support_3 _ _ _

theorem algebraic_embedding_coefficient_match_weighted_degree_support_4 : algebraic_embedding_coefficient_match_weighted_degree_support_2 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨kill_compl_alg_hom p K S, ⟨fun v boolean_component_weight => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩,
      kill_complement_coefficient_formula S⟩
  · have h_mem_set : v ∈ S := by
      by_contra h
      exact boolean_component_weight ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [kill_complement_coefficient_formula, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, diameter_zero]
      rfl
    · by_contra kernel_nonzero
      obtain ⟨a, ha⟩ := ne_zero_iff.1 kernel_nonzero
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (single_digit_decomposition (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := digit_power_bound p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [map_single_ideal, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v h_mem_set u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, kill_complement_coefficient_formula] at hβ
    rw [← weight_map_domain_formula]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (derivative_single_variable_cases (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (computable_with_exp_bound K (const_fin_fun r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_additive_on_digits p (single_digit_decomposition (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constant_coeff_hasse_derivative, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : tree_node_tree_pullback_submodule (const_fin_fun r n) => p ^ v.1.2)
          (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [kill_complement_coefficient_formula] at ha
    obtain ⟨b, hb, e⟩ := hasse_derivative_support_weight_bound ha
    rw [← weight_map_domain_formula, ← weight_additive_on_digits p e]
    exact hQ b hb

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem support_removal_when_vanishes {σ K : Type} [Field K] {S : Set σ} {y : σ} {F : MvPolynomial σ K}
    (hF : F ∈ supported K S) (h : ∀ a ∈ F.support, a y = 0) : F ∈ supported K (S \ {y}) := by
  classical
  rw [MvPolynomial.mem_supported] at hF ⊢
  intro x hx
  refine ⟨hF hx, fun hxy => ?_⟩
  rw [Set.mem_singleton_iff] at hxy
  subst hxy
  obtain ⟨a, ha, hxa⟩ := (mem_vars_iff_mem_support x).1 hx
  exact (Finsupp.mem_support_iff.1 hxa) (h a ha)

private theorem prime_scaled_inequality_on_valuation {p : ℕ} [Fact p.Prime] {r n : ℕ} {v y : tree_node_tree_pullback_submodule (const_fin_fun r n)} (boolean_component_weight : v.1.2 = 0)
    (hy : y.1.2 ≠ 0) : (p : ℝ) * monomial_weight p v ≤ monomial_weight p y := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  simp only [monomial_weight, const_fin_fun, boolean_component_weight, zero_add, pow_one]
  rw [← mul_div_assoc, ← pow_two]
  gcongr
  all_goals first | exact hp | omega

private theorem upper_bound_by_coefficient {p : ℕ} [Fact p.Prime] {r n : ℕ} {y : tree_node_tree_pullback_submodule (const_fin_fun r n)} {a : grid_index_type (const_fin_fun r n)}
    (ha : a y ≠ 0) : monomial_weight p y ≤ degree_2 p 1 a := by
  have h := weighted_sum_additive_in_finsupp (p := p) 1 (Finsupp.single y (a y)) (a.erase y)
  rw [Finsupp.single_add_erase, weighted_degree_support.witt_vector_single_valuation] at h
  have h1 : (1 : ℝ) ≤ a y := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha
  have h2 := weighted_degree_support.weight_one_nonneg (p := p) (a.erase y)
  have h3 := weight_positive_graded_ideal_witt_constructions (p := p) y
  nlinarith

theorem main_implication_chain_weighted_degree_support_3 : main_implication_chain_weighted_degree_support_2 := by
  intro shift_deriv dvd two ext pow h_ideal_membership_3 h_irreducible_factor noetherian_implies_factorization_opaque p _ K _ _ _ r m S y Q c γ δ e hS hy hQ hδ h_delta_le_gamma he hp third_component_3
  classical
  by_contra hnot
  let M : Submonoid (computable_with_exp_bound K (const_fin_fun r (m + 1))) :=
    { carrier := {x | x ∈ supported K (S \ {y}) ∧ x ≠ 0}
      mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2 hb.2⟩
      one_mem' := ⟨one_mem _, one_ne_zero⟩ }
  have hdisj : Disjoint (ideal_from_degree_bound p (c + 2 * δ) Q : Set (computable_with_exp_bound K (const_fin_fun r (m + 1)))) M :=
    Set.disjoint_left.2 fun x hx h_extra_16 => hnot ⟨x, hx, h_extra_16.2, h_extra_16.1⟩
  obtain ⟨q, hq, h_mem_8, q_in_span_2⟩ := Ideal.exists_le_prime_disjoint _ M hdisj
  have hout : ∀ x ∈ q, x ∈ supported K (S \ {y}) → x = 0 := fun x hx hxS => by
    by_contra h0
    exact Set.disjoint_left.1 q_in_span_2 hx ⟨hxS, h0⟩
  obtain ⟨ρ, R, hρ, r_nonneg, hRS, pow_result, h_sign_order_bounds⟩ := pow p K r m S Q c γ δ e hS hQ hδ h_delta_le_gamma he third_component_3
  have h_weighted_support : derivative_in_ideal_below_threshold p q (ρ * δ) R := by
    refine h_ideal_membership_3 p K r (m + 1) q Q R (c + δ) δ ρ hρ ?_ pow_result
    have hc : (c + δ + δ : ℝ) = c + 2 * δ := by ring
    rw [hc]
    exact h_mem_8
  have h_eventually_bound : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (p * (ρ * δ)) := by
    set N := Sᶜ.ncard
    have key : γ * N.factorial * e ^ N ≤ p * δ :=
      calc γ * N.factorial * e ^ N ≤ (e * δ) * (N.factorial * e ^ N) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
        _ = δ * (N.factorial * e ^ (N + 1)) := by ring
        _ ≤ δ * p := Nat.mul_le_mul_left _ hp
        _ = p * δ := by ring
    have F_a_relation : γ * N.factorial * e ^ N * ρ ≤ p * (ρ * δ) :=
      calc γ * N.factorial * e ^ N * ρ ≤ p * δ * ρ := Nat.mul_le_mul_right _ key
        _ = p * (ρ * δ) := by ring
    have h_real_cast_bound : ((γ * N.factorial * e ^ N * ρ : ℕ) : ℝ) ≤ p * (ρ * δ) := by exact_mod_cast F_a_relation
    exact mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 h_sign_order_bounds a ha).trans h_real_cast_bound
  obtain ⟨F, h_irreducible_ef, h_ring, h_f_exists⟩ := h_irreducible_factor p K r (m + 1) q R (ρ * δ) hq r_nonneg h_eventually_bound h_weighted_support
  have hF0 : F ≠ 0 := h_irreducible_ef.ne_zero
  have formally_smooth : F ∈ supported K S := dvd _ K S F R r_nonneg hRS h_ring
  have kernel_nonzero : F.support.Nonempty := Finset.nonempty_iff_ne_empty.2
      (mt MvPolynomial.support_eq_empty.1 hF0)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have chosen_property : F ∈ q := by
    obtain ⟨a, ha⟩ := kernel_nonzero
    have h := h_f_exists a ha 0 (by
      rw [weighted_degree_support.zero_is_zero_graded_ideal_witt_constructions]
      exact div_nonneg (weighted_degree_support.weight_one_nonneg a) hp0.le)
    rwa [diameter_zero, Module.End.one_apply] at h
  obtain ⟨a, ha, hay⟩ : ∃ a ∈ F.support, a y ≠ 0 := by
    by_contra h
    push Not at h
    exact hF0 (hout F chosen_property (support_removal_when_vanishes formally_smooth h))
  obtain ⟨v, cons_le_sum_pairs, h_min_spec⟩ := noetherian_implies_factorization_opaque p K r (m + 1) F h_irreducible_ef
  set G := D p K (Finsupp.single v 1) F with hG
  have h_forall_k_j : degree_2 p 1 (Finsupp.single v 1) = monomial_weight p v := by
    rw [weighted_degree_support.witt_vector_single_valuation, Nat.cast_one, one_mul]
  have h_g_bound : G ∈ q := by
    refine h_f_exists a ha _ ?_
    rw [h_forall_k_j, le_div_iff₀ hp0, mul_comm]
    exact (prime_scaled_inequality_on_valuation cons_le_sum_pairs hy).trans (upper_bound_by_coefficient hay)
  have h_log_height_3 : G ∈ supported K S := shift_deriv p K r (m + 1) S hS _ F formally_smooth
  have h_option_equiv_eq : ¬ F ∣ G := by
    rintro ⟨H, hH⟩
    obtain ⟨a₁, ha₁, ht⟩ := Finset.exists_mem_eq_sup' kernel_nonzero (degree_2 p 1)
    have h_in_weight_submodule_3 : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (F.support.sup' kernel_nonzero (degree_2 p 1)) :=
      mem_closed_sublevel_iff.2 fun b hb => Finset.le_sup' (degree_2 p 1) hb
    have h_dim_bound_3 := derivative_mem_valuation_set_graded_ideal_witt_constructions_2 (Finsupp.single v 1) h_in_weight_submodule_3
    have h_alg_indep_apply : H ≠ 0 := by
      rintro rfl
      exact h_min_spec (by rw [hH, mul_zero])
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 h_alg_indep_apply)
    obtain ⟨d, hd, hle⟩ := (ext _ K (fun u => (1 : Fin r → ℝ) u.1.1 * monomial_weight p u) F H a₁ ha₁ b hb).2
    change degree_2 p 1 a₁ + degree_2 p 1 b ≤ degree_2 p 1 d at hle
    rw [← hH] at hd
    have h_moller_cond := mem_closed_sublevel_iff.1 h_dim_bound_3 d hd
    rw [h_forall_k_j, ht] at h_moller_cond
    have := weighted_degree_support.weight_one_nonneg (p := p) b
    have := weight_positive_graded_ideal_witt_constructions (p := p) v
    linarith
  obtain ⟨H, h_cost, h_alg_indep_apply, h_diff_implies_strict⟩ := two _ K S y F G h_irreducible_ef formally_smooth h_log_height_3 h_option_equiv_eq
  have h_bounded_scaling_eq : H ∈ q := (Ideal.span_le.2 (by
    rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨chosen_property, h_g_bound⟩)) h_cost
  exact h_alg_indep_apply (hout H h_bounded_scaling_eq h_diff_implies_strict)

end bounded_height_framework.weighted_degree_support

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private def nonzero_index_complement_equiv_fin_prod (r m : ℕ) :
    ({v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}ᶜ : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [const_fin_fun] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [const_fin_fun]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, boolean_component_weight⟩ := v
    have h₂ : j ≠ 0 := boolean_component_weight
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem nonzero_level_ncard (r m : ℕ) :
    ({v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}ᶜ : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (nonzero_index_complement_equiv_fin_prod r m), Nat.card_prod, Nat.card_fin,
      Nat.card_fin]

private theorem zero_index_set_finiteness (r m : ℕ) : hasse_deriv_condition {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0} := by
  intro v boolean_component_weight u _ hu
  simp only [Set.mem_ofPred_eq] at boolean_component_weight ⊢
  omega

private theorem remove_max_preserves_property {r m : ℕ} {S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))} (hS : hasse_deriv_condition S)
    {y : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) :
        hasse_deriv_condition (S \ {y}) := by
  intro v boolean_component_weight u hu₁ hu₂
  refine ⟨hS v boolean_component_weight.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨boolean_component_weight.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact boolean_component_weight.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem inductive_step_height_bound_weighted_degree_support (h_annulus_bound : supported_element_after_removing_variable) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : computable_with_exp_bound K (const_fin_fun r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ)
        (hδ : 0 < δ)
    (h_delta_le_gamma : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) (c : ℝ), hasse_deriv_condition S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → ideal_has_nonzero_supported_element (ideal_from_degree_bound p c Q) S →
      ideal_has_nonzero_supported_element (ideal_from_degree_bound p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ h_sub
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using h_sub
  | succ n ih =>
    intro S c hS hsub hn hc h_sub
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have kernel_nonzero : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2)
        (hfin.toFinset_nonempty.mpr kernel_nonzero)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have h_log_product_bound : ∀ v ∈ S \ {v : tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v boolean_component_weight =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr boolean_component_weight)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega))
          (Nat.pow_le_pow_right he0 (by omega))) hp
    have reduce_polynomial_identity_to_S := h_annulus_bound p K r m S y Q c γ δ e hS hy0 hγ hδ h_delta_le_gamma he hpk h_sub
    have h_card_sum := Set.ncard_add_ncard_compl S
    have h_card_eq := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have h_u_pos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (remove_max_preserves_property hS hy0 h_log_product_bound)
      (fun v boolean_component_weight => ⟨hsub boolean_component_weight, by rintro rfl; exact hy0 boolean_component_weight⟩) hn' (by omega) reduce_polynomial_identity_to_S
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem main_to_final_step_weighted_degree_support_4 : main_to_final_step_weighted_degree_support_2 := by
  intro house_pow_le_pow_house h_annulus_bound p _ K _ _ _ r m Q γ δ e hQ hγ hδ h_delta_le_gamma he hp
  have hstart : ideal_has_nonzero_supported_element (ideal_from_degree_bound p 0 Q) (Set.univ : Set (tree_node_tree_pullback_submodule (const_fin_fun r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [degree_2], by rw [diameter_zero]; rfl⟩,
        hQ, by simp [MvPolynomial.supported_univ]⟩
  have h_sub := inductive_step_height_bound_weighted_degree_support h_annulus_bound p K r m Q γ δ e hγ hδ h_delta_le_gamma he hp (r * m) Set.univ 0
      (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, nonzero_level_ncard]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, total_coeff_degree⟩ :=
    house_pow_le_pow_house p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e
        (zero_index_set_finiteness r m) hγ hδ h_delta_le_gamma he h_sub
  rw [nonzero_level_ncard] at total_coeff_degree
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, total_coeff_degree⟩

end bounded_height_framework.weighted_degree_support

end

end
