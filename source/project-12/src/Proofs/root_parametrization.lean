import Proofs.field_parametrization
import Proofs.transcendence_conjectures

noncomputable section

namespace bounded_height_framework.quartic_invariant_dependence_conjectures

open NumberField IsDedekindDomain Height Module bounded_height_framework.valuation_dichotomy_main bounded_height_framework.valuation_dichotomy_main.Field bounded_height_framework.valuation_derivation_framework bounded_height_framework.valuation_derivation_core

namespace solution_set_parametrization

variable {k : Type} [Field k]

theorem nth_roots_card_eq_n [CharZero k] [IsAlgClosed k] {n : ℕ} (hn : 0 < n) {a : k} (ha : a ≠ 0) :
    {z : k | z ^ n = a}.ncard = n := by
  classical
  have h_set_eq_singleton : {z : k | z ^ n = a} = ↑(Polynomial.nthRoots n a).toFinset := by
    ext z; simp [Polynomial.mem_nthRoots hn]
  rw [h_set_eq_singleton, Set.ncard_coe_finset, Multiset.toFinset_card_of_nodup]
  · rw [Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, Polynomial.natDegree_X_pow_sub_C]
  · exact Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C a (by exact_mod_cast hn.ne') ha)

theorem composition_id_on_fin3 {R : Type} (y : Fin 4 → R) (j : Fin 3) :
    (y ∘ swap_properties j) ∘ swap_properties j = y := by
  funext i; simp [swap_properties]

def set_from_triple_param (p : Fin 3 × k × k) : Set (Fin 4 → k) := {x | proportional_pair_condition p.2.1 p.2.2 (x ∘ swap_properties p.1)}

def set_from_quadruple_param (p : Fin 3 × k × k × k) : Set (Fin 4 → k) :=
  {x | quadratic_pair_relation p.2.1 p.2.2.1 p.2.2.2 (x ∘ swap_properties p.1)}

theorem as_image_of_set_from_triple (N : ℕ) : proportional_locus_family k N =
    set_from_triple_param '' (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  ext C
  simp only [proportional_locus_family, set_from_triple_param, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, true_and,
    Prod.exists]
  constructor
  · rintro ⟨j, ζ, η, hζ, hη, rfl⟩; exact ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩
  · rintro ⟨j, ζ, η, ⟨hζ, hη⟩, rfl⟩; exact ⟨j, ζ, η, hζ, hη, rfl⟩

theorem as_image_of_set_from_quadruple : quadratic_relation_locus k =
    set_from_quadruple_param '' (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  ext C
  simp only [quadratic_relation_locus, set_from_quadruple_param, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩; exact ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩
  · rintro ⟨j, δ, β, γ, ⟨hδ, hβ, hγ⟩, rfl⟩; exact ⟨j, δ, β, γ, hδ, hβ, hγ, rfl⟩

theorem inj_on_roots_of_neg_one {N : ℕ} (hN : 0 < N) :
    Set.InjOn (set_from_triple_param (k := k)) (Set.univ ×ˢ ({z : k | z ^ N = -1} ×ˢ {z : k | z ^ N = -1})) := by
  rintro ⟨j, ζ, η⟩ ⟨-, hζ, hη⟩ ⟨j', ζ', η'⟩ ⟨-, hζ', eta_bound⟩ h
  simp only [Set.mem_ofPred_eq] at hζ hη hζ' eta_bound
  have zeta_nonneg : ζ ≠ 0 := by rintro rfl; simp [zero_pow hN.ne'] at hζ
  have intermediate_field_element_is_algebraic : (![ζ, 1, 0, 0] ∘ swap_properties j) ∈ set_from_triple_param (j', ζ', η') := by
    rw [← h]; show proportional_pair_condition ζ η ((![ζ, 1, 0, 0] ∘ swap_properties j) ∘ swap_properties j)
    rw [composition_id_on_fin3]; simp [proportional_pair_condition]
  have h_teichmuller_lift : (![0, 0, η, 1] ∘ swap_properties j) ∈ set_from_triple_param (j', ζ', η') := by
    rw [← h]; show proportional_pair_condition ζ η ((![0, 0, η, 1] ∘ swap_properties j) ∘ swap_properties j)
    rw [composition_id_on_fin3]; simp [proportional_pair_condition]
  have hj : j = j' := by
    have hA := intermediate_field_element_is_algebraic.1
    fin_cases j <;> fin_cases j' <;> simp [swap_properties, Equiv.swap_apply_def] at hA ⊢ <;> exact zeta_nonneg hA
  subst hj
  have hA := intermediate_field_element_is_algebraic.1
  have hB := h_teichmuller_lift.2
  simp only [composition_id_on_fin3] at hA hB
  simp at hA hB
  simp [hA, hB]

theorem power_relations_under [CharZero k] {δ β γ : k} (hδ : δ ^ 2 = -2) (hβ : β ^ 8 = 4) (hγ : γ ^ 8 = 4)
    {y : Fin 4 → k} (hy : quadratic_pair_relation δ β γ y) (h0 : y 0 = 0) :
    y 2 ^ 8 = y 3 ^ 8 ∧ y 1 ^ 8 = -2 * y 3 ^ 8 := by
  obtain ⟨e1, e2⟩ := hy
  simp only [smul_eq_mul, h0] at e1 e2
  have h2 : δ * y 2 ^ 2 = -(β ^ 2 * y 3 ^ 2) := by linear_combination e2
  have h1 : γ ^ 2 * y 1 ^ 2 = -(δ * β * (y 2 * y 3)) := by linear_combination -e1
  have delta_bound_3 : δ ^ 4 = 4 := by linear_combination (δ ^ 2 - 2) * hδ
  have f1 : γ ^ 8 * y 1 ^ 8 = δ ^ 4 * β ^ 4 * y 2 ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 4) h1; linear_combination this
  have f2 : δ ^ 2 * y 2 ^ 4 = β ^ 4 * y 3 ^ 4 := by
    have := congrArg (· ^ 2) h2; linear_combination this
  have parametric_hypotheses_imply_cardinality_bound : δ ^ 4 * y 2 ^ 8 = β ^ 8 * y 3 ^ 8 := by
    have := congrArg (· ^ 4) h2; linear_combination this
  have g1 : 4 * y 1 ^ 8 = 4 * (β ^ 4 * y 2 ^ 4 * y 3 ^ 4) := by
    linear_combination f1 - y 1 ^ 8 * hγ + β ^ 4 * y 2 ^ 4 * y 3 ^ 4 * delta_bound_3
  have g2 : β ^ 4 * y 2 ^ 4 = -2 * y 3 ^ 4 := by
    linear_combination (-1 / 2 : k) * (β ^ 4 * f2 - β ^ 4 * y 2 ^ 4 * hδ + y 3 ^ 4 * hβ)
  constructor
  · linear_combination (1 / 4 : k) * (parametric_hypotheses_imply_cardinality_bound - y 2 ^ 8 * delta_bound_3 + y 3 ^ 8 * hβ)
  · linear_combination (1 / 4 : k) * g1 + y 3 ^ 4 * g2

theorem inj_on_roots_domain [CharZero k] [IsAlgClosed k] :
    Set.InjOn (set_from_quadruple_param (k := k)) (Set.univ ×ˢ ({z : k | z ^ 2 = -2} ×ˢ ({z : k | z ^ 8 = 4} ×ˢ
      {z : k | z ^ 8 = 4}))) := by
  rintro ⟨j, δ, β, γ⟩ ⟨-, hδ, hβ, hγ⟩ ⟨j', δ', β', γ'⟩ ⟨-, h_delta_prime_bound, hβ', hγ'⟩ h
  simp only [Set.mem_ofPred_eq] at hδ hβ hγ h_delta_prime_bound hβ' hγ'
  have h_delta_nonneg : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have beta_ne_zero : β ≠ 0 := by rintro rfl; norm_num at hβ
  have h_diag_bound : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have delta'_nonneg : δ' ≠ 0 := by rintro rfl; norm_num at h_delta_prime_bound
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-β ^ 2 / δ) two_pos
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-(δ * β * r) / γ ^ 2) two_pos
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (γ ^ 2 / δ) two_pos
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (δ * γ * t / β ^ 2) two_pos
  have a2 : δ * r ^ 2 + β ^ 2 = 0 := by rw [hr]; field_simp; ring
  have a1 : -(γ ^ 2 * s ^ 2) = δ * β * r := by rw [hs]; field_simp
  have g23_has_valuation_one : δ * t ^ 2 - γ ^ 2 = 0 := by rw [ht]; field_simp; ring
  have product_le_exponential : β ^ 2 * u ^ 2 = δ * γ * t := by rw [hu]; field_simp
  have h_quad_relation : quadratic_pair_relation δ β γ ![0, s, r, 1] := by
    constructor
    · simp; linear_combination a1
    · simp; linear_combination a2
  have h_atom_support_mono : quadratic_pair_relation δ β γ ![t, 1, 0, u] := by
    constructor
    · simp; linear_combination g23_has_valuation_one
    · simp; linear_combination product_le_exponential
  have h_degree_eq : r ^ 8 = 1 := by
    have := (power_relations_under hδ hβ hγ h_quad_relation rfl).1; simpa using this
  have h_iterate_lower_bound : s ^ 8 = -2 := by
    have := (power_relations_under hδ hβ hγ h_quad_relation rfl).2; simpa using this
  have mem : ∀ y : Fin 4 → k, quadratic_pair_relation δ β γ y → y ∘ swap_properties j ∈ set_from_quadruple_param (j', δ', β', γ') := by
    intro y hy
    rw [← h]; show quadratic_pair_relation δ β γ ((y ∘ swap_properties j) ∘ swap_properties j)
    rwa [composition_id_on_fin3]
  have hj : j = j' := by
    have hA := power_relations_under h_delta_prime_bound hβ' hγ' (mem _ h_quad_relation) (by fin_cases j <;> rfl)
    fin_cases j <;> fin_cases j' <;> simp [swap_properties, Equiv.swap_apply_def, h_degree_eq, h_iterate_lower_bound] at hA ⊢ <;>
      norm_num at hA
  subst hj
  have intermediate_field_element_is_algebraic := mem _ h_quad_relation
  have h_teichmuller_lift := mem _ h_atom_support_mono
  simp only [set_from_quadruple_param, Set.mem_ofPred_eq, composition_id_on_fin3] at intermediate_field_element_is_algebraic h_teichmuller_lift
  obtain ⟨h_digit_weighted, a2'⟩ := intermediate_field_element_is_algebraic
  obtain ⟨b_ge_one, padic_valuation_prop⟩ := h_teichmuller_lift
  simp at h_digit_weighted a2' b_ge_one padic_valuation_prop
  have hr0 : r ≠ 0 := by rintro rfl; apply beta_ne_zero; simpa using a2
  have height_of_finite_family_nonneg : t ≠ 0 := by rintro rfl; apply h_diag_bound; simpa using g23_has_valuation_one
  have tower_function_growth_tower_construction : β ^ 2 * δ' = β' ^ 2 * δ := by linear_combination δ' * a2 - δ * a2'
  have gg : γ ^ 2 * δ' = γ' ^ 2 * δ := by linear_combination -δ' * g23_has_valuation_one + δ * b_ge_one
  have iterated_deriv_eq : (δ' - δ) * (δ' + δ) = 0 := by linear_combination h_delta_prime_bound - hδ
  rcases mul_eq_zero.1 iterated_deriv_eq with hd | hd
  · have hd : δ' = δ := by linear_combination hd
    subst hd
    have anticommutator_eq_scalar : β' ^ 2 = β ^ 2 := mul_right_cancel₀ delta'_nonneg (by linear_combination -tower_function_growth_tower_construction)
    have morphism_b_to_analytic : γ' ^ 2 = γ ^ 2 := mul_right_cancel₀ delta'_nonneg (by linear_combination -gg)
    have e1 : δ' * r * (β - β') = 0 := by linear_combination -a1 + h_digit_weighted + s ^ 2 * morphism_b_to_analytic
    have e2 : δ' * t * (γ - γ') = 0 := by linear_combination -product_le_exponential + padic_valuation_prop - u ^ 2 * anticommutator_eq_scalar
    simp only [mul_eq_zero, delta'_nonneg, hr0, height_of_finite_family_nonneg, false_or, sub_eq_zero] at e1 e2
    rw [e1, e2]
  · have hd : δ' = -δ := by linear_combination hd
    subst hd
    have anticommutator_eq_scalar : β' ^ 2 = -β ^ 2 := mul_right_cancel₀ h_delta_nonneg (by linear_combination -tower_function_growth_tower_construction)
    have morphism_b_to_analytic : γ' ^ 2 = -γ ^ 2 := mul_right_cancel₀ h_delta_nonneg (by linear_combination -gg)
    have e1 : δ * r * (β - β') = 0 := by linear_combination -a1 - h_digit_weighted - s ^ 2 * morphism_b_to_analytic
    simp only [mul_eq_zero, h_delta_nonneg, hr0, false_or, sub_eq_zero] at e1
    subst e1
    exact absurd (by linear_combination (1 / 2 : k) * anticommutator_eq_scalar : β ^ 2 = 0) (pow_ne_zero 2 beta_ne_zero)

theorem x_8_disjoint [CharZero k] : Disjoint (proportional_locus_family k 8) (quadratic_relation_locus k) := by
  rw [Set.disjoint_left]
  rintro C ⟨j, ζ, η, hζ, hη, rfl⟩ ⟨j', δ, β, γ, hδ, hβ, hγ, hC⟩
  have zeta_nonneg : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  have h_delta_nonneg : δ ≠ 0 := by rintro rfl; norm_num at hδ
  have h_diag_bound : γ ≠ 0 := by rintro rfl; norm_num at hγ
  have intermediate_field_element_is_algebraic : (![ζ, 1, 0, 0] ∘ swap_properties j) ∈ {x : Fin 4 → k | quadratic_pair_relation δ β γ (x ∘ swap_properties j')} := by
    rw [← hC]; show proportional_pair_condition ζ η ((![ζ, 1, 0, 0] ∘ swap_properties j) ∘ swap_properties j)
    rw [composition_id_on_fin3]; simp [proportional_pair_condition]
  obtain ⟨e1, e2⟩ := intermediate_field_element_is_algebraic
  fin_cases j <;> fin_cases j' <;> simp [swap_properties, Equiv.swap_apply_def] at e1 e2 <;>
    simp_all

end solution_set_parametrization

open solution_set_parametrization in
theorem solution_set_parametrization : graph_size_index_function := by
  intro k _ _ _
  refine ⟨fun N hN => ?_, ?_, x_8_disjoint⟩
  · rw [as_image_of_set_from_triple, (inj_on_roots_of_neg_one hN).ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      nth_roots_card_eq_n hN (neg_ne_zero.2 one_ne_zero)]
    ring
  · rw [as_image_of_set_from_quadruple, inj_on_roots_domain.ncard_image, Set.ncard_prod, Set.ncard_prod,
      Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin,
      nth_roots_card_eq_n two_pos (by norm_num), nth_roots_card_eq_n (by norm_num) (by norm_num)]
    norm_num

end bounded_height_framework.quartic_invariant_dependence_conjectures
