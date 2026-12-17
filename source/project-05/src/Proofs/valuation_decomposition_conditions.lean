module
public import Proofs.equation_system_transform
public import Proofs.schwarz_lemma_construction
public import Proofs.valuation_extension_preservation
public import Proofs.explicit_height_bound_coeff
public import Proofs.poly_coefficient_norms

@[expose] public section

noncomputable section
namespace valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
open NumberField MvPolynomial nondegeneracy_and_valuation_extension

section Sized
variable {k : Type} [Field k] {n : ℕ} {θ : k}

private theorem predicate_g_monotone {a b : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : field_extension_data a θ p) (hab : a ≤ b) :
    field_extension_data b θ p := by
  obtain ⟨q, hq, rfl⟩ := h
  exact ⟨q, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Option (Fin (n + 1))) (Option (Fin (n + 1))) a b q q).1 hab hq, rfl⟩

private theorem valuation_of_variable_valuation_decomposition_conditions (θ : k) (j : Fin (n + 1)) : field_extension_data 1 θ (X j : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, -, hX, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Option (Fin (n + 1))) (Option (Fin (n + 1))) 1 1 0 0
  exact ⟨X (some j), hX _, by simp [derivations_and_power_series_independence.main_theorem_41]⟩

private theorem valuation_of_zero_valuation_decomposition_conditions (a : ℕ) : field_extension_data a θ (0 : MvPolynomial (Fin (n + 1)) k) := by
  obtain ⟨-, h0, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Option (Fin (n + 1))) (Option (Fin (n + 1))) a a 0 0
  exact ⟨0, h0, by simp [derivations_and_power_series_independence.main_theorem_41]⟩

private theorem valuation_of_product_valuation_decomposition_conditions {a b : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : field_extension_data a θ p) (h' : field_extension_data b θ p') :
    field_extension_data (a + b) θ (p * p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, -, hm, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ (Option (Fin (n + 1))) a b q q'
  exact ⟨q * q', hm hq hq', by simp [derivations_and_power_series_independence.main_theorem_41]⟩

private theorem valuation_of_power_valuation_decomposition_conditions {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : field_extension_data a θ p) (e : ℕ) :
    field_extension_data (e * a) θ (p ^ e) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, hp, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ (Option (Fin (n + 1))) a a q q
  exact ⟨q ^ e, hp hq e, by simp [derivations_and_power_series_independence.main_theorem_41]⟩

private theorem valuation_of_neg {a : ℕ} {p : MvPolynomial (Fin (n + 1)) k} (h : field_extension_data a θ p) : field_extension_data a θ (-p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, hn, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ (Option (Fin (n + 1))) a a q q
  exact ⟨-q, hn hq, by simp [derivations_and_power_series_independence.main_theorem_41]⟩

private theorem valuation_of_sum_valuation_decomposition_conditions {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : field_extension_data a θ p) (h' : field_extension_data a θ p') :
    field_extension_data (a + 1) θ (p + p') := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨q', hq', rfl⟩ := h'
  obtain ⟨-, -, -, -, -, ha, -⟩ := bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds _ (Option (Fin (n + 1))) a a q q'
  exact ⟨q + q', ha hq hq', by simp [derivations_and_power_series_independence.main_theorem_41]⟩

private theorem valuation_of_difference_valuation_decomposition_conditions {a : ℕ} {p p' : MvPolynomial (Fin (n + 1)) k} (h : field_extension_data a θ p) (h' : field_extension_data a θ p') :
    field_extension_data (a + 1) θ (p - p') := by
  rw [sub_eq_add_neg]
  exact valuation_of_sum_valuation_decomposition_conditions h (valuation_of_neg h')

private theorem valuation_of_finite_sum_valuation_decomposition_conditions {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, field_extension_data a θ (f i)) : field_extension_data (a + Fintype.card β) θ (∑ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∑ i, q i, (hs Finset.univ q fun i _ => hq i).1, ?_⟩
  simp only [derivations_and_power_series_independence.main_theorem_41] at hqs ⊢
  simp [hqs]

private theorem valuation_of_finite_product_valuation_decomposition_conditions {a : ℕ} {β : Type} [Fintype β] {f : β → MvPolynomial (Fin (n + 1)) k}
    (h : ∀ i, field_extension_data a θ (f i)) : field_extension_data (Fintype.card β * a) θ (∏ i, f i) := by
  choose q hq hqs using h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hs, -⟩ :=
    bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Option (Fin (n + 1))) β a a 0 0
  refine ⟨∏ i, q i, (hs Finset.univ q fun i _ => hq i).2, ?_⟩
  simp only [derivations_and_power_series_independence.main_theorem_41] at hqs ⊢
  simp [hqs]

private theorem rename_commutes_with_specialization {m : ℕ} (f : Fin (n + 1) → Fin (m + 1)) (q : MvPolynomial (Option (Fin (n + 1))) ℤ) :
    derivations_and_power_series_independence.main_theorem_41 θ (rename (Option.map f) q) = rename f (derivations_and_power_series_independence.main_theorem_41 θ q) := by
  simp only [derivations_and_power_series_independence.main_theorem_41]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp => rcases o with _ | j <;> simp [hp]

private theorem valuation_preserved_under_rename {m a : ℕ} (f : Fin (n + 1) → Fin (m + 1)) {p : MvPolynomial (Fin (n + 1)) k}
    (h : field_extension_data a θ p) : field_extension_data a θ (rename f p) := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, hr, -⟩ :=
    bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds (Option (Fin (n + 1))) (Option (Fin (m + 1))) a a q q
  exact ⟨rename (Option.map f) q, hr hq _, rename_commutes_with_specialization f q⟩

end Sized

private theorem support_multidegree_bounded_by_total_degree {r g : ℕ} {F : Type} [CommSemiring F] {p : MvPolynomial (Fin (r + 1)) F}
    (hp : p.totalDegree ≤ g) {α : Fin (r + 1) →₀ ℕ} (hα : α ∈ p.support) (m : Fin (r + 1)) : α m ≤ g := by
  refine le_trans ?_ ((le_totalDegree hα).trans hp)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun i => α i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ m)

private theorem mv_poly_support_card_bound_height_and_support_cardinality_bounds {r g : ℕ} {F : Type} [CommSemiring F] (p : MvPolynomial (Fin (r + 1)) F)
    (hp : p.totalDegree ≤ g) : p.support.card ≤ (g + 1) ^ (r + 1) := by
  classical
  have hle : ∀ α ∈ p.support, ∀ m, α m ≤ g := fun α hα m => support_multidegree_bounded_by_total_degree hp hα m
  calc p.support.card ≤ (Finset.univ : Finset (Fin (r + 1) → Fin (g + 1))).card := by
        refine Finset.card_le_card_of_injOn (fun α m => ⟨min (α m) g, Nat.lt_succ_of_le (min_le_right _ _)⟩)
          (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
        intro a ha b hb hab
        ext m
        have := congrFun hab m
        simp only [Fin.mk.injEq, min_eq_left (hle a ha m), min_eq_left (hle b hb m)] at this
        exact this
    _ = (g + 1) ^ (r + 1) := by simp

variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

private theorem resultant_support_card_bound {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (hr : r + 1 ≤ g) (total_coeff_degree : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (poly_index_type σ) ≤ g * (g + 1) ^ g := by
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card ((σ i).support.filter fun α => (σ i).coeff α ≠ 1)
      ≤ ∑ _i : ι', (g + 1) ^ g := Finset.sum_le_sum fun i _ => by
        rw [Fintype.card_coe]
        exact (Finset.card_filter_le _ _).trans ((mv_poly_support_card_bound_height_and_support_cardinality_bounds _ (total_coeff_degree i)).trans
          (Nat.pow_le_pow_right (Nat.succ_pos _) hr))
    _ ≤ g * (g + 1) ^ g := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hcard

private theorem exists_bounding_parameter {g T : ℕ} (hg : 1 ≤ g) (hT : T ≤ g * (g + 1) ^ g) :
    ∃ Q, g ≤ Q ∧ T ≤ Q ∧ (g + 1) ^ g ≤ Q ∧ 1 ≤ Q ∧ 34 * Q ^ 4 ≤ explicit_height_bound_coeff g := by
  have hP : (g + 1) ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
  have h1 : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨(g + 2) ^ (g + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · rw [pow_succ]; nlinarith
  · exact Nat.one_le_pow _ _ (by omega)
  · have im_lower_bound_relaxation : 34 ≤ (g + 2) ^ 12 := le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ g + 2) 12)
    have : explicit_height_bound_coeff g = (g + 2) ^ 12 * ((g + 2) ^ (g + 1)) ^ 4 := by
      unfold explicit_height_bound_coeff; rw [← pow_mul, ← pow_add]; ring_nf
    rw [this]
    exact Nat.mul_le_mul_right _ im_lower_bound_relaxation

theorem resultant_support_card_bound_final {g : ℕ} {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g) (hr : r + 1 ≤ g)
    (total_coeff_degree : ∀ i, (σ i).totalDegree ≤ g) : Fintype.card (poly_index_type σ) ≤ explicit_height_bound_coeff g := by
  obtain ⟨Q, -, hT, -, hQ, h⟩ := exists_bounding_parameter (by omega) (resultant_support_card_bound hcard hr total_coeff_degree)
  nlinarith [Nat.one_le_pow 4 Q hQ, pow_le_pow_left₀ (Nat.zero_le _) hQ 3]

theorem height_bound_with_polynomial_system [NumberField k] {g : ℕ} {θ : k} [Fintype ι] {ω : gluing_data_structure_derivation_height_main ρ} (h : bounded_complexity_condition_derivation_height_main g θ ρ ω)
    {σ : ι' → MvPolynomial (Fin (r + 1)) F} (hcard : Fintype.card ι' ≤ g)
    (total_coeff_degree : ∀ i, (σ i).totalDegree ≤ g) :
    bounded_complexity_condition_derivation_height_main (explicit_height_bound_coeff g) θ (Sum.elim (eqns ρ) (tree_eval k σ)) (flatness_restrict (eqns_step_construction (poly_index_type σ) ω) (tree_eval k σ)) := by
  obtain ⟨h1, ⟨μ, hμ, mu_factor, poly_vanishing_at_theta⟩, hι, hr, hM, hg, hρ, hc⟩ := h
  obtain ⟨Q, h_last_hyp, a_mem_q, hPQ, h_q_plus_one_bound, hQ⟩ := exists_bounding_parameter (by omega) (resultant_support_card_bound hcard hr total_coeff_degree)
  have h_transpose_mul_inv : Q ≤ Q * Q := Nat.le_mul_of_pos_right _ h_q_plus_one_bound
  have q_ge_four : Q * Q ≤ Q ^ 4 := by
    rw [show Q ^ 4 = Q * Q * (Q * Q) by ring]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos h_q_plus_one_bound h_q_plus_one_bound)
  have quad_bound_lower : 34 ≤ explicit_height_bound_coeff g := by linarith only [hQ, q_ge_four, h_transpose_mul_inv, h_q_plus_one_bound]
  have squared_polynomial_bound : g ≤ explicit_height_bound_coeff g := by linarith only [hQ, q_ge_four, h_transpose_mul_inv, h_last_hyp]
  have hN : (r + 1) * (Fintype.card (poly_index_type σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
  refine ⟨h1, ⟨μ, hμ, (bounded_height_framework.V.algebraic_independence_bounding.bounded_poly_closure_properties_holds Unit Unit g _ μ μ).1 squared_polynomial_bound mu_factor, poly_vanishing_at_theta⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    have hNN := Nat.mul_le_mul hN hN
    have h2 : Fintype.card ι * (Fintype.card (poly_index_type σ) * 4 + 1) ≤ Q * (5 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : (r + 1) * (Fintype.card (poly_index_type σ) * 3) ≤ Q * (3 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h4 : (r + 1) * Fintype.card ι' ≤ Q * Q := Nat.mul_le_mul (by omega) (by omega)
    linarith only [hNN, h2, h3, h4, q_ge_four, hQ]
  · rw [dim, Nat.sub_add_cancel Fintype.card_pos]
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    linarith only [hN, q_ge_four, hQ]
  · show ω.M + 1 ≤ explicit_height_bound_coeff g
    omega
  · show ω.g + Fintype.card (poly_index_type σ × Fin 2) ≤ explicit_height_bound_coeff g
    rw [Fintype.card_prod, Fintype.card_fin]
    linarith only [hg, h_last_hyp, a_mem_q, h_transpose_mul_inv, q_ge_four, hQ]
  · rintro ((⟨p, q⟩ | ⟨i, κ⟩ | ⟨l, s, t⟩) | p)
    · exact predicate_g_monotone (valuation_of_difference_valuation_decomposition_conditions (valuation_of_product_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) (valuation_of_variable_valuation_decomposition_conditions θ _)) (valuation_of_product_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) (valuation_of_variable_valuation_decomposition_conditions θ _)))
        (by omega)
    · exact predicate_g_monotone (valuation_preserved_under_rename _ (hρ i)) squared_polynomial_bound
    · refine predicate_g_monotone (?_ : field_extension_data 3 θ (constraint_vector (k := k) l s t)) (by omega)
      fin_cases t
      · show field_extension_data 3 θ (Y (l, some (s, 0)) * Y (l, some (s, 1)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact valuation_of_difference_valuation_decomposition_conditions (valuation_of_product_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) (valuation_of_variable_valuation_decomposition_conditions θ _)) (predicate_g_monotone (valuation_of_power_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) 2) (by norm_num))
      · show field_extension_data 3 θ (Y (l, some (s, 2)) + Y (l, some (s, 0)) - Y (l, none) : MvPolynomial _ k)
        exact valuation_of_difference_valuation_decomposition_conditions (valuation_of_sum_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) (valuation_of_variable_valuation_decomposition_conditions θ _)) (predicate_g_monotone (valuation_of_variable_valuation_decomposition_conditions θ _) (by norm_num))
      · show field_extension_data 3 θ (Y (l, some (s, 2)) * Y (l, some (s, 3)) - Y (l, none) ^ 2 : MvPolynomial _ k)
        exact valuation_of_difference_valuation_decomposition_conditions (valuation_of_product_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) (valuation_of_variable_valuation_decomposition_conditions θ _)) (predicate_g_monotone (valuation_of_power_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) 2) (by norm_num))
    · show field_extension_data _ θ (tree_eval k σ p)
      rw [tree_eval, ← Finset.sum_coe_sort]
      refine predicate_g_monotone (valuation_of_finite_sum_valuation_decomposition_conditions fun α => valuation_of_product_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _)
        (valuation_of_finite_product_valuation_decomposition_conditions fun m => predicate_g_monotone (b := g) (valuation_of_power_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) _) ?_)) ?_
      · rw [mul_one]
        exact support_multidegree_bounded_by_total_degree (total_coeff_degree p.2) α.2 m
      · rw [Fintype.card_coe, Fintype.card_fin]
        have hs := mv_poly_support_card_bound_height_and_support_cardinality_bounds (σ p.2) (total_coeff_degree p.2)
        have hs' : (g + 1) ^ (r + 1) ≤ Q := (Nat.pow_le_pow_right (by omega) hr).trans hPQ
        have place_log_norm_eq : (r + 1) * g ≤ Q * Q := Nat.mul_le_mul (by omega) h_last_hyp
        linarith only [hs, hs', place_log_norm_eq, h_transpose_mul_inv, q_ge_four, hQ, h_q_plus_one_bound]
  · intro a j j'
    show field_extension_data _ θ (coeff (S := poly_index_type σ) ω a j j')
    unfold coeff
    split
    · unfold linear_coefficient
      split_ifs
      · exact predicate_g_monotone (valuation_of_product_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) (valuation_preserved_under_rename _ (hc _ _ _))) (by omega)
      · exact valuation_of_zero_valuation_decomposition_conditions _
    · unfold special_coefficient
      split_ifs
      · exact predicate_g_monotone (valuation_of_neg (valuation_of_power_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) _)) (by omega)
      · exact predicate_g_monotone (valuation_of_product_valuation_decomposition_conditions (valuation_of_power_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) _) (valuation_of_variable_valuation_decomposition_conditions θ _)) (by omega)
      · exact predicate_g_monotone (valuation_of_power_valuation_decomposition_conditions (valuation_of_variable_valuation_decomposition_conditions θ _) _) (by omega)
      · exact valuation_of_zero_valuation_decomposition_conditions _

end valuation_height_bounds_4.derivation_height_main.conditional_derivative_property
