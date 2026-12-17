module
public import Proofs.local_diophantine_auxiliary
public import Proofs.witt_vector_verschiebung_frobenius
public import Proofs.witt_filtration_predicates
public import Proofs.witt_vector_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.height_bound_implications.Loc.field_extension_data
open Polynomial entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization

def teichmuller_lift_property_teichmuller_lift_bounds (G c n c' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p (θ.coeff 0)) → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c (WittVector.teichmuller p u) →
    witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x c' θ

def bounded_coefficient_existence_teichmuller_lift_bounds (δ n combined_param : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K Ω : Type) [Field K] [CharP K p] [Field Ω] [Algebra K Ω] (infinite_place_coefficient_data k : ℕ) (η ζ A η' : Type)
    (E : ζ → Type) [Fintype η] [Fintype ζ] [Fintype A] [Nonempty A] [∀ i, Fintype (E i)] [∀ i, DecidableEq (E i)]
    (T : local_data_structure_local_embedding_approximation_3 (WittVector p Ω) η ζ A E) (r : η' → WittVector p Ω) (c₀ : Ω) (R : computable_with_exp_bound K fun _ : η ⊕ ζ => n),
    0 < n → (∀ i, Fintype.card (E i) ≤ δ) → T.valid_encoding_structure_conditional_midpoint_protocol (combined_param * infinite_place_coefficient_data) (degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k) → T.vp.coeff 0 ≠ 0 →
    T.triple_from_pair ⊆ Set.range r → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 k → R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K (Sum.elim 0 1) infinite_place_coefficient_data →
    (∀ a, c₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) →
    ∃ c₁ ∈ bounded_height_framework.V.auxiliary_decomposition_data_height_bound_specialization.witt_filter_submodule p K n r (2 * degree_formula_local_embedding_approximation combined_param infinite_place_coefficient_data k + 2 : ℕ), c₀ = T.β.coeff 0 ^ p ^ (n - 1) * c₁

theorem teichmuller_lift_bound_exists (hs : witt_filtration_axioms_witt_vector_valuation_filtration_2) (G c n : ℕ) : teichmuller_lift_property_teichmuller_lift_bounds G c n (absolute_value_bound_for_integral_element G c n) := by
  intro p _ K _ _ η S _ _ x g θ u hG hg bounded_integral_power_and_root hu hθ hu'
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_fourth_2, -, int, obtain_mul_i, mulI, -⟩ := hs p K n η S x
  have h_poly_combination_mono : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr <;> exact_mod_cast hab) (h j hj)
  have h_poly_comb_prop_2 : ∀ a : ℕ, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have poly_comb_height_val : ∀ {a : ℕ} {z : WittVector p S}, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x a z → ∀ m : ℕ,
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have jacobian_compat : ∀ {a : ℝ} {y : S}, y ∈ witt_filter_submodule p K n x a → ∀ m : ℕ, y ^ m ∈ witt_filter_submodule p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_fourth_2 _ _ _ _ ih hy
  have h_poly_comb_heights_5 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (f k)) →
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x C) (fun a b ha hb => (obtain_mul_i C a b ha hb).1) (h_poly_comb_prop_2 C) hf
  have hu0 : ∀ j < n, u ^ p ^ j ∈ witt_filter_submodule p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := jacobian_compat h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ witt_filter_submodule p K n x (absolute_value_bound_for_integral_element G c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show absolute_value_bound_for_integral_element G c 0 = c from rfl]
      exact h1
    | succ i =>
      have h_theta_2 : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (absolute_value_bound_for_integral_element G c i) (trunc_lt θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [trunc_lt, WittVector.coeff_mk, if_pos hli]
          exact mono (by gcongr <;> exact_mod_cast recursive_bound_sequence_monotone G c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [trunc_lt, WittVector.coeff_mk, if_neg hli]
          exact Submodule.zero_mem _
      have homogeneous_form_eval_diophantine_approximation_main_2 : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x (c + G * absolute_value_bound_for_integral_element G c i : ℕ) (g.eval (trunc_lt θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hG)]
        refine h_poly_comb_heights_5 _ _ _ fun k hk => ?_
        have hk' : k ≤ G := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_poly_combination_mono (by gcongr) (mulI _ _ _ _ (hg k) (poly_comb_height_val h_theta_2 k))
      have fiber_product_construction := eval_coeff_j_formula (j := i + 1) g θ (by omega)
      rw [bounded_integral_power_and_root] at fiber_product_construction
      simp only [WittVector.zero_coeff] at fiber_product_construction
      have hD : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have h_coeff_eq_neg : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (trunc_lt θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * fiber_product_construction.symm - θ.coeff (i + 1) * hD
      rw [h_coeff_eq_neg]
      refine Submodule.neg_mem _ ?_
      have hm := h_fourth_2 _ _ _ _ (hu0 (i + 1) hj) (homogeneous_form_eval_diophantine_approximation_main_2 (i + 1) hj)
      refine mono ?_ hm
      have hb : c + (c + G * absolute_value_bound_for_integral_element G c i) ≤ absolute_value_bound_for_integral_element G c (i + 1) := by
        show _ ≤ 2 * c + (G + 1) * absolute_value_bound_for_integral_element G c i
        nlinarith [Nat.zero_le (absolute_value_bound_for_integral_element G c i)]
      calc _ = ((c + (c + G * absolute_value_bound_for_integral_element G c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr <;> exact_mod_cast hb
  intro j hj
  exact mono (by gcongr <;> exact_mod_cast recursive_bound_sequence_monotone G c hj.le) (main j hj)

open bounded_height_framework.height_bound_implications.Loc.witt_filtration_predicates in
theorem lift_property_implies_coefficient_bound (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (submatrix_inv_mul_eq_id : teichmuller_unit_filtration) (h_discriminant_2 : lagrange_interpolation_eval) (h_equivariant_perm : witt_vector_membership_condition) {δ n c₁ c₂ : ℕ}
    (hc₁ : teichmuller_lift_property_teichmuller_lift_bounds δ 2 n c₁) (hc₂ : teichmuller_lift_property_teichmuller_lift_bounds 1 (3 + δ * c₁) n c₂) : bounded_coefficient_existence_teichmuller_lift_bounds δ n (c₂ + 1) := by
  intro p _ K Ω _ _ _ _ infinite_place_coefficient_data k η ζ A η' E _ _ _ _ _ _ T r c₀ R hn hE intro_hypothesis hvp h_bound_57 h_intro_var_34 hypothesis_3 hc₀
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  set q := p ^ (n - 1) with hq
  set vp_coeff_zero := T.vp.coeff 0 with h_coeff_zero_ne
  set k₂ := degree_formula_local_embedding_approximation (c₂ + 1) infinite_place_coefficient_data k with hk₂
  let st : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → WittVector p Ω := fun j a =>
    j.elim ![1, T.vp, T.rational_units_to_U_map a] (Sum.elim (T.y · a) fun v => ![T.coefficient_true_branch v.2 (T.s v.2 a), T.ia v.2 a, T.ib v.2 a] v.1)
  let t : Fin 3 ⊕ η ⊕ Fin 3 × ζ → A → Ω := fun j a => (st j a).coeff 0
  let x := combine_witt_vectors r t
  let u : A → Ω := fun _ => vp_coeff_zero⁻¹
  let x' : Option (η' ⊕ (Fin 3 ⊕ η ⊕ Fin 3 × ζ)) → WittVector p (A → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u) x
  have hx : ∀ l, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (x l) := (sl_condition p K n _ _ x).2.2.2.1
  have hx' : ∀ o, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' 1 (x' o) := (sl_condition p K n _ _ x').2.2.2.1
  have hmul' : ∀ (c c' : ℕ) a b, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c a → witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c' b →
      witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (c + c' : ℕ) (a * b) := (sl_condition p K n _ _ x').2.2.2.2.2.2.1
  have hconst : ∀ l, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 : ℕ) (WittVector.map (Pi.constRingHom A Ω) (r l)) := fun l => by
    rw [Nat.cast_one]; exact hx' (some (.inl l))
  have poly_comb_height_bound : ∀ j, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 : ℕ) (WittVector.teichmuller p (t j)) := fun j => by
    rw [Nat.cast_one]; exact hx' (some (.inr j))
  have hu : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 : ℕ) (WittVector.teichmuller p u) := by rw [Nat.cast_one]; exact hx' none
  have hinv : ∀ j, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (2 : ℕ) (WittVector.teichmuller p fun a => t j a * vp_coeff_zero⁻¹) := fun j => by
    have := hmul' 1 1 _ _ (poly_comb_height_bound j) hu
    rw [← map_mul] at this
    exact this
  let Θ : ζ → WittVector p (A → Ω) := fun i => witt_vector_curry fun a => T.coefficient_true_branch i (T.s i a)
  have h_proj_coefficient : ∀ i a, proj a (Θ i) = T.coefficient_true_branch i (T.s i a) := fun i a => proj_apply_witt_vector _ a
  have homogeneous_poly_deriv_at_zero : ∀ i τ, (derivative (∏ σ, (X - C (T.coefficient_true_branch i σ)))).eval (T.coefficient_true_branch i τ) = T.g' i τ := fun i τ => by
    have := h_discriminant_2 _ _ (T.coefficient_true_branch i) 1 τ
    simp only [Pi.one_apply, map_one, one_mul] at this
    rw [derivative_prod_finset, local_data_structure_local_embedding_approximation_3.g', ← this]
    simp
  have hΘ : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c₁ (Θ i) := fun i => by
    refine hc₁ p K _ (A → Ω) x' ((∏ σ, (X - C (T.coefficient_true_branch i σ))).map (WittVector.map (Pi.constRingHom A Ω))) (Θ i)
      (fun a => t (.inr (.inr (1, i))) a * vp_coeff_zero⁻¹) ?_ ?_ ?_ ?_ ?_ ?_
    · exact natDegree_map_le.trans ((prod_linear_factor_nat_degree_bound _).trans (hE i))
    · intro m
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inl ⟨i, m, Or.inl rfl⟩))
      rw [coeff_map, ← hl]
      exact predicate_monotone_real_bound sl_condition (hconst l) (by norm_num)
    · refine proj_injective fun a => ?_
      rw [proj_eval_commutes_witt_vector_valuation_filtration_2, map_zero, h_proj_coefficient, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (T.s i a)) (by simp)
    · funext a
      have h := congrArg (fun w => w.coeff 0) (intro_hypothesis.1 i a).1
      simp only [WittVector.mul_coeff_zero] at h
      rw [Pi.mul_apply, Pi.one_apply, coeff_proj_eq, derivative_map, proj_eval_commutes_witt_vector_valuation_filtration_2, h_proj_coefficient, homogeneous_poly_deriv_at_zero]
      show (T.ia i a).coeff 0 * vp_coeff_zero⁻¹ * (T.g' i (T.s i a)).coeff 0 = 1
      rw [mul_right_comm, h, mul_inv_cancel₀ hvp]
    · exact predicate_monotone_real_bound sl_condition (poly_comb_height_bound (.inr (.inr (0, i)))) (by norm_num)
    · exact hinv _
  let witt_component : ∀ i, (E i → WittVector p Ω) → (WittVector p (A → Ω))[X] :=
    fun i b => (T.lagrange_basis_polynomial_lagrange_interp_polynomials i b).map (WittVector.map (Pi.constRingHom A Ω))
  let L' : ζ → WittVector p (A → Ω) := fun i => (witt_component i (T.ep' i)).eval (Θ i)
  let L : ζ → WittVector p (A → Ω) := fun i => (witt_component i (T.ep' i * T.z i)).eval (Θ i)
  let Z : ζ → WittVector p (A → Ω) := fun i => witt_vector_curry fun a => T.z i (T.s i a)
  have prime_int_p : ∀ i a, proj a (Z i) = T.z i (T.s i a) := fun i a => proj_apply_witt_vector _ a
  have h_proj_eq : ∀ i a, proj a (L' i) = T.ep' i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_commutes_witt_vector_valuation_filtration_2, h_proj_coefficient]; exact h_discriminant_2 _ _ (T.coefficient_true_branch i) (T.ep' i) (T.s i a)
  have hpL : ∀ i a, proj a (L i) = T.ep' i (T.s i a) * T.z i (T.s i a) * T.g' i (T.s i a) := fun i a => by
    rw [proj_eval_commutes_witt_vector_valuation_filtration_2, h_proj_coefficient]; exact h_discriminant_2 _ _ (T.coefficient_true_branch i) (T.ep' i * T.z i) (T.s i a)
  have hL' : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 + δ * c₁ : ℕ) (L' i) := fun i =>
    witt_poly_eval_bound sl_condition x' _ (natDegree_map_le.trans ((lagrange_interp_nat_degree_bound_witt_filtration_predicates _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inl rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have hL : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' (1 + δ * c₁ : ℕ) (L i) := fun i =>
    witt_poly_eval_bound sl_condition x' _ (natDegree_map_le.trans ((lagrange_interp_nat_degree_bound_witt_filtration_predicates _ _).trans (hE i))) (fun m => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inl ⟨i, m, Or.inr (Or.inr rfl)⟩))
      rw [coeff_map]; have h := hconst l; rw [hl] at h; exact h) (hΘ i)
  have morphism_evaluation_at_points : ∀ i, witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x' c₂ (Z i) := fun i => by
    have hb : ∀ a, (T.ib i a).coeff 0 * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = vp_coeff_zero := by
      intro a
      have h := congrArg (fun w => w.coeff 0) (intro_hypothesis.1 i a).2
      simpa only [WittVector.mul_coeff_zero] using h
    refine hc₂ p K _ (A → Ω) x' (C (L' i) * X + C (-L i)) (Z i)
      (fun a => t (.inr (.inr (2, i))) a * vp_coeff_zero⁻¹) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      split_ifs with h1 h0
      · omega
      · rw [add_zero]; exact predicate_monotone_real_bound sl_condition (hL' i) (by push_cast; linarith)
      · rw [zero_add]
        exact predicate_monotone_real_bound sl_condition (((sl_condition p K n _ _ x').2.2.2.2.2.1 _ _ _ (hL i) (hL i)).2) (by push_cast; linarith)
      · rw [add_zero]; exact predicate_monotone_real_bound sl_condition (predicate_holds_at_zero_witt_vector_predicate_closure sl_condition x' 0) (by push_cast; positivity)
    · refine proj_injective fun a => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, eval_neg, map_add, map_mul, map_neg, map_zero, h_proj_eq, hpL, prime_int_p]
      ring
    · funext a
      simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [Pi.mul_apply, Pi.one_apply, coeff_proj_eq, h_proj_eq, WittVector.mul_coeff_zero]
      show (T.ib i a).coeff 0 * vp_coeff_zero⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0) = 1
      rw [mul_right_comm, hb, mul_inv_cancel₀ hvp]
    · have he : (Z i).coeff 0 = (fun a => t (.inr (.inr (2, i))) a * vp_coeff_zero⁻¹) * (L i).coeff 0 := by
        funext a
        rw [Pi.mul_apply, coeff_proj_eq (L i), hpL, WittVector.mul_coeff_zero, WittVector.mul_coeff_zero]
        show (T.z i (T.s i a)).coeff 0 = (T.ib i a).coeff 0 * vp_coeff_zero⁻¹ *
          ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)
        rw [show (T.ib i a).coeff 0 * vp_coeff_zero⁻¹ * ((T.ep' i (T.s i a)).coeff 0 * (T.z i (T.s i a)).coeff 0 *
          (T.g' i (T.s i a)).coeff 0) = (T.z i (T.s i a)).coeff 0 * ((T.ib i a).coeff 0 *
          ((T.ep' i (T.s i a)).coeff 0 * (T.g' i (T.s i a)).coeff 0)) * vp_coeff_zero⁻¹ by ring, hb, mul_assoc,
          mul_inv_cancel₀ hvp, mul_one]
      rw [he, map_mul]
      exact predicate_monotone_real_bound sl_condition (hmul' _ _ _ _ (hinv _) (pred_teichmuller_coeff (hL i))) (by push_cast; linarith)
    · exact predicate_monotone_real_bound sl_condition (hinv _) (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (δ * c₁)])
  let Y : η → WittVector p (A → Ω) := fun j => x (.inr (.inr (.inl j)))
  have boolean_component_weight : witt_coefficient_membership_witt_vector_valuation_filtration_2 p K n x 1 (WittVector.teichmuller p fun _ : A => vp_coeff_zero) := hx (.inr (.inl 1))
  have h_eval_lift_zero := main_filtration_estimate sl_condition submatrix_inv_mul_eq_id hn x (fun _ => vp_coeff_zero) u (funext fun _ => mul_inv_cancel₀ hvp) boolean_component_weight Y (fun j => hx _)
    Z c₂ morphism_evaluation_at_points R k infinite_place_coefficient_data h_intro_var_34 hypothesis_3
  have q_le_u := graded_algebra_pow sl_condition (coeff_zero_bound hn (hx (.inr (.inl 2)))) q
  have h_mul_self_sqrt := graded_algebra_pow sl_condition (coeff_zero_bound hn boolean_component_weight) (infinite_place_coefficient_data * q)
  rw [p_pow_cancel_real] at q_le_u
  rw [Nat.cast_mul, mul_assoc, p_pow_cancel_real, mul_one] at h_mul_self_sqrt
  have hW := (sl_condition p K n _ _ x).2.2.1 _ _ _ _ ((sl_condition p K n _ _ x).2.2.1 _ _ _ _ q_le_u h_mul_self_sqrt) h_eval_lift_zero
  obtain ⟨valuation_dominance_algebraic_independence, hQW, h_t_prop⟩ := Submodule.mem_map.1 (mem_filtration_monotone sl_condition hW (show _ ≤ ((k₂ : ℕ) : ℝ) by
    simp only [hk₂, degree_formula_local_embedding_approximation]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) infinite_place_coefficient_data,
      Nat.cast_nonneg (α := ℝ) c₂, Nat.cast_nonneg (α := ℝ) (c₂ * infinite_place_coefficient_data)]))
  have applied : ∀ a, ev K _ x valuation_dominance_algebraic_independence a = (T.rational_units_to_U_map a).coeff 0 ^ q * vp_coeff_zero ^ (infinite_place_coefficient_data * q) * (vp_coeff_zero ^ (c₂ * infinite_place_coefficient_data * q) *
      ev K _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0)) fun i => T.z i (T.s i a)) R) := by
    intro a
    have h := congrFun h_t_prop a
    rw [AlgHom.toLinearMap_apply] at h
    rw [h, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, ev_proj_commutes]
    congr 3
    refine congrArg _ (funext fun l => ?_)
    rcases l with j | i
    · simp [Y, x, combine_witt_vectors, proj_teichmuller_commutes, t, st]
    · exact prime_int_p i a
  have htrace := main_sum_filtration_bound sl_condition h_equivariant_perm hn r t (fun a => (T.poly_range_in_domain a).coeff 0) (.inl 0)
    (fun a => WittVector.one_coeff_zero p Ω) (fun j m => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inr (Or.inl ⟨j, m, rfl⟩)))
      have is_unit_preserved_under_ring_map : (∏ a, (X - C (T.indexed_scalar_family j a))).map WittVector.constantCoeff =
          ∏ a, (X - C ((T.poly_range_in_domain a).coeff 0 * t j a)) := by
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [Polynomial.map_sub, map_X, map_C]
        exact congrArg (fun c => X - C c) (WittVector.mul_coeff_zero _ _)
      rw [← is_unit_preserved_under_ring_map, coeff_map, ← hl]
      exact coeff_zero_bound hn ((sl_condition p K n _ _ r).2.2.2.1 l)) (fun μ hμ => by
      obtain ⟨l, hl⟩ := h_bound_57 (Or.inr (Or.inr (Or.inr ⟨μ, hμ, rfl⟩)))
      have h : ∑ a, ∏ j, ((T.poly_range_in_domain a).coeff 0 * t j a) ^ μ j =
          WittVector.constantCoeff (∑ a, ∏ j, T.indexed_scalar_family j a ^ μ j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_prod]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [map_pow]
        exact congrArg (· ^ μ j) (WittVector.mul_coeff_zero _ _).symm
      rw [h, ← hl]
      exact coeff_zero_bound hn ((sl_condition p K n _ _ r).2.2.2.1 l)) valuation_dominance_algebraic_independence k₂ hQW
  obtain ⟨l₀, hl₀⟩ := h_bound_57 (Or.inl rfl)
  have norm_sq_le_bound := graded_algebra_pow sl_condition (coeff_zero_bound hn ((sl_condition p K n _ _ r).2.2.2.1 l₀)) q
  rw [p_pow_cancel_real, hl₀] at norm_sq_le_bound
  refine ⟨T.fin_function_fin_equiv_combinatorics.coeff 0 ^ q * ∑ a, (T.poly_range_in_domain a).coeff 0 ^ (q * k₂) * ev K _ x valuation_dominance_algebraic_independence a,
    mem_filtration_monotone sl_condition ((sl_condition p K n _ _ r).2.2.1 _ _ _ _ norm_sq_le_bound htrace) (by push_cast; linarith), ?_⟩
  have hbe : ∀ a, (T.be a).coeff 0 = (T.rational_units_to_U_map a).coeff 0 * T.β.coeff 0 * vp_coeff_zero ^ ((c₂ + 1) * infinite_place_coefficient_data + 1) := fun a => by
    rw [← (intro_hypothesis.2.1 a), WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates]
  have h_coeff_eq : vp_coeff_zero = T.fin_function_fin_equiv_combinatorics.coeff 0 * ∑ a, (T.poly_range_in_domain a).coeff 0 ^ k₂ := by
    have h := congrArg WittVector.constantCoeff intro_hypothesis.2.2
    simp only [map_mul, map_sum, map_pow] at h
    exact h.symm
  have key : ∀ a, c₀ = T.β.coeff 0 ^ q * vp_coeff_zero ^ q * ev K _ x valuation_dominance_algebraic_independence a := fun a => by
    rw [applied a, hc₀ a, hbe a]
    ring
  have h_coeff_product : (∑ a, (T.poly_range_in_domain a).coeff 0 ^ k₂) ^ q = ∑ a, (T.poly_range_in_domain a).coeff 0 ^ (q * k₂) := by
    rw [hq, sum_pow_char_pow]
    exact Finset.sum_congr rfl fun a _ => by rw [← pow_mul, mul_comm]
  apply mul_right_cancel₀ (pow_ne_zero q hvp)
  rw [show c₀ * vp_coeff_zero ^ q = c₀ * (T.fin_function_fin_equiv_combinatorics.coeff 0 ^ q * ∑ a, (T.poly_range_in_domain a).coeff 0 ^ (q * k₂)) by
    rw [h_coeff_eq, mul_pow, h_coeff_product]]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [key a]
  ring

open bounded_height_framework.height_bound_implications.Core in
theorem coefficient_bound_implies_main (h_delta_bound_8 : hensel_lift_witt_vectors_2) {δ n combined_param : ℕ} (hermitian_matrix_eq : bounded_coefficient_existence_teichmuller_lift_bounds δ n combined_param) : local_auxiliary_evaluation_property δ n combined_param := by
  intro γ σ ν η ζ φ _ _ 𝒜 infinite_place_coefficient_data k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_convolution_2 h_analytic_at_7 h_extra_45 hR1 valuation_compat group_convolution_form hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (sum_map_inl_x (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ sum_map_inl_x
  have hcomp : (mv_eval_with_integer_and_ring_vars c x).comp up = mv_eval_with_integer_and_ring_vars c x' := witt_polynomial_rename_compat c x sum_map_inl_x
  have coefficients_realizable_as_mvpolynomials : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (mv_eval_with_integer_and_ring_vars c x) t = eval_mod_p c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_extend_w : (extend_polynomial_system 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_substitution_eq : ∀ i, (extend_polynomial_system 𝒜 δ f).substitution_preserves_property i = (𝒜.substitution_preserves_property (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_coeff_map : ∀ i, (extend_polynomial_system 𝒜 δ f).coefficient_true_branch i = (𝒜.coefficient_true_branch (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_off_diag_eq : ∀ i, (extend_polynomial_system 𝒜 δ f).off_diagonal_block i = (𝒜.off_diagonal_block (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_extend_poly_y : ∀ j, (extend_polynomial_system 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_extend_be_eq : (extend_polynomial_system 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have rep_zero_witness : mv_eval_with_integer_and_ring_vars c x (extend_polynomial_system 𝒜 δ f).D = mv_eval_with_integer_and_ring_vars c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_mv_eval_eq : mv_eval_with_integer_and_ring_vars c x (extend_polynomial_system 𝒜 δ f).β = x (build_triple f (.inr (.inr 1))) := eval_mvar_polynomial_X_eq c x _
  have hunit : IsUnit (mv_eval_with_integer_and_ring_vars c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_dual_deriv_2, h_witt_eval_2, h_witt_result, h_unit_result⟩ := (h_analytic_at_7 (WittVector p Ω) (mv_eval_with_integer_and_ring_vars c x)).1 hunit
  have h_is_unit_4 : IsUnit (mv_eval_with_integer_and_ring_vars c x' 𝒜.D) := rep_zero_witness ▸ h_dual_deriv_2
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_delta_bound_8 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_mapped_monic_2 : ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).Monic := by
    rw [h_extend_w]
    exact (𝒜.monic.1.map up).map _
  have monic_substitution : ∀ i, (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).Monic := by
    intro i
    rw [h_substitution_eq]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_roots_2⟩ := roots _ h_mapped_monic_2 h_witt_result
  choose ρ hρ h_roots_3 using fun i => roots _ (monic_substitution i) (h_unit_result i)
  have nat_degree_preserved : ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_extend_w, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_degree_preserved : ∀ i, (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).natDegree = (𝒜.substitution_preserves_property (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_substitution_eq, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).natDegree) := ⟨⟨0, by rw [nat_degree_preserved]; exact hW⟩⟩
  have eval_mod_p_zero : ∀ a, eval_mod_p c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_extend_w, coefficients_realizable_as_mvpolynomials] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((extend_polynomial_system 𝒜 δ f).coefficient_true_branch i).eval₂ (mv_eval_with_integer_and_ring_vars c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).eval (((extend_polynomial_system 𝒜 δ f).coefficient_true_branch i).eval₂ (mv_eval_with_integer_and_ring_vars c x) (Θ a)) = 0 := by
      rw [eval_map, h_substitution_eq, h_coeff_map, coefficients_realizable_as_mvpolynomials, coefficients_realizable_as_mvpolynomials]
      exact (h_extra_45 (WittVector p Ω) x' (Θ a) h_is_unit_4 (eval_mod_p_zero a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (extend_polynomial_system 𝒜 δ f).specialization_data_local_embedding_approximation (mv_eval_with_integer_and_ring_vars c x) (Fin ((extend_polynomial_system 𝒜 δ f).W.map (mv_eval_with_integer_and_ring_vars c x)).natDegree)
      (fun i => Fin (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_roots_2, h_roots_3⟩, complement_implies_zeta_complement := ⟨hΘ, hρ⟩, coefficient_true_branch := hs }
  obtain ⟨T, r', h_witt, h_theta_param, hr', hrange⟩ := ((h_analytic_at_7 (WittVector p Ω) (mv_eval_with_integer_and_ring_vars c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_second_component_9, h_bound_68, w_matrix_bound, last_component_3⟩ := h_witt
  have h_r_le_r_prime : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_bound_57 : T.triple_from_pair ⊆ Set.range r := by
    rw [← h_r_le_r_prime, hrange]
  have h_coeff_zero_ne : T.vp.coeff 0 ≠ 0 := by
    rw [h_second_component_9]
    exact unit_implies_nonzero_constant_coeff h_witt_eval_2
  have hcard : ∀ i, Fintype.card (Fin (((extend_polynomial_system 𝒜 δ f).substitution_preserves_property i).map (mv_eval_with_integer_and_ring_vars c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_degree_preserved]
    exact h_convolution_2 i
  have log_bound : ∀ a, ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine group_convolution_form Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (unit_witt_vector_zero_coeff_unit h_is_unit_4) (fun j _ => by rw [eval_mod_p_zero a]) ?_ ?_ ?_
    · intro j
      have h := (last_component_3 a).2.2 j
      rw [rep_zero_witness, h_extend_poly_y, coefficients_realizable_as_mvpolynomials] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : mv_eval_with_integer_and_ring_vars c x' 𝒜.D * T.z i (T.s i a) =
          eval_mod_p c x' (eval_mod_p c x' (Θ a) (𝒜.coefficient_true_branch (f.getD 𝒜.inf) i)) (𝒜.off_diagonal_block (f.getD 𝒜.inf) i) := by
        have h := (w_matrix_bound i (T.s i a)).2.2
        rw [rep_zero_witness] at h
        rw [h, hTs]
        show ((extend_polynomial_system 𝒜 δ f).off_diagonal_block i).eval₂ (mv_eval_with_integer_and_ring_vars c x) (ρ i (s i a)) = _
        rw [← hs i a, h_off_diag_eq, h_coeff_map, coefficients_realizable_as_mvpolynomials, coefficients_realizable_as_mvpolynomials]
      exact fun j _ => by rw [e]
    · have h := (last_component_3 a).2.1
      rw [rep_zero_witness, h_extend_be_eq, coefficients_realizable_as_mvpolynomials] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := hermitian_matrix_eq p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω infinite_place_coefficient_data k η ζ _ (Fin M) _ T r
    (ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_theta_param h_coeff_zero_ne h_bound_57 hR1 valuation_compat log_bound
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_bound_68, h_mv_eval_eq]
  rfl

def explicit_bound_formula_teichmuller_lift_bounds (δ n : ℕ) : ℕ := absolute_value_bound_for_integral_element 1 (3 + δ * absolute_value_bound_for_integral_element δ 2 n) n + 1

theorem bound_function_dominated_by_G {G c n G' c' n' : ℕ} (hG : G ≤ G') (hc : c ≤ c') (hn : n ≤ n') :
    absolute_value_bound_for_integral_element G c n ≤ absolute_value_bound_for_integral_element G' c' n' := by
  refine le_trans ?_ (recursive_bound_sequence_monotone G' c' hn)
  clear hn
  induction n with
  | zero => exact hc
  | succ n ih => exact Nat.add_le_add (Nat.mul_le_mul_left 2 hc) (Nat.mul_le_mul (Nat.succ_le_succ hG) ih)

theorem explicit_bound_monotone {δ n g : ℕ} (hδ : δ ≤ g) (hn : n ≤ g) : explicit_bound_formula_teichmuller_lift_bounds δ n ≤ explicit_bound_formula_teichmuller_lift_bounds g g :=
  Nat.succ_le_succ (bound_function_dominated_by_G le_rfl (Nat.add_le_add_left (Nat.mul_le_mul hδ (bound_function_dominated_by_G hδ le_rfl hn)) 3) hn)

theorem main_theorem_with_explicit_bound (sl_condition : witt_filtration_axioms_witt_vector_valuation_filtration_2) (submatrix_inv_mul_eq_id : teichmuller_unit_filtration) (h_discriminant_2 : lagrange_interpolation_eval) (h_equivariant_perm : witt_vector_membership_condition) (hW : hensel_lift_witt_vectors_2) (δ n : ℕ) :
    local_auxiliary_evaluation_property δ n (explicit_bound_formula_teichmuller_lift_bounds δ n) :=
  coefficient_bound_implies_main hW (lift_property_implies_coefficient_bound sl_condition submatrix_inv_mul_eq_id h_discriminant_2 h_equivariant_perm (teichmuller_lift_bound_exists sl_condition _ _ _) (teichmuller_lift_bound_exists sl_condition _ _ _))

end bounded_height_framework.height_bound_implications.Loc.field_extension_data
