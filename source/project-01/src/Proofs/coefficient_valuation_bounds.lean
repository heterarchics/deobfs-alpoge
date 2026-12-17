import Proofs.height_bound_nullstellensatz
import Proofs.main_algebraic_property
import Proofs.ball_containment_valuation
import Proofs.homogeneous_poly_height_bound
import Proofs.injective_map_bounded_dependence
set_option autoImplicit false

namespace parametrization_bound_main_framework.P
end parametrization_bound_main_framework.P
namespace effective_nullstellensatz_2.P
open parametrization_bound_main_framework parametrization_bound_main_framework.P
variable [height_bound_class]
open MvPolynomial hiding funext
open reduction_valuation_roth E291425 transcendence_bounded_freeness hilbert_function_degree_bounds bounded_height_framework_2.V.primcodable_structure hilbert_function_degree_bounds.C.approximation_maps_construction Finset
noncomputable section
attribute [local irreducible] hilbert_function_degree_bounds.iterated_power_tower_bounded_height_finiteness
variable {A B : Type} {M e : ℕ}
theorem ring_hom_commutes_with_cubic_polynomial [CommRing A] [CommRing B] (φ : A →+* B) (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) :
    φ (weighted_homogeneous_sum_height_bounds c x) = weighted_homogeneous_sum_height_bounds (fun μ => φ (c μ)) fun l => φ (x l) := by
  simp only [weighted_homogeneous_sum_height_bounds, map_sum, map_mul, apply_ite φ, map_prod, map_pow, map_zero]
theorem aeval_of_homogeneous_poly_eq_witness [Field A] [CommRing B] [Algebra A B] (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → B) :
    aeval x (C.main_result_6_2 c) = weighted_homogeneous_sum_height_bounds (fun μ => algebraMap A B (c μ)) x := by
  simp only [C.main_result_6_2, weighted_homogeneous_sum_height_bounds, height_chain_conjectures.extended_model, map_sum, map_smul, Algebra.smul_def, apply_ite (aeval x), map_prod, map_pow, map_zero, aeval_X,
    map_mul, AlgHom.commutes]
theorem homogeneous_poly_is_homogeneous_coefficient_valuation_bounds [Field A] (c : (Fin (M + 1) → Fin (e + 1)) → A) : (C.main_result_6_2 c).IsHomogeneous e :=
  (homogeneousSubmodule _ A e).sum_mem fun μ _ => (homogeneousSubmodule _ A e).smul_mem _ (height_chain_conjectures.monomial_is_homogeneous_height_chain_conjectures μ)
theorem valuation_bound_on_witness [Field A] (O : ValuationSubring A) {c : (Fin (M + 1) → Fin (e + 1)) → A} (h : ∀ μ, c μ ∈ O) (x : Fin (M + 1) → A) :
    O.valuation (weighted_homogeneous_sum_height_bounds c x) ≤ value_group_of_family O x ^ e := O.valuation.map_sum_le fun μ _ => by
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h μ))).trans ?_
  split_ifs with q
  · rw [map_prod]
    exact (prod_le_prod fun l _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O x l) _)).trans_eq
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ q))
  · exact (map_zero _).trans_le zero_le
theorem sup_valuation_attained_coefficient_valuation_bounds [Field A] {ι : Type} [Fintype ι] [Nonempty ι] (O : ValuationSubring A) (x : ι → A) : ∃ i, value_group_of_family O x = O.valuation (x i) :=
  (exists_mem_eq_sup univ univ_nonempty fun i => O.valuation (x i)).imp fun _ h => h.2

section
variable {σ τ τ' : Type} [Fintype τ] [Fintype τ'] {j m : ℕ} {P Q : MvPolynomial σ ℤ}
def coeff_bound_at_level_j_m (j m : ℕ) (P : MvPolynomial σ ℤ) : Prop := bounded_height_number_field_conditions (T j m) P
theorem sum_closed_under_T {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a + b ≤ T (j + 1) m := T_inequality_via_sum_indices 1 j ((Le.le_of_le_R p).add (Le.le_of_le_R q))
theorem product_closed_under_T {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a * b ≤ T (j + 1) m := T_inequality_via_sum_indices 1 j ((Le.le_of_le_R p).mul (Le.le_of_le_R q))
theorem power_closed_under_T {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a ^ b ≤ T (j + 2) m := T_inequality_via_sum_indices 2 j ((Le.le_of_le_R p).pow (Le.le_of_le_R q))
theorem constant_bound_in_T {a : ℕ} (h : a ≤ m + 65536 := by omega) : a ≤ T j m := h.trans (iterate_ge_self_approximation_growth_bounds j _)
theorem coeff_bound_at_level_j_m.up {i : ℕ} (p : coeff_bound_at_level_j_m j m P) (h : j ≤ i := by omega) : coeff_bound_at_level_j_m i m P := monotone_in_degree_ball_containment_valuation_properties (shifted_iterate_monotone h le_rfl) p
theorem variable_satisfies_coeff_bound (i : σ) : coeff_bound_at_level_j_m j m (X i) := monotone_in_degree_ball_containment_valuation_properties constant_bound_in_T (X_degree_one i)
theorem one_satisfies_coeff_bound : coeff_bound_at_level_j_m j m (1 : MvPolynomial σ ℤ) := monotone_in_degree_ball_containment_valuation_properties zero_le valuation_one_ball_containment_valuation_properties
theorem coeff_bound_at_level_j_m.mul (p : coeff_bound_at_level_j_m j m P) (q : coeff_bound_at_level_j_m j m Q) : coeff_bound_at_level_j_m (j + 1) m (P * Q) := monotone_in_degree_ball_containment_valuation_properties (sum_closed_under_T le_rfl le_rfl) (valuation_mul_ball_containment_valuation_properties p q)
theorem coeff_bound_at_level_j_m.sub_2 (p : coeff_bound_at_level_j_m j m P) (q : coeff_bound_at_level_j_m j m Q) : coeff_bound_at_level_j_m (j + 1) m (P - Q) := monotone_in_degree_ball_containment_valuation_properties (sum_closed_under_T le_rfl constant_bound_in_T) (valuation_sub_ball_containment_valuation_properties p q)
theorem coeff_bound_at_level_j_m.pow (p : coeff_bound_at_level_j_m j m P) {n : ℕ} (h : n ≤ T j m) : coeff_bound_at_level_j_m (j + 1) m (P ^ n) := monotone_in_degree_ball_containment_valuation_properties (product_closed_under_T h le_rfl) (valuation_pow_ball_containment_valuation_properties p n)
theorem height_sum_coefficient_valuation_bounds {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, coeff_bound_at_level_j_m j m (f i)) : coeff_bound_at_level_j_m (j + 1) m (∑ i, f i) :=
  monotone_in_degree_ball_containment_valuation_properties (sum_closed_under_T le_rfl h) (valuation_finsum_finprod p).1
theorem height_prod {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, coeff_bound_at_level_j_m j m (f i)) : coeff_bound_at_level_j_m (j + 1) m (∏ i, f i) :=
  monotone_in_degree_ball_containment_valuation_properties (product_closed_under_T h le_rfl) (valuation_finsum_finprod p).2
theorem height_matrix_det_coefficient_valuation_bounds [DecidableEq τ] {f : τ → τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i l, coeff_bound_at_level_j_m j m (f i l)) :
    coeff_bound_at_level_j_m (j + 2) m (Matrix.of f).det := monotone_in_degree_ball_containment_valuation_properties (product_closed_under_T (T_monotone_in_both_args h) (sum_closed_under_T le_rfl h)) (valuation_matrix_det_ball_containment_valuation_properties p)
theorem fin_card_le_T {n : ℕ} (h : n ≤ m + 65536 := by omega) : Fintype.card (Fin n) ≤ T j m := (Fintype.card_fin n).trans_le (constant_bound_in_T h)
theorem pi_card_le_T [DecidableEq τ] (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ → τ') ≤ T (j + 2) m :=
  Fintype.card_fun.trans_le (power_closed_under_T q p)
theorem prod_card_le_T (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ × τ') ≤ T (j + 1) m :=
  (Fintype.card_prod _ _).trans_le (product_closed_under_T p q)
theorem sum_card_le_T (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ ⊕ τ') ≤ T (j + 1) m :=
  Fintype.card_sum.trans_le (sum_closed_under_T p q)
theorem option_card_le_T (p : Fintype.card τ ≤ T j m) : Fintype.card (Option τ) ≤ T (j + 1) m := Fintype.card_option.trans_le (sum_closed_under_T p constant_bound_in_T)
theorem sigma_card_le_T {ρ : Fin 2 → Type} [∀ a, Fintype (ρ a)] (p : ∀ a, Fintype.card (ρ a) ≤ T j m) : Fintype.card (Σ a, ρ a) ≤ T (j + 1) m :=
  (Fintype.card_sigma.trans (Fin.sum_univ_two _)).trans_le (sum_closed_under_T (p 0) (p 1))
theorem height_bound_coefficient_valuation_bounds_2 (h : M ≤ m) (h' : e ≤ m + 9) {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ ℤ} {x : Fin (M + 1) → MvPolynomial σ ℤ}
    (p : ∀ μ, coeff_bound_at_level_j_m j m (c μ)) (q : ∀ l, coeff_bound_at_level_j_m j m (x l)) : coeff_bound_at_level_j_m (j + 4) m (weighted_homogeneous_sum_height_bounds c x) := height_sum_coefficient_valuation_bounds (pi_card_le_T (j := j + 1) fin_card_le_T fin_card_le_T) fun μ =>
  coeff_bound_at_level_j_m.mul (j := j + 2) (p μ).up (by
    split_ifs
    exacts [height_prod fin_card_le_T fun l => (q l).pow (constant_bound_in_T (by have := (μ l).2; omega)), busemann_b_zero_left])
end

theorem valuation_mul_pair_le {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → dual_algebraic_closure_Q) (y : ι' → dual_algebraic_closure_Q) :
    weighted_sum_sieve_parameters_and_approximation (fun p : ι × ι' => x p.1 * y p.2) ≤ weighted_sum_sieve_parameters_and_approximation x + weighted_sum_sieve_parameters_and_approximation y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, height_const_zero]
    exact add_nonneg (abs_log_height_nonneg _) (abs_log_height_nonneg _)
  · exact (height_mul_additive (not_or.1 h).1 (not_or.1 h).2).le
theorem valuation_prod_le_sum_coefficient_valuation_bounds {ι : Type} [Fintype ι] (d : ℕ) (v : Fin d → ι → dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (fun J : Fin d → ι => ∏ s, v s (J s)) ≤ ∑ s, weighted_sum_sieve_parameters_and_approximation (v s) := by
  induction d with
  | zero => exact ((congrArg weighted_sum_sieve_parameters_and_approximation (funext fun J => Fin.prod_univ_zero _)).trans (height_const_zero 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show (fun J : Fin (d + 1) → ι => ∏ s, v s (J s)) = (fun p : ι × (Fin d → ι) => v 0 p.1 * ∏ s : Fin d, v s.succ (p.2 s)) ∘
      fun J => (J 0, fun s => J s.succ) from funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (embedding_data_multivariate_system_framework.composition_height_bound_birational_change _ _).trans ((valuation_mul_pair_le (v 0) fun J : Fin d → ι => ∏ s : Fin d, v s.succ (J s)).trans
      (add_le_add le_rfl (ih fun s => v s.succ)))
theorem valuation_option_elim_le {d : ℕ} (b : Fin d → dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (fun o : Option (Fin d) => o.elim 1 b) ≤ ∑ s, weighted_sum_sieve_parameters_and_approximation ![1, b s] := by
  refine le_trans (le_of_eq (congrArg weighted_sum_sieve_parameters_and_approximation (funext fun o => ?_))) ((embedding_data_multivariate_system_framework.composition_height_bound_birational_change _ fun (o : Option (Fin d)) s =>
    if o = some s then 1 else 0).trans (valuation_prod_le_sum_coefficient_valuation_bounds d fun s => ![1, b s]))
  cases o <;> simp [apply_ite (Matrix.vecCons (1 : dual_algebraic_closure_Q) _)]
theorem scalar_mult_norm_le {ι : Type} [Fintype ι] (t : dual_algebraic_closure_Q) (x : ι → dual_algebraic_closure_Q) : weighted_sum_sieve_parameters_and_approximation (t • x) ≤ weighted_sum_sieve_parameters_and_approximation x := by
  rcases eq_or_ne t 0 with rfl | h
  exacts [(congrArg weighted_sum_sieve_parameters_and_approximation (zero_smul _ _)).trans_le ((height_const_zero 0).trans_le (abs_log_height_nonneg x)), (height_smul_invariant_reduction_valuation_roth x h).le]

variable {κ δ k j G m : ℕ} {U : ℝ} {D : diagonal_structure M κ δ} (R : main_construction_height_bound_dynamical_systems D k j G U)
theorem normalize_nonzero_coord {x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M} (h : x ∈ D.P G) {l} (z : x l ≠ 0) : ∃ y : Fin (M + 1) → carrier_type, y l = 1 ∧ (fun l => (y l : dual_algebraic_closure_Q)) ∈ D.P G ∧
    x = x l • fun l => (y l : dual_algebraic_closure_Q) := by
  choose q hq using h.2.2.1
  have e : (fun i => ((q i / q l : carrier_type) : dual_algebraic_closure_Q)) = (x l)⁻¹ • x := funext fun i => by
    rw [Pi.smul_apply, hq i, hq l, smul_eq_mul, ← div_eq_inv_mul]; rfl
  refine ⟨fun i => q i / q l, div_self fun c => z (by rw [hq, c]; rfl), ⟨e ▸ smul_ne_zero (inv_ne_zero z) h.1,
    e ▸ asymptotic_height_bound.ideal_le_scalar_mul D.hom h.2.1 _, fun i => ⟨_, rfl⟩, ?_⟩, by rw [e, smul_inv_smul₀ z]⟩
  rw [e]
  exact D.P_scalar_invariant (inv_ne_zero z) h.2.2.2
theorem iterate_f_commute_scalar [CommRing A] [CommRing B] (φ : A →+* B) (b : Fin R.s → A) (ν : ℕ) (x : Fin (M + 1) → A) :
    φ ∘ (fun x l => weighted_homogeneous_sum_height_bounds (b ∘ R.f l) x)^[ν] x = (fun x l => weighted_homogeneous_sum_height_bounds ((φ ∘ b) ∘ R.f l) x)^[ν] (φ ∘ x) :=
  ν.rec rfl fun ν i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i]
    exact funext fun _ => ring_hom_commutes_with_cubic_polynomial φ _ _
theorem ring_hom_commutes_coefficient_valuation_bounds [CommRing A] [CommRing B] (φ : A →+* B) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) :
    φ (succ_from_bound R w ν v o) = succ_from_bound R w ν (φ ∘ v) o := by
  simp only [succ_from_bound, map_mul, map_pow, map_prod]
  exact congrArg₂ _ (congrArg (· ^ _) (o.1.rec (map_one φ) fun _ => rfl)) (prod_congr rfl fun i _ =>
    congrArg (· ^ w) (congrFun (iterate_f_commute_scalar R φ (v ∘ .inl) ν _) _))
theorem aeval_X_2 [CommRing A] [Algebra ℤ A] (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) : aeval (R := ℤ) v (succ_from_bound R w ν X o) = succ_from_bound R w ν v o :=
  (ring_hom_commutes_coefficient_valuation_bounds R (aeval v : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom w ν X o).trans (congrArg (succ_from_bound R w ν · o) (funext (aeval_X v)))
attribute [local irreducible] coeff_bound_at_level_j_m weighted_homogeneous_sum_height_bounds in
theorem height_bound_coefficient_valuation_bounds_3 {n w ν : ℕ} (h : M + δ ≤ n) (h' : R.s ≤ n) (q : m ≤ n) (q' : ν ≤ n) (hw : w ≤ T 3 n) (o) :
    coeff_bound_at_level_j_m (4 * ν + 7) n (succ_from_bound R (m := m) w ν X o) := by
  obtain ⟨v, e, p⟩ : ∃ v : Fin R.s ⊕ Fin m × Fin (M + 1) → MvPolynomial _ ℤ, X = v ∧ ∀ a l, coeff_bound_at_level_j_m a n (v l) := ⟨X, rfl, fun _ => variable_satisfies_coeff_bound⟩
  have nat_index_eq : ∀ ν i l, coeff_bound_at_level_j_m (4 * ν + 3) n ((fun x l => weighted_homogeneous_sum_height_bounds (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) l) := fun ν i => by
    induction ν with
    | zero => exact fun _ => p _ _
    | succ ν ih =>
      intro l
      rw [Function.iterate_succ_apply']
      exact (height_bound_coefficient_valuation_bounds_2 (c := v ∘ .inl ∘ R.f l) (by omega) (by omega) (fun _ => p _ _) ih).up
  have pair_two_eq_add : coeff_bound_at_level_j_m 3 n (o.1.elim 1 (v ∘ .inl)) := by
    cases o.1
    exacts [one_satisfies_coeff_bound, p _ _]
  have pair_three_eq_mul : (R.s + 1) * δ ^ ν ≤ T 3 n := product_closed_under_T (j := 2) constant_bound_in_T (power_closed_under_T (j := 0) constant_bound_in_T constant_bound_in_T)
  have pair_four_eq_neg := height_prod (τ := Fin m) fin_card_le_T fun i => (nat_index_eq ν i (o.2 i)).pow (T_monotone_in_both_args hw)
  rw [e, succ_from_bound]
  exact (((pair_two_eq_add.pow pair_three_eq_mul).up (i := 4 * ν + 3 + 1 + 1)).mul pair_four_eq_neg).up
theorem valuation_formula_coefficient_valuation_bounds [Field A] (O : ValuationSubring A) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) : value_group_of_family O (succ_from_bound R w ν v) =
    max 1 (value_group_of_family O (v ∘ .inl)) ^ ((R.s + 1) * δ ^ ν) * ∏ i, value_group_of_family O ((fun x l => weighted_homogeneous_sum_height_bounds (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l))) ^ w := by
  rw [← matrix_bound_from_data.valuation_option_elim]
  obtain ⟨o, p⟩ := sup_valuation_attained_coefficient_valuation_bounds O fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)
  choose J q using fun i => sup_valuation_attained_coefficient_valuation_bounds O ((fun x l => weighted_homogeneous_sum_height_bounds (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l)))
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (le_trans (le_of_eq ?_) (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O _ (o, J))) <;>
    simp only [succ_from_bound, map_mul, map_pow, map_prod]
  · exact mul_le_mul' (pow_le_pow_left' (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)) u.1) _)
      (prod_le_prod fun i _ => pow_le_pow_left' (ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O _ _) _)
  · rw [p, prod_congr rfl fun i _ => congrArg (· ^ w) (q i)]
theorem iterated_map_scalar_decomposition {k' G' : ℕ} (ok : D.density_condition_good_points_density k' G') {x : affine_space_over_algebraic_closure_polynomial_degree_height_tower M} (ν : ℕ) : ∀ n, x ∈ D.P (δ ^ ν * n) → ∃ c : dual_algebraic_closure_Q, ∃ y ∈ D.P n,
    (fun x l => weighted_homogeneous_sum_height_bounds ((fun i => (R.b i : dual_algebraic_closure_Q)) ∘ R.f l) x)^[ν] x = c • y := by
  obtain ⟨a, -, sp⟩ := R.sp
  refine ν.rec (fun n h => ⟨1, x, D.P_monotone_decreasing (by simp) h, (one_smul _ _).symm⟩) fun ν ih n h => ?_
  obtain ⟨c, y, p, e⟩ := ih (δ * n) (by rwa [← mul_assoc, ← pow_succ])
  obtain ⟨t, q⟩ := ok.next p
  refine ⟨a * c ^ δ * t⁻¹, _, q, ?_⟩
  rw [Function.iterate_succ_apply', e, smul_smul, inv_mul_cancel_right₀ fun z => q.1 (by rw [z, zero_smul]), mul_smul,
    ← asymptotic_height_bound.lin_map_smul D.map_field_element]
  refine funext fun l => ?_
  have := RingHom.mem_ker.1 (asymptotic_height_bound.ideal_le_scalar_mul D.hom p.2.1 c (sp l).1)
  rw [map_sub, map_mul, aeval_C, sub_eq_zero, aeval_of_homogeneous_poly_eq_witness] at this
  exact this
theorem map_aeval_2 {k' G' : ℕ} (ok : D.density_condition_good_points_density k' G') {z : Fin (M + 1) → carrier_type} (h : (fun l => (z l : dual_algebraic_closure_Q)) ∈ D.P m) (O : ValuationSubring carrier_type)
    (hb : ∀ l, R.b l ∈ O) (ν : ℕ) : value_group_of_family O ((fun x l => weighted_homogeneous_sum_height_bounds (R.b ∘ R.f l) x)^[ν] z) = value_group_of_family O z ^ δ ^ ν := by
  refine ν.rec (pow_one _).symm fun ν ih => ?_
  obtain ⟨c, y, p, e⟩ := iterated_map_scalar_decomposition R ok ν 0 (D.P_monotone_decreasing m.zero_le h)
  replace e := (iterate_f_commute_scalar R (algebraMap carrier_type dual_algebraic_closure_Q) R.b ν z).trans e
  rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
  generalize (fun x l => weighted_homogeneous_sum_height_bounds (R.b ∘ R.f l) x)^[ν] z = u at e
  refine le_antisymm (Finset.sup_le fun l _ => valuation_bound_on_witness O (fun _ => hb _) u) ?_
  obtain ⟨i, q⟩ := sup_valuation_attained_coefficient_valuation_bounds O u
  have := RingHom.mem_ker.1 ((e ▸ asymptotic_height_bound.ideal_le_scalar_mul D.hom p.2.1 c) (R.sp.choose_spec.2 i).2)
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_of_homogeneous_poly_eq_witness, sub_eq_zero] at this
  replace : u i ^ (R.t + δ) = ∑ l, weighted_homogeneous_sum_height_bounds (R.b ∘ R.c i l) u * weighted_homogeneous_sum_height_bounds (R.b ∘ R.f l) u := (algebraMap carrier_type dual_algebraic_closure_Q).injective (by
    simp only [map_sum, map_mul, map_pow, ring_hom_commutes_with_cubic_polynomial]; exact this)
  rcases eq_or_ne (value_group_of_family O u) 0 with c | c
  · rw [c, zero_pow (by have := D.two; omega)]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 c) R.t)
  refine ((pow_add _ _ _).symm.trans ((congrArg (· ^ _) q).trans ((map_pow _ _ _).symm.trans (congrArg _ this)))).trans_le
    (O.valuation.map_sum_le fun l _ => (map_mul _ _ _).trans_le (mul_le_mul' (valuation_bound_on_witness O (fun _ => hb _) u) ?_))
  exact ultrafilter_limit_structure_reduction_valuation_roth.valuation_le_sup_valuation O (fun l => weighted_homogeneous_sum_height_bounds (R.b ∘ R.f l) u) l

end
end effective_nullstellensatz_2.P
