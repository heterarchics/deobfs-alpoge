import Proofs.tower_bound_arithmetic

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial NumberField Module entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices bounded_height_framework_2.V.primcodable_structure number_field_data
open bounded_height_framework_2.algebraic_number_theory_minkowski bounded_height_framework_2.algebraic_number_theory_minkowski.approximation_teichmuller bounded_height_framework_2.field_jacobian_criterion_main
open bounded_height_framework_2.One (lead matrix_reduction_existence_hensel_lift_main_2_2 coefficient_expansion_of_next_lead_hensel_lift_main_2_2 degree_factorial_bound)
open bounded_height_framework_2.height_bound_implications.ratio_in_submodule (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)
open bounded_height_framework_2.V.height_bound_framework_2.recursive_height_bound_chain (subst)
open diophantine_approximation_height_bounds (ht)
open Fintype (card)

namespace witt_vector_degree_monotone

theorem poly_degree_monotone_algebraic_independence_bounding {σ : Type} {g g' : ℕ} {Q : MvPolynomial σ ℤ} (h : bounded_height_number_field_conditions g Q) (hg : g ≤ g') : bounded_height_number_field_conditions g' Q :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem lattice_degree_bound_monotone {σ : Type} {r : ℕ} {𝓛 : system_data σ r} {g g' : ℕ} (h : 𝓛.size_bound_class g) (hg : g ≤ g') : 𝓛.size_bound_class g' :=
  ⟨h.1.trans hg, fun i => poly_degree_monotone_algebraic_independence_bounding (h.2.1 i) hg, fun i => poly_degree_monotone_algebraic_independence_bounding (h.2.2 i) hg⟩

theorem abstract_degree_bound_monotone {γ ι ζ φ μ κ : Type} {𝒜 : multivariate_polynomial_data_witt_vector_valuation_filtration_3 γ ι ζ φ μ κ} {g g' : ℕ} (h : 𝒜.size_bound_class g) (hg : g ≤ g') :
    𝒜.size_bound_class g' :=
  ⟨poly_degree_monotone_algebraic_independence_bounding h.1 hg, fun j f i => poly_degree_monotone_algebraic_independence_bounding (h.2.1 j f i) hg, fun j f => poly_degree_monotone_algebraic_independence_bounding (h.2.2.1 j f) hg,
    fun i => poly_degree_monotone_algebraic_independence_bounding (h.2.2.2 i) hg⟩

variable {s r : ℕ} {φ R : Type} [CommRing R] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {z : subadditive_bound_class s r φ R}

theorem predicate_monotone_witt_vector_degree_monotone {W T θ g g' : ℕ} (h : P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g) (hg : g ≤ g') : P.parameter_constraints_germ_weight_and_complexity_bounds W T θ g' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j => ⟨(h.2.2.2.2.1 j).1.trans hg, fun k => ((h.2.2.2.2.1 j).2 k).trans hg⟩,
    h.2.2.2.2.2⟩

theorem finite_set_monotone {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.lifting_hypotheses z q) : P.lifting_hypotheses z q' :=
  ⟨fun l => hq _ (h.1 l), fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j => ⟨hq _ (h.2.2 j).1, fun f i => hq _ ((h.2.2 j).2 f i)⟩⟩

omit [CommRing R] in
theorem predicate_monotone_in_property_witt_vector_degree_monotone_3 {q q' : R → Prop} (hq : ∀ a, q a → q' a) (h : P.elimination_full_membership z q) : P.elimination_full_membership z q' :=
  ⟨fun l => ⟨hq _ (h.1 l).1, fun k => hq _ ((h.1 l).2 k)⟩, fun a => ⟨hq _ (h.2.1 a).1, hq _ (h.2.1 a).2⟩,
    fun j f i => hq _ (h.2.2 j f i)⟩

theorem nonvanishing_component_under_degree_bound {F : Type} [Field F] {P : elimination_data_witt_vector_valuation_filtration_3 s r φ} {z : subadditive_bound_class s r φ F} {D W T e t : ℕ}
    (hz : P.tendsto_cubic_bound z D W T e t) (hu : P.lifting_hypotheses z (· ≠ 0)) (j : Option (Fin (s + 1))) (f : φ) : z.β j f ≠ 0 := by
  rcases j with _ | j
  · rw [(hz.2 f).2.1]; exact pow_ne_zero _ (hu.1 _)
  · intro h0
    have hj := ((hz.2 f).2.2 j).2.2.2
    rw [h0, zero_mul, zero_mul] at hj
    refine (mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => hu.1 l))
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ => (hu.2.2 j).2 f i))) hj.symm

theorem card_index_type_bound_v2 {s r K : ℕ} (hK : s + r ≤ K) : card (extended_variable_index s r) + 1 ≤ 5 * (K + 1) ^ 2 := by
  simp only [extended_variable_index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
  nlinarith

theorem composite_inequality_bound {K s r l D W len h_cont_diff_2 homogeneous_dynamical_system_2 pi_form_sum Y : ℕ} (hK : s + r ≤ K)
    (hY : Y = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1))
    (hlen : len ≤ 10 * (2 ^ l + 1) * ((s + r + 1) * (D + 2)) ^ 3) (h_bound_116 : h_cont_diff_2 ≤ (homogeneous_dynamical_system_2 + 1) * (s + r + 2) ^ 3)
    (h_dim_bound_7 : homogeneous_dynamical_system_2 ≤ (W + 2) ^ (4 * K)) (h_sym : pi_form_sum + 1 ≤ 5 * (K + 1) ^ 2) :
    2 ^ l + 1 + len + h_cont_diff_2 + r * (s + 1) + (s + 1 + 1) * (homogeneous_dynamical_system_2 + 1) * (pi_form_sum + 1) ≤ Y := by
  have c1 : len ≤ 10 * (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 := hlen.trans (by gcongr)
  have c2 : h_cont_diff_2 ≤ ((W + 2) ^ (4 * K) + 1) * (K + 2) ^ 3 := h_bound_116.trans (by gcongr)
  have matrix_divisibility_implies_subspace_preservation : r * (s + 1) ≤ K * (K + 1) := by gcongr <;> omega
  have four_element_fin_vector : (s + 1 + 1) * (homogeneous_dynamical_system_2 + 1) * (pi_form_sum + 1) ≤ (K + 2) * ((W + 2) ^ (4 * K) + 1) * (5 * (K + 1) ^ 2) := by
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) h_sym
  have hX : 2 ^ l + 1 ≤ (2 ^ l + 1) * ((K + 1) * (D + 2)) ^ 3 :=
    Nat.le_mul_of_pos_right _ (pow_pos (by positivity) _)
  rw [hY]
  linarith

theorem subst_total_degree_le {π ι R : Type} [CommRing R] (c : π → R) (P : MvPolynomial (π ⊕ ι) ℤ) :
    (subst c P).totalDegree ≤ P.totalDegree := by
  unfold subst
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℤ (MvPolynomial ι R)) (P.coeff a) = C ((P.coeff a : R)) by simp, totalDegree_C, zero_add]
  unfold Finsupp.prod
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree ha)
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun v _ => ?_
  refine (totalDegree_pow _ _).trans ?_
  rcases v with v | v
  · simp [totalDegree_C]
  · have hX : (X v : MvPolynomial ι R).totalDegree ≤ 1 := by
      rcases subsingleton_or_nontrivial R with h | h
      · simp [Subsingleton.elim (X v : MvPolynomial ι R) 0]
      · simp [totalDegree_X]
    simpa using Nat.mul_le_mul_left (a (Sum.inr v)) hX

theorem map_subst_comm {π ι R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (c : π → R)
    (P : MvPolynomial (π ⊕ ι) ℤ) : (subst c P).map f = subst (fun g => f (c g)) P := by
  unfold subst
  have : (MvPolynomial.map f).comp (aeval (R := ℤ) (Sum.elim (fun k => C (c k)) (X : ι → MvPolynomial ι R))).toRingHom
      = (aeval (R := ℤ) (Sum.elim (fun k => C (f (c k))) (X : ι → MvPolynomial ι R'))).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) fun v => ?_
    · simp
    · rcases v with v | v <;> simp
  exact congrArg (fun φ : MvPolynomial (π ⊕ ι) ℤ →+* MvPolynomial ι R' => φ P) this

theorem map_commutes_with_witt_vector_degree_monotone {σ ν R R' : Type} [Fintype ν] [DecidableEq ν] [CommRing R] [CommRing R'] (f : R →+* R')
    (ρ : ν → MvPolynomial (σ ⊕ ν) R) : (det_ratio_def ρ).map f = det_ratio_def fun i => (ρ i).map f := by
  unfold det_ratio_def
  rw [show (MvPolynomial.map f) _ = (MvPolynomial.map f : MvPolynomial (σ ⊕ ν) R →+* _) _ from rfl,
    RingHom.map_det]
  congr 1
  ext i j
  simp [pderiv_map]

section Span
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {w : η → WittVector p S}

theorem predicate_monotone_nat_bound (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a : WittVector p S} (h : derivation_in_unit_ball p K n w c a)
    (hc : c ≤ c') : derivation_in_unit_ball p K n w c' a := fun j hj => by
  have hle : (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ≤ (c' : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
    gcongr
  exact (hL p K n η S w).1 hle (h j hj)

private theorem predicate_holds_integer_coe (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (c : ℕ) (m : ℤ) : derivation_in_unit_ball p K n w c (m : WittVector p S) :=
  predicate_monotone_nat_bound hL (c := 0) (by simpa using (hL p K n η S w).2.2.2.2.1 m) (Nat.zero_le c)

private theorem witt_vector_map_divisibility_base (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (a : WittVector p K) :
    derivation_in_unit_ball p K n w ((0 : ℕ) : ℝ) (WittVector.map (algebraMap K S) a) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one]
  refine Submodule.smul_mem _ _ ?_
  simpa using (hL p K n η S w).2.1

private theorem predicate_multiplicative_bound (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c c' : ℕ} {a b : WittVector p S} (ha : derivation_in_unit_ball p K n w c a)
    (hb : derivation_in_unit_ball p K n w c' b) : derivation_in_unit_ball p K n w (c + c' : ℕ) (a * b) :=
  (hL p K n η S w).2.2.2.2.2.2.1 c c' a b ha hb

private theorem predicate_closed_under_finset_sum (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {ι : Type} (s : Finset ι) (f : ι → WittVector p S)
    (h : ∀ i ∈ s, derivation_in_unit_ball p K n w c (f i)) : derivation_in_unit_ball p K n w c (∑ i ∈ s, f i) :=
  Finset.sum_induction f (derivation_in_unit_ball p K n w c) (fun _ _ ha hb => ((hL p K n η S w).2.2.2.2.2.1 c _ _ ha hb).1)
    (by simpa using predicate_holds_integer_coe hL (w := w) c 0) h

private theorem predicate_power_bound (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {c : ℕ} {a : WittVector p S} (ha : derivation_in_unit_ball p K n w c a) (m : ℕ) :
    derivation_in_unit_ball p K n w (m * c : ℕ) (a ^ m) := by
  induction m with
  | zero => simpa using predicate_holds_integer_coe hL (w := w) 0 1
  | succ m ih => rw [pow_succ, Nat.succ_mul]; exact predicate_multiplicative_bound hL ih ha

private theorem witt_vector_level_prod (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {ι : Type} [DecidableEq ι] (s : Finset ι) (c : ι → ℕ)
    (f : ι → WittVector p S) (h : ∀ i ∈ s, derivation_in_unit_ball p K n w (c i) (f i)) :
    derivation_in_unit_ball p K n w (∑ i ∈ s, c i : ℕ) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using predicate_holds_integer_coe hL (w := w) 0 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact predicate_multiplicative_bound hL (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Span

theorem norm_split_eval_le (hL : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {S : Type}
    [CommRing S] [Algebra K S] (n : ℕ) {γ ι : Type} (c : γ → WittVector p K) (x : ι → WittVector p S)
    (E : WittVector p S) (A : MvPolynomial (γ ⊕ ι) ℤ) :
    derivation_in_unit_ball p K n (fun o : Option ι => o.elim E x) ((A.totalDegree + 1 : ℕ) : ℝ)
      (E * ring_hom_from_pq (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
  classical
  set w : Option ι → WittVector p S := fun o => o.elim E x
  have h_homogeneous_2 : ∀ v : γ ⊕ ι, derivation_in_unit_ball p K n w ((1 : ℕ) : ℝ)
      (Sum.elim (fun g => WittVector.map (algebraMap K S) (c g)) x v) := by
    rintro (g | l)
    · exact predicate_monotone_nat_bound hL (witt_vector_map_divisibility_base hL (c g)) zero_le_one
    · exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 (some l)
  have hA : derivation_in_unit_ball p K n w (A.totalDegree : ℝ) (ring_hom_from_pq (fun g => WittVector.map (algebraMap K S) (c g)) x A) := by
    unfold ring_hom_from_pq
    rw [coe_eval₂Hom, eval₂_eq]
    refine predicate_closed_under_finset_sum hL _ _ fun d hd => ?_
    refine predicate_monotone_nat_bound hL (c := 0 + ∑ i ∈ d.support, d i * 1)
      (predicate_multiplicative_bound hL (predicate_holds_integer_coe hL _ _) (witt_vector_level_prod hL _ _ _ fun i _ => predicate_power_bound hL (h_homogeneous_2 i) _)) ?_
    simpa [Finsupp.sum] using le_totalDegree hd
  rw [add_comm]
  exact predicate_multiplicative_bound hL (by exact_mod_cast (hL p K n (Option ι) S w).2.2.2.1 none) hA

theorem approximation_degree_monotone_witt_vector_degree_monotone_2 {p : ℕ} [Fact p.Prime] {m : ℕ} {K σ ν : Type} [Field K] [Fintype ν] [DecidableEq ν]
    {ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)} {θ k k' : ℕ} {Q : local_chart_data_theta_series_lie_algebra K (m + 1) (σ ⊕ ν)}
    (h : polynomial_membership_product_condition p m ρ θ k Q) (hk : k ≤ k') : polynomial_membership_product_condition p m ρ θ k' Q := by
  obtain ⟨E, hE, hQ⟩ := h
  have hd : ∀ {ι : Type} (dep : ι → ℕ), weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (k : ℝ) ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (k' : ℝ) := fun dep =>
    restrictSupport_mono K (Set.ofPred_subset_ofPred.2 fun _ ha => le_trans ha (Nat.cast_le.2 hk))
  refine ⟨E, hE.trans hk, mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ (hd _))) (hd _) hQ⟩


end witt_vector_degree_monotone

open witt_vector_degree_monotone witt_vector_degree_monotone.parameter_constraints_germ_weight_and_complexity_bounds in
theorem witt_vector_level_module_instance : witt_vector_degree_monotone := by
  intro sl_condition h_left_kernel_5 theta_span_submodule_2 h_intro_88 h_piecewise intro_context h_swap_param h_intro_112 F _ _ K k L s r 𝓛 c x V A J hk algebra_map_mem_2 hs hr hK h_size_param h_extra_37 left_kernel_of_one_minus_eps h_approx_bound_13
  by_contra hno
  obtain ⟨y_coord, hyA⟩ : ∃ n, n = 2 * L + 40 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ n, n = 80 * k * (K + 1) ^ 4 * (2 ^ s * (s + 2).factorial) * y_coord := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ n, n = l + 10 * K + 10 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n, n = K * 2 ^ l * (l + 10 * K + 10) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ n, n = l + K * (10 * K + 15 + y_coord) + 1 := ⟨_, rfl⟩
  obtain ⟨fin_suffix, h_y_exists_8⟩ : ∃ n, n = K * (K * (10 * K + 15 + y_coord) + y_coord + 5) + 3 := ⟨_, rfl⟩
  obtain ⟨hK1, opaque_theorem_in_namespace_Y, h_d_in_adjoin, h_kernel_bound_3, hKW, hθ, factorial_degree_bound, hB, h_lattice_bound⟩ := main_conjunction_of_bounds hk algebra_map_mem_2 hs hr hK hyA hl hD hW hT h_y_exists_8
  obtain ⟨seq_E2_toM, integer_primitive⟩ : ∃ n, n = W + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨type_g, measurable_g⟩ : ∃ n, n = step_three (2 ^ l + 2) 2 (D + 1) := ⟨_, rfl⟩
  obtain ⟨G2, term_wlvqbu⟩ : ∃ n, n = step_three 0 2 seq_E2_toM := ⟨_, rfl⟩
  have h_affine_map_bound : type_g ≤ (2 ^ l + 2 + (D + 1) + 2) ^ (2 ^ l + 2 + 11) ^ (2 * 9 ^ 2) := measurable_g ▸ (h_left_kernel_5 _).2.1 _ _
  have g2_bound : G2 ≤ (0 + (W + 2 ^ 2 ^ L) + 2) ^ (0 + 11) ^ (2 * 9 ^ 2) := term_wlvqbu ▸ integer_primitive ▸ (h_left_kernel_5 _).2.1 _ _
  obtain ⟨variable_inl, h_g_le_x⟩ : ∃ n, n = s + r + D + W + T + type_g + G2 + (W + 2) ^ (4 * K) + 2 ^ 2 ^ L := ⟨_, rfl⟩
  obtain ⟨gap_expression, g_plus_two_le_error⟩ : ∃ n, n = (variable_inl + 2) ^ 20 + 10 * (K + 1) * (2 ^ 2 ^ L + 1) * W + 2 ^ l + 2 ^ l := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ n, n = (2 ^ l + 1) * (11 * ((K + 1) * (D + 2)) ^ 3) +
      ((W + 2) ^ (4 * K) + 1) * ((K + 2) ^ 3 + (K + 2) * (5 * (K + 1) ^ 2)) + K * (K + 1) := ⟨_, rfl⟩
  obtain ⟨monomial_basis_function, squared_polynomial_bound⟩ : ∃ n, n = (gap_expression + 2) ^ 100 + Y := ⟨_, rfl⟩
  obtain ⟨hTop, m_sum_le_y⟩ := is_scalar_tower_map hk algebra_map_mem_2 hs hr hK hyA hl hD hW h_affine_map_bound g2_bound (hT ▸ h_g_le_x) g_plus_two_le_error hY squared_polynomial_bound
  have hXC : variable_inl + 2 ≤ gap_expression := by
    have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (variable_inl + 2); rw [g_plus_two_le_error]; omega
  have hCF : gap_expression + 2 ≤ monomial_basis_function := by
    have := Nat.le_self_pow (by norm_num : (100 : ℕ) ≠ 0) (gap_expression + 2); rw [squared_polynomial_bound]; omega
  have h_monomial_bound : monomial_basis_function + 2 ≤ 2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s :=
    (Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _).trans hTop
  have g2_le_inl : G2 ≤ variable_inl := by rw [h_g_le_x]; omega
  have log_l_bound : 2 ^ 2 ^ L ≤ variable_inl := by rw [h_g_le_x]; omega
  have h_ht_nonneg : ∀ y : F, 0 ≤ ht y := fun y => div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_log_height_sum : 0 ≤ conductor_sum c := add_nonneg zero_le_one (Finset.sum_nonneg fun g _ => h_ht_nonneg _)
  have hfe : 1 ≤ height_bound_constant_def F := (sl_condition F).1 ▸ ((sl_condition F).2 1).1
  have h_height_bound_le : height_bound_constant_def F ≤ height_bound_threshold (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s) F :=
    (sl_condition F).1 ▸ ((sl_condition F).2 1).2.2 _ Nat.one_le_two_pow
  have j_squared_eq_neg_one : 0 ≤ J := le_trans (by have := ((sl_condition F).2 (2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s)).1; positivity) left_kernel_of_one_minus_eps

  have pow_pow_pos : 0 < 2 ^ 2 ^ L := by positivity
  have h_pow_pos_2 : 0 < 2 ^ l := by positivity
  have time_height_bound : ((step_three 0 2 seq_E2_toM : ℕ) : ℝ) * (conductor_sum c + height_bound_constant_def F) ≤ J := by
    refine le_trans ?_ left_kernel_of_one_minus_eps
    rw [← term_wlvqbu]
    have : (G2 : ℝ) ≤ ((2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s : ℕ) : ℝ) := by exact_mod_cast (by omega : G2 ≤ _)
    gcongr
  obtain ⟨e, he, h_witness_5⟩ := h_piecewise (2 ^ l) D
  obtain ⟨φ, hφ, P, h_lift_exists_4, h_root_intro, h_covering_property⟩ := h_swap_param F K k s r D W T (r * (l - y_coord - 4)) fin_suffix seq_E2_toM 𝓛 c x V A J hk hs hK h_d_in_adjoin
    h_kernel_bound_3 hKW hθ factorial_degree_bound (integer_primitive ▸ Nat.le_add_right _ _) (lattice_degree_bound_monotone h_size_param (integer_primitive ▸ Nat.le_add_left _ _)) h_extra_37 time_height_bound h_approx_bound_13 hno
  rw [← term_wlvqbu] at h_root_intro
  obtain ⟨z₀, a₀, b₀, hzx, h_witt, h_tau_4, h_order, hrel, hinf, hfin, horder⟩ := h_covering_property e
  replace he : e ≤ type_g := by rw [measurable_g]; exact he
  obtain ⟨ι, hι, 𝒜, triple_sum_card_le, h𝒜, obtain_result_11, h_final_bound⟩ := intro_context s r D W T (r * (l - y_coord - 4)) e G2 variable_inl φ P 𝓛
    (predicate_monotone_witt_vector_degree_monotone h_root_intro g2_le_inl) (lattice_degree_bound_monotone h_size_param log_l_bound) (by rw [h_g_le_x]; omega)
  obtain ⟨len, hlen, fg_implies_finite_span, weighted_monomial_function, h_split_result_2⟩ := h_witness_5 s r W T (r * (l - y_coord - 4)) (2 ^ l) G2 gap_expression φ P
    (predicate_monotone_witt_vector_degree_monotone h_root_intro (by omega)) h_d_in_adjoin hB (by
      beta_reduce; rw [← measurable_g]; have := Nat.le_self_pow (by norm_num : (20 : ℕ) ≠ 0) (variable_inl + 2); omega)

  have h_total_degree_bound_7 : ∀ {R : Type} [CommRing R] (c' : 𝓛.γ → R) (i : Fin r), (subst c' (𝓛.ρ i)).totalDegree ≤ 2 ^ 2 ^ L :=
    fun c' i => (subst_total_degree_le c' _).trans (h_size_param.2.2 i).1
  have hCA : ∀ (p : ℕ) [Fact p.Prime], monomial_basis_function < p → ∀ c', 𝒜.witt_vector_condition_witt_vector_construction p (2 ^ l + 1) monomial_basis_function len fg_implies_finite_span c' := by
    intro p _ hp c' S _ _ valid_pair_predicate E
    dsimp only
    intro hE
    have h_map_algebra : gap_expression < p := by omega
    obtain ⟨z, h_z_property, obtain_2, h_z_prop, obtain_fourth_component, h_witness_52, norm_lt_rho⟩ :=
      obtain_result_11 (WittVector p S) (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S) (c' g)) valid_pair_predicate E hE
    obtain ⟨Q, hQa, h_q_exists_7, hq_exists⟩ := h_intro_88 p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (Fin s) (Fin r) (fun i => subst c' (𝓛.ρ i)) K (2 ^ L)
      l y_coord (2 ^ l) (by simpa using hr) (by simpa using hK) (fun i => h_total_degree_bound_7 c' i) (by omega) le_rfl opaque_theorem_in_namespace_Y h_lattice_bound
    rw [Fintype.card_fin, ← hW] at hQa h_q_exists_7
    rw [← hD] at hQa
    have h_poly_ideal : T - 1 = l + K * (10 * K + 15 + y_coord) := by omega
    have hq : ∀ a, (∃ A : MvPolynomial (𝓛.γ ⊕ ι) ℤ, A.totalDegree ≤ (variable_inl + 2) ^ 20 ∧
        a = E * ring_hom_from_pq (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S) (c' g)) valid_pair_predicate A) →
        derivation_in_unit_ball p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) (2 ^ l + 1) (fun o : Option ι => o.elim E valid_pair_predicate) (gap_expression : ℝ) a := by
      rintro a ⟨A', hA', rfl⟩
      exact predicate_monotone_nat_bound theta_span_submodule_2 (norm_split_eval_le theta_span_submodule_2 p _ _ c' valid_pair_predicate E A') (by omega)
    have h_witt_eval_idiom : witt_eval_hom_witt_vector_polynomial_idioms p (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) z.x (det_ratio_def fun i => subst c' (𝓛.ρ i)) =
        eval z.x (det_ratio_def fun i => subst (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S) (c' g))
          (𝓛.ρ i)) := by
      simp only [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_eq_eval_map, map_commutes_with_witt_vector_degree_monotone, map_subst_comm]
    have hc := h_split_result_2 p h_map_algebra (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S (Option ι) (fun i => subst c' (𝓛.ρ i)) Q z
      (fun o : Option ι => o.elim E valid_pair_predicate) (fun i => (h_total_degree_bound_7 c' i).trans (by omega)) hQa
      (approximation_degree_monotone_witt_vector_degree_monotone_2 h_q_exists_7 (by omega)) (by rw [h_poly_ideal]; exact hq_exists) h_z_property
      (finite_set_monotone (fun a ⟨h1, a', h2, h3⟩ => ⟨hq a h1, a', h2, hq a' h3⟩) obtain_2)
      (by obtain ⟨h1, a', h2, h3⟩ := h_z_prop; rw [h_witt_eval_idiom]; exact ⟨hq _ h1, a', h2, hq _ h3⟩)
      (predicate_monotone_in_property_witt_vector_degree_monotone_3 hq obtain_fourth_component) monomial_basis_function (by omega)
    have e1 : kernel_eval_hom (fun i => (subst c' (𝓛.ρ i)).map (WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S))) z =
        fun i => ring_hom_from_pq (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S) (c' g)) valid_pair_predicate (𝒜.ρ i) := by
      funext i; simp only [map_subst_comm]; exact norm_lt_rho i
    have one_le_exp_beta := fun j f => (h_witness_52 j f).1
    have h_norm_sq_3 : ∀ j f, P.indicator_map z j f = fun i =>
        E * ring_hom_from_pq (fun g => WittVector.map (algebraMap (entropy_decomposition_determinant.probabilistic_independence_bounds.alg_closure p) S) (c' g)) valid_pair_predicate (𝒜.z j f i) :=
      fun j f => funext (h_witness_52 j f).2
    rw [e1] at hc
    simp only [one_le_exp_beta, h_norm_sq_3] at hc
    simpa only [add_tsub_cancel_right] using hc

  rw [← term_wlvqbu] at h_witt h_order
  obtain ⟨t, helper_prop_in_P, hD0, h_bound_g2_j, h_final_bound_5⟩ := h_final_bound F c z₀ (fun a => ht a ≤ (G2 : ℝ) * J) h_witt h_tau_4
    (by rw [hzx]; simpa [MvPolynomial.coe_aeval_eq_eval] using h_extra_37.h_det_ne_zero_14) h_order
  have h_sum_bound_26 : 2 ^ l + 1 + len + card ι + card (Fin r × Option (Fin s)) +
      card (Option (Fin (s + 1))) * (card φ + 1) * (card (extended_variable_index s r) + 1) ≤ Y := by
    have := composite_inequality_bound hK hY hlen triple_sum_card_le h_lift_exists_4 (card_index_type_bound_v2 (s := s) (r := r) hK)
    simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin] using this
  have h_option_equiv_eq : (G2 : ℝ) ≤ monomial_basis_function := by exact_mod_cast (by omega : G2 ≤ monomial_basis_function)
  refine h_intro_112 𝓛.γ ι (extended_variable_index s r) φ (Option (Fin (s + 1))) (Fin r × Option (Fin s)) 𝒜 (2 ^ l + 1) len Y monomial_basis_function fg_implies_finite_span
    (Nat.succ_pos _) h_sum_bound_26 (by omega) (by have := h_size_param.1; omega) (abstract_degree_bound_monotone h𝒜 (by omega)) hCA F J c t
    (fun _ => a₀) (fun _ => b₀) ?_ (fun i => (helper_prop_in_P i).trans (mul_le_mul_of_nonneg_right h_option_equiv_eq j_squared_eq_neg_one)) hD0 ?_
    (fun i => (h_final_bound_5 i).trans (hrel i)) ?_ ?_ ?_
  · have h1 : ((monomial_basis_function : ℝ) + 2) ^ ((Y + 2) ^ 10 ^ 20) ≤ ((2 ^ 2 ^ explicit_constant_formula_witt_vector_valuation_filtration_3 K k L s : ℕ) : ℝ) := by
      exact_mod_cast hTop
    have h2 := ((sl_condition F).2 _).2.2 _ m_sum_le_y
    refine le_trans ?_ left_kernel_of_one_minus_eps
    have h3 : 0 ≤ conductor_sum c + height_bound_threshold ((Y + 2) ^ 10 ^ 20) F := add_nonneg h_log_height_sum (by linarith [((sl_condition F).2 ((Y + 2) ^ 10 ^ 20)).1])
    exact (mul_le_mul_of_nonneg_right h1 h3).trans (by gcongr)
  · intro j f h
    have := (h_bound_g2_j j f).1
    rw [h, zero_div] at this
    exact nonvanishing_component_under_degree_bound h_witt h_tau_4 j f this.symm
  · intro j w i; rw [(h_bound_g2_j j _).2 i]; exact hinf j w i
  · intro j w i; rw [(h_bound_g2_j j _).2 i]; exact hfin j w i
  · intro i _
    have h_sum_elim_eq : (fun f => ring_hom_from_pq c t (𝒜.β (fg_implies_finite_span i) f) / ring_hom_from_pq c t 𝒜.D) = z₀.β (fg_implies_finite_span i) := funext fun f => (h_bound_g2_j _ f).1
    rw [h_sum_elim_eq]
    exact horder (fg_implies_finite_span i) fun j' h => weighted_monomial_function i j' h

end bounded_height_framework_2.witt_vector_valuation_filtration
