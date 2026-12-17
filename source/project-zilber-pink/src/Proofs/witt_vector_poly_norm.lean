module
public import Proofs.teichmuller_lift_norm_ball

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open MvPolynomial valuation_weight_filtration entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework.height_bound_implications.bounded_pole_structure bounded_height_framework.height_bound_implications.subalgebra_extension_existence bounded_height_framework.V.algebraic_independence_bounding
open bounded_height_framework.height_bound_implications.rational_point_def (local_chart_data_theta_series_lie_algebra witt_eval_hom_witt_vector_polynomial_idioms)
open bounded_height_framework.height_bound_implications.Core (matrix_system_scalar)
open Fintype (card)
open bounded_height_framework.V.four_distinct_indices.teichmuller_lift_norm_bounds

section Section
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def multivariate_poly_construction {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : index_type_for_elimination ι r' r => m + 1 :=
  C c * X ⟨(.inr none, 0), Nat.succ_pos m⟩ ^ a *
    (∏ j, X ⟨(.inr (some j), 0), Nat.succ_pos m⟩ ^ b j) *
    rename (fun v => ⟨(.inl v.1.1, v.1.2), v.2⟩) R₀

private lemma power_of_variable_in_ideal {ι : Type} {K : Type} [Field K] (v : tree_node_tree_pullback_submodule fun _ : ι => m + 1)
    (boolean_component_weight : v.1.2 = 0) (a : ℕ) :
    (X v : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) ^ a ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 ((a : ℝ) / (p : ℝ) ^ m) := by
  rw [mem_closed_sublevel_iff]
  intro s hs
  rw [X_pow_eq_monomial] at hs
  have hs' := support_monomial_subset hs
  rw [Finset.mem_singleton] at hs'
  subst hs'
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  change (Finsupp.weight fun w : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (1 : ι → ℝ) w.1.1 * dvd_map p w)
    (Finsupp.single v a) ≤ _
  erw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp only [dvd_map, boolean_component_weight, Pi.one_apply, one_mul, zero_add, pow_one, nsmul_eq_mul]
  exact le_of_eq (by field_simp; ring)

private lemma product_monomials_norm_bound {ι κ : Type} {K : Type} [Field K] (v : κ → tree_node_tree_pullback_submodule fun _ : ι => m + 1)
    (boolean_component_weight : ∀ j, (v j).1.2 = 0) (b : κ → ℕ) (s : Finset κ) :
    (∏ j ∈ s, (X (v j) : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) ^ b j) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (((∑ j ∈ s, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [mem_closed_sublevel_iff]
    intro a ha
    simp only [Finset.prod_empty] at ha
    rw [show (1 : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1) = monomial 0 1 from rfl] at ha
    have := support_monomial_subset ha
    rw [Finset.mem_singleton] at this
    subst this
    simp [degree_2]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have := mem_set_mul_add_grade (power_of_variable_in_ideal (p := p) (K := K) (v j) (boolean_component_weight j) (b j)) ih
    have key : ((b j + ∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m =
        (b j : ℝ) / (p : ℝ) ^ m + ((∑ i ∈ s, b i : ℕ) : ℝ) / (p : ℝ) ^ m := by
      push_cast
      ring
    rw [key]
    exact this

private lemma rename_preserves_norm {ι ζ : Type} {K : Type} [Field K] (g : ι → ζ) (hg : Function.Injective g)
    {γ : ℝ} {R : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ι => m + 1} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    (rename (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      tree_node_tree_pullback_submodule fun _ : ζ => m + 1)) R : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : ζ => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ => m + 1) K 1 γ := by
  classical
  have hR' := mem_closed_sublevel_iff.1 hR
  refine mem_closed_sublevel_iff.2 ?_
  have hinj : Function.Injective (fun v : tree_node_tree_pullback_submodule (fun _ : ι => m + 1) => (⟨(g v.1.1, v.1.2), v.2⟩ :
      tree_node_tree_pullback_submodule fun _ : ζ => m + 1)) := by
    rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨b, j⟩, hb⟩ h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    rw [hg h1]
  intro a ha
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ((support_rename_of_injective hinj).le ha)
  refine le_of_eq_of_le ?_ (hR' a' ha')
  simp only [degree_2]
  erw [Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by ring)]
  rfl

private lemma constructed_poly_norm_bound_number_field_approximation_and_witt_vectors {ι : Type} {r' r : ℕ} {K : Type} [Field K] (c : K) (a : ℕ)
    (b : Fin r → ℕ) (R₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    {γ : ℝ} (hR : R₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    multivariate_poly_construction (m := m) c a b R₀ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 (γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m) := by
  have hC : (C c : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : index_type_for_elimination ι r' r => m + 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 0 := by
    rw [mem_closed_sublevel_iff]
    intro s hs
    rw [C_apply] at hs
    have := support_monomial_subset hs
    rw [Finset.mem_singleton] at this
    subst this
    simp [degree_2]
  have h1 := mem_set_mul_add_grade (mem_set_mul_add_grade (mem_set_mul_add_grade hC (power_of_variable_in_ideal (p := p) (K := K)
    (⟨(.inr none, 0), Nat.succ_pos m⟩ : tree_node_tree_pullback_submodule fun _ : index_type_for_elimination ι r' r => m + 1) rfl a))
    (product_monomials_norm_bound (p := p) (K := K) (fun j => (⟨(.inr (some j), 0), Nat.succ_pos m⟩ :
      tree_node_tree_pullback_submodule fun _ : index_type_for_elimination ι r' r => m + 1)) (fun _ => rfl) b Finset.univ))
    (rename_preserves_norm (p := p) (K := K) Sum.inl Sum.inl_injective hR)
  have key : γ + ((a + ∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m =
      0 + (a : ℝ) / (p : ℝ) ^ m + ((∑ j, b j : ℕ) : ℝ) / (p : ℝ) ^ m + γ := by
    push_cast
    ring
  rw [key]
  exact h1

omit [Fact p.Prime] in
private lemma evaluation_formula_number_field_approximation_and_witt_vectors {ι : Type} {r' r : ℕ} {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (c : K) (a : ℕ) (b : Fin r → ℕ)
    (R₀ : main_hypotheses_bundle_automorphic_transfer_framework_2 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × (Fin r' ⊕ Fin r) => m + 1)
    (z : triplet_structure p (index_type_for_elimination ι r' r) S) :
    ev K _ z (multivariate_poly_construction (m := m) c a b R₀) = algebraMap K S c * (z (.inr none)).coeff 0 ^ a *
      (∏ j, (z (.inr (some j))).coeff 0 ^ b j) * ev K _ (fun v => z (.inl v)) R₀ := by
  unfold multivariate_poly_construction
  rw [map_mul, map_mul, map_mul, map_pow, map_prod]
  congr 1
  · congr 1
    · congr 1
      · exact (ev K _ z).commutes c
      · congr 1
        exact entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev_coeff z _
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [map_pow]
      congr 1
      exact entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.ev_coeff z _
  · exact aeval_rename _ _ _

private lemma membership_monotone_in_gamma_number_field_approximation_and_witt_vectors {ι : Type} {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ}
    {R : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep} (h : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ) (hγ : γ ≤ γ') : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω γ' := by
  rw [mem_closed_sublevel_iff] at h ⊢
  exact fun a ha => (h a ha).trans hγ

private lemma field_element_ratio_identity_number_field_approximation_and_witt_vectors {F : Type} [Field F] {type_one_condition b U E compatible_embedding n1 shift_two degree_triple X poly_q lie_adjoint_and_bilinear_forms gaussian_sum_period_domain weakly_in_subalgebra compatible_embedding_structure : F}
    (hR : U * (compatible_embedding_structure * type_one_condition) = X * weakly_in_subalgebra) (hMp : compatible_embedding_structure * gaussian_sum_period_domain = E * shift_two) (det_adjugate_identity : E * compatible_embedding = 1)
    (h12 : n1 * shift_two = degree_triple) (hP : poly_q * lie_adjoint_and_bilinear_forms = gaussian_sum_period_domain) (hβ : b * degree_triple * U = X * lie_adjoint_and_bilinear_forms)
    (kernel_nonzero : U * E * shift_two * lie_adjoint_and_bilinear_forms ≠ 0) : type_one_condition = b * (compatible_embedding * n1 * poly_q * weakly_in_subalgebra) := by
  apply mul_left_cancel₀ kernel_nonzero
  linear_combination (-(U * lie_adjoint_and_bilinear_forms * type_one_condition)) * hMp + (lie_adjoint_and_bilinear_forms * gaussian_sum_period_domain) * hR -
    (U * shift_two * n1 * poly_q * lie_adjoint_and_bilinear_forms * b * weakly_in_subalgebra) * det_adjugate_identity - (U * b * weakly_in_subalgebra * poly_q * lie_adjoint_and_bilinear_forms) * h12 -
    (U * b * weakly_in_subalgebra * degree_triple) * hP - (gaussian_sum_period_domain * weakly_in_subalgebra) * hβ

end Section

private lemma sum_factor_out_constant {ι F : Type} [Fintype ι] [Field F] (X E P : F) (f g : ι → F) :
    ∑ i, X * f i * (E * g i / P) = X * E / P * ∑ i, f i * g i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem implication_to_main_elimination_number_field_approximation_and_witt_vectors_2 : implication_to_main_elimination_number_field_approximation_and_witt_vectors_3 := by
  intro hInv hNO hs_component intro_hypothesis_8 p _ m K Ω σ κ _ _ _ _ _ _ _ r' r D W l' ρ Q x A ν hQ hρ det_ratio_eq hx group_action_jet_smoothness hν
    h_deformation θ
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨h_log_height_nonneg_2, hq_witness_2, term_ccpivc, pair_second_component⟩ := hQ
  have hpos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨w, hw, hP⟩ := shift_nonzero_witness_exists x Q h_log_height_nonneg_2
  have hT := nonvanishing_frobenius_determinant hInv Q x A ν w hx hw group_action_jet_smoothness h_deformation hP
  set T := linear_combination_of_evaluations p m (teichmuller_coefficient_map x ν) (index_var p m w (shift p m x Q)) with ht_def
  obtain ⟨I, hI, h_max_valuation⟩ := T.support.exists_max_image
    (fun I => toLex (fun i => iterated_power_tower_bounded_height_finiteness p I (finSumFinEquiv.symm i)))
    (Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hT))
  have hbound : ∀ (U : Finset (Fin r' ⊕ Fin r)) (V : Finset (σ ⊕ Fin r)),
      (∀ l k, k ∈ U → teichmuller_coefficient_map x ν l k ≠ 0 → l ∈ V) →
      ∑ k ∈ U, iterated_power_tower_bounded_height_finiteness p I k ≤ ∑ _l ∈ V, (D + 1) * p ^ m := by
    intro U V hUV
    obtain ⟨b, hb, hle⟩ := jacobian_determinant_weight_bound _ _ U V hUV I hI
    have hb' : b ∈ (shift p m x Q).support := by
      rw [MvPolynomial.mem_support_iff] at hb ⊢
      unfold index_var at hb
      rw [coeff_weightedHomogeneousComponent] at hb
      split_ifs at hb with h
      · exact hb
      · exact absurd rfl hb
    obtain ⟨c, hc, hcle⟩ := shift_support_degree_bound x Q b hb'
    exact hle.trans (Finset.sum_le_sum fun l _ => (hcle l).trans (hq_witness_2 c hc l))
  have hper : ∀ k : Fin r, iterated_power_tower_bounded_height_finiteness p I (.inr k) ≤ (D + 1) * p ^ m := by
    intro k
    have := hbound {.inr k} {.inr k} (by
      intro l k' hk' kernel_nonzero
      simp only [Finset.mem_singleton] at hk' ⊢
      subst hk'
      by_contra hl
      exact kernel_nonzero (by simp [teichmuller_coefficient_map, hl]))
    simpa using this
  have h_sum_bound_12 : ∑ i, iterated_power_tower_bounded_height_finiteness p I i ≤ θ * p ^ m := by
    have := hbound Finset.univ Finset.univ (by simp)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    calc _ ≤ _ := this
      _ = θ * p ^ m := by simp only [θ]; ring
  have htan : ∀ i a, ∑ l, (witt_eval_hom_witt_vector_polynomial_idioms p K x (pderiv l (ρ i))).coeff 0 *
      ((x l).coeff 0 * (ν (l, a)).coeff 0) = 0 := by
    intro i a
    rw [← hν i a]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [WittVector.mul_coeff_zero]
    ring
  have no_overcount := hNO p m (l' + (r - 1) * (D + 1)) K Ω σ (Fin r) (Fin r') ρ Q x
    (fun l a => (x l).coeff 0 * (ν (l, a)).coeff 0) (fun k => (x (.inr k)).coeff 0) w term_ccpivc
    (fun i j _ => by rw [hρ i]) det_ratio_eq htan hw I hI
  have diag_conjugator_low_eigenvalue : ∀ j : Fin r, l' * p ^ m ≤ iterated_power_tower_bounded_height_finiteness p I (.inr j) := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun k => iterated_power_tower_bounded_height_finiteness p I (.inr k))
      (Finset.mem_univ j)
    have h_prod_bound : ∑ k ∈ Finset.univ.erase j, iterated_power_tower_bounded_height_finiteness p I (.inr k) ≤ (r - 1) * ((D + 1) * p ^ m) := by
      calc _ ≤ ∑ _k ∈ Finset.univ.erase j, (D + 1) * p ^ m := Finset.sum_le_sum fun k _ => hper k
        _ = _ := by simp [Finset.card_erase_of_mem]
    have h1 : (l' + (r - 1) * (D + 1)) * p ^ m = l' * p ^ m + (r - 1) * ((D + 1) * p ^ m) := by
      ring
    omega
  have h_pairing_le_theta : degree_2 p 1 I ≤ θ := by
    rw [teichmuller_lift_norm_bounds.weight_one_eval_formula, div_le_iff₀ hpos]
    exact_mod_cast h_sum_bound_12
  refine ⟨teichmuller_coefficient_extraction (p := p) (m := m) K σ r' r w Q I, derivative_coeff_bound_teichmuller_lift_norm_bounds D w Q hq_witness_2 I, ?_, ?_⟩
  · rw [evaluation_matches_coefficient]
    exact MvPolynomial.mem_support_iff.1 hI
  intro e ε N e₀ h_extra_hypothesis_3 he₀
  obtain ⟨R₀, hR₀, h_ring_result⟩ := intro_hypothesis_8 p m K (σ ⊕ Fin r) (Fin r' ⊕ Fin r) Q D
    (5 * W + D + 3 * ∑ l, (e l).natAbs) θ e ε N I (pair_second_component e ε N h_extra_hypothesis_3) h_pairing_le_theta
  refine ⟨multivariate_poly_construction (m := m) ((e₀ : K)⁻¹ ^ (∑ i, iterated_power_tower_bounded_height_finiteness p I i)) (θ * p ^ m - ∑ a, iterated_power_tower_bounded_height_finiteness p I (.inl a))
    (fun j => iterated_power_tower_bounded_height_finiteness p I (.inr j) - l' * p ^ m) R₀, ?_, ?_⟩
  · refine membership_monotone_in_gamma_number_field_approximation_and_witt_vectors (constructed_poly_norm_bound_number_field_approximation_and_witt_vectors _ _ _ R₀ hR₀) ?_
    have hab : θ * p ^ m - ∑ a, iterated_power_tower_bounded_height_finiteness p I (.inl a) + ∑ j, (iterated_power_tower_bounded_height_finiteness p I (.inr j) - l' * p ^ m) ≤
        2 * θ * p ^ m := by
      have h1 : ∑ j, (iterated_power_tower_bounded_height_finiteness p I (.inr j) - l' * p ^ m) ≤ ∑ j, iterated_power_tower_bounded_height_finiteness p I (.inr j) :=
        Finset.sum_le_sum fun j _ => Nat.sub_le _ _
      have h2 : ∑ j : Fin r, iterated_power_tower_bounded_height_finiteness p I (.inr j) ≤ ∑ i, iterated_power_tower_bounded_height_finiteness p I i := by
        rw [Fintype.sum_sum_type]
        exact Nat.le_add_left _ _
      have h3 := Nat.sub_le (θ * p ^ m) (∑ a, iterated_power_tower_bounded_height_finiteness p I (.inl a))
      have h4 : 2 * θ * p ^ m = θ * p ^ m + θ * p ^ m := by ring
      omega
    have eval_homogeneous_division_equivalence : (((θ * p ^ m - ∑ a, iterated_power_tower_bounded_height_finiteness p I (.inl a) +
        ∑ j, (iterated_power_tower_bounded_height_finiteness p I (.inr j) - l' * p ^ m) : ℕ) : ℝ)) / (p : ℝ) ^ m ≤ 2 * θ := by
      rw [div_le_iff₀ hpos]
      exact_mod_cast (hab.trans_eq (by ring))
    push_cast at eval_homogeneous_division_equivalence ⊢
    linarith
  intro Ω' _ _ _ _ u' t u β y π x' hu hπ ht hxu hy normalized_cross_term hβ
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap K Ω').injective p
  have hx' : ∀ l, (x' l).coeff 0 ≠ 0 := fun l => by
    simp only [x', triplet_structure.map, WittVector.map_coeff]
    exact (map_ne_zero _).2 (hx l)
  have h_approx_cond_3 : shift p m x' Q = (shift p m x Q).map (algebraMap Ω Ω') := by
    have h := ring_hom_aeval_commute_algebraic_number_theory_minkowski (m := m) (IsScalarTower.toAlgHom K Ω Ω') x Q
    rw [IsScalarTower.coe_toAlgHom] at h
    exact h.symm
  have hw' : weighted_homogeneous_support_condition p m w (shift p m x' Q) := h_approx_cond_3 ▸ map_matrix_interval_module_maps _ hw
  have hwI := jacobian_of_scaled_poly_weight (p := p) (m := m) (teichmuller_coefficient_map x ν) w _ I hI
  have hR := h_ring_result Ω' x' u' t u y w hx' hu ht hxu hy hw' hwI
  have hE : ((e₀ : Ω')) ≠ 0 := by
    rw [Ne, CharP.intCast_eq_zero_iff Ω' p]
    exact he₀
  obtain ⟨hA1, hA2⟩ := normalized_cross_term
  choose pairing_with_nu tsub_add_cancel_of_le_2 using hA1
  choose commutator_maps_B_to_L term_ihwhsi matrix_conjugate h_multilinear nonzero_element h_commutator_maps using hA2
  set E : Ω' := (e₀ : Ω') with h_e_def_2
  set π₀ : Option (Fin r) → Ω' := fun o => (π o).coeff 0 with hπ₀
  let M : Fin r' ⊕ Fin r → Fin r' ⊕ Fin r → Ω' := fun b a =>
    Sum.elim (fun b' => Sum.elim (fun a' => if b' = a' then E * π₀ none else 0)
        (fun j => E * term_ihwhsi j b' / π₀ (some j)) a)
      (fun i => Sum.elim (fun _ => 0) (fun j => E * matrix_conjugate j i / π₀ (some j)) a) b
  let poly_bounded_at : κ → Fin r' ⊕ Fin r → Ω' := fun k a =>
    Sum.elim (fun a' => E * pairing_with_nu a' k) (fun j => E * commutator_maps_B_to_L j k / π₀ (some j)) a
  have hcol : (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) = fun l a =>
      (∑ b, algebraMap Ω Ω' (teichmuller_coefficient_map x ν l b) * M b a) +
        ∑ k, algebraMap Ω Ω' ((x l).coeff 0 * A l k) * poly_bounded_at k a := by
    funext l a
    have h_x_prime_pow_ne_zero : (x' l).coeff 0 = algebraMap Ω Ω' ((x l).coeff 0) := by
      simp [x', triplet_structure.map, WittVector.map_coeff]
    rcases a with a | j
    · have h := tsub_add_cancel_of_le_2 a l
      simp only at h
      have hY : (y (some l, .inl a)).coeff 0 + ↑(e l) * (y (none, .inl a)).coeff 0 / u.coeff 0 =
          E * (π₀ none * algebraMap Ω Ω' ((ν (l, a)).coeff 0) +
            ∑ k, algebraMap Ω Ω' (A l k) * pairing_with_nu a k) := by
        rw [← h]
        field_simp
      rw [h_x_prime_pow_ne_zero, hY]
      simp only [Fintype.sum_sum_type, teichmuller_coefficient_map, M, poly_bounded_at, Sum.elim_inl, Sum.elim_inr, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        map_mul]
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    · have h := h_commutator_maps j l
      simp only at h
      have pi_j_ne_zero : π₀ (some j) ≠ 0 := hπ (some j)
      have hY : (y (some l, .inr j)).coeff 0 + ↑(e l) * (y (none, .inr j)).coeff 0 / u.coeff 0 =
          E * (∑ k, algebraMap Ω Ω' (A l k) * commutator_maps_B_to_L j k +
            ∑ a, algebraMap Ω Ω' ((ν (l, a)).coeff 0) * term_ihwhsi j a +
            Sum.elim (fun _ => 0) (matrix_conjugate j) l) / π₀ (some j) := by
        rw [← h]
        field_simp
      rw [h_x_prime_pow_ne_zero, hY]
      rcases l with s | i0
      · simp [Fintype.sum_sum_type, teichmuller_coefficient_map, M, poly_bounded_at]
        simp only [sum_factor_out_constant]
        ring
      · simp [Fintype.sum_sum_type, teichmuller_coefficient_map, M, poly_bounded_at]
        simp only [apply_ite (algebraMap Ω Ω'), map_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true, sum_factor_out_constant]
        ring
  have h_linear_map : linear_combination_of_evaluations p m (fun l a => (x' l).coeff 0 * ((y (some l, a)).coeff 0 +
      e l * (y (none, a)).coeff 0 / u.coeff 0)) (index_var p m w (shift p m x' Q)) =
      linear_combination_of_evaluations p m M (T.map (algebraMap Ω Ω')) := by
    rw [hcol, h_approx_cond_3, ← truncation_commutes_with_ring_hom,
      hInv p m K Ω (σ ⊕ Fin r) κ (Fin r' ⊕ Fin r) Q x (fun l k => (x l).coeff 0 * A l k) w hw group_action_jet_smoothness
        Ω' _ poly_bounded_at, ht_def, ring_hom_commutes_with_bilinear_sum, frobenius_map_composition_teichmuller_lift_norm_bounds]
  have hM : ∀ i j, finSumFinEquiv j < finSumFinEquiv i → M i j = 0 := by
    rintro (i | i) (j | j) h <;>
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.lt_def,
        Fin.val_castAdd, Fin.val_natAdd] at h
    · have hij : i ≠ j := fun hij => by subst hij; exact lt_irrefl _ h
      simp [M, hij]
    · exact absurd h (by have := i.isLt; omega)
    · simp [M]
    · simp [M, nonzero_element j i (by rw [Fin.lt_def]; omega)]
  have distance_triangle_ineq := fin_sum_fin_coeff_formula hs_component (T.map (algebraMap Ω Ω')) I M
    (fun I' h => h_max_valuation I' (MvPolynomial.support_map_subset _ _ h)) hM
  rw [h_linear_map, distance_triangle_ineq, MvPolynomial.coeff_map] at hR
  have beta_ne_zero := congrArg (fun z : WittVector p Ω' => z.coeff 0 ^ p ^ m) hβ
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow, map_prod] at beta_ne_zero
  rw [evaluation_matches_coefficient, evaluation_formula_number_field_approximation_and_witt_vectors]
  simp only [WittVector.constantCoeff_apply, mul_pow, ← pow_mul] at beta_ne_zero
  have pi_ne_zero_2 : ∀ o, π₀ o ≠ 0 := hπ
  have h_sum_bound_6 : ∑ a, iterated_power_tower_bounded_height_finiteness p I (.inl a) ≤ θ * p ^ m := by
    refine le_trans ?_ h_sum_bound_12
    rw [Fintype.sum_sum_type]
    exact Nat.le_add_right _ _
  have hMp : (∏ i, M i i ^ iterated_power_tower_bounded_height_finiteness p I i) * ∏ j, π₀ (some j) ^ iterated_power_tower_bounded_height_finiteness p I (.inr j) =
      E ^ (∑ i, iterated_power_tower_bounded_height_finiteness p I i) * π₀ none ^ (∑ a, iterated_power_tower_bounded_height_finiteness p I (.inl a)) := by
    rw [Fintype.prod_sum_type, Fintype.sum_sum_type, mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : ∀ a : Fin r', M (.inl a) (.inl a) = E * π₀ none := fun a => by simp [M]
    have h2 : ∀ j : Fin r, M (.inr j) (.inr j) ^ iterated_power_tower_bounded_height_finiteness p I (.inr j) * π₀ (some j) ^ iterated_power_tower_bounded_height_finiteness p I (.inr j) =
        E ^ iterated_power_tower_bounded_height_finiteness p I (.inr j) := fun j => by
      rw [← mul_pow]
      congr 1
      simp only [M, Sum.elim_inr, h_multilinear, mul_one]
      field_simp [pi_ne_zero_2 (some j)]
    simp only [h1, h2, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    ring
  refine field_element_ratio_identity_number_field_approximation_and_witt_vectors hR hMp (E := E ^ (∑ i, iterated_power_tower_bounded_height_finiteness p I i)) ?_ (n1 := π₀ none ^ (θ * p ^ m -
    ∑ a, iterated_power_tower_bounded_height_finiteness p I (.inl a))) (h12 := by rw [← pow_add, Nat.sub_add_cancel h_sum_bound_6]) ?_ beta_ne_zero ?_
  · rw [map_pow, map_inv₀, map_intCast, ← mul_pow, mul_inv_cancel₀ hE, one_pow]
  · rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    change (π (some j)).coeff 0 ^ (iterated_power_tower_bounded_height_finiteness p I (.inr j) - l' * p ^ m) *
      (π (some j)).coeff 0 ^ (l' * p ^ m) =
      (π (some j)).coeff 0 ^ iterated_power_tower_bounded_height_finiteness p I (.inr j)
    rw [← pow_add, Nat.sub_add_cancel (diag_conjugator_low_eigenvalue j)]
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hE))
      (pow_ne_zero _ (pi_ne_zero_2 none))) (pow_ne_zero _ ?_)
    exact Finset.prod_ne_zero_iff.2 fun j _ => pi_ne_zero_2 (some j)


end bounded_height_framework.V.four_distinct_indices
