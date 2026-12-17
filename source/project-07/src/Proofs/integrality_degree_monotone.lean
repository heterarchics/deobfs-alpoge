module
public import Proofs.matrix_block_valuation_bounds
import Proofs.witt_vector_kahler_differential
import Proofs.fast_growing_iterate_bounds
import Proofs.valuation_ring_hom_properties_2

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
open diophantine_approximation_height_bounds Module bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.algebraic_independence_bounding.Field bounded_height_framework.V.adelic_transcendence_setup bounded_height_framework.V.adelic_transcendence_setup.finite_places_bijection
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois (choose_witness product_formula_axiom)
open bounded_height_framework.V.adelic_transcendence_setup.modular_forms_eisenstein_galois.witt_vector_bound (bounded_determinant_inequality antisymmetric_determinant_bound witt_vector_span_extension
  witt_vector_lie_bracket_formula select_g_by_chi select_fg_by_chi derivation_ratio_identity_witt_vector_bound select_functions_case_analysis
  nonarchimedean_one_plus_x_witt_vector_bound witt_vector_neg_derivation)
open bounded_height_framework.diophantine_approximation_bounds.reduction_axioms.valuation_algebraic_properties_and_monotonicity (valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations valuation_maps_one_to_one_valuation_ring_hom_and_derivations add_preserves_val valuation_preserves_multiplication_valuation_ring_hom_and_derivations val_subtraction val_sum_on_A valuation_map_div
  val_map_det)

section approximation_condition_weighted_triple_approximation

private theorem approximation_monotone_in_degree_approximation_ring_operations {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem succ_at_zero {τ K : Type} [CommRing K] [Nontrivial K] (y : τ → K) {g : ℕ}
    (hg : 1 ≤ g) : bounded_dependence_with_constant g y 0 := by
  classical
  refine ⟨MvPolynomial.X none, MvPolynomial.X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [MvPolynomial.totalDegree_X]; exact hg
  · rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
    simpa using Nat.one_le_two_pow

variable {G : ℕ → ℕ}

private theorem ring_ops_preserve_integrality (height_closed_under_ring_ops : size_bound_class.inverse_and_integer_relation_preservation G) (E : alg_indep_data_algebraic_independence_bounding) {i h : ℕ} {a b : E.K}
    (ha : bounded_dependence_with_constant (G^[i] h) E.y a) (hb : bounded_dependence_with_constant (G^[i] h) E.y b) :
    bounded_dependence_with_constant (G^[i + 1] h) E.y (a + b) ∧ bounded_dependence_with_constant (G^[i + 1] h) E.y (a * b) ∧
      bounded_dependence_with_constant (G^[i + 1] h) E.y (-a) ∧ bounded_dependence_with_constant (G^[i + 1] h) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  obtain ⟨h1, h2, h3, h4, -⟩ := height_closed_under_ring_ops E _ a b ha hb
  exact ⟨h1, h2, h3, h4⟩

private theorem approximation_iterate_monotone (hG : good_function_structure_probabilistic_independence_bounds G) {τ K : Type} [CommRing K] {y : τ → K} {x : K} {i j h : ℕ}
    (hij : i ≤ j) (hx : bounded_dependence_with_constant (G^[i] h) y x) : bounded_dependence_with_constant (G^[j] h) y x :=
  approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_monotone_in_exponent_height_bounds_transfer hij le_rfl) hx

private theorem integers_are_integral_at_level_two (hG : good_function_structure_probabilistic_independence_bounds G) (height_closed_under_ring_ops : size_bound_class.inverse_and_integer_relation_preservation G) (E : alg_indep_data_algebraic_independence_bounding) (h : ℕ) (m : ℤ)
    (hm : m.natAbs ≤ 1) : bounded_dependence_with_constant (G^[2] h) E.y (m : E.K) := by
  have h0 : bounded_dependence_with_constant (G^[1] h) E.y (0 : E.K) :=
    succ_at_zero E.y ((Nat.le_add_left 1 h).trans (hG.sum_le_iterate_bound 1 h))
  have := (height_closed_under_ring_ops E (G^[1] h) 0 0 h0 h0).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  rwa [← Function.iterate_succ_apply' G 1 h] at this

private theorem alg_dependence_sum_growth (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (E : alg_indep_data_algebraic_independence_bounding) {n h : ℕ} (hn : n ≤ h)
    (a : Fin n → E.K) (ha : ∀ i, bounded_dependence_with_constant h E.y (a i)) : bounded_dependence_with_constant (G^[5] h) E.y (∑ i, a i) := by
  classical
  have ha' : ∀ i, bounded_dependence_with_constant (G^[2] h) E.y (a i) := fun i =>
    approximation_monotone_in_degree_approximation_ring_operations (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 2 h) (ha i)
  have h1 : bounded_dependence_with_constant (G^[2] h) E.y (1 : E.K) := by
    simpa using integers_are_integral_at_level_two hG f_is_additive.1 E h 1 (by norm_num)
  have hm1 : bounded_dependence_with_constant (G^[2] h) E.y (-1 : E.K) := by
    simpa using integers_are_integral_at_level_two hG f_is_additive.1 E h (-1) (by norm_num)
  set M : Matrix (Fin n) (Fin n) E.K :=
    1 + Matrix.replicateCol Unit (fun _ => (1 : E.K)) * Matrix.replicateRow Unit a with matrix_def_proof
  have hM : ∀ i j, bounded_dependence_with_constant (G^[3] h) E.y (M i j) := by
    intro i j
    have e : M i j = (if i = j then 1 else 0) + a j := by
      simp [matrix_def_proof, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol,
        Matrix.replicateRow]
    rw [e]
    split_ifs
    · exact (ring_ops_preserve_integrality f_is_additive.1 E h1 (ha' j)).1
    · rw [zero_add]; exact approximation_iterate_monotone hG (by norm_num) (ha' j)
  have det_bound_divisibility : bounded_dependence_with_constant (G^[4] h) E.y M.det := by
    have := (f_is_additive.2.1 E (G^[3] h) (Fin n)).2 M (by simpa using hn.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 h)) hM
    rwa [← Function.iterate_succ_apply' G 3 h] at this
  have complex_sign_to_zmod2 : M.det = 1 + ∑ i, a i := by
    rw [matrix_def_proof, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct]
  have hs : ∑ i, a i = M.det + -1 := by rw [complex_sign_to_zmod2]; ring
  rw [hs]
  exact (ring_ops_preserve_integrality f_is_additive.1 E det_bound_divisibility (approximation_iterate_monotone hG (by norm_num) hm1)).1

end approximation_condition_weighted_triple_approximation

section height_bound_specialization
variable {G : ℕ → ℕ}

private abbrev mk_indep_data (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} (hX : X.size_bound_class g) : alg_indep_data_algebraic_independence_bounding where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX.indep

private theorem height_nonneg_height_reduction_main_theorem (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem structure_degree_bound_monotone (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g g' : ℕ} (h : g ≤ g') (hX : X.size_bound_class g) : X.size_bound_class g' :=
  ⟨hX.indep, hX.base, hX.top, hX.card_le.trans h, fun j => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.1 j),
    fun l => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.2.1 l), fun i => approximation_monotone_in_degree_approximation_ring_operations h (hX.size.2.2 i)⟩

private theorem mono_exponent_x (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g g' e e' : ℕ} {J : ℝ} (hg : g ≤ g') (he : e' ≤ e)
    (hX : X.valuation_compatibility_state_machine_expansion g e J) : X.valuation_compatibility_state_machine_expansion g' e' J := by
  obtain ⟨hs, ⟨hw, hT⟩, ⟨left_kernel_of_one_minus_eps, hc⟩, hgen⟩ := hX
  have j_squared_eq_neg_one : 0 ≤ J := (Nat.cast_nonneg _).trans left_kernel_of_one_minus_eps
  have hgg : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) j_squared_eq_neg_one
  have hee : (e' : ℝ) ≤ e := by exact_mod_cast he
  exact ⟨structure_degree_bound_monotone X hg hs, ⟨fun l => (hw l).trans hgg, fun i => (hT i).trans hgg⟩,
    ⟨hee.trans left_kernel_of_one_minus_eps, fun k => (mul_le_mul_of_nonneg_right hee (height_nonneg_height_reduction_main_theorem _)).trans (hc k)⟩,
    fun f hf => hgen f (approximation_monotone_in_degree_approximation_ring_operations he hf)⟩

private theorem derivation_family_reindex_injective (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g : ℕ} {κ κ' : Type} {v : κ → Derivation ℚ X.K X.K}
    (boolean_component_weight : X.vertical_independent g v) {e : κ' → κ} (he : Function.Injective e) : X.vertical_independent g (fun x => v (e x)) :=
  ⟨fun a => boolean_component_weight.1 (e a), boolean_component_weight.2.1.comp e he, fun a i => boolean_component_weight.2.2 (e a) i⟩

private theorem derivation_expression_integral_at_level_eight (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g n : ℕ}
    (hX : X.size_bound_class g) (hn : n ≤ g) (D : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, bounded_dependence_with_constant g X.y (f i))
    (hγ : ∀ i, bounded_dependence_with_constant g X.y (γ i)) (hD : ∀ i, bounded_dependence_with_constant (G g) X.y (D (f i))) :
    bounded_dependence_with_constant (G^[8] g) X.y (log_deriv_pairing f γ D) := by
  have log_height_bound_2 : ∀ i, bounded_dependence_with_constant (G^[3] g) X.y (γ i * (D (f i) / f i)) := by
    intro i
    have hinv := (ring_ops_preserve_integrality (i := 0) f_is_additive.1 (mk_indep_data X hX) (hf i) (hf i)).2.2.2
    have hq := (ring_ops_preserve_integrality (i := 1) f_is_additive.1 (mk_indep_data X hX) (hD i) hinv).2.1
    rw [div_eq_mul_inv]
    exact (ring_ops_preserve_integrality (i := 2) f_is_additive.1 (mk_indep_data X hX) (approximation_iterate_monotone hG (i := 0) (by norm_num) (hγ i)) hq).2.1
  have := alg_dependence_sum_growth hG f_is_additive (mk_indep_data X hX) (hn.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 3 g)) _ log_height_bound_2
  rwa [← Function.iterate_add_apply] at this

private theorem iterated_derivation_height_bound_nullstellensatz_lift_framework (hG : good_function_structure_probabilistic_independence_bounds G) (f_is_additive : size_bound_class.entropy_admissibility G) (X : filtration_data_structure_submodule_filtration_floor_decomposition) {g n : ℕ}
    (hX : X.size_bound_class g) (hn : n ≤ g) (x y : Derivation ℚ X.K X.K) (f γ : Fin n → X.K)
    (hf : ∀ i, bounded_dependence_with_constant g X.y (f i))
    (hx : ∀ i, bounded_dependence_with_constant (G g) X.y (x (f i)) ∧ bounded_dependence_with_constant (G g) X.y (x (γ i)))
    (hy : ∀ i, bounded_dependence_with_constant (G g) X.y (y (f i)) ∧ bounded_dependence_with_constant (G g) X.y (y (γ i))) :
    bounded_dependence_with_constant (G^[10] g) X.y (commutator_pairing f γ x y) := by
  have log_height_bound_2 : ∀ i,
      bounded_dependence_with_constant (G^[5] g) X.y (y (γ i) * (x (f i) / f i) - x (γ i) * (y (f i) / f i)) := by
    intro i
    have hinv := (ring_ops_preserve_integrality (i := 0) f_is_additive.1 (mk_indep_data X hX) (hf i) (hf i)).2.2.2
    have q_pair := (ring_ops_preserve_integrality (i := 1) f_is_additive.1 (mk_indep_data X hX) (hx i).1 hinv).2.1
    have hq_mem := (ring_ops_preserve_integrality (i := 1) f_is_additive.1 (mk_indep_data X hX) (hy i).1 hinv).2.1
    have hp := (ring_ops_preserve_integrality (i := 2) f_is_additive.1 (mk_indep_data X hX)
      (approximation_iterate_monotone hG (i := 1) (by norm_num) (hy i).2) q_pair).2.1
    have hp' := (ring_ops_preserve_integrality (i := 2) f_is_additive.1 (mk_indep_data X hX)
      (approximation_iterate_monotone hG (i := 1) (by norm_num) (hx i).2) hq_mem).2.1
    have hn' := (ring_ops_preserve_integrality (i := 3) f_is_additive.1 (mk_indep_data X hX) hp' hp').2.2.1
    rw [div_eq_mul_inv, div_eq_mul_inv, sub_eq_add_neg]
    exact (ring_ops_preserve_integrality (i := 4) f_is_additive.1 (mk_indep_data X hX) (approximation_iterate_monotone hG (by norm_num) hp) hn').1
  have := alg_dependence_sum_growth hG f_is_additive (mk_indep_data X hX) (hn.trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 5 g)) _ log_height_bound_2
  rwa [← Function.iterate_add_apply] at this

open Classical in
private def conditional_row_map (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ : Type}
    (v : κ → Derivation ℚ X.K X.K) (w : Option Nat.Primes) : Φ → κ → ℚ :=
  fun f => if X.valid_row_add_condition E w f then X.row v f else 0

private theorem conditional_row_eq_val_div (X : filtration_data_structure_submodule_filtration_floor_decomposition) {E : Finset Nat.Primes} {Φ : Finset X.K}
    {κ : Type} {v : κ → Derivation ℚ X.K X.K} {w : Option Nat.Primes} {f : X.K} (hf : f ∈ Φ)
    (h : X.valid_row_add_condition E w f) (a : κ) : conditional_row_map X E Φ v w ⟨f, hf⟩ a = X.z.val (v a f / f) := by
  simp [conditional_row_map, h, filtration_data_structure_submodule_filtration_floor_decomposition.row]

private theorem row_map_composition_identity (X : filtration_data_structure_submodule_filtration_floor_decomposition) (E : Finset Nat.Primes) (Φ : Finset X.K) {κ κ' : Type}
    [Fintype κ'] [DecidableEq κ'] (v : κ → Derivation ℚ X.K X.K) (e : κ' → κ)
    (w : Option Nat.Primes) :
    X.max_det_norm E Φ (fun x => v (e x)) w =
      max_det_abs (choose_witness w) (fun f => conditional_row_map X E Φ v w f ∘ e) := by
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.max_det_norm
  congr 1
  funext f
  unfold conditional_row_map
  split_ifs <;> rfl

private theorem valuation_sum_product_distributes {K : Type} [Field K] (z : valuation_data_diophantine_approximation_framework_2 K ℚ) {n : ℕ}
    (a p q p' q' : Fin n → K) (ha : ∀ k, a k ∈ z.A) (hp : ∀ k, p k ∈ z.A) (hq : ∀ k, q k ∈ z.A)
    (hp' : ∀ k, p' k ∈ z.A)
    (hq' : ∀ k, q' k ∈ z.A) :
    z.val (∑ k, a k * (p k * q k - p' k * q' k)) =
      ∑ k, z.val (a k) * (z.val (p k) * z.val (q k) - z.val (p' k) * z.val (q' k)) := by
  have hm : ∀ k, p k * q k ∈ z.A := fun k => z.A.mul_mem (hp k) (hq k)
  have hm' : ∀ k, p' k * q' k ∈ z.A := fun k => z.A.mul_mem (hp' k) (hq' k)
  rw [val_sum_on_A z _ _ fun k _ => z.A.mul_mem (ha k) (z.A.sub_mem (hm k) (hm' k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (ha k) (z.A.sub_mem (hm k) (hm' k)), val_subtraction z (hm k) (hm' k),
    valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hp k) (hq k), valuation_preserves_multiplication_valuation_ring_hom_and_derivations z (hp' k) (hq' k)]

end height_bound_specialization

theorem prop_lift_preservation_e_nullstellensatz_lift_framework_3 : weight_valuation_wronskian := by
  intro option_eval_helper approx_main_derivation bracket G G' hGG' f_is_additive values bounded_length_list_set prop_lift_pres_b triple_from_pair h_cone_bound X E Φ g n r c
    f₀ γ₀ b t Λ J h_val_compat_2 hΦ hb hn hsize height_of_finite_family_nonneg hinv existence_of_differentiable_determinant_function hlast delta_bound_hypothesis det_bound_divisibility hloc
  classical
  have hG : good_function_structure_probabilistic_independence_bounds G := hGG'.1
  obtain ⟨intertwining_structured_decomposition_partition_3, hnon, -⟩ := option_eval_helper
  have log_height_upper_bound_height_bounds_and_monotonicity : X.size_bound_class g := h_val_compat_2.1
  have fin_prod_embedding : ∀ k, k ≤ 98 → G (G^[k] g) ≤ G' g := fun k hk =>
    hGG'.le (i := k + 1) (by rw [Function.iterate_succ_apply']) (by omega)
  have mem : ∀ k, k ≤ 98 → ∀ x, bounded_dependence_with_constant (G^[k] g) X.y x → x ∈ X.z.A := fun k hk x hx =>
    h_val_compat_2.2.2.2 x (approximation_monotone_in_degree_approximation_ring_operations ((hG.lower_tail_sup _).le.trans (fin_prod_embedding k hk)) hx)
  have nz : ∀ k, k ≤ 98 → ∀ x, bounded_dependence_with_constant (G^[k] g) X.y x → x ≠ 0 → X.z.val x ≠ 0 :=
    fun k hk x hx hx0 =>
      ((values X (G^[k] g) J).2 (mono_exponent_x X (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg k g) (fin_prod_embedding k hk) h_val_compat_2) x hx).1 hx0
  have hR : X.valuation_compatibility_state_machine_expansion g (G g) J := mono_exponent_x X le_rfl (fin_prod_embedding 0 (by norm_num)) h_val_compat_2
  have hD := bounded_length_list_set X g _ b log_height_upper_bound_height_bounds_and_monotonicity hb
  have hcard : r + c + 1 ≤ g := by
    have h1 := hD.1
    have h2 := log_height_upper_bound_height_bounds_and_monotonicity.card_le
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit] at h1
    omega
  have w_corollary_bound : ∀ z x, bounded_dependence_with_constant g X.y x → bounded_dependence_with_constant (G g) X.y (b z x) := hD.2.1
  have h_bounded_dep_7 : ∀ f ∈ Φ, bounded_dependence_with_constant g X.y f := hΦ.1.2
  have hq : ∀ z f, f ∈ Φ → b z f / f ∈ X.z.A := fun z f hf =>
    (valuation_map_div X.z X.isLocal (mem 1 (by norm_num) _ (w_corollary_bound z f (h_bounded_dep_7 f hf)))
      (mem 0 (by norm_num) _ (h_bounded_dep_7 f hf)) (nz 0 (by norm_num) _ (h_bounded_dep_7 f hf) (hΦ.2.1 f hf))).1
  have hb₁ : X.vertical_independent g fun x : Fin r ⊕ Fin c => b (.inl x) := derivation_family_reindex_injective X hb Sum.inl_injective
  have hu : X.vertical_independent g fun a : Fin r => b (.inl (.inl a)) :=
    derivation_family_reindex_injective X hb (Sum.inl_injective.comp Sum.inl_injective)
  have mf_from_group_finset := prop_lift_pres_b X E Φ g _ b J hR hΦ hb
  have V₁ := prop_lift_pres_b X E Φ g _ (fun x : Fin r ⊕ Fin c => b (.inl x)) J hR hΦ hb₁
  have V₀ := prop_lift_pres_b X E Φ g _ (fun a : Fin r => b (.inl (.inl a))) J hR hΦ hu
  set N₁ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
    Fintype.card (Fin n)) : ℕ) : ℝ) with hN₁
  set N₂ : ℝ := ((G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
    Fintype.card (Fin n ⊕ Fin n)) : ℕ) : ℝ) with hN₂
  have hy₁ : t * X.z.val (log_deriv_pairing f₀ γ₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero height_of_finite_family_nonneg (nz 8 (by norm_num) _ (derivation_expression_integral_at_level_eight hG f_is_additive X log_height_upper_bound_height_bounds_and_monotonicity hn _ f₀ γ₀
      (fun i => (hsize i).1) (fun i => (hsize i).2) fun i => w_corollary_bound _ _ (hsize i).1) hlast)
  set M : Matrix (Fin c) (Fin c) X.K :=
    Matrix.of fun a a' => log_deriv_pairing f₀ γ₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆ with matrix_def_proof
  have h_w : ∀ a a', bounded_dependence_with_constant (G^[10] g) X.y (M a a') := by
    intro a a'
    rw [matrix_def_proof, Matrix.of_apply, bracket _ _ f₀ γ₀ _ _ (existence_of_differentiable_determinant_function (.inr a)) (existence_of_differentiable_determinant_function (.inr a'))]
    exact iterated_derivation_height_bound_nullstellensatz_lift_framework hG f_is_additive X log_height_upper_bound_height_bounds_and_monotonicity hn _ _ f₀ γ₀ (fun i => (hsize i).1)
      (fun i => ⟨w_corollary_bound _ _ (hsize i).1, w_corollary_bound _ _ (hsize i).2⟩)
      (fun i => ⟨w_corollary_bound _ _ (hsize i).1, w_corollary_bound _ _ (hsize i).2⟩)
  have hMdet : bounded_dependence_with_constant (G^[11] g) X.y M.det := by
    have := (f_is_additive.2.1 (mk_indep_data X log_height_upper_bound_height_bounds_and_monotonicity) (G^[10] g) (Fin c)).2 M
      (by simpa using (show c ≤ g by omega).trans (hG.iterate_upper_bound_transitivity_iterate_growth_and_height_nonneg 10 g)) h_w
    rwa [← Function.iterate_succ_apply' G 10 g] at this
  have mapped_poly_eq : X.z.val M.det = (M.map X.z.val).det :=
    val_map_det X.z M fun a a' => mem 10 (by norm_num) _ (h_w a a')
  have hy₂ : t ^ c * (M.map X.z.val).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ height_of_finite_family_nonneg) (mapped_poly_eq ▸ nz 11 (by norm_num) _ hMdet det_bound_divisibility)
  have jet_extension_local : ∀ w, ∃ f γ : Fin n → X.K, (∀ x, log_deriv_pairing f γ (b x) = log_deriv_pairing f₀ γ₀ (b x)) ∧
      (∀ k l, (γ k / γ l = 0 ∨ γ k / γ l ∈ Φ) ∧ (1 + γ k / γ l = 0 ∨ 1 + γ k / γ l ∈ Φ)) ∧
      (∀ k, f k ∈ Φ ∧ X.valid_row_add_condition E w (f k) ∧ γ k ∈ X.z.A) ∧ ∃ l, γ l ≠ 0 ∧ X.z.val (γ l) ≠ 0 ∧
        t * X.z.val (γ l) ≠ 0 ∧ choose_witness w (t * X.z.val (γ l)) ≤ bound (-Λ) w ∧
        ∀ k, choose_witness w (t * X.z.val (γ k)) ≤ choose_witness w (t * X.z.val (γ l)) := by
    intro w
    obtain ⟨f, γ, h_sum_le_tower, log_height_rational_bound, h_submodule_pow_le⟩ := hloc w
    obtain ⟨k₀, hk₀⟩ : ∃ k, γ k ≠ 0 := by
      by_contra hcon
      push Not at hcon
      apply hlast
      rw [← h_sum_le_tower]
      simp [log_deriv_pairing, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun k => choose_witness w (t * X.z.val (γ k)))
      ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, choose_witness w (t * X.z.val (γ k)) ≤ choose_witness w (t * X.z.val (γ l)) := fun k =>
      hl k (Finset.mem_univ _)
    have hρ : t * X.z.val (γ l) ≠ 0 := by
      intro h0
      have h := hle k₀
      rw [h0, map_zero] at h
      exact mul_ne_zero height_of_finite_family_nonneg (nz 0 (by norm_num) _ (h_submodule_pow_le k₀).2.2.1 hk₀)
        ((choose_witness w).eq_zero.1 (le_antisymm h ((choose_witness w).nonneg _)))
    have gamma_locally_integrable : γ l ≠ 0 := fun h0 => hρ (by rw [h0, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, mul_zero])
    exact ⟨f, γ, h_sum_le_tower, log_height_rational_bound, fun k => ⟨(h_submodule_pow_le k).1, (h_submodule_pow_le k).2.1, mem 0 (by norm_num) _ (h_submodule_pow_le k).2.2.1⟩,
      l, gamma_locally_integrable, nz 0 (by norm_num) _ (h_submodule_pow_le l).2.2.1 gamma_locally_integrable, hρ, by rw [intertwining_structured_decomposition_partition_3]; exact (h_submodule_pow_le l).2.2.2, hle⟩
  have matrix_extension_degree_bound : ∀ w, weighted_norm_adelic_transcendence_setup w (t * X.z.val (log_deriv_pairing f₀ γ₀ (b (.inr ())))) *
      X.max_det_norm E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ≤
        defect_quantity (choose_witness w) N₁ * bound (-Λ) w ^ 1 * X.max_det_norm E Φ b w := by
    intro w
    obtain ⟨f, γ, h_sum_le_tower, -, h_submodule_pow_le, l, -, -, hρ, rho_le_iterate, hle⟩ := jet_extension_local w
    have hsum : ∀ z, ∑ k, t * X.z.val (γ k) * conditional_row_map X E Φ b w ⟨f k, (h_submodule_pow_le k).1⟩ z =
        t * X.z.val (log_deriv_pairing f₀ γ₀ (b z)) := by
      intro z
      rw [← h_sum_le_tower z, log_deriv_pairing, val_sum_on_A X.z _ _ fun k _ => X.z.A.mul_mem (h_submodule_pow_le k).2.2 (hq z _ (h_submodule_pow_le k).1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [conditional_row_eq_val_div X (h_submodule_pow_le k).1 (h_submodule_pow_le k).2.1,
        valuation_preserves_multiplication_valuation_ring_hom_and_derivations X.z (h_submodule_pow_le k).2.2 (hq z _ (h_submodule_pow_le k).1)]
      ring
    have h := bounded_determinant_inequality (choose_witness w) N₁
      (fun A c' l' => triple_from_pair Φ (Fin r ⊕ Fin c) Unit (Fin n) ℚ (choose_witness w) A c' l')
      (conditional_row_map X E Φ b w) (fun k => t * X.z.val (γ k)) (fun k => ⟨f k, (h_submodule_pow_le k).1⟩) _ _
      (mf_from_group_finset.1 w).1 hρ hle rho_le_iterate (fun a => (hsum (.inl a)).trans (by rw [existence_of_differentiable_determinant_function a, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, mul_zero]))
    rw [hsum (.inr ())] at h
    have e₁ : X.max_det_norm E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w =
        max_det_abs (choose_witness w) (fun α => conditional_row_map X E Φ b w α ∘ Sum.inl) :=
      row_map_composition_identity X E Φ b Sum.inl w
    rw [pow_one, ← intertwining_structured_decomposition_partition_3, e₁]
    exact h
  have h_weighted_norm_adelic : ∀ w, weighted_norm_adelic_transcendence_setup w (t ^ c * (M.map X.z.val).det) *
      X.max_det_norm E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2 ≤
        defect_quantity (choose_witness w) N₂ * bound (-Λ) w ^ c *
          X.max_det_norm E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2 := by
    intro w
    obtain ⟨f, γ, h_sum_le_tower, log_height_rational_bound, h_submodule_pow_le, l, gamma_locally_integrable, v_eval_ratio_eq, hρ, rho_le_iterate, hle⟩ := jet_extension_local w
    have rho_pos : 0 < choose_witness w (t * X.z.val (γ l)) := (choose_witness w).pos hρ
    set R := conditional_row_map X E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w with r_def
    have valuation_fixes_rat : ∀ k, γ k / γ l ∈ X.z.A ∧ X.z.val (γ k / γ l) = X.z.val (γ k) / X.z.val (γ l) :=
      fun k => valuation_map_div X.z X.isLocal (h_submodule_pow_le k).2.2 (h_submodule_pow_le l).2.2 v_eval_ratio_eq
    have val_additivity : ∀ k, 1 + γ k / γ l ∈ X.z.A ∧ X.z.val (1 + γ k / γ l) = 1 + X.z.val (γ k / γ l) :=
      fun k => ⟨X.z.A.add_mem X.z.A.one_mem (valuation_fixes_rat k).1,
        by rw [add_preserves_val X.z X.z.A.one_mem (valuation_fixes_rat k).1, valuation_maps_one_to_one_valuation_ring_hom_and_derivations]⟩
    have norm_inv_two_complex_le_one : ∀ k, ¬ X.valid_row_add_condition E w (γ k / γ l) → (∃ q, w = some q) ∧ 1 + γ k / γ l ∈ Φ ∧
        X.valid_row_add_condition E w (1 + γ k / γ l) ∧ 1 + γ k / γ l ≠ 0 := by
      intro k hna
      simp only [filtration_data_structure_submodule_filtration_floor_decomposition.valid_row_add_condition, not_forall] at hna
      obtain ⟨q, hwq, -, hne1⟩ := hna
      subst hwq
      have e : t * X.z.val (γ k) = t * X.z.val (γ l) * X.z.val (γ k / γ l) := by
        rw [(valuation_fixes_rat k).2]; field_simp
      have hg1 : choose_witness (some q) (X.z.val (γ k / γ l)) ≤ 1 := by
        have h := hle k
        rw [e, map_mul] at h
        exact (mul_le_iff_le_one_right rho_pos).1 h
      have hlt : choose_witness (some q) (X.z.val (γ k / γ l)) < 1 :=
        lt_of_le_of_ne hg1 (by rw [intertwining_structured_decomposition_partition_3]; exact hne1)
      have h1 : choose_witness (some q) (X.z.val (1 + γ k / γ l)) = 1 := by
        rw [(val_additivity k).2]; exact nonarchimedean_one_plus_x_witt_vector_bound (hnon q) hlt
      have h_measure_bound : 1 + γ k / γ l ≠ 0 := by
        intro h0; rw [h0, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, map_zero] at h1; exact zero_ne_one h1
      refine ⟨⟨q, rfl⟩, ((log_height_rational_bound k l).2.resolve_left h_measure_bound), ?_, h_measure_bound⟩
      intro q' hq' _
      cases hq'
      rw [← intertwining_structured_decomposition_partition_3]; exact h1
    obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
        if γ k / γ l = 0 then 0 else if X.valid_row_add_condition E w (γ k / γ l) then 1 else 2 := ⟨_, rfl⟩
    have p_j_eq_two_false : ∀ k, (χ k = 0 ∧ γ k / γ l = 0) ∨
        (χ k = 1 ∧ γ k / γ l ≠ 0 ∧ X.valid_row_add_condition E w (γ k / γ l)) ∨
        (χ k = 2 ∧ γ k / γ l ≠ 0 ∧ ¬ X.valid_row_add_condition E w (γ k / γ l)) := by
      intro k; subst hχ
      by_cases h0 : γ k / γ l = 0
      · exact Or.inl ⟨by simp [h0], h0⟩
      · by_cases h1 : X.valid_row_add_condition E w (γ k / γ l)
        · exact Or.inr (Or.inl ⟨by simp [h0, h1], h0, h1⟩)
        · exact Or.inr (Or.inr ⟨by simp [h0, h1], h0, h1⟩)
    have ex := fun k => select_functions_case_analysis f (fun k => γ k / γ l) χ k
    set e := select_g_by_chi (fun k => γ k / γ l) χ with euler_eval_def
    set φ := select_fg_by_chi f (fun k => γ k / γ l) χ with phi_def
    have h0 : ∀ k, χ k = 0 → γ k / γ l = 0 := fun k h => by
      rcases p_j_eq_two_false k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
      · exact absurd (h.symm.trans h') (by decide)
    have h1 : ∀ k, χ k = 1 → γ k / γ l ≠ 0 := fun k h => by
      rcases p_j_eq_two_false k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
      · exact absurd (h.symm.trans h') (by decide)
      · exact hg
      · exact absurd (h.symm.trans h') (by decide)
    have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + γ k / γ l ≠ 0 := fun k c0 c1 => by
      rcases p_j_eq_two_false k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, -, hna⟩
      · exact absurd h' c0
      · exact absurd h' c1
      · exact (norm_inv_two_complex_le_one k hna).2.2.2
    have hφ' : ∀ k, φ k ∈ Φ ∧ X.valid_row_add_condition E w (φ k) := by
      intro k
      rcases p_j_eq_two_false k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).2]; exact ⟨(h_submodule_pow_le k).1, (h_submodule_pow_le k).2.1⟩
      · rw [((ex k).2.1 h).2]; exact ⟨(log_height_rational_bound k l).1.resolve_left hg, ha⟩
      · rw [((ex k).2.2 h).2]; exact ⟨(norm_inv_two_complex_le_one k hna).2.1, (norm_inv_two_complex_le_one k hna).2.2.1⟩
    have h_result_7 : ∀ k, e k ∈ X.z.A := by
      intro k
      rcases p_j_eq_two_false k with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rw [((ex k).1 h).1]; exact X.z.A.zero_mem
      · rw [((ex k).2.1 h).1]; exact (valuation_fixes_rat k).1
      · rw [((ex k).2.2 h).1]; exact (val_additivity k).1
    have h_succ_le_pow_two : ∀ k, γ l * e k ∈ X.z.A := fun k => X.z.A.mul_mem (h_submodule_pow_le l).2.2 (h_result_7 k)
    have h_extend_scalars : ∀ k, choose_witness w (t * X.z.val (γ l * e k)) ≤ choose_witness w (t * X.z.val (γ l)) := by
      intro k
      rcases p_j_eq_two_false k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, -, hna⟩
      · rw [((ex k).1 h).1, mul_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, mul_zero, map_zero]; exact rho_pos.le
      · rw [((ex k).2.1 h).1, mul_div_cancel₀ _ gamma_locally_integrable]; exact hle k
      · obtain ⟨⟨q, hq'⟩, -⟩ := norm_inv_two_complex_le_one k hna
        rw [((ex k).2.2 h).1, mul_add, mul_one, mul_div_cancel₀ _ gamma_locally_integrable,
          add_preserves_val X.z (h_submodule_pow_le l).2.2 (h_submodule_pow_le k).2.2, mul_add]
        subst hq'
        exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
    have he : ∀ k (D : Derivation ℚ X.K X.K), D (γ k / γ l) = e k * (D (φ k) / φ k) := fun k D =>
      derivation_ratio_identity_witt_vector_bound f (fun k => γ k / γ l) χ k (h0 k) (h1 k) (h2 k) D
    have hmem : ∀ x y : Fin r ⊕ Fin c,
        ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
      hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
    have log_deriv_zero : ∀ x, log_deriv_pairing f γ (b (.inl x)) = 0 := fun x => (h_sum_le_tower _).trans (existence_of_differentiable_determinant_function x)
    have h_mem_span : ∀ k x, R ⟨f k, (h_submodule_pow_le k).1⟩ x = X.z.val (b (.inl x) (f k) / f k) := fun k x =>
      conditional_row_eq_val_div X (h_submodule_pow_le k).1 (h_submodule_pow_le k).2.1 x
    have aeval_mem : ∀ k x, R ⟨φ k, (hφ' k).1⟩ x = X.z.val (b (.inl x) (φ k) / φ k) := fun k x =>
      conditional_row_eq_val_div X (hφ' k).1 (hφ' k).2 x
    have hB : ∀ x y : Fin r ⊕ Fin c,
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (h_submodule_pow_le k).1⟩ x * R ⟨φ k, (hφ' k).1⟩ y -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ x * R ⟨f k, (h_submodule_pow_le k).1⟩ y) =
        t * X.z.val (log_deriv_pairing f₀ γ₀ ⁅b (.inl x), b (.inl y)⁆) := by
      intro x y
      rw [← witt_vector_span_extension h_sum_le_tower (hmem x y),
        witt_vector_lie_bracket_formula bracket f γ e φ gamma_locally_integrable he _ _ (log_deriv_zero x) (log_deriv_zero y),
        valuation_sum_product_distributes X.z _ _ _ _ _ h_succ_le_pow_two (fun k => hq _ _ (h_submodule_pow_le k).1) (fun k => hq _ _ (hφ' k).1)
          (fun k => hq _ _ (hφ' k).1) (fun k => hq _ _ (h_submodule_pow_le k).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [h_mem_span, h_mem_span, aeval_mem, aeval_mem]
      ring
    have h := antisymmetric_determinant_bound (choose_witness w) N₂
      (fun A c' l' r' => h_cone_bound Φ (Fin r) (Fin c) (Fin n ⊕ Fin n) ℚ (choose_witness w) A c' l' r')
      R (fun k => t * X.z.val (γ l * e k)) (fun k => ⟨f k, (h_submodule_pow_le k).1⟩) (fun k => ⟨φ k, (hφ' k).1⟩)
      _ _ (V₁.1 w).1 hρ h_extend_scalars rho_le_iterate
      (fun a x => ⟨(hB (.inl a) x).trans (by rw [delta_bound_hypothesis a x, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, mul_zero]),
        (hB x (.inl a)).trans
          (by rw [← lie_skew, witt_vector_neg_derivation, delta_bound_hypothesis a x, neg_zero, valuation_maps_zero_to_zero_valuation_ring_hom_and_derivations, mul_zero])⟩)
    have h_matrix_def_2 : (Matrix.of fun a a' : Fin c =>
        ∑ k, (t * X.z.val (γ l * e k) * R ⟨f k, (h_submodule_pow_le k).1⟩ (.inr a) * R ⟨φ k, (hφ' k).1⟩ (.inr a') -
          t * X.z.val (γ l * e k) * R ⟨φ k, (hφ' k).1⟩ (.inr a) * R ⟨f k, (h_submodule_pow_le k).1⟩ (.inr a'))) =
        t • M.map X.z.val := by
      ext a a'
      rw [Matrix.of_apply, hB (.inr a) (.inr a')]
      rfl
    rw [h_matrix_def_2, Matrix.det_smul, Fintype.card_fin] at h
    have e₀ : X.max_det_norm E Φ (fun a : Fin r => b (.inl (.inl a))) w =
        max_det_abs (choose_witness w) (fun α => R α ∘ Sum.inl) :=
      row_map_composition_identity X E Φ (fun x => b (.inl x)) Sum.inl w
    rw [← intertwining_structured_decomposition_partition_3, e₀]
    exact h
  have lin := approx_main_derivation (fun w => X.max_det_norm E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w)
    (fun w => X.max_det_norm E Φ b w) (-Λ) N₁ 1 _ hy₁ V₁.2.1 mf_from_group_finset.2.1
    fun w => ⟨(V₁.1 w).1, (mf_from_group_finset.1 w).1, matrix_extension_degree_bound w⟩
  have bilinear_deriv_lift := approx_main_derivation (fun w => X.max_det_norm E Φ (fun a : Fin r => b (.inl (.inl a))) w ^ 2)
    (fun w => X.max_det_norm E Φ (fun x : Fin r ⊕ Fin c => b (.inl x)) w ^ 2) (-Λ) N₂ c _ hy₂
    (V₀.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    (V₁.2.1.subset fun w hw =>
      right_ne_zero_of_mul (by rwa [Function.mem_support, Real.log_pow] at hw))
    fun w => ⟨pow_pos (V₀.1 w).1 2, pow_pos (V₁.1 w).1 2, h_weighted_norm_adelic w⟩
  simp only [Real.log_pow] at bilinear_deriv_lift
  rw [← mul_finsum, ← mul_finsum] at bilinear_deriv_lift
  have h4 : 4 * g ≤ G^[2] g := by
    have h1 : g + g ≤ G^[1] g := hG.c_plus_8_le_C (i := 0) le_rfl le_rfl
    have h2 : g + g + (g + g) ≤ G^[2] g := hG.c_plus_8_le_C (i := 1) h1 h1
    omega
  have forall_degree_cond : Fintype.card Φ ≤ g := by rw [Fintype.card_coe]; exact hΦ.1.1
  have hN : 2 * N₁ + N₂ ≤ G' g := by
    have a₁ : G (Fintype.card Φ + Fintype.card (Fin r ⊕ Fin c) + Fintype.card Unit +
        Fintype.card (Fin n)) ≤ G^[3] g := hG.iterate_bound_apply_g (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]; omega)
    have a₂ : G (Fintype.card Φ + Fintype.card (Fin r) + Fintype.card (Fin c) +
        Fintype.card (Fin n ⊕ Fin n)) ≤ G^[3] g := hG.iterate_bound_apply_g (i := 2)
      (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
    have s₁ := hG.c_plus_8_le_C a₁ a₁
    have s₂ := hG.c_plus_8_le_C (i := 4) s₁ (hG.up a₂ (by norm_num))
    have := hGG'.le s₂ (by norm_num)
    rw [hN₁, hN₂]
    exact_mod_cast (show 2 * _ + _ ≤ G' g by omega)
  unfold filtration_data_structure_submodule_filtration_floor_decomposition.atom_2
  push_cast at lin bilinear_deriv_lift
  linarith

end bounded_height_framework.V.height_bound_framework_2.modular_forms_eisenstein_galois
