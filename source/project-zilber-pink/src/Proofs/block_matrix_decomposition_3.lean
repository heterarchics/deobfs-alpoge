import Proofs.partial_coroot_ordering
import Proofs.pigeonhole_stabilized_subgroup

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.J
open Matrix Complex Filter Topology almost_complex_lattice_automorphic almost_complex_lattice_automorphic.N almost_complex_lattice_automorphic.N.matrix_regularity_and_sqrt almost_complex_lattice_automorphic.transfer_structure_congruence.subspace_data_structure augmented_filter_structure automorphic_transfer_framework.N Metric MvPolynomial
open matrix_quadratic_form_bounds (triplet_structure valid_params_probabilistic_independence_bounds is_algebraically_dependent)
open theta_series_lie_algebra (combine_integrals box_add_rearrangement)
open almost_complex_lattice_automorphic.N.analytic_path_existence (scaled_y0 eq_scaled_up)
variable {g r M : ℕ} {B : augmented_filter_structure g} {α α' β : Type}

def bound_iterated (T : triplet_structure (g + g + (r + r))) : triplet_structure (g + r) := T.submatrix (box_add_rearrangement g r g r ∘ .inl) (box_add_rearrangement g r g r ∘ .inl)
def k_leq_R_bound (T : triplet_structure (g + g + (r + r))) : triplet_structure (g + r) := T.submatrix (box_add_rearrangement g r g r ∘ .inr) (box_add_rearrangement g r g r ∘ .inr)
theorem block_extract_top_left_is_left_inverse (s T : triplet_structure (g + r)) : bound_iterated (combine_integrals s T) = s := by ext i j; simp [combine_integrals, bound_iterated]
theorem block_extract_bottom_right_is_left_inverse (s T : triplet_structure (g + r)) : k_leq_R_bound (combine_integrals s T) = T := by ext i j; simp [combine_integrals, k_leq_R_bound]
def block_diagonal_linear_map_integrality_and_diophantine_approximation : (triplet_structure (g + r) × triplet_structure (g + r)) →ₗ[ℂ] triplet_structure (g + g + (r + r)) where
  toFun p := combine_integrals p.1 p.2
  map_add' p q := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (box_add_rearrangement g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (box_add_rearrangement g r g r).surjective j <;> simp [combine_integrals]
  map_smul' c p := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (box_add_rearrangement g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (box_add_rearrangement g r g r).surjective j <;> simp [combine_integrals]
open Classical in
def block_matrix_function_evaluation (θ : triplet_structure (g + r) → α → ℂ) (T : triplet_structure (g + g + (r + r))) (o : Option (α × α)) : ℂ :=
  o.elim (if T = combine_integrals (bound_iterated T) (k_leq_R_bound T) then 0 else 1) fun i => θ (bound_iterated T) i.1 * θ (k_leq_R_bound T) i.2
theorem block_matrix_preserves_property_integrality_and_diophantine_approximation {θ : triplet_structure (g + r) → α → ℂ} {𝔊 h_matrix_set} (h : bounded_by_rho θ 𝔊) (h' : bounded_by_rho θ h_matrix_set) : bounded_by_rho (block_matrix_function_evaluation θ) {T | ∃ s ∈ 𝔊, ∃ p ∈ h_matrix_set, T = combine_integrals s p} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, Λ', A', c_prime, h_set_3, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, block_diagonal_linear_map_integrality_and_diophantine_approximation ∘ₗ (Λ ∘ₗ f).prod (Λ' ∘ₗ f'), sum_elim_linear_map_subalgebra_preservation_and_linear_maps (A ∘ₗ f) (A' ∘ₗ f'), Sum.elim c₀ c_prime,
    {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_set_3}, max c c', fun q o => o.elim 0 fun i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨⟨fun ζ z i j => ?_, fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun ζ => (IsSymm.fromBlocks (h.witt_trunc_lift _) transpose_zero (h'.witt_trunc_lift _)).submatrix _, fun ζ u ζ' v e => ?_, fun ζ m => ?_, fun ζ => ?_,
      fun q m o => o.rec (zero_mem _) fun i => mul_mem (closure_preserved_under_composition _ h.analytic (fun _ m => m.1) q m i.1) (closure_preserved_under_composition _ h'.analytic (fun _ m => m.2) q m i.2)⟩,
    ?_⟩
  · have u := h.int.1 (f ζ) fun _ => z _
    have v := h'.int.1 (f' ζ) fun _ => z _
    change combine_integrals (Λ (f ζ)) (Λ' (f' ζ)) i j ∈ _
    obtain ⟨i | i, rfl⟩ := (box_add_rearrangement g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (box_add_rearrangement g r g r).surjective j <;>
      simp only [combine_integrals, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [u i j, zero_mem _, zero_mem _, v i j]
  · obtain ⟨e1, e2⟩ := block_diag_injective_block_matrix_bilinear e
    exact funext (Fin.addCases (congrFun (h.inj (funext fun k => congrFun u (.inl k)) (funext fun k => congrFun v (.inl k)) e1))
      (congrFun (h'.inj (funext fun k => congrFun u (.inr k)) (funext fun k => congrFun v (.inr k)) e2)))
  · obtain ⟨u1, double_submodule_via_product⟩ := h.box _ m.1
    obtain ⟨v1, v2⟩ := h'.box _ m.2
    exact ⟨funext (Sum.rec (congrFun u1) (congrFun v1)), Fin.addCases (fun j => ⟨(double_submodule_via_product j).1, (double_submodule_via_product j).2.trans (le_max_left _ _)⟩)
      fun j => ⟨(v2 j).1, (v2 j).2.trans (le_max_right _ _)⟩⟩
  · obtain ⟨u, u0, u1⟩ := h.par (f ζ)
    obtain ⟨v, v0, v1⟩ := h'.par (f' ζ)
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun o => ?_⟩
    change block_matrix_function_evaluation θ (combine_integrals (Λ (f ζ)) (Λ' (f' ζ))) o = _
    rw [block_matrix_function_evaluation, block_extract_top_left_is_left_inverse, block_extract_bottom_right_is_left_inverse, if_pos rfl, u1, v1]
    exact o.rec (mul_zero _).symm fun i => mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, congrArg₂ combine_integrals (congrArg Λ e1) (congrArg Λ' e2)⟩
section
variable {D D' E : data_bundle_almost_complex_lattice_automorphic} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (q : transfer_structure_congruence.is_product_embedding e)
include q
theorem tensor_product_decomposition_integrality_and_diophantine_approximation {a b x y x' y'} (u : is_fixed_point_condition E (make_tuple ℂ e (a, b)) (vec_concat e x x') (vec_concat e y y')) : is_fixed_point_condition D a x y ∧ is_fixed_point_condition D' b x' y' := by
  have v := u.2
  rw [real_valuation_commutes_with_pair_map q, block_diag_conj, block_diag_conj, block_diag_mul_vec, sum_embedding_sub, block_diag_mul_vec, sum_embedding_injective] at v
  exact ⟨⟨((product_domain_iff q _ _).1 u.1).1, v.1⟩, ((product_domain_iff q _ _).1 u.1).2, v.2⟩
theorem tensor_product_preserves_property (property_N : N.structural_axioms) {θ : vec_2 D.n ℝ → α → ℂ} {θ' : vec_2 D'.n ℝ → α' → ℂ} {𝔊 h_matrix_set} (h : direct_sum_decomposition θ 𝔊) (h' : direct_sum_decomposition θ' h_matrix_set) :
    direct_sum_decomposition (transfer_structure_congruence.slice_by_index e θ θ') {y | ∃ a ∈ 𝔊, ∃ b ∈ h_matrix_set, y = vec_concat e a b} := by
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₁, G', Z', A', h_set_3, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  obtain ⟨b, index_three, bound_iterated, k_leq_R_bound⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b := ⟨max 0 (max c c'), by simp, by simp, by simp⟩
  have m0 := (product_domain_iff q _ _).2 ⟨h.mem, h'.mem⟩
  have t := fun ζ m ζ' m' => pair_preserves_subalgebra_preservation_and_linear_maps_3 q (h.box ζ m).2.2.2 (h'.box ζ' m').2.2.2
  have perm_cond_apply := fun ζ m ζ' m' => eq_scaled_up property_N m0 (pair_preserves_subalgebra_preservation_and_linear_maps_2 q (h.aut _) (h'.aut _)) (t ζ m ζ' m')
  refine ⟨K + K', κ ⊕ κ', inferInstance, vec_concat e x₀ x₁, fun ζ => make_tuple ℂ e (G (f ζ), G' (f' ζ)), matrix_sum_linear_map ℂ e ∘ₗ (Z ∘ₗ f).prod (Z' ∘ₗ f'),
    sum_elim_linear_map_subalgebra_preservation_and_linear_maps (A ∘ₗ f) (A' ∘ₗ f'), {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ h_set_3}, b, fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨m0, ⟨fun ζ z => pred_sum_equiv_iff (P := (· ∈ (⊥ : Subring ℂ))) (h.int.1 _ fun _ => z _) (h'.int.1 _ fun _ => z _),
      fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun _ _ ζ p => pair_preserves_subalgebra_membership (h.pm _ _ _ fun _ => p _) (h'.pm _ _ _ fun _ => p _), fun ζ => pair_preserves_subalgebra_preservation_and_linear_maps_2 q (h.aut _) (h'.aut _),
      fun ζ t e => ?_, fun ζ m => ?_, fun p m => ?_, fun q m i => mul_mem (closure_preserved_under_composition _ h.analytic (fun _ m => m.1) q m i.1)
        (closure_preserved_under_composition _ h'.analytic (fun _ m => m.2) q m i.2)⟩, ?_⟩
  · change _ = E.e2 (vec_concat _ (Z (f t)) (Z' (f' t))) * _
    rw [product_map_commutes_with_e2 q, ← map_mul, Prod.mk_mul_mk, ← h.add _ _ (funext fun k => congrFun e (.inl k)),
      ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add]
  · obtain ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, -⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2
    rw [perm_cond_apply _ m.1 _ m.2]
    refine ⟨Fin.addCases (fun j => ⟨(u1 j).1, (u1 j).2.trans bound_iterated⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans k_leq_R_bound⟩,
      Sum.rec (fun k => (double_submodule_via_product k).trans bound_iterated) fun k => (v2 k).trans k_leq_R_bound, ?_, t _ m.1 _ m.2⟩
    change ‖vec_concat e (Z (f ζ)) (Z' (f' ζ)) + (2 * I) • unit_conjugate (vec_concat e _ _)‖ ≤ b
    rw [block_diag_conj, pairing_commutes_with_scalar_mul, block_diag_add_function_class_preservation_and_block_diagonal_maps]
    exact (pi_norm_le_iff_of_nonneg index_three).2 (pred_sum_equiv_iff (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans (triple_product_of_t_minus_one_is_zero.trans bound_iterated))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans k_leq_R_bound))
  · rw [perm_cond_apply _ m.1 _ m.2]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually (h.loc _ m.1),
      f'.continuous_of_finiteDimensional.continuousAt.eventually (h'.loc _ m.2)] with ζ u v
    refine ⟨fun w => funext (Fin.addCases (congrFun (u.1 (tensor_product_decomposition_integrality_and_diophantine_approximation q w).1)) (congrFun (v.1 (tensor_product_decomposition_integrality_and_diophantine_approximation q w).2))), fun y w => ?_⟩
    obtain ⟨y, y', rfl⟩ := sumElimReindex_surjective e y
    obtain ⟨u, u0, u1⟩ := u.2 _ (tensor_product_decomposition_integrality_and_diophantine_approximation q w).1
    obtain ⟨v, v0, v1⟩ := v.2 _ (tensor_product_decomposition_integrality_and_diophantine_approximation q w).2
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩
    rw [transfer_structure_congruence.slice_by_index, sumElimReindex_inl_recovers_x, sumElimReindex_inr_recovers_xprime, u1, v1]
    exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, by simp only [e1, e2]; exact perm_cond_apply _ z _ z'⟩
end

def partition_data (Θ : B.P r → α → ℂ) (β : Type) (δ : ℕ) (ε : ℝ) (𝔊 : Set (B.P r)) : Prop := ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r))
  (l : B.P r → B.L r) (f : β → MvPolynomial α ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, p ∈ 𝔊 ∧ good_sequence_properties (l p) p ∧ spectral_gap_data (l p) N ∧ ∀ k, eval (Θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ shifted_set (l p') p' ∧ ∃ x : ℂ → B.P r, is_good_embedding_p_adic_galois_framework x ∧ x 0 = p ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (Θ (x t)) (f k) = 0) ∧
      ∀ k, compatible_tau_lie k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ shifted_set k p) → is_algebraically_dependent (1 + product_height (k ⊓ l p') p) fun t => to_lex_ordering (x t)
variable {Θ : B.P r → α → ℂ} {δ : ℕ} {ε c : ℝ}
theorem partition_data.diophantine_union {n : Type} [Finite n] {𝔊 : n → Set (B.P r)} (h : ∀ i, partition_data Θ β δ ε (𝔊 i)) {h_matrix_set : Set (B.P r)}
    (hc : ∀ p ∈ h_matrix_set, ∃ i, p ∈ 𝔊 i) : partition_data Θ β δ ε h_matrix_set := by
  have := Fintype.ofFinite n
  choose C hC using h
  refine ⟨∑ i, C i, fun N F l f n1 hf hF hc' => ?_⟩
  obtain ⟨i, F', u, v, w⟩ := theta_series_lie_algebra.N.adic_cover_finite_subcover C (fun i p => p ∈ 𝔊 i) (fun p m => hc p (hF p m).1) hc'
  obtain ⟨p, m, p', m', k⟩ := hC i N F' l f n1 hf (fun p m => ⟨v p m, (hF p (u m)).2⟩) w
  exact ⟨p, u m, p', u m', k⟩
def divisibility_structure (PP : Finset (gl_int B.D.n)) (c : ℝ) (p : B.P r) : Prop := theta_series_lie_algebra.bounded_element_condition c p.1 ∧ ∃ P ∈ PP, B.D.approximable_by_witness P c p.2
variable {B₂ : augmented_filter_structure (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
def pair_element (s p : B.P r) : B₂.P (r + r) := (combine_integrals s.1 p.1, transfer_structure_congruence.probability_x e s.2 p.2)
variable {e} [Fintype α] [Fintype β] (a : main_hypotheses_bundle_automorphic_transfer_framework_3) (b : full_theorem_hypotheses) (l1 : dimension_and_lattice_properties) (choice_q_H_pi_bound : analytic_parametrization_property_automorphic_transfer_framework) (hc : 0 < c) (hε : 0 < ε)
include hc hε
theorem base_modular_form_count_bound (placeholder_lie_algebra_identities_and_trace_bounds_3 : finite_epsilon_approximation_property) (cn : main_counting_bound_statement_automorphic_transfer_framework) {θ : vec_2 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    partition_data (r := r) (slice_by_index (theta_series_lie_algebra.co M) θ) β δ ε {p | divisibility_structure PP c p} := by
  choose c' F u v w using fun P => placeholder_lie_algebra_identities_and_trace_bounds_3 g r B P c hc
  have := fun P => (v P).to_subtype
  exact partition_data.diophantine_union (fun i : Σ P : PP, F P => show partition_data _ _ _ _ {p | approximable_by_witness i.2.1.1 i.2.1.2 (c' i.1) p} from
    cn g r B M δ α β θ 𝒯 _ _ _ ε hM h3 hθ (u _) hε) fun p ⟨m, P, k, m'⟩ => let ⟨q, s, t⟩ := w P p m m'; ⟨⟨⟨P, k⟩, q, s⟩, t⟩
include a b l1 choice_q_H_pi_bound
theorem counting_bound_for_subgroup_set {𝔊} (h : is_special_element_def Θ 𝔊) (P : gl_int B.E.n) : partition_data Θ β δ ε {p ∈ 𝔊 | theta_series_lie_algebra.bounded_element_condition c p.1 ∧ B.E.approximable_by_witness P c (B.shifted_value p)} := by
  obtain ⟨C₁, e, c1, hd⟩ := existence_of_uniform_bound (r := r) a b P hc
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : matrix_quadratic_form_bounds.triplet_structure (g + r)), theta_series_lie_algebra.module_finite_bound U T < m ∧ theta_series_lie_algebra.bilinear_rank U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := nat_le_mul_bound.diophantine_union (fun i : Fin m × Fin m => finsupp_of_tuple (β := β) (δ := δ) a b h
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.1, i.2)) (h_matrix_set := {q | q.1 ∈ 𝔊}) fun q h => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), h, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, minimum_exponential_sum_implies_zero_derivative, rfl, fin24_to_fin4_integer_table, etale_lifting_2, invariant_poly_extension, valuation_growth_bound⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, double_submodule_via_product, triple_product_of_t_minus_one_is_zero, u4⟩ := hF p m
      ⟨u1.1, u4, u1.2.1, double_submodule_via_product, hd N _ p n1 u1.2.1 u1.2.2 double_submodule_via_product triple_product_of_t_minus_one_is_zero⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := analytic_continuation_in_lie_subalgebra a b l1 choice_q_H_pi_bound r1 r2 minimum_exponential_sum_implies_zero_derivative fin24_to_fin4_integer_table etale_lifting_2 invariant_poly_extension fun t m => (valuation_growth_bound t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, minimum_exponential_sum_implies_zero_derivative, rfl,
    fun t m => (valuation_growth_bound t m).1, t2⟩
theorem counting_bound_product_set (placeholder_lie_algebra_identities_and_trace_bounds_3 : finite_epsilon_approximation_property) (placeholder_lie_algebra_identities_and_trace_bounds_2 : approximation_transfer_property_automorphic_transfer_framework) (q : transfer_structure_congruence.is_product_embedding e) {θ : vec_2 B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    partition_data (slice_by_index (block_matrix_function_evaluation (theta_series_lie_algebra.co M)) (transfer_structure_congruence.slice_by_index e θ θ)) β δ ε {z | ∃ s p : B.P r, divisibility_structure PP c s ∧ divisibility_structure PP c p ∧ z = pair_element e s p} := by
  obtain ⟨n, _, 𝔊, g1, g2⟩ := root_system_extension_property (g := g) (r := r) a.G.p_adic_lift_bound a.G.analytic_at_coefficient hM hc
  choose n' i' h_matrix_set eta2_over_eta3_cubed analytic_zeta_polynomial_dependence_result using finite_cover_by_property_sets b.aut b.jet_universe_contains_special_set hM b.slice b.extract_witness_from_existential_bounded_field_degree_framework b.analytic_continuation_bound_instance h3 hθ
  choose 𝒞 s1 s2 using fun P => b.sq_implies B.D P c hc
  choose Q c' q_bracket_bound pm_identity using fun P P' => placeholder_lie_algebra_identities_and_trace_bounds_2 _ _ _ e q P P' c hc
  choose c₂ F u v w using fun P P' => placeholder_lie_algebra_identities_and_trace_bounds_3 _ (r + r) B₂ (Q P P') _ (lt_min hc (q_bracket_bound P P'))
  have := fun P => (s1 P).to_subtype
  have := fun P P' => (v P P').to_subtype
  refine partition_data.diophantine_union (fun i : (n × n) × Σ P : PP × PP, ((Σ a : 𝒞 P.1, n' a) × Σ a : 𝒞 P.2, n' a) × F P.1 P.2 =>
    counting_bound_for_subgroup_set a b l1 choice_q_H_pi_bound (u i.2.1.1 i.2.1.2) hε (min_add_x b.aut b.jet_universe_contains_special_set (block_matrix_preserves_property_integrality_and_diophantine_approximation (g1 i.1.1) (g1 i.1.2))
      (tensor_product_preserves_property q b.aut (eta2_over_eta3_cubed _ i.2.2.1.1.2) (eta2_over_eta3_cubed _ i.2.2.1.2.2)) hc) i.2.2.2.1.1) ?_
  rintro _ ⟨s, p, ⟨m, P, k, t⟩, ⟨m', P', k', t'⟩, rfl⟩
  obtain ⟨⟨i, u1⟩, i₂, double_submodule_via_product⟩ := And.intro (g2 _ m) (g2 _ m')
  obtain ⟨⟨d, triple_product_of_t_minus_one_is_zero, u4⟩, d', h_snd_bound, h_inv_pow6_lower⟩ := And.intro (s2 P _ t) (s2 P' _ t')
  obtain ⟨⟨j, h_u_pow_7_le_one⟩, j', h_pi_vanish⟩ := And.intro (analytic_zeta_polynomial_dependence_result d _ u4) (analytic_zeta_polynomial_dependence_result d' _ h_inv_pow6_lower)
  have m₂ := ((a.l.pair_product_compat g r g r).1 _ _).2.1 c m m'
  obtain ⟨y, χ, y'⟩ := pm_identity P P' _ _ t t'
  have c0 := lt_min hc (q_bracket_bound P P')
  obtain ⟨o, one_le_I_one, one_le_two_pow_nat⟩ := w P P' (pair_element e s p) ⟨m₂.1, (a.G.f.pair_data_approx _).2.1 _ _ _ c0 (min_le_left _ _) m₂.2.1, m₂.2.2⟩
    ⟨y, χ, (a.G.f.sl2_det_approx _ Unit _ _ χ (q_bracket_bound P P') y').1 _ c0 (min_le_right _ _)⟩
  exact ⟨((i, i₂), ⟨(⟨P, k⟩, ⟨P', k'⟩), (⟨⟨d, triple_product_of_t_minus_one_is_zero⟩, j⟩, ⟨⟨d', h_snd_bound⟩, j'⟩), ⟨o, one_le_I_one⟩⟩), ⟨⟨_, u1, _, double_submodule_via_product, rfl⟩, ⟨_, h_u_pow_7_le_one, _, h_pi_vanish, rfl⟩, m₂⟩, one_le_two_pow_nat.1, one_le_two_pow_nat.2.2⟩
end automorphic_transfer_framework.J
