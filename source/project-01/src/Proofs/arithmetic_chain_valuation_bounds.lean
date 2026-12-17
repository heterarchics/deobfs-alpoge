import Proofs.weighted_module_valuation_bounds
import Proofs.witt_reindex_weight

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)


private theorem arithmetic_bound_chain_weight_filtration_arithmetic_bounds_2 {n N t T c A_j_is_valid_bound : ℕ} (hT : 2 ≤ T) (bound_le_t : A_j_is_valid_bound ≤ T)
    (hc : (t + 1) * (4 * (n + 1) * (n * N + 1) * T + n * N + N + 1) ≤ c) :
    2 * ((n * N + 1) * A_j_is_valid_bound + 1) ≤ c ∧ n * A_j_is_valid_bound * N ≤ (n * N + 1) * A_j_is_valid_bound + 1 ∧
    2 * ((n * N + 1) * A_j_is_valid_bound + 1) + n * N * (2 * ((n * N + 1) * A_j_is_valid_bound + 1)) + (n * N + 1) * T ≤ 2 * c ^ 2 ∧
    (n * N + 1) * T + (n * A_j_is_valid_bound + n * (2 * ((n * N + 1) * A_j_is_valid_bound + 1) - 1)) * N ≤ 2 * c ^ 2 ∧
    n * (2 * ((n * N + 1) * A_j_is_valid_bound + 1)) + n * A_j_is_valid_bound ≤ c ∧ (n * N + 1) * T ≤ c ∧ (n * N + 1) * T * t ≤ c := by
  have e1 : n * A_j_is_valid_bound * N = n * N * A_j_is_valid_bound := by ring
  have e2 : (n * A_j_is_valid_bound + n * (2 * ((n * N + 1) * A_j_is_valid_bound + 1) - 1)) * N ≤ n * N * (A_j_is_valid_bound + 2 * ((n * N + 1) * A_j_is_valid_bound + 1)) := by
    generalize 2 * ((n * N + 1) * A_j_is_valid_bound + 1) = x
    have h1 : n * (x - 1) ≤ n * x := Nat.mul_le_mul_left n (Nat.sub_le x 1)
    calc (n * A_j_is_valid_bound + n * (x - 1)) * N ≤ (n * A_j_is_valid_bound + n * x) * N := Nat.mul_le_mul_right _ (by omega)
      _ = n * N * (A_j_is_valid_bound + x) := by ring
  have phi_preserves_sum_condition : 4 * (n + 1) * (n * N + 1) * T = n * (4 * ((n * N + 1) * T)) + 4 * ((n * N + 1) * T) := by ring
  rw [e1]
  rw [phi_preserves_sum_condition] at hc
  refine (fun h => ?_) e2
  clear e2
  generalize n * N = u at hc h ⊢
  have hB : u * A_j_is_valid_bound + A_j_is_valid_bound = (u + 1) * A_j_is_valid_bound := by ring
  have hb : (u + 1) * A_j_is_valid_bound ≤ (u + 1) * T := Nat.mul_le_mul_left _ bound_le_t
  have hX : T ≤ (u + 1) * T := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hu : u + 1 ≤ (u + 1) * T := Nat.le_mul_of_pos_right _ (by omega)
  have hX2 : 2 * (u + 1) ≤ (u + 1) * T := by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hT
  have linear_bound_4 : n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1 ≤ c :=
    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hc
  have hc1 : u + 1 ≤ c := by omega
  have norm_inv_two_complex_le_one : 2 * ((u + 1) * A_j_is_valid_bound + 1) + T ≤ c := by omega
  have hcc : c * c ≤ 2 * c ^ 2 := by rw [sq]; omega
  refine ⟨by omega, by omega, ?_, ?_, ?_, by omega, ?_⟩
  · have : 2 * ((u + 1) * A_j_is_valid_bound + 1) + u * (2 * ((u + 1) * A_j_is_valid_bound + 1)) + (u + 1) * T =
        (u + 1) * (2 * ((u + 1) * A_j_is_valid_bound + 1) + T) := by ring
    rw [this]
    exact (Nat.mul_le_mul hc1 norm_inv_two_complex_le_one).trans hcc
  · have h3 : A_j_is_valid_bound + 2 * ((u + 1) * A_j_is_valid_bound + 1) ≤ c := by omega
    have h4 := Nat.mul_le_mul_left u h3
    have h5 : u * c + c = (u + 1) * c := by ring
    have reduction_coordinate_height_dichotomy := Nat.mul_le_mul_right c hc1
    omega
  · have h3 : 2 * ((u + 1) * A_j_is_valid_bound + 1) + A_j_is_valid_bound ≤ 4 * ((u + 1) * T) := by omega
    have h4 := Nat.mul_le_mul_left n h3
    have h5 : n * (2 * ((u + 1) * A_j_is_valid_bound + 1)) + n * A_j_is_valid_bound = n * (2 * ((u + 1) * A_j_is_valid_bound + 1) + A_j_is_valid_bound) := by ring
    omega
  · have h3 : (u + 1) * T * t ≤ (t + 1) * (n * (4 * ((u + 1) * T)) + 4 * ((u + 1) * T) + u + N + 1) := by
      rw [mul_comm]; exact Nat.mul_le_mul (Nat.le_succ _) (by omega)
    omega

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

open bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem

private def support_constraint (j : ℕ) : Submodule (alg_closure p) D.Field where
  carrier := {y | ∃ Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α, algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ D.degree_bound_gaussian_theta_transformations_2 * y ∧
    D.pullback_hom_alpha Q ∈ (D.iterate_next j ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (D.c ^ 2 : ℕ)}
  add_mem' := by
    rintro y y' ⟨Q, hQ, hl⟩ ⟨Q', hQ', hl'⟩
    exact ⟨Q + Q', by rw [map_add, hQ, hQ', mul_add], by rw [map_add]; exact add_mem hl hl'⟩
  zero_mem' := ⟨0, by simp, by simp⟩
  smul_mem' := by
    rintro r y ⟨Q, hQ, hl⟩
    refine ⟨r • Q, ?_, by rw [map_smul]; exact Submodule.smul_mem _ r hl⟩
    simp only [Algebra.smul_def, map_mul, hQ, ← IsScalarTower.algebraMap_apply]
    ring

private theorem d_monotone_nat (j : ℕ) : D.iterate_next j ≤ D.iterate_next (j + 1) := by
  simp only [iterate_next, Witt_null_submodule_construction, bounded_height_framework_2.null]
  exact le_sup_left

private theorem d_monotone_triple (a : ℕ) : D.iterate_next (3 * a) ≤ D.iterate_next (3 * (a + 1)) := by
  rw [show 3 * (a + 1) = 3 * a + 1 + 1 + 1 by ring]
  exact (D.d_monotone_nat _).trans ((D.d_monotone_nat _).trans (D.d_monotone_nat _))

private theorem span_power_le_span_powers {b : ℝ} (m : ℕ) : D.matrix_image b ^ m ≤ D.matrix_image (m * b) := by
  induction m with
  | zero => simpa using Submodule.one_le.2 D.one_in_zero
  | succ m ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((D.supermultiplicative _ _).trans (D.matrix_span_monotone ?_))
    push_cast
    linarith

private theorem chain_a_join_bound (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ} (ha : a ≤ D.len) :
    𝒞 a ⊔ D.kernel_eval_hom ≤ D.matrix_image ((D.N + 1) * D.k : ℕ) := by
  refine sup_le ?_ (D.ideal_containment_bound.trans (D.matrix_span_monotone (Nat.cast_le.2 (by nlinarith))))
  cases a with
  | zero => rw [h𝒞.1]; exact bot_le
  | succ a => exact (h𝒞.2.1 a (by omega)).1.trans (D.matrix_span_monotone (Nat.cast_le.2 (by nlinarith)))

private theorem nk_plus_k_le : (D.N + 1) * D.k + D.k ≤ D.lipschitz_evaluation_step_threshold_formula := by
  unfold lipschitz_evaluation_step_threshold_formula
  nlinarith

private theorem chain_a_join_times_k_bound (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ}
    (ha : a ≤ D.len) : (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k ≤ D.matrix_image D.lipschitz_evaluation_step_threshold_formula :=
  (mul_le_mul' (D.chain_a_join_bound 𝒞 h𝒞 ha) le_rfl).trans ((D.supermultiplicative _ _).trans
    (D.matrix_span_monotone (by exact_mod_cast D.nk_plus_k_le)))

private theorem element_in_poly_ring_exists {y : D.Field} (hy : y ∈ D.matrix_image D.exponent_bound_witt_vector_filtration_main) :
    ∃ Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : α => D.n) (alg_closure p) 1 ((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.coeff_zero_power ^ D.degree_bound_gaussian_theta_transformations_2 * y :=
  D.lattice_bound hy

private theorem decomposition_step (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ} (ha : a < D.len)
    {q : D.Field} (hq : q ∈ 𝒞 (a + 1) ⊔ D.kernel_eval_hom) :
    ∃ (P R : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)) (o v : D.Field),
      (P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k ∧ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k ∧
        D.evaluation_hom_ext (P - localized_power p (alg_closure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) ∧
      o ∈ D.matrix_image D.k ∧ v ∈ (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k ∧ q = D.evaluation_hom_ext P * o + v := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨P, R, h1, h2, h3, h4, h5⟩ := (h𝒞.2.1 a ha).2 y hy
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.1 h4
  obtain ⟨o, ho, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy₁
  refine ⟨P, R, o, y₂ + z, ⟨h1, h2, h3, h5⟩, ho, add_mem hy₂ ?_, by ring⟩
  simpa using Submodule.mul_mem_mul (Submodule.mem_sup_right hz)
    (D.matrix_span_monotone (Nat.cast_nonneg D.k) D.one_in_zero)

private theorem pull_degree_preserves_mv_polynomial_degree (F : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) : D.pullback_hom_alpha_beta (pull p (alg_closure p) D.n .inl F) = D.pullback_hom_alpha F := by
  have h1 : pull p (alg_closure p) D.n (Sum.inl : α → α ⊕ β) F =
      ev (alg_closure p) _ (fun s => teichm_ller_lift p (fun _ : α ⊕ β => D.n) (alg_closure p) (Sum.inl s)) F := rfl
  rw [pullback_hom_alpha_beta, pullback_hom_alpha, h1, bounded_height_framework_2.height_bound_implications.derivation_on_polynomial_ring.pull_commutes_with_witt_eval]
  simp only [bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.map_commutes_with_ghost_component]
  rfl

private theorem in_poly : D.pullback_hom_alpha D.coeff_zero_power ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.N := by
  have : CharP (alg_closure p) p := inferInstance
  rw [← D.pull_degree_preserves_mv_polynomial_degree, D.pull_operation_denominator_identity]
  exact (D.main_existence_result (Sum.inl : α ⊕ β → (α ⊕ β) ⊕ Bool) Sum.inl_injective).1 1 _ _
    (by rw [Pi.one_comp]; exact bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.norm_bounded_degree_in_ideal (β := β) D.n_positive D.den_total_degree_le_n)

private theorem degree_preservation_under_composition {ω : (α ⊕ β) ⊕ Bool → ℝ} {b : ℝ} {Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) (ω ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) b) :
    D.pullback_hom_alpha Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) ω b :=
  (D.main_existence_result (fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool))
    (Sum.inl_injective.comp Sum.inl_injective)).1 ω b Q hQ

private theorem uniform_weight_scaling {ι : Type} {ω : ι → ℝ} {t b : ℝ} (ht : 0 ≤ t) (hω : ∀ l, ω l ≤ t)
    {Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ι} (h : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 b) : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) ω (b * t) := by
  refine mem_closed_sublevel_iff.2 fun m hm => (weighted_sum_monotone_in_weights (ω' := fun _ => t) hω m).trans ?_
  have e : degree_2 p (fun _ : ι => t) m = degree_2 p 1 m * t := by
    simp only [degree_2, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Pi.one_apply, one_mul, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e]
  exact mul_le_mul_of_nonneg_right (mem_closed_sublevel_iff.1 h m hm) ht

private theorem product_in_valuation_ring_witt_valuation_ring_filtration {ι : Type} (s : Finset ι) (f : ι → local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)) {b : ℝ}
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 b) : ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_filtered_module_at_zero (p := p) (K := alg_closure p) (ω := 1) (dep := fun _ : α ⊕ β => D.n) le_rfl
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    refine bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold
      (norm_set_mul (h i (Finset.mem_insert_self i s)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))) (le_of_eq ?_)
    push_cast
    ring

private theorem valuation_of_n_le_one (m : ℕ) : (m : Submodule (alg_closure p) D.Field) ≤ 1 := by
  induction m with
  | zero => rw [Nat.cast_zero, Submodule.zero_eq_bot]; exact bot_le
  | succ m ih => rw [Nat.cast_succ, Submodule.add_eq_sup]; exact sup_le ih le_rfl

private theorem product_of_bounded_submodules {A B : Submodule (alg_closure p) D.Field} {x y : ℝ} (hA : A ≤ D.matrix_image x) (hB : B ≤ D.matrix_image y) :
    A * B ≤ D.matrix_image (x + y) :=
  (mul_le_mul' hA hB).trans (D.supermultiplicative x y)

private def good_sequence_properties (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (a : ℕ) (P : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)) : Prop :=
  ∃ R : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β), P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) (D.τ ∘ .inl) (D.γ a) ∧ P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k ∧
    R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 D.k ∧ D.evaluation_hom_ext (P - localized_power p (alg_closure p) D.n (D.u a) * R) ∈ (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k

private def span_of_evaluated_points (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (a : ℕ) : Submodule (alg_closure p) D.Field :=
  Submodule.span (alg_closure p) (D.evaluation_hom_ext '' {P | D.good_sequence_properties 𝒞 a P})

private def span_of_products_of_points (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (a j : ℕ) : Submodule (alg_closure p) D.Field :=
  Submodule.span (alg_closure p)
    {y | ∃ P : Fin j → local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β), (∀ i, D.good_sequence_properties 𝒞 a (P i)) ∧ y = D.evaluation_hom_ext (∏ i, P i)}

private theorem span_le_degree_bound (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (a : ℕ) :
    D.span_of_evaluated_points 𝒞 a ≤ D.matrix_image ((D.N + 1) * D.k : ℕ) :=
  Submodule.span_le.2 (by rintro _ ⟨P, ⟨R, -, hP, -, -⟩, rfl⟩; exact D.ideal_power_membership_bound_witt_vector_filtration_main hP)

private theorem power_le_span_of_products (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (a j : ℕ) :
    D.span_of_evaluated_points 𝒞 a ^ j ≤ D.span_of_products_of_points 𝒞 a j := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨Fin.elim0, fun i => i.elim0, by simp⟩
  | succ j ih =>
    rw [pow_succ']
    refine (mul_le_mul' le_rfl ih).trans ?_
    rw [span_of_evaluated_points, span_of_products_of_points, Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨P₀, hP₀, rfl⟩, _, ⟨P, hP, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨Fin.cons P₀ P, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hP₀
      · simpa using hP i
    · rw [Fin.prod_univ_succ, map_mul]
      simp

private theorem auxiliary_height_bound_witt_vector_filtration_main (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ} (ha : a ≤ D.len) :
    (𝒞 a ⊔ D.kernel_eval_hom) ^ ((D.H + 2) ^ a) * D.matrix_image (D.coefficient_def a) ≤ D.matrix_image D.exponent_bound_witt_vector_filtration_main := by
  refine (D.product_of_bounded_submodules ((pow_le_pow_left' (D.chain_a_join_bound 𝒞 h𝒞 ha) _).trans (D.span_power_le_span_powers _))
    le_rfl).trans (D.matrix_span_monotone ?_)
  have h := D.D_plus_term_le ha
  have h' : (((D.H + 2) ^ a * ((D.N + 1) * D.k) + D.coefficient_def a : ℕ) : ℝ) ≤ D.exponent_bound_witt_vector_filtration_main := by
    exact_mod_cast (by omega : (D.H + 2) ^ a * ((D.N + 1) * D.k) + D.coefficient_def a ≤ D.exponent_bound_witt_vector_filtration_main)
  push_cast at h' ⊢
  linarith

private theorem height_bound_with_nonvanishing (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ} (ha : a ≤ D.len)
    (valuation_bound_2 : D.submodule_weight_bounds 𝒞 a) :
    (𝒞 a ⊔ D.kernel_eval_hom) ^ ((D.H + 2) ^ a) * D.matrix_image (D.coefficient_def a) ≤ D.support_constraint (3 * a) := by
  intro y hy
  obtain ⟨Q, -, hQ⟩ := D.element_in_poly_ring_exists (D.auxiliary_height_bound_witt_vector_filtration_main 𝒞 h𝒞 ha hy)
  exact ⟨Q, hQ, valuation_bound_2 y hy Q hQ⟩

private theorem cone_height_param_monotone {i j : ℕ} (h : D.iterate_next i ≤ D.iterate_next j) : D.support_constraint i ≤ D.support_constraint j := by
  rintro y ⟨Q, hQ, hl⟩
  exact ⟨Q, hQ, mul_le_mul' (sup_le_sup_right h _) le_rfl hl⟩

private theorem product_times_element_height_bound (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ} (ha : a < D.len)
    (valuation_bound_2 : D.submodule_weight_bounds 𝒞 a) (P : Fin ((D.H + 1) * (D.H + 2) ^ a) → local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β))
    (hP : ∀ i, D.good_sequence_properties 𝒞 a (P i)) {z : D.Field} {fin2_to_int_embedding : ℕ} (hz : z ∈ D.matrix_image fin2_to_int_embedding)
    (hb : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) + fin2_to_int_embedding ≤ D.exponent_bound_witt_vector_filtration_main) :
    D.evaluation_hom_ext (∏ i, P i) * z ∈ D.support_constraint (3 * (a + 1)) := by
  choose R hR using hP
  have normalized_cross_term : ∏ i, P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (((D.H + 1) * (D.H + 2) ^ a * D.k : ℕ) : ℝ) := by
    have := D.product_in_valuation_ring_witt_valuation_ring_filtration Finset.univ P fun i _ => (hR i).2.1
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hgA := D.ideal_power_membership_bound_witt_vector_filtration_main normalized_cross_term
  have hy : D.evaluation_hom_ext (∏ i, P i) * z ∈ D.matrix_image D.exponent_bound_witt_vector_filtration_main :=
    D.matrix_span_monotone (by exact_mod_cast hb) (D.supermultiplicative _ _ (Submodule.mul_mem_mul hgA hz))
  have hz' : z ∈ D.matrix_image D.exponent_bound_witt_vector_filtration_main := D.matrix_span_monotone (by exact_mod_cast (show fin2_to_int_embedding ≤ D.exponent_bound_witt_vector_filtration_main by omega)) hz
  obtain ⟨Q, hq_exists, hQ⟩ := D.element_in_poly_ring_exists hy
  obtain ⟨O, h_ring_element, hO⟩ := D.element_in_poly_ring_exists hz'
  obtain ⟨integral_fixed_point_structure, h_degree_bound_28, bounded_section_degree⟩ := D.lattice_bound hgA
  refine ⟨Q, hQ, ?_⟩
  have iterated_tower_bounds_3 : 2 ≤ D.exponent_bound_witt_vector_filtration_main := by
    have hh : 1 ≤ (D.H + 2) ^ (2 * D.len) := Nat.one_le_pow _ _ (by omega)
    have hw : 1 ≤ D.lipschitz_evaluation_step_threshold_formula := Nat.mul_pos (by omega) (by omega)
    unfold exponent_bound_witt_vector_filtration_main
    calc 2 = 2 * 1 * 1 := by norm_num
      _ ≤ 2 * D.lipschitz_evaluation_step_threshold_formula * (D.H + 2) ^ (2 * D.len) := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hw) hh
  obtain ⟨hn1, hn2, hn3, h_n_ge_four, filtration_weight, h_bound_111, filtration_bound_3⟩ := arithmetic_bound_chain_weight_filtration_arithmetic_bounds_2 (t := D.t) iterated_tower_bounds_3
    (show (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) ≤ D.exponent_bound_witt_vector_filtration_main by omega) D.D_c_upper_bound
  set A_j_is_valid_bound := (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) with bound_le_t
  set b := (D.n * D.N + 1) * A_j_is_valid_bound + 1 with hb'
  have hrel : integral_fixed_point_structure * O = D.coeff_zero_power ^ (D.n * A_j_is_valid_bound) * Q := by
    apply IsFractionRing.injective (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field
    rw [map_mul, map_mul, map_pow, bounded_section_degree, hO, hQ, show D.degree_bound_gaussian_theta_transformations_2 = D.n * D.exponent_bound_witt_vector_filtration_main from rfl]
    ring
  have hst : D.pullback_hom_alpha_beta (D.T (∏ i, P i)) ∈ D.iterate_next (3 * a + 2) :=
    D.product_transform_membership 𝒞 h𝒞 ha valuation_bound_2 P R hR
  have h_dim_bound : 2 * b ≤ D.k' :=
    hn1.trans ((Nat.le_self_pow (by norm_num) _ : D.c ≤ D.c ^ 3).trans D.c_cube_le_k)
  have prod_in_weight_submodule : ∏ i, P i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (b : ℝ) := by
    have h1 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ A_j_is_valid_bound := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h2 : A_j_is_valid_bound ≤ (D.n * D.N + 1) * A_j_is_valid_bound := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (D.H + 1) * (D.H + 2) ^ a * D.k ≤ b := by omega
    exact bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold normalized_cross_term (by exact_mod_cast h3)
  have h_fixed_point_weight : integral_fixed_point_structure ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (b : ℝ) :=
    bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold h_degree_bound_28 (by exact_mod_cast (show (D.n * D.N + 1) * A_j_is_valid_bound ≤ b by omega))
  have pred_trace := D.transfer (by omega) h_dim_bound hn2 prod_in_weight_submodule h_fixed_point_weight bounded_section_degree.symm
  have h_alg_extension_eq : D.pullback_hom_alpha integral_fixed_point_structure * D.pullback_hom_alpha O = D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * A_j_is_valid_bound) * D.pullback_hom_alpha Q := by
    rw [← map_mul, hrel, map_mul, map_pow]
  have fiber_product_construction : D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * (2 * b) + D.n * A_j_is_valid_bound) * D.pullback_hom_alpha Q =
      D.pullback_hom_alpha_beta (D.T (∏ i, P i)) * (D.pullback_hom_alpha O * D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * A_j_is_valid_bound + D.n * (2 * b - 1))) -
        (D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * A_j_is_valid_bound + D.n * (2 * b - 1)) * D.pullback_hom_alpha_beta (D.T (∏ i, P i)) -
          D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * (2 * b)) * D.pullback_hom_alpha integral_fixed_point_structure) * D.pullback_hom_alpha O := by
    linear_combination (-(D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * (2 * b)))) * h_alg_extension_eq
  have h_weight_bound_5 : D.pullback_hom_alpha O ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (((D.n * D.N + 1) * D.exponent_bound_witt_vector_filtration_main : ℕ) : ℝ) :=
    D.degree_preservation_under_composition (by rw [Pi.one_comp]; exact h_ring_element)
  have h_nonzero_conductor := norm_set_mul h_weight_bound_5 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 D.in_poly (D.n * A_j_is_valid_bound + D.n * (2 * b - 1)))
  have hmem : D.pullback_hom_alpha D.coeff_zero_power ^ (D.n * (2 * b) + D.n * A_j_is_valid_bound) * D.pullback_hom_alpha Q ∈
      (D.iterate_next (3 * a + 2) ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((2 * D.c ^ 2 : ℕ) : ℝ) := by
    rw [fiber_product_construction]
    refine sub_mem ?_ ?_
    · refine mixed_submodule_monotone le_rfl ?_ (Submodule.mul_mem_mul (Submodule.mem_sup_left hst) h_nonzero_conductor)
      exact_mod_cast h_n_ge_four
    · refine mixed_submodule_monotone le_sup_right ?_ (submodule_valuation_mul pred_trace h_weight_bound_5)
      exact_mod_cast hn3
  have hB : D.pullback_hom_alpha Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (D.c : ℝ) :=
    bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold (D.degree_preservation_under_composition (by rw [Pi.one_comp]; exact hq_exists))
      (by exact_mod_cast h_bound_111)
  have h_in_weight_submodule_2 : D.pullback_hom_alpha Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) D.τ (D.c : ℝ) :=
    bounded_height_framework_2.V.number_field_p_adic_transfer.witt_vector_filtration_frobenius.filtered_module_monotone_in_threshold (D.degree_preservation_under_composition
      (D.uniform_weight_scaling (ω := D.τ ∘ fun a : α => ((Sum.inl (Sum.inl a)) : (α ⊕ β) ⊕ Bool)) (t := D.t)
        (Nat.cast_nonneg _) (fun l => (D.tau_bounds_2 _).2) hq_exists)) (by exact_mod_cast filtration_bound_3)
  have hcan := D.wit_complex_inductive_step (j := 3 * a + 2) (by omega) filtration_weight le_rfl hB h_in_weight_submodule_2 hmem
  rw [show 3 * (a + 1) = 3 * a + 2 + 1 by ring]
  have h1 : D.pullback_hom_alpha Q * 1 ∈ (D.iterate_next (3 * a + 2 + 1) ⊔ D.target_submodule_def) * weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 ((D.c ^ 2 : ℕ) : ℝ) :=
    Submodule.mul_mem_mul (Submodule.mem_sup_left hcan) (one_in_filtered_module_at_zero (by positivity))
  rwa [mul_one] at h1

theorem nonvanishing_induction_step (𝒞 : ℕ → Submodule (alg_closure p) D.Field) (h𝒞 : D.chain_condition_prop 𝒞) {a : ℕ} (ha : a < D.len)
    (valuation_bound_2 : D.submodule_weight_bounds 𝒞 a) : D.submodule_weight_bounds 𝒞 (a + 1) := by
  intro y hy Q hQ
  suffices hg : y ∈ D.support_constraint (3 * (a + 1)) by
    obtain ⟨Q', hQ', hl⟩ := hg
    have : Q = Q' := IsFractionRing.injective (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field (hQ.trans hQ'.symm)
    subst this
    exact hl
  have hM : (D.H + 2) ^ (a + 1) = (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := by rw [pow_succ]; ring
  have h_product_bound_2 : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.lipschitz_evaluation_step_threshold_formula + D.coefficient_def (a + 1) ≤ D.coefficient_def a := by
    have h := D.D_decreasing_step ha
    have : ((D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a) * D.lipschitz_evaluation_step_threshold_formula ≤ D.lipschitz_evaluation_step_threshold_formula * ((D.H + 1) * (D.H + 2) ^ (a + 1)) := by
      rw [← hM, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    omega
  have prod_le_exp_bound : D.coefficient_def a ≤ D.exponent_bound_witt_vector_filtration_main := by
    have := D.D_plus_term_le ha.le; omega
  have h_nk_plus_k_bound : (D.N + 1) * D.k + D.k ≤ D.lipschitz_evaluation_step_threshold_formula := D.nk_plus_k_le
  have h_intro_var_78 : D.matrix_image D.k ≤ D.matrix_image D.k := le_rfl
  have h_span_bound : D.span_of_evaluated_points 𝒞 a * D.matrix_image D.k ≤ D.matrix_image D.lipschitz_evaluation_step_threshold_formula :=
    (D.product_of_bounded_submodules (D.span_le_degree_bound 𝒞 a) h_intro_var_78).trans (D.matrix_span_monotone (by exact_mod_cast h_nk_plus_k_bound))
  have h_chain_a_bound : (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k ≤ D.matrix_image D.lipschitz_evaluation_step_threshold_formula := D.chain_a_join_times_k_bound 𝒞 h𝒞 ha.le
  have h_submodule_pow_le : ∀ {Z : Submodule (alg_closure p) D.Field} {x : ℕ}, Z ≤ D.matrix_image x → ∀ j : ℕ, Z ^ j ≤ D.matrix_image (j * x : ℕ) :=
    fun morphism_evaluation_at_points j => (pow_le_pow_left' morphism_evaluation_at_points j).trans ((D.span_power_le_span_powers j).trans (by push_cast; exact le_rfl))
  have hsup : 𝒞 (a + 1) ⊔ D.kernel_eval_hom ≤
      D.span_of_evaluated_points 𝒞 a * D.matrix_image D.k ⊔ (𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k := by
    intro q hq
    obtain ⟨P, R, o, v, hPR, ho, ratio_le_sum_cross, rfl⟩ := D.decomposition_step 𝒞 h𝒞 ha hq
    exact Submodule.mem_sup.2 ⟨_, Submodule.mul_mem_mul (Submodule.subset_span ⟨P, ⟨R, hPR⟩, rfl⟩) ho, v, ratio_le_sum_cross, rfl⟩
  refine ((mul_le_mul' (pow_le_pow_left' hsup _) le_rfl).trans ?_) hy
  rw [← Submodule.add_eq_sup, add_pow, Finset.sum_mul, hM]
  refine Finset.sum_induction _ (· ≤ D.support_constraint (3 * (a + 1)))
    (fun A B hA hB => by rw [Submodule.add_eq_sup]; exact sup_le hA hB)
    (by rw [Submodule.zero_eq_bot]; exact bot_le) fun j hj => ?_
  have h_j_invariant_2 : j ≤ (D.H + 2) ^ a + (D.H + 1) * (D.H + 2) ^ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine (mul_le_mul' (mul_le_mul' le_rfl (D.valuation_of_n_le_one _)) le_rfl).trans ?_
  rw [mul_one]
  generalize hL : (D.H + 1) * (D.H + 2) ^ a = L at h_j_invariant_2 h_product_bound_2 ⊢
  generalize hm : (D.H + 2) ^ a = m at h_j_invariant_2 h_product_bound_2 ⊢
  rcases le_or_gt j L with h_s_lt_j_plus_l | h_s_lt_j_plus_l
  ·
    obtain ⟨r, hr⟩ : ∃ r, m + L - j = m + r := ⟨L - j, by omega⟩
    have e : (D.span_of_evaluated_points 𝒞 a * D.matrix_image D.k) ^ j * ((𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) ^ (m + L - j) *
        D.matrix_image (D.coefficient_def (a + 1)) = (𝒞 a ⊔ D.kernel_eval_hom) ^ m * (D.matrix_image D.k ^ m *
          ((𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) ^ r * (D.span_of_evaluated_points 𝒞 a * D.matrix_image D.k) ^ j *
            D.matrix_image (D.coefficient_def (a + 1))) := by
      rw [hr, pow_add, mul_pow]; ring
    rw [e]
    refine (mul_le_mul' le_rfl ?_).trans ((show (𝒞 a ⊔ D.kernel_eval_hom) ^ m * D.matrix_image (D.coefficient_def a) ≤ D.support_constraint (3 * a) by
      rw [← hm]; exact D.height_bound_with_nonvanishing 𝒞 h𝒞 ha.le valuation_bound_2).trans
      (D.cone_height_param_monotone (D.d_monotone_triple a)))
    refine (D.product_of_bounded_submodules (D.product_of_bounded_submodules (D.product_of_bounded_submodules (h_submodule_pow_le h_intro_var_78 m) (h_submodule_pow_le h_chain_a_bound r)) (h_submodule_pow_le h_span_bound j)) le_rfl).trans
      (D.matrix_span_monotone ?_)
    have : m * D.k + r * D.lipschitz_evaluation_step_threshold_formula + j * D.lipschitz_evaluation_step_threshold_formula + D.coefficient_def (a + 1) ≤ D.coefficient_def a := by
      have h1 : m * D.k ≤ m * D.lipschitz_evaluation_step_threshold_formula := Nat.mul_le_mul_left _ (by omega)
      have h2 : r * D.lipschitz_evaluation_step_threshold_formula + j * D.lipschitz_evaluation_step_threshold_formula = L * D.lipschitz_evaluation_step_threshold_formula := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.lipschitz_evaluation_step_threshold_formula = m * D.lipschitz_evaluation_step_threshold_formula + L * D.lipschitz_evaluation_step_threshold_formula := Nat.add_mul _ _ _
      omega
    exact_mod_cast this
  ·
    obtain ⟨s, rfl⟩ : ∃ s, j = L + s := ⟨j - L, by omega⟩
    have e : (D.span_of_evaluated_points 𝒞 a * D.matrix_image D.k) ^ (L + s) * ((𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) ^ (m + L - (L + s)) *
        D.matrix_image (D.coefficient_def (a + 1)) = D.span_of_evaluated_points 𝒞 a ^ L * (D.matrix_image D.k ^ L *
          (D.span_of_evaluated_points 𝒞 a * D.matrix_image D.k) ^ s * ((𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) ^ (m - s) *
            D.matrix_image (D.coefficient_def (a + 1))) := by
      rw [show m + L - (L + s) = m - s by omega, pow_add, mul_pow]; ring
    rw [e]
    have complexity_expr : (D.N + 1) * ((D.H + 1) * (D.H + 2) ^ a * D.k) +
        (L * D.k + s * D.lipschitz_evaluation_step_threshold_formula + (m - s) * D.lipschitz_evaluation_step_threshold_formula + D.coefficient_def (a + 1)) ≤ D.exponent_bound_witt_vector_filtration_main := by
      rw [hL]
      have h1 : (D.N + 1) * (L * D.k) + L * D.k ≤ L * D.lipschitz_evaluation_step_threshold_formula := by
        have := Nat.mul_le_mul_left L h_nk_plus_k_bound
        have e1 : L * ((D.N + 1) * D.k + D.k) = (D.N + 1) * (L * D.k) + L * D.k := by ring
        omega
      have h2 : s * D.lipschitz_evaluation_step_threshold_formula + (m - s) * D.lipschitz_evaluation_step_threshold_formula = m * D.lipschitz_evaluation_step_threshold_formula := by rw [← Nat.add_mul]; congr 1; omega
      have h3 : (m + L) * D.lipschitz_evaluation_step_threshold_formula = m * D.lipschitz_evaluation_step_threshold_formula + L * D.lipschitz_evaluation_step_threshold_formula := Nat.add_mul _ _ _
      omega
    have h_deformation : D.matrix_image D.k ^ L * (D.span_of_evaluated_points 𝒞 a * D.matrix_image D.k) ^ s *
        ((𝒞 a ⊔ D.kernel_eval_hom) * D.matrix_image D.k) ^ (m - s) * D.matrix_image (D.coefficient_def (a + 1)) ≤
          D.matrix_image (L * D.k + s * D.lipschitz_evaluation_step_threshold_formula + (m - s) * D.lipschitz_evaluation_step_threshold_formula + D.coefficient_def (a + 1) : ℕ) :=
      (D.product_of_bounded_submodules (D.product_of_bounded_submodules (D.product_of_bounded_submodules (h_submodule_pow_le h_intro_var_78 L) (h_submodule_pow_le h_span_bound s)) (h_submodule_pow_le h_chain_a_bound (m - s))) le_rfl).trans
        (D.matrix_span_monotone (by push_cast; exact le_rfl))
    refine (mul_le_mul' (D.power_le_span_of_products 𝒞 a L) h_deformation).trans ?_
    refine Submodule.mul_le.2 fun x hx z hz => ?_
    refine Submodule.span_induction (p := fun x _ => x * z ∈ D.support_constraint (3 * (a + 1))) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨P, hP, rfl⟩
      subst hL
      exact D.product_times_element_height_bound 𝒞 h𝒞 ha valuation_bound_2 P hP hz complexity_expr
    · rw [zero_mul]; exact (D.support_constraint (3 * (a + 1))).zero_mem
    · intro x y _ _ hx hy
      rw [add_mul]; exact add_mem hx hy
    · intro r x _ hx
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
