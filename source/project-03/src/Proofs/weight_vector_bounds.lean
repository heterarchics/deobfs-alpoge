module
public import Proofs.core_extension_construction
public import Proofs.cell_solution_data
public import Proofs.trace_coefficient_extraction
public import Proofs.valuation_eigenfunction

@[expose] public section

noncomputable section

open valuation_derivation_degree.V char_p_frobenius_coefficients Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds

variable {s : graph_data_with_weight_condition} {φ k : Type} [Field k] [IsAlgClosed k]

def cell_data.weight_vector_construction (c : cell_data s φ) (p : ℕ) (f : φ) (l : Fin (fiber_dim_formula s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (fiber_dim_formula s.σ.g 4)) (i : fiber_index_type s.σ.g) : extended_fiber_index s.σ.g → ℕ :=
  ∑ n, Pi.single (s.pivot_as_sum_inl (τ n)) 1 + Pi.single (.inl i) 1 + Pi.single (.inr true) (p - 1) +
    fun j => p * c.poly_implies_tower_bound f l j

theorem cell_data.weight_vector_sum_bound (c : cell_data s φ) (p : ℕ) (f : φ) (l : Fin (fiber_dim_formula s.σ.g 4)) {m : ℕ}
    (τ : Fin m → Fin (fiber_dim_formula s.σ.g 4)) (i : fiber_index_type s.σ.g) :
    ∑ j, c.weight_vector_construction p f l τ i j ≤ m + 1 + p + p * (Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) := by
  have sieve_exists : ∀ (a : extended_fiber_index s.σ.g) (v : ℕ), ∑ j, (Pi.single a v : extended_fiber_index s.σ.g → ℕ) j = v :=
    fun a v => by simp [Pi.single_apply]
  have ineq_bound : ∑ j, p * (c.poly_implies_tower_bound f l j : ℕ) ≤ p * (Fintype.card (extended_fiber_index s.σ.g) * s.degree_bound_extended_vertex_fiber_types) := by
    rw [← Finset.mul_sum]
    refine Nat.mul_le_mul_left _ ((Finset.sum_le_sum fun j _ => (c.poly_implies_tower_bound f l j).isLt.le).trans ?_)
    simp
  simp only [cell_data.weight_vector_construction, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_apply]
  rw [Finset.sum_comm]
  simp only [sieve_exists, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have : p - 1 ≤ p := Nat.sub_le p 1
  linarith

private theorem single_product_identity {ι M : Type} [Fintype ι] [DecidableEq ι] [CommMonoid M] (u : ι → M) (a : ι)
    (n : ℕ) : ∏ j, u j ^ (Pi.single a n : ι → ℕ) j = u a ^ n := by
  simp [Pi.single_apply, pow_ite]

omit [IsAlgClosed k] in
private theorem trace_mul_scalar {K : Type} [Field K] [Algebra k K] {T w : K} {Q : k[X]}
    (hQ : Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) Q) (a : k) :
    Algebra.trace k⟮T⟯ K (algebraMap k K a * w) = aeval (AdjoinSimple.gen k T) (a • Q) := by
  rw [← Algebra.smul_def, LinearMap.map_smul_of_tower, hQ, map_smul]

namespace cell_solution_data

variable (t : cell_solution_data s φ k) (c : cell_data s φ) (C : core_extension_data t.base.core)

abbrev basis_element_cell_solution_validity (a : Fin (fiber_dim_formula s.σ.g 4)) : C.K :=
  t.base.basis_element_eval C ⟨valuation_subring_structure.step_5a17_reduction s.σ.g s.σ.two_le, a⟩

def lift_coord_map (f : φ) : place_type_measure_minkowski_constructions k C.K → C.K :=
  ∑ l, (t.base.h_coefficient_2 * t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f) * t.M f l) •
    def_coefficient_extraction k C.ξ 4 (t.base.eta_map C (c.line f l))
      (t.base.zeta_map C (c.line f l) ^ 4 *
        ∏ j, t.base.scalar_family_evaluation C (t.classes.scale f) (c.line f l) j ^ (c.poly_implies_tower_bound f l j : ℕ)) (c.index f l)

variable {t c} (h : t.validity_conditions_ring_homomorphism_compatibility c)
include h

omit [IsAlgClosed k] in
private theorem validity_conditions_ring_homomorphism_compatibility.alpha_nonzero : t.base.computable_inv_computable_function_closure_2 ≠ 0 :=
  right_ne_zero_of_mul_eq_one h.base.q_mul_inv_eq_one

omit [IsAlgClosed k] in
private theorem validity_conditions_ring_homomorphism_compatibility.q_alpha_product_eq_one (n : ℕ) : t.base.q ^ n * t.base.computable_inv_computable_function_closure_2 ^ n = 1 := by
  rw [← mul_pow, h.base.q_mul_inv_eq_one, one_pow]

omit [IsAlgClosed k] in
private theorem validity_conditions_ring_homomorphism_compatibility.scale_nonzero (f : φ) (a : Fin (fiber_dim_formula s.σ.g 4)) :
    t.classes.scale f (s.pivot_as_sum_inl a) ≠ 0 := fun h0 =>
  pow_ne_zero (8 * c.ε f) h.alpha_nonzero (by rw [← h.theta_scale_eq f a, h0, mul_zero])

private theorem validity_conditions_ring_homomorphism_compatibility.coefficient_extraction_cell_solution_validity (f : φ) (l a : Fin (fiber_dim_formula s.σ.g 4)) :
    eval_finite_support_sum k C.ξ (t.basis_element_cell_solution_validity C a • def_coefficient_extraction k C.ξ 4 (t.base.eta_map C (c.line f l))
      (t.base.zeta_map C (c.line f l) ^ 4 *
        ∏ j, t.base.scalar_family_evaluation C (t.classes.scale f) (c.line f l) j ^ (c.poly_implies_tower_bound f l j : ℕ)) (c.index f l)) =
      (t.classes.scale f (s.pivot_as_sum_inl a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.bump_function f l a)).coeff (c.index f l) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.scalar_family_evaluation C sc η
  set T := t.base.eta_map C η
  set μ := t.base.zeta_map C η
  have hx := t.base.implies_integrality C
  have hT : dual_separation_condition k T := h.base.constructed_element_is_integral C η
  have hD : dual_derivation k C.ξ T ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 hT
  have eval2_homogeneous_scaling_compatible_embedding_lifting := h.scale_nonzero f a
  have hu : u (s.pivot_as_sum_inl a) * dual_derivation k C.ξ T ^ 4 =
      algebraMap k C.K (sc (s.pivot_as_sum_inl a)) * t.basis_element_cell_solution_validity C a * μ ^ 4 :=
    h.base.inl_case_evaluation_identity C sc η _
  have hH : Algebra.trace k⟮T⟯ C.K (∏ j, u j ^ (c.bump_function f l a j : ℕ)) =
      aeval (AdjoinSimple.gen k T) ((t.classes.table f η).τ (c.bump_function f l a)) :=
    (h.base.valuation_bound_on_evaluation_ring_homomorphism_compatibility C (h.classes f η (c.weighted_cone_sum_is_cone_element f l))).trace (c.bump_function f l a)
  have H_product_rule : ∏ j, u j ^ (c.bump_function f l a j : ℕ) = u (s.pivot_as_sum_inl a) * ∏ j, u j ^ (c.poly_implies_tower_bound f l j : ℕ) := by
    simp_rw [c.bump_fn_eq_coeff_plus_pivot, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero, Finset.prod_ite_eq',
      Finset.mem_univ, ite_true, mul_comm]
  have he : t.basis_element_cell_solution_validity C a / dual_derivation k C.ξ T ^ 4 * (μ ^ 4 * ∏ j, u j ^ (c.poly_implies_tower_bound f l j : ℕ)) =
      algebraMap k C.K (sc (s.pivot_as_sum_inl a))⁻¹ * ∏ j, u j ^ (c.bump_function f l a j : ℕ) := by
    rw [H_product_rule, map_inv₀]
    have injection_witness : algebraMap k C.K (sc (s.pivot_as_sum_inl a)) ≠ 0 := (_root_.map_ne_zero _).2 eval2_homogeneous_scaling_compatible_embedding_lifting
    field_simp
    linear_combination (-(∏ j, u j ^ (c.poly_implies_tower_bound f l j : ℕ))) * hu
  rw [trace_coefficient_extraction hx hT (h' := t.basis_element_cell_solution_validity C a / dual_derivation k C.ξ T ^ 4)
    (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm (by rw [he]; exact trace_mul_scalar hH _),
    coeff_smul, smul_eq_mul]

theorem validity_conditions_ring_homomorphism_compatibility.pivot_identity (f : φ) :
    valuation_eigenfunction_def k C.ξ (t.basis_element_cell_solution_validity C) (fun a => if a = c.pivot then 1 else 0) (t.lift_coord_map c C f) := by
  have hx := t.base.implies_integrality C
  refine ⟨Submodule.sum_mem _ fun l _ => bounded_set_closed_smul (coefficient_extraction_in_poly_ring _ _ _ _ _) _, fun a => ?_⟩
  rw [cell_solution_data.lift_coord_map, trace_extraction_additive hx (fun l => coefficient_extraction_in_poly_ring _ _ _ _ _)]
  simp_rw [h.coefficient_extraction_cell_solution_validity C f]
  have eval2_homogeneous_scaling_compatible_embedding_lifting := h.scale_nonzero f a
  have e : ∀ l, t.base.h_coefficient_2 * t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f) * t.M f l *
      ((t.classes.scale f (s.pivot_as_sum_inl a))⁻¹ *
        ((t.classes.table f (c.line f l)).τ (c.bump_function f l a)).coeff (c.index f l)) =
      t.base.h_coefficient_2 * t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f) * (t.classes.scale f (s.pivot_as_sum_inl a))⁻¹ *
        (t.M f l * ((t.classes.table f (c.line f l)).τ (c.bump_function f l a)).coeff (c.index f l)) := fun l => by ring
  simp_rw [e]
  rw [← Finset.mul_sum, h.dual f a]
  split_ifs
  · calc _ = (t.base.U * t.base.h_coefficient_2) * (t.base.q ^ (8 * c.ε f) * t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f)) *
          (t.classes.scale f (s.pivot_as_sum_inl a) * (t.classes.scale f (s.pivot_as_sum_inl a))⁻¹) := by ring
      _ = 1 := by rw [h.base.h_inv, h.q_alpha_product_eq_one, mul_inv_cancel₀ eval2_homogeneous_scaling_compatible_embedding_lifting, one_mul, one_mul]
  · rw [mul_zero]

private theorem validity_conditions_ring_homomorphism_compatibility.power_p_coefficient_formula {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ)
    (l : Fin (fiber_dim_formula s.σ.g 4)) {m : ℕ} (τ : Fin m → Fin (fiber_dim_formula s.σ.g 4)) (i : fiber_index_type s.σ.g)
    (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9) (hm : 4 * m + i.1.1 + p = p * 4 + 1) {Q : k[X]}
    (hQ : Algebra.trace k⟮t.base.eta_map C (c.line f l)⟯ C.K
        (∏ j, t.base.scalar_family_evaluation C (t.classes.scale f) (c.line f l) j ^ c.weight_vector_construction p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.eta_map C (c.line f l))) Q) :
    eval_finite_support_sum k C.ξ (((∏ n, t.basis_element_cell_solution_validity C (τ n)) * t.base.basis_element_eval C i) •
        def_coefficient_extraction k C.ξ 4 (t.base.eta_map C (c.line f l))
          (t.base.zeta_map C (c.line f l) ^ 4 *
            ∏ j, t.base.scalar_family_evaluation C (t.classes.scale f) (c.line f l) j ^ (c.poly_implies_tower_bound f l j : ℕ)) (c.index f l) ^ p) =
      (∏ n, t.θ f (τ n)) * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) *
        Q.coeff (p * (c.index f l + 1) - 1) := by
  set η := c.line f l
  set sc := t.classes.scale f
  set u := t.base.scalar_family_evaluation C sc η
  set T := t.base.eta_map C η
  set μ := t.base.zeta_map C η
  set E := ∏ j, u j ^ (c.poly_implies_tower_bound f l j : ℕ)
  set a := algebraMap k C.K
  have hx := t.base.implies_integrality C
  have hT : dual_separation_condition k T := h.base.constructed_element_is_integral C η
  have hD : dual_derivation k C.ξ T ≠ 0 := (tangent_vector_iff_differential_nonzero hx).1 hT
  have hμ0 : μ ≠ 0 := h.base.frame_scalar_nonzero C η
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have h_house_bound : ∀ b, t.basis_element_cell_solution_validity C b * μ ^ 4 =
      a (t.θ f b * t.base.q ^ (8 * c.ε f)) * u (s.pivot_as_sum_inl b) * dual_derivation k C.ξ T ^ 4 := by
    intro b
    have hb : u (s.pivot_as_sum_inl b) * dual_derivation k C.ξ T ^ 4 = a (sc (s.pivot_as_sum_inl b)) * t.basis_element_cell_solution_validity C b * μ ^ 4 :=
      h.base.inl_case_evaluation_identity C sc η _
    have key : t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.pivot_as_sum_inl b) = 1 := by
      have h2 : t.θ f b * sc (s.pivot_as_sum_inl b) = t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f) := h.theta_scale_eq f b
      rw [mul_right_comm, h2, mul_comm, h.q_alpha_product_eq_one]
    calc t.basis_element_cell_solution_validity C b * μ ^ 4 =
          a (t.θ f b * t.base.q ^ (8 * c.ε f) * sc (s.pivot_as_sum_inl b)) * t.basis_element_cell_solution_validity C b * μ ^ 4 := by
          rw [key, map_one, one_mul]
      _ = a (t.θ f b * t.base.q ^ (8 * c.ε f)) * (a (sc (s.pivot_as_sum_inl b)) * t.basis_element_cell_solution_validity C b * μ ^ 4) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have haux : t.base.basis_element_eval C i * μ ^ i.1.1 =
      a (t.base.q ^ (c.A * c.ε f)) * u (.inl i) * dual_derivation k C.ξ T ^ i.1.1 := by
    have hb : u (.inl i) * dual_derivation k C.ξ T ^ i.1.1 = a (sc (.inl i)) * t.base.basis_element_eval C i * μ ^ i.1.1 :=
      h.base.inl_case_evaluation_identity C sc η i
    have key : t.base.q ^ (c.A * c.ε f) * sc (.inl i) = 1 := by
      have h2 : sc (.inl i) = t.base.computable_inv_computable_function_closure_2 ^ (c.A * c.ε f) := h.fiber_index_bound f i hi hi'
      rw [h2, h.q_alpha_product_eq_one]
    calc t.base.basis_element_eval C i * μ ^ i.1.1 =
          a (t.base.q ^ (c.A * c.ε f) * sc (.inl i)) * t.base.basis_element_eval C i * μ ^ i.1.1 := by
          rw [key, map_one, one_mul]
      _ = a (t.base.q ^ (c.A * c.ε f)) * (a (sc (.inl i)) * t.base.basis_element_eval C i * μ ^ i.1.1) := by
          rw [map_mul]; ring
      _ = _ := by rw [← hb]; ring
  have H_product_rule : (∏ n, t.basis_element_cell_solution_validity C (τ n)) * μ ^ (4 * m) =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * (∏ n, u (s.pivot_as_sum_inl (τ n))) *
        dual_derivation k C.ξ T ^ (4 * m) := by
    have e : ∀ z : C.K, z ^ (4 * m) = ∏ _n : Fin m, z ^ 4 := fun z => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    have eq : (t.base.q ^ (8 * c.ε f)) ^ m = ∏ _n : Fin m, t.base.q ^ (8 * c.ε f) := by simp
    rw [e, e, eq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, map_prod, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun n _ => by rw [h_house_bound, map_mul]
  have h_mu_bound_2 : u (.inr true) = μ := by
    have h1 : u (.inr true) = a (sc (.inr true)) * μ := t.base.inr_case_evaluation_formula C sc η
    have h2 : sc (.inr true) = 1 := h.scale_inr_true_eq_one f
    rw [h1, h2, map_one, one_mul]
  have hW : ∏ j, u j ^ c.weight_vector_construction p f l τ i j =
      (∏ n, u (s.pivot_as_sum_inl (τ n))) * u (.inl i) * μ ^ (p - 1) * E ^ p := by
    simp only [cell_data.weight_vector_construction, Pi.add_apply, pow_add, Finset.prod_mul_distrib, Finset.sum_apply]
    simp_rw [← Finset.prod_pow_eq_pow_sum]
    rw [Finset.prod_comm]
    simp_rw [single_product_identity, pow_one, h_mu_bound_2, pow_mul', Finset.prod_pow]
    rfl
  have log_bound : (∏ n, t.basis_element_cell_solution_validity C (τ n)) * t.base.basis_element_eval C i * (μ ^ 4 * E) ^ p =
      a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) * a (t.base.q ^ (c.A * c.ε f)) *
        (∏ j, u j ^ c.weight_vector_construction p f l τ i j) * dual_derivation k C.ξ T ^ (4 * m + i.1.1) := by
    apply mul_right_cancel₀ (pow_ne_zero (4 * m + i.1.1) hμ0)
    have hμp : (μ ^ 4) ^ p = μ ^ (p - 1) * μ ^ (4 * m + i.1.1) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have derivation_mul_valuation_bound_valuation_quadratic_form_bounds : ∀ z : C.K, z ^ (4 * m + i.1.1) = z ^ (4 * m) * z ^ i.1.1 := fun z => pow_add _ _ _
    rw [hW, mul_pow, hμp, derivation_mul_valuation_bound_valuation_quadratic_form_bounds μ, derivation_mul_valuation_bound_valuation_quadratic_form_bounds (dual_derivation k C.ξ T)]
    linear_combination (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * t.base.basis_element_eval C i * μ ^ i.1.1) *
        H_product_rule +
      (μ ^ (p - 1) * E ^ p * μ ^ (4 * m) * μ ^ i.1.1 * a ((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m) *
        (∏ n, u (s.pivot_as_sum_inl (τ n))) * dual_derivation k C.ξ T ^ (4 * m)) * haux
  have hQ' : Algebra.trace k⟮T⟯ C.K ((∏ n, t.basis_element_cell_solution_validity C (τ n)) * t.base.basis_element_eval C i /
      dual_derivation k C.ξ T ^ (4 * m + i.1.1) * (μ ^ 4 * E) ^ p) =
      aeval (AdjoinSimple.gen k T)
        (((∏ n, t.θ f (τ n)) * (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) • Q) := by
    rw [div_mul_eq_mul_div, log_bound, mul_div_cancel_right₀ _ (pow_ne_zero _ hD), ← map_mul]
    exact trace_mul_scalar hQ _
  rw [trace_coefficient_extraction_pth_power p hx hT hm (div_mul_cancel₀ _ (pow_ne_zero _ hD)).symm hQ', coeff_smul,
    smul_eq_mul]
  ring

theorem validity_conditions_ring_homomorphism_compatibility.power_p_sum_formula {p : ℕ} [Fact p.Prime] [CharP k p] (f : φ) {m r : ℕ}
    (τ : Fin m → Fin (fiber_dim_formula s.σ.g 4)) (i : fiber_index_type s.σ.g) (hi : 6 ≤ i.1.1) (hi' : i.1.1 ≤ 9)
    (hm : 4 * m + i.1.1 + p = p * 4 + 1) (hr : 8 * p = 8 * m + c.A + p + r)
    {Q : Fin (fiber_dim_formula s.σ.g 4) → k[X]}
    (hQ : ∀ l, Algebra.trace k⟮t.base.eta_map C (c.line f l)⟯ C.K
        (∏ j, t.base.scalar_family_evaluation C (t.classes.scale f) (c.line f l) j ^ c.weight_vector_construction p f l τ i j) =
      aeval (AdjoinSimple.gen k (t.base.eta_map C (c.line f l))) (Q l)) :
    eval_finite_support_sum k C.ξ (((∏ n, t.basis_element_cell_solution_validity C (τ n)) * t.base.basis_element_eval C i) • t.lift_coord_map c C f ^ p) =
      t.summand_weight c f ^ p * ((t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r * (∏ n, t.θ f (τ n)) *
        ∑ l, t.M f l ^ p * (Q l).coeff (p * (c.index f l + 1) - 1)) := by
  have hx := t.base.implies_integrality C
  have key : (t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f)) ^ p * ((t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f)) =
      (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ p * (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r := by
    have e1 : (t.base.computable_inv_computable_function_closure_2 ^ (8 * c.ε f)) ^ p =
        t.base.computable_inv_computable_function_closure_2 ^ (c.ε f * (8 * m + c.A)) * ((t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ p * (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r) := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      calc 8 * c.ε f * p = c.ε f * (8 * p) := by ring
        _ = _ := by rw [hr]; ring
    have e2 : (t.base.q ^ (8 * c.ε f)) ^ m * t.base.q ^ (c.A * c.ε f) = t.base.q ^ (c.ε f * (8 * m + c.A)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [e1, e2]
    linear_combination ((t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ p * (t.base.computable_inv_computable_function_closure_2 ^ c.ε f) ^ r) *
      h.q_alpha_product_eq_one (c.ε f * (8 * m + c.A))
  rw [cell_solution_data.lift_coord_map, frobenius_linear_combination_pow p hx (fun l => coefficient_extraction_in_poly_ring _ _ _ _ _), cell_solution_data.summand_weight,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h.power_p_coefficient_formula C f l τ i hi hi' hm (hQ l)]
  linear_combination (t.base.h_coefficient_2 ^ p * t.M f l ^ p * (∏ n, t.θ f (τ n)) *
    (Q l).coeff (p * (c.index f l + 1) - 1)) * key

end cell_solution_data

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
