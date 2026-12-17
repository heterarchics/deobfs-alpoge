import Proofs.tower_equidistribution_conjectures
import Proofs.witt_vector_filtration_7

noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound weighted_finsupp_weight_graded_ideal_witt_constructions)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.witt_vector_filtration_construction (finsupp_weight_as_sum_witt_vector_filtration_construction weighted_degree_additive_witt_vector_filtration_construction weighted_degree_single_witt_vector_filtration_construction)

section Degrees
variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem weight_additive_power_of_two_bounds (ω : ι → ℝ) (t s : tree_node_tree_pullback_submodule dep → ℕ) :
    weighted_degree_sum_power_of_two_bounds p ω (t + s) = weighted_degree_sum_power_of_two_bounds p ω t + weighted_degree_sum_power_of_two_bounds p ω s := by
  simp only [weighted_degree_sum_power_of_two_bounds, normalized_monomial_degree, Pi.add_apply, Nat.cast_add, add_div, mul_add,
    Finset.sum_add_distrib]

private theorem weight_eq_alt_weight (ω : ι → ℝ) (s : grid_index_type dep) :
    weighted_degree_sum_power_of_two_bounds p ω s = weighted_finsupp_weight_graded_ideal_witt_constructions p ω s := by
  rw [weighted_finsupp_weight_graded_ideal_witt_constructions, finsupp_weight_as_sum_witt_vector_filtration_construction]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [normalized_monomial_degree]
  ring

variable (p) in
private def decomposition_property_power_of_two_bounds (a : grid_index_type dep) (t u : tree_node_tree_pullback_submodule dep → ℕ) : Prop :=
  (∀ ω : ι → ℝ, weighted_degree_sum_power_of_two_bounds p ω u = weighted_degree_sum_power_of_two_bounds p ω t + weighted_finsupp_weight_graded_ideal_witt_constructions p ω a) ∧
    ∑ β, t β + ∑ β, a β ≤ ∑ β, u β

private theorem decomposition_transitive {a b : grid_index_type dep} {t e u : tree_node_tree_pullback_submodule dep → ℕ} (hb : decomposition_property_power_of_two_bounds p b t e)
    (ha : decomposition_property_power_of_two_bounds p a e u) : decomposition_property_power_of_two_bounds p (a + b) t u := by
  refine ⟨fun ω => ?_, ?_⟩
  · rw [ha.1, hb.1, weighted_degree_additive_witt_vector_filtration_construction]
    ring
  · have hsum : ∑ β, (a + b) β = ∑ β, a β + ∑ β, b β := by
      simp only [Finsupp.add_apply, Finset.sum_add_distrib]
    have := hb.2
    have := ha.2
    omega

private theorem decomposition_trivial (t : tree_node_tree_pullback_submodule dep → ℕ) (s : grid_index_type dep) : decomposition_property_power_of_two_bounds p s t (t + s) := by
  refine ⟨fun ω => by rw [weight_additive_power_of_two_bounds, weight_eq_alt_weight], ?_⟩
  simp only [Pi.add_apply, Finset.sum_add_distrib, le_refl]

end Degrees

private theorem weight_single_element_power_of_two_bounds {p : ℕ} {ι : Type} {dep : ι → ℕ} {β : tree_node_tree_pullback_submodule dep} {s : grid_index_type dep}
    (hs : (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 s = 1 / (p : ℝ) ^ β.1.2)
    (ω : ι → ℝ) : weighted_finsupp_weight_graded_ideal_witt_constructions p ω s = weighted_finsupp_weight_graded_ideal_witt_constructions p ω (Finsupp.single β 1) := by
  have key : weighted_finsupp_weight_graded_ideal_witt_constructions p ω s = ω β.1.1 * weighted_finsupp_weight_graded_ideal_witt_constructions p 1 s := by
    rw [weighted_finsupp_weight_graded_ideal_witt_constructions, weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β' hβ' => ?_
    rw [(hs.1 β' hβ').1, Pi.one_apply, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [key, hs.2, weighted_degree_single_witt_vector_filtration_construction]
  ring

namespace algebraic_framework
variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (Z : algebraic_framework p dep)

private def row_op_closed_property (R : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop) (f : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) : Prop :=
  ∀ t u, Z.G.π u * f * Z.G.π t ≠ 0 → R t u

private theorem pi_support_sum_one : ∑ u ∈ Z.G.π.support, Z.G.π u = 1 := Z.G.total

private theorem resolve_identity (f : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) :
    f = ∑ u ∈ Z.G.π.support, ∑ t ∈ Z.G.π.support, Z.G.π u * f * Z.G.π t := by
  calc f = (∑ u ∈ Z.G.π.support, Z.G.π u) * f * ∑ t ∈ Z.G.π.support, Z.G.π t := by
        rw [Z.pi_support_sum_one, one_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ => Finset.mul_sum _ _ _

private theorem div_pi_binomial_identity (f g : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (t u : tree_node_tree_pullback_submodule dep → ℕ) :
    Z.G.π u * (f * g) * Z.G.π t =
      ∑ e ∈ Z.G.π.support, Z.G.π u * f * Z.G.π e * (Z.G.π e * g * Z.G.π t) := by
  rw [show f * g = f * (∑ e ∈ Z.G.π.support, Z.G.π e) * g by rw [Z.pi_support_sum_one, mul_one],
    Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  conv_lhs => rw [← Z.G.idem e]
  simp only [mul_assoc]

private theorem relator_zero (R : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop) : Z.row_op_closed_property R 0 :=
  fun _ _ h => (h (by rw [mul_zero, zero_mul])).elim

private theorem relator_additive {R : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop} {f g : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (hf : Z.row_op_closed_property R f) (hg : Z.row_op_closed_property R g) : Z.row_op_closed_property R (f + g) := fun t u h => by
  rw [mul_add, add_mul] at h
  by_cases rational_in_zmultiples_implies_zero : Z.G.π u * f * Z.G.π t = 0
  · rw [rational_in_zmultiples_implies_zero, zero_add] at h
    exact hg t u h
  · exact hf t u rational_in_zmultiples_implies_zero

private theorem additive_on_finset_sum {R : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop} {κ : Type} (s : Finset κ)
    (f : κ → Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra) (h : ∀ k ∈ s, Z.row_op_closed_property R (f k)) : Z.row_op_closed_property R (∑ k ∈ s, f k) :=
  Finset.sum_induction f (Z.row_op_closed_property R) (fun _ _ => Z.relator_additive) (Z.relator_zero R) h

private theorem scalar_mul_preserves_relation_kernel_relator_identities {R : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop} {f : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (c : alg_closure_zmod_p_unitary_approximation_setup p) (hf : Z.row_op_closed_property R f) : Z.row_op_closed_property R (c • f) := fun t u h =>
  hf t u fun h0 => h (by rw [mul_smul_comm, smul_mul_assoc, h0, smul_zero])

private theorem mul_preserves_relation {R R' R'' : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop}
    {f g : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (hf : Z.row_op_closed_property R f) (hg : Z.row_op_closed_property R' g)
    (h : ∀ t e u, R' t e → R e u → R'' t u) : Z.row_op_closed_property R'' (f * g) := fun t u kernel_nonzero => by
  rw [Z.div_pi_binomial_identity] at kernel_nonzero
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero kernel_nonzero
  exact h t e u (hg t e (right_ne_zero_of_mul he)) (hf e u (left_ne_zero_of_mul he))

private theorem shift_conjugation_implies_relation {R : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop}
    {f : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra} (s : tree_node_tree_pullback_submodule dep → ℕ) (hf : ∀ t, f * Z.G.π t = Z.G.π (t + s) * f)
    (hR : ∀ t, R t (t + s)) : Z.row_op_closed_property R f := fun t u kernel_nonzero => by
  by_cases hu : u = t + s
  · exact hu ▸ hR t
  · rw [mul_assoc, hf, ← mul_assoc, Z.G.greedy_orthogonal_outside u _ hu, zero_mul] at kernel_nonzero
    exact (kernel_nonzero rfl).elim

private theorem relation_monotonicity {R R' : (tree_node_tree_pullback_submodule dep → ℕ) → (tree_node_tree_pullback_submodule dep → ℕ) → Prop} {f : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra}
    (hf : Z.row_op_closed_property R f) (h : ∀ t u, R t u → R' t u) : Z.row_op_closed_property R' f :=
  fun t u kernel_nonzero => h t u (hf t u kernel_nonzero)

section section_start_14
variable [Fintype ι]

private theorem relation_holds_for_one : Z.row_op_closed_property (decomposition_property_power_of_two_bounds p 0) 1 :=
  Z.shift_conjugation_implies_relation 0 (fun t => by rw [add_zero, one_mul, mul_one]) fun t => by
    simpa using decomposition_trivial (p := p) t 0

private theorem relation_holds_for_variable (β : tree_node_tree_pullback_submodule dep) :
    Z.row_op_closed_property (decomposition_property_power_of_two_bounds p (Finsupp.single β 1)) (Z.ϱ (MvPolynomial.X β)) := by
  rw [Z.generator]
  refine Z.relator_additive (Z.shift_conjugation_implies_relation (Pi.single β 1) (Z.sieve_swap_invariance β) fun t => ?_)
    (Z.additive_on_finset_sum _ _ fun s hs => Z.shift_conjugation_implies_relation s (Z.commute_pi_mul β s) fun t => ?_)
  · rw [← Finsupp.single_eq_pi_single]
    exact decomposition_trivial t _
  · have hl := Z.support_coefficient β s hs
    have kernel_nonzero : s ≠ 0 := by
      rintro rfl
      have h0 := hl.2
      simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, map_zero] at h0
      exact one_div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
        h0.symm
    obtain ⟨β', hβ'⟩ := Finsupp.ne_iff.1 kernel_nonzero
    refine ⟨fun ω => ?_, ?_⟩
    · rw [(decomposition_trivial (p := p) t s).1, weight_single_element_power_of_two_bounds hl]
    · have h1 : 1 ≤ ∑ γ, s γ :=
        (Nat.one_le_iff_ne_zero.2 hβ').trans
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β'))
      simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        Pi.add_apply, Finset.sum_add_distrib]
      omega

private theorem relation_holds_for_variable_power (β : tree_node_tree_pullback_submodule dep) (k : ℕ) :
    Z.row_op_closed_property (decomposition_property_power_of_two_bounds p (Finsupp.single β k)) (Z.ϱ (MvPolynomial.X β) ^ k) := by
  induction k with
  | zero =>
    rw [Finsupp.single_zero, pow_zero]
    exact Z.relation_holds_for_one
  | succ k ih =>
    rw [pow_succ, Finsupp.single_add]
    exact Z.mul_preserves_relation ih (Z.relation_holds_for_variable β) fun _ _ _ hb ha => decomposition_transitive hb ha

private theorem relation_holds_for_monomial (a : grid_index_type dep) :
    Z.row_op_closed_property (decomposition_property_power_of_two_bounds p a) (Z.ϱ (MvPolynomial.monomial a 1)) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    rw [← MvPolynomial.C_apply, map_one, map_one]
    exact Z.relation_holds_for_one
  | add a b ha hb =>
    rw [← mul_one (1 : alg_closure_zmod_p_unitary_approximation_setup p), ← MvPolynomial.monomial_mul_monomial, map_mul]
    exact Z.mul_preserves_relation ha hb fun _ _ _ hb' ha' => decomposition_transitive hb' ha'
  | single β k =>
    rw [← MvPolynomial.X_pow_eq_monomial, map_pow]
    exact Z.relation_holds_for_variable_power β k

end section_start_14

private theorem zero_constant_coeff_is_nilpotent [Finite ι] (ψ : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep)
    (hψ : MvPolynomial.constantCoeff ψ = 0) : IsNilpotent (Z.ϱ ψ) := by
  have := Fintype.ofFinite ι
  have h_property_7 : Z.row_op_closed_property (fun t u => ∑ β, t β + 1 ≤ ∑ β, u β) (Z.ϱ ψ) := by
    rw [MvPolynomial.as_sum ψ, map_sum]
    refine Z.additive_on_finset_sum _ _ fun a ha => ?_
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact MvPolynomial.mem_support_iff.1 ha (by rwa [← MvPolynomial.constantCoeff_eq])
    obtain ⟨β, hβ⟩ := Finsupp.ne_iff.1 ha0
    have h1 : 1 ≤ ∑ γ, a γ :=
      (Nat.one_le_iff_ne_zero.2 hβ).trans
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ β))
    rw [show MvPolynomial.monomial a (ψ.coeff a) = ψ.coeff a • MvPolynomial.monomial a 1 by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul]
    exact Z.scalar_mul_preserves_relation_kernel_relator_identities _ (Z.relation_monotonicity (Z.relation_holds_for_monomial a) fun t u h => by have := h.2; omega)
  have house_pow_le_pow_house : ∀ m : ℕ, Z.row_op_closed_property (fun t u => ∑ β, t β + m ≤ ∑ β, u β) (Z.ϱ ψ ^ m) := fun m => by
    induction m with
    | zero =>
      exact Z.shift_conjugation_implies_relation 0 (fun t => by rw [add_zero, pow_zero, one_mul, mul_one])
        fun t => by simp
    | succ m ih =>
      rw [pow_succ]
      exact Z.mul_preserves_relation ih h_property_7 fun _ _ _ h h' => by omega
  set top := Z.G.π.support.sup fun u => ∑ β, u β
  refine ⟨top + 1, ?_⟩
  rw [Z.resolve_identity (Z.ϱ ψ ^ (top + 1))]
  refine Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun t _ => ?_
  by_contra kernel_nonzero
  have hle : ∑ β, u β ≤ top := Finset.le_sup (f := fun u => ∑ β, u β) hu
  have := house_pow_le_pow_house (top + 1) t u kernel_nonzero
  omega

end algebraic_framework

theorem all_models_satisfy_additive_decomposition_power_of_two_bounds : nonvanishing_conjecture := by
  intro p _ ι _ _ dep Z
  refine ⟨fun a t u h ω => (Z.relation_holds_for_monomial a t u h).1 ω, fun φ hφ => ?_⟩
  have hψ : MvPolynomial.constantCoeff (φ - 1) = 0 := by rw [map_sub, hφ, map_one, sub_self]
  have h := (Z.zero_constant_coeff_is_nilpotent (φ - 1) hψ).isUnit_one_add
  rwa [map_sub, map_one, add_sub_cancel] at h

end bounded_height_framework.power_of_two_bounds_2
