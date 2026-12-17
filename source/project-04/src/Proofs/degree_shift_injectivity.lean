module
public import Proofs.weighted_homogeneous_derivative
public import Proofs.finsupp_weighted_map

@[expose] public section

noncomputable section
namespace entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep h_dep : ι → ℕ} {K : Type} [Field K]

def subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra (h : ∀ l, h_dep l ≤ dep l) (v : tree_node_tree_pullback_submodule h_dep) : tree_node_tree_pullback_submodule dep := ⟨v.1, lt_of_lt_of_le v.2 (h _)⟩

theorem index_shift_injective_weighted_homogeneous_derivative_embedding (h : ∀ l, h_dep l ≤ dep l) : Function.Injective (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h) :=
  fun _ _ huv => Subtype.ext (congrArg (fun w : tree_node_tree_pullback_submodule dep => w.1) huv)

variable (p) in
def degree_shift_add_monoid_hom (h : ∀ l, h_dep l ≤ dep l) : grid_index_type h_dep →+ grid_index_type dep :=
  up (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h) fun v => p ^ (dep v.1.1 - h_dep v.1.1)

theorem degree_shift_add_monoid_hom_injective (h : ∀ l, h_dep l ≤ dep l) : Function.Injective (degree_shift_add_monoid_hom p h) :=
  embed_injective_probabilistic_independence_bounds (index_shift_injective_weighted_homogeneous_derivative_embedding h) fun _ => pow_ne_zero _ (Fact.out : p.Prime).ne_zero

theorem weight_preserved_under_degree_shift (h : ∀ l, h_dep l ≤ dep l) (a : grid_index_type h_dep) : max_fiber_cardinality p 1 (degree_shift_add_monoid_hom p h a) = max_fiber_cardinality p 1 a := by
  refine finsupp_weight_up (fun v => ?_) a
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hd : (p : ℝ) ^ dep v.1.1 = (p : ℝ) ^ (dep v.1.1 - h_dep v.1.1) * (p : ℝ) ^ h_dep v.1.1 := by
    rw [← pow_add, Nat.sub_add_cancel (h _)]
  simp only [Pi.one_apply, one_mul, monomial_weight, subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra, Nat.cast_pow]
  rw [hd]
  field_simp

def app_bot (h0 : ∀ l, 1 ≤ dep l) (l : ι) : tree_node_tree_pullback_submodule dep := ⟨(l, 0), h0 l⟩

theorem weight_of_unit_exponent_embedding_image (h0 : ∀ l, 1 ≤ dep l) (a : ι →₀ ℕ) :
    max_fiber_cardinality p 1 (up (app_bot h0) (fun l => p ^ (dep l - 1)) a) =
      (Finsupp.weight (1 : ι → ℕ) a : ℕ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine (finsupp_weight_up (w := 1) (fun l => ?_) a).trans ?_
  · have hd : (p : ℝ) ^ dep l = (p : ℝ) ^ (dep l - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel (h0 l)]
    simp only [Pi.one_apply, one_mul, monomial_weight, app_bot, Nat.cast_pow]
    rw [hd, zero_add, pow_one]
    field_simp
  · simp [Finsupp.weight_apply, Finsupp.sum]

omit [Fact p.Prime] in
theorem decrease_exponent_preserves_bounds [Fintype ι] [DecidableEq ι] (h0 : ∀ l, 1 ≤ dep l) {l : ι} (hl : 2 ≤ dep l) {S : ℕ}
    (hS : ∑ k, (dep k - 1) ≤ S + 1) :
    (∀ k, Function.update dep l (dep l - 1) k ≤ dep k) ∧ (∀ k, 1 ≤ Function.update dep l (dep l - 1) k) ∧
      ∑ k, (Function.update dep l (dep l - 1) k - 1) ≤ S := by
  refine ⟨fun k => ?_, fun k => ?_, ?_⟩
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]
  · by_cases hk : k = l
    · rw [hk, Function.update_self]; omega
    · rw [Function.update_of_ne hk]; exact h0 k
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hS ⊢
    rw [Function.update_self,
      Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
    omega

theorem ghost_component_additive {S : Type} [CommRing S] (i : ι → ℕ) (x y : valuation_ring_structure p ι S) :
    valuation_ring_structure.iterated_frobenius i (x + y) = valuation_ring_structure.iterated_frobenius i x + valuation_ring_structure.iterated_frobenius i y := by
  funext l
  exact iterate_map_add (WittVector.frobenius (p := p) (R := S)) (i l) (x l) (y l)

omit [Fact p.Prime] in
theorem coeff_variable_eq_X {A : Type} [CommRing A] (v : tree_node_tree_pullback_submodule dep) : (teichm_ller_lift p dep A v.1.1).coeff v.1.2 = X v := by
  simp only [teichm_ller_lift, WittVector.coeff_mk, v.2, dite_true]
  rfl

variable {h : ∀ l, h_dep l ≤ dep l} {φ : computable_with_exp_bound K h_dep →ₐ[K] computable_with_exp_bound K dep}

theorem eval_comp_ring_hom (hφ : ∀ v, φ (X v) = X (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v) ^ p ^ (dep v.1.1 - h_dep v.1.1))
    {S : Type} [CommRing S] [Algebra K S] [CharP S p] (z : valuation_ring_structure p ι S) (Q : computable_with_exp_bound K h_dep) :
    ev K dep z (φ Q) = ev K h_dep (valuation_ring_structure.iterated_frobenius (fun l => dep l - h_dep l) z) Q := by
  have : (ev K dep z).comp φ = ev K h_dep (valuation_ring_structure.iterated_frobenius (fun l => dep l - h_dep l) z) := by
    refine algHom_ext fun v => ?_
    rw [AlgHom.comp_apply, hφ, map_pow, ev_variable, ev_variable, valuation_ring_structure.iterated_frobenius, WittVector.iterate_frobenius_coeff]
    rfl
  exact DFunLike.congr_fun this Q

theorem evaluation_of_mapped_witt_polynomial (R : computable_with_exp_bound K dep) :
    ev K dep (valuation_ring_structure.map (C : computable_with_exp_bound K dep →+* computable_with_exp_bound (computable_with_exp_bound K dep) dep) (teichm_ller_lift p dep K)) R = C R := by
  have := ev_map_commute (IsScalarTower.toAlgHom K (computable_with_exp_bound K dep) (computable_with_exp_bound (computable_with_exp_bound K dep) dep)) (teichm_ller_lift p dep K) R
  rw [ev_teichmuller_id] at this
  exact this.symm

theorem phantom_expansion_under_ring_hom [CharP K p] (hφ : ∀ v, φ (X v) = X (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v) ^ p ^ (dep v.1.1 - h_dep v.1.1)) (Q : computable_with_exp_bound K h_dep)
    {s : Finset (grid_index_type h_dep)} (hs : (frobenius_composition p h_dep K Q).support ⊆ s) :
    frobenius_composition p dep K (φ Q) = ∑ I ∈ s, monomial (degree_shift_add_monoid_hom p h I) (φ (D p K I Q)) := by
  rw [frobenius_composition, eval_comp_ring_hom hφ, ghost_component_additive, truncated_binomial_matrix _ _ Q hs]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : ev K h_dep (valuation_ring_structure.iterated_frobenius (fun l => dep l - h_dep l) (teichm_ller_lift p dep (computable_with_exp_bound K dep))) (monomial I 1) =
      monomial (degree_shift_add_monoid_hom p h I) 1 := by
    refine alg_hom_sends_monomial_to_monomial (fun v => ?_) I
    rw [ev_variable, valuation_ring_structure.iterated_frobenius, WittVector.iterate_frobenius_coeff, ← coeff_variable_eq_X (p := p) (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v)]
    rfl
  rw [hm, ← eval_comp_ring_hom hφ, evaluation_of_mapped_witt_polynomial, C_mul_monomial, mul_one]

theorem differentiation_commutes_with_ring_hom [CharP K p] (hφ : ∀ v, φ (X v) = X (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v) ^ p ^ (dep v.1.1 - h_dep v.1.1)) (I : grid_index_type h_dep)
    (Q : computable_with_exp_bound K h_dep) : φ (D p K I Q) = D p K (degree_shift_add_monoid_hom p h I) (φ Q) := by
  classical
  rw [D_eq_coeff (degree_shift_add_monoid_hom p h I), phantom_expansion_under_ring_hom hφ Q (Finset.subset_insert I _), coeff_sum,
    Finset.sum_eq_single_of_mem I (Finset.mem_insert_self _ _), coeff_monomial, ite_eq_left rfl]
  intro J _ left_kernel_of_one_minus_eps
  rw [coeff_monomial, ite_eq_right ((degree_shift_add_monoid_hom_injective h).ne left_kernel_of_one_minus_eps)]

theorem phantom_ball_preserved_under_ring_hom [CharP K p] (hφ : ∀ v, φ (X v) = X (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v) ^ p ^ (dep v.1.1 - h_dep v.1.1)) {c : ℝ}
    {Q R : computable_with_exp_bound K h_dep} (hR : R ∈ ideal_from_degree_bound p c Q) : φ R ∈ ideal_from_degree_bound p c (φ Q) := by
  have hle : ideal_from_degree_bound p c Q ≤ (ideal_from_degree_bound p c (φ Q)).comap φ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, differentiation_commutes_with_ring_hom hφ]
    exact D_in (by rwa [weight_preserved_under_degree_shift]) _
  exact hle hR

theorem intermediate_field_surj_onto [Finite ι] (hφ : ∀ v, φ (X v) = X (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v) ^ p ^ (dep v.1.1 - h_dep v.1.1))
    {R : computable_with_exp_bound K dep} {γ : ℝ} (hγ : R ∈ weight_eq_submodule p dep K 1 γ)
    (h0 : ∀ b ∈ R.support, ∀ w : tree_node_tree_pullback_submodule dep, h_dep w.1.1 ≤ w.1.2 → b w = 0)
    (hd : ∀ b ∈ R.support, ∀ w : tree_node_tree_pullback_submodule dep, p ^ (dep w.1.1 - h_dep w.1.1) ∣ b w) :
    ∃ Q ∈ weight_eq_submodule p h_dep K 1 γ, φ Q = R := by
  obtain ⟨Q, hQ, hs⟩ := preimage_under_monomial_hom hφ (R := R) fun b hb =>
    up_surjective_onto_divisible (index_shift_injective_weighted_homogeneous_derivative_embedding h)
      (fun w hw => h0 b hb w (not_lt.1 fun hlt => hw ⟨⟨w.1, hlt⟩, rfl⟩)) fun v => hd b hb (subalgebra_inclusion_ring_hom_intermediate_field_integral_subalgebra h v)
  refine ⟨Q, mem_valuation_set_iff_val_eq.2 fun a ha => ?_, hQ⟩
  rw [← weight_preserved_under_degree_shift h]
  exact mem_valuation_set_iff_val_eq.1 hγ _ (hs a ha)

end entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions.weighted_degree_support
