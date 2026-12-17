import Proofs.witt_vector_cross_product

open scoped BigOperators
noncomputable section
namespace bounded_height_framework.Flat.paired_orthogonality.cone_replacement_property
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework.algebraic_number_theory_minkowski
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]

theorem witt_vector_mul_coeff_zero (x y : WittVector p S) : (x * y).coeff 0 = x.coeff 0 * y.coeff 0 :=
  WittVector.mul_coeff_zero x y

theorem witt_vector_pow_coeff_zero_witt_filtration_predicates (x : WittVector p S) (e : ℕ) : (x ^ e).coeff 0 = x.coeff 0 ^ e :=
  map_pow (WittVector.constantCoeff (p := p) (R := S)) x e

theorem witt_vector_neg_coeff_zero (x : WittVector p S) : (-x).coeff 0 = -x.coeff 0 :=
  map_neg (WittVector.constantCoeff (p := p) (R := S)) x

theorem witt_vector_sub_coeff_zero_flat_witt_coefficient_bounds (x y : WittVector p S) : (x - y).coeff 0 = x.coeff 0 - y.coeff 0 :=
  map_sub (WittVector.constantCoeff (p := p) (R := S)) x y

variable (hs : flat_witt_polynomial_identities) (hp : p ≠ 2)
include hs hp

theorem witt_add_coeff_one_root_height_bounds_3 (x y : WittVector p S) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + aeval ![x.coeff 0, y.coeff 0] (fermat_quotient_sum p) :=
  ((hs p hp).2 S x y).1

theorem witt_mul_coeff_one_char_p (x y : WittVector p S) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 :=
  ((hs p hp).2 S x y).2.1

theorem witt_vector_sub_coeff_one (x y : WittVector p S) :
    (x - y).coeff 1 = x.coeff 1 - y.coeff 1 + aeval ![x.coeff 0, -y.coeff 0] (fermat_quotient_sum p) := by
  rw [sub_eq_add_neg, witt_add_coeff_one_root_height_bounds_3 hs hp, ((hs p hp).2 S y y).2.2, witt_vector_neg_coeff_zero, ← sub_eq_add_neg]

theorem witt_vector_pow_coeff_one (x : WittVector p S) (e : ℕ) :
    (x ^ (e + 1)).coeff 1 = ((e + 1 : ℕ) : S) * (x.coeff 0 ^ p) ^ e * x.coeff 1 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ, witt_mul_coeff_one_char_p hs hp, ih, witt_vector_pow_coeff_zero_witt_filtration_predicates, ← pow_mul, mul_comm (e + 1) p, pow_mul]
    push_cast; ring

theorem log_derivatives [CharP S p] (u v L m : WittVector p S) (e : ℕ) :
    ((e + 1 : ℕ) : S) * u.coeff 0 ^ p * (L.coeff 0 ^ p) ^ e * witt_cross_product L m =
      ((e + 1 : ℕ) : S) * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 0 ^ p * m.coeff 1 -
        m.coeff 0 ^ p * (u * L ^ (e + 1) - v * m ^ (e + 1)).coeff 1 +
        m.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * u.coeff 1 - (m.coeff 0 ^ p) ^ (e + 2) * v.coeff 1 +
        m.coeff 0 ^ p * aeval ![u.coeff 0 * L.coeff 0 ^ (e + 1), -(v.coeff 0 * m.coeff 0 ^ (e + 1))] (fermat_quotient_sum p) := by
  have house_pow_le_pow_house : ∀ (z : S) (k : ℕ), (z ^ k) ^ p = (z ^ p) ^ k := fun z k => by rw [← pow_mul, ← pow_mul, mul_comm]
  rw [witt_vector_sub_coeff_one hs hp, witt_mul_coeff_one_char_p hs hp, witt_mul_coeff_one_char_p hs hp, witt_vector_pow_coeff_one hs hp, witt_vector_pow_coeff_one hs hp]
  simp only [witt_vector_sub_coeff_zero_flat_witt_coefficient_bounds, witt_vector_mul_coeff_zero, witt_vector_pow_coeff_zero_witt_filtration_predicates]
  rw [sub_pow_char, mul_pow, mul_pow, house_pow_le_pow_house, house_pow_le_pow_house]
  simp only [witt_cross_product]
  ring

section combinatorial_structure_probabilistic_independence_bounds_2
variable {ι : Type}
omit hs hp

instance witt_vector_char_p_instance : CharP (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) p := inferInstance

theorem symbol_coeff_zero_X (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 0 = X (⟨(l, 0), by norm_num⟩ : tree_node_tree_pullback_submodule fun _ : ι => 2) := by
  simp [symbol, teichm_ller_lift]; rfl

theorem symbol_coeff_one_X (l : ι) :
    (symbol p 2 (X l : MvPolynomial ι ℤ)).coeff 1 = X (⟨(l, 1), by norm_num⟩ : tree_node_tree_pullback_submodule fun _ : ι => 2) := by
  simp [symbol, teichm_ller_lift]; rfl

theorem eq_coeff_zero_pow_p (f : MvPolynomial ι ℤ) : def_witt_coeff_power p 2 f = (symbol p 2 f).coeff 0 ^ p := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    have h1 : ZMod.castHom (dvd_refl p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) (z : ZMod p) ^ p =
        ZMod.castHom (dvd_refl p) (combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) (z : ZMod p) := by
      rw [← map_pow, ZMod.pow_card]
    rw [map_intCast] at h1
    have hw : (symbol p 2 (C z : MvPolynomial ι ℤ)).coeff 0 = (z : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) := by
      rw [symbol, eval₂_C, Int.coe_castRingHom]
      exact map_intCast (WittVector.constantCoeff (p := p) (R := combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι)) z
    rw [hw, h1]
    simp [def_witt_coeff_power, map_stab]
  | add f g hf hg =>
    have hs : symbol p 2 (f + g) = symbol p 2 f + symbol p 2 g := eval₂_add _ _
    rw [def_witt_coeff_power, map_add, map_add, ← def_witt_coeff_power, ← def_witt_coeff_power, hf, hg, hs, WittVector.add_coeff_zero, add_pow_char]
  | mul_X f l hf =>
    have hs : symbol p 2 (f * X l) = symbol p 2 f * symbol p 2 (X l) := eval₂_mul _ _
    rw [def_witt_coeff_power, map_mul, map_mul, ← def_witt_coeff_power, hf, hs, witt_vector_mul_coeff_zero, mul_pow, symbol_coeff_zero_X]
    congr 1
    rw [map_X, map_stab, aeval_X]
    simp [teichm_ller_lift]
    rfl

theorem witt_vector_single_valuation (ω : ι → ℝ) (v : tree_node_tree_pullback_submodule fun _ : ι => 2) (k : ℕ) :
    degree_2 p ω (Finsupp.single v k) = k * (ω v.1.1 * monomial_weight p v) := by
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]

theorem witt_variable_power_in_set {ω : ι → ℝ} {γ : ℝ} (v : tree_node_tree_pullback_submodule fun _ : ι => 2) (k : ℕ) (h : k * (ω v.1.1 * monomial_weight p v) ≤ γ) :
    (X v ^ k : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  rw [mem_closed_sublevel_iff]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), witt_vector_single_valuation]; exact h

theorem power_of_X_in_filter {ω : ι → ℝ} {γ : ℝ} (v : tree_node_tree_pullback_submodule fun _ : ι => 2) (k : ℕ) (h : γ ≤ k * (ω v.1.1 * monomial_weight p v)) :
    (X v ^ k : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι) ∈ weight_ge_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ := by
  rw [mem_closed_superlevel_iff]; intro a ha
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), witt_vector_single_valuation]; exact h

theorem at_level_zero (v : tree_node_tree_pullback_submodule fun _ : ι => 2) (h : v.1.2 = 0) : monomial_weight p v = 1 / p := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, h]; field_simp; ring

theorem constant_poly_eval_eq_one (v : tree_node_tree_pullback_submodule fun _ : ι => 2) (h : v.1.2 = 1) : monomial_weight p v = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [monomial_weight, h]; field_simp

end combinatorial_structure_probabilistic_independence_bounds_2

section Rel
variable {ι κ : Type}
omit hs hp

theorem constant_coeff_pow_in_ideal {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) : (symbol p 2 (ρ i)).coeff 0 ^ p * Q ∈ symbol_ideal_submodule p 2 k ρ := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let v : tree_node_tree_pullback_submodule fun _ : κ => 2 := ⟨(i, 0), by norm_num⟩
  have hd : (p : ℝ) * ((1 : κ → ℝ) v.1.1 * monomial_weight p v) = 1 := by
    rw [at_level_zero v rfl]; simp [hp]
  refine Submodule.mul_mem_mul ⟨X v ^ p, ⟨power_of_X_in_filter v p hd.ge, witt_variable_power_in_set v p (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow]
  exact congrArg (· ^ p) (aeval_X _ _)

theorem linear_coeff_in_ideal {k : ℕ} (hk : 1 ≤ k) (ρ : κ → MvPolynomial ι ℤ) (i : κ) {Q : combinatorial_structure_probabilistic_independence_bounds_2 p 2 ι}
    (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 k) : (symbol p 2 (ρ i)).coeff 1 * Q ∈ symbol_ideal_submodule p 2 k ρ := by
  let v : tree_node_tree_pullback_submodule fun _ : κ => 2 := ⟨(i, 1), by norm_num⟩
  have hd : ((1 : ℕ) : ℝ) * ((1 : κ → ℝ) v.1.1 * monomial_weight p v) = 1 := by rw [constant_poly_eval_eq_one v rfl]; simp
  refine Submodule.mul_mem_mul ⟨X v ^ 1, ⟨power_of_X_in_filter v 1 hd.ge, witt_variable_power_in_set v 1 (hd.le.trans (by exact_mod_cast hk))⟩,
    ?_⟩ hQ
  simp only [ev, AlgHom.toLinearMap_apply, map_pow, pow_one]
  exact aeval_X _ _
end Rel

end bounded_height_framework.Flat.paired_orthogonality.cone_replacement_property
