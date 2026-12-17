module
public import Proofs.witt_vector_monomial_eval

@[expose] public section

noncomputable section
namespace bounded_height_framework.V.four_distinct_indices
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial NumberField Module diophantine_approximation_height_bounds bounded_height_framework.V.algebraic_independence_bounding
    bounded_height_framework.V.algebraic_independence_bounding.matrix_word_data bounded_height_framework.V.graded_valuation_witt_vectors
open bounded_height_framework.height_bound_implications.Core (auxiliary_polynomial_system_height_bound_transcendence)
open bounded_height_framework.height_bound_implications.shift_invariance_bounds (witt_mv_polynomial)
open entropy_decomposition_determinant.probabilistic_independence_bounds (algebraic_closure_zmod_p_probabilistic_independence_bounds_2)

private theorem one_in_valuation_ring {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] (ω : ι → ℝ) : (1 : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω 0 := by
  classical
  rw [mem_closed_sublevel_iff]
  intro a ha
  rw [show (1 : computable_with_exp_bound K dep) = monomial 0 1 from rfl] at ha
  have h0 : a = 0 := Finset.mem_singleton.1 (support_monomial_subset ha)
  rw [h0, degree_2, map_zero]

private theorem valuation_set_monotone_valuation_set_filtration_properties {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    {ω : ι → ℝ} {x y : ℝ} {Q : computable_with_exp_bound K dep} (hQ : Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω x) (h : x ≤ y) :
    Q ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K ω y :=
  mem_closed_sublevel_iff.2 fun b hb => (mem_closed_sublevel_iff.1 hQ b hb).trans h

private theorem variable_in_valuation_set {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
    [Nontrivial K] (v : tree_node_tree_pullback_submodule dep) :
    (X v : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (eqn_to_divisor p v) := by
  classical
  rw [mem_closed_sublevel_iff]
  intro a ha
  rw [MvPolynomial.support_X, Finset.mem_singleton] at ha
  subst ha
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem product_in_weight_sum {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [CommRing K] {α : Type} (s : Finset α) (f : α → computable_with_exp_bound K dep) (g : α → ℝ) (e : α → ℕ)
    (hf : ∀ w ∈ s, f w ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (g w)) :
    ∏ w ∈ s, f w ^ e w ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (∑ w ∈ s, (e w : ℝ) * g w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_in_valuation_ring (p := p) (dep := dep) (K := K) 1
  | insert w s hw ih =>
    rw [Finset.prod_insert hw, Finset.sum_insert hw]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hf w (Finset.mem_insert_self _ _)) _)
      (ih fun w' hw' => hf w' (Finset.mem_insert_of_mem hw'))

private theorem bind_preserves_weight {p : ℕ} [Fact p.Prime] {ι κ : Type} {dep : ι → ℕ} {h_dep : κ → ℕ}
    {K : Type} [CommRing K] (φ : tree_node_tree_pullback_submodule dep → computable_with_exp_bound K h_dep) (hφ : ∀ w, φ w ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K 1 (eqn_to_divisor p w))
    {γ : ℝ} {R : computable_with_exp_bound K dep} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ) : bind₁ φ R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p h_dep K 1 γ := by
  classical
  rw [R.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [bind₁_monomial, ← smul_eq_C_mul]
  refine Submodule.smul_mem _ _ (valuation_set_monotone_valuation_set_filtration_properties (product_in_weight_sum _ _ _ _ fun w _ => hφ w) ?_)
  refine le_of_eq_of_le ?_ (mem_closed_sublevel_iff.1 hR a ha)
  simp [degree_2, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

private theorem ev_const_eq_algebra_map_number_field_approximation_and_witt_vectors {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : tree_truncation_data p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  change aeval _ (C c) = _
  exact aeval_C _ _

private theorem prime_power_ratio_eq_one {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    ((p ^ (n - 1) : ℕ) : ℝ) * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) = 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.cast_pow, zero_add, pow_one]
  rw [← mul_div_assoc, div_eq_one_iff_eq (pow_ne_zero _ hp)]
  ring

private theorem support_exponent_bounded_by_total_degree {Φ K : Type} [Fintype Φ] [CommRing K] {G : MvPolynomial Φ K}
    {d : ℕ} (hG : G.totalDegree ≤ d) {α : Φ →₀ ℕ} (hα : α ∈ G.support) : ∑ l, α l ≤ d := by
  have h := le_totalDegree hα
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact h.trans hG

private def single_entry_row {ι : Type} {n : ℕ} (i : ι) (j : ℕ) (h : j < n) : tree_node_tree_pullback_submodule fun _ : ι => n := ⟨(i, j), h⟩

section homogeneity_and_nonvanishing
variable {p n : ℕ} [Fact p.Prime] (hn : 0 < n)

private theorem variable_in_ideal {ι K : Type} [CommRing K] [Nontrivial K] (i : ι) :
    (X (single_entry_row i 0 hn) : computable_with_exp_bound K fun _ : ι => n) ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := by
  have e : eqn_to_divisor p (single_entry_row i 0 hn) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n := by simp only [eqn_to_divisor, single_entry_row]
  rw [← e]
  exact variable_in_valuation_set _

omit [Fact p.Prime] in
private theorem eval_variable_gives_coeff_zero {ι K S : Type} [CommRing K] [CommRing S] [Algebra K S]
    (z : tree_truncation_data p ι S) (i : ι) :
    ev K (fun _ : ι => n) z (X (single_entry_row i 0 hn)) = (z i).coeff 0 := by
  rw [ev_coeff_at_X]
  rfl

private def lift_to_power_ring {κ : Type} [Fintype κ] {K : Type} [CommRing K] (G : MvPolynomial κ K) :
    computable_with_exp_bound K fun _ : κ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * ∏ l, X (single_entry_row l 0 hn) ^ α l

omit [Fact p.Prime] in
private theorem lift_eval_equals_aeval {κ : Type} [Fintype κ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (G : MvPolynomial κ K) (z : tree_truncation_data p κ S) :
    ev K _ z (lift_to_power_ring hn G) = aeval (fun l => (z l).coeff 0) G := by
  rw [aeval_def, eval₂_eq']
  simp only [lift_to_power_ring, map_sum, map_mul, map_prod, map_pow, ev_const_eq_algebra_map_number_field_approximation_and_witt_vectors, eval_variable_gives_coeff_zero]

private theorem lift_power_in_ideal {κ : Type} [Fintype κ] {K : Type} [CommRing K] [Nontrivial K]
    (G : MvPolynomial κ K) (d : ℕ) (hG : G.totalDegree ≤ d) :
    lift_to_power_ring hn G ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 d := by
  have h1 : lift_to_power_ring hn G ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : κ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [C_mul']
    refine Submodule.smul_mem _ _ (valuation_set_monotone_valuation_set_filtration_properties (product_in_weight_sum Finset.univ
      (fun l => X (single_entry_row l 0 hn)) (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => variable_in_ideal hn l) ?_)
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast support_exponent_bounded_by_total_degree hG hα) (by positivity)
  refine valuation_set_monotone_valuation_set_filtration_properties (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, prime_power_ratio_eq_one hn, one_mul]

private def homogenize_with_extra_variable {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K] (d : ℕ)
    (G : MvPolynomial Φ K) :
    computable_with_exp_bound K fun _ : ζ ⊕ Option Φ => n :=
  ∑ α ∈ G.support, C (G.coeff α) * (∏ l, X (single_entry_row (.inr (some l)) 0 hn) ^ α l) *
    X (single_entry_row (.inr none) 0 hn) ^ (d - ∑ l, α l)

omit [Fact p.Prime] in
private theorem homogenized_eval_expansion {Φ ζ : Type} [Fintype Φ] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (d : ℕ) (G : MvPolynomial Φ K) (z : tree_truncation_data p (ζ ⊕ Option Φ) S) :
    ev K _ z (homogenize_with_extra_variable (ζ := ζ) hn d G) = ∑ α ∈ G.support, algebraMap K S (G.coeff α) *
      (∏ l, (z (.inr (some l))).coeff 0 ^ α l) * (z (.inr none)).coeff 0 ^ (d - ∑ l, α l) := by
  simp only [homogenize_with_extra_variable, map_sum, map_mul, map_prod, map_pow, ev_const_eq_algebra_map_number_field_approximation_and_witt_vectors, eval_variable_gives_coeff_zero]

private theorem homogenized_power_in_ideal {Φ ζ : Type} [Fintype Φ] {K : Type} [CommRing K]
    [Nontrivial K] (d : ℕ) (G : MvPolynomial Φ K) (hG : G.totalDegree ≤ d) :
    homogenize_with_extra_variable (ζ := ζ) hn d G ^ p ^ (n - 1) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ ⊕ Option Φ => n) K 1 d := by
  have h1 : homogenize_with_extra_variable (ζ := ζ) hn d G ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ ⊕ Option Φ => n) K 1 (d * ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n)) := by
    refine Submodule.sum_mem _ fun α hα => ?_
    have hs := support_exponent_bounded_by_total_degree hG hα
    have hP := product_in_weight_sum (p := p) Finset.univ
      (fun l => (X (single_entry_row (ι := ζ ⊕ Option Φ) (.inr (some l)) 0 hn) :
        computable_with_exp_bound K fun _ : ζ ⊕ Option Φ => n))
      (fun _ => (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) (fun l => α l)
      fun l _ => variable_in_ideal (p := p) hn _
    have hX := pow_mem_valuation_set_graded_ideal_witt_constructions_2 (variable_in_ideal (p := p) (K := K) (ι := ζ ⊕ Option Φ) hn (.inr none))
      (d - ∑ l, α l)
    have gauss_theta_witness := mul_mem_valuation_set_graded_ideal_witt_constructions_2 hP hX
    rw [mul_assoc, C_mul']
    refine Submodule.smul_mem _ _ (valuation_set_monotone_valuation_set_filtration_properties gauss_theta_witness (le_of_eq ?_))
    have e : ((d - ∑ l, α l : ℕ) : ℝ) = d - ∑ l, (α l : ℝ) := by
      rw [Nat.cast_sub hs]
      push_cast
      ring
    rw [e, ← Finset.sum_mul]
    ring
  refine valuation_set_monotone_valuation_set_filtration_properties (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h1 (p ^ (n - 1))) (le_of_eq ?_)
  rw [mul_comm (d : ℝ), ← mul_assoc, prime_power_ratio_eq_one hn, one_mul]

end homogeneity_and_nonvanishing

private theorem scaled_aeval_identity {Φ K S : Type} [Fintype Φ] [CommRing K] [CommRing S] [Algebra K S]
    (G : MvPolynomial Φ K) (d : ℕ) (hG : G.totalDegree ≤ d) (x : Φ → S) (a t : S)
    (hat : a * t = 1) :
    a ^ d * ∑ α ∈ G.support,
      algebraMap K S (G.coeff α) * (∏ l, (x l * t) ^ α l) * t ^ (d - ∑ l, α l) = aeval x G := by
  rw [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hs := support_exponent_bounded_by_total_degree hG hα
  have ht : t ^ (∑ l, α l) * t ^ (d - ∑ l, α l) = t ^ d := by rw [← pow_add, Nat.add_sub_cancel' hs]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  calc _ = algebraMap K S (G.coeff α) * (∏ l, x l ^ α l) *
        (t ^ (∑ l, α l) * t ^ (d - ∑ l, α l)) * a ^ d := by ring
    _ = _ := by rw [ht, mul_assoc _ (t ^ d), ← mul_pow, mul_comm t a, hat, one_pow, mul_one]

private def extend_ring_by_bind {ζ Φ : Type} {n : ℕ} (K : Type) [CommRing K] (R : computable_with_exp_bound K fun _ : ζ => n) :
    computable_with_exp_bound K fun _ : ζ ⊕ Option Φ => n :=
  bind₁ (fun w : tree_node_tree_pullback_submodule (fun _ : ζ => n) => X (single_entry_row (.inl w.1.1) w.1.2 w.2)) R

private theorem extend_eval_restriction {ζ Φ : Type} {p n : ℕ} {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] (z : tree_truncation_data p (ζ ⊕ Option Φ) S) (R : computable_with_exp_bound K fun _ : ζ => n) :
    ev K _ z (extend_ring_by_bind (Φ := Φ) K R) = ev K _ (fun i => z (.inl i)) R := by
  change aeval _ (bind₁ _ R) = aeval _ R
  rw [aeval_bind₁]
  congr 2
  funext w
  exact aeval_X _ _

private theorem extend_preserves_ideal_membership {ζ Φ : Type} {p n : ℕ} [Fact p.Prime] {K : Type} [CommRing K]
    [Nontrivial K] {γ : ℝ} {R : computable_with_exp_bound K fun _ : ζ => n} (hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ K 1 γ) :
    extend_ring_by_bind (Φ := Φ) K R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ ⊕ Option Φ => n) K 1 γ := by
  refine bind_preserves_weight _ (fun w => ?_) hR
  have e : eqn_to_divisor p (single_entry_row (ι := ζ ⊕ Option Φ) (n := n) (.inl w.1.1) w.1.2 w.2) = eqn_to_divisor p w := by
    simp only [eqn_to_divisor, single_entry_row]
  rw [← e]
  exact variable_in_valuation_set _

section h_section_9
variable {Φ η ψ ζ : Type} [Fintype η] (𝒞 : computation_structure Φ η ψ ζ)

private def laurent_monomial_product {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : R :=
  ∏ j, y (.inr (.inl j)) ^ (e j).toNat * y (.inr (.inr j)) ^ (-e j).toNat

private def eval_monomial_pair {R : Type} [CommRing R] (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : R :=
  y (.inl μ.1) * laurent_monomial_product y μ.2

private def eval_powered_monomial_number_field_approximation_and_witt_vectors {R : Type} [CommRing R] (b D : ℕ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) : R :=
  eval_monomial_pair y (𝒞.β f.1) ^ b * y (.inl f.2) ^ D

private def eval_involuted_monomial {R : Type} [CommRing R] (inv : Φ → Φ) (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    ζ ⊕ Option Φ → R :=
  Sum.elim (fun i => (𝒞.z f.1 i).elim 0 (eval_monomial_pair y)) fun o =>
    o.elim 1 (fun l => y (.inl l)) * y (.inl (inv f.2))

private theorem commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3 {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (e : η → ℤ) : φ (laurent_monomial_product y e) = laurent_monomial_product (fun l => φ (y l)) e := by
  simp only [laurent_monomial_product, map_prod, map_mul, map_pow]

private theorem eval_monomial_pair_commutes_with_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R')
    (y : Φ ⊕ η ⊕ η → R) (μ : Φ × (η → ℤ)) : φ (eval_monomial_pair y μ) = eval_monomial_pair (fun l => φ (y l)) μ := by
  simp only [eval_monomial_pair, map_mul, commutes_with_ring_hom_number_field_approximation_and_witt_vectors_3]

private theorem eval_powered_monomial_commutes_with_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (b D : ℕ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) :
    φ (eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b D y f) = eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b D (fun l => φ (y l)) f := by
  simp only [eval_powered_monomial_number_field_approximation_and_witt_vectors, map_mul, map_pow, eval_monomial_pair_commutes_with_ring_hom]

private theorem eval_involuted_monomial_commutes_with_ring_hom {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (inv : Φ → Φ)
    (y : Φ ⊕ η ⊕ η → R) (f : ψ × Φ) (i : ζ ⊕ Option Φ) :
    φ (eval_involuted_monomial 𝒞 inv y f i) = eval_involuted_monomial 𝒞 inv (fun l => φ (y l)) f i := by
  rcases i with i | (_ | l)
  · cases h : 𝒞.z f.1 i <;> simp [eval_involuted_monomial, h, eval_monomial_pair_commutes_with_ring_hom]
  · simp [eval_involuted_monomial]
  · simp [eval_involuted_monomial]

private theorem unit_product_formula {W : Type} [CommRing W] (v : Φ → W) (u : η → Wˣ) (e : η → ℤ) :
    laurent_monomial_product (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) e =
      ((∏ j, u j ^ e j : Wˣ) : W) := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Sum.elim_inr, Sum.elim_inl]
  conv_rhs => rw [← Int.toNat_sub_toNat_neg (e j)]
  rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val]

private theorem eval_powered_monomial_unit_formula {W : Type} [CommRing W] (b D : ℕ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b D (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.eval_powered_monomial_monomial_evaluation_computations b D v u f := by
  simp only [eval_powered_monomial_number_field_approximation_and_witt_vectors, eval_monomial_pair, unit_product_formula, Sum.elim_inl, computation_structure.eval_powered_monomial_monomial_evaluation_computations, computation_structure.power_param,
    eval_monomial_number_field_approximation_and_witt_vectors]

private theorem eval_involuted_monomial_unit_formula {W : Type} [CommRing W] (inv : Φ → Φ) (v : Φ → W) (u : η → Wˣ)
    (f : ψ × Φ) :
    eval_involuted_monomial 𝒞 inv (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) f =
      𝒞.eval_sum_elim inv v u f := by
  have hm : eval_monomial_pair (Sum.elim v (Sum.elim (fun j => (u j : W)) fun j => ((u j)⁻¹ : Wˣ))) =
      eval_monomial_number_field_approximation_and_witt_vectors v u :=
    funext fun μ => by simp only [eval_monomial_pair, unit_product_formula, Sum.elim_inl, eval_monomial_number_field_approximation_and_witt_vectors]
  funext i
  rcases i with i | o
  · simp only [eval_involuted_monomial, computation_structure.eval_sum_elim, computation_structure.indicator_map, Sum.elim_inl, hm]
  · simp only [eval_involuted_monomial, computation_structure.eval_sum_elim, Sum.elim_inr, Sum.elim_inl]

end h_section_9

private theorem ideal_condition_ring_hom {γ A B : Type} [CommRing A] [CommRing B]
    {I : Ideal (MvPolynomial γ ℤ)} (φ : A →+* B) {c : γ → A} (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) :
    ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I fun g => φ (c g) := by
  intro g hg
  have e := comp_aeval_apply (f := c) φ.toIntAlgHom g
  rw [hc g hg, map_zero] at e
  exact e.symm

private theorem constant_coeff_product_is_one {γ Φ : Type} {s : ℕ} {𝓜 : auxiliary_polynomial_system_height_bound_transcendence γ s Φ Unit}
    {I : Ideal (MvPolynomial γ ℤ)} (hM : implicit_function_property 𝓜 I) {p : ℕ} [Fact p.Prime]
    {c : γ → WittVector p (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)} (hc : ideal_vanishes_at_point_diophantine_approximation_framework_2_2 I c) {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S]
    {T : tree_truncation_data p (Fin s) S} {Θ : WittVector p S} {v : tree_truncation_data p Φ S} (h : witt_vector_condition_number_field_approximation_and_witt_vectors 𝓜 p c T Θ v) (l : Φ) :
    (v l).coeff 0 * (v (𝓜.inv l)).coeff 0 = 1 := by
  have e := (hM (WittVector p S) _ T Θ v
    (ideal_condition_ring_hom (WittVector.map (algebraMap (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S)) hc) h.1 h.2.1 h.2.2).2.1 l
  rw [← WittVector.mul_coeff_zero, e, WittVector.one_coeff_zero]

private theorem witt_vector_const_coeff_mul_pow {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    (x y : WittVector p S) (b D : ℕ) : (x ^ b * y ^ D).coeff 0 = x.coeff 0 ^ b * y.coeff 0 ^ D := by
  simp only [← WittVector.constantCoeff_apply, map_mul, map_pow]

private theorem witt_vector_truncate_determines_const_coeff {p n : ℕ} [Fact p.Prime] (hn : 0 < n) {S : Type}
    [CommRing S] {x y : WittVector p S} (h : WittVector.truncate n x = WittVector.truncate n y) :
    x.coeff 0 = y.coeff 0 := by
  have := congrArg (fun t => TruncatedWittVector.coeff ⟨0, hn⟩ t) h
  simpa [WittVector.coeff_truncate] using this

theorem witt_vector_bounded_degree_from_separation_and_transfer : implication_from_number_field_approximation_and_witt_vectors_3 := by
  intro hComp g_not_in_ideal γ Φ η ψ ζ _ _ _ s 𝓜 I 𝒞 n g k b hV hn p _ c hc h_log_height_7
  classical
  obtain ⟨m, h_periodicity, hF, hA, local_approx_transfer, theta_value, vr, Γ, hrep, hcov⟩ := hComp γ Φ s 𝓜 I n g hV hn p c hc
  have hM : implicit_function_property 𝓜 I := hV.1
  have zero_character_bounded_denominator : p ^ (n - 1) ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  unfold bounded_degree_existence_number_field_approximation_and_witt_vectors at h_log_height_7
  choose Q hQ using fun i => h_log_height_7 (h_periodicity i) (local_approx_transfer i) (theta_value i) (vr i) (hrep i).1 (hrep i).2.1
  choose R hR using fun i f => (hQ i).2.2 f
  let P : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n Φ := ∑ j, lift_to_power_ring hn (Γ j) ^ p ^ (n - 1) * Q j ^ b
  let elementary_transform_set : ψ × Φ → computable_with_exp_bound (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) fun _ : ζ ⊕ Option Φ => n := fun f =>
    ∑ j, homogenize_with_extra_variable (ζ := ζ) hn (2 * g) (Γ j) ^ p ^ (n - 1) *
      extend_ring_by_bind (Φ := Φ) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (R j f.1) ^ b
  have hPdeg : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((b * k + 2 * g : ℕ) : ℝ) :=
    Submodule.sum_mem _ fun j _ => valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (lift_power_in_ideal hn (Γ j) (2 * g) (hrep j).2.2.1) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (hQ j).1 b))
      (le_of_eq (by push_cast; ring))
  have h_sign_order_bounds : ∀ f, elementary_transform_set f ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ζ ⊕ Option Φ => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 ((b * k + 2 * g : ℕ) : ℝ) := fun f =>
    Submodule.sum_mem _ fun j _ => valuation_set_monotone_valuation_set_filtration_properties (mul_mem_valuation_set_graded_ideal_witt_constructions_2
      (homogenized_power_in_ideal hn (2 * g) (Γ j) (hrep j).2.2.1)
      (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (extend_preserves_ideal_membership (hR j f.1).1) b)) (le_of_eq (by push_cast; ring))
  have form_eval_eq : ∀ {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (v : tree_truncation_data p Φ S), ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v P =
      ∑ j, aeval (fun l => (v l).coeff 0) (Γ j) ^ p ^ (n - 1) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v (Q j) ^ b := by
    intro S _ _ v
    simp only [P, map_sum, map_mul, map_pow, lift_eval_equals_aeval]
  have h_ev_eq : ∀ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (vr i) P =
      aeval (fun l => (vr i l).coeff 0) (Γ i) ^ p ^ (n - 1) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (vr i) (Q i) ^ b := by
    intro i
    rw [form_eval_eq, Finset.sum_eq_single i]
    · intro j _ hj
      have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [h0, zero_pow zero_character_bounded_denominator, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have h_ev_nonzero : ∀ i, ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (vr i) P ≠ 0 := fun i => by
    rw [h_ev_eq]
    exact mul_ne_zero (pow_ne_zero _ (((hrep i).2.2.2 i).2 rfl)) (pow_ne_zero _ (hQ i).2.1)
  have pred_trace : ∀ (Ω' : Type) [Field Ω'] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω'] (v' : tree_truncation_data p Φ Ω') (i : Fin m)
      (χ : h_periodicity i →ₐ[algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p] Ω'), (∀ f, ∀ j < n, χ ((vr i f).coeff j) = (v' f).coeff j) →
      ∀ l, WittVector.truncate n (WittVector.map (χ : h_periodicity i →+* Ω') (vr i l)) =
        WittVector.truncate n (v' l) := by
    intro Ω' _ _ v' i χ hχ l
    refine TruncatedWittVector.ext fun j => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
    exact hχ l j j.2
  have h_ideal_neq : nonvanishing_under_injective_eval 𝓜 p n c P := by
    intro Ω' _ _ T' tiling_type v' hW hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' tiling_type v' hW hinj
    have hz : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ => n) (tree_truncation_data.map (χ : h_periodicity i →+* Ω') (vr i)) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ v' :=
      ev_truncate_congruence fun l => pred_trace Ω' v' i χ hχ l
    rw [← hz, ← ev_map_commute]
    exact (map_ne_zero_iff χ (RingHom.injective (χ : h_periodicity i →+* Ω'))).2 (h_ev_nonzero i)
  let U := teichm_ller_lift p (fun _ : Φ ⊕ η ⊕ η => n) (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)
  let Diff : ψ × Φ → witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Φ ⊕ η ⊕ η) := fun f =>
    ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ => n) (fun l => U (.inl l)) P -
      (eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b (2 * g) U f).coeff 0 ^ p ^ (n - 1) * ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (eval_involuted_monomial 𝒞 𝓜.inv U f) (elementary_transform_set f)
  have h_theta_diff : ∀ f {S : Type} [CommRing S] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) S] (x : tree_truncation_data p (Φ ⊕ η ⊕ η) S),
      ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ x (Diff f) = ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) P -
        (eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b (2 * g) x f).coeff 0 ^ p ^ (n - 1) *
          ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (eval_involuted_monomial 𝒞 𝓜.inv x f) (elementary_transform_set f) := by
    intro f S _ _ x
    set φ := ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ ⊕ η ⊕ η => n) x with hφ
    have hU : ∀ l, WittVector.truncate n
        (WittVector.map (φ : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Φ ⊕ η ⊕ η) →+* S) (U l)) = WittVector.truncate n (x l) :=
      fun l => truncate_map_ev_teichmuller (dep := fun _ : Φ ⊕ η ⊕ η => n) (K := algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) x l
    have h1 : φ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ => n) (fun l => U (.inl l)) P) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (fun l => x (.inl l)) P := by
      rw [ev_map_commute]
      exact DFunLike.congr_fun (ev_truncate_congruence fun l => hU (.inl l)) P
    have h2 : φ ((eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b (2 * g) U f).coeff 0) = (eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b (2 * g) x f).coeff 0 := by
      have e1 := WittVector.map_coeff (φ : witt_mv_polynomial (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) n (Φ ⊕ η ⊕ η) →+* S)
        (eval_powered_monomial_number_field_approximation_and_witt_vectors 𝒞 b (2 * g) U f) 0
      rw [RingHom.coe_coe] at e1
      rw [← e1, eval_powered_monomial_commutes_with_ring_hom]
      refine witt_vector_truncate_determines_const_coeff hn ?_
      rw [eval_powered_monomial_commutes_with_ring_hom 𝒞 (WittVector.truncate n), eval_powered_monomial_commutes_with_ring_hom 𝒞 (WittVector.truncate n)]
      simp only [hU]
    have h3 : φ (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (eval_involuted_monomial 𝒞 𝓜.inv U f) (elementary_transform_set f)) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (eval_involuted_monomial 𝒞 𝓜.inv x f) (elementary_transform_set f) := by
      rw [ev_map_commute]
      refine DFunLike.congr_fun (ev_truncate_congruence fun i => ?_) (elementary_transform_set f)
      change WittVector.truncate n (WittVector.map _ (eval_involuted_monomial 𝒞 𝓜.inv U f i)) = _
      rw [eval_involuted_monomial_commutes_with_ring_hom, eval_involuted_monomial_commutes_with_ring_hom 𝒞 (WittVector.truncate n),
        eval_involuted_monomial_commutes_with_ring_hom 𝒞 (WittVector.truncate n)]
      simp only [hU]
    simp only [Diff, map_sub, map_mul, map_pow, h1, h2, h3]
  refine ⟨P, hPdeg, h_ideal_neq, fun f => ⟨elementary_transform_set f, h_sign_order_bounds f, ?_⟩⟩
  intro S _ _ T Θ v u hW
  have hgen : ∀ (Ω' : Type) [Field Ω'] [Algebra (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) Ω'] T' tiling_type (v' : tree_truncation_data p Φ Ω')
      (u' : η → (WittVector p Ω')ˣ), witt_vector_condition_number_field_approximation_and_witt_vectors 𝓜 p c T' tiling_type v' →
      Function.Injective (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Fin s => n) T') → ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim v'
        (Sum.elim (fun j => u' j) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) (Diff f) = 0 := by
    intro Ω' _ _ T' tiling_type v' u' hW' hinj
    obtain ⟨i, χ, hχ⟩ := hcov Ω' T' tiling_type v' hW' hinj
    let _ : Algebra (h_periodicity i) Ω' := (χ : h_periodicity i →+* Ω').toAlgebra
    have : IsScalarTower (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_periodicity i) Ω' :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hx : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : Φ ⊕ η ⊕ η => n) (Sum.elim v'
        (Sum.elim (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) =
        ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (Sum.elim (tree_truncation_data.map (algebraMap (h_periodicity i) Ω') (vr i)) (Sum.elim
          (fun j => (u' j : WittVector p Ω')) fun j => ((u' j)⁻¹ : (WittVector p Ω')ˣ))) := by
      refine ev_truncate_congruence fun l => ?_
      rcases l with l | l
      · exact (pred_trace Ω' v' i χ hχ l).symm
      · rfl
    rw [hx, h_theta_diff, sub_eq_zero, eval_powered_monomial_unit_formula, eval_involuted_monomial_unit_formula]
    simp only [Sum.elim_inl]
    have coeff_zero_eq_4 : ∀ l, (tree_truncation_data.map (algebraMap (h_periodicity i) Ω') (vr i) l).coeff 0 =
        algebraMap (h_periodicity i) Ω' ((vr i l).coeff 0) := fun l => WittVector.map_coeff _ _ _
    have hinv : (tree_truncation_data.map (algebraMap (h_periodicity i) Ω') (vr i) f.2).coeff 0 *
        (tree_truncation_data.map (algebraMap (h_periodicity i) Ω') (vr i) (𝓜.inv f.2)).coeff 0 = 1 := by
      rw [coeff_zero_eq_4, coeff_zero_eq_4, ← map_mul, constant_coeff_product_is_one hM hc (hrep i).1, map_one]
    have hΓ : ∀ j, aeval (fun l => (tree_truncation_data.map (algebraMap (h_periodicity i) Ω') (vr i) l).coeff 0) (Γ j) =
        algebraMap (h_periodicity i) Ω' (aeval (fun l => (vr i l).coeff 0) (Γ j)) := fun j => by
      simp only [coeff_zero_eq_4]
      exact aeval_algebraMap_apply Ω' (fun l => (vr i l).coeff 0) (Γ j)
    rw [form_eval_eq, computation_structure.eval_powered_monomial_monomial_evaluation_computations, witt_vector_const_coeff_mul_pow]
    simp only [elementary_transform_set, map_sum, map_mul, map_pow, homogenized_eval_expansion, extend_eval_restriction, Finset.mul_sum,
      computation_structure.eval_sum_elim, Sum.elim_inr, Sum.elim_inl, Option.elim, WittVector.mul_coeff_zero, one_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ∀ (a y H R : Ω'), (a ^ b * y ^ (2 * g)) ^ p ^ (n - 1) * (H ^ p ^ (n - 1) * R ^ b) =
        (y ^ (2 * g) * H) ^ p ^ (n - 1) * (a ^ p ^ (n - 1) * R) ^ b from fun a y H R => by ring,
      scaled_aeval_identity (Γ j) (2 * g) (hrep j).2.2.1 _ _ _ hinv]
    by_cases hj : j = i
    · subst hj
      have e : ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (tree_truncation_data.map (algebraMap (h_periodicity j) Ω') (vr j)) (Q j) =
          algebraMap (h_periodicity j) Ω' (ev (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (vr j) (Q j)) :=
        (ev_map_commute (IsScalarTower.toAlgHom (algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (h_periodicity j) Ω') (vr j) (Q j)).symm
      rw [e, (hR j f.1).2 Ω' u', witt_vector_coefficient_evaluation]
    · have h0 : aeval (fun l => (vr i l).coeff 0) (Γ j) = 0 := by
        by_contra h
        exact hj (((hrep j).2.2.2 i).1 h)
      rw [hΓ j, h0, map_zero, zero_pow zero_character_bounded_denominator, zero_mul, zero_mul]
  have hz := g_not_in_ideal γ Φ η s 𝓜 I hM p n c (Diff f) hc hn hgen S T Θ v u hW
  rw [h_theta_diff, sub_eq_zero, eval_powered_monomial_unit_formula, eval_involuted_monomial_unit_formula] at hz
  simp only [Sum.elim_inl] at hz
  rw [witt_vector_coefficient_evaluation]
  exact hz

end bounded_height_framework.V.four_distinct_indices
