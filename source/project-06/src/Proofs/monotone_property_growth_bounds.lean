module
public import Proofs.subspace_theorem_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
open diophantine_approximation_height_bounds NumberField Height Module bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding bounded_height_framework.V.height_bound_framework_2 bounded_height_framework.V.height_bound_framework_2.transcendence_height_bounds bounded_height_framework.V.extended_scheme_height_properties smooth_proper_scheme_over_field

theorem eval_vanishes_monotone {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F} (ht : has_small_degree_annihilator e t) :
    has_small_degree_annihilator e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, boolean_component_weight⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, boolean_component_weight⟩

theorem property_monotone_degree_transcendence_basis_existence_3_3 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : bounded_dependence_with_constant g y x) : bounded_dependence_with_constant g' y x :=
  eval_vanishes_monotone h hx

theorem condition_antitone_in_exponent {e e' : ℕ} (h : e ≤ e') {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : pointed_stalk_hom K F}
    (hz : exponent_bound_membership e' y z) : exponent_bound_membership e y z :=
  fun f hf => hz f (property_monotone_degree_transcendence_basis_existence_3_3 h hf)

theorem size_monotone_inductive_step_arithmetic {k : Type} [Field k] [NumberField k] {V : smooth_proper_scheme_over_field k} {q s : ℕ} {𝒜 : V.covering_data_divisor_valuation_covering_data q s} {g g' : ℕ}
    (h : g ≤ g') (h𝒜 : 𝒜.size_bound_class g) : 𝒜.size_bound_class g' :=
  ⟨h𝒜.1.trans h, fun i j => property_monotone_degree_transcendence_basis_existence_3_3 h (h𝒜.2 i j)⟩

theorem derivation_property_monotone_up {K ι : Type} [Field K] [CharZero K] {n : ℕ} {g g' : ℕ} (h : g ≤ g') {τ : Fin n → K}
    {shift_deriv : Fin n → Derivation ℚ K K} {t : ι → K} {b : K} (hb : derivation_wronskian_valuation_condition g τ shift_deriv t b) : derivation_wronskian_valuation_condition g' τ shift_deriv t b := by
  intro O hO
  obtain ⟨u, hu, boolean_component_weight⟩ := hb O hO
  exact ⟨u, fun i => property_monotone_degree_transcendence_basis_existence_3_3 h (hu i), boolean_component_weight⟩

theorem growth_function_lower_bound_b {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (b : ℕ) : b + 1 ≤ G b :=
  ((by omega : b + 1 ≤ b + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem basic_pair_val_eq_real {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem valuation_val_mul {K F : Type} [Field K] [Field F] (z : pointed_stalk_hom K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [basic_pair_val_eq_real z ha, basic_pair_val_eq_real z hb, basic_pair_val_eq_real z (mul_mem ha hb), ← map_mul]
  rfl

theorem valuation_nonzero_on_units_height_bound_algebraic_independence_2 {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) {n : ℕ} {K F : Type} [Field K] [CharZero K]
    [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {z : pointed_stalk_hom K F} {g : ℕ} (hz : exponent_bound_membership (G g) y z)
    {c : K} (hc : bounded_dependence_with_constant g y c) (h0 : c ≠ 0) :
    c ∈ z.A ∧ c⁻¹ ∈ z.A ∧ z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 := by
  have hci : bounded_dependence_with_constant (G g) y c⁻¹ :=
    ((hS.1 ⟨K, Fin n, y, hy⟩ g c c hc hc).2.2.2.1 :)
  have preservation : c ∈ z.A := hz c (property_monotone_degree_transcendence_basis_existence_3_3 ((Nat.le_succ g).trans (growth_function_lower_bound_b hG g)) hc)
  have h_inverse_in_set : c⁻¹ ∈ z.A := hz _ hci
  have h1 : z.val c * z.val c⁻¹ = 1 := by
    rw [← valuation_val_mul z preservation h_inverse_in_set, mul_inv_cancel₀ h0]
    rw [basic_pair_val_eq_real z (one_mem _)]
    exact map_one z.φ
  exact ⟨preservation, h_inverse_in_set, (inv_eq_of_mul_eq_one_right h1).symm, left_ne_zero_of_mul_eq_one h1⟩

theorem ratio_and_product_approximation {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) (hS : size_bound_class.entropy_admissibility G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {κ φ h : K} (hκ : bounded_dependence_with_constant g y κ)
    (hφ : bounded_dependence_with_constant g y φ) (hh : bounded_dependence_with_constant g y h) :
    bounded_dependence_with_constant (G (G g)) y (κ / φ) ∧ bounded_dependence_with_constant (G (G (G g))) y (κ / φ * h) := by
  let E : alg_indep_data_algebraic_independence_bounding := ⟨K, Fin n, y, hy⟩
  have hg : g ≤ G g := (Nat.le_succ g).trans (growth_function_lower_bound_b hG g)
  have h_thousand_le : G g ≤ G (G g) := (Nat.le_succ _).trans (growth_function_lower_bound_b hG _)
  have h_phi : bounded_dependence_with_constant (G g) y φ⁻¹ := ((hS.1 E g φ φ hφ hφ).2.2.2.1 :)
  have log_height_division_bound : bounded_dependence_with_constant (G (G g)) y (κ / φ) := by
    rw [div_eq_mul_inv]
    exact ((hS.1 E (G g) κ φ⁻¹ (property_monotone_degree_transcendence_basis_existence_3_3 hg hκ) h_phi).2.1 :)
  exact ⟨log_height_division_bound, ((hS.1 E (G (G g)) (κ / φ) h log_height_division_bound (property_monotone_degree_transcendence_basis_existence_3_3 (hg.trans h_thousand_le) hh)).2.1 :)⟩

end bounded_height_framework.distance_completeness.schwarz_lemma_height_bounds
