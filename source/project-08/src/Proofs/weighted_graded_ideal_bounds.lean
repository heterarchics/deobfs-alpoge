import Proofs.tower_equidistribution_conjectures

open scoped BigOperators NNReal
noncomputable section
namespace bounded_height_framework.power_of_two_bounds_2
open entropy_decomposition_determinant entropy_decomposition_determinant.matroid_structure_entropy_decomposition_determinant_2 MvPolynomial
open entropy_decomposition_determinant.module_map_teichmuller (boolean_formula)
open entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup (alg_closure_zmod_p_unitary_approximation_setup main_structure_unitary_approximation_setup sieve_parameter_conditions alg_hom_rename gen_set_at_j)
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions (grid_index_type tree_node_tree_pullback_submodule computable_with_exp_bound filtration_submodule_graded_ideal_witt_constructions filtration_dual dual_annihilator_of_submodule weighted_finsupp_weight_graded_ideal_witt_constructions weight_le_submodule_graded_ideal_witt_constructions_3 weight_ge_submodule_graded_ideal_witt_constructions_3 lifting_structure_graded_ideal_witt_constructions weight_lt_submodule_graded_ideal_witt_constructions_2 comap_submodule_graded_ideal_witt_constructions indicator_function_graded_ideal_witt_constructions int_to_witt_vector)

section Degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ}

private theorem weight_decompose_as_singleton_sum [Fintype ι] [DecidableEq ι] (ω : ι → ℝ) (a : grid_index_type dep) :
    weighted_finsupp_weight_graded_ideal_witt_constructions p ω a = ∑ l, ω l * weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a := by
  simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_eq_single β.1.1 (fun l _ hl => by simp [indicator_function_graded_ideal_witt_constructions, Ne.symm hl]) (by simp)]
  simp only [indicator_function_graded_ideal_witt_constructions, Finset.mem_singleton, ↓reduceIte, nsmul_eq_mul]
  ring

private theorem unit_weight_nonneg (a : grid_index_type dep) : 0 ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a := by
  simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  exact Finset.sum_nonneg fun β _ => by positivity

private theorem unit_weight_pos_nonzero [Fact p.Prime] {a : grid_index_type dep} (ha : a ≠ 0) : 0 < weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, nsmul_eq_mul]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.2 ha
  refine Finset.sum_pos (fun β hβ => ?_) ⟨β, hβ⟩
  have : 0 < a β := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hβ)
  positivity

private theorem norm_ball_mul_closed {K : Type} [CommRing K] {N : ℝ} (φ : computable_with_exp_bound K dep) {g : computable_with_exp_bound K dep}
    (hg : g ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N) : φ * g ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N := by
  have hs : IsUpperSet {a : grid_index_type dep | N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a} := fun a b hab ha => by
    obtain ⟨c, rfl⟩ := exists_add_of_le hab
    change N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 (a + c)
    simp only [weighted_finsupp_weight_graded_ideal_witt_constructions, map_add]
    exact (show N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a from ha).trans (le_add_of_nonneg_right (unit_weight_nonneg c))
  exact (restrictSupportIdeal K _ hs).mul_mem_left φ hg

private theorem norm_ball_div_closed [Fact p.Prime] {K : Type} [CommRing K] {N : ℝ} {u g : computable_with_exp_bound K dep}
    (hu : constantCoeff u = 1) (h : u * g ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N) : g ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep K 1 N := by
  classical
  rw [weight_ge_submodule_graded_ideal_witt_constructions_3, mem_restrictSupport_iff] at h ⊢
  by_contra kernel_nonzero
  obtain ⟨a, ha, haN⟩ := Set.not_subset.1 kernel_nonzero
  obtain ⟨c, hc, exists_orthogonal_nilpotent_element⟩ := (g.support.filter fun a => weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a < N).exists_min_image (weighted_finsupp_weight_graded_ideal_witt_constructions p 1)
    ⟨a, Finset.mem_filter.2 ⟨ha, lt_of_not_ge haN⟩⟩
  obtain ⟨hcg, pow_le_house_pow⟩ := Finset.mem_filter.1 hc
  have h0 : (u * g).coeff c = 0 := by
    by_contra h1
    exact absurd (h (mem_support_iff.2 h1)) (not_le.2 pow_le_house_pow)
  rw [coeff_mul, Finset.sum_eq_single (0, c)] at h0
  · rw [← constantCoeff_eq, hu, one_mul] at h0
    exact mem_support_iff.1 hcg h0
  · rintro ⟨x, y⟩ hxy hne'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxy
    have hx : x ≠ 0 := by
      rintro rfl
      exact hne' (by simp_all)
    by_cases hy : g.coeff y = 0
    · rw [hy, mul_zero]
    · have bound_add_diophantine_approximation_bounds_7 : weighted_finsupp_weight_graded_ideal_witt_constructions p 1 (x + y) = weighted_finsupp_weight_graded_ideal_witt_constructions p 1 x + weighted_finsupp_weight_graded_ideal_witt_constructions p 1 y := map_add (Finsupp.weight _) x y
      have hlt : weighted_finsupp_weight_graded_ideal_witt_constructions p 1 y < weighted_finsupp_weight_graded_ideal_witt_constructions p 1 c := by
        rw [← hxy]
        change weighted_finsupp_weight_graded_ideal_witt_constructions p 1 y < weighted_finsupp_weight_graded_ideal_witt_constructions p 1 (x + y)
        linarith [unit_weight_pos_nonzero (p := p) hx]
      exact absurd (exists_orthogonal_nilpotent_element y (Finset.mem_filter.2 ⟨mem_support_iff.2 hy, hlt.trans pow_le_house_pow⟩))
        (not_le.2 hlt)
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add c)) h'

variable [Fintype ι] [DecidableEq ι]

private theorem weighted_expansion_formula (ω : ι → ℝ) (t : tree_node_tree_pullback_submodule dep → ℕ) :
    weighted_degree_sum_power_of_two_bounds p ω t = ∑ l, ω l * ∑ β ∈ gen_set_at_j dep {l}, normalized_monomial_degree p t β := by
  simp only [weighted_degree_sum_power_of_two_bounds, gen_set_at_j, Finset.mul_sum, Finset.mem_singleton]
  rw [← Finset.sum_fiberwise Finset.univ (fun β : tree_node_tree_pullback_submodule dep => β.1.1)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun β hβ => ?_
  rw [(Finset.mem_filter.1 hβ).2]

private theorem weighted_functional_equality {a : grid_index_type dep} {t : tree_node_tree_pullback_submodule dep → ℕ}
    (h : ∀ l, weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions {l}) a = ∑ β ∈ gen_set_at_j dep {l}, normalized_monomial_degree p t β) (ω : ι → ℝ) :
    weighted_finsupp_weight_graded_ideal_witt_constructions p ω a = weighted_degree_sum_power_of_two_bounds p ω t := by
  rw [weight_decompose_as_singleton_sum, weighted_expansion_formula]
  exact Finset.sum_congr rfl fun l _ => by rw [h l]

private theorem indicator_weight_expansion (T : Finset ι) (t : tree_node_tree_pullback_submodule dep → ℕ) :
    weighted_degree_sum_power_of_two_bounds p (indicator_function_graded_ideal_witt_constructions T) t = ∑ β ∈ gen_set_at_j dep T, normalized_monomial_degree p t β := by
  simp [weighted_degree_sum_power_of_two_bounds, gen_set_at_j, indicator_function_graded_ideal_witt_constructions, Finset.sum_filter]
end Degrees

section short_element_data
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {Z : algebraic_framework p dep} {h : ℕ}

private def dual_pairing_element (ρ : Z.short_element_data h) (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) (v : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) :
    computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange (fun g : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra => f (g.1 v)) (by simp) ρ.π)

private theorem dual_pairing_coeff_extract (ρ : Z.short_element_data h) (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W)
    (v : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) (a : grid_index_type dep) : (dual_pairing_element ρ f v).coeff a = f ((ρ.π a).1 v) := rfl

private theorem dual_pairing_additive_power_of_two_bounds (ρ : Z.short_element_data h) (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W)
    (v w : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) :
    dual_pairing_element ρ f (v + w) = dual_pairing_element ρ f v + dual_pairing_element ρ f w := by
  ext a
  simp [dual_pairing_coeff_extract]

private theorem dual_pairing_smul (ρ : Z.short_element_data h) (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) (c : alg_closure_zmod_p_unitary_approximation_setup p)
    (v : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) : dual_pairing_element ρ f (c • v) = C c * dual_pairing_element ρ f v := by
  ext a
  simp [dual_pairing_coeff_extract, coeff_C_mul]

private theorem dual_pairing_hecke_action_bound (ρ : Z.short_element_data h) (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W)
    (v : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) {N : ℝ} (hN : N ≤ h) (β : tree_node_tree_pullback_submodule dep) :
    dual_pairing_element ρ f ((Z.ϱ (X β)).1 v) - X β * dual_pairing_element ρ f v ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N := by
  classical
  rw [weight_ge_submodule_graded_ideal_witt_constructions_3, mem_restrictSupport_iff]
  intro a ha
  by_contra hlt
  refine mem_support_iff.1 ha ?_
  have hl := congrArg (fun g : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra => f (g.1 v))
    (ρ.linear β a ((le_of_lt (not_le.1 hlt)).trans hN))
  simp only [Subalgebra.coe_mul, Module.End.mul_apply] at hl
  rw [coeff_sub, dual_pairing_coeff_extract, hl, coeff_X_mul']
  by_cases hβ : a β = 0
  · simp [hβ]
  · simp [hβ, dual_pairing_coeff_extract]

private theorem shift_difference_in_unit_ball (ρ : Z.short_element_data h) (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) {N : ℝ}
    (hN : N ≤ h) (φ : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep) :
    ∀ v, dual_pairing_element ρ f ((Z.ϱ φ).1 v) - φ * dual_pairing_element ρ f v ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N := by
  induction φ using MvPolynomial.induction_on with
  | C c =>
    intro v
    have hc : Z.ϱ (C c) = algebraMap (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra c := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Z.ϱ.commutes c
    rw [hc, show (algebraMap (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.algEndoSubalgebra c).1 v = c • v from rfl, dual_pairing_smul,
      sub_self]
    exact zero_mem _
  | add φ ψ hφ hψ =>
    intro v
    rw [map_add, Subalgebra.coe_add, LinearMap.add_apply, dual_pairing_additive_power_of_two_bounds]
    convert add_mem (hφ v) (hψ v) using 1
    ring
  | mul_X φ β hφ =>
    intro v
    rw [map_mul, Subalgebra.coe_mul, Module.End.mul_apply]
    convert add_mem (hφ ((Z.ϱ (X β)).1 v)) (norm_ball_mul_closed φ (dual_pairing_hecke_action_bound ρ f v hN β))
      using 1
    ring

private theorem pi_vanishes_on_shift_difference {π : ∀ N : ℝ, computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₗ[alg_closure_zmod_p_unitary_approximation_setup p] filtration_dual p dep (alg_closure_zmod_p_unitary_approximation_setup p) N}
    {E : (ι → ℤ) → computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep} (hd : lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π E) (ρ : Z.short_element_data h)
    (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) {N : ℝ} (hN : N ≤ h) (h_intro_31 : N ≤ p) (φ : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep)
    (v : Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) : π N (dual_pairing_element ρ f ((Z.ϱ φ).1 v)) = π N (φ * dual_pairing_element ρ f v) := by
  rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, hd.ker N h_intro_31]
  exact shift_difference_in_unit_ball ρ f hN φ v

private theorem evaluation_in_restrict_support (ρ : Z.short_element_data h) (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W)
    {s : Set (tree_node_tree_pullback_submodule dep → ℕ)} {x : Unit → Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W} (hx : x ∈ (Z.G.sub_2 s).1) {Q : Set (grid_index_type dep)}
    (hQ : ∀ a, ∀ t ∈ s, (∀ ω : ι → ℝ, weighted_finsupp_weight_graded_ideal_witt_constructions p ω a = weighted_degree_sum_power_of_two_bounds p ω t) → a ∈ Q) :
    dual_pairing_element ρ f (x ()) ∈ restrictSupport (alg_closure_zmod_p_unitary_approximation_setup p) Q := by
  classical
  rw [mem_restrictSupport_iff]
  intro a ha
  by_contra h_log_deriv
  refine mem_support_iff.1 ha ?_
  have h0 : ρ.π a * Z.G.probability_x s = 0 := by
    simp only [entropy_decomposition_determinant.module_map_teichmuller.unitary_approximation_setup.orthogonal_idempotent_decomposition_unitary_approximation_setup.probability_x, Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    split_ifs with ht
    · by_contra kernel_nonzero
      exact h_log_deriv (hQ a t ht (weighted_functional_equality (ρ.degree a t kernel_nonzero)))
    · rw [mul_zero]
  obtain ⟨y, -, rfl⟩ := Submodule.mem_map.1 hx
  rw [dual_pairing_coeff_extract]
  change f ((ρ.π a).1 ((Z.G.probability_x s).1 (y ()))) = 0
  rw [← Module.End.mul_apply, ← Subalgebra.coe_mul, h0]
  simp

private theorem pi_vanishes_on_large_support_element {π : ∀ N : ℝ, computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₗ[alg_closure_zmod_p_unitary_approximation_setup p] filtration_dual p dep (alg_closure_zmod_p_unitary_approximation_setup p) N}
    {E : (ι → ℤ) → computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep} (hd : lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π E) (ρ : Z.short_element_data h)
    (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W) {N : ℝ} (h_intro_31 : N ≤ p) {x : Unit → Z.N.tomatroid_structure_entropy_decomposition_determinant_2.W}
    (hx : x ∈ (Z.G.sub_2 {t | N ≤ weighted_degree_sum_power_of_two_bounds p 1 t}).1) : π N (dual_pairing_element ρ f (x ())) = 0 := by
  rw [← LinearMap.mem_ker, hd.ker N h_intro_31]
  exact evaluation_in_restrict_support ρ f hx fun a t ht hat => by
    change N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a
    rw [hat 1]
    exact ht
end short_element_data

section evaluation_continuity_factorization
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
  {π : ∀ N : ℝ, computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep →ₗ[alg_closure_zmod_p_unitary_approximation_setup p] filtration_dual p dep (alg_closure_zmod_p_unitary_approximation_setup p) N} {E : (ι → ℤ) → computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep}

private theorem pi_vanishes_on_basis_times_filtration (hd : lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π E) {N : ℝ} (h_intro_31 : N ≤ p)
    (z : ι → ℤ) (T : Finset ι) (θ : ℝ) {g : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep} (hg : g ∈ weight_le_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (indicator_function_graded_ideal_witt_constructions T) θ)
    {F : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep}
    (hF : F ∈ filtration_submodule_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) N) (h_normalized_ratio : F ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) (indicator_function_graded_ideal_witt_constructions T) θ) :
    π N (E z * g) ⟨F, hF⟩ = 0 := by
  have hmem : π N (E z * g) ∈
      dual_annihilator_of_submodule p dep (alg_closure_zmod_p_unitary_approximation_setup p) N (comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) (indicator_function_graded_ideal_witt_constructions T) θ) := by
    rw [← hd.lifting_bound N h_intro_31 z T θ]
    exact Submodule.mem_map_of_mem
      (Submodule.mem_map_of_mem (f := LinearMap.mulLeft (alg_closure_zmod_p_unitary_approximation_setup p) (E z)) hg)
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ h_normalized_ratio

private theorem pi_vanishes_on_filtration_pairing (hd : lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π E) {N : ℝ} (h_intro_31 : N ≤ p)
    (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l) (γ : ℝ) {g : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep} (hg : g ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) τ γ)
    {F : computable_with_exp_bound (alg_closure_zmod_p_unitary_approximation_setup p) dep}
    (hF : F ∈ filtration_submodule_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) N) (pow_ne_zero_2 : F ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) τ γ) : π N g ⟨F, hF⟩ = 0 := by
  have hmem : π N g ∈ dual_annihilator_of_submodule p dep (alg_closure_zmod_p_unitary_approximation_setup p) N (weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) τ γ) := by
    rw [← hd.tail_span N h_intro_31 τ hτ γ]
    exact Submodule.mem_map_of_mem hg
  exact (Submodule.mem_dualAnnihilator _).1 hmem ⟨F, hF⟩ pow_ne_zero_2

omit [Fintype ι] in
private theorem k_bound_le_filtration (N N' : ℝ) (K : boolean_formula (move_type ι (ι → ℤ))) :
    map_to_submodule p dep N N' K ≤ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 N' := by
  induction K with
  | atom l => cases l <;> exact inf_le_right
  | sup x y ihx _ => exact inf_le_left.trans ihx
  | inf x y ihx ihy => exact sup_le ihx ihy

variable {Ω : finite_strict_complete_distance.{0} (alg_closure_zmod_p_unitary_approximation_setup p)} {κ : ℝ} {X : main_structure_unitary_approximation_setup p Ω (alg_hom_rename dep) κ} {P : sieve_parameter_conditions} {η : ℝ}
  {polynomial_closure : full_lifting_data X P η E} {h : ℕ}

private theorem main_vanishing_theorem_power_of_two_bounds (hd : lifting_structure_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) π E) (ρ : polynomial_closure.short_element_data h)
    (f : Module.Dual (alg_closure_zmod_p_unitary_approximation_setup p) polynomial_closure.N.tomatroid_structure_entropy_decomposition_determinant_2.W) {e : ℝ} (h_nonneg_mul : (1 - e) * P.N ≤ h) (h_intro_31 : (1 - e) * P.N ≤ p)
    (hO : polynomial_closure.L.lift (X.computable_with_exp_bound P) ≤ polynomial_closure.G.sub_2 {t | (1 - e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p 1 t})
    (hc : ∀ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) → polynomial_closure.L.lift (extract_node_data X P (.c ω γ)) ≤
      polynomial_closure.G.sub_2 {t | (γ - e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p (fun l => ω l) t ∨
        (1 - e) * P.N ≤ weighted_degree_sum_power_of_two_bounds p 1 t})
    (hT : ∀ T : Finset ι, ((gen_set_at_j dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N)
    (K : boolean_formula (move_type ι (ι → ℤ))) :
    K.holds_free_lattice_evaluation valid_params_structure → ∀ x ∈ (K.eval polynomial_closure.phi_lattice_hom_def).1, ∀ F (hF : F ∈ filtration_submodule_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) ((1 - e) * P.N)),
      F ∈ map_to_submodule p dep P.N ((1 - e) * P.N) (K.map (shift_by_real e)) →
        π _ (dual_pairing_element ρ f (x ())) ⟨F, hF⟩ = 0 := by
  induction K with
  | atom l =>
    intro hK x hx F hF transcendence_rank_bundle
    cases l with
    | t z T θ =>
      have hx' : x ∈ ((polynomial_closure.G.sub_2 {t | ∑ β ∈ gen_set_at_j dep T, (normalized_monomial_degree p t β - P.Δ + 6) ≤
        θ * P.N}).map_algEndo (polynomial_closure.ϱ (E z))).1 ⊔ (polynomial_closure.L.lift (X.computable_with_exp_bound P)).1 := hx
      obtain ⟨y, hy, o, ho, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
      have mem_comap_inf : F ∈ comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) (indicator_function_graded_ideal_witt_constructions T) ((θ + e) * P.N) ⊓
        weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 - e) * P.N) := transcendence_rank_bundle
      have h_normalized_ratio := (Submodule.mem_inf.1 mem_comap_inf).1
      change π _ (dual_pairing_element ρ f ((polynomial_closure.ϱ (E z)).1 (w ()) + o ())) ⟨F, hF⟩ = 0
      rw [dual_pairing_additive_power_of_two_bounds, map_add, LinearMap.add_apply, pi_vanishes_on_large_support_element hd ρ f h_intro_31 (hO ho),
        LinearMap.zero_apply, add_zero, pi_vanishes_on_shift_difference hd ρ f h_nonneg_mul h_intro_31]
      refine pi_vanishes_on_basis_times_filtration hd h_intro_31 z T _ ?_ hF h_normalized_ratio
      refine evaluation_in_restrict_support ρ f hw fun a t ht hat => ?_
      change weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions T) a ≤ (θ + e) * P.N
      have ht' : ∑ β ∈ gen_set_at_j dep T, (normalized_monomial_degree p t β - P.Δ + 6) ≤ θ * P.N := ht
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul] at ht'
      rw [hat, indicator_weight_expansion]
      have h_one_le_t_pow := hT T
      rw [mul_sub] at h_one_le_t_pow
      rw [add_mul]
      linarith
    | c ω γ =>
      have mem_comap_inf : F ∈ weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (fun l => (ω l : ℝ)) ((γ - e) * P.N) ⊓
        weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 - e) * P.N) := transcendence_rank_bundle
      have mem_inf_left_2 := (Submodule.mem_inf.1 mem_comap_inf).1
      have hg := evaluation_in_restrict_support ρ f (hc ω γ hK hx) (Q := {a | (γ - e) * P.N ≤
        weighted_finsupp_weight_graded_ideal_witt_constructions p (fun l => (ω l : ℝ)) a} ∪ {a | (1 - e) * P.N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a}) fun a t ht hat => by
          rcases ht with ht | ht
          · exact Or.inl (show (γ - e) * P.N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p (fun l => (ω l : ℝ)) a by rw [hat]; exact ht)
          · exact Or.inr (show (1 - e) * P.N ≤ weighted_finsupp_weight_graded_ideal_witt_constructions p 1 a by rw [hat]; exact ht)
      rw [restrictSupport_eq_span, Set.image_union, Submodule.span_union, ← restrictSupport_eq_span,
        ← restrictSupport_eq_span] at hg
      obtain ⟨g, hg, g', hg', hgg⟩ := Submodule.mem_sup.1 hg
      have h_hg_at_zero : π ((1 - e) * P.N) g' = 0 := by
        rw [← LinearMap.mem_ker, hd.ker _ h_intro_31]
        exact hg'
      rw [← hgg, map_add, h_hg_at_zero, add_zero]
      exact pi_vanishes_on_filtration_pairing hd h_intro_31 _ (fun l => (ω l).2) _ hg hF mem_inf_left_2
  | sup x y ihx ihy =>
    intro hK v boolean_component_weight F hF transcendence_rank_bundle
    have hv' : v ∈ (x.eval polynomial_closure.phi_lattice_hom_def).1 ⊔ (y.eval polynomial_closure.phi_lattice_hom_def).1 := boolean_component_weight
    have mem_comap_inf : F ∈ map_to_submodule p dep P.N ((1 - e) * P.N) (x.map (shift_by_real e)) ⊓
      map_to_submodule p dep P.N ((1 - e) * P.N) (y.map (shift_by_real e)) := transcendence_rank_bundle
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Submodule.mem_sup.1 hv'
    change π _ (dual_pairing_element ρ f (v₁ () + v₂ ())) ⟨F, hF⟩ = 0
    rw [dual_pairing_additive_power_of_two_bounds, map_add, LinearMap.add_apply,
      ihx hK.1 v₁ hv₁ F hF (Submodule.mem_inf.1 mem_comap_inf).1,
      ihy hK.2 v₂ hv₂ F hF (Submodule.mem_inf.1 mem_comap_inf).2, add_zero]
  | inf x y ihx ihy =>
    intro hK v boolean_component_weight F hF transcendence_rank_bundle
    have hv' : v ∈ (x.eval polynomial_closure.phi_lattice_hom_def).1 ⊓ (y.eval polynomial_closure.phi_lattice_hom_def).1 := boolean_component_weight
    have mem_comap_inf : F ∈ map_to_submodule p dep P.N ((1 - e) * P.N) (x.map (shift_by_real e)) ⊔
      map_to_submodule p dep P.N ((1 - e) * P.N) (y.map (shift_by_real e)) := transcendence_rank_bundle
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 mem_comap_inf
    have h₁ := k_bound_le_filtration _ _ _ hF₁
    have h₂ := k_bound_le_filtration _ _ _ hF₂
    rw [show (⟨F₁ + F₂, hF⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, h₂⟩ from rfl,
      map_add, ihx hK.1 v (Submodule.mem_inf.1 hv').1 F₁ h₁ hF₁,
      ihy hK.2 v (Submodule.mem_inf.1 hv').2 F₂ h₂ hF₂, add_zero]
end evaluation_continuity_factorization

theorem main_result_power_of_two_bounds : prop_hypothesis_d := by
  intro scale tail_span p _ ι _ _ dep n a e σ S ρ z K U hK h_radius_bound_2 hU hUK c hc
  obtain ⟨h80, z_sub_x_ne_zero, h2, h_sq_le_pow4, -, -, h_finrank_bound_3, -⟩ := scale _ n a e σ _ S.sizes rfl
  obtain ⟨-, -, -, hO, h_k_g_snd⟩ := tail_span p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  set P := corner_pair (Fintype.card (tree_node_tree_pullback_submodule dep)) n a e σ
  have hb : (1 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have he := S.sizes.distance_p1X_2L
  have number_field_height_bound_main : (1 : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) * n := one_le_mul_of_one_le_of_one_le hb hn
  have hσ : 1 ≤ σ := by linarith
  have valuation_bound_submodule_2 : 0 ≤ P.N := by linarith
  have heN : 0 ≤ e * P.N := mul_nonneg he.1.le valuation_bound_submodule_2
  have hN1 : (1 - e) * P.N ≤ P.N := by linarith [sub_mul 1 e P.N]
  have h_intro_31 : (1 - e) * P.N ≤ p := by linarith [S.prime, le_self_pow₀ hσ (by norm_num : (3 : ℕ) ≠ 0)]
  have h_nonneg_mul : (1 - e) * P.N ≤ (⌈P.N⌉₊ : ℕ) := hN1.trans (Nat.le_ceil _)
  have hT : ∀ T : Finset ι, ((gen_set_at_j dep T).card : ℝ) * (P.Δ - 6) ≤ e * P.N := fun T => by
    have hcard : ((gen_set_at_j dep T).card : ℝ) ≤ Fintype.card (tree_node_tree_pullback_submodule dep) := by
      exact_mod_cast Finset.card_le_univ _
    have h_ne_zero_right : 0 ≤ P.Δ := by linarith
    nlinarith [mul_le_mul_of_nonneg_right hcard h_ne_zero_right, (gen_set_at_j dep T).card.cast_nonneg (α := ℝ)]
  rw [eq_bot_iff, Sub.sub_le_iff_mem]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
  rw [Sub.mem_submodule_bot_iff]
  funext u
  change (ρ.π c).1 (x ()) = 0
  rw [← Module.forall_dual_apply_eq_zero_iff (alg_closure_zmod_p_unitary_approximation_setup p)]
  intro f
  have key : dual_pairing_element ρ f (x ()) ∈ weight_ge_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 - e) * P.N) := by
    refine norm_ball_div_closed (hd.e_zero_eq_one_antisymmetric_bilinear_lattice z) ?_
    rw [← hd.ker _ h_intro_31, LinearMap.mem_ker]
    ext ⟨F, hF⟩
    have hF' : F ∈ map_to_submodule p dep P.N ((1 - e) * P.N) (K.map (shift_by_real e)) ⊔
      (comap_submodule_graded_ideal_witt_constructions dep (alg_closure_zmod_p_unitary_approximation_setup p) (int_to_witt_vector p (alg_closure_zmod_p_unitary_approximation_setup p) z) (indicator_function_graded_ideal_witt_constructions Finset.univ) (2 * e * P.N) ⊓
        weight_lt_submodule_graded_ideal_witt_constructions_2 p dep (alg_closure_zmod_p_unitary_approximation_setup p) 1 ((1 - e) * P.N)) := h_radius_bound_2 hF
    obtain ⟨F₁, hF₁, F₂, hF₂, rfl⟩ := Submodule.mem_sup.1 hF'
    have h₁ := k_bound_le_filtration _ _ _ hF₁
    rw [show (⟨F₁ + F₂, hF⟩ : filtration_submodule_graded_ideal_witt_constructions p dep (alg_closure_zmod_p_unitary_approximation_setup p) ((1 - e) * P.N)) = ⟨F₁, h₁⟩ + ⟨F₂, hF₂.2⟩ from rfl,
      map_add, LinearMap.zero_apply]
    have hg : dual_pairing_element ρ f (x ()) ∈ weight_le_submodule_graded_ideal_witt_constructions_3 p dep (alg_closure_zmod_p_unitary_approximation_setup p) (indicator_function_graded_ideal_witt_constructions Finset.univ) (2 * e * P.N) :=
      evaluation_in_restrict_support ρ f (hU hx) fun a t ht hat => by
        change weighted_finsupp_weight_graded_ideal_witt_constructions p (indicator_function_graded_ideal_witt_constructions Finset.univ) a ≤ 2 * e * P.N
        have h1 : indicator_function_graded_ideal_witt_constructions (Finset.univ : Finset ι) = 1 := funext fun l => by simp [indicator_function_graded_ideal_witt_constructions]
        rw [hat, h1]
        exact ht
    rw [pi_vanishes_on_basis_times_filtration hd h_intro_31 z Finset.univ _ hg hF₂.2 hF₂.1, add_zero,
      ← pi_vanishes_on_shift_difference hd ρ f h_nonneg_mul h_intro_31]
    exact main_vanishing_theorem_power_of_two_bounds hd ρ f h_nonneg_mul h_intro_31 hO h_k_g_snd hT K hK _
      (hUK (Submodule.mem_map_of_mem hx)) F₁ h₁ hF₁
  by_contra kernel_nonzero
  exact not_le.2 hc (((mem_restrictSupport_iff (alg_closure_zmod_p_unitary_approximation_setup p)).1 key)
    (mem_support_iff.2 (by rwa [dual_pairing_coeff_extract])))

end bounded_height_framework.power_of_two_bounds_2
