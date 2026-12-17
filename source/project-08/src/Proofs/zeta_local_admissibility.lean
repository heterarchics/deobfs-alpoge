module

public import Proofs.equidistribution_density
import Proofs.finset_measure_support

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
open normed_smul_metric_space probabilistic_independence_bounds

section Weights
variable {n : ℕ} {σ : Type}
def extend_nnreal_function (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem top_succ_last_is_value (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp [top, Fin.ext_iff]
theorem extend_additive (s t : σ → ℝ≥0) : extend_nnreal_function n (s + t) = extend_nnreal_function n s + extend_nnreal_function n t := by
  funext q
  simp only [extend_nnreal_function, top, Pi.add_apply]
  split_ifs <;> simp
theorem top_one_sum_le_one : ∑ j, top n 1 j ≤ 1 := by
  cases n <;> simp [top_succ_last_is_value]
theorem top_sum_scaled (κ : ℝ) : top_val n κ (top n 1) = n * κ := by
  cases n <;> simp [top_val, top_succ_last_is_value, apply_ite NNReal.toReal]
theorem bilinear_form_extend_identity [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (extend_nnreal_function n s x : ℝ) * inner_product_of_up_maps_formula σ n κ x y * extend_nnreal_function n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, extend_nnreal_function, top_succ_last_is_value, apply_ite NNReal.toReal, inner_product_of_up_maps_formula, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    simp
    ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : greedy_basis_inductive W n) (E : product_finite_type → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
theorem local_zeta_property (c : ℝ≥0) {Δ : Type} {Z : product_finite_type → Δ} (h : Loc Z) : admissible_pair_probabilistic_independence_bounds W Z (approximation_step_frobenius_approximation_convergence W c Z) :=
  ⟨(unit_sub_witness_exists _).smul_step_eq_step_div c fun t => finite_strict_complete_distance.generated_submodule_in_closure_matroid_filtration_valuation_2 (.gen ⟨_, t, kernel_F_is_valid_point h, rfl⟩),
    fun g hg => by rw [approximation_step_scaled_identity W g c h, hg]⟩
omit [NeZero p] in
theorem zeta_zero_property {Δ : Type} (Z : product_finite_type → Δ) : admissible_pair_probabilistic_independence_bounds W Z 0 := ⟨(unit_sub_witness_exists _).zero_step_eq_ite, fun g _ => smul_zero_eq_zero_indexed_family_kernel_2 g⟩

variable (h : minkowski_functional_axioms ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω)
include hE
theorem zeta_E_zero : ζ E 0 = 0 := by
  rw [← normed_smul_metric_space.zero_smul_eq_zero_normed_cone_structure_2 (ζ E 0), ← h.smul E 0 0 hE, _root_.smul_zero]
theorem zeta_inner_product_formula (s t : σ → ℝ≥0) :
    normed_smul_metric_space.inner_product_form (ζ E (extend_nnreal_function n s)) (ζ E (extend_nnreal_function n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  rw [h.gram E _ _ hE, bilinear_form_extend_identity]
theorem zeta_inner_product_additive (a b c : σ × Fin n → ℝ≥0) :
    normed_smul_metric_space.inner_product_form (ζ E a) (ζ E (b + c)) = normed_smul_metric_space.inner_product_form (ζ E a) (ζ E b) + normed_smul_metric_space.inner_product_form (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem zeta_single_eq_zeta (α : σ) : ζ E (extend_nnreal_function n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ _ hE fun q hq => ?_]
  · exact congrArg (ζ _) (funext fun q => congrArg (top n · q.2) (Pi.single_eq_same α 1))
  · have : q.1 ≠ α := fun e => hq ⟨(), e.symm⟩
    simp [extend_nnreal_function, top, this]

variable {Δ : Type} {Z : product_finite_type → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
theorem inner_product_add_decomposition (hy : admissible_pair_probabilistic_independence_bounds W Z y) (hy' : admissible_pair_probabilistic_independence_bounds W Z y') (a b : σ × Fin n → ℝ≥0) :
    normed_smul_metric_space.inner_product_form (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = normed_smul_metric_space.inner_product_form (ζ E a) (ζ E b) + normed_smul_metric_space.inner_product_form y y' := by
  have norm : ∀ a {y}, admissible_pair_probabilistic_independence_bounds W Z y → normed_smul_metric_space.norm_from_origin (ζ E a ⊞₂ y) ^ 2 = normed_smul_metric_space.norm_from_origin (ζ E a) ^ 2 + normed_smul_metric_space.norm_from_origin y ^ 2 := by
    intro a y hy
    have := h.prod E Z a 0 y 0 hE hi hy (zeta_zero_property Z)
    rwa [zeta_E_zero h hE, infop_zero_right] at this
  rw [normed_smul_metric_space.inner_product_form, normed_smul_metric_space.inner_product_form, normed_smul_metric_space.inner_product_form, norm a hy, norm b hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem zeta_add_shift_commute (hy : admissible_pair_probabilistic_independence_bounds W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have left := fun a => inner_product_add_decomposition h hE hi hy hy a
  have right := fun a b => inner_product_add_decomposition h hE hi hy (zeta_zero_property Z) a b
  simp only [infop_zero_right, inner_zero_left_normed_cone_structure_2, add_zero] at right
  have add := zeta_inner_product_additive h hE (a + b) a b
  have sq : normed_smul_metric_space.norm_from_origin (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = normed_smul_metric_space.norm_from_origin (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [norm_add_sq_x, ← dist_self_eq_norm_sq, ← dist_self_eq_norm_sq (_ ⊞₂ y), left, left, right, dist_self_eq_norm_sq (ζ E (a + b)), h.add E a b hE,
      norm_add_sq_x, dist_self_eq_norm_sq]
    ring
  refine (midpoint_eq_of_diam_bound ((sq_le_sq₀ (norm_nonneg_normed_cone_structure_2 _) (norm_nonneg_normed_cone_structure_2 _)).1 sq.ge) (le_of_eq ?_)).symm
  rw [sq, ← dist_self_eq_norm_sq, left, left, right, add]
  ring
end Family

section One
variable {E : product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable E)
include hE
theorem norm_squared_quadratic_form : normed_smul_metric_space.norm_from_origin (zeta ζ E) ^ 2 = n * κ := by
  simpa [dist_self_eq_norm_sq] using! zeta_inner_product_formula h (E := fun _ : Unit => E) (indep_fun_unit hE) 1 1
theorem zeta_norm_eq_sqrt_n_kappa : normed_smul_metric_space.norm_from_origin (zeta ζ E) = √(n * κ) := by
  rw [← norm_squared_quadratic_form h hE, Real.sqrt_sq (norm_nonneg_normed_cone_structure_2 _)]
theorem zeta_group_action_equivariance (g : exists_renaming_subgroup) : g • zeta ζ E = zeta ζ (loc_rename g E) := h.r_equivariance_under_sl2z _ _ g (indep_fun_unit hE)
theorem zeta_satisfies_condition {Δ : Type} {Z : product_finite_type → Δ} (morphism_evaluation_at_points : measurable_wrt E Z) : admissible_pair_probabilistic_independence_bounds W Z (zeta ζ E) :=
  ⟨h.relation_implies_domain_membership _ _ (indep_fun_unit hE), stabilizer_of_fixed_point.mono (fun g hg => by rw [zeta_group_action_equivariance h hE, hg]) morphism_evaluation_at_points⟩
theorem zeta_shift_invariance {Δ : Type} {Z : product_finite_type → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ approximation_step_frobenius_approximation_convergence W l Z = zeta ζ E ⊞₂ approximation_step_frobenius_approximation_convergence W l Z := h.indep_zmod_bound E Z f _ hE hi top_one_sum_le_one
theorem zeta_lipschitz_bound_equidistribution_zeta_properties {E' : product_finite_type → ZMod (p ^ n)} (h_k_exists_2 : uniform_random_variable E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE h_k_exists_2).trans ?_
  have : ((∑ j, top n 1 j : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast top_one_sum_le_one
  gcongr
  exact mul_le_of_le_one_right l.2 this
theorem inner_product_zeta_with_lift {Δ : Type} {Z : product_finite_type → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    normed_smul_metric_space.inner_product_form (zeta ζ E) (approximation_step_frobenius_approximation_convergence W c (shifted_pair E Z)) = c * (n * κ₁) := by
  have := h.indep_measure_bound E Z (fun q => top n 1 q.2) hE hi
  rw [approximation_step_frobenius_approximation_convergence, one_smul, top_sum_scaled] at this
  rw [approximation_step_frobenius_approximation_convergence, bregman_smul_right, ← this]
  rfl
end One

section Two
theorem zeta_pair_shift_identity {E : Fin 2 → product_finite_type → ZMod (p ^ n)} (hE : uniform_random_variable fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (extend_nnreal_function n 1) := by
  rw [← zeta_single_eq_zeta h hE, ← zeta_single_eq_zeta h hE, ← h.add E _ _ hE, ← extend_additive]
  congr 2
  funext α
  fin_cases α <;> simp
theorem zeta_sum_shift_identity {A B : product_finite_type → ZMod (p ^ n)} (hu : uniform_random_variable (shifted_pair A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have h₁ : uniform_random_variable fun ω α => ![A, B] α ω := pair_independent.2 hu
  have h₂ : uniform_random_variable fun ω α => ![fun ω => A ω + B ω, B] α ω := pair_independent.2 (pointwise_sum_is_sum_free hu)
  refine (zeta_pair_shift_identity h h₂).trans (Eq.trans ?_ (zeta_pair_shift_identity h h₁).symm)
  rw [← h.upper_unipotent_3x3 ![A, B] (extend_nnreal_function n 1) 0 1 1 1 zero_ne_one isUnit_one h₁ fun _ => le_rfl]
  congr 1
  funext α
  fin_cases α <;> simp
end Two

end entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
