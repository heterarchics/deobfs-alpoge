module
public import Proofs.equidistribution_density_2
import Proofs.vojta_zmod_two_decomposition

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
open normed_smul_metric_space probabilistic_independence_bounds

section Weights
variable {n : ℕ} {σ : Type}
def extend_nnreal_function (n : ℕ) (t : σ → ℝ≥0) : σ × Fin n → ℝ≥0 := fun q => top n (t q.1) q.2

theorem top_last_index (t : ℝ≥0) (j : Fin (n + 1)) : top (n + 1) t j = if j = Fin.last n then t else 0 := by
  simp only [top, Fin.ext_iff, Fin.val_last, Nat.add_right_cancel_iff]
theorem extend_additive (s t : σ → ℝ≥0) : extend_nnreal_function n (s + t) = extend_nnreal_function n s + extend_nnreal_function n t := by
  funext q
  simp only [extend_nnreal_function, top, Pi.add_apply]
  split_ifs <;> simp
theorem top_sum_le_one : ∑ j, top n 1 j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n => simp [top_last_index]
theorem top_linear (κ : ℝ) : lift_sum_formula n κ (top n 1) = n * κ := by
  cases n with
  | zero => simp [lift_sum_formula]
  | succ n => simp [lift_sum_formula, top_last_index, apply_ite (fun x : ℝ≥0 => (x : ℝ)), ite_mul]
theorem double_sum_factorization_equidistribution_zeta_properties [Fintype σ] [DecidableEq σ] (κ : ℝ) (s t : σ → ℝ≥0) :
    ∑ x, ∑ y, (extend_nnreal_function n s x : ℝ) * inner_product_of_Z_up σ n κ x y * extend_nnreal_function n t y = (∑ α, (s α : ℝ) * t α) * (n * κ) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Fintype.sum_prod_type, extend_nnreal_function, top_last_index, inner_product_of_Z_up, apply_ite (fun x : ℝ≥0 => (x : ℝ)), NNReal.coe_zero,
      ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      Fin.val_last, min_self, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by
      push_cast
      ring
end Weights

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : alg_closure_zmod_p_probabilistic_independence_bounds p} {n : ℕ} {ζ : greedy_basis_inductive W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zeta (ζ : greedy_basis_inductive W n) (E : saturation_set → ZMod (p ^ n)) : W.M.F := ζ (fun _ : Unit => E) fun q => top n 1 q.2

omit [NeZero p] in
private theorem unit_sub_in_family {U : W.M.Sub Unit} (hU : U ∈ W.step_family) : U ∈ W.M.compatible_subring_structure W.step_family Unit :=
  fun _ hε => ⟨U, matroid_structure_entropy_decomposition_determinant_4.sub_module_closure_inductive.gen hU, by rwa [valued_lattice.dist_self_eq_zero_modular_lattice_metric]⟩
omit [NeZero p] in
private theorem zero_in : step_in_unit_submodule W (0 : W.M.F) := fun t => by
  rw [step_function_structure_entropy_decomposition_determinant.zero_step_in_distinguished_subset]
  split_ifs
  · exact unit_sub_in_family W.top_in
  · exact unit_sub_in_family W.bot_in
omit [NeZero p] in
theorem scaled_Z_satisfies (c : ℝ≥0) {Δ : Type} {Z : saturation_set → Δ} (h : Loc Z) : good_point_definition W Z (scaled_ker_projection W c Z) := by
  refine ⟨fun t => ?_, fun g hg => ?_⟩
  · by_cases hc : c = 0
    · subst hc
      rw [scaled_ker_projection, normed_smul_metric_space.zero_smul']
      exact zero_in t
    · rw [scaled_ker_projection, step_function_structure_entropy_decomposition_determinant.smul_step_eq_apply hc]
      exact unit_sub_in_family ⟨_, _, kernel_quotient_valid h, rfl⟩
  · rw [scaled_ker_projection, scalar_mul_commute_probabilistic_independence_bounds, ← gamma_condition, W_equivariance g h, hg]
omit [NeZero p] in
theorem zero_satisfies_equidistribution_zeta_properties {Δ : Type} (Z : saturation_set → Δ) : good_point_definition W Z 0 := ⟨zero_in, fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g⟩

variable (h : minkowski_functional_axioms ζ κ κ₁ l)
include h

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω)
include hE
theorem zeta_at_zero : ζ E 0 = 0 := by
  calc ζ E 0 = ζ E ((0 : ℝ≥0) • 0) := by rw [_root_.smul_zero]
    _ = 0 := by rw [h.smul E 0 0 hE, normed_smul_metric_space.zero_smul']
theorem inner_product_zeta_E_formula (s t : σ → ℝ≥0) :
    normed_smul_metric_space.fin_sum_inclusion (ζ E (extend_nnreal_function n s)) (ζ E (extend_nnreal_function n t)) = (∑ α, (s α : ℝ) * t α) * (n * κ) := by rw [h.gram E _ _ hE, double_sum_factorization_equidistribution_zeta_properties]
theorem zeta_inner_product_additive (a b c : σ × Fin n → ℝ≥0) :
    normed_smul_metric_space.fin_sum_inclusion (ζ E a) (ζ E (b + c)) = normed_smul_metric_space.fin_sum_inclusion (ζ E a) (ζ E b) + normed_smul_metric_space.fin_sum_inclusion (ζ E a) (ζ E c) := by
  simp only [h.gram E _ _ hE, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]
theorem zeta_E_single_eq_zeta (α : σ) : ζ E (extend_nnreal_function n (Pi.single α 1)) = zeta ζ (E α) := by
  rw [h.sub E ⟨fun _ : Unit => α, fun _ _ _ => Subsingleton.elim _ _⟩ _ hE]
  · show ζ (fun _ : Unit => E α) (fun q => top n ((Pi.single α (1 : ℝ≥0) : σ → ℝ≥0) α) q.2) = _
    rw [Pi.single_eq_same]
    rfl
  · rintro ⟨β, j⟩ hβ
    have kernel_nonzero : β ≠ α := fun e => hβ ⟨(), e.symm⟩
    simp [extend_nnreal_function, top, kernel_nonzero]

variable {Δ : Type} {Z : saturation_set → Δ} (hi : Indep (fun ω α => E α ω) Z) {y y' : W.M.F}
include hi
private theorem norm_sq_orthogonal_decomposition {u : W.M.F} (hu : good_point_definition W Z u) (c : σ × Fin n → ℝ≥0) :
    normed_smul_metric_space.p_adic_norm_formula (ζ E c ⊞₂ u) ^ 2 = normed_smul_metric_space.p_adic_norm_formula (ζ E c) ^ 2 + normed_smul_metric_space.p_adic_norm_formula u ^ 2 := by
  have := h.prod E Z c 0 u 0 hE hi hu (zero_satisfies_equidistribution_zeta_properties Z)
  rwa [zeta_at_zero h hE, normed_smul_metric_space.op_zero_right] at this
theorem inner_product_orthogonal_decomposition (hy : good_point_definition W Z y) (hy' : good_point_definition W Z y') (a b : σ × Fin n → ℝ≥0) :
    normed_smul_metric_space.fin_sum_inclusion (ζ E a ⊞₂ y) (ζ E b ⊞₂ y') = normed_smul_metric_space.fin_sum_inclusion (ζ E a) (ζ E b) + normed_smul_metric_space.fin_sum_inclusion y y' := by
  simp only [normed_smul_metric_space.fin_sum_inclusion]
  rw [norm_sq_orthogonal_decomposition h hE hi hy, norm_sq_orthogonal_decomposition h hE hi hy', h.prod E Z a b y y' hE hi hy hy']
  ring
theorem add_zeta_E_commute (hy : good_point_definition W Z y) (a b : σ × Fin n → ℝ≥0) : ζ E a ⊞₂ y ⊞₂ ζ E b = ζ E (a + b) ⊞₂ y := by
  have h0 : good_point_definition W Z (0 : W.M.F) := zero_satisfies_equidistribution_zeta_properties Z
  have hermitian_form_nonzero_on_nonzero : ∀ c c' (u u' : W.M.F), good_point_definition W Z u → good_point_definition W Z u' →
      normed_smul_metric_space.fin_sum_inclusion (ζ E c ⊞₂ u) (ζ E c' ⊞₂ u') = normed_smul_metric_space.fin_sum_inclusion (ζ E c) (ζ E c') + normed_smul_metric_space.fin_sum_inclusion u u' :=
    fun c c' u u' hu hu' => inner_product_orthogonal_decomposition h hE hi hu hu' c c'
  have hz := zeta_at_zero h hE
  have e₁ : normed_smul_metric_space.fin_sum_inclusion (ζ E a ⊞₂ y) (ζ E b) = normed_smul_metric_space.fin_sum_inclusion (ζ E a) (ζ E b) := by
    simpa [normed_smul_metric_space.op_zero_right, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3] using hermitian_form_nonzero_on_nonzero a b y 0 hy h0
  have e₂ : normed_smul_metric_space.fin_sum_inclusion (ζ E (a + b)) (ζ E a ⊞₂ y) = normed_smul_metric_space.fin_sum_inclusion (ζ E (a + b)) (ζ E a) := by
    simpa [normed_smul_metric_space.op_zero_right, normed_smul_metric_space.zero_cone_shift_subtraction_properties] using hermitian_form_nonzero_on_nonzero (a + b) a 0 y h0 hy
  have e₃ : normed_smul_metric_space.fin_sum_inclusion y (ζ E a ⊞₂ y) = normed_smul_metric_space.p_adic_norm_formula y ^ 2 := by
    simpa [hz, normed_smul_metric_space.op_commutativity 0 y, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.zero_cone_shift_subtraction_properties, normed_smul_metric_space.norm_sq_eq_sq_norm]
      using hermitian_form_nonzero_on_nonzero 0 a y y hy hy
  have e₄ : normed_smul_metric_space.fin_sum_inclusion y (ζ E b) = 0 := by
    simpa [hz, normed_smul_metric_space.op_commutativity 0 y, normed_smul_metric_space.op_zero_right, normed_smul_metric_space.zero_cone_shift_subtraction_properties, normed_smul_metric_space.inner_zero_right_normed_cone_structure_3]
      using hermitian_form_nonzero_on_nonzero 0 b y 0 hy h0
  have hab := zeta_inner_product_additive h hE (a + b) a b
  have hsq : normed_smul_metric_space.p_adic_norm_formula (ζ E (a + b)) ^ 2 = normed_smul_metric_space.p_adic_norm_formula (ζ E a) ^ 2 + normed_smul_metric_space.p_adic_norm_formula (ζ E b) ^ 2 +
      2 * normed_smul_metric_space.fin_sum_inclusion (ζ E a) (ζ E b) := by
    rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm, ← normed_smul_metric_space.norm_sq_eq_sq_norm, zeta_inner_product_additive h hE, normed_smul_metric_space.hermitian_trace_form_symmetric (ζ E (a + b)),
      normed_smul_metric_space.hermitian_trace_form_symmetric (ζ E (a + b)), zeta_inner_product_additive h hE, zeta_inner_product_additive h hE, normed_smul_metric_space.hermitian_trace_form_symmetric (ζ E b) (ζ E a)]
    ring
  have hw : normed_smul_metric_space.p_adic_norm_formula (ζ E a ⊞₂ y ⊞₂ ζ E b) ^ 2 = normed_smul_metric_space.p_adic_norm_formula (ζ E (a + b) ⊞₂ y) ^ 2 := by
    rw [normed_smul_metric_space.norm_sq_expansion, norm_sq_orthogonal_decomposition h hE hi hy, norm_sq_orthogonal_decomposition h hE hi hy, e₁, hsq]
    ring
  apply normed_smul_metric_space.op_characterization
  · exact ((pow_left_inj₀ (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _) two_ne_zero).1 hw).le
  · rw [norm_sq_orthogonal_decomposition h hE hi hy]
    have i₁ := normed_smul_metric_space.additive_pairing (ζ E (a + b)) (ζ E a ⊞₂ y) (ζ E b)
    have i₂ := normed_smul_metric_space.additive_pairing y (ζ E a ⊞₂ y) (ζ E b)
    rw [normed_smul_metric_space.hermitian_trace_form_symmetric (ζ E a ⊞₂ y ⊞₂ ζ E b), normed_smul_metric_space.hermitian_trace_form_symmetric (ζ E a ⊞₂ y ⊞₂ ζ E b)]
    rw [e₂, e₃, e₄, normed_smul_metric_space.norm_sq_eq_sq_norm] at *
    linarith
end Family

section One
variable {E : saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data E)
include hE
theorem norm_sq_zeta_E_eq_n_kappa : normed_smul_metric_space.p_adic_norm_formula (zeta ζ E) ^ 2 = n * κ := by
  rw [← normed_smul_metric_space.norm_sq_eq_sq_norm, show zeta ζ E = ζ (fun _ : Unit => E) (extend_nnreal_function n 1) from rfl,
    inner_product_zeta_E_formula h (equidistributed_constant_extension hE)]
  simp
theorem norm_zeta_E_eq_sqrt_n_kappa : normed_smul_metric_space.p_adic_norm_formula (zeta ζ E) = √(n * κ) := by
  rw [← norm_sq_zeta_E_eq_n_kappa h hE, Real.sqrt_sq (normed_smul_metric_space.norm_nonneg_normed_cone_structure_3 _)]
theorem zeta_equivariance (g : exists_renaming_subgroup) : g • zeta ζ E = zeta ζ (loc_action g E) := h.r_equivariance_under_sl2z (fun _ : Unit => E) _ g (equidistributed_constant_extension hE)
theorem zeta_independent_of_z {Δ : Type} {Z : saturation_set → Δ} (one_point_weighted_sum_probabilistic_independence_bounds : measurable_wrt E Z) : good_point_definition W Z (zeta ζ E) := by
  refine ⟨h.relation_implies_domain_membership (fun _ : Unit => E) _ (equidistributed_constant_extension hE), fun g hg => ?_⟩
  rw [zeta_equivariance h hE]
  congr 1
  funext ω
  exact one_point_weighted_sum_probabilistic_independence_bounds _ _ (congrFun hg ω)
theorem zeta_shift_invariance {Δ : Type} {Z : saturation_set → Δ} (hi : Indep E Z) (f : Δ → ZMod (p ^ n)) :
    zeta ζ (fun ω => E ω + f (Z ω)) ⊞₂ scaled_ker_projection W l Z = zeta ζ E ⊞₂ scaled_ker_projection W l Z := h.indep_zmod_bound E Z f _ hE hi top_sum_le_one
theorem zeta_distance_bound {E' : saturation_set → ZMod (p ^ n)} (h_k_exists_3 : proper_analytic_action_data E') :
    dist (zeta ζ E) (zeta ζ E') ≤ 4 * l * √(H fun ω => E ω - E' ω) := by
  refine (h.mod E E' _ hE h_k_exists_3).trans ?_
  gcongr
  calc _ ≤ (l : ℝ) * 1 := by
        gcongr
        exact_mod_cast top_sum_le_one
    _ = l := mul_one _
theorem zeta_entropy_identity {Δ : Type} {Z : saturation_set → Δ} (hi : Indep E Z) (c : ℝ≥0) :
    normed_smul_metric_space.fin_sum_inclusion (zeta ζ E) (scaled_ker_projection W c (pair_height_add E Z)) = c * (n * κ₁) := by
  rw [show scaled_ker_projection W c (pair_height_add E Z) = c • scaled_ker_projection W 1 (pair_height_add E Z) by simp only [scaled_ker_projection, one_smul],
    normed_smul_metric_space.inner_smul_right_normed_cone_structure]
  rw [show zeta ζ E = ζ (fun _ : Unit => E) fun q => top n 1 q.2 from rfl, h.indep_measure_bound E Z _ hE hi,
    top_linear]
end One

section Two
theorem zeta_binary_convolution {E : Fin 2 → saturation_set → ZMod (p ^ n)} (hE : proper_analytic_action_data fun ω α => E α ω) :
    zeta ζ (E 0) ⊞₂ zeta ζ (E 1) = ζ E (extend_nnreal_function n 1) := by
  have e : (1 : Fin 2 → ℝ≥0) = Pi.single 0 1 + Pi.single 1 1 := by
    funext i
    fin_cases i <;> simp
  rw [e, extend_additive, h.add E _ _ hE, zeta_E_single_eq_zeta h hE, zeta_E_single_eq_zeta h hE]
theorem zeta_additive_convolution {A B : saturation_set → ZMod (p ^ n)} (hu : proper_analytic_action_data (pair_height_add A B)) :
    zeta ζ (fun ω => A ω + B ω) ⊞₂ zeta ζ B = zeta ζ A ⊞₂ zeta ζ B := by
  have hAB : proper_analytic_action_data fun ω α => (![A, B] : Fin 2 → saturation_set → ZMod (p ^ n)) α ω := equidistributed_pair_iff.2 hu
  have hSB : proper_analytic_action_data fun ω α => (![fun ω => A ω + B ω, B] : Fin 2 → saturation_set → ZMod (p ^ n)) α ω :=
    equidistributed_pair_iff.2 (pairwise_indep_sum hu)
  have bound_monotone_exponent : Function.update ![A, B] 0 (fun ω => 1 * (![A, B] : Fin 2 → saturation_set → ZMod (p ^ n)) 0 ω +
      1 * (![A, B] : Fin 2 → saturation_set → ZMod (p ^ n)) 1 ω) = ![fun ω => A ω + B ω, B] := by
    funext i
    fin_cases i <;> simp
  have := h.apply_equiv_x ![A, B] (extend_nnreal_function n 1) 0 1 1 1 (by decide) isUnit_one hAB fun _ => le_rfl
  rw [bound_monotone_exponent] at this
  have l₁ := zeta_binary_convolution h hSB
  have l₂ := zeta_binary_convolution h hAB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at l₁ l₂
  rw [l₁, l₂, this]
end Two

end entropy_decomposition_determinant.measure_minkowski_constructions.equidistribution_zeta_properties
