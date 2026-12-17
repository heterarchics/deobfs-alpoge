import Proofs.siegel_parabolic_covering_2

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.siegel_parabolic_covering
open Matrix Complex matrix_quadratic_form_bounds MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def differentiable_on_manifold (f : triplet_structure (g + r) → ℂ) : Prop :=
  DifferentiableOn ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => f (Matrix.of T)) {T | Matrix.of T ∈ extended_siegel_domain g r}
def weighted_trace (μ : neighborhood_structure r ℚ) (S : triplet_structure r) : ℂ := exp_decay_factor (μ.map (Rat.cast : ℚ → ℂ) * S).trace
theorem weighted_trace_additive_to_multiplicative (μ : neighborhood_structure r ℚ) (S S' : triplet_structure r) : weighted_trace μ (S + S') = weighted_trace μ S * weighted_trace μ S' := by
  rw [weighted_trace, Matrix.mul_add, trace_add]; exact poly_q.exp_addition_formula _ _
theorem theta_additivity (μ μ' : neighborhood_structure r ℚ) (S : triplet_structure r) : weighted_trace (μ + μ') S = weighted_trace μ S * weighted_trace μ' S := by
  rw [weighted_trace, Matrix.map_add _ Rat.cast_add, Matrix.add_mul, trace_add]; exact poly_q.exp_addition_formula _ _
theorem theta_zero_char (S : triplet_structure r) : weighted_trace 0 S = 1 := by simp [weighted_trace, exp_decay_factor]
theorem theta_zero_matrix (μ : neighborhood_structure r ℚ) : weighted_trace μ 0 = 1 := by simp [weighted_trace, exp_decay_factor]
theorem theta_norm_formula_siegel_parabolic_covering (μ : neighborhood_structure r ℚ) (S : triplet_structure r) : ‖weighted_trace μ S‖ = Real.exp (-(2 * Real.pi * (map_to_real_x μ * S.map im).trace)) := by
  rw [weighted_trace, exp_decay_factor, Complex.norm_exp]; congr 1
  simp [Matrix.trace, Matrix.mul_apply, map_to_real_x, im_sum, re_sum]
theorem theta_norm_bound_siegel_parabolic_covering (μ : neighborhood_structure r ℚ) (S : triplet_structure r) {b : ℝ} (h : ∀ i j, |(S i j).im| ≤ b) :
    ‖weighted_trace μ S‖ ≤ Real.exp (2 * Real.pi * (∑ i, ∑ j, |(μ i j : ℝ)|) * b) := by
  rw [theta_norm_formula_siegel_parabolic_covering, mul_assoc _ _ b, ← mul_neg]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans ?_) (by positivity))
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

structure growth_condition_siegel_parabolic_covering (M k : ℕ) (μ : neighborhood_structure r ℚ) (f : triplet_structure (g + r) → ℂ) : Prop where
  jet_implies : differentiable_on_manifold f
  idx : ∀ T ∈ extended_siegel_domain g r, ∀ S : triplet_structure r, S.IsSymm → f (T + corner_pair g S) = weighted_trace μ S * f T
  extract_witness_from_existential_bounded_field_degree_framework : ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ extended_siegel_domain g r, ‖f T‖ ≤ C * ‖rational_theta_series M (delta_i T)‖ ^ k * ‖weighted_trace μ (at_5 T)‖
variable {M k k' : ℕ} {μ μ' : neighborhood_structure r ℚ} {f f' : triplet_structure (g + r) → ℂ} {Q Q' Q'' : Set (neighborhood_structure r ℚ)}
theorem growth_condition_siegel_parabolic_covering.add (h : growth_condition_siegel_parabolic_covering M k μ f) (h' : growth_condition_siegel_parabolic_covering M k μ f') : growth_condition_siegel_parabolic_covering M k μ (f + f') := by
  obtain ⟨C, p, b⟩ := h.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨C', p', b'⟩ := h'.extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨h.jet_implies.add h'.jet_implies, fun T a S s => by simp only [Pi.add_apply, h.idx T a S s, h'.idx T a S s, mul_add],
    C + C', add_nonneg p p', fun T a => (norm_add_le _ _).trans ?_⟩
  rw [add_mul, add_mul]; exact add_le_add (b T a) (b' T a)
theorem growth_condition_siegel_parabolic_covering.mul (h : growth_condition_siegel_parabolic_covering M k μ f) (h' : growth_condition_siegel_parabolic_covering M k' μ' f') : growth_condition_siegel_parabolic_covering M (k + k') (μ + μ') (f * f') := by
  obtain ⟨C, p, b⟩ := h.extract_witness_from_existential_bounded_field_degree_framework
  obtain ⟨C', p', b'⟩ := h'.extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨h.jet_implies.mul h'.jet_implies, fun T a S s => by simp only [Pi.mul_apply, h.idx T a S s, h'.idx T a S s, theta_additivity]; ring,
    C * C', mul_nonneg p p', fun T a => ?_⟩
  rw [Pi.mul_apply, norm_mul, theta_additivity, norm_mul, pow_add]
  exact (mul_le_mul (b T a) (b' T a) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem growth_condition_siegel_parabolic_covering.const (c : ℂ) : growth_condition_siegel_parabolic_covering M 0 0 (fun _ : triplet_structure (g + r) => c) :=
  ⟨differentiableOn_const _, by simp [theta_zero_char], ‖c‖, norm_nonneg _, by simp [theta_zero_char]⟩
theorem growth_condition_siegel_parabolic_covering.one_2 : growth_condition_siegel_parabolic_covering M 0 0 (1 : triplet_structure (g + r) → ℂ) := growth_condition_siegel_parabolic_covering.const 1
theorem growth_condition_siegel_parabolic_covering.integrable_zero_2 : growth_condition_siegel_parabolic_covering M k μ (0 : triplet_structure (g + r) → ℂ) := ⟨differentiableOn_const _, by simp, 0, le_rfl, by simp⟩
theorem growth_condition_siegel_parabolic_covering.smul (c : ℂ) (h : growth_condition_siegel_parabolic_covering M k μ f) : growth_condition_siegel_parabolic_covering M k μ (c • f) := by
  have := (growth_condition_siegel_parabolic_covering.const c).mul h
  rwa [zero_add, zero_add] at this
theorem growth_condition_siegel_parabolic_covering.pow (h : growth_condition_siegel_parabolic_covering M k μ f) (n : ℕ) : growth_condition_siegel_parabolic_covering M (n * k) (n • μ) (f ^ n) := by
  induction n with
  | zero => simpa using growth_condition_siegel_parabolic_covering.one_2
  | succ n ih => rw [pow_succ, succ_nsmul, Nat.succ_mul]; exact ih.mul h
theorem growth_condition_siegel_parabolic_covering.height_prod_le {ι : Type} (s : Finset ι) {k : ι → ℕ} {μ : ι → neighborhood_structure r ℚ} {f : ι → triplet_structure (g + r) → ℂ}
    (h : ∀ i, growth_condition_siegel_parabolic_covering M (k i) (μ i) (f i)) : growth_condition_siegel_parabolic_covering M (∑ i ∈ s, k i) (∑ i ∈ s, μ i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using growth_condition_siegel_parabolic_covering.one_2
  | insert a s ha ih => simp only [Finset.sum_insert ha, Finset.prod_insert ha]; exact (h a).mul ih

def exists_bounded_solution_with_divisibility (g M k : ℕ) (Q : Set (neighborhood_structure r ℚ)) : Submodule ℂ (triplet_structure (g + r) → ℂ) := Submodule.span ℂ {f | ∃ μ ∈ Q, growth_condition_siegel_parabolic_covering M k μ f}
theorem growth_condition_siegel_parabolic_covering.shifted_set (h : growth_condition_siegel_parabolic_covering M k μ f) (m : μ ∈ Q) : f ∈ exists_bounded_solution_with_divisibility g M k Q := Submodule.subset_span ⟨μ, m, h⟩
theorem linear_map_preserves_growth_class (φ : (triplet_structure (g + r) → ℂ) →ₗ[ℂ] triplet_structure (g + r) → ℂ) (h : ∀ μ ∈ Q, ∀ f, growth_condition_siegel_parabolic_covering M k μ f → φ f ∈ exists_bounded_solution_with_divisibility g M k' Q')
    (m : f ∈ exists_bounded_solution_with_divisibility g M k Q) : φ f ∈ exists_bounded_solution_with_divisibility g M k' Q' :=
  (Submodule.span_le (p := (exists_bounded_solution_with_divisibility g M k' Q').comap φ)).2 (by rintro f ⟨μ, a, b⟩; exact h μ a f b) m
theorem product_preserves_growth_class (h : f ∈ exists_bounded_solution_with_divisibility g M k Q) (h' : f' ∈ exists_bounded_solution_with_divisibility g M k' Q') (q : ∀ a ∈ Q, ∀ b ∈ Q', a + b ∈ Q'') :
    f * f' ∈ exists_bounded_solution_with_divisibility g M (k + k') Q'' :=
  linear_map_preserves_growth_class (LinearMap.mulRight ℂ f') (fun μ a f b => linear_map_preserves_growth_class (LinearMap.mulLeft ℂ f)
    (fun μ' a' _ b' => (b.mul b').shifted_set (q μ a μ' a')) h') h
def orthogonal_idempotent_decomposition_spectral_decomposition_core (𝒬 : ℕ → Set (neighborhood_structure r ℚ)) : Prop := 0 ∈ 𝒬 0 ∧ ∀ i j, ∀ a ∈ 𝒬 i, ∀ b ∈ 𝒬 j, a + b ∈ 𝒬 (i + j)
theorem finprod_preserves_growth_class {𝒬 : ℕ → Set (neighborhood_structure r ℚ)} (q : orthogonal_idempotent_decomposition_spectral_decomposition_core 𝒬) {ι : Type} (s : Finset ι) {k d : ι → ℕ} {f : ι → triplet_structure (g + r) → ℂ}
    (h : ∀ i ∈ s, f i ∈ exists_bounded_solution_with_divisibility g M (k i) (𝒬 (d i))) : ∏ i ∈ s, f i ∈ exists_bounded_solution_with_divisibility g M (∑ i ∈ s, k i) (𝒬 (∑ i ∈ s, d i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using growth_condition_siegel_parabolic_covering.one_2.shifted_set q.1
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact product_preserves_growth_class (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) (q.2 _ _)
theorem pow_preserves_growth_class {𝒬 : ℕ → Set (neighborhood_structure r ℚ)} (q : orthogonal_idempotent_decomposition_spectral_decomposition_core 𝒬) {d : ℕ} (h : f ∈ exists_bounded_solution_with_divisibility g M k (𝒬 d)) (n : ℕ) :
    f ^ n ∈ exists_bounded_solution_with_divisibility g M (n * k) (𝒬 (n * d)) := by
  simpa using finprod_preserves_growth_class q (Finset.range n) (k := fun _ => k) (d := fun _ => d) (f := fun _ => f) fun _ _ => h
theorem homogeneous_eval_preserves_growth_class {𝒬 : ℕ → Set (neighborhood_structure r ℚ)} (q : orthogonal_idempotent_decomposition_spectral_decomposition_core 𝒬) {κ : Type} [Fintype κ] {d n : ℕ} {x : triplet_structure (g + r) → κ → ℂ}
    (h : ∀ i, (fun T => x T i) ∈ exists_bounded_solution_with_divisibility g M k (𝒬 d)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous n) :
    (fun T => eval (x T) P) ∈ exists_bounded_solution_with_divisibility g M (n * k) (𝒬 (n * d)) := by
  have : (fun T => eval (x T) P) = ∑ m ∈ P.support, P.coeff m • ∏ i, (fun T => x T i) ^ m i := by
    funext T; simp [eval_eq']
  rw [this]
  refine Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ ?_
  have e : ∑ i, m i = n := by
    have := hP (mem_support_iff.1 hm)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at this
    simpa using this
  rw [← e, Finset.sum_mul, Finset.sum_mul]
  exact finprod_preserves_growth_class q _ fun i _ => pow_preserves_growth_class q (h i) _
theorem growth_class_finitely_supported_decomposition (h : f ∈ exists_bounded_solution_with_divisibility g M k Q) : ∃ c : neighborhood_structure r ℚ →₀ (triplet_structure (g + r) → ℂ), (∀ μ, growth_condition_siegel_parabolic_covering M k μ (c μ)) ∧
    (∀ μ ∈ c.support, μ ∈ Q) ∧ f = ∑ μ ∈ c.support, c μ := by
  classical
  change ∃ c : neighborhood_structure r ℚ →₀ (triplet_structure (g + r) → ℂ), _ ∧ _ ∧ f = c.sum fun _ u => u
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨μ, a, b⟩ := hf
    refine ⟨Finsupp.single μ f, fun ν => ?_, fun ν h => ?_, by simp⟩
    · rw [Finsupp.single_apply]; split_ifs with e
      exacts [e ▸ b, growth_condition_siegel_parabolic_covering.integrable_zero_2]
    · exact Finset.mem_singleton.1 (Finsupp.support_single_subset h) ▸ a
  | zero => exact ⟨0, fun _ => growth_condition_siegel_parabolic_covering.integrable_zero_2, by simp, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨c, x, y, rfl⟩ := a
    obtain ⟨c', x', y', rfl⟩ := b
    exact ⟨c + c', fun μ => (x μ).add (x' μ), fun μ h => (Finset.mem_union.1 (Finsupp.support_add h)).elim (y μ) (y' μ),
      (Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl).symm⟩
  | smul t _ _ a =>
    obtain ⟨c, x, y, rfl⟩ := a
    exact ⟨t • c, fun μ => (x μ).smul t, fun μ h => y μ (Finsupp.support_smul h), by
      rw [Finsupp.sum_smul_index' fun _ => rfl, Finsupp.smul_sum]⟩

def Z_F_family (μ : neighborhood_structure r ℚ) : Multiplicative (triplet_structure r) →* ℂ where
  toFun S := weighted_trace μ (S.toAdd + S.toAddᵀ)
  map_one' := by simp [theta_zero_matrix]
  map_mul' S S' := by rw [← weighted_trace_additive_to_multiplicative, toAdd_mul, transpose_add]; congr 1; abel
theorem symmetric_character_injective (h : μ.IsSymm) (h' : μ'.IsSymm) (e : Z_F_family μ = Z_F_family μ') : μ = μ' := by
  ext i j
  have := congrArg norm (DFunLike.congr_fun e (Multiplicative.ofAdd (Matrix.single j i I)))
  have k : ∀ ν : neighborhood_structure r ℚ, ν.IsSymm → (map_to_real_x ν * (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im).trace =
      2 * (ν i j : ℝ) := fun ν s => by
    have : (Matrix.single j i I + (Matrix.single j i I)ᵀ).map im = Matrix.single j i 1 + Matrix.single i j 1 := by
      ext a b; simp [Matrix.single_apply, apply_ite im, and_comm]
    rw [this, Matrix.mul_add, trace_add, trace_mul_single, trace_mul_single]
    simp [map_to_real_x, s.apply i j, two_mul]
  change ‖weighted_trace μ _‖ = ‖weighted_trace μ' _‖ at this
  rw [theta_norm_formula_siegel_parabolic_covering, theta_norm_formula_siegel_parabolic_covering, Real.exp_eq_exp, toAdd_ofAdd, k μ h, k μ' h'] at this
  have p := Real.pi_pos
  exact_mod_cast (by nlinarith : (μ i j : ℝ) = μ' i j)

def structure_involution_properties (Γ : Subgroup (multiplicative_submultiplicative (g + r))) (k : ℕ) (f : triplet_structure (g + r) → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ T ∈ extended_siegel_domain g r, f (multiplicative_action_instance γ.1 T) = (den γ.1 T).det ^ k * f T
theorem split (H : derivation_basis_structure) {Γ : Subgroup (multiplicative_submultiplicative (g + r))} (hΓ : ∀ γ ∈ Γ, fixes_low_vectors γ) (h : f ∈ exists_bounded_solution_with_divisibility g M k' Q) (q : ∀ μ ∈ Q, μ.IsSymm)
    (i : structure_involution_properties Γ k f) : ∃ (s : Finset (neighborhood_structure r ℚ)) (c : neighborhood_structure r ℚ → triplet_structure (g + r) → ℂ),
      (∀ μ ∈ s, μ ∈ Q ∧ growth_condition_siegel_parabolic_covering M k' μ (c μ) ∧ structure_involution_properties Γ k (c μ)) ∧ f = ∑ μ ∈ s, c μ := by
  obtain ⟨c, w, m, rfl⟩ := growth_class_finitely_supported_decomposition h
  refine ⟨_, c, fun μ hμ => ⟨m μ hμ, w μ, fun γ hγ T hT => sub_eq_zero.1 ?_⟩, rfl⟩
  have li := (linearIndependent_monoidHom (Multiplicative (triplet_structure r)) ℂ).comp (fun ν : c.support => Z_F_family ν.1)
    fun a b e => Subtype.ext (symmetric_character_injective (q _ (m _ a.2)) (q _ (m _ b.2)) e)
  refine Fintype.linearIndependent_iff.1 li (fun ν => c ν (multiplicative_action_instance γ.1 T) - (den γ.1 T).det ^ k * c ν T)
    (funext fun S => ?_) ⟨μ, hμ⟩
  have witt_trunc_lift := isSymm_add_transpose_self S.toAdd
  obtain ⟨a, -, -, b⟩ := H.matrix_block_embedding hT witt_trunc_lift
  have := i γ hγ _ a
  rw [(b γ (hΓ γ hγ)).1, (b γ (hΓ γ hγ)).2, ← sub_eq_zero, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_coe_sort] at this
  rw [Finset.sum_apply, Pi.zero_apply, ← this]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [(w ν).idx _ (H.action_preserves_parabolic (hΓ γ hγ) hT) _ witt_trunc_lift, (w ν).idx _ hT _ witt_trunc_lift]
  change _ * weighted_trace _ _ = _
  ring

def fiber_set_bounded_dependence_structure (k : ℕ) (γ : multiplicative_submultiplicative (g + r)) : (triplet_structure (g + r) → ℂ) →ₗ[ℂ] triplet_structure (g + r) → ℂ where
  toFun f T := f (multiplicative_action_instance γ.1 T) / (den γ.1 T).det ^ k
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
theorem growth_condition_siegel_parabolic_covering.fiber_set_bounded_dependence_structure (H : derivation_basis_structure) {𝒯} (l : filtration_pair g M 𝒯) {γ : multiplicative_submultiplicative (g + r)} (p : fixes_low_vectors γ) (h : growth_condition_siegel_parabolic_covering M (2 * k) μ f) :
    growth_condition_siegel_parabolic_covering M (2 * k) μ (fiber_set_bounded_dependence_structure k γ f) := by
  obtain ⟨C, c0, b⟩ := h.extract_witness_from_existential_bounded_field_degree_framework
  refine ⟨((h.jet_implies.comp (entry_differentiable γ.1 fun T a => H.det_nonzero_one_point p a) fun T a => H.action_preserves_parabolic p a).mul
    (((det_differentiable_on_siegel_parabolic_covering (A := fun T => den γ.1 (Matrix.of T)) (affine_matrix_differentiable_siegel_parabolic_covering _ _ _)).pow k).inv
      fun T a => pow_ne_zero _ (H.det_nonzero_one_point p a))).congr fun T _ => div_eq_mul_inv _ _,
    fun T a S s => ?_, C, c0, fun T a => ?_⟩
  · change f _ / _ = _ * (f _ / _)
    rw [((H.matrix_block_embedding a s).2.2.2 γ p).1, ((H.matrix_block_embedding a s).2.2.2 γ p).2, h.idx _ (H.action_preserves_parabolic p a) S s, mul_div_assoc]
  · have := b _ (H.action_preserves_parabolic p a)
    rw [H.norm_ratio_identity_parabolic_decomposition l p a, theta_norm_formula_siegel_parabolic_covering, H.imaginary_part_map_invariance p a, ← theta_norm_formula_siegel_parabolic_covering] at this
    change ‖f _ / _‖ ≤ _
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.2 (H.det_nonzero_one_point p a)) k)]
    exact this.trans_eq (by ring)

theorem norm_exp_lam_k (H : derivation_basis_structure) {𝒯} (l : filtration_pair g M 𝒯) {Γ Γ₁ : Subgroup (multiplicative_submultiplicative (g + r))} (hΓ : ∀ γ ∈ Γ, fixes_low_vectors γ)
    (proper_subgroup_existence : ∃ G : Set (multiplicative_submultiplicative (g + r)), G.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ G, γ' ∈ Γ ∧ γ'⁻¹ * γ ∈ Γ₁)
    {𝒬 : ℕ → Set (neighborhood_structure r ℚ)} (q : orthogonal_idempotent_decomposition_spectral_decomposition_core 𝒬) {d : ℕ} (h : f ∈ exists_bounded_solution_with_divisibility g M (2 * k) (𝒬 d)) (i : structure_involution_properties Γ₁ k f) :
    ∃ n, ∃ F ∈ exists_bounded_solution_with_divisibility g M (2 * (n * k)) (𝒬 (n * d)), structure_involution_properties Γ (n * k) F ∧
      ∀ T ∈ extended_siegel_domain g r, F T = 0 ↔ ∃ γ ∈ Γ, f (multiplicative_action_instance γ.1 T) = 0 := by
  obtain ⟨G, constraint_function, proper_subgroup_existence⟩ := proper_subgroup_existence
  have : Finite (Γ ⧸ Γ₁.subgroupOf Γ) := Set.finite_univ_iff.1
    (((constraint_function.preimage Subtype.val_injective.injOn).image QuotientGroup.mk).subset fun x _ => by
      obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨γ', a, b, c⟩ := proper_subgroup_existence γ γ.2
      exact ⟨⟨γ', b⟩, a, QuotientGroup.eq.2 c⟩)
  have := Fintype.ofFinite (Γ ⧸ Γ₁.subgroupOf Γ)
  have matrix_right_inverse : ∀ γ ∈ Γ, ∀ δ ∈ Γ, ∀ T ∈ extended_siegel_domain g r, fiber_set_bounded_dependence_structure k δ f (multiplicative_action_instance γ.1 T) = (den γ.1 T).det ^ k * fiber_set_bounded_dependence_structure k (δ * γ) f T :=
    fun γ a δ b T t => by
      change f _ / _ = _ * (f _ / _)
      have := H.det_nonzero_one_point (hΓ γ a) t
      rw [H.bounded_mul_F (hΓ γ a) (hΓ δ b) t, H.den_det_multiplicative (hΓ γ a) (hΓ δ b) t, mul_pow]; field_simp
  have matrix_left_inverse : ∀ γ : Γ, ∀ T ∈ extended_siegel_domain g r,
      fiber_set_bounded_dependence_structure k ((QuotientGroup.mk γ : Γ ⧸ Γ₁.subgroupOf Γ).out : Γ).1⁻¹ f T = fiber_set_bounded_dependence_structure k γ.1⁻¹ f T := fun γ T t => by
    obtain ⟨η, e⟩ := QuotientGroup.mk_out_eq_mul (Γ₁.subgroupOf Γ) γ
    have a := hΓ _ (Γ.inv_mem γ.2)
    have b := hΓ _ (Γ.inv_mem η.1.2)
    have := H.det_nonzero_one_point b (H.action_preserves_parabolic a t)
    rw [e, Subgroup.coe_mul, _root_.mul_inv_rev]
    change f _ / _ = f _ / _
    rw [H.bounded_mul_F a b t, H.den_det_multiplicative a b t, i η.1.1⁻¹ (Γ₁.inv_mem η.2) _ (H.action_preserves_parabolic a t), mul_pow, mul_div_mul_left _ _ (pow_ne_zero k this)]
  refine ⟨Fintype.card (Γ ⧸ Γ₁.subgroupOf Γ), ∏ x : Γ ⧸ Γ₁.subgroupOf Γ, fiber_set_bounded_dependence_structure k (x.out : Γ).1⁻¹ f, ?_, fun γ a T t => ?_,
    fun T t => ?_⟩
  · have := finprod_preserves_growth_class q Finset.univ (k := fun _ => 2 * k) (d := fun _ => d) fun (x : Γ ⧸ Γ₁.subgroupOf Γ) _ =>
      linear_map_preserves_growth_class (fiber_set_bounded_dependence_structure k (x.out : Γ).1⁻¹) (fun μ a f b => (b.fiber_set_bounded_dependence_structure H l (hΓ _ (Γ.inv_mem x.out.2))).shifted_set a) h
    simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_left_comm] using this
  · rw [Finset.prod_apply, Finset.prod_apply, ← Equiv.prod_comp (MulAction.toPerm (⟨γ, a⟩⁻¹ : Γ)) fun x => fiber_set_bounded_dependence_structure k _ f T,
      mul_comm _ k, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [matrix_right_inverse γ a _ (Γ.inv_mem x.out.2) T t, MulAction.toPerm_apply, ← MulAction.Quotient.mk_smul_out, matrix_left_inverse _ T t]
    simp
  · rw [Finset.prod_apply, Finset.prod_eq_zero_iff]
    have z : ∀ γ ∈ Γ, fiber_set_bounded_dependence_structure k γ f T = 0 ↔ f (multiplicative_action_instance γ.1 T) = 0 := fun γ a =>
      div_eq_zero_iff.trans (or_iff_left (pow_ne_zero _ (H.det_nonzero_one_point (hΓ γ a) t)))
    exact ⟨fun ⟨x, _, e⟩ => ⟨_, Γ.inv_mem x.out.2, (z _ (Γ.inv_mem x.out.2)).1 e⟩, fun ⟨γ, a, e⟩ =>
      ⟨QuotientGroup.mk ⟨γ⁻¹, Γ.inv_mem a⟩, Finset.mem_univ _, by rw [matrix_left_inverse _ T t, inv_inv]; exact (z γ a).2 e⟩⟩

end theta_series_lie_algebra.siegel_parabolic_covering
