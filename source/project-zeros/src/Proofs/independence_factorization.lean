module

public import Proofs.modular_form_convolution

public import Proofs.finset_sum_pairing_identities

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

section separating_tuple

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → product_finite_type → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem uniform_random_variable.surjective {Z : product_finite_type → Γ} (h : uniform_random_variable Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [probability_x, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem uniform_random_variable.indep_respects_indistinguishability {Z Z' : product_finite_type → Γ} (h : uniform_random_variable Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    uniform_random_variable Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using independent_family_measure.indep_equiv_map h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem split_preserves_property (he : uniform_random_variable fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    uniform_random_variable (shifted_pair (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  independent_family_measure.indep_equiv_map he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem indep_from_predicate_partition (he : uniform_random_variable fun ω a => e a ω) (P : τ → Prop) {Z : product_finite_type → Δ} {Z' : product_finite_type → Θ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (indep_pair_iff_probabilistic_independence_bounds_3.1 (split_preserves_property he P)).2.2
    (fun ω ω' hw => one_point_weighted_sum_probabilistic_independence_bounds ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem equidistributed_pair_iff {E₁ E₂ : product_finite_type → Γ} : (uniform_random_variable fun ω α => ![E₁, E₂] α ω) ↔ uniform_random_variable (shifted_pair E₁ E₂) := by
  refine ⟨fun h => independent_family_measure.indep_equiv_map h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert independent_family_measure.indep_equiv_map h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]

theorem indep_conditional_expectation_factorization (he : uniform_random_variable fun ω a => e a ω) (s : Finset τ) {Z : product_finite_type → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    kernel_quotient_path_construction W Z = span_of_finset_pairwise s fun a => kernel_quotient_path_construction W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := exists_normed_set_containing_family (indep_pi_iff.1 he).2 (x := fun a => kernel_quotient_path_construction W (e a))
    fun a => ⟨loc_implies_of_construction ((indep_pi_iff.1 he).1 a).1, W_Z_satisfies_predicate ((indep_pi_iff.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [finset_sum_eq_zero_of_all_zero (by simp), W_eq_of_mutual_equiv (Z' := fun _ : product_finite_type => ())
      (fun ω ω' _ => (one_point_weighted_sum_probabilistic_independence_bounds ω ω').2 (by simp)) (fun _ _ _ => rfl), W_const_eq_zero]
  | insert a s ha ih =>
    rw [independent_sum_insert hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (indep_pair_map_add_and_orthogonal (indep_from_predicate_partition he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact W_eq_of_mutual_equiv (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem indep_conditional_expectation_orthogonality {Z : product_finite_type → Δ} {Z' : product_finite_type → Θ} (h : Indep Z Z') {y : W.M.F} (hy : stabilizer_of_coloring Z y) :
    inner_product_form y (kernel_quotient_path_construction W (shifted_pair Z Z')) = inner_product_form y (kernel_quotient_path_construction W Z) ∧ inner_product_form y (kernel_quotient_path_construction W Z') = 0 := by
  refine ⟨?_, by rw [inner_symm_normed_cone_structure]; exact inner_indep_families_zero (Indep.symm h) (loc_implies_of_construction h.2.1) (W_Z_satisfies_predicate h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := pythagorean_indep_families (Indep.symm h) (x := kernel_quotient_path_construction W Z') (x' := 0) (y := kernel_quotient_path_construction W Z) (y' := y)
    (loc_implies_of_construction h.2.1) (fun _ _ => by rw [inner_symm_normed_cone_structure, inner_zero_right_normed_cone_structure_3])
    (by simpa using loc_implies_of_construction h.2.1) (W_Z_satisfies_predicate h.2.1) (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) (W_Z_satisfies_predicate h.1) hy
  rw [op_commutativity 0 y, op_zero_right, inner_zero_right_normed_cone_structure_3, zero_add] at hip
  rw [(indep_pair_map_add_and_orthogonal h).1, op_commutativity, inner_symm_normed_cone_structure, hip, inner_symm_normed_cone_structure]

end separating_tuple

section Frames

variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

private theorem nat_mod_pow_iff_digitwise (p a b : ℕ) :
    ∀ i : ℕ, a % p ^ i = b % p ^ i ↔ ∀ k < i, a / p ^ k % p = b / p ^ k % p
  | 0 => by simp [Nat.mod_one]
  | i + 1 => by
    have hd := pow_dvd_pow p i.le_succ
    rw [Nat.forall_lt_succ_right, ← nat_mod_pow_iff_digitwise p a b i]
    refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h1, h2⟩ => by rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]⟩
    · rw [← Nat.mod_mod_of_dvd a hd, h, Nat.mod_mod_of_dvd b hd]
    · rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self b, ← pow_succ, h]

theorem zmod_truncation_iff_digitwise {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    residual_map p i x = residual_map p i y ↔ ∀ k < i, tensor_decomposition_constrained p k x = tensor_decomposition_constrained p k y := by
  simp only [residual_map, tensor_decomposition_constrained, ZMod.natCast_eq_natCast_iff']
  exact nat_mod_pow_iff_digitwise p x.val y.val i

def zmod_digitwise_reconstruction (a : σ → ZMod (p ^ n)) (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (digit_bijective n)).symm fun i : Fin n => mod_p_linear_combination i a E ω

theorem teichmuller_lift_compose_eq (a : σ → ZMod (p ^ n)) (E : σ → product_finite_type → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    tensor_decomposition_constrained p i ∘ zmod_digitwise_reconstruction a E = mod_p_linear_combination i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (digit_bijective (p := p) n)).apply_symm_apply
    (fun j : Fin n => mod_p_linear_combination j a E ω)) ⟨i, hi⟩

def equivalence_of_kernels (E L : σ → product_finite_type → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, residual_map p i (E α ω) = residual_map p i (E α ω')) ↔ ∀ α, residual_map p i (L α ω) = residual_map p i (L α ω')

variable [DecidableEq σ] {E L : σ → product_finite_type → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem equivalence_of_kernels.psi_bot_comap (h : equivalence_of_kernels E L) (ω ω' : product_finite_type) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [reduction_at_n_is_identity, funext_iff] using h n le_rfl ω ω'

theorem equivalence_of_kernels.unit_interval_measure (h : equivalence_of_kernels E L) (hE : uniform_random_variable fun ω α => E α ω) : uniform_random_variable fun ω α => L α ω :=
  hE.indep_respects_indistinguishability h.psi_bot_comap

theorem unit_matrix_gives_equiv_extension (E : σ → product_finite_type → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    equivalence_of_kernels E fun α => integral_step_def (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => residual_map p i (integral_step_def (g α) E ω)) = M.mulVec fun β => residual_map p i (E β ω) := by
    intro ω; funext α
    simp only [integral_step_def, equals_cast_hom hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem reduce_mod_p_eq_cast (x : ZMod (p ^ (n + 1))) :
    tensor_decomposition_constrained p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, tensor_decomposition_constrained, pow_zero, Nat.div_one]

theorem unit_matrix_equiv_extension_mod_p_pow (E : σ → product_finite_type → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    equivalence_of_kernels E fun α => zmod_digitwise_reconstruction (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => tensor_decomposition_constrained p k (zmod_digitwise_reconstruction (g α) E ω)) = M.mulVec fun β => tensor_decomposition_constrained p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := tensor_decomposition_constrained p k), teichmuller_lift_compose_eq _ _ hk]
    simp only [mod_p_linear_combination, integral_step_def, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, reduce_mod_p_eq_cast]
  have hk : ∀ k < i, ((∀ α, tensor_decomposition_constrained p k (zmod_digitwise_reconstruction (g α) E ω) = tensor_decomposition_constrained p k (zmod_digitwise_reconstruction (g α) E ω')) ↔
      ∀ β, tensor_decomposition_constrained p k (E β ω) = tensor_decomposition_constrained p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [zmod_truncation_iff_digitwise hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem multivariate_to_univariate (hE : uniform_random_variable fun ω α => E α ω) :
    uniform_random_variable fun ω (a : σ × Fin n) => (tensor_decomposition_constrained p a.2 ∘ E a.1) ω :=
  independent_family_measure.indep_equiv_map hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (digit_bijective (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end entropy_decomposition_determinant.probabilistic_independence_bounds
