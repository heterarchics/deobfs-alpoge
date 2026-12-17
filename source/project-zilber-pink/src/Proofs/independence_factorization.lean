module

public import Proofs.multilinear_form_pairing

public import Proofs.finset_sum_pairing_identities

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep (mono symm)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds.Indep
namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
export _root_.entropy_decomposition_determinant.probabilistic_independence_bounds (exists_normed_set_containing_family digit_bijective finset_sum_eq_zero_of_all_zero weighted_avg_insert_decompose equals_cast_hom indep_pi_iff)
end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
namespace entropy_decomposition_determinant.structure_equiv_lift
end entropy_decomposition_determinant.structure_equiv_lift
open entropy_decomposition_determinant.structure_equiv_lift

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
open _root_.entropy_decomposition_determinant _root_.entropy_decomposition_determinant.probabilistic_independence_bounds

open normed_smul_metric_space katet_metric_space

section separating_tuple

variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → saturation_set → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem proper_analytic_action_data.surjective {Z : saturation_set → Γ} (h : proper_analytic_action_data Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have h0 := h.2 c
  simp [probability_x, not_exists.1 hc] at h0
  exact Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne' h0.symm

omit [Fintype τ] [DecidableEq τ] in
theorem proper_analytic_action_data.indep_respects_indistinguishability {Z Z' : saturation_set → Γ} (h : proper_analytic_action_data Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') :
    proper_analytic_action_data Z' := by
  have hs := h.surjective
  let f : Γ → Γ := fun c => Z' (hs c).choose
  have hf : ∀ ω, f (Z ω) = Z' ω := fun ω => (e _ _).1 (hs (Z ω)).choose_spec
  have hinj : Function.Injective f := fun a b hab => by
    simpa only [(hs a).choose_spec, (hs b).choose_spec] using (e _ _).2 hab
  simpa [hf] using independent_family_measure.equiv_preserves_valid_config h (Equiv.ofBijective f hinj.bijective_of_finite)

theorem indep_split_by_predicate (he : proper_analytic_action_data fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    proper_analytic_action_data (pair_height_add (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  independent_family_measure.equiv_preserves_valid_config he (Equiv.piEquivPiSubtypeProd P fun _ => Γ)

theorem indep_from_predicate_partition (he : proper_analytic_action_data fun ω a => e a ω) (P : τ → Prop) {Z : saturation_set → Δ} {Z' : saturation_set → Θ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact Indep.mono (indep_pair_iff_probabilistic_independence_bounds_3.1 (indep_split_by_predicate he P)).2.2
    (fun ω ω' hw => one_point_weighted_sum_probabilistic_independence_bounds ω ω' fun a ha => congrFun hw ⟨a, ha⟩)
    fun ω ω' hw => hZ' ω ω' fun a ha => congrFun hw ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem equidistributed_pair_iff {E₁ E₂ : saturation_set → Γ} : (proper_analytic_action_data fun ω α => ![E₁, E₂] α ω) ↔ proper_analytic_action_data (pair_height_add E₁ E₂) := by
  refine ⟨fun h => independent_family_measure.equiv_preserves_valid_config h (finTwoArrowEquiv Γ), fun h => ?_⟩
  convert independent_family_measure.equiv_preserves_valid_config h (finTwoArrowEquiv Γ).symm using 2 with ω
  simp [funext_iff, Fin.forall_fin_two]

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]

theorem indep_conditional_expectation_factorization (he : proper_analytic_action_data fun ω a => e a ω) (s : Finset τ) {Z : saturation_set → Δ}
    (one_point_weighted_sum_probabilistic_independence_bounds : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') :
    gamma_condition W Z = span_of_finset_pairwise s fun a => gamma_condition W (e a) := by
  classical
  obtain ⟨𝒦, hK, hx, -⟩ := exists_normed_set_containing_family (indep_pi_iff.1 he).2 (x := fun a => gamma_condition W (e a))
    fun a => ⟨loc_implies_of_construction ((indep_pi_iff.1 he).1 a).1, W_Z_satisfies_predicate ((indep_pi_iff.1 he).1 a).1⟩
  induction s using Finset.induction_on generalizing Δ with
  | empty =>
    rw [finset_sum_eq_zero_of_all_zero (by simp), W_eq_of_mutual_equiv (Z' := fun _ : saturation_set => ())
      (fun ω ω' _ => (one_point_weighted_sum_probabilistic_independence_bounds ω ω').2 (by simp)) (fun _ _ _ => rfl), W_const_eq_zero]
  | insert a s ha ih =>
    rw [weighted_avg_insert_decompose hK ha fun i _ => hx i, ← ih (Z := fun ω (b : s) => e b ω)
      (fun ω ω' => by simp [funext_iff]), ← (indep_pair_map_add_and_orthogonal (indep_from_predicate_partition he (· = a) (Z := e a)
      (Z' := fun ω (b : s) => e b ω) (fun ω ω' h => h a rfl)
      fun ω ω' h => funext fun b => h b (by rintro rfl; exact ha b.2))).1]
    exact W_eq_of_mutual_equiv (fun ω ω' h => by simp_all [funext_iff]) fun ω ω' h => by simp_all

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem indep_conditional_expectation_orthogonality {Z : saturation_set → Δ} {Z' : saturation_set → Θ} (h : Indep Z Z') {y : W.M.F} (hy : stabilizer_of_coloring Z y) :
    fin_sum_inclusion y (gamma_condition W (pair_height_add Z Z')) = fin_sum_inclusion y (gamma_condition W Z) ∧ fin_sum_inclusion y (gamma_condition W Z') = 0 := by
  refine ⟨?_, by rw [hermitian_trace_form_symmetric]; exact inner_indep_families_zero (Indep.symm h) (loc_implies_of_construction h.2.1) (W_Z_satisfies_predicate h.2.1) hy⟩
  obtain ⟨-, hip, -⟩ := pythagorean_indep_families (Indep.symm h) (x := gamma_condition W Z') (x' := 0) (y := gamma_condition W Z) (y' := y)
    (loc_implies_of_construction h.2.1) (fun _ _ => by rw [hermitian_trace_form_symmetric, inner_zero_right_normed_cone_structure_3])
    (by simpa using loc_implies_of_construction h.2.1) (W_Z_satisfies_predicate h.2.1) (fun g _ => smul_zero_eq_zero_indexed_family_kernel_3 g) (W_Z_satisfies_predicate h.1) hy
  rw [op_commutativity 0 y, op_zero_right, inner_zero_right_normed_cone_structure_3, zero_add] at hip
  rw [(indep_pair_map_add_and_orthogonal h).1, op_commutativity, hermitian_trace_form_symmetric, hip, hermitian_trace_form_symmetric]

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
    truncated_composition_in_kernel p i x = truncated_composition_in_kernel p i y ↔ ∀ k < i, distribution_concentration_property p k x = distribution_concentration_property p k y := by
  simp only [truncated_composition_in_kernel, distribution_concentration_property, ZMod.natCast_eq_natCast_iff']
  exact nat_mod_pow_iff_digitwise p x.val y.val i

def zmod_digitwise_reconstruction (a : σ → ZMod (p ^ n)) (E : σ → saturation_set → ZMod (p ^ n)) : saturation_set → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (digit_bijective n)).symm fun i : Fin n => mod_p_linear_combination i a E ω

theorem teichmuller_lift_compose_eq (a : σ → ZMod (p ^ n)) (E : σ → saturation_set → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    distribution_concentration_property p i ∘ zmod_digitwise_reconstruction a E = mod_p_linear_combination i a E :=
  funext fun ω => congrFun ((Equiv.ofBijective _ (digit_bijective (p := p) n)).apply_symm_apply
    (fun j : Fin n => mod_p_linear_combination j a E ω)) ⟨i, hi⟩

def equivalence_of_kernels (E L : σ → saturation_set → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, truncated_composition_in_kernel p i (E α ω) = truncated_composition_in_kernel p i (E α ω')) ↔ ∀ α, truncated_composition_in_kernel p i (L α ω) = truncated_composition_in_kernel p i (L α ω')

variable [DecidableEq σ] {E L : σ → saturation_set → ZMod (p ^ n)}

omit [Fintype σ] [DecidableEq σ] in
theorem equivalence_of_kernels.equiv_extension_pointwise_iff (h : equivalence_of_kernels E L) (ω ω' : saturation_set) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [reduction_at_n_is_identity, funext_iff] using h n le_rfl ω ω'

theorem equivalence_of_kernels.equiv_extension_preserves_injectivity (h : equivalence_of_kernels E L) (hE : proper_analytic_action_data fun ω α => E α ω) : proper_analytic_action_data fun ω α => L α ω :=
  hE.indep_respects_indistinguishability h.equiv_extension_pointwise_iff

theorem unit_matrix_gives_equiv_extension (E : σ → saturation_set → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    equivalence_of_kernels E fun α => linear_combination_of_evaluations (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).mapMatrix g
  have key : ∀ ω, (fun α => truncated_composition_in_kernel p i (linear_combination_of_evaluations (g α) E ω)) = M.mulVec fun β => truncated_composition_in_kernel p i (E β ω) := by
    intro ω; funext α
    simp only [linear_combination_of_evaluations, equals_cast_hom hi, map_sum, map_mul, M, Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Matrix.map_apply]
  beta_reduce
  rw [← funext_iff, ← funext_iff, key, key, (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff]

theorem teichmuller_zero_is_cast (x : ZMod (p ^ (n + 1))) :
    distribution_concentration_property p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, distribution_concentration_property, pow_zero, Nat.div_one]

theorem unit_matrix_equiv_extension_mod_p_pow (E : σ → saturation_set → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))}
    (hg : IsUnit g) :
    equivalence_of_kernels E fun α => zmod_digitwise_reconstruction (g α) E := by
  intro i hi ω ω'
  set M := (ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)).mapMatrix g
  have key : ∀ k < n + 1, ∀ ω,
      (fun α => distribution_concentration_property p k (zmod_digitwise_reconstruction (g α) E ω)) = M.mulVec fun β => distribution_concentration_property p k (E β ω) := by
    intro k hk ω; funext α
    rw [← Function.comp_apply (f := distribution_concentration_property p k), teichmuller_lift_compose_eq _ _ hk]
    simp only [mod_p_linear_combination, linear_combination_of_evaluations, Matrix.mulVec, dotProduct, M, RingHom.mapMatrix_apply, Matrix.map_apply,
      Function.comp, teichmuller_zero_is_cast]
  have hk : ∀ k < i, ((∀ α, distribution_concentration_property p k (zmod_digitwise_reconstruction (g α) E ω) = distribution_concentration_property p k (zmod_digitwise_reconstruction (g α) E ω')) ↔
      ∀ β, distribution_concentration_property p k (E β ω) = distribution_concentration_property p k (E β ω')) := fun k hki => by
    rw [← funext_iff, ← funext_iff, key k (hki.trans_le hi), key k (hki.trans_le hi)]
    exact (Matrix.mulVec_injective_of_isUnit (hg.map _)).eq_iff
  beta_reduce
  simp only [zmod_truncation_iff_digitwise hi]
  exact ⟨fun hE α k hki => (hk k hki).2 (fun β => hE β k hki) α,
    fun hL α k hki => (hk k hki).1 (fun β => hL β k hki) α⟩

theorem multivariate_to_univariate (hE : proper_analytic_action_data fun ω α => E α ω) :
    proper_analytic_action_data fun ω (a : σ × Fin n) => (distribution_concentration_property p a.2 ∘ E a.1) ω :=
  independent_family_measure.equiv_preserves_valid_config hE ((Equiv.piCongrRight fun _ =>
    Equiv.ofBijective _ (digit_bijective (p := p) n)).trans (Equiv.curry _ _ _).symm)

end Frames

end entropy_decomposition_determinant.structure_equiv_lift.entropy_decomposition_determinant.probabilistic_independence_bounds
