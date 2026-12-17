module

public import Proofs.convolution_mf_constructions
public import Proofs.finite_sum_identities

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace entropy_decomposition_determinant.probabilistic_independence_bounds
open normed_smul_metric_space katet_metric_space

section represents
variable {τ Γ Δ Θ : Type} [Fintype τ] [DecidableEq τ] [Fintype Γ] {e : τ → product_finite_type → Γ}

omit [Fintype τ] [DecidableEq τ] in
theorem uniform_random_variable.surjective {Z : product_finite_type → Γ} (h : uniform_random_variable Z) : Function.Surjective Z := fun c => by
  by_contra hc
  have : Nonempty Γ := ⟨c⟩
  have e := h.2 c
  rw [probability_x, Set.eq_empty_of_forall_notMem (s := {ω | Z ω = c}) fun ω hω => hc ⟨ω, hω⟩, measureReal_empty] at e
  exact (one_div_pos.2 (Nat.cast_pos.2 Fintype.card_pos)).ne e

omit [Fintype τ] [DecidableEq τ] in
theorem uniform_random_variable.property_preserved_under_equivalence_probabilistic_independence_bounds {Z Z' : product_finite_type → Γ} (h : uniform_random_variable Z) (e : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : uniform_random_variable Z' := by
  obtain ⟨r, hr⟩ := h.surjective.hasRightInverse
  have inj : Function.Injective (Z' ∘ r) := fun a b hab => by rw [← hr a, ← hr b]; exact (e _ _).2 hab
  have : Z' = Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj) ∘ Z :=
    funext fun ω => (e _ _).1 (hr (Z ω)).symm
  rw [this]
  exact h.comp (equiv_preserves_independence_probabilistic_independence_bounds _)

theorem split_by_predicate_preserves_property (he : uniform_random_variable fun ω a => e a ω) (P : τ → Prop) [DecidablePred P] :
    uniform_random_variable (computable_pair_computable_function_closure_5_2 (fun ω (a : {a // P a}) => e a ω) fun ω (a : {a // ¬P a}) => e a ω) :=
  he.comp (equiv_preserves_independence_probabilistic_independence_bounds (Equiv.piEquivPiSubtypeProd P fun _ => Γ))

theorem independence_from_predicate_split (he : uniform_random_variable fun ω a => e a ω) (P : τ → Prop) {Z : product_finite_type → Δ} {Z' : product_finite_type → Θ}
    (morphism_evaluation_at_points : ∀ ω ω', (∀ a, P a → e a ω = e a ω') → Z ω = Z ω')
    (hZ' : ∀ ω ω', (∀ a, ¬P a → e a ω = e a ω') → Z' ω = Z' ω') : Indep Z Z' := by
  classical
  exact (indep_pair_iff_probabilistic_independence_bounds_2.1 (split_by_predicate_preserves_property he P)).2.2.mono (fun ω ω' h => morphism_evaluation_at_points ω ω' fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => hZ' ω ω' fun a ha => congrFun h ⟨a, ha⟩

omit [Fintype τ] [DecidableEq τ] in
theorem pair_independent {E₁ E₂ : product_finite_type → Γ} : (uniform_random_variable fun ω α => ![E₁, E₂] α ω) ↔ uniform_random_variable (computable_pair_computable_function_closure_5_2 E₁ E₂) := by
  refine ⟨fun h => h.comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv Γ)), fun h => ?_⟩
  convert h.comp (equiv_preserves_independence_probabilistic_independence_bounds (finTwoArrowEquiv Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

variable {K : Type} [Field K] {W : admissible_structure_entropy_decomposition_determinant K} [W.IsDense]
theorem conditional_expectation_factorization (he : uniform_random_variable fun ω a => e a ω) (s : Finset τ) {Z : product_finite_type → Δ}
    (morphism_evaluation_at_points : ∀ ω ω', Z ω = Z ω' ↔ ∀ a ∈ s, e a ω = e a ω') : kernel_quotient_path_construction W Z = box_finset_sum s fun a => kernel_quotient_path_construction W (e a) := by
  obtain ⟨pair_AD_satisfies, ind⟩ := indep_pi_family_iff.1 he
  obtain ⟨𝒦, flat, mem, -⟩ := exists_convex_set_containing_family (W := W) ind fun a => ⟨loc_implies_of_map (pair_AD_satisfies a).1, satisfies_probabilistic_independence_bounds_2 (pair_AD_satisfies a).1⟩
  have key : kernel_quotient_path_construction W (fun ω (a : s) => e a ω) = box_finset_sum s fun a => kernel_quotient_path_construction W (e a) := by
    clear morphism_evaluation_at_points
    induction s using Finset.induction_on with
    | empty =>
      rw [finsum_empty_is_zero, ← gaussian_measure_constant_zero (W := W) ()]
      exact invariant_under_mutual_refinement (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    | insert a s ha ih =>
      rw [finset_barycenter_insert flat ha fun b _ => mem b, ← ih, ← (independent_gaussian_additivity (independence_from_predicate_split he (· = a) (fun _ _ h => h a rfl)
        fun _ _ h => funext fun b : s => h b fun hb => ha (hb ▸ b.2))).1]
      refine invariant_under_mutual_refinement (fun ω ω' h => funext fun b => ?_) fun ω ω' h => Prod.ext
        (congrFun h ⟨a, Finset.mem_insert_self a s⟩) (funext fun b => congrFun h ⟨b, Finset.mem_insert_of_mem b.2⟩)
      rcases Finset.mem_insert.1 b.2 with hb | hb
      · rw [hb]; exact congrArg Prod.fst h
      · exact congrFun (congrArg Prod.snd h) ⟨b, hb⟩
  rw [← key]
  exact invariant_under_mutual_refinement (fun ω ω' h => (morphism_evaluation_at_points ω ω').2 fun a ha => congrFun h ⟨a, ha⟩)
    fun ω ω' h => funext fun a => (morphism_evaluation_at_points ω ω').1 h a a.2

omit [Fintype τ] [DecidableEq τ] [Fintype Γ] in
theorem independent_orthogonal_projection {Z : product_finite_type → Δ} {Z' : product_finite_type → Θ} (h : Indep Z Z') {y : W.M.F} (hy : stabilizer_of_fixed_point Z y) :
    inner_product_form y (kernel_quotient_path_construction W (computable_pair_computable_function_closure_5_2 Z Z')) = inner_product_form y (kernel_quotient_path_construction W Z) ∧ inner_product_form y (kernel_quotient_path_construction W Z') = 0 := by
  have zero : is_nonpositive_on_special_set (0 : W.M.F) := fun u _ => (inner_zero_right_normed_cone_structure_2 u).le
  have prod := (pythagorean_independent_families h.symm (loc_implies_of_map h.2.1) zero (by simpa using loc_implies_of_map h.2.1) (satisfies_probabilistic_independence_bounds_2 h.2.1)
    (config_range_nonempty_closed Z').1.zero (satisfies_probabilistic_independence_bounds_2 h.1) hy).2.1
  refine ⟨?_, by rw [dist_symm_normed_cone_structure, inner_prod_independent_families h.symm (loc_implies_of_map h.2.1) (satisfies_probabilistic_independence_bounds_2 h.2.1) hy]⟩
  rw [(independent_gaussian_additivity h).1, add2_comm, dist_symm_normed_cone_structure, dist_symm_normed_cone_structure y]
  simpa using prod
end represents

section Frames
variable {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] {n : ℕ}

theorem zmod_digit_agreement_iff_prefix {i : ℕ} (hi : i ≤ n) (x y : ZMod (p ^ n)) :
    lift_to_residue_field p i x = lift_to_residue_field p i y ↔ ∀ k < i, zmod_digit_extraction p k x = zmod_digit_extraction p k y := by
  refine ⟨fun h k hk => by rw [← digit_invariant_under_lift hk hi, h, digit_invariant_under_lift hk hi], fun h => (digit_decomposition_bijective i).1 ?_⟩
  funext k
  simp only [digit_invariant_under_lift k.2 hi, h k k.2]

def decode_witt_vector_to_tuple (a : σ → ZMod (p ^ n)) (E : σ → product_finite_type → ZMod (p ^ n)) : product_finite_type → ZMod (p ^ n) := fun ω =>
  (Equiv.ofBijective _ (digit_decomposition_bijective n)).symm fun i : Fin n => mod_p_truncated_combination i a E ω
theorem truncation_composes_with_decode (a : σ → ZMod (p ^ n)) (E : σ → product_finite_type → ZMod (p ^ n)) {i : ℕ} (hi : i < n) :
    zmod_digit_extraction p i ∘ decode_witt_vector_to_tuple a E = mod_p_truncated_combination i a E := funext fun ω =>
  congrFun ((Equiv.ofBijective _ (digit_decomposition_bijective n)).apply_symm_apply fun i : Fin n => mod_p_truncated_combination i a E ω) ⟨i, hi⟩

def equivalence_of_kernels (E L : σ → product_finite_type → ZMod (p ^ n)) : Prop := ∀ i ≤ n, ∀ ω ω',
  (∀ α, lift_to_residue_field p i (E α ω) = lift_to_residue_field p i (E α ω')) ↔ ∀ α, lift_to_residue_field p i (L α ω) = lift_to_residue_field p i (L α ω')

variable [DecidableEq σ] {E L : σ → product_finite_type → ZMod (p ^ n)}
omit [Fintype σ] [DecidableEq σ] in
theorem equivalence_of_kernels.psi_bot_comap (h : equivalence_of_kernels E L) (ω ω' : product_finite_type) :
    (fun α => E α ω) = (fun α => E α ω') ↔ (fun α => L α ω) = fun α => L α ω' := by
  simpa only [cast_zmod_refl, funext_iff] using h n le_rfl ω ω'
theorem equivalence_of_kernels.pair_AD_satisfies (h : equivalence_of_kernels E L) (hE : uniform_random_variable fun ω α => E α ω) : uniform_random_variable fun ω α => L α ω := hE.property_preserved_under_equivalence_probabilistic_independence_bounds h.psi_bot_comap

private theorem unit_matrix_preserves_pointwise_eq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {g : Matrix σ σ R} (hg : IsUnit g)
    (x y : σ → S) : (∀ α, x α = y α) ↔ ∀ α, ∑ β, φ (g α β) * x β = ∑ β, φ (g α β) * y β :=
  ⟨fun h α => by simp only [h], fun h => congrFun
    (Matrix.mulVec_injective_of_isUnit (hg.map φ.mapMatrix) (funext h))⟩

theorem unit_matrix_transform_preserves_equivalence (E : σ → product_finite_type → ZMod (p ^ n)) {g : Matrix σ σ (ZMod (p ^ n))} (hg : IsUnit g) :
    equivalence_of_kernels E fun α => linear_2 (g α) E := fun i hi ω ω' => by
  simpa only [cast_zmod_eq_cast_hom hi, linear_2, map_sum, map_mul] using unit_matrix_preserves_pointwise_eq (ZMod.castHom (pow_dvd_pow p hi) _) hg _ _

theorem zero_truncation_is_reduction_mod_p (x : ZMod (p ^ (n + 1))) :
    zmod_digit_extraction p 0 x = ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p) x := by
  simp [zmod_digit_extraction]

theorem decode_transform_preserves_equivalence (E : σ → product_finite_type → ZMod (p ^ (n + 1))) {g : Matrix σ σ (ZMod (p ^ (n + 1)))} (hg : IsUnit g) :
    equivalence_of_kernels E fun α => decode_witt_vector_to_tuple (g α) E := fun i hi ω ω' => by
  simp only [zmod_digit_agreement_iff_prefix hi]
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun k => ?_
  rw [forall_comm, forall_comm (α := σ)]
  refine forall_congr' fun hk => ?_
  have dg := fun α ω => congrFun (truncation_composes_with_decode (g α) E (hk.trans_le hi)) ω
  simp only [Function.comp_apply] at dg
  simpa only [dg, mod_p_truncated_combination, linear_2, zero_truncation_is_reduction_mod_p, Function.comp_apply] using unit_matrix_preserves_pointwise_eq _ hg _ _

theorem multivariate_unit_transfer (hE : uniform_random_variable fun ω α => E α ω) :
    uniform_random_variable fun ω (a : σ × Fin n) => (zmod_digit_extraction p a.2 ∘ E a.1) ω :=
  hE.comp (equiv_preserves_independence_probabilistic_independence_bounds ((Equiv.arrowCongr (Equiv.refl σ) (Equiv.ofBijective _ (digit_decomposition_bijective n))).trans
    (Equiv.curry σ (Fin n) (ZMod p)).symm))
end Frames

end entropy_decomposition_determinant.probabilistic_independence_bounds
