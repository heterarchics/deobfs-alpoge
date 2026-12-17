module
public import Proofs.computable_nullstellensatz_approx
public import Proofs.effective_nullstellensatz_2
public import Proofs.graded_ideal_witt_constructions
public import Proofs.frobenius_lift_filtration
public import Proofs.iterated_derivation_sum
public import Proofs.witt_frobenius_jacobian

@[expose] public section

noncomputable section

namespace bounded_height_framework.gaussian_theta_transformations

open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework bounded_height_framework.gaussian_theta_transformations.witt_vector_frobenius_jacobian

section valuation_ring_homomorphism_property

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : implicit_function_data_gaussian_theta_transformations ι)

private def single_dependent_step (i : V.dependent) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) :=
  weighted_derivation_sum_witt_vector_frobenius_jacobian p (jacobian_criterion_derivation p V i) (ghost_poly_eval_hom p V.Δ) ((V.kernel_eval_hom p i).coeff 0) F

private def dependent_list_fold (L : List V.dependent) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2) :=
  L.foldr (single_dependent_step p V) F

private def total_degree_bound_gaussian_theta_transformations_2 : ℕ :=
  ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) + V.Δ.totalDegree +
    (Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (adjugate_cofactor V li.1 li.2).totalDegree

private theorem equation_degree_leq_bound (i : V.dependent) : (V.eqn i).totalDegree ≤ total_degree_bound_gaussian_theta_transformations_2 V := by
  have := Finset.le_sup (f := fun i : V.dependent => (V.eqn i).totalDegree) (Finset.mem_univ i)
  unfold total_degree_bound_gaussian_theta_transformations_2
  omega

private theorem discriminant_degree_leq_bound : V.Δ.totalDegree ≤ total_degree_bound_gaussian_theta_transformations_2 V := by
  unfold total_degree_bound_gaussian_theta_transformations_2
  omega

private theorem resultant_degree_leq_bound (l i : V.dependent) :
    (adjugate_cofactor V l i).totalDegree ≤ total_degree_bound_gaussian_theta_transformations_2 V := by
  have := Finset.le_sup (f := fun li : V.dependent × V.dependent =>
    (adjugate_cofactor V li.1 li.2).totalDegree) (Finset.mem_univ (l, i))
  unfold total_degree_bound_gaussian_theta_transformations_2
  simp only at this
  omega

omit [DecidableEq ι] in
private theorem norm_ball_monotone_gaussian_theta_transformations {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem frobenius_power_vanishes (i : V.dependent) (s : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    jacobian_criterion_derivation p V i (s ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

private theorem norm_ball_degree_shift {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) :
    (∀ a x, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω a →
      jacobian_criterion_derivation p V i x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω
        (a + (total_degree_bound_gaussian_theta_transformations_2 V : ℝ) / p)) ∧
    ghost_poly_eval_hom p V.Δ ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω ((total_degree_bound_gaussian_theta_transformations_2 V : ℝ) / p) ∧
    (V.kernel_eval_hom p i).coeff 0 ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω
      ((total_degree_bound_gaussian_theta_transformations_2 V : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun a x hx => jacobian_derivation_weighted_degree_bound p V hω i
    (fun l => resultant_degree_leq_bound V l i) hx, ?_, ?_⟩
  · exact norm_ball_monotone_gaussian_theta_transformations p
      (div_le_div_of_nonneg_right (by exact_mod_cast discriminant_degree_leq_bound V) hp.le)
      (frobenius_image_in_weighted_ball p hω V.Δ)
  · rw [dependent_eqn_coeff_zero_hensel_witt_truncation]
    exact norm_ball_monotone_gaussian_theta_transformations p
      (div_le_div_of_nonneg_right (by exact_mod_cast equation_degree_leq_bound V i) hp.le)
      (frobenius_image_in_weighted_ball p hω (V.eqn i))

private theorem chain_antitone (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) = ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
    ring
  have e2 : ((p - 1 : ℕ) : ℝ) * (D / p + D / p) = ((p - 1 : ℕ) : ℝ) / p * (2 * D) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

private theorem shift_preserves_weight_class {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent)
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω d) :
    single_dependent_step p V i F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (d + 4 * total_degree_bound_gaussian_theta_transformations_2 V) := by
  obtain ⟨hE, hδ, hρ⟩ := norm_ball_degree_shift p V hω i
  have hD : (0 : ℝ) ≤ (total_degree_bound_gaussian_theta_transformations_2 V : ℝ) / p := by positivity
  exact norm_ball_monotone_gaussian_theta_transformations p (chain_antitone p d _ (Nat.cast_nonneg _)).1
    (operator_filtration_bound (p := p) (E := jacobian_criterion_derivation p V i) (δ₀ := ghost_poly_eval_hom p V.Δ)
      (ρ := (V.kernel_eval_hom p i).coeff 0) (step_function_structure_entropy_decomposition_determinant := fun γ => weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω γ)
      (fun _ _ _ _ hx hy => norm_set_mul hx hy) (fun _ _ h => norm_ball_monotone_gaussian_theta_transformations p h) hD hD hD hδ hρ hE hF)

private theorem list_fold_norm_bound {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (L : List V.dependent)
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω d) :
    dependent_list_fold p V L F ∈
      weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (d + L.length * (4 * total_degree_bound_gaussian_theta_transformations_2 V)) := by
  induction L with
  | nil => simpa [dependent_list_fold] using hF
  | cons i L ih =>
    refine norm_ball_monotone_gaussian_theta_transformations p (le_of_eq ?_) (shift_preserves_weight_class p V hω i ih)
    simp only [List.length_cons]
    push_cast
    ring

private theorem dependent_fold_additive (L : List V.dependent) (F G : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    dependent_list_fold p V L (F + G) = dependent_list_fold p V L F + dependent_list_fold p V L G := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [dependent_list_fold, List.foldr_cons] at ih ⊢
    rw [ih]
    exact weighted_derivation_sum_additive _ _ _ _ _ _

private theorem product_factorization_under_vanishing (L : List V.dependent) {s : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)}
    (hs : ∀ i, jacobian_criterion_derivation p V i s = 0) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    dependent_list_fold p V L (s * F) = s * dependent_list_fold p V L F := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [dependent_list_fold, List.foldr_cons] at ih ⊢
    rw [ih]
    exact operator_mul_left_annihilated _ _ _ _ (hs i) _

private theorem ev_dependent_list_product_formula (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0)
    (L : List V.dependent) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) (dependent_list_fold p V L F) =
      (eval z V.Δ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ^ (2 * (p - 1) * L.length) *
        ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) F := by
  induction L with
  | nil => simp [dependent_list_fold]
  | cons i L ih =>
    simp only [dependent_list_fold, List.foldr_cons] at ih ⊢
    rw [single_dependent_step, operator_algebra_map_eval p _ _ _ (Fact.out : p.Prime).pos, ih, frobenius_eval_compatibility]
    · rw [List.length_cons]
      ring
    · rw [dependent_eqn_coeff_zero_hensel_witt_truncation, frobenius_eval_compatibility, hz, Int.cast_zero]

private def decomposition_property_gaussian_theta_transformations_2 (L : List V.dependent) (d : ℝ) (F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) :
    Prop :=
  ∃ A B C : V.dependent → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2),
    (∀ i, A i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d ∧
      B i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d ∧
        C i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 d) ∧
    (∀ i ∈ L, A i = 0) ∧
    F = ∑ i, ((V.kernel_eval_hom p i).coeff 0 * A i +
      ((V.kernel_eval_hom p i).coeff 1 * B i + (V.kernel_eval_hom p i).coeff 0 ^ p * C i))

private theorem transform_coefficient_zero_vanishes (i : V.dependent) : single_dependent_step p V i 0 = 0 := by
  unfold single_dependent_step
  simpa using operator_mul_left_annihilated p (jacobian_criterion_derivation p V i) (ghost_poly_eval_hom p V.Δ)
    ((V.kernel_eval_hom p i).coeff 0) (s := 0) (map_zero _) 0

private theorem decomposition_extend_single (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} (h : decomposition_property_gaussian_theta_transformations_2 p V L d F) :
    decomposition_property_gaussian_theta_transformations_2 p V (i :: L) (d + 4 * total_degree_bound_gaussian_theta_transformations_2 V) (single_dependent_step p V i F) := by
  obtain ⟨A, B, C, total_coeff_degree, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := norm_ball_degree_shift p V h1 i
  have hD : (0 : ℝ) ≤ (total_degree_bound_gaussian_theta_transformations_2 V : ℝ) / p := by positivity
  have h_degree := chain_antitone p d _ (Nat.cast_nonneg (total_degree_bound_gaussian_theta_transformations_2 V))
  have hmul : ∀ a b x y, x ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 a →
      y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 b →
        x * y ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (a + b) := fun _ _ _ _ hx hy => norm_set_mul hx hy
  have jacobian_criterion_eq_ghost : jacobian_criterion_derivation p V i ((V.kernel_eval_hom p i).coeff 0) = ghost_poly_eval_hom p V.Δ := by
    simp [jacobian_derivation_on_constant_coeff]
  have jacobian_coeff_eq : jacobian_criterion_derivation p V i ((V.kernel_eval_hom p i).coeff 1) =
      -((V.kernel_eval_hom p i).coeff 0 ^ (p - 1) * ghost_poly_eval_hom p V.Δ) := by
    simp [jacobian_derivation_on_linear_coeff]
  obtain ⟨Y, hY, term_lqcacm⟩ := operator_rho1_mul_decomposition (p := p) (E := jacobian_criterion_derivation p V i)
    (δ₀ := ghost_poly_eval_hom p V.Δ) (ρ := (V.kernel_eval_hom p i).coeff 0) (ρ₁ := (V.kernel_eval_hom p i).coeff 1)
    (step_function_structure_entropy_decomposition_determinant := fun γ => weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) jacobian_criterion_eq_ghost jacobian_coeff_eq
    hmul (fun _ _ h => norm_ball_monotone_gaussian_theta_transformations p h) hD hD hD hδ hρ hE (total_coeff_degree i).2.1
  obtain ⟨Z, morphism_evaluation_at_points⟩ : ∃ Z : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2), Z = -((((p - 1).factorial :
      probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p)⁻¹) •
    ((-1) ^ p * iterated_eval_coeff (jacobian_criterion_derivation p V i) (ghost_poly_eval_hom p V.Δ) (p - 1) (A i))) := ⟨_, rfl⟩
  have z_in_weight_le_submodule : Z ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (d + 4 * total_degree_bound_gaussian_theta_transformations_2 V) := by
    have hc := coeff_poly_in_set (E := jacobian_criterion_derivation p V i) (δ₀ := ghost_poly_eval_hom p V.Δ)
      (step_function_structure_entropy_decomposition_determinant := fun γ => weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 γ) hmul
      (fun _ _ h => norm_ball_monotone_gaussian_theta_transformations p h) hδ hE (total_coeff_degree i).1 (p - 1)
    have hc' := norm_ball_monotone_gaussian_theta_transformations p h_degree.2 hc
    rw [morphism_evaluation_at_points]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rcases neg_one_pow_eq_or (computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)) p with h | h <;> rw [h]
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact Submodule.neg_mem _ hc'
  refine ⟨fun j => if j = i then 0 else single_dependent_step p V i (A j), fun j => single_dependent_step p V i (B j),
    fun j => single_dependent_step p V i (C j) + if j = i then Z + Y else 0, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact shift_preserves_weight_class p V h1 i (total_coeff_degree j).1
  · exact shift_preserves_weight_class p V h1 i (total_coeff_degree j).2.1
  · refine Submodule.add_mem _ (shift_preserves_weight_class p V h1 i (total_coeff_degree j).2.2) ?_
    split_ifs
    · exact Submodule.add_mem _ z_in_weight_le_submodule (norm_ball_monotone_gaussian_theta_transformations p h_degree.1 hY)
    · exact Submodule.zero_mem _
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · simp only [hL j hj, ite_eq_left_iff]
      intro _
      exact transform_coefficient_zero_vanishes p V i
  · unfold single_dependent_step
    rw [operator_additive_over_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [weighted_derivation_sum_additive, weighted_derivation_sum_additive, operator_mul_left_annihilated _ _ _ _ (frobenius_power_vanishes p V i _)]
    by_cases hji : j = i
    · subst hji
      rw [operator_mul_rho_expansion p _ _ _ (Fact.out : p.Prime) jacobian_criterion_eq_ghost, term_lqcacm]
      simp only [↓reduceIte]
      rw [← morphism_evaluation_at_points]
      ring
    · have h0 : jacobian_criterion_derivation p V i ((V.kernel_eval_hom p j).coeff 0) = 0 := by
        simp [jacobian_derivation_on_constant_coeff, Ne.symm hji]
      have h_coeff_eq_9 : jacobian_criterion_derivation p V i ((V.kernel_eval_hom p j).coeff 1) = 0 := by
        simp [jacobian_derivation_on_linear_coeff, Ne.symm hji]
      rw [operator_mul_left_annihilated _ _ _ _ h0, operator_mul_left_annihilated _ _ _ _ h_coeff_eq_9]
      simp only [hji, ↓reduceIte, add_zero]

private theorem decomposition_extend_list (L L' : List V.dependent) {d : ℝ}
    {F : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2)} (h : decomposition_property_gaussian_theta_transformations_2 p V L' d F) :
    decomposition_property_gaussian_theta_transformations_2 p V (L ++ L') (d + L.length * (4 * total_degree_bound_gaussian_theta_transformations_2 V)) (dependent_list_fold p V L F) := by
  induction L with
  | nil => simpa [dependent_list_fold] using h
  | cons i L ih =>
    have := decomposition_extend_single p V i ih
    simp only [dependent_list_fold, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (total_degree_bound_gaussian_theta_transformations_2 V : ℝ)) =
      d + L.length * (4 * total_degree_bound_gaussian_theta_transformations_2 V) + 4 * total_degree_bound_gaussian_theta_transformations_2 V by push_cast; ring]
    exact this

end valuation_ring_homomorphism_property

private theorem variable_in_unit_interval_ball {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω 1 := by
  classical
  rw [eval_map_on_variable]
  simpa using power_of_variable_weighted_degree_witt_vector_frobenius_jacobian p hω u 1

private theorem coefficients_in_integral_basis {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (V : implicit_function_data_gaussian_theta_transformations ι) {k' : ℕ} (hk : 1 ≤ k') (i : V.dependent) :
    (V.kernel_eval_hom p i).coeff 1 ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k' (V.kernel_eval_hom p) ∧
      (V.kernel_eval_hom p i).coeff 0 ^ p ∈ evaluation_submodule_bounded_height_framework p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 k' (V.kernel_eval_hom p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h_last_component_22 : field_extension_degree p 1 (Finsupp.single (ghost_var_one i) 1) = 1 := by
    simp [field_extension_degree, Finsupp.weight_single, weight_of_shifted_variable]
  have total_degree_nonneg : field_extension_degree p 1 (Finsupp.single (ghost_var_zero i) p) = 1 := by
    simp [field_extension_degree, Finsupp.weight_single, weight_of_reindexed_variable, hp0]
  have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
  refine ⟨Submodule.mem_map.2 ⟨X (ghost_var_one i), Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 ?_, mem_closed_sublevel_iff.2 ?_⟩, ?_⟩,
    Submodule.mem_map.2 ⟨X (ghost_var_zero i) ^ p, Submodule.mem_inf.2 ⟨mem_closed_superlevel_iff.2 ?_, mem_closed_sublevel_iff.2 ?_⟩, ?_⟩⟩
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_last_component_22]
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, h_last_component_22]
    exact hk'
  · change ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : V.dependent => 2) (V.kernel_eval_hom p) (X (ghost_var_one i)) = _
    unfold ev
    rw [aeval_X]
    rfl
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, total_degree_nonneg]
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, total_degree_nonneg]
    exact hk'
  · change ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : V.dependent => 2) (V.kernel_eval_hom p)
      (X (ghost_var_zero i) ^ p) = _
    unfold ev
    rw [map_pow, aeval_X]
    rfl

private theorem nonvanishing_mod_p_existence {ι : Type} [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)
    (k T k₁ a p : ℕ) [Fact p.Prime] (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (u : ι) (γ : ℝ)
    (P R : computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
    (B : V.dependent → Fin 2 → computable_with_exp_bound (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (fun _ : ι => 2))
    (h_degree_bound_16 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) (h_intro_var_54 : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k) (symplectic_period_result : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ τ γ)
    (hB : ∀ i j, B i j ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ _ 1 k₁)
    (hrel : V.dependent_discriminant_mod_p p ^ T * (P - map_stab p _ _ (X u) * R) =
      ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j)
    (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0) (h_denom_bound : ¬ (p : ℤ) ∣ eval z V.Δ)
    (hPz : ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P ≠ 0) :
    ∃ P' ∈ null p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 (T * total_degree_bound_gaussian_theta_transformations_2 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * total_degree_bound_gaussian_theta_transformations_2 V) + 1) (V.kernel_eval_hom p) τ
        (fun _ => a * γ +
          ((T * total_degree_bound_gaussian_theta_transformations_2 V + Fintype.card V.dependent * (4 * total_degree_bound_gaussian_theta_transformations_2 V) : ℕ) : ℝ))
        (fun _ (_ : Unit) => map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a) 1,
      ev (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) _ (int_to_witt_vector p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) z) P' ≠ 0 := by
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨L, hessian_def⟩ : ∃ L : List V.dependent, L = (Finset.univ : Finset V.dependent).toList :=
    ⟨_, rfl⟩
  have h_length_eq_card : (L.length : ℝ) = Fintype.card V.dependent := by
    rw [hessian_def, Finset.length_toList]
    rfl
  have iterate_sum_bound_2 : ∀ {ω : ι → ℝ}, (∀ l, 0 ≤ ω l ∧ ω l ≤ 1) →
      V.dependent_discriminant_mod_p p ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ω (total_degree_bound_gaussian_theta_transformations_2 V) := by
    intro ω hω
    rw [delta_frobenius_pth_power]
    refine norm_ball_monotone_gaussian_theta_transformations p ?_ (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (frobenius_image_in_weighted_ball p hω V.Δ) p)
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree := by field_simp
    rw [e]
    exact_mod_cast discriminant_degree_leq_bound V
  have h_forall_b_y : ∀ i, jacobian_criterion_derivation p V i (map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a) = 0 := by
    intro i
    rw [eval_map_on_variable, ← pow_mul, mul_comm, pow_mul]
    exact frobenius_power_vanishes p V i _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.range a,
      P ^ m * (map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) * R) ^ (a - 1 - m) := ⟨_, rfl⟩
  have element_decomposition : V.dependent_discriminant_mod_p p ^ T * P ^ a =
      map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a * (V.dependent_discriminant_mod_p p ^ T * R ^ a) +
        S * ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j := by
    have hg := geom_sum₂_mul P (map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) * R) a
    rw [← hS] at hg
    rw [← hrel]
    linear_combination (-(V.dependent_discriminant_mod_p p ^ T)) * hg
  have mem_submodule_x : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (a * (k + 1)) := by
    rw [hS]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m < a := Finset.mem_range.1 hm
    have hP1 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + 1) :=
      norm_ball_monotone_gaussian_theta_transformations p (by linarith) h_degree_bound_16
    have hxR : map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) * R ∈
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 1 (k + 1) :=
      norm_ball_monotone_gaussian_theta_transformations p (by linarith) (norm_set_mul (variable_in_unit_interval_ball p h1 u) h_intro_var_54)
    refine norm_ball_monotone_gaussian_theta_transformations p ?_ (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hP1 m) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hxR (a - 1 - m)))
    have hsum : ((m : ℕ) : ℝ) + ((a - 1 - m : ℕ) : ℝ) ≤ a := by
      exact_mod_cast (by omega : m + (a - 1 - m) ≤ a)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hk]
  have hstart : decomposition_property_gaussian_theta_transformations_2 p V [] (a * (k + 1) + k₁) (S * ∑ i, ∑ j, B i j * (V.kernel_eval_hom p i).coeff j) := by
    refine ⟨fun i => S * B i 0, fun i => S * B i 1, fun _ => 0,
      fun i => ⟨norm_set_mul mem_submodule_x (hB i 0), norm_set_mul mem_submodule_x (hB i 1), Submodule.zero_mem _⟩,
      fun i hi => by simp at hi, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [e0, e1]
    ring
  obtain ⟨A', B', C', total_coeff_degree, h_poly_coeff_nonneg, hfin⟩ := decomposition_extend_list p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => h_poly_coeff_nonneg i (by simp [hessian_def])
  have h_lift_result_3 : dependent_list_fold p V L (V.dependent_discriminant_mod_p p ^ T * P ^ a) =
      map_stab p (fun _ : ι => 2) (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) (X u) ^ a * dependent_list_fold p V L (V.dependent_discriminant_mod_p p ^ T * R ^ a) +
        ∑ i, ((V.kernel_eval_hom p i).coeff 1 * B' i + (V.kernel_eval_hom p i).coeff 0 ^ p * C' i) := by
    rw [element_decomposition, dependent_fold_additive, product_factorization_under_vanishing p V L h_forall_b_y, hfin]
    simp [hA]
  have hk : 1 ≤ T * total_degree_bound_gaussian_theta_transformations_2 V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * total_degree_bound_gaussian_theta_transformations_2 V) + 1 := by omega
  have hbound : ∀ x : ℝ, x ≤ a * (k + 1) + k₁ + T * total_degree_bound_gaussian_theta_transformations_2 V →
      x + L.length * (4 * total_degree_bound_gaussian_theta_transformations_2 V) ≤ ((T * total_degree_bound_gaussian_theta_transformations_2 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * total_degree_bound_gaussian_theta_transformations_2 V) + 1 : ℕ) : ℝ) := by
    intro x hx
    rw [h_length_eq_card]
    push_cast
    linarith
  have hak : (a : ℝ) * k ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have h_theta_zero : (0 : ℝ) ≤ T * total_degree_bound_gaussian_theta_transformations_2 V := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  have total_coeff_degree_inst := list_fold_norm_bound p V h1 L (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (iterate_sum_bound_2 h1) T) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_degree_bound_16 a))
  have fold_norm_bound := list_fold_norm_bound p V h1 L (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (iterate_sum_bound_2 h1) T) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 h_intro_var_54 a))
  have hwt := list_fold_norm_bound p V hτ L (norm_set_mul (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (iterate_sum_bound_2 hτ) T) (pow_mem_valuation_set_graded_ideal_witt_constructions_2 symplectic_period_result a))
  refine ⟨dependent_list_fold p V L (V.dependent_discriminant_mod_p p ^ T * P ^ a), ?_, ?_⟩
  · refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
      ⟨norm_ball_monotone_gaussian_theta_transformations p (hbound _ (by linarith)) total_coeff_degree_inst, norm_ball_monotone_gaussian_theta_transformations p (le_of_eq ?_) hwt⟩,
      Submodule.mem_iInf _ |>.2 fun _ => ?_⟩)
    · rw [h_length_eq_card]
      push_cast
      ring
    · rw [h_lift_result_3]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (norm_ball_monotone_gaussian_theta_transformations p (hbound _ (by linarith)) fold_norm_bound)) (Submodule.sum_mem _ fun i _ => ?_)
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coefficients_in_integral_basis p V hk i).1))
        (norm_ball_monotone_gaussian_theta_transformations p (hbound _ (by linarith)) (total_coeff_degree i).2.1))
        (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (coefficients_in_integral_basis p V hk i).2))
        (norm_ball_monotone_gaussian_theta_transformations p (hbound _ (by linarith)) (total_coeff_degree i).2.2))
  · rw [ev_dependent_list_product_formula p V z hz, map_mul, map_pow, map_pow, delta_frobenius_pth_power, map_pow, frobenius_eval_compatibility]
    have h_ne_zero_right : (eval z V.Δ : probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) p]
      exact h_denom_bound
    exact mul_ne_zero (pow_ne_zero _ h_ne_zero_right)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ h_ne_zero_right)) (pow_ne_zero _ hPz))


private theorem total_degree_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

private theorem det_total_degree_bound_gaussian_theta_transformations {n σ : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * d := by simp

private def degree_bound_sq_gaussian_theta_transformations (N : ℕ) : ℕ := 3 * N + N * N

private def degree_bound_expanded (N : ℕ) : ℕ := N * degree_bound_sq_gaussian_theta_transformations N + N * (4 * degree_bound_sq_gaussian_theta_transformations N)

private def degree_bound_shifted (N a : ℕ) : ℕ := a * (N + 1) + (degree_bound_expanded N + N + 1)

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : implicit_function_data_gaussian_theta_transformations ι)

private theorem dependent_count_le_N {N : ℕ} (hV : V.bounded_size_condition N) :
    Fintype.card V.dependent ≤ N := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans hV.1

private theorem lambda_total_degree_bound {N : ℕ} (hV : V.bounded_size_condition N) (hΔ : V.Δ ≠ 0)
    (l i : V.dependent) : (adjugate_cofactor V l i).totalDegree ≤ N + N * N := by
  have hc : V.Δ = (det_ratio_def V).det * jacobian_determinant_witt_vector_frobenius_jacobian V := Classical.choose_spec V.det_divides_delta
  have det_bound_divisibility : (det_ratio_def V).det ≠ 0 := fun h => hΔ (by rw [hc, h, zero_mul])
  have h_product_bound_4 : jacobian_determinant_witt_vector_frobenius_jacobian V ≠ 0 := fun h => hΔ (by rw [hc, h, mul_zero])
  have h1 : (jacobian_determinant_witt_vector_frobenius_jacobian V).totalDegree ≤ N := by
    have e := totalDegree_mul_of_isDomain det_bound_divisibility h_product_bound_4
    rw [← hc] at e
    have := hV.2.2.1
    omega
  have h2 : ((det_ratio_def V).adjugate l i).totalDegree ≤ N * N := by
    rw [Matrix.adjugate_apply]
    refine (det_total_degree_bound_gaussian_theta_transformations _ (d := N) fun r c => ?_).trans
      (Nat.mul_le_mul_right N (dependent_count_le_N V hV))
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (total_degree_pderiv_le _ _).trans (hV.2.1 r).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem le_degree_bound_sq {N : ℕ} (hV : V.bounded_size_condition N) (hΔ : V.Δ ≠ 0) :
    total_degree_bound_gaussian_theta_transformations_2 V ≤ degree_bound_sq_gaussian_theta_transformations N := by
  have h1 : ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) ≤ N :=
    Finset.sup_le fun i _ => (hV.2.1 i).1
  have h3 : ((Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (adjugate_cofactor V li.1 li.2).totalDegree) ≤ N + N * N :=
    Finset.sup_le fun li _ => lambda_total_degree_bound V hV hΔ li.1 li.2
  have h2 := hV.2.2.1
  unfold total_degree_bound_gaussian_theta_transformations_2 degree_bound_sq_gaussian_theta_transformations
  omega

end Size

private theorem null_monotone_in_parameters_gaussian_theta_transformations (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : tree_truncation_data p κ (computable_with_exp_bound K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → computable_with_exp_bound K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hle : ∀ {ω : ι → ℝ} {c c' : ℝ}, c ≤ c' →
        weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω c ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K ω c' :=
      fun h _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h
    have hk' : weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p (fun _ : ι => n) K 1 k' :=
      hle (by exact_mod_cast hk)
    have h0 : evaluation_submodule_bounded_height_framework p K n k r ≤ evaluation_submodule_bounded_height_framework p K n k' r := by
      unfold evaluation_submodule_bounded_height_framework
      exact Submodule.map_mono (inf_le_inf_left _
        fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans (by exact_mod_cast hk))
    have ih := null_monotone_in_parameters_gaussian_theta_transformations p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (hle (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem degree_bound_sq_primrec : Primrec degree_bound_sq_gaussian_theta_transformations :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.nat_mul.comp Primrec.id Primrec.id)

private theorem degree_bound_expanded_primrec : Primrec degree_bound_expanded :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id degree_bound_sq_primrec)
    (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 4) degree_bound_sq_primrec))

private theorem degree_bound_shifted_primrec : Primrec₂ degree_bound_shifted :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_add.comp (degree_bound_expanded_primrec.comp Primrec.fst) Primrec.fst))

theorem computable_effective_nullstellensatz_gaussian_theta_transformations_3 : computable_effective_nullstellensatz_gaussian_theta_transformations_2 := by
  refine ⟨degree_bound_expanded, fun _ => 0, degree_bound_shifted, degree_bound_expanded_primrec.to_comp, Computable.const 0,
    degree_bound_shifted_primrec.to_comp, ?_⟩
  intro ι _ _ V N k T k₁ hV hk hT hk₁ a _ p _ _ τ hτ u γ P R B h_degree_bound_16 h_intro_var_54 symplectic_period_result hB hrel z hz h_denom_bound hPz
  have hΔ : V.Δ ≠ 0 := fun h => h_denom_bound (by simp [h])
  have hD := le_degree_bound_sq V hV hΔ
  have hcard := dependent_count_le_N V hV
  have h1 := Nat.mul_le_mul hT hD
  have h2 := Nat.mul_le_mul hcard (Nat.mul_le_mul_left 4 hD)
  have h3 := Nat.mul_le_mul_left a (Nat.add_le_add_right hk 1)
  obtain ⟨P', hP', kernel_nonzero⟩ :=
    nonvanishing_mod_p_existence V k T k₁ a p τ hτ u γ P R B h_degree_bound_16 h_intro_var_54 symplectic_period_result hB hrel z hz h_denom_bound hPz
  refine ⟨P', null_monotone_in_parameters_gaussian_theta_transformations p (probabilistic_independence_bounds.algebraic_closure_zmod_p_probabilistic_independence_bounds_2 p) 2 ?_ (V.kernel_eval_hom p) τ ?_ _ 1 hP', kernel_nonzero⟩
  · unfold degree_bound_shifted degree_bound_expanded
    omega
  · intro _
    have hC : T * total_degree_bound_gaussian_theta_transformations_2 V + Fintype.card V.dependent * (4 * total_degree_bound_gaussian_theta_transformations_2 V) ≤
        degree_bound_expanded N := by
      unfold degree_bound_expanded
      omega
    have hC' : ((T * total_degree_bound_gaussian_theta_transformations_2 V + Fintype.card V.dependent * (4 * total_degree_bound_gaussian_theta_transformations_2 V) : ℕ) : ℝ) ≤
        degree_bound_expanded N := by exact_mod_cast hC
    linarith

end bounded_height_framework.gaussian_theta_transformations
