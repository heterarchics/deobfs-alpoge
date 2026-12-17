import Proofs.constrained_zero_locus

set_option autoImplicit false
noncomputable section
namespace automorphic_transfer_framework.G
open Matrix MvPolynomial Filter Topology Set
open almost_complex_lattice_automorphic.G (ultrafilter_limit_specialization analytic_family_structure_analytic_derivations_and_algebraic_independence_3 ultrafilter_analytic_limit_property finite_subset_vanishing prime_ideal_rename_nonzero ultrafilter_finite_convergence hom inverse_smul mv_polynomial_eval eval_rename_inr analytic_at_aeval finite_family_algebraic_dependence)
open matrix_quadratic_form_bounds.F (theta_specialization proportional_entries_from affine_substitution integer_bounded_by_99)
open automorphic_forms_lie_algebra.complex_structure_analytic_matrices (matrix_entrywise_analytic_complex_structure_analytic_matrices)
variable {N : Type} [Fintype N] [DecidableEq N]

def weighted_matrix_sum {m : ℕ} (c : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) : Matrix N N ℂ :=
  ∑ a, (a.1.elim 1 η * a.2.elim 1 η) • c a
theorem distributivity {m : ℕ} (H : Matrix N N ℂ) (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (η : Fin m → ℂ) :
    weighted_matrix_sum (fun a => H * l a) η = H * weighted_matrix_sum l η := by simp only [weighted_matrix_sum, Finset.mul_sum, mul_smul_comm]

abbrev pure_shimura_bounds_composite_structure (σ N : Type) (m : ℕ) := (σ ⊕ (Option (Fin m) × Option (Fin m)) × N × N) ⊕ Fin m ⊕ N × N
def map_int_to_rat {σ R : Type} [CommRing R] {m : ℕ} (z : pure_shimura_bounds_composite_structure σ N m → R) : Matrix N N R :=
  ∑ a : Option (Fin m) × Option (Fin m), ((a.1.elim 1 fun i => z (.inr (.inl i))) * a.2.elim 1 fun i => z (.inr (.inl i))) •
    of fun p q => z (.inl (.inr (a, p, q)))
def three_way_index_sum_type {κ σ : Type} (e : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) : Set (pure_shimura_bounds_composite_structure σ N m → ℂ) :=
  {z | z ∘ Sum.inl ∘ Sum.inl ∘ e ∈ zeroLocus ℂ I ∧ ((1 - π) * map_int_to_rat z = 0 ∧ map_int_to_rat z * (of fun p q => z (.inr (.inr (p, q)))) = π) ∧
    ε * map_int_to_rat z = map_int_to_rat z * ε}
theorem zero_locus_of_generated_ideal {κ σ : Type} (e₀ : κ → σ) (m : ℕ) (I : Ideal (MvPolynomial κ ℂ)) (π ε : Matrix N N ℂ) :
    ∃ 𝓔 : Set (MvPolynomial (pure_shimura_bounds_composite_structure σ N m) ℂ), ∀ z, (∀ f ∈ 𝓔, eval z f = 0) ↔ z ∈ three_way_index_sum_type e₀ m I π ε := by
  let P := MvPolynomial (pure_shimura_bounds_composite_structure σ N m) ℂ
  refine ⟨rename (Sum.inl ∘ Sum.inl ∘ e₀) '' I ∪ (((range fun p : N × N => ((1 - π).map C * map_int_to_rat X : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (map_int_to_rat X * (of fun p q => X (.inr (.inr (p, q)))) - π.map C : Matrix N N P) p.1 p.2) ∪
    range fun p : N × N => (ε.map C * map_int_to_rat X - map_int_to_rat X * ε.map C : Matrix N N P) p.1 p.2), fun z => ?_⟩
  have e : ∀ p q, eval z (map_int_to_rat X p q) = map_int_to_rat z p q := fun p q => by
    simp only [map_int_to_rat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, of_apply, eval_X]
    exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp
  simp only [mem_union, or_imp, forall_and, forall_mem_image, forall_mem_range, Prod.forall, eval_rename, Matrix.sub_apply π,
    Matrix.mul_apply, Matrix.sub_apply (_ * _), map_sub, map_sum, map_mul, e, map_apply, eval_C, of_apply, eval_X, sub_eq_zero]
  exact and_congr Iff.rfl (and_congr (and_congr Matrix.ext_iff Matrix.ext_iff) Matrix.ext_iff)

def real_to_complex {κ ν : Type} (x : κ → ℂ) (H : Matrix N N ℂ) (l : ν → Matrix N N ℂ) : κ ⊕ ν × N × N → ℂ :=
  Sum.elim x fun p => (H * l p.1) p.2.1 p.2.2
theorem elim_membership_zero_locus_iff {κ σ : Type} {e : κ → σ} {m : ℕ} {I : Ideal (MvPolynomial κ ℂ)} {π ε H : Matrix N N ℂ} {x : σ → ℂ} {l}
    {r : Fin m ⊕ N × N → ℂ} : Sum.elim (real_to_complex x H l) r ∈ three_way_index_sum_type e m I π ε ↔ x ∘ e ∈ zeroLocus ℂ I ∧
      ((1 - π) * (H * weighted_matrix_sum l fun i => r (.inl i)) = 0 ∧ (H * weighted_matrix_sum l fun i => r (.inl i)) * (of fun p q => r (.inr (p, q))) = π) ∧
      ε * (H * weighted_matrix_sum l fun i => r (.inl i)) = (H * weighted_matrix_sum l fun i => r (.inl i)) * ε := by
  rw [← distributivity]; rfl
theorem max_bound_bounded_arithmetic_instances_3_2 {H π p : Matrix N N ℂ} (d : H.det ≠ 0) (c0_prime_bound : π * H * p = H * p) (n0_times_c0_cubed_bound : p * H⁻¹ * π = H⁻¹ * π) (Q u : Matrix N N ℂ) :
    ((1 - π) * (H * Q) = 0 ∧ H * Q * u = π → (1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧
      ((1 - p) * Q = 0 ∧ Q * u * p = p → (1 - π) * (H * Q) = 0 ∧ H * Q * (u * H⁻¹ * π) = π) := by
  have cn := fun A : Matrix N N ℂ => nonsing_inv_mul_cancel_left H A d.isUnit
  simp only [sub_mul, one_mul, sub_eq_zero]
  refine ⟨fun ⟨total_scale, power_p_minus_one_in_closure⟩ => ⟨?_, u * (H * p), (cn _).symm.trans ?_⟩, fun ⟨q_bracket_bound, pm_identity⟩ => ⟨?_, ?_⟩⟩
  · have e : Q = H⁻¹ * π * (H * Q) := by rw [mul_assoc, ← total_scale, cn]
    calc Q = H⁻¹ * π * (H * Q) := e
      _ = p * (H⁻¹ * π * (H * Q)) := by rw [← mul_assoc p, ← mul_assoc p, n0_times_c0_cubed_bound]
      _ = p * Q := by rw [← e]
  · rw [show H * (Q * (u * (H * p))) = H * Q * u * H * p by simp only [mul_assoc], power_p_minus_one_in_closure, c0_prime_bound, cn]
  · calc H * Q = H * p * Q := by rw [mul_assoc, ← q_bracket_bound]
      _ = π * H * p * Q := by rw [c0_prime_bound]
      _ = π * (H * Q) := by rw [mul_assoc, ← q_bracket_bound, mul_assoc]
  · calc H * Q * (u * H⁻¹ * π) = H * Q * (u * (p * H⁻¹ * π)) := by rw [n0_times_c0_cubed_bound, mul_assoc u]
      _ = H * (Q * u * p * H⁻¹ * π) := by simp only [mul_assoc]
      _ = π := by rw [pm_identity, n0_times_c0_cubed_bound, mul_nonsing_inv_cancel_left _ _ d.isUnit]

theorem analytic_elimination_existence {ι κ μ : Type} (ν : Type) [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {Ω : Set (ι → ℂ)}
    {x : (ι → ℂ) → κ → ℂ} {H : (ι → ℂ) → Matrix N N ℂ} {option_option_family_morphism : μ → (ι → ℂ) → ι → ℂ} {a : μ → κ → MvPolynomial κ ℂ}
    {B : μ → Matrix N N (MvPolynomial κ ℂ)} (op : IsOpen Ω)
    (on : ∀ z, (∀ f, (∀ v ∈ Ω, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ Ω, x v = z)
    (g : ∀ v ∈ Ω, (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : μ → ℂ, z = ∑ k, r k • option_option_family_morphism k v) ∧ ∀ k, AnalyticAt ℂ (option_option_family_morphism k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (option_option_family_morphism k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (option_option_family_morphism k v) = ((B k).map (eval (x v)) * H v) p q) :
    ∃ a', analytic_family_structure_analytic_derivations_and_algebraic_independence_3 Ω (fun (l : ν → Matrix N N ℂ) v => real_to_complex (x v) (H v) l) option_option_family_morphism a' := by
  have analytic : ∀ l : ν → Matrix N N ℂ, ∀ v ∈ Ω, ∀ i, AnalyticAt ℂ (fun v => real_to_complex (x v) (H v) l i) v := fun l v u => by
    rintro (o | p)
    exacts [(g v u).1 o, matrix_entrywise_analytic_complex_structure_analytic_matrices.mul (g v u).2.2.1 (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _) _ _]
  refine ⟨fun k => Sum.elim (fun o => rename Sum.inl (a k o)) fun p => ∑ r, rename Sum.inl (B k p.2.1 r) * X (.inr (p.1, r, p.2.2)),
    op, ⟨fun l v u => analyticAt_pi_iff.2 (analytic l v u), fun k v u => ((g v u).2.2.2.2 k).1⟩, fun v u => (g v u).2.2.2.1,
    fun l k v u => ?_, fun z u => ?_⟩
  · obtain ⟨-, -, x1, -, c0_prime_bound⟩ := g v u
    rw [fderiv_pi fun i => (analytic l v u i).differentiableAt]
    funext i
    rcases i with o | p
    · exact ((c0_prime_bound k).2.1 o).trans (mv_polynomial_eval _ _ _).symm
    · refine (DFunLike.congr_fun (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ =>
        (x1 p.2.1 r).differentiableAt.hasFDerivAt.mul_const (l p.1 r p.2.2)).fderiv (option_option_family_morphism k v)).trans ?_
      simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, (c0_prime_bound k).2.2, Sum.elim_inr,
        map_sum, map_mul, real_to_complex, mv_polynomial_eval, eval_X, mul_comm (l p.1 _ _)]
      exact congrFun (congrFun (Matrix.mul_assoc ((B k).map (eval (x v))) (H v) (l p.1)) p.2.1) p.2.2
  · obtain ⟨v, one_le_y_x, h_zero_set_cover⟩ := on (z ∘ Sum.inl) fun f y => (eval_rename Sum.inl z f).symm.trans (u (rename Sum.inl f)
      fun l v m => (mv_polynomial_eval _ _ _).trans (y v m))
    refine ⟨fun a => (H v)⁻¹ * of fun p q => z (.inr (a, p, q)), v, one_le_y_x, funext ?_⟩
    rintro (o | p)
    exacts [congrFun h_zero_set_cover o, congrFun (congrFun (mul_nonsing_inv_cancel_left _ _ (g v one_le_y_x).2.1.isUnit) _) _]

def is_congruent_to_identity_off_diag (p ε Q : Matrix N N ℂ) : Prop := ((1 - p) * Q = 0 ∧ ∃ u, Q * u = p) ∧ ε * Q = Q * ε
def matrix_inverse_data {ι κ : Type} [Fintype ι] (O : Set (ι → ℂ)) (y : (ι → ℂ) → κ → ℂ) (p : (ι → ℂ) → Matrix N N ℂ) (π ε : Matrix N N ℂ) : Prop :=
  IsOpen O ∧ ∃ (σ : Type) (_ : Fintype σ) (e : κ → σ) (x : (ι → ℂ) → σ → ℂ) (H : (ι → ℂ) → Matrix N N ℂ) (option_option_family_morphism : ι → (ι → ℂ) → ι → ℂ)
    (a : ι → σ → MvPolynomial σ ℂ) (B : ι → Matrix N N (MvPolynomial σ ℂ)),
    (∀ z, (∀ f, (∀ v ∈ O, eval (x v) f = 0) → eval z f = 0) → ∃ v ∈ O, x v = z) ∧ ∀ v ∈ O,
    (x v ∘ e = y v ∧ π * H v * p v = H v * p v ∧ p v * (H v)⁻¹ * π = (H v)⁻¹ * π ∧ ε * H v = H v * ε) ∧
      (∀ o, AnalyticAt ℂ (fun v => x v o) v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧
      (∀ z, ∃ r : ι → ℂ, z = ∑ k, r k • option_option_family_morphism k v) ∧ ∀ k, AnalyticAt ℂ (option_option_family_morphism k) v ∧
        (∀ o, fderiv ℂ (fun v => x v o) v (option_option_family_morphism k v) = eval (x v) (a k o)) ∧
        ∀ p q, fderiv ℂ (fun v => H v p q) v (option_option_family_morphism k v) = ((B k).map (eval (x v)) * H v) p q

set_option maxHeartbeats 800000 in
theorem finite_cover_of_stratification (matrix_right_inverse : matrix_quadratic_form_bounds.F.adjoin_range_T) (matrix_left_inverse : matrix_quadratic_form_bounds.F.subharmonic_constancy) (proj_second_component : matrix_quadratic_form_bounds.F.domain_regular_axiom) (n1 : matrix_quadratic_form_bounds.F.height_bound_implications) (t1 : matrix_quadratic_form_bounds.transcendence_degree_bound_matrix_quadratic_form_bounds) (conjunction_of_three_props_analytic_derivations_and_algebraic_independence : ultrafilter_limit_specialization) {A κ Λ ι : Type} [Fintype κ]
    [Fintype ι] [Countable Λ] {𝒳 : Set A} {θ : A → κ → ℂ} {𝒯} {exists_bounded_solution_with_divisibility : Set A → Prop} {compatible_tau_lie : Λ → A → Prop} {ws : Λ → A → Set A}
    {jet_universe_contains_special_set : Set A → Set A} {Ω : Set (ι → ℂ)} {pt : (ι → ℂ) → A} {pl : A → Matrix N N ℂ} {π ε : Matrix N N ℂ} {mU : Λ → ℕ}
    (monomial_to_poly : matrix_quadratic_form_bounds.F.presentation_data_descent_data_frobenius_lifting 𝒳 θ 𝒯) (h_tau_3 : ∀ S, exists_bounded_solution_with_divisibility S ↔ ∃ U y, compatible_tau_lie U y ∧ S = jet_universe_contains_special_set (ws U y)) (s0 : matrix_quadratic_form_bounds.F.least_witness_exists 𝒳 (theta_specialization θ) exists_bounded_solution_with_divisibility)
    (block_to_move_alt : ∀ W (𝒞 : Set (Set A)), matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) Z) → W ⊆ ⋃₀ 𝒞 →
      ∃ Z ∈ 𝒞, W ⊆ Z)
    (alg : ∀ U y, compatible_tau_lie U y → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) (jet_universe_contains_special_set (ws U y)) ∧ matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) (jet_universe_contains_special_set (ws U y)) = mU U)
    (rel : ∀ c₀ U, ∃ 𝓡 : Finset (MvPolynomial (κ ⊕ κ) ℂ), ∀ p ∈ 𝒳, ∀ q ∈ 𝒳, θ p c₀ ≠ 0 → θ q c₀ ≠ 0 →
      ((∀ f ∈ 𝓡, eval (Sum.elim (proportional_entries_from θ c₀ p) (proportional_entries_from θ c₀ q)) f = 0) ↔ ∃ y, compatible_tau_lie U y ∧ p ∈ jet_universe_contains_special_set {y} ∧ q ∈ jet_universe_contains_special_set (ws U y)))
    (bot : ∃ U, ∀ y ∈ 𝒳, compatible_tau_lie U y ∧ ∀ z ∈ jet_universe_contains_special_set (ws U y), z ∈ 𝒳 ∧ matrix_quadratic_form_bounds.valid_params_probabilistic_independence_bounds (θ y) (θ z)) (group_span_via_action : ∀ S, S ⊆ jet_universe_contains_special_set S)
    (finsupp_of_tuple : ∀ U p, {y | compatible_tau_lie U y ∧ p ∈ jet_universe_contains_special_set {y}}.Countable) (h_omega_open : IsOpen Ω) (mem : ∀ v ∈ Ω, pt v ∈ 𝒳)
    (eta2_over_eta3_cubed : ∀ i, AnalyticOnNhd ℂ (fun v => θ (pt v) i) Ω)
    (gl_int_to_matrix_R : ∀ y₁ ∈ 𝒳, ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ y ∈ 𝒳, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧ ∃ 𝒪 : Set (Set (ι → ℂ)), 𝒪.Finite ∧
      (∀ v ∈ Ω, eval (θ (pt v)) h ≠ 0 → ∃ O ∈ 𝒪, v ∈ O) ∧ ∀ O ∈ 𝒪, (∀ v ∈ O, v ∈ Ω ∧ θ (pt v) c₀ ≠ 0) ∧
        matrix_inverse_data O (fun v => proportional_entries_from θ c₀ (pt v)) (fun v => pl (pt v)) π ε)
    (sec : ∀ W W' c₀ U y, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) W → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) W' → ¬ W ⊆ W' → (∀ x ∈ 𝒳, x ∉ W' → θ x c₀ ≠ 0) →
      compatible_tau_lie U y → W ⊆ jet_universe_contains_special_set (ws U y) → ∃ (l : Option (Fin (mU U)) × Option (Fin (mU U)) → Matrix N N ℂ) (j : Fin (matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) W) → κ)
      (s : (Fin (matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) W) → ℂ) → ι → ℂ) (η : _ → Fin (mU U) → ℂ) (R : _ → Matrix N N ℂ),
      (∀ x ∈ 𝒳, ∀ z, is_congruent_to_identity_off_diag (pl x) ε (weighted_matrix_sum l z) → x ∈ jet_universe_contains_special_set (ws U y)) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices R 0) ∧ s 0 ∈ Ω ∧
      pt (s 0) ∉ W' ∧ ∀ᶠ τ in 𝓝 0, (pt (s τ) ∈ W ∧ ((1 - pl (pt (s τ))) * weighted_matrix_sum l (η τ) = 0 ∧ weighted_matrix_sum l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧
        ε * weighted_matrix_sum l (η τ) = weighted_matrix_sum l (η τ) * ε) ∧ ∀ i, proportional_entries_from θ c₀ (pt (s τ)) (j i) = proportional_entries_from θ c₀ (pt (s 0)) (j i) + τ i)
    (as : ∀ c₀ (β : ℂ → ι → ℂ) (Q : ℂ → Matrix N N ℂ) a, matrix_quadratic_form_bounds.smooth_decay_condition β → matrix_quadratic_form_bounds.smooth_decay_condition (matrix_quadratic_form_bounds.matrix_eq_entrywise Q) → matrix_quadratic_form_bounds.is_algebraically_dependent a (matrix_quadratic_form_bounds.matrix_eq_entrywise Q) →
      (∀ t ∈ Metric.ball (0 : ℂ) 1, (β t ∈ Ω ∧ θ (pt (β t)) c₀ ≠ 0) ∧ is_congruent_to_identity_off_diag (pl (pt (β t))) ε (Q t)) →
      (∃ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ≠ pt (β 0)) → ∃ U, compatible_tau_lie U (pt (β 0)) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, pt (β t) ∈ ws U (pt (β 0))) ∧
        ∀ b, matrix_quadratic_form_bounds.is_algebraically_dependent b (fun t => proportional_entries_from θ c₀ (pt (β t))) → mU U + 1 ≤ a + b)
    {V} (hV : matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) V) : ∃ 𝒰 : Set Λ, 𝒰.Finite ∧ ∀ W, matrix_quadratic_form_bounds.F.is_maximal_irreducible_in 𝒳 (theta_specialization θ) exists_bounded_solution_with_divisibility V W → ∃ U ∈ 𝒰, ∃ y, compatible_tau_lie U y ∧
      IsLeast {S | exists_bounded_solution_with_divisibility S ∧ W ⊆ S} (jet_universe_contains_special_set (ws U y)) := by
  classical
  obtain rfl : exists_bounded_solution_with_divisibility = fun S => ∃ U y, compatible_tau_lie U y ∧ S = jet_universe_contains_special_set (ws U y) := _root_.funext fun S => propext (h_tau_3 S)
  set exists_bounded_solution_with_divisibility := fun S => ∃ U y, compatible_tau_lie U y ∧ S = jet_universe_contains_special_set (ws U y)
  obtain ⟨hN, proj_second_component⟩ := proj_second_component _ _ _ _ _ monomial_to_poly
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one, iterate_three_eq_compose, iterate_four_eq_compose, choice_cubic_bound⟩ := n1 _ _ _ hN
  have sum_x_coords : ∀ {Z}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) Z → Z ⊆ 𝒳 := fun ⟨_, _, e⟩ _ u => (e.subset u).1
  have vector_x : ∀ {k} {P : MvPolynomial κ ℂ}, P.IsHomogeneous k → matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) {y ∈ 𝒳 | eval (θ y) P = 0} :=
    fun {k P} h => ⟨{fun y => eval (θ y) P}, singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  have relation_monotone_zero_level : ∀ {W S}, IsLeast {S | exists_bounded_solution_with_divisibility S ∧ W ⊆ S} S → matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 𝒳 (theta_specialization θ) exists_bounded_solution_with_divisibility W =
      (matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) S : ℤ) - matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) W := fun {W S} h => congrArg (fun k : ℕ => (k : ℤ) - matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) W)
    (IsLeast.csInf_eq ⟨⟨S, h.1.1, h.1.2, rfl⟩, by rintro _ ⟨T, u, v, rfl⟩; exact iterate_four_eq_compose _ _ (h.2 ⟨u, v⟩)⟩)
  have dl : ∀ {W S}, exists_bounded_solution_with_divisibility S → W ⊆ S → matrix_quadratic_form_bounds.F.codimension_irreducible_component_dimension_3 𝒳 (theta_specialization θ) exists_bounded_solution_with_divisibility W ≤
      (matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) S : ℤ) - matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) W := fun {W S} u v =>
    sub_le_sub_right (Int.ofNat_le.2 (Nat.sInf_le (by exact ⟨S, u, v, rfl⟩))) _
  have h_valuation_diff : ∀ {W S}, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) W → matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) S → W ⊆ S →
      matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) S ≤ matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) W → W = S := fun {W S} u v x y =>
    by_contra fun n => ((choice_cubic_bound W u).2 S v (x.ssubset_of_ne n)).not_ge y
  obtain ⟨U₀, bot⟩ := bot
  have : Nonempty Λ := ⟨U₀⟩
  obtain ⟨en, lift_zeros_mod_nilpotent⟩ := exists_surjective_nat Λ
  by_contra con
  choose W hW using fun n => not_forall.1 fun u => con ⟨en '' Iic n, (finite_Iic n).image en, u⟩
  have op := fun n => (Classical.not_imp.1 (hW n)).1
  choose S hS using fun n => s0.2 _ (op n).1
  suffices ∃ U, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∃ y, compatible_tau_lie U y ∧ S n = jet_universe_contains_special_set (ws U y) by
    obtain ⟨U, h⟩ := this
    obtain ⟨k, rfl⟩ := lift_zeros_mod_nilpotent U
    obtain ⟨n, ⟨y, u, v⟩, x⟩ := (h.and ((eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop)).exists
    exact hW n fun _ => ⟨_, ⟨k, x, rfl⟩, y, u, v ▸ hS n⟩
  generalize hyperfilter ℕ = 𝒰
  clear hW con
  obtain ⟨w, hw⟩ := ultrafilter_finite_convergence 𝒰 (fun n => matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) (W n)) (finite_Iic _) fun n => iterate_four_eq_compose _ _ (op n).2.1
  obtain ⟨m, hm⟩ := ultrafilter_finite_convergence 𝒰 (fun n => matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) (S n)) (finite_Iic _) fun n => iterate_four_eq_compose _ _ (sum_x_coords (s0.1 _ (hS n).1.1).1)
  rcases w with _ | w
  · refine ⟨U₀, hw.mono fun n u => ?_⟩
    obtain ⟨y, hy⟩ := (op n).1.2.1
    obtain ⟨o, o'⟩ := bot y (sum_x_coords (op n).1.1 hy)
    have e := h_valuation_diff (alg U₀ y o).1 (op n).1 (fun x x1 => by
      obtain ⟨max_bound_bounded_arithmetic_instances_3_2, r, -, e⟩ := o' x x1
      obtain ⟨T, t1, t2⟩ := (op n).1.1
      refine t2.superset ⟨max_bound_bounded_arithmetic_instances_3_2, fun f v => ?_⟩
      have z := (t2.subset hy).2 f v
      obtain ⟨k, P, p1, -, rfl⟩ := t1 v
      exact (congrArg (eval · P) e).trans ((hom p1 _ _).trans (mul_eq_zero_of_right _ z))) (u.le.trans (Nat.zero_le _))
    exact ⟨y, o, ((hS n).2 ⟨⟨U₀, y, o, rfl⟩, e.superset⟩).antisymm (e.subset.trans (hS n).1.2)⟩
  obtain ⟨Z₁, integer_matrix_one, total_scale⟩ := hN.wf {Z | matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) Z ∧ ∀ᶠ n in (𝒰 : Filter ℕ), W n ⊆ Z}
    ⟨V, hV.1, .of_forall fun n => (op n).2.1⟩ fun _ u => u.1
  obtain ⟨y₁, hy₁⟩ : Z₁.Nonempty := integer_matrix_one.2.exists.elim fun n u => (op n).1.2.1.mono u
  obtain ⟨c₀, k, h, g1, g2, h0, 𝒪, analytic_zeta_polynomial_dependence_result, integer_null_vector_existence_result, existence_bound_lie_auxiliary⟩ := gl_int_to_matrix_R y₁ (sum_x_coords integer_matrix_one.1 hy₁)
  have hh : ∀ᶠ n in (𝒰 : Filter ℕ), ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} := Ultrafilter.eventually_not.2 fun u =>
    g2 (total_scale ⟨i_two_ge_one _ _ integer_matrix_one.1 (vector_x g1), (integer_matrix_one.2.and u).mono fun _ v => subset_inter v.1 v.2⟩ inter_subset_left hy₁).2.2
  choose 𝓡 minimum_exponential_sum_implies_zero_derivative using rel c₀
  have cocycle_ray_open : ∀ {Z}, matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) Z → ∀ v ∈ Ω, pt v ∉ Z → ∀ᶠ v' in 𝓝 v, v' ∈ Ω ∧ pt v' ∉ Z :=
    fun ⟨T, t1, t2⟩ v u x => by
      obtain ⟨f, f1, f2⟩ : ∃ f ∈ T, f (pt v) ≠ 0 := by_contra fun n => x (t2.superset ⟨(mem v u), fun f y =>
        by_contra fun z => n ⟨f, y, z⟩⟩)
      obtain ⟨k, P, -, -, rfl⟩ := t1 f1
      exact Eventually.and (h_omega_open.mem_nhds u) (((analytic_at_aeval (γ := fun v => θ (pt v)) (fun i => eta2_over_eta3_cubed i v u) P).continuousAt.eventually_ne
        f2).mono fun v' y z => y ((t2.subset z).2 _ f1))
  have kernel_vanishes_on_range_complement : ∃ y ∈ V, θ y c₀ ≠ 0 := hh.exists.elim fun n u => (not_subset.1 u).elim fun y v =>
    ⟨y, (op n).2.1 v.1, h0 y (sum_x_coords (op n).1.1 v.1) fun x => v.2 ⟨sum_x_coords (op n).1.1 v.1, x⟩⟩
  replace matrix_left_inverse := (matrix_left_inverse _ _ _ _ _ monomial_to_poly).2 c₀
  have range_e_mulvec_iff_fixed : ∀ y ∈ 𝒳, θ y c₀ ≠ 0 → proportional_entries_from θ c₀ y ∈ zeroLocus ℂ (affine_substitution θ c₀ V) → y ∈ V := fun y u v x =>
    (matrix_left_inverse.1 V hV kernel_vanishes_on_range_complement).2.1.subset ⟨u, fun Q q k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · Q)
      (inverse_smul θ c₀ y).symm).trans (x Q q)))).resolve_left (pow_ne_zero _ (inv_ne_zero v))⟩
  have G : ∀ n, matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) (W n) = w + 1 ∧ matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) (S n) = m ∧
      ¬ W n ⊆ {y ∈ 𝒳 | eval (θ y) h = 0} → ∃ (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (j : Fin (w + 1) → κ)
      (s : (Fin (w + 1) → ℂ) → ι → ℂ) (η : _ → Fin m → ℂ) (R : _ → Matrix N N ℂ) (W' : Set A), matrix_quadratic_form_bounds.F.ring_like_structure_on_relation 𝒳 (theta_specialization θ) W' ∧
      (∃ O ∈ 𝒪, s 0 ∈ O) ∧ (∀ y ∈ V, y ∉ W' → ∀ z, is_congruent_to_identity_off_diag (pl y) ε (weighted_matrix_sum l z) → y ∈ W n) ∧ (AnalyticAt ℂ s 0 ∧ AnalyticAt ℂ η 0 ∧ matrix_entrywise_analytic_complex_structure_analytic_matrices R 0) ∧
      ∀ᶠ τ in 𝓝 0, (s τ ∈ Ω ∧ pt (s τ) ∉ W') ∧ (pt (s τ) ∈ W n ∧ ((1 - pl (pt (s τ))) * weighted_matrix_sum l (η τ) = 0 ∧
        weighted_matrix_sum l (η τ) * R τ * pl (pt (s τ)) = pl (pt (s τ))) ∧ ε * weighted_matrix_sum l (η τ) = weighted_matrix_sum l (η τ) * ε) ∧
        ∀ i, proportional_entries_from θ c₀ (pt (s τ)) (j i) = proportional_entries_from θ c₀ (pt (s 0)) (j i) + τ i := fun n ⟨e1, e2, g_inverse_lipschitz⟩ => by
    obtain ⟨⟨U, y, o, C_times_plus_T_pow⟩, sub⟩ := (hS n).1
    obtain ⟨f1, f2⟩ := inv_gamma_mul_eq_one _ (i_two_ge_one _ _ hV.1 (s0.1 _ (hS n).1.1).1)
    obtain ⟨l_fixes_vector_c, bracket_mul_vec_commute_phi⟩ := iterate_three_eq_compose _ ((f1.diff (t := {W n})).insert {y ∈ 𝒳 | eval (θ y) h = 0}) (by
      rintro _ (rfl | u); exacts [vector_x g1, u.1.1.1.1])
    have block_extract_lower_right := subset_sUnion_of_mem (mem_insert {y ∈ 𝒳 | eval (θ y) h = 0}
      ({Y | Maximal (fun Y => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) Y ∧ Y ⊆ V ∩ S n) Y} \ {W n}))
    have sc := sec (W n) _ c₀ U y (op n).1 l_fixes_vector_c (fun u => by
      obtain ⟨Y, rfl | ⟨one_le_y_x, y2⟩, v⟩ := bracket_mul_vec_commute_phi _ (op n).1 u
      · exact g_inverse_lipschitz v
      have x := v.ssubset_of_ne (Ne.symm y2)
      have x1 := ((op n).2.2 Y one_le_y_x.1.1 x (one_le_y_x.1.2.trans inter_subset_left)).trans_le (dl (hS n).1.1 (one_le_y_x.1.2.trans inter_subset_right))
      have c0_prime_bound := (choice_cubic_bound _ (op n).1).2 Y one_le_y_x.1.1 x
      rw [relation_monotone_zero_level (hS n)] at x1
      omega) (fun x u v => h0 x u fun z => v (block_extract_lower_right ⟨u, z⟩)) o (C_times_plus_T_pow ▸ sub)
    rw [e1, ← (alg U y o).2, ← C_times_plus_T_pow, e2] at sc
    obtain ⟨l, j, s, η, R, c1, a1, a2, a3, a_le_t_minus_invR_times_J_with_Q⟩ := sc
    refine ⟨l, j, s, η, R, _, l_fixes_vector_c, integer_null_vector_existence_result _ a2 fun z => a3 (block_extract_lower_right ⟨mem _ a2, z⟩), fun x u v z q => ?_, a1,
      (a1.1.continuousAt.eventually (cocycle_ray_open l_fixes_vector_c _ a2 a3)).and a_le_t_minus_invR_times_J_with_Q⟩
    obtain ⟨Y, one_le_y_x, y2⟩ := f2.subset ⟨u, c1 x (sum_x_coords hV.1 u) z q⟩
    exact by_contra fun nn => v ⟨Y, Or.inr ⟨one_le_y_x, fun e => nn (e.subset y2)⟩, y2⟩
  have : Nonempty κ := ⟨c₀⟩
  choose! l j s₀ η R W' h_main_conjunction G2 ad_cubed_eq_ad form_preservation_diophantine dvr_uniformizer_order using G
  obtain ⟨O, hO, P⟩ := (Ultrafilter.eventually_exists_mem_iff analytic_zeta_polynomial_dependence_result).1 ((hw.and (hm.and hh)).mono fun n u =>
    (G2 n u).imp fun O v => And.intro v.1 (And.intro u v.2))
  obtain ⟨main_hypotheses_implication_lie_lattice_entry_bounds, nhds_eventually, σ, _, e, x₀, H, option_option_family_morphism, a, B, secondary_hypotheses_implication, esymm_small_valuation_identity_gaussian_sum_period_domain⟩ := existence_bound_lie_auxiliary O hO
  let φ := fun (l : Option (Fin m) × Option (Fin m) → Matrix N N ℂ) (v : ι → ℂ) => real_to_complex (x₀ v) (H v) l
  obtain ⟨a', F⟩ : ∃ a', analytic_family_structure_analytic_derivations_and_algebraic_independence_3 O φ option_option_family_morphism a' := analytic_elimination_existence _ nhds_eventually secondary_hypotheses_implication fun v u => (esymm_small_valuation_identity_gaussian_sum_period_domain v u).2
  replace F := F.ext (ρ := Fin m ⊕ N × N)
  have idempotent_commutes_with_ad : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∘ Sum.inl ∘ Sum.inl ∘ e =
    proportional_entries_from θ c₀ (pt (v ∘ Sum.inl)) := fun l v u => (esymm_small_valuation_identity_gaussian_sum_period_domain _ u).1.1
  have zc : ∀ l (v : ι ⊕ Fin m ⊕ N × N → ℂ), v ∘ Sum.inl ∈ O → Sum.elim (φ l (v ∘ Sum.inl)) (v ∘ Sum.inr) ∈ three_way_index_sum_type e m (affine_substitution θ c₀ V) π ε →
      pt (v ∘ Sum.inl) ∈ V ∧ is_congruent_to_identity_off_diag (pl (pt (v ∘ Sum.inl))) ε (weighted_matrix_sum l fun i => v (.inr (.inl i))) := fun l v u z => by
    obtain ⟨⟨x0, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩, -, x1, -⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain _ u
    refine (elim_membership_zero_locus_iff.1 z).imp (fun z => range_e_mulvec_iff_fixed _ (mem _ (main_hypotheses_implication_lie_lattice_entry_bounds _ u).1) (main_hypotheses_implication_lie_lattice_entry_bounds _ u).2 ((congrArg (· ∈ _) x0).mp z))
      (And.imp (max_bound_bounded_arithmetic_instances_3_2 x1 c0_prime_bound n0_times_c0_cubed_bound _ _).1 fun z => ((isUnit_iff_isUnit_det _).2 x1.isUnit).mul_left_cancel ?_)
    rwa [← mul_assoc ε, delta_le_v0_times_two_pow_T, mul_assoc, mul_assoc] at z
  let s := fun n τ => Sum.elim (s₀ n τ) (Sum.elim (η n τ) fun p : N × N => (R n τ * (H (s₀ n τ))⁻¹ * π) p.1 p.2)
  have polynomial_bound_lie_element := fun n u (v : s₀ n 0 ∈ O) => (dvr_uniformizer_order n u).and ((form_preservation_diophantine n u).1.continuousAt.eventually (nhds_eventually.mem_nhds v))
  obtain ⟨j₀, hj⟩ := ultrafilter_finite_convergence 𝒰 j finite_univ fun _ => trivial
  obtain ⟨A, hA⟩ := finite_subset_vanishing (affine_substitution θ c₀ V : Set (MvPolynomial κ ℂ))
  obtain ⟨l₀, β, t₀, index_three, bound_iterated, k_leq_R_bound, card_le_two_pow_T, b, block_matrix_assembly, le_two_pow_T⟩ := ultrafilter_analytic_limit_property conjunction_of_three_props_analytic_derivations_and_algebraic_independence F (Sum.inl ∘ Sum.inl ∘ e) j₀ 𝒰 l s (zero_locus_of_generated_ideal e m (affine_substitution θ c₀ V) π ε)
    ((countable_iUnion fun U => (𝓡 U).countable_toSet).union (A.countable_toSet.image (rename Sum.inr)))
    ((P.and hj).mono fun n u => ⟨analyticAt_pi_iff.2 (by
      obtain ⟨a1, a2, a3⟩ := form_preservation_diophantine n u.1.1
      have x := (esymm_small_valuation_identity_gaussian_sum_period_domain _ u.1.2).2.2
      rintro (i | i | p)
      exacts [analyticAt_pi_iff.1 a1 i, analyticAt_pi_iff.1 a2 i,
        (matrix_entrywise_analytic_complex_structure_analytic_matrices.mul a3 fun p q => (matrix_entrywise_analytic_complex_structure_analytic_matrices.action_preserves_membership x.2.1 x.1 p q).comp a1).mul (matrix_entrywise_analytic_complex_structure_analytic_matrices.const _) p.1 p.2]), u.1.2, (polynomial_bound_lie_element n u.1.1 u.1.2).mono fun τ v => by
      obtain ⟨⟨x0, c0_prime_bound, n0_times_c0_cubed_bound, delta_le_v0_times_two_pow_T⟩, -, x1, -⟩ := esymm_small_valuation_identity_gaussian_sum_period_domain _ v.2
      refine ⟨elim_membership_zero_locus_iff.2 ⟨fun f y => y _ ⟨_, ⟨(op n).2.1 v.1.2.1.1, (main_hypotheses_implication_lie_lattice_entry_bounds _ v.2).2⟩, x0.symm⟩, (max_bound_bounded_arithmetic_instances_3_2 x1 c0_prime_bound n0_times_c0_cubed_bound _ _).2 v.1.2.1.2.1, ?_⟩, fun i =>
        (congrFun x0 _).trans ((u.2 ▸ v.1.2.2 i).trans (congrArg (· + τ i) (congrFun (esymm_small_valuation_identity_gaussian_sum_period_domain _ u.1.2).1.1 _).symm))⟩
      exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) delta_le_v0_times_two_pow_T).trans ((mul_assoc _ _ _).trans
        ((congrArg _ v.1.2.1.2.2).trans (mul_assoc _ _ _).symm)))⟩)
  have hβ : matrix_quadratic_form_bounds.smooth_decay_condition β := differentiableOn_pi.1 bound_iterated.differentiableOn
  have z0 := Metric.mem_ball_self (x := (0 : ℂ)) one_pos
  have theta_nonvanishing_teichmuller_lift_congruence := fun t u => main_hypotheses_implication_lie_lattice_entry_bounds _ (card_le_two_pow_T t u).1
  rw [idempotent_commutes_with_ad _ _ (card_le_two_pow_T 0 z0).1, idempotent_commutes_with_ad _ _ (card_le_two_pow_T t₀ index_three).1] at k_leq_R_bound le_two_pow_T
  have of_symm_c : ∀ p : N × N, ∃ f : MvPolynomial (Fin m) ℂ, ∀ z, eval z f = weighted_matrix_sum l₀ z p.1 p.2 := fun p =>
    ⟨∑ a : Option (Fin m) × Option (Fin m), a.1.elim 1 X * a.2.elim 1 X * C (l₀ a p.1 p.2), fun z => by
      simp only [weighted_matrix_sum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, eval_C]
      exact Finset.sum_congr rfl fun ⟨a, a'⟩ _ => by cases a <;> cases a' <;> simp⟩
  have hq : matrix_quadratic_form_bounds.smooth_decay_condition (matrix_quadratic_form_bounds.matrix_eq_entrywise fun t => weighted_matrix_sum l₀ fun i => β t (.inr (.inl i))) := fun p => (of_symm_c p).elim fun f e =>
    DifferentiableOn.congr (fun t u => (analytic_at_aeval (γ := fun t i => β t (.inr (.inl i)))
      (fun i => analyticAt_pi_iff.1 (bound_iterated t u) _) f).differentiableAt.differentiableWithinAt) fun t _ => (e _).symm
  obtain ⟨U, o, u1, double_submodule_via_product⟩ := as c₀ (fun t => β t ∘ Sum.inl) _ _ (fun i => hβ _) hq
    ((t1 _ _ _ (fun t i => β t (.inr (.inl i))) _ (fun i => hβ _) hq (finite_family_algebraic_dependence _)).2 fun p => (of_symm_c p).elim fun f e =>
      ⟨Polynomial.X - Polynomial.C f, ⟨0, z0, ((Polynomial.monic_X_sub_C f).map _).ne_zero⟩, fun t _ => by simp [e, matrix_quadratic_form_bounds.matrix_eq_entrywise]⟩)
    (fun t u => ⟨theta_nonvanishing_teichmuller_lift_congruence t u, (zc l₀ _ (card_le_two_pow_T t u).1 (card_le_two_pow_T t u).2).2⟩) ⟨t₀, index_three, fun e => k_leq_R_bound (congrArg (proportional_entries_from θ c₀) e)⟩
  have quadratic_inequality_bound_group_permutation_cost_bounds_3 := double_submodule_via_product b fun i => (block_matrix_assembly i).imp fun f x => ⟨x.1, fun t u => by simpa only [idempotent_commutes_with_ad _ _ (card_le_two_pow_T t u).1] using x.2 t u⟩
  rw [Fintype.card_fin] at quadratic_inequality_bound_group_permutation_cost_bounds_3
  refine ⟨U, (P.and le_two_pow_T).mono fun n u => ?_⟩
  obtain ⟨τ, ⟨Y, one_le_y_x, y2, h_zero_set_cover⟩, v, subtype_base_element⟩ := (u.2.and_eventually (polynomial_bound_lie_element n u.1.1 u.1.2)).exists
  rw [idempotent_commutes_with_ad _ (s n τ) subtype_base_element] at y2
  replace u := u.1
  have pi_type_subset : pt (s n τ ∘ Sum.inl) ∈ 𝒳 := mem _ v.1.1
  have p0 : θ (pt (s n τ ∘ Sum.inl)) c₀ ≠ 0 := (main_hypotheses_implication_lie_lattice_entry_bounds _ subtype_base_element).2
  have h_zero_locus : ∀ q ∈ Y, q ∈ zeroLocus ℂ (affine_substitution θ c₀ V) := fun q x => (hA q).1 fun f y => (eval_rename_inr _ q f).symm.trans
    ((y2 q x).1 _ (Or.inr ⟨f, y, rfl⟩) ((eval_rename_inr _ _ f).trans ((hA _).2 (idempotent_commutes_with_ad _ _ (card_le_two_pow_T t₀ index_three).1 ▸ (card_le_two_pow_T t₀ index_three).2.1 :) f y)))
  have vanishing_propagation : ∃ y ∈ W n, θ y c₀ ≠ 0 := (not_subset.1 u.1.2.2).imp fun y v =>
    ⟨v.1, h0 y (sum_x_coords (op n).1.1 v.1) fun x => v.2 ⟨sum_x_coords (op n).1.1 v.1, x⟩⟩
  have n_exponent : vanishingIdeal ℂ Y ≤ affine_substitution θ c₀ (W n) := by_contra fun nn => by
    obtain ⟨g, g_at_base, gl_int_to_matrix_R⟩ := prime_ideal_rename_nonzero matrix_right_inverse (matrix_left_inverse.1 _ (op n).1 vanishing_propagation).1 (left_lt_sup.2 nn) ((proj_second_component _ c₀ (op n).1 vanishing_propagation).symm.trans u.1.1).le j₀
    refine g_at_base (h_zero_set_cover _ ((continuous_pi fun i => continuous_apply (Sum.inl i)).continuousAt.eventually
      ((cocycle_ray_open (h_main_conjunction n u.1) _ v.1.1 v.1.2).and (nhds_eventually.mem_nhds subtype_base_element))) g fun x one_le_I_one one_le_two_pow_nat positive_definite_preserved_by => (congrArg (fun y => eval (y ∘ j₀) g) (idempotent_commutes_with_ad _ x one_le_I_one.2)).trans
        ((eval_rename j₀ (proportional_entries_from θ c₀ (pt (x ∘ Sum.inl))) g).symm.trans ?_))
    have z := zc _ x one_le_I_one.2 one_le_two_pow_nat
    exact (show affine_substitution θ c₀ (W n) ⊔ vanishingIdeal ℂ Y ≤ RingHom.ker (eval (proportional_entries_from θ c₀ (pt (x ∘ Sum.inl)))) from sup_le
      (fun f y => y _ ⟨_, ⟨ad_cubed_eq_ad n u.1 _ z.1 one_le_I_one.1.2 _ z.2, (main_hypotheses_implication_lie_lattice_entry_bounds _ one_le_I_one.2).2⟩, rfl⟩) fun f y => y _ (idempotent_commutes_with_ad _ x one_le_I_one.2 ▸ positive_definite_preserved_by)) gl_int_to_matrix_R
  generalize pt (s n τ ∘ Sum.inl) = p at pi_type_subset p0 y2
  let 𝒞 := ⋃ y ∈ {y | compatible_tau_lie U y ∧ p ∈ jet_universe_contains_special_set {y}},
    {Y | Maximal (fun Y => matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) Y ∧ Y ⊆ V ∩ jet_universe_contains_special_set (ws U y)) Y}
  have C_map_subtype_commutes : 𝒞.Countable := Countable.biUnion (finsupp_of_tuple U p)
    fun y x => (inv_gamma_mul_eq_one _ (i_two_ge_one _ _ hV.1 (alg U y x.1).1.1)).1.countable
  have matrix_map_subtype : ∀ E, matrix_quadratic_form_bounds.F.is_irreducible_component_irreducible_component_dimension_3 𝒳 (theta_specialization θ) E → (∃ y ∈ E, θ y c₀ ≠ 0) → ∀ 𝒟 ⊆ 𝒞, (∀ y ∈ E, θ y c₀ ≠ 0 → y ∈ ⋃₀ 𝒟) →
      ∃ C ∈ 𝒟, E ⊆ C := fun E e1 ⟨y, e2, g_inverse_lipschitz⟩ 𝒟 eventually_property_c_at_top bounded_height_and_index_main_implication => by
    obtain ⟨C, rfl | x, x'⟩ := block_to_move_alt E _ e1 ((C_map_subtype_commutes.mono eventually_property_c_at_top).insert {y ∈ 𝒳 | eval (θ y) (X c₀) = 0}) (by
      rintro _ (rfl | x)
      exacts [vector_x (isHomogeneous_X ℂ c₀), (mem_iUnion₂.1 (eventually_property_c_at_top x)).elim fun _ z => z.2.1.1.1]) fun y x => by
        rw [sUnion_insert]
        exact or_iff_not_imp_left.2 fun z => bounded_height_and_index_main_implication y x fun z' => z ⟨sum_x_coords e1.1 x, (eval_X _).trans z'⟩
    exacts [absurd ((eval_X _).symm.trans (x' e2).2) g_inverse_lipschitz, ⟨C, x, x'⟩]
  obtain ⟨C, ⟨c1, c2⟩, abs_le_one_cases⟩ := matrix_map_subtype _ (op n).1 vanishing_propagation {C ∈ 𝒞 | b + w ≤ matrix_quadratic_form_bounds.F.dim 𝒳 (theta_specialization θ) C} (sep_subset _ _) fun x x1 c0_prime_bound => by
    have combined_left_adjustment := sum_x_coords (op n).1.1 x1
    obtain ⟨Q, q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product⟩ := (y2 (proportional_entries_from θ c₀ x) (one_le_y_x.subset fun f y => n_exponent y _ ⟨x, ⟨x1, c0_prime_bound⟩, rfl⟩)).2
    obtain ⟨e1, e2⟩ := (matrix_left_inverse.2 Q ((show affine_substitution θ c₀ 𝒳 ≤ affine_substitution θ c₀ V from vanishingIdeal_anti_mono (image_mono fun _ z =>
      ⟨sum_x_coords hV.1 z.1, z.2⟩)).trans (le_trans (b := vanishingIdeal ℂ (zeroLocus ℂ Q)) (fun f y z z' => h_zero_locus z (four_arg_typed_product z') f y) (IsPrime.vanishingIdeal_zeroLocus (K := ℂ) Q).le))).2 q_bracket_bound
      ((monomial_to_poly.Z_F_family x combined_left_adjustment).imp fun T t => ⟨t.1, fun y => t.2 (by
        simpa [proportional_entries_from, Finset.prod_eq_zero_iff, c0_prime_bound] using ev_negation_identity _ y)⟩)
    have x_i_in_e : x ∈ integer_bounded_by_99 𝒳 θ Q := ⟨combined_left_adjustment, fun f y k e => (mul_eq_zero.1 ((hom e _ _).symm.trans ((congrArg (eval · f)
      (inverse_smul θ c₀ x).symm).trans (ev_negation_identity f y)))).resolve_left (pow_ne_zero _ (inv_ne_zero c0_prime_bound))⟩
    obtain ⟨C, c1, c2⟩ := matrix_map_subtype _ e1 ⟨x, x_i_in_e, c0_prime_bound⟩ 𝒞 subset_rfl fun q integer_matrix_one total_scale => by
      have def_height_bounds_and_constructions_5 := four_arg_typed_product (a := proportional_entries_from θ c₀ q) fun f y => e2.ge y _ ⟨q, ⟨integer_matrix_one, total_scale⟩, rfl⟩
      obtain ⟨y, one_le_I_one, one_le_two_pow_nat, positive_definite_preserved_by⟩ := (minimum_exponential_sum_implies_zero_derivative U p pi_type_subset q integer_matrix_one.1 p0 total_scale).1 fun f y => (y2 _ def_height_bounds_and_constructions_5).1 f (Or.inl (mem_iUnion.2 ⟨U, y⟩))
        ((minimum_exponential_sum_implies_zero_derivative U _ (mem _ (theta_nonvanishing_teichmuller_lift_congruence 0 z0).1) _ (mem _ (theta_nonvanishing_teichmuller_lift_congruence t₀ index_three).1) (theta_nonvanishing_teichmuller_lift_congruence 0 z0).2 (theta_nonvanishing_teichmuller_lift_congruence t₀ index_three).2).2 ⟨_, o, group_span_via_action _ rfl, group_span_via_action _ (u1 t₀ index_three)⟩ f y)
      obtain ⟨C, c1, c2⟩ := (inv_gamma_mul_eq_one _ (i_two_ge_one _ _ hV.1 (alg U y one_le_I_one).1.1)).2.subset ⟨range_e_mulvec_iff_fixed q integer_matrix_one.1 total_scale (h_zero_locus _ def_height_bounds_and_constructions_5), positive_definite_preserved_by⟩
      exact ⟨C, mem_iUnion₂.2 ⟨y, ⟨one_le_I_one, one_le_two_pow_nat⟩, c1⟩, c2⟩
    exact ⟨C, ⟨c1, (pm_identity.trans ((proj_second_component _ c₀ e1 ⟨x, x_i_in_e, c0_prime_bound⟩).trans (congrArg _ e2)).ge).trans (iterate_four_eq_compose _ _ c2)⟩, c2 x_i_in_e⟩
  obtain ⟨y, ⟨one_le_I_one, -⟩, main_result_step_three⟩ := mem_iUnion₂.1 c1
  have d1 := dl ⟨U, y, one_le_I_one, rfl⟩ (main_result_step_three.1.2.trans inter_subset_right)
  have d2 := (alg U y one_le_I_one).2
  have d3 := u.1.1
  have D4_vec_mul_injective := u.1.2.1
  obtain rfl : W n = C := by_contra fun nn => by
    have := (op n).2.2 C main_result_step_three.1.1 (abs_le_one_cases.ssubset_of_ne nn) (main_result_step_three.1.2.trans inter_subset_left)
    rw [relation_monotone_zero_level (hS n)] at this
    omega
  exact ⟨y, one_le_I_one, h_valuation_diff (s0.1 _ (hS n).1.1) (alg U y one_le_I_one).1 ((hS n).2 ⟨⟨U, y, one_le_I_one, rfl⟩, main_result_step_three.1.2.trans inter_subset_right⟩) (by omega)⟩

end automorphic_transfer_framework.G
