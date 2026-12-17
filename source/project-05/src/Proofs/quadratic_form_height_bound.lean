import Proofs.galois_descent_criterion
import Proofs.height_bound_galois_covering

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.galois_automorphisms_alg_closure multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open MvPolynomial Height Module

variable {g k M B B' : ℕ} {C ι : Type} [AddCommGroup C] {Γ : Subgroup (RingAut ℂ)}
    {X : abelian_data g k C Γ} {ω : ℂ}
  {ψ : ι → phase_space_pair (Fin g) → ℂ}

theorem abelian_data.theta_system.algebraic_independence_height_bound_matrix_quadratic_forms [Fintype ι] [DecidableEq ι] (s : X.theta_system ψ) {r : ℕ}
    (M₀ : M ≠ 0) (hM : 16 * k * r * k ∣ M) (h : X.bounded_orbit_point M B ω) (low : ∀ i,
      X.algebraic_and_bounded_theta M B' (ψ i)) {K : Type} [Field K]
    [NumberField K] (e : K →+* ℂ) (fixed : ∀ z, IsAlgebraic ℚ z → (∀ σ : Γ, σ.1 z = z) →
      z ∈ e.range)
    {w y : (Fin r → ι) → ℂ} (zero : ∀ x, ∑ μ, w μ * ∏ j, ψ (μ j) x = 0) (ne : ∑ μ, w μ * y μ ≠ 0) :
    ∃ v : (Fin r → ι) → K, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ∧ ∑ μ, e (v μ) * y μ ≠ 0 ∧ ∀ μ,
        logHeight₁ (v μ) ≤ ((Fintype.card ι ^ r) ^ 2 * (filtration_product_bound_instance B (r * B') + 1) * finrank ℚ K :
          ℕ) := by
  obtain ⟨n, hn, a, ha⟩ := galois_module_invariant_span h.orbit
  let T := {x // X.map (M • x) = 0}
  let row : T → (Fin r → ι) → ℂ := fun x μ => ∏ j, ψ (μ j) x
  have conj : ∀ (σ : Γ) (x : T), ∃ x' : T, ∀ μ, σ.1 (row x μ) = row x' μ := fun σ x => by
    obtain ⟨x', h₁, h₂⟩ := abelian_data.equivariant_lift_exists σ⁻¹ M₀ x.2
    refine ⟨⟨x', h₁⟩, fun μ => (map_prod _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)⟩
    rw [h₂ _ _ (s.symmetry_of_relation_under_sigma _ _)]
    exact σ.1.apply_symm_apply _
  have traces :=
    fun x : T => ha ((Fin r → ι) → ℂ) (fun σ => σ.1.toAddMonoidHom.compLeft _) (fun _ _ _ => rfl)
    (fun σ c v => funext fun μ => map_mul σ.1 c (v μ)) (row x) fun σ hσ => funext fun μ =>
      (map_prod σ.1 _ _).trans (Finset.prod_congr rfl fun j _ =>
        ((s.symmetry_of_relation_under_sigma σ _).equivariant_relation_on_torsion M₀ (h.fixed σ hσ) x.2).symm)
  let t : T × Fin n → (Fin r → ι) → ℂ := fun l μ => ∑ j, (a j).1 ω ^ (l.2 : ℕ) * (a j).1 (row l.1 μ)
  have ht : ∀ l, t l = ∑ j, (a j).1 ω ^ (l.2 : ℕ) • (a j).1.toAddMonoidHom.compLeft _ (row l.1) :=
    fun l =>
    funext fun μ => by rw [Finset.sum_apply]; rfl
  have h_bounded_height_action : ∀ l μ, bounded_log_height (filtration_product_bound_instance B (r * B')) (t l μ) := fun l μ =>
    bounded_log_height.trace hn (l.2.2.le.trans hn) (fun j => h.low.map _) fun j =>
      (Nat.cast_mul (α := ℝ) r B' ▸ bounded_log_height.finset_prod_x fun i => (low (μ i)).low _ l.1.2).map _
  choose ρ hρ using fun l μ => fixed (t l μ) (h_bounded_height_action l μ).extension_is_algebraic fun σ => by
    have := congrFun ((traces l.1).1 l.2 σ) μ
    rwa [← ht l] at this
  obtain ⟨v, h₁, h₂, ⟨μ₀, h₃⟩, h₄⟩ := homogeneous_vanishing_height.rational_null_vector_existence e ρ (by positivity)
    (fun l => vector_logHeight_bound (i := e) fun μ => hρ l μ ▸ h_bounded_height_action l μ) y w (fun l => by
      choose x hx using fun j => conj (a j) l.1
      simp only [hρ, t, hx, Finset.mul_sum, mul_left_comm (w _)]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, zero, mul_zero]) ne
  refine ⟨v, fun x => ?_, h₂, fun μ => ?_⟩
  · have hom : (∑ μ, MvPolynomial.C (e (v μ)) * ∏ j,
      MvPolynomial.X (μ j) : MvPolynomial ι ℂ).IsHomogeneous r :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul (by
        simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ =>
          isHomogeneous_X ℂ (μ j)) _
    have sec := periodic_function_structure.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).lattice_function_even_multiple) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (abelian_data.vanishing_modular_form_theta_galois_modular sec M₀ hM fun x hx => ?_) x
    let L : ((Fin r → ι) → ℂ) →ₗ[ℂ] ℂ := Fintype.linearCombination ℂ fun μ => e (v μ)
    have : row ⟨x, hx⟩ ∈ LinearMap.ker L := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      have := congrArg e (h₁ (⟨x, hx⟩, i))
      simp only [map_sum, map_mul, hρ, map_zero] at this
      refine (congrArg L (ht (⟨x, hx⟩, i))).symm.trans ?_
      rw [← this, Fintype.linearCombination_apply]
      exact Finset.sum_congr rfl fun μ _ => mul_comm _ _) (traces ⟨x, hx⟩).2
    rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at this
    exact (Finset.sum_congr rfl fun μ _ => mul_comm _ _).trans this
  · have e₁ : ![v μ, 1] = v ∘ ![μ, μ₀] := by
      ext i
      fin_cases i <;> simp [h₃]
    rw [logHeight₁_eq_logHeight, e₁]
    refine ((logHeight_comp_le _ _).trans h₄).trans_eq ?_
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    ring

open IntermediateField in
theorem extend_number_field_for_orbit {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] (e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ)
    (alg : IsAlgebraic ℚ ω)
    (orbit : (Set.range fun σ : fixing_subgroup_galois_scheme_definitions (e '' K) => σ.1 ω).encard ≤ B) :
      ∃ (L : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L), K ≤ L ∧
      finrank ℚ L ≤ finrank ℚ K * B ∧ ∀ z, IsAlgebraic ℚ z → (∀ σ : fixing_subgroup_galois_scheme_definitions (e '' K),
        σ.1 ω = ω → σ.1 z = z) →
        ∃ y ∈ L, e y = z := by
  classical
  obtain ⟨a, rfl⟩ := galois_automorphisms_alg_closure.algebraic_element_in_image_of_e e alg
  have := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K algebraic_closure_Q_galois_scheme_definitions := .tower_top (K := ℚ) K
  have int : IsIntegral K a := Algebra.IsIntegral.isIntegral a
  have := adjoin.finiteDimensional int
  have num : NumberField K⟮a⟯ := .of_module_finite K _
  have le : K ≤ K⟮a⟯.restrictScalars ℚ := fun z m => K⟮a⟯.algebraMap_mem ⟨z, m⟩
  refine ⟨K⟮a⟯.restrictScalars ℚ, num, le, (finrank_mul_finrank ℚ K K⟮a⟯).symm.trans_le
    (Nat.mul_le_mul_left _ ?_), fun z hz h => ?_⟩
  · rw [adjoin.finrank int, ← Polynomial.card_rootSet_eq_natDegree (K := algebraic_closure_Q_galois_scheme_definitions)
      (minpoly.irreducible int).separable
      (IsAlgClosed.splits _), ← Nat.cast_le (α := ℕ∞), Set.coe_fintypeCard,
        ← e.injective.encard_image]
    refine (Set.encard_le_encard ?_).trans orbit
    rintro _ ⟨z, m, rfl⟩
    have : Normal K algebraic_closure_Q_galois_scheme_definitions := (IsAlgClosure.mk inferInstance inferInstance).normal
    obtain ⟨γ, rfl⟩ :=
      minpoly.exists_algEquiv_of_root' int.isAlgebraic (Polynomial.aeval_eq_zero_of_mem_rootSet m)
    obtain ⟨σ, hσ⟩ := extend_ring_aut_to_complex e γ.toRingEquiv
    exact ⟨⟨σ, by rintro _ ⟨x, hx, rfl⟩; exact (hσ x).trans (congrArg e (γ.commutes ⟨x, hx⟩))⟩,
      hσ a⟩
  · obtain ⟨y, hy⟩ := @fixed_element_in_composed_range (K⟮a⟯.restrictScalars ℚ) num e z hz fun σ =>
      h ⟨σ.1, fun x ⟨u, m, q⟩ => σ.2 x ⟨u, le m, q⟩⟩ (σ.2 _ ⟨a, mem_adjoin_simple_self K a, rfl⟩)
    exact ⟨y, y.2, hy⟩

end matrix_quadratic_forms

end

section

open multivariate_polynomial_homogeneous multivariate_polynomial_homogeneous.galois_scheme_definitions multivariate_polynomial_homogeneous.computable_height_bounds multivariate_polynomial_homogeneous.gaussian_sum_identities
namespace matrix_quadratic_forms

open Matrix Module NumberField Height MvPolynomial

variable {K : intermediate_field_Q_galois_scheme_definitions} [NumberField K] {A : proper_integral_group_obj K} {e : algebraic_closure_Q_galois_scheme_definitions →+* ℂ} {g k m n B : ℕ}
    {F : abelian_var_structure A e g}
  {X : abelian_data g k (points_over_algebra A (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))) (fixing_subgroup_galois_scheme_definitions (e '' K))} {ω c : ℂ}
    {ψ : Fin m → phase_space_pair (Fin g) → ℂ}

theorem abelian_data.theta_system.dual_basis_of_independent (s : X.theta_system ψ) {r M B' : ℕ} (M₀ : M ≠ 0)
    (hM : 16 * k * r * k ∣ M)
    (h : X.bounded_orbit_point M B ω) (low : ∀ i, X.algebraic_and_bounded_theta M B' (ψ i)) :
      ∃ S : List ((Fin r → Fin m) → algebraic_closure_Q_galois_scheme_definitions), S.length ≤ m ^ r ∧
      (∀ Q ∈ S, ∀ μ, ∃ x : K, x = Q μ ∧
        logHeight₁ x ≤ ((m ^ r) ^ 2 * (filtration_product_bound_instance B (r * B') + 1) * finrank ℚ K : ℕ)) ∧
      ∀ v, (∀ x, ∑ μ, e (v μ) * ∏ j, ψ (μ j) x = 0) ↔ v ∈ Submodule.span algebraic_closure_Q_galois_scheme_definitions {Q | Q ∈ S} := by
  obtain ⟨T, le, span, ind⟩ := exists_linearIndependent algebraic_closure_Q_galois_scheme_definitions {Q : (Fin r → Fin m) → algebraic_closure_Q_galois_scheme_definitions |
    (∀ x, ∑ μ, e (Q μ) * ∏ j, ψ (μ j) x = 0) ∧ ∀ μ, ∃ x : K, x = Q μ ∧
      logHeight₁ x ≤ ((m ^ r) ^ 2 * (filtration_product_bound_instance B (r * B') + 1) * finrank ℚ K : ℕ)}
  obtain ⟨T, rfl⟩ := ind.setFinite.exists_finset_coe
  refine ⟨T.toList, T.length_toList.trans_le (ind.finset_card_le_finrank.trans_eq (by simp)),
    fun Q q => (le (Finset.mem_toList.1 q)).2, fun v => ?_⟩
  simp only [Finset.mem_toList]
  rw [show Submodule.span algebraic_closure_Q_galois_scheme_definitions {Q | Q ∈ T} = _ from span]
  refine ⟨fun z => by_contra fun o => ?_, fun q x => ?_⟩
  · obtain ⟨φ, φ₀, φ₁⟩ := Submodule.exists_dual_map_eq_bot_of_notMem o inferInstance
    have val (u) : e (φ u) = ∑ μ, e (u μ) * e (φ fun j => if μ = j then 1 else 0) := by
      rw [φ.pi_apply_eq_sum_univ, map_sum]
      simp only [smul_eq_mul, map_mul]
    obtain ⟨u, u₀, u₁, sum_problem_instance_parameters⟩ := s.algebraic_independence_height_bound_matrix_quadratic_forms M₀ hM h low (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))
      (fun _ => fixed_element_in_composed_range e) z (val v ▸ (map_ne_zero e).2 φ₀)
    rw [Fintype.card_fin] at sum_problem_instance_parameters
    exact u₁ ((val fun μ => u μ).symm.trans ((map_eq_zero e).2 (φ₁.le ⟨_, Submodule.subset_span
      ⟨u₀, fun μ => ⟨_, rfl, sum_problem_instance_parameters μ⟩⟩, rfl⟩)))
  · induction q using Submodule.span_induction with
    | mem _ h => exact h.1 x
    | zero => simp
    | add _ _ _ _ a b => simp [add_mul, Finset.sum_add_distrib, a, b]
    | smul _ _ _ a => simp [mul_assoc, ← Finset.mul_sum, a]

theorem abelian_data.exists_bounded_polynomial_encoding {M : ℕ} (M₀ : M ≠ 0) (d : 16 * k ∣ M) (L : intermediate_field_Q_galois_scheme_definitions) [NumberField L]
    (low : ∀ b x, X.map ((M * k) • x) = 0 → ∃ y ∈ L, e y = c * X.torsion_theta_value b x ∧ bounded_log_height B (e y)) :
    ∃ (L' : intermediate_field_Q_galois_scheme_definitions) (_ : NumberField L'), L ≤ L' ∧ finrank ℚ L' ≤ finrank ℚ L * (2 * M ^ 2) ∧
      ∀ l b, ∃ y ∈ L', e y = c * lift_to_away_den (16 * k) X.Ω (scaled_lattice_vector_matrix_quadratic_forms_3 M l) b ∧ bounded_log_height B (e y) := by
  have := NeZero.mk (ne_zero_of_dvd_ne_zero M₀ d)
  obtain ⟨ε, hε⟩ := multivariate_ideal_membership.exists_rational_section e
  obtain ⟨ζ, hζ⟩ : ∃ ζ, e ζ = complex_exponential_factor (1 / M ^ 2) := ⟨ε (1 / M ^ 2), (hε _).trans (by simp)⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := e.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← exp_int_mul_2,
      periodic_mod_two (t := 0) 1 (by push_cast; field_simp; ring), complex_exp_zero])
  obtain ⟨L', _, le, mem, deg, -⟩ := discriminant_bound_number_field.root_of_unity_field_extension (K := L) (by positivity) one
  refine ⟨L', ‹_›, le, deg, fun l b => ?_⟩
  obtain ⟨j, r, v⟩ := theta_level_divisibility X.symmetric_implies M₀ d l b
  obtain ⟨y, hy, q, a⟩ := low 0 (scale_lattice_point r) (by
    rw [canonical_rep_formula, mul_comm, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ M,
      smul_inv_smul₀ (Nat.cast_ne_zero.2 M₀), X.exponent])
  have p0 : scale_lattice_point (0 : pair_of_fin_functions (Fin g) (16 * k)) = 0 := by
    ext <;> simp [scale_lattice_point]
  have root : bounded_log_height 0 (e (ζ ^ j)) := ⟨L', _, _, e.comp (algebraMap L' algebraic_closure_Q_galois_scheme_definitions), ⟨ζ, mem⟩ ^ j, by
    simp, by
    rw [logHeight₁_zpow, (mul_eq_zero.1 ((logHeight₁_pow _ (2 * M ^ 2)).symm.trans (by
      rw [show (⟨ζ, mem⟩ : L') ^ _ = 1 from Subtype.ext one, logHeight₁_one]))).resolve_left (by
        positivity)]
    simp⟩
  refine ⟨ζ ^ j * y, mul_mem (zpow_mem mem j) (le hy), ?_, by
    simpa only [map_mul, zero_add] using root.mul a⟩
  rw [map_mul, map_zpow₀, hζ, q, v, mul_left_comm, abelian_data.torsion_theta_value, p0,
    ite_eq_left (show lattice_pairing_integer_def _ _ from fun _ _ => ⟨0, by simp [symplectic_form_gaussian_sum_identities]⟩)]
  simp [gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exp_zero, eval_quadratic_form_on_lattice]

theorem abelian_data.kernel_membership_criterion (b : pair_of_fin_functions (Fin g) (16 * k)) :
    lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point b) ↔ ∀ a : pair_of_fin_functions (Fin g) k,
    X.map (cast_integer_to_real_pair (pair_nat_to_int_cast a)) = 0 →
      (k : ℤ) ∣ (pair_nat_to_int_cast b).1 ⬝ᵥ (pair_nat_to_int_cast a).2 - (pair_nat_to_int_cast b).2 ⬝ᵥ
      (pair_nat_to_int_cast a).1 := by
  have := NeZero.mk X.ne_zero
  have k₀ : (k : ℝ) ≠ 0 := NeZero.ne _
  have key (l) : (∃ n : ℤ, symplectic_form_gaussian_sum_identities ((16 : ℝ) • scale_lattice_point b) (cast_integer_to_real_pair l) = n) ↔
    (k : ℤ) ∣ (pair_nat_to_int_cast b).1 ⬝ᵥ l.2 - (pair_nat_to_int_cast b).2 ⬝ᵥ l.1 := by
    rw [canonical_rep_formula, smul_smul, bilinear_smul_left,
      bilinear_on_lattice_components, show (16 : ℝ) * _ = (k : ℝ)⁻¹ by
        push_cast; field_simp]
    exact exists_congr fun n => (inv_mul_eq_iff_eq_mul₀ k₀).trans (by norm_cast)
  refine ⟨fun h a o => (key _).1 (h _ o), fun h y o => ?_⟩
  obtain ⟨l, rfl⟩ := X.integral y o
  obtain ⟨a, ha⟩ := shift_decomposition_mod_m (m := k) l
  obtain ⟨q, hq⟩ := ha 0
  rw [show pair_nat_to_int_cast (0 : pair_of_fin_functions (Fin g) k) = 0 from rfl, zero_add, zero_add] at hq
  rw [hq, AddMonoidHom.mem_ker, lattice_map_additive_gaussian_sum_identities, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast,
    Nat.cast_smul_eq_nsmul, map_add, X.exponent,
    add_zero] at o
  rw [key, hq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, dotProduct_add,
    dotProduct_add,
    dotProduct_smul, dotProduct_smul, add_sub_add_comm, ← smul_sub]
  exact (h a o).add (dvd_mul_right _ _)

def construction_data_structure_matrix_quadratic_forms.good_configuration_def (C : construction_data_structure_matrix_quadratic_forms g k m) (A : proper_integral_group_obj K) : Prop :=
  (∃ (e : _) (F : abelian_var_structure A e g) (Ω : _),
  lattice_omega_condition F.exp.ker Ω k ∧ lifts_to_algebra_hom e C.eval_quadratic_form_on_lattice (matrix_quadratic_forms.eval_quadratic_form_on_lattice 8 Ω)) ∧ ∀ l, ∀ a ∈ C.classes,
    ∀ t,
    pair_nat_to_int_cast l = (4 * scaled_tower_exponent_bound g k) • (pair_nat_to_int_cast a + k • t) → ∀ i j (s : intermediate_field_degree_as_set_function K),
      (∀ P : admissible_prime_spectrum A, 4 ^ 2 • P = 0 → s • P = P) →
        s.1 (C.value i l / C.value j l) = C.value i l / C.value j l

theorem main_existence_theorem_matrix_quadratic_forms_4 (frames : main_conjecture_statement_matrix_quadratic_forms_6) (linear : isomorphism_criterion) (betweenness_triangle_inequality : main_equivalence_prop)
    (random_group_action_step : span_membership_property) (cover : F.is_abelelian_condition X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n)
      (hK : finrank ℚ K ≤ n)
    (automorphism_separating_valuation : ∀ z ∈ K, fixed_by_ring_autos_mod_p n z) (good : bounded_degree_property_matrix_quadratic_forms g n A) (c₀ : c ≠ 0)
      (h : X.bounded_orbit_point (bound_b_k g k) B ω)
    (low : ∀ b, X.algebraic_and_bounded_theta (bound_b_k g k) B (c • X.torsion_theta_value b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (bound_b_k g k • x) = 0 → σ (c * X.torsion_theta_value b x) = c * X.torsion_theta_value b x)
    (hD : height_bound_formula_matrix_quadratic_forms_3 b n k B + n * B * (2 * bound_b_k b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : construction_data_structure_matrix_quadratic_forms g k m, C.good_hypotheses K n ∧
      C.choice_admissibility ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.character_origin_condition A ∧ C.good_configuration_def A := by
  have k₀ := X.ne_zero
  have M₀ : bound_b_k g k ≠ 0 := by
    unfold bound_b_k tower_exponent_bound_matrix_quadratic_forms
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ :=
    abelian_data.bounded_family_with M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.existence_of_independence_data
  obtain ⟨A', ch, iso, origin, points⟩ :=
    exists_tate_curve_reduced frames linear cover s model fun i => (hψ i).instance_construction_discriminant_height_main
  have zero : X.map (bound_b_k g k • 0) = 0 := by simp
  choose o ho using fun i =>
    fixed_element_in_composed_range (K := K) e ((hψ i).low 0 zero).extension_is_algebraic fun σ => by
    simpa using s.symmetry_of_relation_under_sigma σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := tower_exponent_bound_monotone_in_first_argument (N := 16 * k) (by omega) hg
  have T₀ : scaled_tower_exponent_bound g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (bound_b_k g k • scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) l) = 0 := by
    rw [scaled_lattice_vector_matrix_quadratic_forms_3, show bound_b_k g k = k * scaled_tower_exponent_bound g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (scaled_tower_exponent_bound g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀),
        X.exponent]
  obtain ⟨L₀, _, -, neg_step_approximation_integrability, mem⟩ := extend_number_field_for_orbit e h.low.extension_is_algebraic h.orbit
  obtain ⟨L, _, le, deg, table⟩ :=
    X.exists_bounded_polynomial_encoding (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).extension_is_algebraic fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).extension_is_algebraic fun σ q =>
    ((s.symmetry_of_relation_under_sigma σ i).equivariant_relation_on_torsion M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.dual_basis_of_independent M₀ dvd_rfl h hψ
  have t0 : scaled_lattice_vector_matrix_quadratic_forms_3 (ν := Fin g) (scaled_tower_exponent_bound g k) 0 = 0 := by ext <;> simp [scaled_lattice_vector_matrix_quadratic_forms_3, cast_integer_to_real_pair]
  have rational_theta_series (a : pair_of_fin_functions (Fin g) 8) (a') (q : pair_nat_to_int_cast a' = (2 * k) • pair_nat_to_int_cast a) :
    e (w 0 a') = c * eval_quadratic_form_on_lattice 8 X.Ω a := by
    have : scale_lattice_point a' = scale_lattice_point a := by
      rw [canonical_rep_formula, canonical_rep_formula, q,
        ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, equals_matrix_quadratic_forms X.symmetric_implies, gauss_kernel_twist, symplectic_form_gaussian_sum_identities, complex_exp_zero,
      eval_quadratic_form_on_lattice, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : pair_of_fin_functions (Fin g) 8 =>
    (⟨_, rational_theta_series a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [pair_nat_to_int_cast])⟩ : ∃ y, e y = c * eval_quadratic_form_on_lattice 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k) =>
    scaled_lattice_vector_matrix_quadratic_forms_3 (scaled_tower_exponent_bound g k) (pair_nat_to_int_cast l)
  have col (a) (d : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point a)) :
    (e ∘ fun l => w (pair_nat_to_int_cast l) a) = c • R (X.torsion_theta_value a) :=
    funext fun l => (w₂ _ _).trans (by
      rw [equals_matrix_quadratic_forms X.symmetric_implies, abelian_data.torsion_theta_value, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (pair_nat_to_int_cast l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (tower_exponent_bound_matrix_quadratic_forms g (16 * k)) → Fin m) → algebraic_closure_Q_galois_scheme_definitions) (z : Fin m → algebraic_closure_Q_galois_scheme_definitions) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : lifts_to_algebra_hom e y (eval_quadratic_form_on_lattice 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : pair_of_fin_functions (Fin g) (16 * k * scaled_tower_exponent_bound g k)) (a : pair_of_fin_functions (Fin g) k)
    (ha : X.map (cast_integer_to_real_pair (pair_nat_to_int_cast a)) = 0) (t)
      (q : pair_nat_to_int_cast l = (4 * scaled_tower_exponent_bound g k) • (pair_nat_to_int_cast a + k • t)) (i j)
        (γ : intermediate_field_degree_as_set_function K)
      (p : ∀ P : admissible_prime_spectrum A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (pair_nat_to_int_cast l) / v j (pair_nat_to_int_cast l)) = v i (pair_nat_to_int_cast l) / v j
        (pair_nat_to_int_cast l) := by
    have z (i) := cover.greedy_fix (s.symmetry_of_relation_under_sigma · i) (x := cast_integer_to_real_pair (pair_nat_to_int_cast a + k • t)) (by
      rw [lattice_map_additive_gaussian_sum_identities, ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, Int.cast_natCast,
        Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (pair_nat_to_int_cast l)).trans (congrArg _ (by
        rw [q, scaled_lattice_vector_matrix_quadratic_forms_3, ← natCast_zsmul, lattice_map_smul_gaussian_sum_identities, smul_smul,
          ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (cast_integer_to_real_pair (pair_nat_to_int_cast a)) = 0}, fun l => w (pair_nat_to_int_cast l), y,
    fun i l => v i (pair_nat_to_int_cast l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [cast_integer_to_real_pair, pair_nat_to_int_cast])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.symmetric_implies, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_,
        fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((betweenness_triangle_inequality K A e g F _ k n y hn k₀ cover.kernel_membership_matrix_quadratic_forms rep).1 good).1, fun l a ha t q i j =>
        galois_descent_criterion_matrix_quadratic_forms hn automorphism_separating_valuation good.2 (fix l a ha t q i j)⟩, ?_, ?_,
          ⟨e, F, _, cover.kernel_membership_matrix_quadratic_forms, rep⟩, fix⟩
  · rintro _ ⟨i, rfl⟩
    refine span_membership_lift_through_ring_hom e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (random_group_action_step _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : lattice_pairing_integer_def X.map.ker ((16 : ℝ) • scale_lattice_point a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.kernel_membership_criterion a).1 d, rfl⟩, col a d⟩))
    · rw [abelian_data.torsion_theta_value, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine span_membership_lift_through_ring_hom e (col a ((X.kernel_membership_criterion a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.y_bound_implies_integral a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := periodic_function_structure.eval (w := 1) (x := fun x i => ψ i x) (fun i =>
      (s.isTheta i).lattice_function_even_multiple) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.multivariate_polynomial_vanishing_on_grid X.symmetric_implies (.mul_right (by decide) _) T₀ (by
      simp [scaled_tower_exponent_bound]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (rational_theta_series a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have sigma_tendsto_at_top : (m ^ tower_exponent_bound_matrix_quadratic_forms g (16 * k)) ^ 2 *
      (filtration_product_bound_instance B (tower_exponent_bound_matrix_quadratic_forms g (16 * k) * filtration_product_bound_instance B B) + 1) *
        finrank ℚ K ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B := by
      rw [height_bound_formula_matrix_quadratic_forms_3, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold filtration_product_bound_instance
        gcongr
    have small : m ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B ∧ n ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B ∧
      filtration_product_bound_instance B B ≤ height_bound_formula_matrix_quadratic_forms_3 b n k B := by
      have := Nat.le_mul_of_pos_right (filtration_product_bound_instance B B) (two_pos.trans_le hn)
      unfold height_bound_formula_matrix_quadratic_forms_3
      omega
    have tag_of : scaled_tower_exponent_bound g k ≤ bound_b_k b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D :=
      (deg.trans (Nat.mul_le_mul (neg_step_approximation_integrability.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tag_of _)))).trans (hD ▸ le_add_right le_add_self)
    replace len :=
      len.trans ((Nat.le_self_pow two_ne_zero _).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans sigma_tendsto_at_top)))
    have hB : height_bound_formula_matrix_quadratic_forms_3 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : bounded_log_height D (e z)) := partial_encoding_roundtrip (algebraMap L algebraic_closure_Q_galois_scheme_definitions) ⟨z, p⟩ deg
      ((bounded_log_height.log_height_bound_by_growth (i := e.comp (algebraMap L algebraic_closure_Q_galois_scheme_definitions)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)),
      fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i =>
        le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono
        (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ partial_encoding_roundtrip (algebraMap K algebraic_closure_Q_galois_scheme_definitions) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((sigma_tendsto_at_top.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine construction_data_structure_matrix_quadratic_forms.character_origin_condition.membership_sub_abelian_group ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.symmetric_implies.hermitian_positive_definite_diagonalization
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t),
      map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.zmodq_module_extension s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a
        q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.auxiliary_height_bound_existence_matrix_quadratic_forms M₀ dvd_rfl h hψ (e.comp (algebraMap K algebraic_closure_Q_galois_scheme_definitions))
      (fun _ => fixed_element_in_composed_range e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans
      ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination algebraic_closure_Q_galois_scheme_definitions fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q =>
        hz Q q) ((ker _).1 u₀))))

end matrix_quadratic_forms

end
